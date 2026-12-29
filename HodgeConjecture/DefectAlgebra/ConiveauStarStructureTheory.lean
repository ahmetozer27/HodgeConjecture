/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.ConiveauStarAlgebra
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Algebra.Subalgebra.Prod

/-!
# Phase 44D-1: Complete Structure Theory of `ConiveauStarAlgebra` (Rickart/Baer, Peirce 4-Block, Künneth Tensor)

This module elevates the abstract `ConiveauStarAlgebra` theory built in
`HodgeConjecture/DefectAlgebra/ConiveauStarAlgebra.lean` to a complete structure theory **without defining any new `structure`** (`0 structure`,
`0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`):

1. **Section 1 — Rickart / Baer Principal Right-Ideal Projection Theorem**:
   - `rightIdeal_existsUnique_proj`: For **EVERY** right ideal `I` in `A.hdgSub`, there exists
     a **unique** self-adjoint idempotent `e_I` satisfying `I = e_I · Hdg` and
     `I⊥ = (1 - e_I) · Hdg`!
   - `rightIdeal_proj_order_iff`: `I₁ ≤ I₂ ↔ e₁ * e₂ = e₁ ↔ e₂ * e₁ = e₁`,
     `tr(e₁) ≤ tr(e₂)` and strict inequality `I₁ < I₂ → tr(e₁) < tr(e₂)`.
2. **Section 2 — Exact 4-Block Peirce Decomposition & Two-Sided Ideal Dichotomy**:
   - `peirce11 = L ⊓ R`, `peirce12 = R ⊓ L⊥`, `peirce21 = L ⊓ R⊥`, `peirce22 = P`.
   - `peirce_fourBlock_characterization`: `B₁₁ = e_con Hdg e_con`, `B₁₂ = e_con Hdg e_Ph`,
     `B₂₁ = e_Ph Hdg e_con`, `B₂₂ = e_Ph Hdg e_Ph`.
   - `peirce_fourBlock_pairwise_ortho_and_span` and **`peirce_fourBlock_finrank_eq`**:
     `dim Hdg = dim(L ⊓ R) + 2 · dim(R ⊓ L⊥) + dim P`.
   - **`rightIdeal_twoSided_iff_five_equiv`**: 5-way full equivalence:
     `R two-sided ↔ L = R ↔ R ⊓ L⊥ = ⊥ ↔ e_Ph ∈ Z(Hdg) ↔ e_con ∈ Z(Hdg)`!
3. **Section 3 — Central (`z_Ph`) vs. Bridgeable (`e_br`) Phantom, Symmetry & Cauchy–Schwarz**:
   - `twoSidedConiveauIdeal` (`J := Hdg · R`), `centralConiveauIdempotent` (`z_con`),
     `centralPhantomIdempotent` (`z_Ph = 1 - z_con`), `bridgeablePhantomIdempotent`
     (`e_br = e_Ph - z_Ph`).
   - **`central_and_bridgeable_phantom_decomp`**: orthogonal self-adjoint decomposition `e_Ph = z_Ph + e_br`,
     `z_Ph ∈ Z(Hdg)`, `tr(e_Ph) = tr(z_Ph) + tr(e_br)`, `e_br = 0 ↔ e_Ph ∈ Z(Hdg)`,
     `z_Ph = 0 ↔ 1 ∈ Hdg · R`.
   - **`phantom_vanishes_of_leftInvariant_subalg_generates_unit`**: Symmetry-enhanced collapse!
   - **`starInner_cauchy_schwarz`** and **`phantomTrace_sq_le_trace_mul_norm`**.
4. **Section 4 — Categorical & Künneth Algebraic Operations (`prod`, `tensorProd`, `corner`, `Hom`)**:
   - `ConiveauStarAlgebra.prod A B` + `prod_phantom_iff` (`P(A×B) = ⊥ ↔ P(A) = ⊥ ∧ P(B) = ⊥`).
   - `exists_starOrtho_basis` (finite-dimensional strictly orthogonal basis).
   - **`ConiveauStarAlgebra.tensorProd A B`** + **`tensorProd_phantomIdempotent_eq`**
     (`e_Ph(A ⊗ B) = e_Ph(A) ⊗ e_Ph(B)`, `tr(e_Ph(A ⊗ B)) = tr(e_Ph(A)) * tr(e_Ph(B))`) +
     **`tensorProd_phantom_iff`** (`P(A ⊗ B) = ⊥ ↔ P(A) = ⊥ ∨ P(B) = ⊥`)!
   - `ConiveauStarAlgebra.corner A p` (`p A p` corner compression) + `corner_phantom_iff_of_central`.
   - `IsConiveauStarHom` + `phantom_pushforward_of_coniveauStarHom` +
     `phantom_descent_of_reflecting_coniveauStarHom`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open scoped BigOperators TensorProduct

universe u

namespace ConiveauStarAlgebra

variable (A : ConiveauStarAlgebra.{u})

-- === SECTION 1: Rickart / Baer Principal Right-Ideal Projection Theorem ===

section RickartBaerRightIdeal

/-- Auxiliary `ConiveauStarAlgebra` construction replacing the right ideal on the same `(carrier, starOp, tr, hdgSub)` data
with an arbitrary `I ≤ A.hdgSub`. -/
def withRightIdeal (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I) : ConiveauStarAlgebra.{u} where
  carrier := A.carrier
  starOp := A.starOp
  star_one := A.star_one
  star_mul := A.star_mul
  star_involutive := A.star_involutive
  tr := A.tr
  tr_mul_comm := A.tr_mul_comm
  tr_star := A.tr_star
  hdgSub := A.hdgSub
  hdg_star_closed := A.hdg_star_closed
  tr_pos_def := A.tr_pos_def
  rightIdeal := I
  rightIdeal_mul_right := hI

/-- Canonical self-adjoint projection idempotent `e_I` for every right ideal `I ≤ A.hdgSub`. -/
def rightIdealProj (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I) : A.hdgSub :=
  (A.withRightIdeal I hI).coniveauIdempotent

/-- **RICKART / BAER PRINCIPAL RIGHT-IDEAL PROJECTION THEOREM (`rightIdealProj_spec`)**:
For every right ideal `I` in `A.hdgSub`, `e_I := A.rightIdealProj I hI`:
1. `e_I⋆ = e_I` and `e_I² = e_I` (self-adjoint idempotent),
2. `e_I ∈ I` and `∀ r ∈ I, e_I * r = r`,
3. `I = e_I · Hdg` (`x ∈ I ↔ ∃ a, x = e_I * a`),
4. `I⊥ = (1 - e_I) · Hdg` (`y ∈ I⊥ ↔ ∃ a, y = (1 - e_I) * a`),
5. It is the **unique** self-adjoint idempotent satisfying these properties! -/
theorem rightIdealProj_spec (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I) :
    let e := A.rightIdealProj I hI
    A.hdgStar e = e ∧
    e * e = e ∧
    e ∈ I ∧
    (∀ r ∈ I, e * r = r) ∧
    (∀ x : A.hdgSub, x ∈ I ↔ ∃ a : A.hdgSub, x = e * a) ∧
    (∀ y : A.hdgSub, y ∈ A.starOrtho I ↔ ∃ a : A.hdgSub, y = (1 - e) * a) ∧
    (∀ e' : A.hdgSub, A.hdgStar e' = e' → e' * e' = e' →
      (∀ x : A.hdgSub, x ∈ I ↔ ∃ a : A.hdgSub, x = e' * a) → e' = e) := by
  let B := A.withRightIdeal I hI
  let e : A.hdgSub := B.coniveauIdempotent
  let f : A.hdgSub := B.phantomIdempotent
  rcases B.phantomIdempotent_properties with
    ⟨⟨hf_star, he_star⟩, ⟨hf_sq, he_sq, hfe, hef⟩, _, _, ⟨he_I, _⟩⟩
  have he_star' : A.hdgStar e = e := he_star
  have he_sq' : e * e = e := he_sq
  have he_I' : e ∈ I := he_I
  have hsum : e + f = 1 := B.coniveauIdempotent_add_phantomIdempotent
  have hf_eq : f = 1 - e := eq_sub_of_add_eq' hsum
  have he_mul : ∀ r ∈ I, e * r = r := by
    intro r hr
    have hfr : f * r = 0 :=
      B.phantomSector_mul_rightIdeal_eq_zero B.phantomIdempotent_mem_phantomSector hr
    have h1 : e * r + f * r = r := by rw [← add_mul, hsum, one_mul]
    rwa [hfr, add_zero] at h1
  have hI_char : ∀ x : A.hdgSub, x ∈ I ↔ ∃ a : A.hdgSub, x = e * a := by
    intro x
    constructor
    · intro hx; exact ⟨x, (he_mul x hx).symm⟩
    · rintro ⟨a, rfl⟩; exact hI a he_I'
  have hOrtho_char : ∀ y : A.hdgSub, y ∈ A.starOrtho I ↔ ∃ a : A.hdgSub, y = (1 - e) * a := by
    intro y
    constructor
    · intro hy
      have hey_I : e * y ∈ I := hI y he_I'
      have h0 : A.starInner (e * y) y = 0 := hy (e * y) hey_I
      have hnorm : A.starInner (e * y) (e * y) = 0 := by
        change A.hdgTr (A.hdgStar (e * y) * (e * y)) = 0
        rw [A.hdgStar_mul, he_star', mul_assoc (A.hdgStar y), ← mul_assoc e e, he_sq']
        have h0' : A.hdgTr (A.hdgStar (e * y) * y) = 0 := h0
        rwa [A.hdgStar_mul, he_star', mul_assoc] at h0'
      have hey0 : e * y = 0 := (A.starInner_self_eq_zero_iff (e * y)).mp hnorm
      refine ⟨y, ?_⟩
      rw [sub_mul, one_mul, hey0, sub_zero]
    · rintro ⟨a, rfl⟩ r hr
      change A.hdgTr (A.hdgStar r * ((1 - e) * a)) = 0
      rw [← he_mul r hr, A.hdgStar_mul, he_star', mul_assoc (A.hdgStar r),
        ← mul_assoc e (1 - e) a, mul_sub, mul_one, he_sq', sub_self, zero_mul, mul_zero, map_zero]
  have huniq : ∀ e' : A.hdgSub, A.hdgStar e' = e' → e' * e' = e' →
      (∀ x : A.hdgSub, x ∈ I ↔ ∃ a : A.hdgSub, x = e' * a) → e' = e := by
    intro e' he'_star he'_sq he'_char
    obtain ⟨a, ha⟩ := (he'_char e).mp he_I'
    have he'e : e' * e = e := by rw [ha, ← mul_assoc, he'_sq]
    have he'_I : e' ∈ I := (he'_char e').mpr ⟨1, (mul_one e').symm⟩
    have hee' : e * e' = e' := he_mul e' he'_I
    have hst := congrArg A.hdgStar he'e
    rw [A.hdgStar_mul, he_star', he'_star] at hst
    exact hee'.symm.trans hst
  exact ⟨he_star', he_sq', he_I', he_mul, hI_char, hOrtho_char, huniq⟩

/-- **RICKART / BAER EXISTENCE-UNIQUENESS SUMMARY (`rightIdeal_existsUnique_proj`)**:
Every right ideal `I ≤ A.hdgSub` is generated by a unique self-adjoint idempotent `e`. -/
theorem rightIdeal_existsUnique_proj (I : Submodule ℚ A.hdgSub)
    (hI : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I) :
    ∃! e : A.hdgSub, A.hdgStar e = e ∧ e * e = e ∧
      (∀ x : A.hdgSub, x ∈ I ↔ ∃ a : A.hdgSub, x = e * a) := by
  have hs := A.rightIdealProj_spec I hI
  refine ⟨A.rightIdealProj I hI, ⟨hs.1, hs.2.1, hs.2.2.2.2.1⟩, ?_⟩
  rintro e' ⟨h1, h2, h3⟩
  exact hs.2.2.2.2.2.2 e' h1 h2 h3

/-- **RIGHT-IDEAL ORDERING AND STRICT TRACE MONOTONICITY (`rightIdeal_proj_order_iff`)**:
For two right ideals `I₁, I₂ ≤ A.hdgSub` and their projections `e₁, e₂`:
1. `I₁ ≤ I₂ ↔ e₁ * e₂ = e₁ ↔ e₂ * e₁ = e₁`;
2. `I₁ ≤ I₂ → tr(e₁) ≤ tr(e₂)`;
3. `I₁ < I₂ → tr(e₁) < tr(e₂)` (strict trace separation!). -/
theorem rightIdeal_proj_order_iff
    (I₁ I₂ : Submodule ℚ A.hdgSub)
    (hI₁ : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I₁ → r * a ∈ I₁)
    (hI₂ : ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I₂ → r * a ∈ I₂) :
    let e₁ := A.rightIdealProj I₁ hI₁
    let e₂ := A.rightIdealProj I₂ hI₂
    (I₁ ≤ I₂ ↔ e₁ * e₂ = e₁) ∧
    (I₁ ≤ I₂ ↔ e₂ * e₁ = e₁) ∧
    (I₁ ≤ I₂ → A.hdgTr e₁ ≤ A.hdgTr e₂) ∧
    (I₁ < I₂ → A.hdgTr e₁ < A.hdgTr e₂) := by
  intro e₁ e₂
  have hs₁ := A.rightIdealProj_spec I₁ hI₁
  have hs₂ := A.rightIdealProj_spec I₂ hI₂
  have h1_mul : ∀ r ∈ I₁, e₁ * r = r := hs₁.2.2.2.1
  have h1_char : ∀ x : A.hdgSub, x ∈ I₁ ↔ ∃ a : A.hdgSub, x = e₁ * a := hs₁.2.2.2.2.1
  have h2_char : ∀ x : A.hdgSub, x ∈ I₂ ↔ ∃ a : A.hdgSub, x = e₂ * a := hs₂.2.2.2.2.1
  have h12_right : I₁ ≤ I₂ ↔ e₂ * e₁ = e₁ := by
    constructor
    · intro hle; exact hs₂.2.2.2.1 e₁ (hle hs₁.2.2.1)
    · intro hmul r hr
      rw [← h1_mul r hr, ← hmul, mul_assoc]
      exact hI₂ _ hs₂.2.2.1
  have h12_left : I₁ ≤ I₂ ↔ e₁ * e₂ = e₁ := by
    rw [h12_right]
    constructor
    · intro h
      have hst := congrArg A.hdgStar h
      rwa [A.hdgStar_mul, hs₁.1, hs₂.1] at hst
    · intro h
      have hst := congrArg A.hdgStar h
      rwa [A.hdgStar_mul, hs₁.1, hs₂.1] at hst
  have hdiff_idemp : I₁ ≤ I₂ →
      A.hdgStar (e₂ - e₁) = e₂ - e₁ ∧ (e₂ - e₁) * (e₂ - e₁) = e₂ - e₁ := by
    intro hle
    have h21 : e₂ * e₁ = e₁ := h12_right.mp hle
    have h12 : e₁ * e₂ = e₁ := h12_left.mp hle
    refine ⟨by rw [map_sub, hs₂.1, hs₁.1], ?_⟩
    rw [mul_sub, sub_mul, sub_mul, hs₂.2.1, h12, h21, hs₁.2.1]; abel
  have htr_le : I₁ ≤ I₂ → A.hdgTr e₁ ≤ A.hdgTr e₂ := by
    intro hle
    rcases hdiff_idemp hle with ⟨hd_star, hd_sq⟩
    have hnn := A.starInner_nonneg (e₂ - e₁)
    change 0 ≤ A.hdgTr (A.hdgStar (e₂ - e₁) * (e₂ - e₁)) at hnn
    rw [hd_star, hd_sq, map_sub] at hnn
    linarith
  have htr_lt : I₁ < I₂ → A.hdgTr e₁ < A.hdgTr e₂ := by
    intro hlt
    rcases hdiff_idemp hlt.le with ⟨hd_star, hd_sq⟩
    have hne : e₂ - e₁ ≠ 0 := by
      intro h0
      have heq : e₁ = e₂ := (sub_eq_zero.mp h0).symm
      apply hlt.not_ge
      intro x hx
      rcases (h2_char x).mp hx with ⟨a, rfl⟩
      rw [← heq]
      exact (h1_char _).mpr ⟨a, rfl⟩
    have hpos := A.starInner_pos_of_ne_zero hne
    change 0 < A.hdgTr (A.hdgStar (e₂ - e₁) * (e₂ - e₁)) at hpos
    rw [hd_star, hd_sq, map_sub] at hpos
    linarith
  exact ⟨h12_left, h12_right, htr_le, htr_lt⟩

end RickartBaerRightIdeal

-- === SECTION 2: Exact 4-Block Peirce Decomposition and Two-Sided Ideal Dichotomy ===

section PeirceFourBlock

/-- Peirce `(1, 1)` block: `B₁₁ = L ⊓ R = e_con · Hdg · e_con`. -/
def peirce11 : Submodule ℚ A.hdgSub := A.leftIdeal ⊓ A.rightIdeal

/-- Peirce `(1, 2)` block: `B₁₂ = R ⊓ L⊥ = e_con · Hdg · e_Ph`. -/
def peirce12 : Submodule ℚ A.hdgSub := A.rightIdeal ⊓ A.starOrtho A.leftIdeal

/-- Peirce `(2, 1)` block: `B₂₁ = L ⊓ R⊥ = e_Ph · Hdg · e_con`. -/
def peirce21 : Submodule ℚ A.hdgSub := A.leftIdeal ⊓ A.starOrtho A.rightIdeal

/-- Peirce `(2, 2)` block: `B₂₂ = P = e_Ph · Hdg · e_Ph`. -/
def peirce22 : Submodule ℚ A.hdgSub := A.phantomSector

lemma mem_rightIdeal_iff_coniveauIdempotent_mul (x : A.hdgSub) :
    x ∈ A.rightIdeal ↔ A.coniveauIdempotent * x = x := by
  have hs := A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right
  have hc : A.rightIdealProj A.rightIdeal A.rightIdeal_mul_right = A.coniveauIdempotent := rfl
  rw [hc] at hs
  constructor
  · exact hs.2.2.2.1 x
  · intro h; rw [← h]; exact A.rightIdeal_mul_right x hs.2.2.1

lemma mem_starOrtho_rightIdeal_iff_phantomIdempotent_mul (x : A.hdgSub) :
    x ∈ A.starOrtho A.rightIdeal ↔ A.phantomIdempotent * x = x := by
  have hs := A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right
  have hortho : x ∈ A.starOrtho A.rightIdeal ↔
      ∃ a : A.hdgSub, x = (1 - A.coniveauIdempotent) * a := hs.2.2.2.2.2.1 x
  have hp : 1 - A.coniveauIdempotent = A.phantomIdempotent :=
    (eq_sub_of_add_eq' A.coniveauIdempotent_add_phantomIdempotent).symm
  rw [hp] at hortho
  rcases A.phantomIdempotent_properties with ⟨_, ⟨hp_sq, _, _, _⟩, _, _, _⟩
  rw [hortho]
  constructor
  · rintro ⟨a, rfl⟩; rw [← mul_assoc, hp_sq]
  · intro h; exact ⟨x, h.symm⟩

lemma mem_leftIdeal_iff_mul_coniveauIdempotent (x : A.hdgSub) :
    x ∈ A.leftIdeal ↔ x * A.coniveauIdempotent = x := by
  have hc_star := A.phantomIdempotent_properties.1.2
  rw [A.mem_leftIdeal_iff, A.mem_rightIdeal_iff_coniveauIdempotent_mul]
  constructor
  · intro h
    have hst := congrArg A.hdgStar h
    rwa [A.hdgStar_mul, hc_star, A.hdgStar_involutive] at hst
  · intro h
    have hst := congrArg A.hdgStar h
    rwa [A.hdgStar_mul, hc_star] at hst

lemma mem_starOrtho_leftIdeal_iff_mul_phantomIdempotent (x : A.hdgSub) :
    x ∈ A.starOrtho A.leftIdeal ↔ x * A.phantomIdempotent = x := by
  have hp_star := A.phantomIdempotent_properties.1.1
  have hiff : x ∈ A.starOrtho A.leftIdeal ↔ A.hdgStar x ∈ A.starOrtho A.rightIdeal := by
    constructor
    · intro hx r hr
      rw [← A.starInner_star_star, A.hdgStar_involutive, A.starInner_symm]
      exact hx (A.hdgStar r) ((A.mem_leftIdeal_iff _).mpr (by rwa [A.hdgStar_involutive]))
    · intro hx l hl
      rw [← A.starInner_star_star, A.starInner_symm]
      exact hx (A.hdgStar l) ((A.mem_leftIdeal_iff l).mp hl)
  rw [hiff, A.mem_starOrtho_rightIdeal_iff_phantomIdempotent_mul]
  constructor
  · intro h
    have hst := congrArg A.hdgStar h
    rwa [A.hdgStar_mul, hp_star, A.hdgStar_involutive] at hst
  · intro h
    have hst := congrArg A.hdgStar h
    rwa [A.hdgStar_mul, hp_star] at hst

/-- **EXACT 4-BLOCK PEIRCE CHARACTERIZATION (`peirce_fourBlock_characterization`)**:
`B₁₁ = e_con · Hdg · e_con`, `B₁₂ = e_con · Hdg · e_Ph`, `B₂₁ = e_Ph · Hdg · e_con`,
`B₂₂ = e_Ph · Hdg · e_Ph`. -/
theorem peirce_fourBlock_characterization :
    let c := A.coniveauIdempotent
    let p := A.phantomIdempotent
    (∀ x : A.hdgSub, x ∈ A.peirce11 ↔ ∃ a : A.hdgSub, x = c * a * c) ∧
    (∀ x : A.hdgSub, x ∈ A.peirce12 ↔ ∃ a : A.hdgSub, x = c * a * p) ∧
    (∀ x : A.hdgSub, x ∈ A.peirce21 ↔ ∃ a : A.hdgSub, x = p * a * c) ∧
    (∀ x : A.hdgSub, x ∈ A.peirce22 ↔ ∃ a : A.hdgSub, x = p * a * p) := by
  intro c p
  rcases A.phantomIdempotent_properties with ⟨_, ⟨hp_sq, hc_sq, _, _⟩, _, hP, _⟩
  refine ⟨?_, ?_, ?_, hP⟩
  · intro x
    change x ∈ A.leftIdeal ∧ x ∈ A.rightIdeal ↔ _
    rw [A.mem_leftIdeal_iff_mul_coniveauIdempotent, A.mem_rightIdeal_iff_coniveauIdempotent_mul]
    constructor
    · rintro ⟨hxc, hcx⟩; exact ⟨x, by rw [hcx, hxc]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨by rw [mul_assoc, hc_sq], by rw [← mul_assoc, ← mul_assoc, hc_sq]⟩
  · intro x
    change x ∈ A.rightIdeal ∧ x ∈ A.starOrtho A.leftIdeal ↔ _
    rw [A.mem_rightIdeal_iff_coniveauIdempotent_mul,
      A.mem_starOrtho_leftIdeal_iff_mul_phantomIdempotent]
    constructor
    · rintro ⟨hcx, hxp⟩; exact ⟨x, by rw [hcx, hxp]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨by rw [← mul_assoc, ← mul_assoc, hc_sq], by rw [mul_assoc, hp_sq]⟩
  · intro x
    change x ∈ A.leftIdeal ∧ x ∈ A.starOrtho A.rightIdeal ↔ _
    rw [A.mem_leftIdeal_iff_mul_coniveauIdempotent,
      A.mem_starOrtho_rightIdeal_iff_phantomIdempotent_mul]
    constructor
    · rintro ⟨hxc, hpx⟩; exact ⟨x, by rw [hpx, hxc]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨by rw [mul_assoc, hc_sq], by rw [← mul_assoc, ← mul_assoc, hp_sq]⟩

/-- **4-BLOCK PAIRWISE ORTHOGONALITY AND FULL SPANNING THEOREM
(`peirce_fourBlock_pairwise_ortho_and_span`)**:
The blocks `B₁₁, B₁₂, B₂₁, B₂₂` are pairwise `starInner`-orthogonal, `R = B₁₁ ⊔ B₁₂`,
`R⊥ = B₂₁ ⊔ B₂₂`, `L = B₁₁ ⊔ B₂₁`, and `B₁₁ ⊔ B₁₂ ⊔ B₂₁ ⊔ B₂₂ = ⊤`! -/
theorem peirce_fourBlock_pairwise_ortho_and_span :
    (∀ x ∈ A.peirce11, ∀ y ∈ A.peirce12, A.starInner x y = 0) ∧
    (∀ x ∈ A.peirce11, ∀ y ∈ A.peirce21, A.starInner x y = 0) ∧
    (∀ x ∈ A.peirce11, ∀ y ∈ A.peirce22, A.starInner x y = 0) ∧
    (∀ x ∈ A.peirce12, ∀ y ∈ A.peirce21, A.starInner x y = 0) ∧
    (∀ x ∈ A.peirce12, ∀ y ∈ A.peirce22, A.starInner x y = 0) ∧
    (∀ x ∈ A.peirce21, ∀ y ∈ A.peirce22, A.starInner x y = 0) ∧
    A.peirce11 ⊔ A.peirce12 = A.rightIdeal ∧
    A.peirce21 ⊔ A.peirce22 = A.starOrtho A.rightIdeal ∧
    A.peirce11 ⊔ A.peirce21 = A.leftIdeal ∧
    (A.peirce11 ⊔ A.peirce12) ⊔ (A.peirce21 ⊔ A.peirce22) = ⊤ := by
  have hchar := A.peirce_fourBlock_characterization
  have hsum := A.coniveauIdempotent_add_phantomIdempotent
  have ho11_12 : ∀ x ∈ A.peirce11, ∀ y ∈ A.peirce12, A.starInner x y = 0 := fun x hx y hy ↦
    hy.2 x hx.1
  have ho11_21 : ∀ x ∈ A.peirce11, ∀ y ∈ A.peirce21, A.starInner x y = 0 := fun x hx y hy ↦
    hy.2 x hx.2
  have ho11_22 : ∀ x ∈ A.peirce11, ∀ y ∈ A.peirce22, A.starInner x y = 0 := fun x hx y hy ↦
    hy x (Submodule.mem_sup_right hx.2)
  have ho12_21 : ∀ x ∈ A.peirce12, ∀ y ∈ A.peirce21, A.starInner x y = 0 := fun x hx y hy ↦
    hy.2 x hx.1
  have ho12_22 : ∀ x ∈ A.peirce12, ∀ y ∈ A.peirce22, A.starInner x y = 0 := fun x hx y hy ↦
    hy x (Submodule.mem_sup_right hx.1)
  have ho21_22 : ∀ x ∈ A.peirce21, ∀ y ∈ A.peirce22, A.starInner x y = 0 := fun x hx y hy ↦
    hy x (Submodule.mem_sup_left hx.1)
  have hR_eq : A.peirce11 ⊔ A.peirce12 = A.rightIdeal := by
    apply le_antisymm
    · exact sup_le (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.1)
    · intro x hx
      have hcx := (A.mem_rightIdeal_iff_coniveauIdempotent_mul x).mp hx
      have hsplit : x = A.coniveauIdempotent * x * A.coniveauIdempotent +
          A.coniveauIdempotent * x * A.phantomIdempotent := by
        rw [← mul_add, hsum, mul_one, hcx]
      rw [hsplit]
      exact Submodule.add_mem_sup ((hchar.1 _).mpr ⟨x, rfl⟩) ((hchar.2.1 _).mpr ⟨x, rfl⟩)
  have hRo_eq : A.peirce21 ⊔ A.peirce22 = A.starOrtho A.rightIdeal := by
    apply le_antisymm
    · refine sup_le (fun _ hx ↦ hx.2) (fun p hp r hr ↦ hp r (Submodule.mem_sup_right hr))
    · intro x hx
      have hpx := (A.mem_starOrtho_rightIdeal_iff_phantomIdempotent_mul x).mp hx
      have hsplit : x = A.phantomIdempotent * x * A.coniveauIdempotent +
          A.phantomIdempotent * x * A.phantomIdempotent := by
        rw [← mul_add, hsum, mul_one, hpx]
      rw [hsplit]
      exact Submodule.add_mem_sup ((hchar.2.2.1 _).mpr ⟨x, rfl⟩) ((hchar.2.2.2 _).mpr ⟨x, rfl⟩)
  have hL_eq : A.peirce11 ⊔ A.peirce21 = A.leftIdeal := by
    apply le_antisymm
    · exact sup_le (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
    · intro x hx
      have hxc := (A.mem_leftIdeal_iff_mul_coniveauIdempotent x).mp hx
      have hsplit : x = A.coniveauIdempotent * x * A.coniveauIdempotent +
          A.phantomIdempotent * x * A.coniveauIdempotent := by
        rw [← add_mul, ← add_mul, hsum, one_mul, hxc]
      rw [hsplit]
      exact Submodule.add_mem_sup ((hchar.1 _).mpr ⟨x, rfl⟩) ((hchar.2.2.1 _).mpr ⟨x, rfl⟩)
  have htop : (A.peirce11 ⊔ A.peirce12) ⊔ (A.peirce21 ⊔ A.peirce22) = ⊤ := by
    rw [hR_eq, hRo_eq]
    exact (A.isCompl_starOrtho A.rightIdeal).sup_eq_top
  exact ⟨ho11_12, ho11_21, ho11_22, ho12_21, ho12_22, ho21_22, hR_eq, hRo_eq, hL_eq, htop⟩

/-- **EXACT 4-BLOCK PEIRCE DIMENSION IDENTITY (`peirce_fourBlock_finrank_eq`)**:
`dim_ℚ(Hdg) = dim_ℚ(L ⊓ R) + 2 · dim_ℚ(R ⊓ L⊥) + dim_ℚ(P)`! -/
theorem peirce_fourBlock_finrank_eq :
    Module.finrank ℚ A.hdgSub =
      Module.finrank ℚ A.peirce11 + 2 * Module.finrank ℚ A.peirce12 +
        Module.finrank ℚ A.phantomSector := by
  have hp := A.peirce_fourBlock_pairwise_ortho_and_span
  have hchar := A.peirce_fourBlock_characterization
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, hc_star⟩, _, _, _, _⟩
  -- `hdgStar` gives a linear equivalence `peirce12 ≃ₗ[ℚ] peirce21`:
  have h12_to_21 : ∀ x ∈ A.peirce12, A.hdgStar x ∈ A.peirce21 := by
    intro x hx
    rcases (hchar.2.1 x).mp hx with ⟨a, rfl⟩
    refine (hchar.2.2.1 _).mpr ⟨A.hdgStar a, ?_⟩
    rw [A.hdgStar_mul, A.hdgStar_mul, hp_star, hc_star, mul_assoc]
  have h21_to_12 : ∀ x ∈ A.peirce21, A.hdgStar x ∈ A.peirce12 := by
    intro x hx
    rcases (hchar.2.2.1 x).mp hx with ⟨a, rfl⟩
    refine (hchar.2.1 _).mpr ⟨A.hdgStar a, ?_⟩
    rw [A.hdgStar_mul, A.hdgStar_mul, hp_star, hc_star, mul_assoc]
  let e12 : A.peirce12 ≃ₗ[ℚ] A.peirce21 :=
    { toFun := fun x ↦ ⟨A.hdgStar x.val, h12_to_21 x.val x.prop⟩
      invFun := fun y ↦ ⟨A.hdgStar y.val, h21_to_12 y.val y.prop⟩
      map_add' := fun x y ↦ Subtype.ext (A.hdgStar.map_add x.val y.val)
      map_smul' := fun q x ↦ Subtype.ext (A.hdgStar.map_smul q x.val)
      left_inv := fun x ↦ Subtype.ext (A.hdgStar_involutive x.val)
      right_inv := fun y ↦ Subtype.ext (A.hdgStar_involutive y.val) }
  have hdim_21 : Module.finrank ℚ A.peirce21 = Module.finrank ℚ A.peirce12 :=
    e12.symm.finrank_eq
  have hdisj1 : Disjoint A.peirce11 A.peirce12 := by
    rw [Submodule.disjoint_def]
    intro x h1 h2
    exact (A.starInner_self_eq_zero_iff x).mp (hp.1 x h1 x h2)
  have hdisj2 : Disjoint A.peirce21 A.peirce22 := by
    rw [Submodule.disjoint_def]
    intro x h1 h2
    exact (A.starInner_self_eq_zero_iff x).mp (hp.2.2.2.2.2.1 x h1 x h2)
  have hdim_R : Module.finrank ℚ A.rightIdeal =
      Module.finrank ℚ A.peirce11 + Module.finrank ℚ A.peirce12 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A.peirce11 A.peirce12
    rw [hp.2.2.2.2.2.2.1, hdisj1.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hdim_Ro : Module.finrank ℚ (A.starOrtho A.rightIdeal) =
      Module.finrank ℚ A.peirce21 + Module.finrank ℚ A.peirce22 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A.peirce21 A.peirce22
    rw [hp.2.2.2.2.2.2.2.1, hdisj2.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hcompl := A.isCompl_starOrtho A.rightIdeal
  have hdim_top := Submodule.finrank_sup_add_finrank_inf_eq A.rightIdeal (A.starOrtho A.rightIdeal)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    hdim_R, hdim_Ro, hdim_21] at hdim_top
  change _ = _ + 2 * _ + Module.finrank ℚ A.peirce22
  omega

/-- **TWO-SIDED IDEAL 5-WAY FULL EQUIVALENCE (`rightIdeal_twoSided_iff_five_equiv`)**:
The following 5 conditions are **MUTUALLY EQUIVALENT**:
1. `R` is a two-sided ideal (`∀ a r, r ∈ R → a * r ∈ R`),
2. `L = R`,
3. `R ⊓ L⊥ = ⊥` (`peirce12 = ⊥`),
4. `e_Ph` is central (`∀ x, x * e_Ph = e_Ph * x`),
5. `e_con` is central (`∀ x, x * e_con = e_con * x`)! -/
theorem rightIdeal_twoSided_iff_five_equiv :
    (∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal) ↔
      A.leftIdeal = A.rightIdeal ∧
    ((∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal) ↔
      A.peirce12 = ⊥) ∧
    ((∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal) ↔
      ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x) ∧
    ((∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal) ↔
      ∀ x : A.hdgSub, x * A.coniveauIdempotent = A.coniveauIdempotent * x) := by
  let P1 := ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal
  let P2 := A.leftIdeal = A.rightIdeal
  let P3 := A.peirce12 = ⊥
  let P4 := ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x
  let P5 := ∀ x : A.hdgSub, x * A.coniveauIdempotent = A.coniveauIdempotent * x
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, hc_star⟩, ⟨_, _, hpc, hcp⟩, _, _, ⟨hc_R, _⟩⟩
  have hsum := A.coniveauIdempotent_add_phantomIdempotent
  have h15 : P1 → P5 := by
    intro h2s x
    have hxc : A.coniveauIdempotent * (x * A.coniveauIdempotent) = x * A.coniveauIdempotent :=
      (A.mem_rightIdeal_iff_coniveauIdempotent_mul _).mp (h2s x hc_R)
    have hxc' : A.coniveauIdempotent * (A.hdgStar x * A.coniveauIdempotent) =
        A.hdgStar x * A.coniveauIdempotent :=
      (A.mem_rightIdeal_iff_coniveauIdempotent_mul _).mp (h2s (A.hdgStar x) hc_R)
    have hst := congrArg A.hdgStar hxc'
    rw [A.hdgStar_mul, A.hdgStar_mul, hc_star, A.hdgStar_involutive, mul_assoc] at hst
    exact hxc.symm.trans hst
  have h54 : P5 → P4 := by
    intro h5 x
    have hp_eq : A.phantomIdempotent = 1 - A.coniveauIdempotent :=
      eq_sub_of_add_eq' hsum
    rw [hp_eq, mul_sub, sub_mul, mul_one, one_mul, h5 x]
  have h43 : P4 → P3 := by
    intro h4
    dsimp only [P3]
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases (A.peirce_fourBlock_characterization.2.1 x).mp hx with ⟨a, rfl⟩
    rw [mul_assoc, h4 a, ← mul_assoc, hcp, zero_mul]
  have h32 : P3 → P2 := by
    intro h3
    dsimp only [P2]
    have hp := A.peirce_fourBlock_pairwise_ortho_and_span
    have h21_bot : A.peirce21 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rcases (A.peirce_fourBlock_characterization.2.2.1 y).mp hy with ⟨a, rfl⟩
      have hst_mem : A.hdgStar (A.phantomIdempotent * a * A.coniveauIdempotent) ∈ A.peirce12 := by
        refine (A.peirce_fourBlock_characterization.2.1 _).mpr ⟨A.hdgStar a, ?_⟩
        rw [A.hdgStar_mul, A.hdgStar_mul, hc_star, hp_star, mul_assoc]
      rw [h3, Submodule.mem_bot] at hst_mem
      have h0 := congrArg A.hdgStar hst_mem
      rwa [A.hdgStar_involutive, map_zero] at h0
    have hR : A.rightIdeal = A.peirce11 := by
      rw [← hp.2.2.2.2.2.2.1, h3, sup_bot_eq]
    have hL : A.leftIdeal = A.peirce11 := by
      rw [← hp.2.2.2.2.2.2.2.2.1, h21_bot, sup_bot_eq]
    rw [hL, hR]
  have h21 : P2 → P1 := by
    intro h2 a r hr
    rw [← h2] at hr ⊢
    exact A.leftIdeal_mul_left a hr
  exact ⟨fun h1 ↦ ⟨h32 (h43 (h54 (h15 h1))), ⟨fun _ ↦ h43 (h54 (h15 h1)), fun _ ↦ h1⟩,
      ⟨fun _ ↦ h54 (h15 h1), fun _ ↦ h1⟩, ⟨fun _ ↦ h15 h1, fun _ ↦ h1⟩⟩,
    fun h ↦ h21 h.1⟩

end PeirceFourBlock

-- === SECTION 3: Central vs. Bridgeable Phantom, Symmetry Collapse & Cauchy–Schwarz ===

section CentralVsBridgeablePhantom

/-- Smallest two-sided ideal generated by `R`: `J := span_ℚ { a * r | a ∈ Hdg, r ∈ R }`. -/
def twoSidedConiveauIdeal : Submodule ℚ A.hdgSub :=
  Submodule.span ℚ {x : A.hdgSub | ∃ (a r : A.hdgSub), r ∈ A.rightIdeal ∧ x = a * r}

lemma rightIdeal_le_twoSidedConiveauIdeal : A.rightIdeal ≤ A.twoSidedConiveauIdeal := by
  intro r hr
  exact Submodule.subset_span ⟨1, r, hr, (one_mul r).symm⟩

lemma twoSidedConiveauIdeal_mul_right {x : A.hdgSub} (b : A.hdgSub)
    (hx : x ∈ A.twoSidedConiveauIdeal) : x * b ∈ A.twoSidedConiveauIdeal := by
  refine Submodule.span_induction (p := fun y _ ↦ y * b ∈ A.twoSidedConiveauIdeal)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, r, hr, rfl⟩
    rw [mul_assoc]
    exact Submodule.subset_span ⟨a, r * b, A.rightIdeal_mul_right b hr, rfl⟩
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu

lemma twoSidedConiveauIdeal_mul_left (b : A.hdgSub) {x : A.hdgSub}
    (hx : x ∈ A.twoSidedConiveauIdeal) : b * x ∈ A.twoSidedConiveauIdeal := by
  refine Submodule.span_induction (p := fun y _ ↦ b * y ∈ A.twoSidedConiveauIdeal)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, r, hr, rfl⟩
    rw [← mul_assoc]
    exact Submodule.subset_span ⟨b * a, r, hr, rfl⟩
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu

/-- Central coniveau projection idempotent `z_con` of the two-sided ideal `J = Hdg · R`. -/
def centralConiveauIdempotent : A.hdgSub :=
  A.rightIdealProj A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right

/-- **CENTRAL PHANTOM IDEMPOTENT (`z_Ph := 1 - z_con`)**:
The purely central phantom kernel completely invisible to the two-sided coniveau ideal (`Hdg · R`). -/
def centralPhantomIdempotent : A.hdgSub :=
  1 - A.centralConiveauIdempotent

/-- **BRIDGEABLE PHANTOM IDEMPOTENT (`e_br := e_Ph - z_Ph`)**:
The phantom remaining inside the two-sided ideal `Hdg · R`, arising solely from left-right asymmetry. -/
def bridgeablePhantomIdempotent : A.hdgSub :=
  A.phantomIdempotent - A.centralPhantomIdempotent

/-- **CENTRAL vs. BRIDGEABLE PHANTOM DECOMPOSITION THEOREM
(`central_and_bridgeable_phantom_decomp`)**:
For every `ConiveauStarAlgebra`, `e_Ph = z_Ph + e_br`:
1. `z_Ph` and `e_br` are mutually orthogonal self-adjoint idempotents (`z_Ph * e_br = e_br * z_Ph = 0`);
2. `z_Ph` is **central** (`∀ x, x * z_Ph = z_Ph * x`);
3. `e_Ph = z_Ph + e_br` and `tr(e_Ph) = tr(z_Ph) + tr(e_br)` (`0 ≤ tr(z_Ph), 0 ≤ tr(e_br)`);
4. `e_br = 0 ↔ ∀ x, x * e_Ph = e_Ph * x` (the phantom is purely central);
5. `z_Ph = 0 ↔ 1 ∈ twoSidedConiveauIdeal`;
6. `e_Ph = 0 ↔ z_Ph = 0 ∧ e_br = 0`! -/
theorem central_and_bridgeable_phantom_decomp :
    let zP := A.centralPhantomIdempotent
    let eBr := A.bridgeablePhantomIdempotent
    (A.hdgStar zP = zP ∧ zP * zP = zP) ∧
    (A.hdgStar eBr = eBr ∧ eBr * eBr = eBr) ∧
    (zP * eBr = 0 ∧ eBr * zP = 0) ∧
    (∀ x : A.hdgSub, x * zP = zP * x) ∧
    (A.phantomIdempotent = zP + eBr ∧
      A.hdgTr A.phantomIdempotent = A.hdgTr zP + A.hdgTr eBr ∧
      0 ≤ A.hdgTr zP ∧ 0 ≤ A.hdgTr eBr) ∧
    (eBr = 0 ↔ ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x) ∧
    (zP = 0 ↔ (1 : A.hdgSub) ∈ A.twoSidedConiveauIdeal) ∧
    (A.phantomIdempotent = 0 ↔ zP = 0 ∧ eBr = 0) := by
  intro zP eBr
  let B := A.withRightIdeal A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right
  have hzP_eq : zP = B.phantomIdempotent := by
    change 1 - B.coniveauIdempotent = B.phantomIdempotent
    exact (eq_sub_of_add_eq' B.coniveauIdempotent_add_phantomIdempotent).symm
  rcases B.phantomIdempotent_properties with ⟨⟨hzP_star, hzC_star⟩, ⟨hzP_sq, hzC_sq, _, _⟩, _, _, _⟩
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, hc_star⟩, ⟨hp_sq, hc_sq, _, _⟩, _, _, _⟩
  have hord := A.rightIdeal_proj_order_iff A.rightIdeal A.twoSidedConiveauIdeal
    A.rightIdeal_mul_right A.twoSidedConiveauIdeal_mul_right
  have hcz : A.coniveauIdempotent * A.centralConiveauIdempotent = A.coniveauIdempotent :=
    hord.1.mp A.rightIdeal_le_twoSidedConiveauIdeal
  have hzc : A.centralConiveauIdempotent * A.coniveauIdempotent = A.coniveauIdempotent :=
    hord.2.1.mp A.rightIdeal_le_twoSidedConiveauIdeal
  have hp_eq : A.phantomIdempotent = 1 - A.coniveauIdempotent :=
    eq_sub_of_add_eq' A.coniveauIdempotent_add_phantomIdempotent
  have hzP_mul_p : zP * A.phantomIdempotent = zP := by
    change (1 - A.centralConiveauIdempotent) * A.phantomIdempotent =
      1 - A.centralConiveauIdempotent
    rw [hp_eq, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hzc]; abel
  have hp_mul_zP : A.phantomIdempotent * zP = zP := by
    change A.phantomIdempotent * (1 - A.centralConiveauIdempotent) =
      1 - A.centralConiveauIdempotent
    rw [hp_eq, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hcz]; abel
  have hzP_star' : A.hdgStar zP = zP := by rw [hzP_eq]; exact hzP_star
  have hzP_sq' : zP * zP = zP := by rw [hzP_eq]; exact hzP_sq
  have heBr_star : A.hdgStar eBr = eBr := by
    change A.hdgStar (A.phantomIdempotent - zP) = A.phantomIdempotent - zP
    rw [map_sub, hp_star, hzP_star']
  have heBr_sq : eBr * eBr = eBr := by
    change (A.phantomIdempotent - zP) * (A.phantomIdempotent - zP) = A.phantomIdempotent - zP
    rw [sub_mul, mul_sub, mul_sub, hp_sq, hp_mul_zP, hzP_mul_p, hzP_sq']; abel
  have hortho1 : zP * eBr = 0 := by
    change zP * (A.phantomIdempotent - zP) = 0
    rw [mul_sub, hzP_mul_p, hzP_sq', sub_self]
  have hortho2 : eBr * zP = 0 := by
    change (A.phantomIdempotent - zP) * zP = 0
    rw [sub_mul, hp_mul_zP, hzP_sq', sub_self]
  have hzP_central : ∀ x : A.hdgSub, x * zP = zP * x := by
    have h5 := (B.rightIdeal_twoSided_iff_five_equiv.mp A.twoSidedConiveauIdeal_mul_left).2.2.1.mp
      A.twoSidedConiveauIdeal_mul_left
    intro x; rw [hzP_eq]; exact h5 x
  have hadd : A.phantomIdempotent = zP + eBr := by
    change A.phantomIdempotent = zP + (A.phantomIdempotent - zP); abel
  have htr_add : A.hdgTr A.phantomIdempotent = A.hdgTr zP + A.hdgTr eBr := by
    conv_lhs => rw [hadd]
    exact map_add _ _ _
  have hzP_nn : 0 ≤ A.hdgTr zP := by
    have h := A.starInner_nonneg zP
    change 0 ≤ A.hdgTr (A.hdgStar zP * zP) at h
    rwa [hzP_star', hzP_sq'] at h
  have heBr_nn : 0 ≤ A.hdgTr eBr := by
    have h := A.starInner_nonneg eBr
    change 0 ≤ A.hdgTr (A.hdgStar eBr * eBr) at h
    rwa [heBr_star, heBr_sq] at h
  have heBr_zero_iff : eBr = 0 ↔
      ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x := by
    constructor
    · intro h0 x
      have hpz : A.phantomIdempotent = zP := by rw [hadd, h0, add_zero]
      rw [hpz]; exact hzP_central x
    · intro hcent
      have h2s : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal := by
        intro a r hr
        have hcx : A.coniveauIdempotent * a = a * A.coniveauIdempotent := by
          have h1 := hcent a
          rw [hp_eq, mul_sub, sub_mul, mul_one, one_mul] at h1
          have h2 := congrArg (fun t ↦ a - t) h1
          simpa only [sub_sub_cancel] using h2.symm
        rw [A.mem_rightIdeal_iff_coniveauIdempotent_mul] at hr ⊢
        rw [← mul_assoc, hcx, mul_assoc, hr]
      have hJ_le : A.twoSidedConiveauIdeal ≤ A.rightIdeal := by
        rw [twoSidedConiveauIdeal, Submodule.span_le]
        rintro _ ⟨a, r, hr, rfl⟩
        exact h2s a hr
      have hJ_eq : A.twoSidedConiveauIdeal = A.rightIdeal :=
        le_antisymm hJ_le A.rightIdeal_le_twoSidedConiveauIdeal
      have hzc_eq : A.centralConiveauIdempotent = A.coniveauIdempotent := by
        have hs := A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right
        have hsJ := A.rightIdealProj_spec A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right
        exact hs.2.2.2.2.2.2 A.centralConiveauIdempotent hsJ.1 hsJ.2.1 (fun x ↦ by
          rw [← hJ_eq]; exact hsJ.2.2.2.2.1 x)
      have hzP_p : zP = A.phantomIdempotent := by
        change 1 - A.centralConiveauIdempotent = A.phantomIdempotent
        rw [hzc_eq, ← hp_eq]
      change A.phantomIdempotent - zP = 0
      rw [hzP_p, sub_self]
  have hzP_zero_iff : zP = 0 ↔ (1 : A.hdgSub) ∈ A.twoSidedConiveauIdeal := by
    rw [hzP_eq]
    exact B.phantomSector_eq_bot_iff.2.2.1
  have hboth : A.phantomIdempotent = 0 ↔ zP = 0 ∧ eBr = 0 := by
    constructor
    · intro h0
      have htr0 : A.hdgTr A.phantomIdempotent = 0 := by rw [h0, map_zero]
      rw [htr_add] at htr0
      have hz0 : A.hdgTr zP = 0 := by linarith
      have hb0 : A.hdgTr eBr = 0 := by linarith
      refine ⟨(A.starInner_self_eq_zero_iff zP).mp ?_, (A.starInner_self_eq_zero_iff eBr).mp ?_⟩
      · change A.hdgTr (A.hdgStar zP * zP) = 0; rwa [hzP_star', hzP_sq']
      · change A.hdgTr (A.hdgStar eBr * eBr) = 0; rwa [heBr_star, heBr_sq]
    · rintro ⟨h1, h2⟩; rw [hadd, h1, h2, add_zero]
  exact ⟨⟨hzP_star', hzP_sq'⟩, ⟨heBr_star, heBr_sq⟩, ⟨hortho1, hortho2⟩, hzP_central,
    ⟨hadd, htr_add, hzP_nn, heBr_nn⟩, heBr_zero_iff, hzP_zero_iff, hboth⟩

/-- **SYMMETRY-ENHANCED PHANTOM COLLAPSE THEOREM
(`phantom_vanishes_of_leftInvariant_subalg_generates_unit`)**:
If a subalgebra `S ≤ A.hdgSub` preserves the right ideal from the left (`∀ s ∈ S, ∀ r ∈ R, s * r ∈ R`) and
`span_ℚ { s * r | s ∈ S, r ∈ R }` contains a right-invertible element (or `1` directly),
then **the phantom sector collapses completely**: `e_Ph = 0`, `P = ⊥`, `R = ⊤`! -/
theorem phantom_vanishes_of_leftInvariant_subalg_generates_unit
    (S : Subalgebra ℚ A.hdgSub)
    (hInv : ∀ s ∈ S, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal)
    (hUnit : ∃ x ∈ Submodule.span ℚ
      {y : A.hdgSub | ∃ s ∈ S, ∃ r ∈ A.rightIdeal, y = s * r},
      ∃ u : A.hdgSub, x * u = 1) :
    A.phantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧ A.rightIdeal = ⊤ := by
  have hle : Submodule.span ℚ
      {y : A.hdgSub | ∃ s ∈ S, ∃ r ∈ A.rightIdeal, y = s * r} ≤ A.rightIdeal := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, r, hr, rfl⟩
    exact hInv s hs r hr
  rcases hUnit with ⟨x, hx, u, hxu⟩
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    rw [← hxu]
    exact A.rightIdeal_mul_right u (hle hx)
  have hbot := A.phantomSector_eq_bot_iff
  have he0 : A.phantomIdempotent = 0 := hbot.2.2.1.mpr h1R
  exact ⟨he0, hbot.1.mpr he0, hbot.2.2.2.1.mp h1R⟩

/-- **SIMPLE ALGEBRA TWO-SIDED IDEAL DICHOTOMY (`phantom_eq_bot_of_simple_twoSided_ne_bot`)**:
If `A.hdgSub` is a simple algebra (having only `⊥` and `⊤` as two-sided ideals) and `R ≠ ⊥` is two-sided, then
`P = ⊥` and `e_Ph = 0`! -/
theorem phantom_eq_bot_of_simple_twoSided_ne_bot
    (hSimple : ∀ I : Submodule ℚ A.hdgSub,
      (∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ I → a * r ∈ I) →
      (∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I → r * a ∈ I) →
      I = ⊥ ∨ I = ⊤)
    (hTwoSided : ∀ (a : A.hdgSub) {r : A.hdgSub}, r ∈ A.rightIdeal → a * r ∈ A.rightIdeal)
    (hNe : A.rightIdeal ≠ ⊥) :
    A.phantomIdempotent = 0 ∧ A.phantomSector = ⊥ := by
  rcases hSimple A.rightIdeal hTwoSided A.rightIdeal_mul_right with hbot | htop
  · exact absurd hbot hNe
  · have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by rw [htop]; trivial
    have he0 := A.phantomSector_eq_bot_iff.2.2.1.mpr h1R
    exact ⟨he0, A.phantomSector_eq_bot_iff.1.mpr he0⟩

/-- **CAUCHY–SCHWARZ INEQUALITY (`starInner_cauchy_schwarz`)**:
For every `x, y ∈ A.hdgSub`, `⟨x, y⟩² ≤ ⟨x, x⟩ · ⟨y, y⟩`. -/
theorem starInner_cauchy_schwarz (x y : A.hdgSub) :
    (A.starInner x y) ^ 2 ≤ A.starInner x x * A.starInner y y := by
  by_cases hy : y = 0
  · subst hy; simp [A.starInner_zero_right]
  · have hyy : 0 < A.starInner y y := A.starInner_pos_of_ne_zero hy
    let t : ℚ := A.starInner x y / A.starInner y y
    have hnn := A.starInner_nonneg (x - t • y)
    have hexp : A.starInner (x - t • y) (x - t • y) =
        A.starInner x x - (A.starInner x y) ^ 2 / A.starInner y y := by
      have hsub_l : ∀ u v w : A.hdgSub, A.starInner (u - v) w =
          A.starInner u w - A.starInner v w := fun u v w ↦ by
        rw [sub_eq_add_neg, A.starInner_add_left, ← neg_one_smul ℚ v,
          A.starInner_smul_left]; ring
      have hsub_r : ∀ u v w : A.hdgSub, A.starInner u (v - w) =
          A.starInner u v - A.starInner u w := fun u v w ↦ by
        rw [A.starInner_symm, hsub_l, A.starInner_symm v u, A.starInner_symm w u]
      rw [hsub_l, hsub_r, hsub_r, A.starInner_smul_left, A.starInner_smul_right,
        A.starInner_smul_left, A.starInner_smul_right, A.starInner_symm y x]
      dsimp only [t]
      field_simp [hyy.ne']
      ring
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hnn) (le_of_lt hyy)
    rwa [div_mul_cancel₀ _ hyy.ne'] at hmul

/-- **PHANTOM TRACE UPPER BOUND (`phantomTrace_sq_le_trace_mul_norm`)**:
For every `x ∈ A.hdgSub`, `tr(e_Ph · x)² ≤ tr(e_Ph) · tr(x⋆ · x)`. -/
theorem phantomTrace_sq_le_trace_mul_norm (x : A.hdgSub) :
    (A.hdgTr (A.phantomIdempotent * x)) ^ 2 ≤
      A.hdgTr A.phantomIdempotent * A.starInner x x := by
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, _⟩, ⟨hp_sq, _, _, _⟩, _, _, _⟩
  have hcs := A.starInner_cauchy_schwarz A.phantomIdempotent x
  have h1 : A.starInner A.phantomIdempotent x = A.hdgTr (A.phantomIdempotent * x) := by
    change A.hdgTr (A.hdgStar A.phantomIdempotent * x) = _
    rw [hp_star]
  have h2 : A.starInner A.phantomIdempotent A.phantomIdempotent = A.hdgTr A.phantomIdempotent := by
    change A.hdgTr (A.hdgStar A.phantomIdempotent * A.phantomIdempotent) = _
    rw [hp_star, hp_sq]
  rwa [h1, h2] at hcs

end CentralVsBridgeablePhantom

-- === SECTION 4: Categorical & Künneth Algebraic Operations (prod, tensorProd, corner, Hom) ===

section CategoricalAndKunnethOps

/-- **DIRECT PRODUCT (`ConiveauStarAlgebra.prod`)**:
`A × B` becomes a `ConiveauStarAlgebra` with componentwise involution, sum trace `tr(a, b) = tr_A(a) + tr_B(b)`, and right ideal
`R_A × R_B`. -/
def prod (A B : ConiveauStarAlgebra.{u}) : ConiveauStarAlgebra.{u} where
  carrier := A.carrier × B.carrier
  starOp :=
    { toFun := fun x ↦ (A.starOp x.1, B.starOp x.2)
      map_add' := fun x y ↦ Prod.ext (A.starOp.map_add x.1 y.1) (B.starOp.map_add x.2 y.2)
      map_smul' := fun q x ↦ Prod.ext (A.starOp.map_smul q x.1) (B.starOp.map_smul q x.2) }
  star_one := Prod.ext A.star_one B.star_one
  star_mul := fun x y ↦ Prod.ext (A.star_mul x.1 y.1) (B.star_mul x.2 y.2)
  star_involutive := fun x ↦ Prod.ext (A.star_involutive x.1) (B.star_involutive x.2)
  tr :=
    { toFun := fun x ↦ A.tr x.1 + B.tr x.2
      map_add' := fun x y ↦ by rw [Prod.fst_add, Prod.snd_add, map_add, map_add]; ring
      map_smul' := fun q x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  tr_mul_comm := fun x y ↦ by
    change A.tr (x.1 * y.1) + B.tr (x.2 * y.2) = A.tr (y.1 * x.1) + B.tr (y.2 * x.2)
    rw [A.tr_mul_comm, B.tr_mul_comm]
  tr_star := fun x ↦ by
    change A.tr (A.starOp x.1) + B.tr (B.starOp x.2) = A.tr x.1 + B.tr x.2
    rw [A.tr_star, B.tr_star]
  hdgSub := A.hdgSub.prod B.hdgSub
  hdg_star_closed := fun {x} hx ↦ ⟨A.hdg_star_closed hx.1, B.hdg_star_closed hx.2⟩
  tr_pos_def := fun {x} hx hne ↦ by
    change 0 < A.tr (A.starOp x.1 * x.1) + B.tr (B.starOp x.2 * x.2)
    have hnn1 : 0 ≤ A.tr (A.starOp x.1 * x.1) := A.starInner_nonneg ⟨x.1, hx.1⟩
    have hnn2 : 0 ≤ B.tr (B.starOp x.2 * x.2) := B.starInner_nonneg ⟨x.2, hx.2⟩
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 ↦ hne (Prod.ext h1 h2)
      linarith [B.tr_pos_def hx.2 h2]
    · linarith [A.tr_pos_def hx.1 h1]
  rightIdeal :=
    { carrier := {x | (⟨x.val.1, x.prop.1⟩ : A.hdgSub) ∈ A.rightIdeal ∧
        (⟨x.val.2, x.prop.2⟩ : B.hdgSub) ∈ B.rightIdeal}
      add_mem' := fun {_ _} hx hy ↦ ⟨A.rightIdeal.add_mem hx.1 hy.1, B.rightIdeal.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨A.rightIdeal.zero_mem, B.rightIdeal.zero_mem⟩
      smul_mem' := fun q {_} hx ↦ ⟨A.rightIdeal.smul_mem q hx.1, B.rightIdeal.smul_mem q hx.2⟩ }
  rightIdeal_mul_right := fun {r} a hr ↦
    ⟨A.rightIdeal_mul_right ⟨a.val.1, a.prop.1⟩ hr.1,
     B.rightIdeal_mul_right ⟨a.val.2, a.prop.2⟩ hr.2⟩

/-- **DIRECT PRODUCT PHANTOM ADDITIVITY (`prod_phantom_iff`)**:
`e_Ph(A × B) = (e_Ph(A), e_Ph(B))`, `tr(e_Ph(A × B)) = tr(e_Ph(A)) + tr(e_Ph(B))`, and
`P(A × B) = ⊥ ↔ P(A) = ⊥ ∧ P(B) = ⊥`! -/
theorem prod_phantom_iff (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.prod A B
    (AB.phantomIdempotent.val = (A.phantomIdempotent.val, B.phantomIdempotent.val)) ∧
    AB.hdgTr AB.phantomIdempotent = A.hdgTr A.phantomIdempotent + B.hdgTr B.phantomIdempotent ∧
    (AB.phantomSector = ⊥ ↔ A.phantomSector = ⊥ ∧ B.phantomSector = ⊥) := by
  intro AB
  let eCon : AB.hdgSub :=
    ⟨(A.coniveauIdempotent.val, B.coniveauIdempotent.val),
      ⟨A.coniveauIdempotent.prop, B.coniveauIdempotent.prop⟩⟩
  let ePh : AB.hdgSub :=
    ⟨(A.phantomIdempotent.val, B.phantomIdempotent.val),
      ⟨A.phantomIdempotent.prop, B.phantomIdempotent.prop⟩⟩
  have hsum : eCon + ePh = 1 := Subtype.ext (Prod.ext
    (congrArg Subtype.val A.coniveauIdempotent_add_phantomIdempotent)
    (congrArg Subtype.val B.coniveauIdempotent_add_phantomIdempotent))
  have hc_R : eCon ∈ AB.rightIdeal :=
    ⟨A.phantomIdempotent_properties.2.2.2.2.1, B.phantomIdempotent_properties.2.2.2.2.1⟩
  have hp_P : ePh ∈ AB.phantomSector := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [AB.starInner_add_left]
    have hl' := (AB.mem_leftIdeal_iff l).mp hl
    have h1 : AB.starInner l ePh = 0 := by
      have ha := A.phantomIdempotent_mem_phantomSector
        ⟨l.val.1, l.prop.1⟩ (Submodule.mem_sup_left ((A.mem_leftIdeal_iff _).mpr hl'.1))
      have hb := B.phantomIdempotent_mem_phantomSector
        ⟨l.val.2, l.prop.2⟩ (Submodule.mem_sup_left ((B.mem_leftIdeal_iff _).mpr hl'.2))
      change A.starInner ⟨l.val.1, l.prop.1⟩ A.phantomIdempotent +
        B.starInner ⟨l.val.2, l.prop.2⟩ B.phantomIdempotent = 0
      rw [ha, hb, add_zero]
    have h2 : AB.starInner r ePh = 0 := by
      have ha := A.phantomIdempotent_mem_phantomSector
        ⟨r.val.1, r.prop.1⟩ (Submodule.mem_sup_right hr.1)
      have hb := B.phantomIdempotent_mem_phantomSector
        ⟨r.val.2, r.prop.2⟩ (Submodule.mem_sup_right hr.2)
      change A.starInner ⟨r.val.1, r.prop.1⟩ A.phantomIdempotent +
        B.starInner ⟨r.val.2, r.prop.2⟩ B.phantomIdempotent = 0
      rw [ha, hb, add_zero]
    rw [h1, h2, add_zero]
  have hp_eq : AB.phantomIdempotent = ePh := by
    have hdisj := (AB.isCompl_starOrtho AB.coniveauSum).disjoint
    have hdiff : AB.coniveauIdempotent - eCon = -(AB.phantomIdempotent - ePh) := by
      have h1 := AB.coniveauIdempotent_add_phantomIdempotent
      have h2 := congrArg₂ (· - ·) h1 hsum
      simp only [sub_self] at h2
      have h3 : (AB.coniveauIdempotent - eCon) + (AB.phantomIdempotent - ePh) = 0 := by
        rw [← h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hC : AB.coniveauIdempotent - eCon ∈ AB.coniveauSum :=
      Submodule.sub_mem _ AB.coniveauIdempotent_mem_coniveauSum (Submodule.mem_sup_right hc_R)
    have hP : AB.coniveauIdempotent - eCon ∈ AB.phantomSector := by
      rw [hdiff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ AB.phantomIdempotent_mem_phantomSector hp_P)
    have h0 := (Submodule.disjoint_def.mp hdisj) _ hC hP
    rw [h0] at hdiff
    exact sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  have hval : AB.phantomIdempotent.val = (A.phantomIdempotent.val, B.phantomIdempotent.val) :=
    congrArg Subtype.val hp_eq
  have htr : AB.hdgTr AB.phantomIdempotent =
      A.hdgTr A.phantomIdempotent + B.hdgTr B.phantomIdempotent := by
    rw [hp_eq]; rfl
  have hiff : AB.phantomSector = ⊥ ↔ A.phantomSector = ⊥ ∧ B.phantomSector = ⊥ := by
    rw [AB.phantomSector_eq_bot_iff.1, AB.phantomSector_eq_bot_iff.2.1,
      A.phantomSector_eq_bot_iff.1, A.phantomSector_eq_bot_iff.2.1,
      B.phantomSector_eq_bot_iff.1, B.phantomSector_eq_bot_iff.2.1, htr]
    have hA_nn := A.trace_unit_eq_coniveau_add_phantom.2.2.1
    have hB_nn := B.trace_unit_eq_coniveau_add_phantom.2.2.1
    constructor
    · intro h0; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hA0, hB0⟩; rw [hA0, hB0, add_zero]
  exact ⟨hval, htr, hiff⟩

/-- **EXISTENCE OF FINITE-DIMENSIONAL `starInner`-ORTHOGONAL BASIS (`exists_starOrtho_basis`)**:
Every subspace `W : Submodule ℚ A.hdgSub` has a finite nonzero `starInner`-orthogonal basis,
and every `w ∈ W` expands in this basis as an exact orthogonal projection sum. -/
theorem exists_starOrtho_basis (W : Submodule ℚ A.hdgSub) :
    ∃ (n : ℕ) (b : Fin n → A.hdgSub),
      (∀ i, b i ∈ W ∧ b i ≠ 0) ∧
      (∀ i j, i ≠ j → A.starInner (b i) (b j) = 0) ∧
      (∀ w ∈ W, w = ∑ i : Fin n, (A.starInner w (b i) / A.starInner (b i) (b i)) • b i) := by
  suffices h : ∀ (k : ℕ) (U : Submodule ℚ A.hdgSub), Module.finrank ℚ U = k →
      ∃ (b : Fin k → A.hdgSub),
        (∀ i, b i ∈ U ∧ b i ≠ 0) ∧
        (∀ i j, i ≠ j → A.starInner (b i) (b j) = 0) ∧
        (∀ w ∈ U, w = ∑ i : Fin k, (A.starInner w (b i) / A.starInner (b i) (b i)) • b i) by
    obtain ⟨b, hb⟩ := h (Module.finrank ℚ W) W rfl
    exact ⟨Module.finrank ℚ W, b, hb⟩
  intro k
  induction k with
  | zero =>
    intro U hU
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun w hw ↦ ?_⟩
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
    rw [hbot, Submodule.mem_bot] at hw
    simp [hw]
  | succ k ih =>
    intro U hU
    have hUne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hU; omega
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    have hvv : 0 < A.starInner v v := A.starInner_pos_of_ne_zero hv0
    let L : Submodule ℚ A.hdgSub := Submodule.span ℚ {v}
    let U' : Submodule ℚ A.hdgSub := U ⊓ A.starOrtho L
    have hL_le : L ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU)
    have hsup : L ⊔ U' = U := by
      apply le_antisymm (sup_le hL_le inf_le_left)
      intro w hw
      let c : ℚ := A.starInner w v / A.starInner v v
      have hw1 : c • v ∈ L := Submodule.smul_mem L c (Submodule.subset_span rfl)
      have hw2_U : w - c • v ∈ U := Submodule.sub_mem U hw (hL_le hw1)
      have hw2_O : w - c • v ∈ A.starOrtho L := by
        intro x hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
        rw [A.starInner_smul_left, sub_eq_add_neg, A.starInner_add_right,
          ← neg_one_smul ℚ (c • v), A.starInner_smul_right, A.starInner_smul_right,
          A.starInner_symm v w]
        dsimp only [c]
        field_simp [hvv.ne']
        ring
      have hsplit : w = c • v + (w - c • v) := (add_sub_cancel _ _).symm
      rw [hsplit]
      exact Submodule.add_mem_sup hw1 ⟨hw2_U, hw2_O⟩
    have hdisj : Disjoint L U' :=
      (A.isCompl_starOrtho L).disjoint.mono_right inf_le_right
    have hdimL : Module.finrank ℚ L = 1 := finrank_span_singleton hv0
    have hdimU' : Module.finrank ℚ U' = k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L U'
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hU, hdimL] at h
      omega
    obtain ⟨b', hb'_mem, hb'_ortho, hb'_exp⟩ := ih U' hdimU'
    refine ⟨Fin.cons v b', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hvU, hv0⟩ (fun j ↦ ⟨(hb'_mem j).1.1, (hb'_mem j).2⟩) i
    · intro i j hij
      refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
      · refine Fin.cases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_) j hij
        exact (hb'_mem j').1.2 v (Submodule.subset_span rfl)
      · refine Fin.cases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j hij
        · rw [A.starInner_symm]
          exact (hb'_mem i').1.2 v (Submodule.subset_span rfl)
        · exact hb'_ortho i' j' (fun h ↦ hij (congrArg Fin.succ h))
    · intro w hw
      let c : ℚ := A.starInner w v / A.starInner v v
      have hw'_U : w - c • v ∈ U' := by
        refine ⟨Submodule.sub_mem U hw (Submodule.smul_mem U c hvU), fun x hx ↦ ?_⟩
        rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
        rw [A.starInner_smul_left, sub_eq_add_neg, A.starInner_add_right,
          ← neg_one_smul ℚ (c • v), A.starInner_smul_right, A.starInner_smul_right,
          A.starInner_symm v w]
        dsimp only [c]; field_simp [hvv.ne']; ring
      have hexp' := hb'_exp (w - c • v) hw'_U
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hterm : ∀ j : Fin k, A.starInner (w - c • v) (b' j) = A.starInner w (b' j) := fun j ↦ by
        rw [sub_eq_add_neg, A.starInner_add_left, ← neg_one_smul ℚ (c • v),
          A.starInner_smul_left, A.starInner_smul_left]
        have hvj : A.starInner v (b' j) = 0 := (hb'_mem j).1.2 v (Submodule.subset_span rfl)
        rw [hvj]; ring
      simp_rw [hterm] at hexp'
      calc w = c • v + (w - c • v) := (add_sub_cancel _ _).symm
        _ = c • v + ∑ j : Fin k, (A.starInner w (b' j) / A.starInner (b' j) (b' j)) • b' j := by
          rw [hexp']

/-- Product embedding of `hdgSub` on `A ⊗_ℚ B`: `A.hdgSub ⊗ B.hdgSub →ₐ[ℚ] A.carrier ⊗ B.carrier`. -/
def tensorProdHdgMap (A B : ConiveauStarAlgebra.{u}) :
    A.hdgSub ⊗[ℚ] B.hdgSub →ₐ[ℚ] A.carrier ⊗[ℚ] B.carrier :=
  Algebra.TensorProduct.map A.hdgSub.val B.hdgSub.val

/-- Star involution `(a ⊗ b)⋆ = a⋆ ⊗ b⋆` on `A ⊗_ℚ B`. -/
def tensorProdStarOp (A B : ConiveauStarAlgebra.{u}) :
    A.carrier ⊗[ℚ] B.carrier →ₗ[ℚ] A.carrier ⊗[ℚ] B.carrier :=
  TensorProduct.map A.starOp B.starOp

/-- Multiplicative trace `tr(a ⊗ b) = tr_A(a) · tr_B(b)` on `A ⊗_ℚ B`. -/
def tensorProdTr (A B : ConiveauStarAlgebra.{u}) : A.carrier ⊗[ℚ] B.carrier →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℚ (fun a b ↦ A.tr a * B.tr b)
      (fun a₁ a₂ b ↦ by rw [map_add, add_mul])
      (fun q a b ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun a b₁ b₂ ↦ by rw [map_add, mul_add])
      (fun q a b ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring))

lemma tensorProdStarOp_tmul (A B : ConiveauStarAlgebra.{u}) (a : A.carrier) (b : B.carrier) :
    tensorProdStarOp A B (a ⊗ₜ[ℚ] b) = A.starOp a ⊗ₜ[ℚ] B.starOp b :=
  TensorProduct.map_tmul A.starOp B.starOp a b

lemma tensorProdTr_tmul (A B : ConiveauStarAlgebra.{u}) (a : A.carrier) (b : B.carrier) :
    tensorProdTr A B (a ⊗ₜ[ℚ] b) = A.tr a * B.tr b :=
  TensorProduct.lift.tmul a b

/-- **KÜNNETH TENSOR PRODUCT (`ConiveauStarAlgebra.tensorProd`)**:
The tensor product `A ⊗_ℚ B` of two `ConiveauStarAlgebra`s, equipped with the multiplicative trace `tr_A ⊗ tr_B` (positive
definite via orthogonal basis expansion!), `(a ⊗ b)⋆ = a⋆ ⊗ b⋆`, and right ideal
`R_{A ⊗ B} = (R_A ⊗ Hdg_B) ⊔ (Hdg_A ⊗ R_B)`, is again a `ConiveauStarAlgebra`! -/
def tensorProd (A B : ConiveauStarAlgebra.{u}) : ConiveauStarAlgebra.{u} where
  carrier := A.carrier ⊗[ℚ] B.carrier
  starOp := tensorProdStarOp A B
  star_one := by
    rw [Algebra.TensorProduct.one_def, tensorProdStarOp_tmul, A.star_one, B.star_one]
  star_mul := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorProdStarOp_tmul, tensorProdStarOp_tmul,
          tensorProdStarOp_tmul, A.star_mul, B.star_mul, Algebra.TensorProduct.tmul_mul_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, add_mul, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, mul_add, map_add, hx₁, hx₂]
  star_involutive := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tensorProdStarOp_tmul, tensorProdStarOp_tmul, A.star_involutive, B.star_involutive]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  tr := tensorProdTr A B
  tr_mul_comm := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          tensorProdTr_tmul, tensorProdTr_tmul, A.tr_mul_comm, B.tr_mul_comm]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, add_mul, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, mul_add, map_add, hx₁, hx₂]
  tr_star := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [tensorProdStarOp_tmul, tensorProdTr_tmul, tensorProdTr_tmul, A.tr_star,
        B.tr_star]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  hdgSub := (tensorProdHdgMap A B).range
  hdg_star_closed := fun {x} hx ↦ by
    rcases hx with ⟨w, rfl⟩
    refine ⟨TensorProduct.map A.hdgStar B.hdgStar w, ?_⟩
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      change (tensorProdHdgMap A B) (A.hdgStar a ⊗ₜ[ℚ] B.hdgStar b) =
        tensorProdStarOp A B ((tensorProdHdgMap A B) (a ⊗ₜ[ℚ] b))
      rw [tensorProdHdgMap, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        tensorProdStarOp_tmul]; rfl
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
  tr_pos_def := fun {z} hz hne ↦ by
    rcases hz with ⟨w, rfl⟩
    obtain ⟨n, a, ha_mem, ha_ortho, ha_exp⟩ := A.exists_starOrtho_basis ⊤
    -- Expand `w` in the orthogonal basis `{a_i}` of `A.hdgSub`:
    let ψ (i : Fin n) : A.hdgSub ⊗[ℚ] B.hdgSub →ₗ[ℚ] B.hdgSub :=
      TensorProduct.lift
        (LinearMap.mk₂ ℚ (fun x y ↦ (A.starInner x (a i) / A.starInner (a i) (a i)) • y)
          (fun x₁ x₂ y ↦ by rw [A.starInner_add_left, add_div, add_smul])
          (fun q x y ↦ by rw [A.starInner_smul_left, mul_div_assoc, mul_smul])
          (fun x y₁ y₂ ↦ by rw [smul_add])
          (fun q x y ↦ by rw [smul_comm]))
    have hw_exp : ∀ w0 : A.hdgSub ⊗[ℚ] B.hdgSub, w0 = ∑ i : Fin n, a i ⊗ₜ[ℚ] ψ i w0 := by
      intro w0
      induction w0 using TensorProduct.inductionOn with
      | tmul x y =>
        have hx : x = ∑ i : Fin n, (A.starInner x (a i) / A.starInner (a i) (a i)) • a i :=
          ha_exp x trivial
        conv_lhs => rw [hx]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.smul_tmul]
        rfl
      | add w₁ w₂ hw₁ hw₂ =>
        calc w₁ + w₂ = (∑ i : Fin n, a i ⊗ₜ[ℚ] ψ i w₁) + (∑ i : Fin n, a i ⊗ₜ[ℚ] ψ i w₂) :=
              congrArg₂ (· + ·) hw₁ hw₂
          _ = ∑ i : Fin n, a i ⊗ₜ[ℚ] ψ i (w₁ + w₂) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_add, TensorProduct.tmul_add]
    let b : Fin n → B.hdgSub := fun i ↦ ψ i w
    have hz_exp : tensorProdHdgMap A B w = ∑ i : Fin n, (a i).val ⊗ₜ[ℚ] (b i).val := by
      conv_lhs => rw [hw_exp w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val (a i) (b i)
    have hne' : tensorProdHdgMap A B w ≠ 0 := hne
    have hex : ∃ i : Fin n, b i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne'
      rw [hz_exp]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hall i]; simp
    rcases hex with ⟨i₀, hi₀⟩
    have htr_eq : tensorProdTr A B (tensorProdStarOp A B (tensorProdHdgMap A B w) *
        tensorProdHdgMap A B w) =
        ∑ i : Fin n, A.starInner (a i) (a i) * B.starInner (b i) (b i) := by
      rw [hz_exp, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
      · rw [tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]; rfl
      · intro j _ hji
        rw [tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]
        have ho : A.tr (A.starOp (a i).val * (a j).val) = 0 := ha_ortho i j (Ne.symm hji)
        rw [ho, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change 0 < tensorProdTr A B (tensorProdStarOp A B (tensorProdHdgMap A B w) *
      tensorProdHdgMap A B w)
    rw [htr_eq]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ A.starInner (a i) (a i) * B.starInner (b i) (b i) := fun i _ ↦
      mul_nonneg (A.starInner_nonneg (a i)) (B.starInner_nonneg (b i))
    exact Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ _,
      mul_pos (A.starInner_pos_of_ne_zero (ha_mem i₀).2) (B.starInner_pos_of_ne_zero hi₀)⟩
  rightIdeal :=
    Submodule.span ℚ
      ({z : (tensorProdHdgMap A B).range |
          ∃ (r : A.hdgSub) (_ : r ∈ A.rightIdeal) (b : B.hdgSub), z.val = r.val ⊗ₜ[ℚ] b.val} ∪
       {z : (tensorProdHdgMap A B).range |
          ∃ (a : A.hdgSub) (r : B.hdgSub) (_ : r ∈ B.rightIdeal), z.val = a.val ⊗ₜ[ℚ] r.val})
  rightIdeal_mul_right := fun {z} x hz ↦ by
    let S : Set (tensorProdHdgMap A B).range :=
      {z | ∃ (r : A.hdgSub) (_ : r ∈ A.rightIdeal) (b : B.hdgSub), z.val = r.val ⊗ₜ[ℚ] b.val} ∪
      {z | ∃ (a : A.hdgSub) (r : B.hdgSub) (_ : r ∈ B.rightIdeal), z.val = a.val ⊗ₜ[ℚ] r.val}
    rcases x.prop with ⟨w, hw⟩
    have hmul_gen : ∀ (z0 : (tensorProdHdgMap A B).range), z0 ∈ S →
        ∀ (w0 : A.hdgSub ⊗[ℚ] B.hdgSub),
          z0 * (⟨tensorProdHdgMap A B w0, ⟨w0, rfl⟩⟩ : (tensorProdHdgMap A B).range) ∈
            Submodule.span ℚ S := by
      intro z0 hz0 w0
      induction w0 using TensorProduct.inductionOn with
      | tmul c d =>
        rcases hz0 with ⟨r, hr, b, hzb⟩ | ⟨a, r, hr, hza⟩
        · refine Submodule.subset_span (Or.inl ⟨r * c, A.rightIdeal_mul_right c hr, b * d, ?_⟩)
          change z0.val * tensorProdHdgMap A B (c ⊗ₜ[ℚ] d) = _
          rw [hzb, tensorProdHdgMap, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]; rfl
        · refine Submodule.subset_span (Or.inr ⟨a * c, r * d, B.rightIdeal_mul_right d hr, ?_⟩)
          change z0.val * tensorProdHdgMap A B (c ⊗ₜ[ℚ] d) = _
          rw [hza, tensorProdHdgMap, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]; rfl
      | add w₁ w₂ hw₁ hw₂ =>
        have hadd : (⟨tensorProdHdgMap A B (w₁ + w₂), ⟨w₁ + w₂, rfl⟩⟩ :
              (tensorProdHdgMap A B).range) =
            ⟨tensorProdHdgMap A B w₁, ⟨w₁, rfl⟩⟩ + ⟨tensorProdHdgMap A B w₂, ⟨w₂, rfl⟩⟩ := by
          apply Subtype.ext; exact map_add _ _ _
        rw [hadd, mul_add]
        exact Submodule.add_mem _ hw₁ hw₂
    have hx_eq : x = ⟨tensorProdHdgMap A B w, ⟨w, rfl⟩⟩ := Subtype.ext hw.symm
    rw [hx_eq]
    refine Submodule.span_induction
      (p := fun y _ ↦ y * (⟨tensorProdHdgMap A B w, ⟨w, rfl⟩⟩ :
        (tensorProdHdgMap A B).range) ∈ Submodule.span ℚ S) ?_ ?_ ?_ ?_ hz
    · intro y hy; exact hmul_gen y hy w
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro q u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu

/-- **KÜNNETH PHANTOM IDEMPOTENT MULTIPLICATIVITY (`tensorProd_phantomIdempotent_eq`)**:
For any two `ConiveauStarAlgebra`s `A, B`:
1. `(A ⊗ B).phantomIdempotent = e_Ph(A) ⊗ e_Ph(B)`,
2. `tr_{A ⊗ B}(e_Ph(A ⊗ B)) = tr_A(e_Ph(A)) · tr_B(e_Ph(B))`! -/
theorem tensorProd_phantomIdempotent_eq (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.tensorProd A B
    AB.phantomIdempotent.val = A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val ∧
    AB.hdgTr AB.phantomIdempotent = A.hdgTr A.phantomIdempotent * B.hdgTr B.phantomIdempotent := by
  intro AB
  let ePh : AB.hdgSub :=
    ⟨A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val,
      ⟨A.phantomIdempotent ⊗ₜ[ℚ] B.phantomIdempotent,
        Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val _ _⟩⟩
  let t1 : AB.hdgSub :=
    ⟨A.coniveauIdempotent.val ⊗ₜ[ℚ] (1 : B.carrier),
      ⟨A.coniveauIdempotent ⊗ₜ[ℚ] (1 : B.hdgSub),
        Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val _ _⟩⟩
  let t2 : AB.hdgSub :=
    ⟨A.phantomIdempotent.val ⊗ₜ[ℚ] B.coniveauIdempotent.val,
      ⟨A.phantomIdempotent ⊗ₜ[ℚ] B.coniveauIdempotent,
        Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val _ _⟩⟩
  let eCon : AB.hdgSub := t1 + t2
  have hsum : eCon + ePh = 1 := by
    apply Subtype.ext
    change (A.coniveauIdempotent.val ⊗ₜ[ℚ] (1 : B.carrier) +
        A.phantomIdempotent.val ⊗ₜ[ℚ] B.coniveauIdempotent.val) +
        A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val = 1
    have hAsum : A.coniveauIdempotent.val + A.phantomIdempotent.val = 1 :=
      congrArg Subtype.val A.coniveauIdempotent_add_phantomIdempotent
    have hBsum : B.coniveauIdempotent.val + B.phantomIdempotent.val = 1 :=
      congrArg Subtype.val B.coniveauIdempotent_add_phantomIdempotent
    rw [add_assoc, ← TensorProduct.tmul_add, hBsum, ← TensorProduct.add_tmul, hAsum,
      ← Algebra.TensorProduct.one_def]
  have hc_R : eCon ∈ AB.rightIdeal := by
    have ht1 : t1 ∈ AB.rightIdeal :=
      @Submodule.subset_span ℚ (tensorProdHdgMap A B).range _ _ _ _ t1
        (Or.inl ⟨A.coniveauIdempotent, A.phantomIdempotent_properties.2.2.2.2.1, 1, rfl⟩)
    have ht2 : t2 ∈ AB.rightIdeal :=
      @Submodule.subset_span ℚ (tensorProdHdgMap A B).range _ _ _ _ t2
        (Or.inr ⟨A.phantomIdempotent, B.coniveauIdempotent,
          B.phantomIdempotent_properties.2.2.2.2.1, rfl⟩)
    exact Submodule.add_mem AB.rightIdeal ht1 ht2
  have hortho_R : ∀ r ∈ AB.rightIdeal, AB.starInner r ePh = 0 := by
    intro r hr
    refine Submodule.span_induction (p := fun y _ ↦ AB.starInner y ePh = 0) ?_ ?_ ?_ ?_ hr
    · rintro y (⟨rA, hrA, b, hy⟩ | ⟨a, rB, hrB, hy⟩)
      · change tensorProdTr A B (tensorProdStarOp A B y.val *
            (A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val)) = 0
        rw [hy, tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]
        have h0 : A.tr (A.starOp rA.val * A.phantomIdempotent.val) = 0 :=
          A.phantomIdempotent_mem_phantomSector rA (Submodule.mem_sup_right hrA)
        rw [h0, zero_mul]
      · change tensorProdTr A B (tensorProdStarOp A B y.val *
            (A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val)) = 0
        rw [hy, tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]
        have h0 : B.tr (B.starOp rB.val * B.phantomIdempotent.val) = 0 :=
          B.phantomIdempotent_mem_phantomSector rB (Submodule.mem_sup_right hrB)
        rw [h0, mul_zero]
    · exact AB.starInner_zero_left ePh
    · intro u v _ _ hu hv; rw [AB.starInner_add_left, hu, hv, add_zero]
    · intro q u _ hu
      change AB.starInner (q • u) ePh = 0
      rw [AB.starInner_smul_left, hu, mul_zero]
  have hp_star_self : AB.hdgStar ePh = ePh := by
    apply Subtype.ext
    change tensorProdStarOp A B (A.phantomIdempotent.val ⊗ₜ[ℚ] B.phantomIdempotent.val) = _
    have hAstar : A.starOp A.phantomIdempotent.val = A.phantomIdempotent.val :=
      congrArg Subtype.val A.phantomIdempotent_properties.1.1
    have hBstar : B.starOp B.phantomIdempotent.val = B.phantomIdempotent.val :=
      congrArg Subtype.val B.phantomIdempotent_properties.1.1
    rw [tensorProdStarOp_tmul, hAstar, hBstar]
  have hp_P : ePh ∈ AB.phantomSector := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [AB.starInner_add_left, hortho_R r hr, add_zero]
    have hl' : AB.hdgStar l ∈ AB.rightIdeal := (AB.mem_leftIdeal_iff l).mp hl
    rw [← AB.starInner_star_star, hp_star_self, AB.starInner_symm]
    exact hortho_R (AB.hdgStar l) hl'
  have hp_eq : AB.phantomIdempotent = ePh := by
    have hdisj := (AB.isCompl_starOrtho AB.coniveauSum).disjoint
    have hdiff : AB.coniveauIdempotent - eCon = -(AB.phantomIdempotent - ePh) := by
      have h1 := AB.coniveauIdempotent_add_phantomIdempotent
      have h2 := congrArg₂ (· - ·) h1 hsum
      simp only [sub_self] at h2
      have h3 : (AB.coniveauIdempotent - eCon) + (AB.phantomIdempotent - ePh) = 0 := by
        rw [← h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hC : AB.coniveauIdempotent - eCon ∈ AB.coniveauSum :=
      Submodule.sub_mem _ AB.coniveauIdempotent_mem_coniveauSum (Submodule.mem_sup_right hc_R)
    have hP : AB.coniveauIdempotent - eCon ∈ AB.phantomSector := by
      rw [hdiff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ AB.phantomIdempotent_mem_phantomSector hp_P)
    have h0 := (Submodule.disjoint_def.mp hdisj) _ hC hP
    rw [h0] at hdiff
    exact sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  refine ⟨congrArg Subtype.val hp_eq, ?_⟩
  rw [hp_eq]
  exact tensorProdTr_tmul A B A.phantomIdempotent.val B.phantomIdempotent.val

/-- **KÜNNETH PHANTOM VANISHING LAW (`tensorProd_phantom_iff`)**:
`P(A ⊗ B) = ⊥ ↔ P(A) = ⊥ ∨ P(B) = ⊥` — if ONE of the two factors has no phantom, the phantom in the product
is automatically zero (the pure abstract-algebraic law behind the geometric `B × ℙ¹` phenomenon!). -/
theorem tensorProd_phantom_iff (A B : ConiveauStarAlgebra.{u}) :
    (ConiveauStarAlgebra.tensorProd A B).phantomSector = ⊥ ↔
      A.phantomSector = ⊥ ∨ B.phantomSector = ⊥ := by
  let AB := ConiveauStarAlgebra.tensorProd A B
  rw [AB.phantomSector_eq_bot_iff.1, AB.phantomSector_eq_bot_iff.2.1,
    A.phantomSector_eq_bot_iff.1, A.phantomSector_eq_bot_iff.2.1,
    B.phantomSector_eq_bot_iff.1, B.phantomSector_eq_bot_iff.2.1,
    (tensorProd_phantomIdempotent_eq A B).2, mul_eq_zero]

/-- `Ring` instance for the corner subalgebra `p A p` (`0` new `structure`s). -/
@[instance_reducible]
def cornerRing (A : ConiveauStarAlgebra.{u}) (p : A.hdgSub) (hp_sq : p * p = p) :
    Ring {x : A.carrier // p.val * x * p.val = x} where
  add x y := ⟨x.val + y.val, by rw [mul_add, add_mul, x.prop, y.prop]⟩
  zero := ⟨0, by simp⟩
  neg x := ⟨-x.val, by rw [mul_neg, neg_mul, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [mul_sub, sub_mul, x.prop, y.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, smul_mul_assoc, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [mul_smul_comm, smul_mul_assoc, x.prop]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  one := ⟨p.val, by
    have h := congrArg Subtype.val hp_sq
    change p.val * p.val = p.val at h
    rw [h, h]⟩
  mul x y := ⟨x.val * y.val, by
    have h := congrArg Subtype.val hp_sq
    change p.val * p.val = p.val at h
    calc p.val * (x.val * y.val) * p.val
        = (p.val * (p.val * x.val * p.val)) * ((p.val * y.val * p.val) * p.val) := by
          rw [x.prop, y.prop]; simp only [mul_assoc]
      _ = ((p.val * p.val) * x.val * p.val) * (p.val * y.val * (p.val * p.val)) := by
          simp only [mul_assoc]
      _ = x.val * y.val := by rw [h, x.prop, y.prop]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul x := Subtype.ext (by
    change p.val * x.val = x.val
    have h := congrArg Subtype.val hp_sq
    change p.val * p.val = p.val at h
    calc p.val * x.val = p.val * (p.val * x.val * p.val) := by rw [x.prop]
      _ = (p.val * p.val) * x.val * p.val := by simp only [mul_assoc]
      _ = p.val * x.val * p.val := by rw [h]
      _ = x.val := x.prop)
  mul_one x := Subtype.ext (by
    change x.val * p.val = x.val
    have h := congrArg Subtype.val hp_sq
    change p.val * p.val = p.val at h
    calc x.val * p.val = (p.val * x.val * p.val) * p.val := by rw [x.prop]
      _ = p.val * x.val * (p.val * p.val) := by simp only [mul_assoc]
      _ = p.val * x.val * p.val := by rw [h]
      _ = x.val := x.prop)
  left_distrib _ _ _ := Subtype.ext (left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (right_distrib _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)

/-- `Algebra ℚ` instance for the corner subalgebra `p A p` (`0` new `structure`s). -/
@[instance_reducible]
def cornerAlgebra (A : ConiveauStarAlgebra.{u}) (p : A.hdgSub) (hp_sq : p * p = p) :
    @Algebra ℚ {x : A.carrier // p.val * x * p.val = x} _ (cornerRing A p hp_sq).toSemiring :=
  letI : Ring {x : A.carrier // p.val * x * p.val = x} := cornerRing A p hp_sq
  { smul := fun q x ↦ ⟨q • x.val, by rw [mul_smul_comm, smul_mul_assoc, x.prop]⟩
    algebraMap :=
      { toFun := fun q ↦ ⟨q • p.val, by
          have h := congrArg Subtype.val hp_sq
          change p.val * p.val = p.val at h
          rw [mul_smul_comm, smul_mul_assoc, h, h]⟩
        map_one' := Subtype.ext (one_smul ℚ p.val)
        map_mul' := fun q₁ q₂ ↦ Subtype.ext (by
          have h := congrArg Subtype.val hp_sq
          change p.val * p.val = p.val at h
          change (q₁ * q₂) • p.val = (q₁ • p.val) * (q₂ • p.val)
          rw [smul_mul_smul_comm, h])
        map_zero' := Subtype.ext (zero_smul ℚ p.val)
        map_add' := fun q₁ q₂ ↦ Subtype.ext (add_smul q₁ q₂ p.val) }
    commutes' := fun q x ↦ Subtype.ext (by
      have h := congrArg Subtype.val hp_sq
      change p.val * p.val = p.val at h
      have hpx : p.val * x.val = x.val := by
        calc p.val * x.val = p.val * (p.val * x.val * p.val) := by rw [x.prop]
          _ = (p.val * p.val) * x.val * p.val := by simp only [mul_assoc]
          _ = x.val := by rw [h, x.prop]
      have hxp : x.val * p.val = x.val := by
        calc x.val * p.val = (p.val * x.val * p.val) * p.val := by rw [x.prop]
          _ = p.val * x.val * (p.val * p.val) := by simp only [mul_assoc]
          _ = x.val := by rw [h, x.prop]
      change (q • p.val) * x.val = x.val * (q • p.val)
      rw [smul_mul_assoc, mul_smul_comm, hpx, hxp])
    smul_def' := fun q x ↦ Subtype.ext (by
      have h := congrArg Subtype.val hp_sq
      change p.val * p.val = p.val at h
      have hpx : p.val * x.val = x.val := by
        calc p.val * x.val = p.val * (p.val * x.val * p.val) := by rw [x.prop]
          _ = (p.val * p.val) * x.val * p.val := by simp only [mul_assoc]
          _ = x.val := by rw [h, x.prop]
      change q • x.val = (q • p.val) * x.val
      rw [smul_mul_assoc, hpx]) }

/-- **CORNER COMPRESSION (`ConiveauStarAlgebra.corner`)**:
For every self-adjoint idempotent `p ∈ A.hdgSub` (`p² = p`, `p⋆ = p`), the corner subalgebra `p A p`
with right ideal `R_{pAp} = {x ∈ p·Hdg·p | x ∈ R_A}` is again a `ConiveauStarAlgebra`! -/
def corner (A : ConiveauStarAlgebra.{u}) (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p) : ConiveauStarAlgebra.{u} :=
  letI : Ring {x : A.carrier // p.val * x * p.val = x} := cornerRing A p hp_sq
  letI : Algebra ℚ {x : A.carrier // p.val * x * p.val = x} := cornerAlgebra A p hp_sq
  have hp_st : A.starOp p.val = p.val := congrArg Subtype.val hp_star
  { carrier := {x : A.carrier // p.val * x * p.val = x}
    ring := cornerRing A p hp_sq
    algebraQ := cornerAlgebra A p hp_sq
    finiteDim := Module.Finite.of_injective
      (show {x : A.carrier // p.val * x * p.val = x} →ₗ[ℚ] A.carrier from
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      Subtype.val_injective
    starOp :=
      { toFun := fun x ↦ ⟨A.starOp x.val, by
          have h := congrArg A.starOp x.prop
          rwa [A.star_mul, A.star_mul, hp_st, ← mul_assoc] at h⟩
        map_add' := fun x y ↦ Subtype.ext (A.starOp.map_add x.val y.val)
        map_smul' := fun q x ↦ Subtype.ext (A.starOp.map_smul q x.val) }
    star_one := Subtype.ext hp_st
    star_mul := fun x y ↦ Subtype.ext (A.star_mul x.val y.val)
    star_involutive := fun x ↦ Subtype.ext (A.star_involutive x.val)
    tr :=
      { toFun := fun x ↦ A.tr x.val
        map_add' := fun x y ↦ A.tr.map_add x.val y.val
        map_smul' := fun q x ↦ A.tr.map_smul q x.val }
    tr_mul_comm := fun x y ↦ A.tr_mul_comm x.val y.val
    tr_star := fun x ↦ A.tr_star x.val
    hdgSub :=
      { carrier := {x | x.val ∈ A.hdgSub}
        mul_mem' := fun hx hy ↦ A.hdgSub.mul_mem hx hy
        one_mem' := p.prop
        add_mem' := fun hx hy ↦ A.hdgSub.add_mem hx hy
        zero_mem' := A.hdgSub.zero_mem
        algebraMap_mem' := fun q ↦ A.hdgSub.smul_mem p.prop q }
    hdg_star_closed := fun hx ↦ A.hdg_star_closed hx
    tr_pos_def := fun {x} hx hne ↦ A.tr_pos_def hx (fun h0 ↦ hne (Subtype.ext h0))
    rightIdeal :=
      { carrier := {x | (⟨x.val.val, x.prop⟩ : A.hdgSub) ∈ A.rightIdeal}
        add_mem' := fun hx hy ↦ A.rightIdeal.add_mem hx hy
        zero_mem' := A.rightIdeal.zero_mem
        smul_mem' := fun q {_} hx ↦ A.rightIdeal.smul_mem q hx }
    rightIdeal_mul_right := fun {r} a hr ↦
      A.rightIdeal_mul_right ⟨a.val.val, a.prop⟩ hr }

/-- **CENTRAL CORNER COMPRESSION PHANTOM LAW (`corner_phantom_iff_of_central`)**:
If `p ∈ Z(A.hdgSub)` is a central self-adjoint idempotent:
1. `(A.corner p).phantomIdempotent.val.val = (p * A.phantomIdempotent).val`,
2. `tr(e_Ph(p A p)) = tr(p · e_Ph(A))`,
3. `P(p A p) = ⊥ ↔ p ∈ A.rightIdeal`! -/
theorem corner_phantom_iff_of_central (A : ConiveauStarAlgebra.{u}) (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hcent : ∀ x : A.hdgSub, x * p = p * x) :
    let Ap := A.corner p hp_sq hp_star
    Ap.phantomIdempotent.val.val = (p * A.phantomIdempotent).val ∧
    Ap.hdgTr Ap.phantomIdempotent = A.hdgTr (p * A.phantomIdempotent) ∧
    (Ap.phantomSector = ⊥ ↔ p ∈ A.rightIdeal) := by
  intro Ap
  have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
  have hmem_corner : ∀ x : A.hdgSub, p.val * (p * x).val * p.val = (p * x).val := fun x ↦ by
    have h1 : p * (p * x) * p = p * x := by
      calc p * (p * x) * p = (p * p) * (x * p) := by simp only [mul_assoc]
        _ = p * (p * x) := by rw [hp_sq, hcent x]
        _ = (p * p) * x := by rw [← mul_assoc]
        _ = p * x := by rw [hp_sq]
    exact congrArg Subtype.val h1
  let eCon : Ap.hdgSub :=
    ⟨⟨(p * A.coniveauIdempotent).val, hmem_corner A.coniveauIdempotent⟩,
      (p * A.coniveauIdempotent).prop⟩
  let ePh : Ap.hdgSub :=
    ⟨⟨(p * A.phantomIdempotent).val, hmem_corner A.phantomIdempotent⟩,
      (p * A.phantomIdempotent).prop⟩
  have hsum : eCon + ePh = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change (p * A.coniveauIdempotent).val + (p * A.phantomIdempotent).val = p.val
    have h : p * A.coniveauIdempotent + p * A.phantomIdempotent = p := by
      rw [← mul_add, A.coniveauIdempotent_add_phantomIdempotent, mul_one]
    exact congrArg Subtype.val h
  have hc_R : eCon ∈ Ap.rightIdeal := by
    change p * A.coniveauIdempotent ∈ A.rightIdeal
    rw [← hcent A.coniveauIdempotent]
    exact A.rightIdeal_mul_right p A.phantomIdempotent_properties.2.2.2.2.1
  have hp_P : ePh ∈ Ap.phantomSector := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [Ap.starInner_add_left]
    let lA : A.hdgSub := ⟨l.val.val, l.prop⟩
    let rA : A.hdgSub := ⟨r.val.val, r.prop⟩
    have hl' : lA ∈ A.leftIdeal := by
      rw [A.mem_leftIdeal_iff]
      exact (Ap.mem_leftIdeal_iff l).mp hl
    have hr' : rA ∈ A.rightIdeal := hr
    have h1 : Ap.starInner l ePh = 0 := by
      change A.hdgTr (A.hdgStar lA * (p * A.phantomIdempotent)) = 0
      rw [← mul_assoc, hcent (A.hdgStar lA)]
      have hpl : lA * p ∈ A.leftIdeal := by
        rw [hcent]; exact A.leftIdeal_mul_left p hl'
      have h0 := A.phantomIdempotent_mem_phantomSector _ (Submodule.mem_sup_left hpl)
      change A.hdgTr (A.hdgStar (lA * p) * A.phantomIdempotent) = 0 at h0
      rwa [A.hdgStar_mul, hp_star] at h0
    have h2 : Ap.starInner r ePh = 0 := by
      change A.hdgTr (A.hdgStar rA * (p * A.phantomIdempotent)) = 0
      have hrp : rA * p ∈ A.rightIdeal := A.rightIdeal_mul_right p hr'
      have h0 := A.phantomIdempotent_mem_phantomSector _ (Submodule.mem_sup_right hrp)
      change A.hdgTr (A.hdgStar (rA * p) * A.phantomIdempotent) = 0 at h0
      rw [A.hdgStar_mul, hp_star, mul_assoc] at h0
      rw [← mul_assoc, hcent (A.hdgStar rA), mul_assoc]
      exact h0
    rw [h1, h2, add_zero]
  have hp_eq : Ap.phantomIdempotent = ePh := by
    have hdisj := (Ap.isCompl_starOrtho Ap.coniveauSum).disjoint
    have hdiff : Ap.coniveauIdempotent - eCon = -(Ap.phantomIdempotent - ePh) := by
      have h1 := Ap.coniveauIdempotent_add_phantomIdempotent
      have h2 := congrArg₂ (· - ·) h1 hsum
      simp only [sub_self] at h2
      have h3 : (Ap.coniveauIdempotent - eCon) + (Ap.phantomIdempotent - ePh) = 0 := by
        rw [← h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hC : Ap.coniveauIdempotent - eCon ∈ Ap.coniveauSum :=
      Submodule.sub_mem _ Ap.coniveauIdempotent_mem_coniveauSum (Submodule.mem_sup_right hc_R)
    have hP : Ap.coniveauIdempotent - eCon ∈ Ap.phantomSector := by
      rw [hdiff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ Ap.phantomIdempotent_mem_phantomSector hp_P)
    have h0 := (Submodule.disjoint_def.mp hdisj) _ hC hP
    rw [h0] at hdiff
    exact sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  have hval : Ap.phantomIdempotent.val.val = (p * A.phantomIdempotent).val :=
    congrArg (fun z : Ap.hdgSub ↦ z.val.val) hp_eq
  have htr : Ap.hdgTr Ap.phantomIdempotent = A.hdgTr (p * A.phantomIdempotent) := by
    rw [hp_eq]; rfl
  have hiff : Ap.phantomSector = ⊥ ↔ p ∈ A.rightIdeal := by
    rw [Ap.phantomSector_eq_bot_iff.1, Ap.phantomSector_eq_bot_iff.2.2.1]
    rfl
  exact ⟨hval, htr, hiff⟩

/-- **CONIVEAU STAR-ALGEBRA HOMOMORPHISM (`IsConiveauStarHom`)** (`Prop`, `0 structure`):
A unital `ℚ`-algebra morphism `f : A.carrier →ₐ[ℚ] B.carrier` is a coniveau star-homomorphism if it commutes with the involution,
preserves `hdgSub`, and maps `R_A` into `R_B`. -/
def IsConiveauStarHom (A B : ConiveauStarAlgebra.{u}) (f : A.carrier →ₐ[ℚ] B.carrier) : Prop :=
  (∀ x : A.carrier, f (A.starOp x) = B.starOp (f x)) ∧
  (∀ x : A.carrier, x ∈ A.hdgSub → f x ∈ B.hdgSub) ∧
  (∀ r : A.hdgSub, r ∈ A.rightIdeal →
    ∃ hrB : f r.val ∈ B.hdgSub, (⟨f r.val, hrB⟩ : B.hdgSub) ∈ B.rightIdeal)

/-- **PHANTOM PUSHFORWARD UNDER HOMOMORPHISM (`phantom_pushforward_of_coniveauStarHom`)**:
Under any unital `IsConiveauStarHom A B f`, `P(A) = ⊥ → P(B) = ⊥` and
`e_Ph(B) = 0`! -/
theorem phantom_pushforward_of_coniveauStarHom {A B : ConiveauStarAlgebra.{u}}
    (f : A.carrier →ₐ[ℚ] B.carrier) (hf : IsConiveauStarHom A B f)
    (hA : A.phantomSector = ⊥) :
    B.phantomSector = ⊥ ∧ B.phantomIdempotent = 0 := by
  have h1A : (1 : A.hdgSub) ∈ A.rightIdeal :=
    A.phantomSector_eq_bot_iff.2.2.1.mp (A.phantomSector_eq_bot_iff.1.mp hA)
  have h1B : (1 : B.hdgSub) ∈ B.rightIdeal := by
    obtain ⟨hrB, hmem⟩ := hf.2.2 1 h1A
    have heq : (⟨f (1 : A.hdgSub).val, hrB⟩ : B.hdgSub) = 1 :=
      Subtype.ext f.map_one
    rwa [heq] at hmem
  have he0 := B.phantomSector_eq_bot_iff.2.2.1.mpr h1B
  exact ⟨B.phantomSector_eq_bot_iff.1.mpr he0, he0⟩

/-- **PHANTOM DESCENT UNDER A REFLECTING HOMOMORPHISM
(`phantom_descent_of_reflecting_coniveauStarHom`)**:
If `f` reflects the right ideal (`f(x) ∈ R_B → x ∈ R_A`), then `P(B) = ⊥ → P(A) = ⊥`! -/
theorem phantom_descent_of_reflecting_coniveauStarHom {A B : ConiveauStarAlgebra.{u}}
    (f : A.carrier →ₐ[ℚ] B.carrier) (hf : IsConiveauStarHom A B f)
    (hRefl : ∀ x : A.hdgSub,
      (⟨f x.val, hf.2.1 x.val x.prop⟩ : B.hdgSub) ∈ B.rightIdeal → x ∈ A.rightIdeal)
    (hB : B.phantomSector = ⊥) :
    A.phantomSector = ⊥ ∧ A.phantomIdempotent = 0 := by
  have h1B : (1 : B.hdgSub) ∈ B.rightIdeal :=
    B.phantomSector_eq_bot_iff.2.2.1.mp (B.phantomSector_eq_bot_iff.1.mp hB)
  have h1A : (1 : A.hdgSub) ∈ A.rightIdeal := by
    apply hRefl 1
    have heq : (⟨f (1 : A.hdgSub).val, hf.2.1 _ (1 : A.hdgSub).prop⟩ : B.hdgSub) = 1 :=
      Subtype.ext f.map_one
    rwa [heq]
  have he0 := A.phantomSector_eq_bot_iff.2.2.1.mpr h1A
  exact ⟨A.phantomSector_eq_bot_iff.1.mpr he0, he0⟩

end CategoricalAndKunnethOps

end ConiveauStarAlgebra

end HodgeConjecture.DefectAlgebra
