/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.EllipticAllPowersAndIsogenousAbelianClayHodge

/-!
# Phase 47C — Full Tate–Imai–Murasaki Theorem: Arbitrary Product of 4 Elliptic Curves `E₁ × E₂ × E₃ × E₄`

This module proves the unconditional full 4-fold Clay Hodge Conjecture for the product
`(E₁ × E₂) × (E₃ × E₄)` of **ANY 4 elliptic curves**, with `0` new `structure` and completely
elementary algebraic proofs (without Mumford–Tate groups, via `ℚ[t]` UFD factorization +
imaginary-part ratios + `GL₂(ℚ)` isogeny reduction + `det = 0` totally isotropic 2-planes +
biquadratic CM field analysis!):

1. **Section 1 — Pure Algebra (5 Isogeny Partitions `(4), (3,1), (2,2), (2,1,1), (1,1,1,1)`)**:
   - `IsIsogenous`: `GL₂(ℚ)` Möbius isogeny equivalence relation and
     `weightOne_dimTwo_hodgeOne_ne_bot_iff_iso` (`Hdg¹(V₁ ⊗ V₂) ≠ ⊥ ↔ IsIsogenous τ₁ τ₂`).
   - `symThree_tensor_weightOne_hodge_eq_bot`: vanishing for the `(3, 1)` partition.
   - `symTwo_iso_implies_weightOne_iso`: `Sym²` pairing reduction in the `(2, 2)` partition.
   - `weightOne_tensor_simple_of_noniso`: simplicity of `V_σ ⊗ V_ρ` for `(2, 1, 1)`.
   - `weightOne_tensor_iso_implies_pair_iso`: totally isotropic 2-plane and double-CM analysis
     for `(1, 1, 1, 1)`.
   - `weightOne_dimTwo_fourGeneral_hodge_eq_pairings`: for every `(τ₀, τ₁, τ₂, τ₃)`,
     `Hdg²(V₁ ⊗ V₂ ⊗ V₃ ⊗ V₄) = P₁₂ ⊔ P₁₃ ⊔ P₁₄`!
2. **Section 2 — Geometric Mixed Elliptic 4-Fold `(E₁ × E₂) × (E₃ × E₄)`**:
   - `mixedEllipticFourfold_clayHodge_iff_H1111`
   - `ellipticFourfold_mixed_clayHodge_unconditional`
   - `isogenous_to_mixedEllipticFourfold_clayHodge`
   - `mixedEllipticFourfold_prod_hodgeTate_and_blowup_clayHodge`
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Pure Algebra — Full Pairing Theorem for the 5 Isogeny Partitions ===

section MixedFourEllipticAlgebra

/-- `GL₂(ℚ)` Möbius isogeny relation on two elliptic periods `τ₁, τ₂ ∈ ℂ \\ ℝ`. -/
def IsIsogenous (τ₁ τ₂ : ℂ) : Prop :=
  ∃ a b c d : ℚ, a * d - b * c ≠ 0 ∧ (c : ℂ) * τ₁ + (d : ℂ) ≠ 0 ∧
    τ₂ = ((a : ℂ) * τ₁ + (b : ℂ)) / ((c : ℂ) * τ₁ + (d : ℂ))

/-- Helper: when `τ ∉ ℝ` (`τ ≠ starRingEnd ℂ τ`), a nonzero `ℚ`-linear combination `c τ + d` is
nonzero. -/
private lemma rat_linear_ne_zero_of_ne_conj {τ : ℂ} (hτ : τ ≠ starRingEnd ℂ τ)
    {c d : ℚ} (hcd : c ≠ 0 ∨ d ≠ 0) :
    (c : ℂ) * τ + (d : ℂ) ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := hcd.resolve_left (by simp)
    simp only [Rat.cast_zero, zero_mul, zero_add] at h0
    exact hd (Rat.cast_eq_zero.mp h0)
  · have hτq : τ = ((-d / c : ℚ) : ℂ) := by
      have hcC : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc
      rw [Rat.cast_div, Rat.cast_neg]
      apply eq_div_of_mul_eq hcC
      linear_combination h0
    apply hτ
    rw [hτq, map_ratCast]

lemma isIsogenous_refl (τ : ℂ) : IsIsogenous τ τ :=
  ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩

lemma isIsogenous_symm {τ₁ τ₂ : ℂ} (_hτ₁ : τ₁ ≠ starRingEnd ℂ τ₁)
    (hτ₂ : τ₂ ≠ starRingEnd ℂ τ₂) (h : IsIsogenous τ₁ τ₂) :
    IsIsogenous τ₂ τ₁ := by
  rcases h with ⟨a, b, c, d, hdet, hden, heq⟩
  have hne_cd : (-c) ≠ 0 ∨ a ≠ 0 := by
    by_contra h0; push Not at h0
    have hc0 : c = 0 := by linarith [h0.1]
    rw [hc0, h0.2] at hdet; norm_num at hdet
  have hden2 : ((-c : ℚ) : ℂ) * τ₂ + (a : ℂ) ≠ 0 :=
    rat_linear_ne_zero_of_ne_conj hτ₂ hne_cd
  refine ⟨d, -b, -c, a, by ring_nf at hdet ⊢; exact hdet, hden2, ?_⟩
  have hcross : ((c : ℂ) * τ₁ + (d : ℂ)) * τ₂ = (a : ℂ) * τ₁ + (b : ℂ) := by
    rw [heq]; exact mul_div_cancel₀ _ hden
  symm
  rw [div_eq_iff hden2]
  push_cast
  linear_combination hcross

lemma isIsogenous_trans {τ₁ τ₂ τ₃ : ℂ} (hτ₁ : τ₁ ≠ starRingEnd ℂ τ₁)
    (h12 : IsIsogenous τ₁ τ₂) (h23 : IsIsogenous τ₂ τ₃) :
    IsIsogenous τ₁ τ₃ := by
  rcases h12 with ⟨a₁, b₁, c₁, d₁, hdet₁, hden₁, heq₁⟩
  rcases h23 with ⟨a₂, b₂, c₂, d₂, hdet₂, hden₂, heq₂⟩
  let a := a₂ * a₁ + b₂ * c₁
  let b := a₂ * b₁ + b₂ * d₁
  let c := c₂ * a₁ + d₂ * c₁
  let d := c₂ * b₁ + d₂ * d₁
  have hdet : a * d - b * c ≠ 0 := by
    have hf : a * d - b * c = (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by
      dsimp only [a, b, c, d]; ring
    rw [hf]; exact mul_ne_zero hdet₂ hdet₁
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2] at hdet; norm_num at hdet
  have hden : (c : ℂ) * τ₁ + (d : ℂ) ≠ 0 := rat_linear_ne_zero_of_ne_conj hτ₁ hcd
  refine ⟨a, b, c, d, hdet, hden, ?_⟩
  rw [heq₂, heq₁]
  have hnum : (a₂ : ℂ) * (((a₁ : ℂ) * τ₁ + (b₁ : ℂ)) / ((c₁ : ℂ) * τ₁ + (d₁ : ℂ))) + (b₂ : ℂ) =
      ((a : ℂ) * τ₁ + (b : ℂ)) / ((c₁ : ℂ) * τ₁ + (d₁ : ℂ)) := by
    rw [eq_div_iff hden₁, add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]
    dsimp only [a, b]; push_cast; ring
  have hden' : (c₂ : ℂ) * (((a₁ : ℂ) * τ₁ + (b₁ : ℂ)) / ((c₁ : ℂ) * τ₁ + (d₁ : ℂ))) + (d₂ : ℂ) =
      ((c : ℂ) * τ₁ + (d : ℂ)) / ((c₁ : ℂ) * τ₁ + (d₁ : ℂ)) := by
    rw [eq_div_iff hden₁, add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]
    dsimp only [c, d]; push_cast; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden₁]

/-- Helper: if `τ₂ = (a τ₁ + b) / (c τ₁ + d)` (`a, b, c, d ∈ ℚ`) and `τ₂ ∉ ℝ`, then `a d - b c ≠ 0` is
automatic! -/
private lemma isIsogenous_of_mobius {τ₁ τ₂ : ℂ} (hτ₂ : τ₂ ≠ starRingEnd ℂ τ₂)
    {a b c d : ℚ} (hden : (c : ℂ) * τ₁ + (d : ℂ) ≠ 0)
    (heq : τ₂ = ((a : ℂ) * τ₁ + (b : ℂ)) / ((c : ℂ) * τ₁ + (d : ℂ))) :
    IsIsogenous τ₁ τ₂ := by
  refine ⟨a, b, c, d, ?_, hden, heq⟩
  intro hdet
  apply hτ₂
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by
      intro hd0; subst hd0; simp at hden
    have ha : a = 0 := by
      have : a * d = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hd
    subst ha
    have hq : τ₂ = ((b / d : ℚ) : ℂ) := by
      rw [heq]; push_cast; simp
    rw [hq, map_ratCast]
  · have hq : τ₂ = ((a / c : ℚ) : ℂ) := by
      rw [heq, Rat.cast_div]
      have hcC : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc
      rw [div_eq_div_iff hden hcC]
      have hd_eq : (a : ℂ) * (d : ℂ) = (b : ℂ) * (c : ℂ) := by
        exact_mod_cast sub_eq_zero.mp hdet
      linear_combination -hd_eq
    rw [hq, map_ratCast]

/-- Complex Hodge basis vectors in the tensor product of two weight-1 dimension-2 structures. -/
def mixedPairHodgeBasis (τ₁ τ₂ : ℂ) (f : Fin 2 → Bool) : CoordTensorC 2 := fun s ↦
  (if s 0 = 0 then (1 : ℂ) else if f 0 then τ₁ else starRingEnd ℂ τ₁) *
  (if s 1 = 0 then (1 : ℂ) else if f 1 then τ₂ else starRingEnd ℂ τ₂)

/-- `(1, 1)`-Hodge classes of two weight-1 dimension-2 structures (`Hdg¹(V_{τ₁} ⊗ V_{τ₂})`). -/
def mixedPairHodge (τ₁ τ₂ : ℂ) : Submodule ℚ (CoordTensor 2) where
  carrier := {u | (fun s ↦ (u s : ℂ)) ∈
    Submodule.span ℂ
      {mixedPairHodgeBasis τ₁ τ₂ ![true, false], mixedPairHodgeBasis τ₁ τ₂ ![false, true]}}
  add_mem' {u₁ u₂} h₁ h₂ := by
    have heq : (fun s ↦ ((u₁ + u₂) s : ℂ)) = (fun s ↦ (u₁ s : ℂ)) + (fun s ↦ (u₂ s : ℂ)) := by
      ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.add_mem _ h₁ h₂
  zero_mem' := by
    have heq : (fun s : Fin 2 → Fin 2 ↦ (((0 : CoordTensor 2) s : ℚ) : ℂ)) = 0 := by ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.zero_mem _
  smul_mem' q {u} hu := by
    have heq : (fun s ↦ ((q • u) s : ℂ)) = (q : ℂ) • (fun s ↦ (u s : ℂ)) := by ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.smul_mem _ (q : ℂ) hu

/-- **ISOGENY CHARACTERIZATION (`weightOne_dimTwo_hodgeOne_ne_bot_iff_iso`)**:
for `τ₁ ≠ τ̄₁` and `τ₂ ≠ τ̄₂`, `Hdg¹(V_{τ₁} ⊗ V_{τ₂}) ≠ ⊥ ↔ IsIsogenous τ₁ τ₂`! -/
theorem weightOne_dimTwo_hodgeOne_ne_bot_iff_iso {τ₁ τ₂ : ℂ}
    (hτ₁ : τ₁ ≠ starRingEnd ℂ τ₁) (hτ₂ : τ₂ ≠ starRingEnd ℂ τ₂) :
    mixedPairHodge τ₁ τ₂ ≠ ⊥ ↔ IsIsogenous τ₁ τ₂ := by
  have hmem_iff : ∀ u : CoordTensor 2, u ∈ mixedPairHodge τ₁ τ₂ ↔
      ∃ z₁ z₂ : ℂ, ∀ s : Fin 2 → Fin 2,
        (u s : ℂ) = z₁ * mixedPairHodgeBasis τ₁ τ₂ ![true, false] s +
          z₂ * mixedPairHodgeBasis τ₁ τ₂ ![false, true] s := by
    intro u
    change (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
      {mixedPairHodgeBasis τ₁ τ₂ ![true, false], mixedPairHodgeBasis τ₁ τ₂ ![false, true]} ↔ _
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨z₁, z₂, hz⟩
      exact ⟨z₁, z₂, fun s ↦ by
        have := congrFun hz.symm s; simpa [Pi.add_apply, Pi.smul_apply] using this⟩
    · rintro ⟨z₁, z₂, hz⟩
      exact ⟨z₁, z₂, funext fun s ↦ by simpa [Pi.add_apply, Pi.smul_apply] using (hz s).symm⟩
  constructor
  · intro hne
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨z₁, z₂, hz⟩ := (hmem_iff u).mp hu
    have h00 := hz ![0, 0]
    have h01 := hz ![0, 1]
    have h10 := hz ![1, 0]
    have h11 := hz ![1, 1]
    simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, one_mul, mul_one, one_ne_zero, Bool.false_eq_true] at h00 h01 h10 h11
    -- `u ![0,0] τ₁ - u ![1,0] = z₂(τ₁ - τ̄₁)` ve `u ![0,1] τ₁ - u ![1,1] = z₂ τ₂(τ₁ - τ̄₁)`
    have hdiff : τ₁ - starRingEnd ℂ τ₁ ≠ 0 := sub_ne_zero.mpr hτ₁
    have h1 : (u ![0, 0] : ℂ) * τ₁ - (u ![1, 0] : ℂ) = z₂ * (τ₁ - starRingEnd ℂ τ₁) := by
      rw [h00, h10]; ring
    have h2 : (u ![0, 1] : ℂ) * τ₁ - (u ![1, 1] : ℂ) = z₂ * τ₂ * (τ₁ - starRingEnd ℂ τ₁) := by
      rw [h01, h11]; ring
    -- Check `z₂ ≠ 0` (since `u` is rational, `z₁ = starRingEnd ℂ z₂`):
    have hz₂_ne : z₂ ≠ 0 := by
      intro hz20
      subst hz20
      simp only [zero_mul, add_zero] at h00 h01 h10 h11
      have hz1_0 : z₁ = 0 := by
        by_contra hz1ne
        have h10_rat : starRingEnd ℂ ((u ![1, 0] : ℂ)) = (u ![1, 0] : ℂ) := map_ratCast _ _
        have h00_rat : starRingEnd ℂ ((u ![0, 0] : ℂ)) = (u ![0, 0] : ℂ) := map_ratCast _ _
        rw [h00] at h00_rat
        rw [h10, map_mul, h00_rat] at h10_rat
        exact hτ₁ (mul_left_cancel₀ hz1ne h10_rat.symm)
      subst hz1_0
      simp only [zero_mul] at h00 h01 h10 h11
      apply hu0
      ext s
      have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
      rw [hs]
      generalize s 0 = a0; generalize s 1 = a1
      fin_cases a0 <;> fin_cases a1
      · exact Rat.cast_eq_zero.mp h00
      · exact Rat.cast_eq_zero.mp h01
      · exact Rat.cast_eq_zero.mp h10
      · exact Rat.cast_eq_zero.mp h11
    have hden : ((u ![0, 0] : ℚ) : ℂ) * τ₁ + ((-u ![1, 0] : ℚ) : ℂ) ≠ 0 := by
      push_cast; rw [show (u ![0, 0] : ℂ) * τ₁ + -(u ![1, 0] : ℂ) =
        (u ![0, 0] : ℂ) * τ₁ - (u ![1, 0] : ℂ) by ring, h1]
      exact mul_ne_zero hz₂_ne hdiff
    refine isIsogenous_of_mobius hτ₂ hden (a := u ![0, 1]) (b := -u ![1, 1]) ?_
    push_cast
    rw [show (u ![0, 1] : ℂ) * τ₁ + -(u ![1, 1] : ℂ) =
      (u ![0, 1] : ℂ) * τ₁ - (u ![1, 1] : ℂ) by ring,
      show (u ![0, 0] : ℂ) * τ₁ + -(u ![1, 0] : ℂ) =
      (u ![0, 0] : ℂ) * τ₁ - (u ![1, 0] : ℂ) by ring, h1, h2]
    have hmul : z₂ * (τ₁ - starRingEnd ℂ τ₁) ≠ 0 := mul_ne_zero hz₂_ne hdiff
    field_simp [hmul]
  · rintro ⟨a, b, c, d, hdet, hden, heq⟩
    let u : CoordTensor 2 := fun s ↦
      if s 0 = 0 then (if s 1 = 0 then c else a) else (if s 1 = 0 then -d else -b)
    have hu_ne : u ≠ 0 := by
      intro h0
      have hc0 : c = 0 := by have := congrFun h0 ![0, 0]; simpa [u] using this
      have ha0 : a = 0 := by have := congrFun h0 ![0, 1]; simpa [u] using this
      rw [hc0, ha0] at hdet; norm_num at hdet
    have hu_mem : u ∈ mixedPairHodge τ₁ τ₂ := by
      rw [hmem_iff]
      have hdiff : τ₁ - starRingEnd ℂ τ₁ ≠ 0 := sub_ne_zero.mpr hτ₁
      let z₁ : ℂ := -((c : ℂ) * starRingEnd ℂ τ₁ + (d : ℂ)) / (τ₁ - starRingEnd ℂ τ₁)
      let z₂ : ℂ := ((c : ℂ) * τ₁ + (d : ℂ)) / (τ₁ - starRingEnd ℂ τ₁)
      refine ⟨z₁, z₂, fun s ↦ ?_⟩
      have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
      rw [hs]
      have hconj : starRingEnd ℂ τ₂ =
          ((a : ℂ) * starRingEnd ℂ τ₁ + (b : ℂ)) / ((c : ℂ) * starRingEnd ℂ τ₁ + (d : ℂ)) := by
        rw [heq, map_div₀, map_add, map_add, map_mul, map_mul, map_ratCast, map_ratCast,
          map_ratCast, map_ratCast]
      have hden_conj : (c : ℂ) * starRingEnd ℂ τ₁ + (d : ℂ) ≠ 0 := by
        intro h0
        have hc0 := congrArg (starRingEnd ℂ) h0
        simp only [map_add, map_mul, map_ratCast, RingHomCompTriple.comp_apply,
          RingHom.id_apply, map_zero] at hc0
        exact hden hc0
      have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
      rcases hfin2 (s 0) with hs0 | hs0 <;> rcases hfin2 (s 1) with hs1 | hs1 <;> rw [hs0, hs1]
      · simp only [u, mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, mul_one, z₁, z₂]
        field_simp [hdiff]; ring
      · simp only [u, mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, one_mul, one_ne_zero, Bool.false_eq_true, z₁, z₂]
        rw [hconj, heq]; field_simp [hdiff, hden, hden_conj]; ring
      · simp only [u, mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, mul_one, one_ne_zero, Bool.false_eq_true,
          Rat.cast_neg, z₁, z₂]
        field_simp [hdiff]; ring
      · simp only [u, mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, one_ne_zero, Bool.false_eq_true,
          Rat.cast_neg, z₁, z₂]
        rw [hconj, heq]; field_simp [hdiff, hden, hden_conj]; ring
    intro hbot
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact hu_ne hu_mem

/-- Complex Hodge basis in the tensor product of four arbitrary weight-1 dimension-2 structures. -/
def mixedHodgeBasis (τ : Fin 4 → ℂ) (f : Fin 4 → Bool) : CoordTensorC 4 := fun s ↦
  ∏ k : Fin 4, if s k = 0 then (1 : ℂ) else if f k then τ k else starRingEnd ℂ (τ k)

/-- `(2, 2)`-Hodge classes of four weight-1 dimension-2 structures (`Hdg²(V₀ ⊗ V₁ ⊗ V₂ ⊗ V₃)`). -/
def mixedHodgeClasses (τ : Fin 4 → ℂ) : Submodule ℚ (CoordTensor 4) where
  carrier := {c | (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ
    {w : CoordTensorC 4 | ∃ f : Fin 4 → Bool,
      (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card = 2 ∧
      w = mixedHodgeBasis τ f}}
  add_mem' {c₁ c₂} h₁ h₂ := by
    have heq : (fun s ↦ ((c₁ + c₂) s : ℂ)) = (fun s ↦ (c₁ s : ℂ)) + (fun s ↦ (c₂ s : ℂ)) := by
      ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.add_mem _ h₁ h₂
  zero_mem' := by
    have heq : (fun s : Fin 4 → Fin 2 ↦ (((0 : CoordTensor 4) s : ℚ) : ℂ)) = 0 := by ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.zero_mem _
  smul_mem' q {c} hc := by
    have heq : (fun s ↦ ((q • c) s : ℂ)) = (q : ℂ) • (fun s ↦ (c s : ℂ)) := by ext s; simp
    rw [Set.mem_ofPred_eq, heq]; exact Submodule.smul_mem _ (q : ℂ) hc

/-- Pairing `(0, 1) | (2, 3)` subspace `P₁₂`. -/
def mixedPairing12 (τ : Fin 4 → ℂ) : Submodule ℚ (CoordTensor 4) :=
  Submodule.span ℚ {c : CoordTensor 4 |
    ∃ u ∈ mixedPairHodge (τ 0) (τ 1), ∃ v ∈ mixedPairHodge (τ 2) (τ 3),
      c = fun s ↦ u ![s 0, s 1] * v ![s 2, s 3]}

/-- Pairing `(0, 2) | (1, 3)` subspace `P₁₃`. -/
def mixedPairing13 (τ : Fin 4 → ℂ) : Submodule ℚ (CoordTensor 4) :=
  Submodule.span ℚ {c : CoordTensor 4 |
    ∃ u ∈ mixedPairHodge (τ 0) (τ 2), ∃ v ∈ mixedPairHodge (τ 1) (τ 3),
      c = fun s ↦ u ![s 0, s 2] * v ![s 1, s 3]}

/-- Pairing `(0, 3) | (1, 2)` subspace `P₁₄`. -/
def mixedPairing14 (τ : Fin 4 → ℂ) : Submodule ℚ (CoordTensor 4) :=
  Submodule.span ℚ {c : CoordTensor 4 |
    ∃ u ∈ mixedPairHodge (τ 0) (τ 3), ∃ v ∈ mixedPairHodge (τ 1) (τ 2),
      c = fun s ↦ u ![s 0, s 3] * v ![s 1, s 2]}

/-- Sum of all 3 pairwise pairing subspaces `P₁₂ ⊔ P₁₃ ⊔ P₁₄`. -/
def mixedPairingSpan (τ : Fin 4 → ℂ) : Submodule ℚ (CoordTensor 4) :=
  mixedPairing12 τ ⊔ mixedPairing13 τ ⊔ mixedPairing14 τ

/-- Helper: a vector in `mixedHodgeClasses τ` is a `ℂ`-linear combination of exactly 6 weight-2
basis vectors! -/
private lemma mem_mixedHodgeClasses_iff (τ : Fin 4 → ℂ) (c : CoordTensor 4) :
    c ∈ mixedHodgeClasses τ ↔
      ∃ z₁₂ z₃₄ z₁₃ z₂₄ z₁₄ z₂₃ : ℂ, ∀ s : Fin 4 → Fin 2,
        (c s : ℂ) =
          z₁₂ * mixedHodgeBasis τ ![true, true, false, false] s +
          z₃₄ * mixedHodgeBasis τ ![false, false, true, true] s +
          z₁₃ * mixedHodgeBasis τ ![true, false, true, false] s +
          z₂₄ * mixedHodgeBasis τ ![false, true, false, true] s +
          z₁₄ * mixedHodgeBasis τ ![true, false, false, true] s +
          z₂₃ * mixedHodgeBasis τ ![false, true, true, false] s := by
  have hset : {w : CoordTensorC 4 | ∃ f : Fin 4 → Bool,
      (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card = 2 ∧
      w = mixedHodgeBasis τ f} =
      {mixedHodgeBasis τ ![true, true, false, false],
       mixedHodgeBasis τ ![false, false, true, true],
       mixedHodgeBasis τ ![true, false, true, false],
       mixedHodgeBasis τ ![false, true, false, true],
       mixedHodgeBasis τ ![true, false, false, true],
       mixedHodgeBasis τ ![false, true, true, false]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hfeq : f = ![f 0, f 1, f 2, f 3] := by ext i; fin_cases i <;> rfl
      rw [Finset.card_filter, Fin.sum_univ_four] at hf
      rw [hfeq]
      cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
        simp [h0, h1, h2, h3] at hf ⊢
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨![true, true, false, false], by decide, rfl⟩
      · exact ⟨![false, false, true, true], by decide, rfl⟩
      · exact ⟨![true, false, true, false], by decide, rfl⟩
      · exact ⟨![false, true, false, true], by decide, rfl⟩
      · exact ⟨![true, false, false, true], by decide, rfl⟩
      · exact ⟨![false, true, true, false], by decide, rfl⟩
  change (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ _ ↔ _
  rw [hset]
  constructor
  · intro hc
    have hsp : ∀ {v₁ v₂ v₃ v₄ v₅ v₆ x : CoordTensorC 4},
        x ∈ Submodule.span ℂ ({v₁, v₂, v₃, v₄, v₅, v₆} : Set (CoordTensorC 4)) →
        ∃ a₁ a₂ a₃ a₄ a₅ a₆ : ℂ,
          x = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ + a₅ • v₅ + a₆ • v₆ := by
      intro v₁ v₂ v₃ v₄ v₅ v₆ x hx
      rw [Submodule.mem_span_insert] at hx; rcases hx with ⟨a₁, y₁, hy₁, rfl⟩
      rw [Submodule.mem_span_insert] at hy₁; rcases hy₁ with ⟨a₂, y₂, hy₂, rfl⟩
      rw [Submodule.mem_span_insert] at hy₂; rcases hy₂ with ⟨a₃, y₃, hy₃, rfl⟩
      rw [Submodule.mem_span_insert] at hy₃; rcases hy₃ with ⟨a₄, y₄, hy₄, rfl⟩
      rw [Submodule.mem_span_insert] at hy₄; rcases hy₄ with ⟨a₅, y₅, hy₅, rfl⟩
      rw [Submodule.mem_span_singleton] at hy₅; rcases hy₅ with ⟨a₆, rfl⟩
      exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, by abel⟩
    obtain ⟨z₁₂, z₃₄, z₁₃, z₂₄, z₁₄, z₂₃, hz⟩ := hsp hc
    exact ⟨z₁₂, z₃₄, z₁₃, z₂₄, z₁₄, z₂₃, fun s ↦ by
      have := congrFun hz s; simpa [Pi.add_apply, Pi.smul_apply] using this⟩
  · rintro ⟨z₁₂, z₃₄, z₁₃, z₂₄, z₁₄, z₂₃, hz⟩
    have hlin : (fun s ↦ (c s : ℂ)) =
        z₁₂ • mixedHodgeBasis τ ![true, true, false, false] +
        z₃₄ • mixedHodgeBasis τ ![false, false, true, true] +
        z₁₃ • mixedHodgeBasis τ ![true, false, true, false] +
        z₂₄ • mixedHodgeBasis τ ![false, true, false, true] +
        z₁₄ • mixedHodgeBasis τ ![true, false, false, true] +
        z₂₃ • mixedHodgeBasis τ ![false, true, true, false] :=
      funext fun s ↦ by simpa [Pi.add_apply, Pi.smul_apply] using hz s
    rw [hlin]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Helper: the 3 pairing subspaces lie inside `mixedHodgeClasses τ` (`P₁₂ ⊔ P₁₃ ⊔ P₁₄ ≤ Hdg²`). -/
private lemma mixedPairingSpan_le_mixedHodgeClasses (τ : Fin 4 → ℂ) :
    mixedPairingSpan τ ≤ mixedHodgeClasses τ := by
  have h12 : mixedPairing12 τ ≤ mixedHodgeClasses τ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change (fun s ↦ u ![s 0, s 1] * v ![s 2, s 3]) ∈ mixedHodgeClasses τ
    rw [mem_mixedHodgeClasses_iff]
    rw [show u ∈ mixedPairHodge (τ 0) (τ 1) ↔
        (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 0) (τ 1) ![true, false],
           mixedPairHodgeBasis (τ 0) (τ 1) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hu
    rw [show v ∈ mixedPairHodge (τ 2) (τ 3) ↔
        (fun s ↦ (v s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 2) (τ 3) ![true, false],
           mixedPairHodgeBasis (τ 2) (τ 3) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hv
    rcases hu with ⟨a₁, a₂, ha⟩; rcases hv with ⟨b₁, b₂, hb⟩
    refine ⟨0, 0, a₁ * b₁, a₂ * b₂, a₁ * b₂, a₂ * b₁, fun s ↦ ?_⟩
    have ha' := congrFun ha.symm ![s 0, s 1]
    have hb' := congrFun hb.symm ![s 2, s 3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceIte] at ha' hb'
    simp only [Rat.cast_mul, ha', hb', mixedHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    ring
  have h13 : mixedPairing13 τ ≤ mixedHodgeClasses τ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change (fun s ↦ u ![s 0, s 2] * v ![s 1, s 3]) ∈ mixedHodgeClasses τ
    rw [mem_mixedHodgeClasses_iff]
    rw [show u ∈ mixedPairHodge (τ 0) (τ 2) ↔
        (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 0) (τ 2) ![true, false],
           mixedPairHodgeBasis (τ 0) (τ 2) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hu
    rw [show v ∈ mixedPairHodge (τ 1) (τ 3) ↔
        (fun s ↦ (v s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 1) (τ 3) ![true, false],
           mixedPairHodgeBasis (τ 1) (τ 3) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hv
    rcases hu with ⟨a₁, a₂, ha⟩; rcases hv with ⟨b₁, b₂, hb⟩
    refine ⟨a₁ * b₁, a₂ * b₂, 0, 0, a₁ * b₂, a₂ * b₁, fun s ↦ ?_⟩
    have ha' := congrFun ha.symm ![s 0, s 2]
    have hb' := congrFun hb.symm ![s 1, s 3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceIte] at ha' hb'
    simp only [Rat.cast_mul, ha', hb', mixedHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    ring
  have h14 : mixedPairing14 τ ≤ mixedHodgeClasses τ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change (fun s ↦ u ![s 0, s 3] * v ![s 1, s 2]) ∈ mixedHodgeClasses τ
    rw [mem_mixedHodgeClasses_iff]
    rw [show u ∈ mixedPairHodge (τ 0) (τ 3) ↔
        (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 0) (τ 3) ![true, false],
           mixedPairHodgeBasis (τ 0) (τ 3) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hu
    rw [show v ∈ mixedPairHodge (τ 1) (τ 2) ↔
        (fun s ↦ (v s : ℂ)) ∈ Submodule.span ℂ
          {mixedPairHodgeBasis (τ 1) (τ 2) ![true, false],
           mixedPairHodgeBasis (τ 1) (τ 2) ![false, true]} from Iff.rfl,
        Submodule.mem_span_pair] at hv
    rcases hu with ⟨a₁, a₂, ha⟩; rcases hv with ⟨b₁, b₂, hb⟩
    refine ⟨a₁ * b₁, a₂ * b₂, a₁ * b₂, a₂ * b₁, 0, 0, fun s ↦ ?_⟩
    have ha' := congrFun ha.symm ![s 0, s 3]
    have hb' := congrFun hb.symm ![s 1, s 2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceIte] at ha' hb'
    simp only [Rat.cast_mul, ha', hb', mixedHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    ring
  exact sup_le (sup_le h12 h13) h14

/-- Helper: the 16-dimensional basis `mixedHodgeBasis τ` is `ℂ`-linearly independent (`∀ k, τ k ≠ τ̄ k`). -/
private lemma mixedHodgeBasis_linearIndependent (τ : Fin 4 → ℂ)
    (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k)) :
    LinearIndependent ℂ (mixedHodgeBasis τ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Induction on coordinates by contracting with `(τ k, -1)` / `(τ̄ k, -1)`:
  have h1 : ∀ (k : Fin 4) (b : Bool),
      let w0 := if b then starRingEnd ℂ (τ k) else τ k
      ∀ b' : Bool,
        w0 * (1 : ℂ) + (-1 : ℂ) * (if b' then τ k else starRingEnd ℂ (τ k)) =
          if b' = b then (if b then starRingEnd ℂ (τ k) - τ k else τ k - starRingEnd ℂ (τ k))
          else 0 := by
    intro k b w0 b'
    cases b <;> cases b' <;> simp [w0, sub_eq_add_neg]
  intro f
  let dual (s : Fin 4 → Fin 2) : ℂ :=
    ∏ k : Fin 4, if s k = 0 then (if f k then starRingEnd ℂ (τ k) else τ k) else (-1 : ℂ)
  have hsum0 : ∑ s : Fin 4 → Fin 2, dual s * (∑ f' : Fin 4 → Bool, g f' • mixedHodgeBasis τ f') s =
      0 := by
    rw [hg]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hterm : ∀ f' : Fin 4 → Bool,
      ∑ s : Fin 4 → Fin 2, dual s * (g f' * mixedHodgeBasis τ f' s) =
        g f' * ∏ k : Fin 4,
          ((if f k then starRingEnd ℂ (τ k) else τ k) * 1 +
            (-1 : ℂ) * (if f' k then τ k else starRingEnd ℂ (τ k))) := by
    intro f'
    have hfactor : ∀ s : Fin 4 → Fin 2,
        dual s * (g f' * mixedHodgeBasis τ f' s) =
          g f' * ∏ k : Fin 4,
            ((if s k = 0 then (if f k then starRingEnd ℂ (τ k) else τ k) else (-1 : ℂ)) *
              (if s k = 0 then (1 : ℂ) else if f' k then τ k else starRingEnd ℂ (τ k))) := by
      intro s
      dsimp only [dual, mixedHodgeBasis]
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    have hps := Fintype.prod_sum (fun (k : Fin 4) (a : Fin 2) ↦
      (if a = 0 then (if f k then starRingEnd ℂ (τ k) else τ k) else (-1 : ℂ)) *
      (if a = 0 then (1 : ℂ) else if f' k then τ k else starRingEnd ℂ (τ k)))
    rw [← hps]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]; simp
  simp_rw [hterm] at hsum0
  have hprod_ne : ∀ f' : Fin 4 → Bool,
      (∏ k : Fin 4, ((if f k then starRingEnd ℂ (τ k) else τ k) * 1 +
        (-1 : ℂ) * (if f' k then τ k else starRingEnd ℂ (τ k)))) =
      if f' = f then
        ∏ k : Fin 4, (if f k then starRingEnd ℂ (τ k) - τ k else τ k - starRingEnd ℂ (τ k))
      else 0 := by
    intro f'
    by_cases hff' : f' = f
    · rw [hff', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have := h1 k (f k) (f k); simpa using this
    · simp only [hff', ↓reduceIte]
      have hex : ∃ k : Fin 4, f' k ≠ f k := by
        by_contra hall; push Not at hall; exact hff' (funext hall)
      rcases hex with ⟨k₀, hk₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      have := h1 k₀ (f k₀) (f' k₀); simpa [hk₀] using this
  simp_rw [hprod_ne] at hsum0
  rw [Finset.sum_eq_single f] at hsum0
  · simp only [↓reduceIte] at hsum0
    have hnz : ∏ k : Fin 4,
        (if f k then starRingEnd ℂ (τ k) - τ k else τ k - starRingEnd ℂ (τ k)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      cases f k
      · simp [sub_ne_zero.mpr (hτ k)]
      · simp [sub_ne_zero.mpr (hτ k).symm]
    exact (mul_eq_zero.mp hsum0).resolve_right hnz
  · intro f' _ hf'; simp only [hf', ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ f) h

/-- Helper: for `c ∈ mixedHodgeClasses τ`, the 6 coefficients form conjugate pairs (`z₃₄ = z̄₁₂`,
`z₂₄ = z̄₁₃`, `z₂₃ = z̄₁₄`). -/
private lemma mem_mixedHodgeClasses_conj_iff (τ : Fin 4 → ℂ)
    (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k)) (c : CoordTensor 4) :
    c ∈ mixedHodgeClasses τ ↔
      ∃ z₁₂ z₁₃ z₁₄ : ℂ, ∀ s : Fin 4 → Fin 2,
        (c s : ℂ) =
          z₁₂ * mixedHodgeBasis τ ![true, true, false, false] s +
          starRingEnd ℂ z₁₂ * mixedHodgeBasis τ ![false, false, true, true] s +
          z₁₃ * mixedHodgeBasis τ ![true, false, true, false] s +
          starRingEnd ℂ z₁₃ * mixedHodgeBasis τ ![false, true, false, true] s +
          z₁₄ * mixedHodgeBasis τ ![true, false, false, true] s +
          starRingEnd ℂ z₁₄ * mixedHodgeBasis τ ![false, true, true, false] s := by
  rw [mem_mixedHodgeClasses_iff]
  constructor
  · rintro ⟨z₁₂, z₃₄, z₁₃, z₂₄, z₁₄, z₂₃, hz⟩
    have hconj_basis : ∀ (f : Fin 4 → Bool) (s : Fin 4 → Fin 2),
        starRingEnd ℂ (mixedHodgeBasis τ f s) = mixedHodgeBasis τ (fun k ↦ !(f k)) s := by
      intro f s
      simp only [mixedHodgeBasis, map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hs : s k = 0
      · simp only [hs, ↓reduceIte, map_one]
      · simp only [hs, ↓reduceIte]
        by_cases hfk : f k = true <;> simp [hfk]
    have hdiff : ∀ s : Fin 4 → Fin 2,
        (z₁₂ - starRingEnd ℂ z₃₄) * mixedHodgeBasis τ ![true, true, false, false] s +
        (z₃₄ - starRingEnd ℂ z₁₂) * mixedHodgeBasis τ ![false, false, true, true] s +
        (z₁₃ - starRingEnd ℂ z₂₄) * mixedHodgeBasis τ ![true, false, true, false] s +
        (z₂₄ - starRingEnd ℂ z₁₃) * mixedHodgeBasis τ ![false, true, false, true] s +
        (z₁₄ - starRingEnd ℂ z₂₃) * mixedHodgeBasis τ ![true, false, false, true] s +
        (z₂₃ - starRingEnd ℂ z₁₄) * mixedHodgeBasis τ ![false, true, true, false] s = 0 := by
      intro s
      have hc1 := hz s
      have hc2 := congrArg (starRingEnd ℂ) (hz s)
      rw [map_ratCast] at hc2
      simp only [map_add, map_mul, hconj_basis] at hc2
      have hf1 : (fun k : Fin 4 ↦ !(![true, true, false, false] k)) =
          ![false, false, true, true] := by ext k; fin_cases k <;> rfl
      have hf2 : (fun k : Fin 4 ↦ !(![false, false, true, true] k)) =
          ![true, true, false, false] := by ext k; fin_cases k <;> rfl
      have hf3 : (fun k : Fin 4 ↦ !(![true, false, true, false] k)) =
          ![false, true, false, true] := by ext k; fin_cases k <;> rfl
      have hf4 : (fun k : Fin 4 ↦ !(![false, true, false, true] k)) =
          ![true, false, true, false] := by ext k; fin_cases k <;> rfl
      have hf5 : (fun k : Fin 4 ↦ !(![true, false, false, true] k)) =
          ![false, true, true, false] := by ext k; fin_cases k <;> rfl
      have hf6 : (fun k : Fin 4 ↦ !(![false, true, true, false] k)) =
          ![true, false, false, true] := by ext k; fin_cases k <;> rfl
      rw [hf1, hf2, hf3, hf4, hf5, hf6] at hc2
      linear_combination hc1.symm - hc2.symm
    let g : (Fin 4 → Bool) → ℂ := fun f ↦
      if f = ![true, true, false, false] then z₁₂ - starRingEnd ℂ z₃₄
      else if f = ![false, false, true, true] then z₃₄ - starRingEnd ℂ z₁₂
      else if f = ![true, false, true, false] then z₁₃ - starRingEnd ℂ z₂₄
      else if f = ![false, true, false, true] then z₂₄ - starRingEnd ℂ z₁₃
      else if f = ![true, false, false, true] then z₁₄ - starRingEnd ℂ z₂₃
      else if f = ![false, true, true, false] then z₂₃ - starRingEnd ℂ z₁₄
      else 0
    have hsum_g : ∑ f : Fin 4 → Bool, g f • mixedHodgeBasis τ f = 0 := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      let S6 : Finset (Fin 4 → Bool) :=
        {![true, true, false, false], ![false, false, true, true],
         ![true, false, true, false], ![false, true, false, true],
         ![true, false, false, true], ![false, true, true, false]}
      rw [← Finset.sum_subset (Finset.subset_univ S6)]
      · dsimp only [S6]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        dsimp only [g]
        have h1 := hdiff s
        simpa [add_assoc] using h1
      · intro f _ hf
        have hg0 : g f = 0 := by
          dsimp only [g]
          have h1 : f ≠ ![true, true, false, false] := fun h ↦ hf (by simp [S6, h])
          have h2 : f ≠ ![false, false, true, true] := fun h ↦ hf (by simp [S6, h])
          have h3 : f ≠ ![true, false, true, false] := fun h ↦ hf (by simp [S6, h])
          have h4 : f ≠ ![false, true, false, true] := fun h ↦ hf (by simp [S6, h])
          have h5 : f ≠ ![true, false, false, true] := fun h ↦ hf (by simp [S6, h])
          have h6 : f ≠ ![false, true, true, false] := fun h ↦ hf (by simp [S6, h])
          simp [h1, h2, h3, h4, h5, h6]
        rw [hg0, zero_mul]
    have hg0 := Fintype.linearIndependent_iff.mp (mixedHodgeBasis_linearIndependent τ hτ) g hsum_g
    have h34 : z₃₄ = starRingEnd ℂ z₁₂ :=
      sub_eq_zero.mp (by simpa [g] using hg0 ![false, false, true, true])
    have h24 : z₂₄ = starRingEnd ℂ z₁₃ :=
      sub_eq_zero.mp (by simpa [g] using hg0 ![false, true, false, true])
    have h23 : z₂₃ = starRingEnd ℂ z₁₄ :=
      sub_eq_zero.mp (by simpa [g] using hg0 ![false, true, true, false])
    rw [h34, h24, h23] at hz
    exact ⟨z₁₂, z₁₃, z₁₄, hz⟩
  · rintro ⟨z₁₂, z₁₃, z₁₄, hz⟩
    exact ⟨z₁₂, starRingEnd ℂ z₁₂, z₁₃, starRingEnd ℂ z₁₃, z₁₄, starRingEnd ℂ z₁₄, hz⟩

/-- `GL₂(ℚ)` coordinate-`k` change of basis: when `τ_k = (a τ₀ + b) / (c τ₀ + d)`, it
isomorphically transports `mixedHodgeClasses` and `mixedPairingSpan`! -/
private def coordSlotAct (k : Fin 4) (a b c d : ℚ) : CoordTensor 4 →ₗ[ℚ] CoordTensor 4 where
  toFun := fun x s ↦
    if s k = 0 then
      d * x (Function.update s k 0) + c * x (Function.update s k 1)
    else
      b * x (Function.update s k 0) + a * x (Function.update s k 1)
  map_add' := fun x₁ x₂ ↦ by
    ext s; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' := fun q x ↦ by
    ext s; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma coordSlotAct_comp_inv (k : Fin 4) {a b c d : ℚ} (hdet : a * d - b * c ≠ 0)
    (x : CoordTensor 4) :
    coordSlotAct k (d / (a * d - b * c)) (-b / (a * d - b * c))
      (-c / (a * d - b * c)) (a / (a * d - b * c)) (coordSlotAct k a b c d x) = x := by
  ext s
  dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Function.update_self, ↓reduceIte, Function.update_idem, one_ne_zero, Fin.isValue]
  by_cases hs : s k = 0
  · simp only [hs, ↓reduceIte]
    have hs0 : Function.update s k 0 = s := by
      ext j; by_cases hj : j = k <;> simp [hj, hs]
    rw [hs0]; field_simp [hdet]; ring
  · have hs1 : s k = 1 := by generalize s k = v at hs ⊢; fin_cases v <;> simp_all
    simp only [hs, ↓reduceIte]
    have hs1' : Function.update s k 1 = s := by
      ext j; by_cases hj : j = k <;> simp [hj, hs1]
    rw [hs1']; field_simp [hdet]; ring

/-- Helper: when `τ k = (a τ₀ + b) / (c τ₀ + d)`, `coordSlotAct k a b c d` maps
`mixedHodgeClasses (update τ k τ₀)` into `mixedHodgeClasses τ`! -/
private lemma coordSlotAct_maps_mixedHodgeClasses (τ : Fin 4 → ℂ) (k : Fin 4)
    {τ₀ : ℂ} {a b c d : ℚ} (hden : (c : ℂ) * τ₀ + (d : ℂ) ≠ 0)
    (heq : τ k = ((a : ℂ) * τ₀ + (b : ℂ)) / ((c : ℂ) * τ₀ + (d : ℂ)))
    {x : CoordTensor 4} (hx : x ∈ mixedHodgeClasses (Function.update τ k τ₀)) :
    coordSlotAct k a b c d x ∈ mixedHodgeClasses τ := by
  have hact_basis : ∀ (f : Fin 4 → Bool) (s : Fin 4 → Fin 2),
      (if s k = 0 then
        (d : ℂ) * mixedHodgeBasis (Function.update τ k τ₀) f (Function.update s k 0) +
        (c : ℂ) * mixedHodgeBasis (Function.update τ k τ₀) f (Function.update s k 1)
      else
        (b : ℂ) * mixedHodgeBasis (Function.update τ k τ₀) f (Function.update s k 0) +
        (a : ℂ) * mixedHodgeBasis (Function.update τ k τ₀) f (Function.update s k 1)) =
      (if f k then (c : ℂ) * τ₀ + (d : ℂ) else (c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)) *
        mixedHodgeBasis τ f s := by
    intro f s
    let rest : ℂ := ∏ j ∈ Finset.univ.erase k,
      if s j = 0 then (1 : ℂ) else if f j then τ j else starRingEnd ℂ (τ j)
    have hprod_upd : ∀ v : Fin 2,
        mixedHodgeBasis (Function.update τ k τ₀) f (Function.update s k v) =
          (if v = 0 then (1 : ℂ) else if f k then τ₀ else starRingEnd ℂ τ₀) * rest := by
      intro v
      dsimp only [mixedHodgeBasis, rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hjk]
    have hprod_s : mixedHodgeBasis τ f s =
        (if s k = 0 then (1 : ℂ) else if f k then τ k else starRingEnd ℂ (τ k)) * rest := by
      dsimp only [mixedHodgeBasis, rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [hprod_upd 0, hprod_upd 1, hprod_s]
    have hconj : starRingEnd ℂ (τ k) =
        ((a : ℂ) * starRingEnd ℂ τ₀ + (b : ℂ)) / ((c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)) := by
      rw [heq, map_div₀, map_add, map_add, map_mul, map_mul, map_ratCast, map_ratCast,
        map_ratCast, map_ratCast]
    have hden_conj : (c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ) ≠ 0 := by
      intro h0
      have hc0 := congrArg (starRingEnd ℂ) h0
      simp only [map_add, map_mul, map_ratCast, starRingEnd_self_apply, map_zero] at hc0
      exact hden hc0
    simp only [↓reduceIte, one_ne_zero, one_mul]
    by_cases hsk : s k = 0 <;> cases hfk : f k <;>
      simp only [hsk, ↓reduceIte, Bool.false_eq_true, one_mul]
    · ring
    · ring
    · rw [hconj]
      have h := mul_div_cancel₀ ((a : ℂ) * starRingEnd ℂ τ₀ + (b : ℂ)) hden_conj
      linear_combination -rest * h
    · rw [heq]
      have h := mul_div_cancel₀ ((a : ℂ) * τ₀ + (b : ℂ)) hden
      linear_combination -rest * h
  rw [mem_mixedHodgeClasses_iff] at hx ⊢
  rcases hx with ⟨z₁₂, z₃₄, z₁₃, z₂₄, z₁₄, z₂₃, hz⟩
  let fac (f : Fin 4 → Bool) : ℂ :=
    if f k then (c : ℂ) * τ₀ + (d : ℂ) else (c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)
  refine ⟨z₁₂ * fac ![true, true, false, false], z₃₄ * fac ![false, false, true, true],
    z₁₃ * fac ![true, false, true, false], z₂₄ * fac ![false, true, false, true],
    z₁₄ * fac ![true, false, false, true], z₂₃ * fac ![false, true, true, false], fun s ↦ ?_⟩
  dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
  have h0 := hz (Function.update s k 0)
  have h1 := hz (Function.update s k 1)
  have hcast : ((if s k = 0 then d * x (Function.update s k 0) + c * x (Function.update s k 1)
      else b * x (Function.update s k 0) + a * x (Function.update s k 1) : ℚ) : ℂ) =
      if s k = 0 then (d : ℂ) * (x (Function.update s k 0) : ℂ) +
          (c : ℂ) * (x (Function.update s k 1) : ℂ)
      else (b : ℂ) * (x (Function.update s k 0) : ℂ) +
          (a : ℂ) * (x (Function.update s k 1) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hcast, h0, h1]
  have hb1 := hact_basis ![true, true, false, false] s
  have hb2 := hact_basis ![false, false, true, true] s
  have hb3 := hact_basis ![true, false, true, false] s
  have hb4 := hact_basis ![false, true, false, true] s
  have hb5 := hact_basis ![true, false, false, true] s
  have hb6 := hact_basis ![false, true, true, false] s
  by_cases hsk : s k = 0
  · simp only [hsk, ↓reduceIte] at hb1 hb2 hb3 hb4 hb5 hb6 ⊢
    dsimp only [fac]
    linear_combination z₁₂ * hb1 + z₃₄ * hb2 + z₁₃ * hb3 + z₂₄ * hb4 + z₁₄ * hb5 + z₂₃ * hb6
  · simp only [hsk, ↓reduceIte] at hb1 hb2 hb3 hb4 hb5 hb6 ⊢
    dsimp only [fac]
    linear_combination z₁₂ * hb1 + z₃₄ * hb2 + z₁₃ * hb3 + z₂₄ * hb4 + z₁₄ * hb5 + z₂₃ * hb6

/-- Helper: `coordSlotAct k a b c d` maps `mixedPairingSpan (update τ k τ₀)` into
`mixedPairingSpan τ`! -/
private lemma coordSlotAct_maps_mixedPairingSpan (τ : Fin 4 → ℂ) (k : Fin 4)
    {τ₀ : ℂ} {a b c d : ℚ} (hden : (c : ℂ) * τ₀ + (d : ℂ) ≠ 0)
    (heq : τ k = ((a : ℂ) * τ₀ + (b : ℂ)) / ((c : ℂ) * τ₀ + (d : ℂ)))
    {x : CoordTensor 4} (hx : x ∈ mixedPairingSpan (Function.update τ k τ₀)) :
    coordSlotAct k a b c d x ∈ mixedPairingSpan τ := by
  have hden_conj : (c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ) ≠ 0 := by
    intro h0
    have hc0 := congrArg (starRingEnd ℂ) h0
    simp only [map_add, map_mul, map_ratCast, starRingEnd_self_apply, map_zero] at hc0
    exact hden hc0
  have hconj : starRingEnd ℂ (τ k) =
      ((a : ℂ) * starRingEnd ℂ τ₀ + (b : ℂ)) / ((c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)) := by
    rw [heq, map_div₀, map_add, map_add, map_mul, map_mul, map_ratCast, map_ratCast,
      map_ratCast, map_ratCast]
  have hpairL : ∀ (σ : ℂ) (u : CoordTensor 2), u ∈ mixedPairHodge τ₀ σ →
      (fun t : Fin 2 → Fin 2 ↦
        if t 0 = 0 then d * u ![0, t 1] + c * u ![1, t 1]
        else b * u ![0, t 1] + a * u ![1, t 1]) ∈ mixedPairHodge (τ k) σ := by
    intro σ u hu
    rw [show u ∈ mixedPairHodge τ₀ σ ↔ (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
      {mixedPairHodgeBasis τ₀ σ ![true, false], mixedPairHodgeBasis τ₀ σ ![false, true]}
      from Iff.rfl, Submodule.mem_span_pair] at hu
    rcases hu with ⟨z₁, z₂, hz⟩
    change (fun t ↦ _) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨z₁ * ((c : ℂ) * τ₀ + (d : ℂ)), z₂ * ((c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)), ?_⟩
    ext t
    have h0 := congrFun hz.symm ![0, t 1]
    have h1 := congrFun hz.symm ![1, t 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      one_ne_zero, Bool.false_eq_true, one_mul] at h0 h1 ⊢
    by_cases ht0 : t 0 = 0 <;> by_cases ht1 : t 1 = 0 <;>
      simp only [ht0, ht1, ↓reduceIte, mul_one, one_mul] at h0 h1 ⊢
    · push_cast; rw [h0, h1]; ring
    · push_cast; rw [h0, h1]; ring
    · push_cast; rw [h0, h1, hconj, heq]; field_simp [hden, hden_conj]; ring
    · push_cast; rw [h0, h1, hconj, heq]; field_simp [hden, hden_conj]; ring
  have hpairR : ∀ (σ : ℂ) (u : CoordTensor 2), u ∈ mixedPairHodge σ τ₀ →
      (fun t : Fin 2 → Fin 2 ↦
        if t 1 = 0 then d * u ![t 0, 0] + c * u ![t 0, 1]
        else b * u ![t 0, 0] + a * u ![t 0, 1]) ∈ mixedPairHodge σ (τ k) := by
    intro σ u hu
    rw [show u ∈ mixedPairHodge σ τ₀ ↔ (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
      {mixedPairHodgeBasis σ τ₀ ![true, false], mixedPairHodgeBasis σ τ₀ ![false, true]}
      from Iff.rfl, Submodule.mem_span_pair] at hu
    rcases hu with ⟨z₁, z₂, hz⟩
    change (fun t ↦ _) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨z₁ * ((c : ℂ) * starRingEnd ℂ τ₀ + (d : ℂ)), z₂ * ((c : ℂ) * τ₀ + (d : ℂ)), ?_⟩
    ext t
    have h0 := congrFun hz.symm ![t 0, 0]
    have h1 := congrFun hz.symm ![t 0, 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      one_ne_zero, Bool.false_eq_true, mul_one] at h0 h1 ⊢
    by_cases ht1 : t 1 = 0 <;> by_cases ht0 : t 0 = 0 <;>
      simp only [ht0, ht1, ↓reduceIte, mul_one, one_mul] at h0 h1 ⊢
    · push_cast; rw [h0, h1]; ring
    · push_cast; rw [h0, h1]; ring
    · push_cast; rw [h0, h1, hconj, heq]; field_simp [hden, hden_conj]; ring
    · push_cast; rw [h0, h1, hconj, heq]; field_simp [hden, hden_conj]; ring
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have h12 : ∀ y ∈ mixedPairing12 (Function.update τ k τ₀),
      coordSlotAct k a b c d y ∈ mixedPairing12 τ := by
    intro y hy
    refine Submodule.span_induction
      (p := fun w _ ↦ coordSlotAct k a b c d w ∈ mixedPairing12 τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hy
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases hk4 with rfl | rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at hu hv
      refine Submodule.subset_span ⟨_, hpairL (τ 1) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 0 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at hu hv
      refine Submodule.subset_span ⟨_, hpairR (τ 0) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 1 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairL (τ 3) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 2 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairR (τ 2) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 3 = 0 <;> simp [hs] <;> ring
  have h13 : ∀ y ∈ mixedPairing13 (Function.update τ k τ₀),
      coordSlotAct k a b c d y ∈ mixedPairing13 τ := by
    intro y hy
    refine Submodule.span_induction
      (p := fun w _ ↦ coordSlotAct k a b c d w ∈ mixedPairing13 τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hy
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases hk4 with rfl | rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at hu hv
      refine Submodule.subset_span ⟨_, hpairL (τ 2) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 0 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairL (τ 3) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 1 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hu hv
      refine Submodule.subset_span ⟨_, hpairR (τ 0) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 2 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairR (τ 1) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 3 = 0 <;> simp [hs] <;> ring
  have h14 : ∀ y ∈ mixedPairing14 (Function.update τ k τ₀),
      coordSlotAct k a b c d y ∈ mixedPairing14 τ := by
    intro y hy
    refine Submodule.span_induction
      (p := fun w _ ↦ coordSlotAct k a b c d w ∈ mixedPairing14 τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hy
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases hk4 with rfl | rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at hu hv
      refine Submodule.subset_span ⟨_, hpairL (τ 3) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 0 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairL (τ 2) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 1 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hu hv
      refine Submodule.subset_span ⟨u, hu, _, hpairR (τ 1) v hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 2 = 0 <;> simp [hs] <;> ring
    · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hu hv
      refine Submodule.subset_span ⟨_, hpairR (τ 0) u hu, v, hv, ?_⟩
      ext s; dsimp only [coordSlotAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s 3 = 0 <;> simp [hs] <;> ring
  rcases Submodule.mem_sup.mp hx with ⟨x₁₂, hx₁₂, x₁₄, hx₁₄, rfl⟩
  rcases Submodule.mem_sup.mp hx₁₂ with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, map_add]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (h12 x₁ hx₁)))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (h13 x₂ hx₂))))
    (Submodule.mem_sup_right (h14 x₁₄ hx₁₄))

/-- Helper: replacing the coordinate-`k` period by an isogenous `τ₀` preserves the pairing
theorem! -/
private lemma mixedHodge_eq_pairings_of_isogenous_slot {τ : Fin 4 → ℂ}
    (hτ : ∀ j : Fin 4, τ j ≠ starRingEnd ℂ (τ j)) (k : Fin 4)
    {τ₀ : ℂ} (hτ₀ : τ₀ ≠ starRingEnd ℂ τ₀) (hiso : IsIsogenous τ₀ (τ k))
    (hupd : mixedHodgeClasses (Function.update τ k τ₀) ≤
      mixedPairingSpan (Function.update τ k τ₀)) :
    mixedHodgeClasses τ ≤ mixedPairingSpan τ := by
  rcases hiso with ⟨a, b, c, d, hdet, hden, heq⟩
  intro x hx
  have hsym := isIsogenous_symm hτ₀ (hτ k) ⟨a, b, c, d, hdet, hden, heq⟩
  let det := a * d - b * c
  have hden_inv : ((-c / det : ℚ) : ℂ) * τ k + ((a / det : ℚ) : ℂ) ≠ 0 := by
    have hcd : (-c / det) ≠ 0 ∨ (a / det) ≠ 0 := by
      by_contra h0; push Not at h0
      have hc0 : c = 0 := by
        have := (div_eq_zero_iff.mp h0.1).resolve_right hdet; linarith
      have ha0 : a = 0 := (div_eq_zero_iff.mp h0.2).resolve_right hdet
      rw [hc0, ha0] at hdet; norm_num at hdet
    exact rat_linear_ne_zero_of_ne_conj (hτ k) hcd
  have heq_inv : τ₀ =
      (((d / det : ℚ) : ℂ) * τ k + ((-b / det : ℚ) : ℂ)) /
      (((-c / det : ℚ) : ℂ) * τ k + ((a / det : ℚ) : ℂ)) := by
    have hdetC : ((det : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hdet
    rw [eq_div_iff hden_inv, heq]
    have h1 : (((-c / det : ℚ) : ℂ) * (((a : ℂ) * τ₀ + (b : ℂ)) / ((c : ℂ) * τ₀ + (d : ℂ))) +
        ((a / det : ℚ) : ℂ)) * (((det : ℚ) : ℂ) * ((c : ℂ) * τ₀ + (d : ℂ))) =
        (-((c : ℂ)) * ((a : ℂ) * τ₀ + (b : ℂ)) + (a : ℂ) * ((c : ℂ) * τ₀ + (d : ℂ))) := by
      push_cast; field_simp [hdetC, hden]
    have h2 : (((d / det : ℚ) : ℂ) * (((a : ℂ) * τ₀ + (b : ℂ)) / ((c : ℂ) * τ₀ + (d : ℂ))) +
        ((-b / det : ℚ) : ℂ)) * (((det : ℚ) : ℂ) * ((c : ℂ) * τ₀ + (d : ℂ))) =
        ((d : ℂ) * ((a : ℂ) * τ₀ + (b : ℂ)) - (b : ℂ) * ((c : ℂ) * τ₀ + (d : ℂ))) := by
      push_cast
      have hd1 := div_mul_cancel₀ (d : ℂ) hdetC
      have hd2 := div_mul_cancel₀ (-(b : ℂ)) hdetC
      have hd3 := div_mul_cancel₀ ((a : ℂ) * τ₀ + (b : ℂ)) hden
      linear_combination ((a : ℂ) * τ₀ + (b : ℂ)) * hd1 +
        ((d : ℂ) / (det : ℂ) * (det : ℂ)) * hd3 + ((c : ℂ) * τ₀ + (d : ℂ)) * hd2
    apply mul_right_cancel₀ (mul_ne_zero hdetC hden)
    rw [mul_assoc, h1, h2]; ring
  let y := coordSlotAct k (d / det) (-b / det) (-c / det) (a / det) x
  have hy_hdg : y ∈ mixedHodgeClasses (Function.update τ k τ₀) := by
    have h1 := coordSlotAct_maps_mixedHodgeClasses (Function.update τ k τ₀) k hden_inv
      (by rw [Function.update_self]; exact heq_inv)
      (by rwa [Function.update_idem, Function.update_eq_self])
    exact h1
  have hy_pair : y ∈ mixedPairingSpan (Function.update τ k τ₀) := hupd hy_hdg
  have hx_eq : coordSlotAct k a b c d y = x := by
    dsimp only [y]
    have hdet0 : det ≠ 0 := hdet
    have hf : (d / det) * (a / det) - (-b / det) * (-c / det) = 1 / det := by
      dsimp only [det]; field_simp [hdet]
    have hdet' : (d / det) * (a / det) - (-b / det) * (-c / det) ≠ 0 := by
      rw [hf]; exact one_div_ne_zero hdet0
    have hinv := coordSlotAct_comp_inv k hdet' x
    have h1 : (a / det) / ((d / det) * (a / det) - (-b / det) * (-c / det)) = a := by
      rw [hf]; field_simp [hdet0]
    have h2 : -(-b / det) / ((d / det) * (a / det) - (-b / det) * (-c / det)) = b := by
      rw [hf]; field_simp [hdet0]
    have h3 : -(-c / det) / ((d / det) * (a / det) - (-b / det) * (-c / det)) = c := by
      rw [hf]; field_simp [hdet0]
    have h4 : (d / det) / ((d / det) * (a / det) - (-b / det) * (-c / det)) = d := by
      rw [hf]; field_simp [hdet0]
    rwa [h1, h2, h3, h4] at hinv
  rw [← hx_eq]
  exact coordSlotAct_maps_mixedPairingSpan τ k hden heq hy_pair

/-- Helper: `coordPermAct 4 σ` maps `mixedPairingSpan (τ ∘ σ)` into
`mixedPairingSpan τ`! -/
private lemma coordPermAct_maps_mixedPairingSpan (τ : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4))
    {y : CoordTensor 4} (hy : y ∈ mixedPairingSpan (τ ∘ σ)) :
    coordPermAct 4 σ y ∈ mixedPairingSpan τ := by
  have hpair_symm : ∀ (τ₁ τ₂ : ℂ) (u : CoordTensor 2),
      u ∈ mixedPairHodge τ₁ τ₂ → (fun s ↦ u ![s 1, s 0]) ∈ mixedPairHodge τ₂ τ₁ := by
    intro τ₁ τ₂ u hu
    rw [show u ∈ mixedPairHodge τ₁ τ₂ ↔ (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
      {mixedPairHodgeBasis τ₁ τ₂ ![true, false], mixedPairHodgeBasis τ₁ τ₂ ![false, true]}
      from Iff.rfl, Submodule.mem_span_pair] at hu
    rcases hu with ⟨z₁, z₂, hz⟩
    change (fun s ↦ _) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨z₂, z₁, funext fun s ↦ ?_⟩
    have h := congrFun hz.symm ![s 1, s 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPairHodgeBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceIte] at h ⊢
    rw [h]; ring
  have hpair_prod_mem : ∀ (i j k l : Fin 4),
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∀ (u : CoordTensor 2) (v : CoordTensor 2),
        u ∈ mixedPairHodge (τ i) (τ j) → v ∈ mixedPairHodge (τ k) (τ l) →
        (fun s : Fin 4 → Fin 2 ↦ u ![s i, s j] * v ![s k, s l]) ∈ mixedPairingSpan τ := by
    intro i j k l hij hik hil hjk hjl hkl u v hu hv
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp_all only [ne_eq, not_true_eq_false, Fin.isValue]
    · exact Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨u, hu, _, hpair_symm _ _ v hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨u, hu, _, hpair_symm _ _ v hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨u, hu, _, hpair_symm _ _ v hv, by ext s; simp⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, v, hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, _, hpair_symm _ _ v hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨v, hv, u, hu, by ext s; simp [mul_comm]⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ v hv, u, hu, by ext s; simp [mul_comm]⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨v, hv, u, hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ v hv, u, hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, v, hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, _, hpair_symm _ _ v hv, by ext s; simp⟩))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨v, hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨_, hpair_symm _ _ v hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, hv, u, hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨_, hpair_symm _ _ v hv, u, hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, v, hv, by ext s; simp⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, hpair_symm _ _ u hu, _, hpair_symm _ _ v hv, by ext s; simp⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨v, hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span
        ⟨_, hpair_symm _ _ v hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span
        ⟨_, hpair_symm _ _ v hv, _, hpair_symm _ _ u hu, by ext s; simp [mul_comm]⟩))
  rcases Submodule.mem_sup.mp hy with ⟨w₁₂, hw₁₂, w₁₄, hw₁₄, rfl⟩
  rcases Submodule.mem_sup.mp hw₁₂ with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [map_add, map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.span_induction
      (p := fun y _ ↦ coordPermAct 4 σ y ∈ mixedPairingSpan τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hw₁
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hpair_prod_mem (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      u v hu hv
  · refine Submodule.span_induction
      (p := fun y _ ↦ coordPermAct 4 σ y ∈ mixedPairingSpan τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hw₂
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hpair_prod_mem (σ 0) (σ 2) (σ 1) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      u v hu hv
  · refine Submodule.span_induction
      (p := fun y _ ↦ coordPermAct 4 σ y ∈ mixedPairingSpan τ)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hw₁₄
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hpair_prod_mem (σ 0) (σ 3) (σ 1) (σ 2)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      u v hu hv

/-- Helper: `mixedHodgeClasses ≤ mixedPairingSpan` is invariant under `S₄` permutation! -/
private lemma mixedHodge_eq_pairings_of_perm {τ : Fin 4 → ℂ} (σ : Equiv.Perm (Fin 4))
    (hσ : mixedHodgeClasses (τ ∘ σ) ≤ mixedPairingSpan (τ ∘ σ)) :
    mixedHodgeClasses τ ≤ mixedPairingSpan τ := by
  intro c hc
  let c' : CoordTensor 4 := coordPermAct 4 σ.symm c
  have hc'_hdg : c' ∈ mixedHodgeClasses (τ ∘ σ) := by
    have hperm_basis : ∀ (f : Fin 4 → Bool) (s : Fin 4 → Fin 2),
        mixedHodgeBasis τ f (s ∘ σ.symm) = mixedHodgeBasis (τ ∘ σ) (f ∘ σ) s := by
      intro f s
      dsimp only [mixedHodgeBasis, Function.comp_apply]
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp
    change (fun s ↦ (c (s ∘ σ.symm) : ℂ)) ∈ Submodule.span ℂ _
    have hc_mem : (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ
        {w : CoordTensorC 4 | ∃ f : Fin 4 → Bool,
          (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card = 2 ∧
          w = mixedHodgeBasis τ f} := hc
    let P : CoordTensorC 4 →ₗ[ℂ] CoordTensorC 4 :=
      { toFun := fun g s ↦ g (s ∘ σ.symm)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hmap : P (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ
        {w : CoordTensorC 4 | ∃ f : Fin 4 → Bool,
          (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card = 2 ∧
          w = mixedHodgeBasis (τ ∘ σ) f} := by
      refine Submodule.span_induction
        (p := fun v _ ↦ P v ∈ Submodule.span ℂ _)
        ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun z _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ z h) hc_mem
      rintro _ ⟨f, hf, rfl⟩
      refine Submodule.subset_span ⟨f ∘ σ, ?_, funext (hperm_basis f)⟩
      have hcard : (Finset.univ.filter (fun k : Fin 4 ↦ f (σ k) = true)).card =
          (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card := by
        refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ by simpa using hk)
          (fun a _ b _ hab ↦ σ.injective hab) (fun b hb ↦ ⟨σ.symm b, by simpa using hb, by simp⟩)
      exact hcard.trans hf
    exact hmap
  have hc'_pair : c' ∈ mixedPairingSpan (τ ∘ σ) := hσ hc'_hdg
  have hc_back : coordPermAct 4 σ c' = c := by
    ext s; simp [c', coordPermAct_apply, Function.comp_def]
  rw [← hc_back]
  exact coordPermAct_maps_mixedPairingSpan τ σ hc'_pair

/-- Helper (Partition `(4)`): when all 4 periods are equal (`τ, τ, τ, τ`),
`mixedHodgeClasses (fun _ ↦ τ) ≤ mixedPairingSpan (fun _ ↦ τ)` (from the Phase 47B `r = 2` theorem!). -/
private lemma mixedHodgeClasses_four_same (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) :
    mixedHodgeClasses (fun _ ↦ τ) ≤ mixedPairingSpan (fun _ ↦ τ) := by
  have h1_eq : ∀ u : CoordTensor 2,
      u ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses → u ∈ mixedPairHodge τ τ := by
    intro u hu
    have hmem : (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
        {z : CoordTensorC 2 | ∃ f : Fin 2 → Bool,
          ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = 1 ∧
          z = coordHodgeBasis τ 2 f} := by
      have h' : (coordComplexEquiv 2) (complexificationMap (CoordTensor 2) u) ∈ Submodule.span ℂ
          {z : CoordTensorC 2 | ∃ f : Fin 2 → Bool,
            ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = 1 ∧
            z = coordHodgeBasis τ 2 f} := hu
      have heq2 : (coordComplexEquiv 2) (complexificationMap (CoordTensor 2) u) =
          fun s ↦ (u s : ℂ) := funext (coordComplexEquiv_complexificationMap 2 u)
      rwa [heq2] at h'
    change (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ _
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨f, hf, rfl⟩
    have hfeq : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
    rw [Finset.card_filter, Fin.sum_univ_two] at hf
    rw [hfeq]
    cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1] at hf
    · refine Submodule.subset_span (Or.inr ?_)
      ext s; dsimp [coordHodgeBasis, mixedPairHodgeBasis]; rw [Fin.prod_univ_two]; simp
    · refine Submodule.subset_span (Or.inl ?_)
      ext s; dsimp [coordHodgeBasis, mixedPairHodgeBasis]; rw [Fin.prod_univ_two]; simp
  intro c hc
  have hc_even : c ∈ (coordEvenPureHodgeStructure τ hτ 2).hodgeClasses := by
    change (coordComplexEquiv 4) (complexificationMap (CoordTensor 4) c) ∈ Submodule.span ℂ _
    have heq4 : (coordComplexEquiv 4) (complexificationMap (CoordTensor 4) c) =
        fun s ↦ (c s : ℂ) := funext (coordComplexEquiv_complexificationMap 4 c)
    rw [heq4]
    refine Submodule.span_le.mpr ?_ hc
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.subset_span ⟨f, by exact_mod_cast hf, ?_⟩
    ext s; rfl
  rw [coordTensorEven_hodge_eq_pairings τ hτ 2] at hc_even
  refine Submodule.span_induction
    (p := fun y _ ↦ y ∈ mixedPairingSpan (fun _ ↦ τ))
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun q _ _ h ↦ Submodule.smul_mem _ q h) hc_even
  rintro _ ⟨σ, u, hu, rfl⟩
  have hbase : coordPairProd 2 u ∈ mixedPairingSpan (fun _ ↦ τ) :=
    Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨u 0, h1_eq (u 0) (hu 0), u 1, h1_eq (u 1) (hu 1), by
        ext s; dsimp only [coordPairProd]; rw [Fin.prod_univ_two]
        congr 1 <;> congr 1 <;> (ext t; fin_cases t <;> rfl)⟩))
  exact coordPermAct_maps_mixedPairingSpan (fun _ ↦ τ) σ hbase

/-- Helper: the family `mixedPairHodgeBasis` is `ℂ`-linearly independent (`τ₁ ≠ τ̄₁, τ₂ ≠ τ̄₂`). -/
private lemma mixedPairHodgeBasis_linearIndependent {τ₁ τ₂ : ℂ}
    (hτ₁ : τ₁ ≠ starRingEnd ℂ τ₁) (hτ₂ : τ₂ ≠ starRingEnd ℂ τ₂) :
    LinearIndependent ℂ (mixedPairHodgeBasis τ₁ τ₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h00 := congrFun hg ![0, 0]
  have h01 := congrFun hg ![0, 1]
  have h10 := congrFun hg ![1, 0]
  have h11 := congrFun hg ![1, 1]
  have hsum : ∀ s : Fin 2 → Fin 2,
      (∑ f : Fin 2 → Bool, g f • mixedPairHodgeBasis τ₁ τ₂ f) s =
      g ![true, true] * mixedPairHodgeBasis τ₁ τ₂ ![true, true] s +
      g ![true, false] * mixedPairHodgeBasis τ₁ τ₂ ![true, false] s +
      g ![false, true] * mixedPairHodgeBasis τ₁ τ₂ ![false, true] s +
      g ![false, false] * mixedPairHodgeBasis τ₁ τ₂ ![false, false] s := by
    intro s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h4 : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![true, true], ![true, false], ![false, true], ![false, false]} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hfe : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
      rw [hfe]; cases f 0 <;> cases f 1 <;> simp
    rw [h4]; simp [add_assoc]
  rw [hsum] at h00 h01 h10 h11
  simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, one_mul, mul_one, Fin.isValue, one_ne_zero, Bool.false_eq_true,
    Pi.zero_apply] at h00 h01 h10 h11
  have hd₁ : τ₁ - starRingEnd ℂ τ₁ ≠ 0 := sub_ne_zero.mpr hτ₁
  have hd₂ : τ₂ - starRingEnd ℂ τ₂ ≠ 0 := sub_ne_zero.mpr hτ₂
  have hTT : g ![true, true] = 0 := by
    have heq : g ![true, true] * (τ₁ - starRingEnd ℂ τ₁) * (τ₂ - starRingEnd ℂ τ₂) = 0 := by
      linear_combination h11 - starRingEnd ℂ τ₁ * h01 - starRingEnd ℂ τ₂ * h10 +
        starRingEnd ℂ τ₁ * starRingEnd ℂ τ₂ * h00
    exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hd₂)).resolve_right hd₁
  have hTF : g ![true, false] = 0 := by
    have heq : g ![true, false] * (τ₁ - starRingEnd ℂ τ₁) * (starRingEnd ℂ τ₂ - τ₂) = 0 := by
      linear_combination h11 - starRingEnd ℂ τ₁ * h01 - τ₂ * h10 +
        starRingEnd ℂ τ₁ * τ₂ * h00
    exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right
      (sub_ne_zero.mpr hτ₂.symm))).resolve_right hd₁
  have hFT : g ![false, true] = 0 := by
    have heq : g ![false, true] * (starRingEnd ℂ τ₁ - τ₁) * (τ₂ - starRingEnd ℂ τ₂) = 0 := by
      linear_combination h11 - τ₁ * h01 - starRingEnd ℂ τ₂ * h10 +
        τ₁ * starRingEnd ℂ τ₂ * h00
    exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hd₂)).resolve_right
      (sub_ne_zero.mpr hτ₁.symm)
  have hFF : g ![false, false] = 0 := by
    linear_combination h00 - hTT - hTF - hFT
  intro f
  have hfe : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
  rw [hfe]; cases f 0 <;> cases f 1
  · exact hFF
  · exact hFT
  · exact hTF
  · exact hTT

/-- Helper: the symplectic vector `J₂` (`J₂ ![0,1] = 1, J₂ ![1,0] = -1`) lies in `mixedPairHodge τ τ`
for every `τ`! -/
private def sympJ2 : CoordTensor 2 := fun s ↦
  if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0

private lemma sympJ2_mem_mixedPairHodge {τ : ℂ} (hτ : τ ≠ starRingEnd ℂ τ) :
    sympJ2 ∈ mixedPairHodge τ τ := by
  change (fun s ↦ (sympJ2 s : ℂ)) ∈ Submodule.span ℂ _
  rw [Submodule.mem_span_pair]
  have hd : starRingEnd ℂ τ - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
  refine ⟨(starRingEnd ℂ τ - τ)⁻¹, -((starRingEnd ℂ τ - τ)⁻¹), funext fun s ↦ ?_⟩
  have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
  rw [hs]
  generalize s 0 = a0; generalize s 1 = a1
  fin_cases a0 <;> fin_cases a1 <;>
    simp [sympJ2, mixedPairHodgeBasis] <;> field_simp [hd] <;> ring

/-- **PARTITION `(3, 1)` VANISHING (`symThree_tensor_weightOne_hodge_eq_bot`)**:
when `¬ IsIsogenous τ σ`, `mixedHodgeClasses ![τ, τ, τ, σ] = ⊥`! -/
theorem symThree_tensor_weightOne_hodge_eq_bot {τ σ : ℂ}
    (hτ : τ ≠ starRingEnd ℂ τ) (hσ : σ ≠ starRingEnd ℂ σ)
    (hni : ¬ IsIsogenous τ σ) :
    mixedHodgeClasses ![τ, τ, τ, σ] = ⊥ := by
  have hpair_bot : mixedPairHodge τ σ = ⊥ := by
    by_contra hne
    exact hni ((weightOne_dimTwo_hodgeOne_ne_bot_iff_iso hτ hσ).mp hne)
  rw [Submodule.eq_bot_iff]
  intro c hc
  have hτall : ∀ k : Fin 4, (![τ, τ, τ, σ] : Fin 4 → ℂ) k ≠
      starRingEnd ℂ ((![τ, τ, τ, σ] : Fin 4 → ℂ) k) := by
    intro k; fin_cases k <;> simp [hτ, hσ]
  obtain ⟨z₁₂, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff ![τ, τ, τ, σ] hτall c).mp hc
  -- 1. Contraction on `(0, 1)` lands in `mixedPairHodge τ σ = ⊥`, forcing `z₁₃ = z̄₁₄`:
  let k01 : CoordTensor 2 := fun t ↦ c ![0, 1, t 0, t 1] - c ![1, 0, t 0, t 1]
  have hk01_mem : k01 ∈ mixedPairHodge τ σ := by
    change (fun t ↦ (k01 t : ℂ)) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨(starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄),
      (τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄), funext fun t ↦ ?_⟩
    have h01 := hz ![0, 1, t 0, t 1]
    have h10 := hz ![1, 0, t 0, t 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k01, Rat.cast_sub, h01, h10,
      mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one]
    ring
  have hk01_0 : k01 = 0 := (Submodule.mem_bot ℚ).mp (hpair_bot ▸ hk01_mem)
  -- 2. Contraction on `(0, 2)` lands in `mixedPairHodge τ σ = ⊥`, forcing `z₁₂ = z̄₁₄`:
  let k02 : CoordTensor 2 := fun t ↦ c ![0, t 0, 1, t 1] - c ![1, t 0, 0, t 1]
  have hk02_mem : k02 ∈ mixedPairHodge τ σ := by
    change (fun t ↦ (k02 t : ℂ)) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨(starRingEnd ℂ τ - τ) * (z₁₂ - starRingEnd ℂ z₁₄),
      (τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₂ - z₁₄), funext fun t ↦ ?_⟩
    have h01 := hz ![0, t 0, 1, t 1]
    have h10 := hz ![1, t 0, 0, t 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k02, Rat.cast_sub, h01, h10,
      mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one]
    ring
  have hk02_0 : k02 = 0 := (Submodule.mem_bot ℚ).mp (hpair_bot ▸ hk02_mem)
  have hlin := mixedPairHodgeBasis_linearIndependent hτ hσ
  have extract_coeff : ∀ (a b : ℂ),
      (∀ t : Fin 2 → Fin 2, a * mixedPairHodgeBasis τ σ ![true, false] t +
        b * mixedPairHodgeBasis τ σ ![false, true] t = 0) → a = 0 := by
    intro a b hab
    let g : (Fin 2 → Bool) → ℂ := fun f ↦
      if f = ![true, false] then a else if f = ![false, true] then b else 0
    have hsum : ∑ f : Fin 2 → Bool, g f • mixedPairHodgeBasis τ σ f = 0 := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h4 : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![true, true], ![true, false], ![false, true], ![false, false]} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hfe : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
        rw [hfe]; cases f 0 <;> cases f 1 <;> simp
      rw [h4]; simp [g, hab t]
    have := Fintype.linearIndependent_iff.mp hlin g hsum ![true, false]
    simpa [g] using this
  have h13_14 : z₁₃ = starRingEnd ℂ z₁₄ := by
    have h0 := extract_coeff ((starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄))
      ((τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄)) (fun t ↦ by
        have ht : (k01 t : ℂ) = 0 := by rw [hk01_0]; simp
        have h01 := hz ![0, 1, t 0, t 1]
        have h10 := hz ![1, 0, t 0, t 1]
        simp only [k01, Rat.cast_sub, h01, h10, mixedHodgeBasis, Fin.prod_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one] at ht
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        linear_combination ht)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hτ.symm))
  have h12_14 : z₁₂ = starRingEnd ℂ z₁₄ := by
    have h0 := extract_coeff ((starRingEnd ℂ τ - τ) * (z₁₂ - starRingEnd ℂ z₁₄))
      ((τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₂ - z₁₄)) (fun t ↦ by
        have ht : (k02 t : ℂ) = 0 := by rw [hk02_0]; simp
        have h01 := hz ![0, t 0, 1, t 1]
        have h10 := hz ![1, t 0, 0, t 1]
        simp only [k02, Rat.cast_sub, h01, h10, mixedHodgeBasis, Fin.prod_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one] at ht
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        linear_combination ht)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hτ.symm))
  -- 3. Set `z := z₁₂`; then `z₁₃ = z`, `z₁₄ = z̄`. Show `z = 0` via imaginary-part ratio:
  let z := z₁₂
  have hz14 : z₁₄ = starRingEnd ℂ z := by
    have := congrArg (starRingEnd ℂ) h12_14; simpa [z] using this.symm
  have hz0 : z = 0 := by
    by_contra hzne
    let a₀ : ℚ := c ![0, 0, 0, 0]
    let b₀ : ℚ := c ![0, 0, 0, 1]
    let a₁ : ℚ := c ![1, 0, 0, 0]
    let b₁ : ℚ := c ![1, 0, 0, 1]
    let a₂ : ℚ := c ![1, 1, 0, 0]
    let b₂ : ℚ := c ![1, 1, 0, 1]
    have ha₀ : (a₀ : ℂ) = 3 * z + 3 * starRingEnd ℂ z := by
      have := hz ![0, 0, 0, 0]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, mul_one] at this
      dsimp only [a₀, z]; linear_combination this
    have hb₀ : (b₀ : ℂ) = 3 * z * starRingEnd ℂ σ + 3 * starRingEnd ℂ z * σ := by
      have := hz ![0, 0, 0, 1]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        one_mul, mul_one] at this
      dsimp only [b₀, z]; linear_combination this
    have ha₁ : (a₁ : ℂ) = z * (2 * τ + starRingEnd ℂ τ) +
        starRingEnd ℂ z * (2 * starRingEnd ℂ τ + τ) := by
      have := hz ![1, 0, 0, 0]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        mul_one] at this
      dsimp only [a₁, z]; linear_combination this
    have hb₁ : (b₁ : ℂ) = z * starRingEnd ℂ σ * (2 * τ + starRingEnd ℂ τ) +
        starRingEnd ℂ z * σ * (2 * starRingEnd ℂ τ + τ) := by
      have := hz ![1, 0, 0, 1]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        mul_one] at this
      dsimp only [b₁, z]; linear_combination this
    have ha₂ : (a₂ : ℂ) = z * (τ ^ 2 + 2 * τ * starRingEnd ℂ τ) +
        starRingEnd ℂ z * (starRingEnd ℂ τ ^ 2 + 2 * τ * starRingEnd ℂ τ) := by
      have := hz ![1, 1, 0, 0]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        mul_one] at this
      dsimp only [a₂, z]; linear_combination this
    have hb₂ : (b₂ : ℂ) = z * starRingEnd ℂ σ * (τ ^ 2 + 2 * τ * starRingEnd ℂ τ) +
        starRingEnd ℂ z * σ * (starRingEnd ℂ τ ^ 2 + 2 * τ * starRingEnd ℂ τ) := by
      have := hz ![1, 1, 0, 1]; rw [h13_14, ← h12_14, hz14] at this
      simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        mul_one] at this
      dsimp only [b₂, z]; linear_combination this
    let q₀ : ℂ := (a₀ : ℂ) * σ - (b₀ : ℂ)
    have hq₀ : q₀ = 3 * z * (σ - starRingEnd ℂ σ) := by
      dsimp only [q₀]; rw [ha₀, hb₀]; ring
    have hq₀_ne : q₀ ≠ 0 := by
      rw [hq₀]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hzne) (sub_ne_zero.mpr hσ)
    have hq₀c_ne : starRingEnd ℂ q₀ ≠ 0 := fun h0 ↦ hq₀_ne (by
      have := congrArg (starRingEnd ℂ) h0; simpa using this)
    have hr₁ : (2 * τ + starRingEnd ℂ τ) / 3 = ((a₁ : ℂ) * σ - (b₁ : ℂ)) / q₀ := by
      rw [eq_div_iff hq₀_ne, hq₀, ha₁, hb₁]; ring
    have hr₂ : (τ ^ 2 + 2 * τ * starRingEnd ℂ τ) / 3 = ((a₂ : ℂ) * σ - (b₂ : ℂ)) / q₀ := by
      rw [eq_div_iff hq₀_ne, hq₀, ha₂, hb₂]; ring
    have hd₁ : (τ - starRingEnd ℂ τ) / 3 =
        (((a₀ * b₁ - a₁ * b₀ : ℚ) : ℂ) * (σ - starRingEnd ℂ σ)) / (q₀ * starRingEnd ℂ q₀) := by
      have hc1 := congrArg (starRingEnd ℂ) hr₁
      simp only [map_div₀, map_add, map_sub, map_mul, map_ofNat, map_ratCast,
        starRingEnd_self_apply] at hc1
      have hsub : (2 * τ + starRingEnd ℂ τ) / 3 - (2 * starRingEnd ℂ τ + τ) / 3 =
          ((a₁ : ℂ) * σ - (b₁ : ℂ)) / q₀ -
          ((a₁ : ℂ) * starRingEnd ℂ σ - (b₁ : ℂ)) / starRingEnd ℂ q₀ := by
        rw [hr₁, hc1]
      have hL : (2 * τ + starRingEnd ℂ τ) / 3 - (2 * starRingEnd ℂ τ + τ) / 3 =
          (τ - starRingEnd ℂ τ) / 3 := by ring
      rw [hL] at hsub
      rw [hsub]
      have hqc : starRingEnd ℂ q₀ = (a₀ : ℂ) * starRingEnd ℂ σ - (b₀ : ℂ) := by
        dsimp only [q₀]; simp
      rw [eq_div_iff (mul_ne_zero hq₀_ne hq₀c_ne), sub_mul, ← mul_assoc,
        div_mul_cancel₀ _ hq₀_ne, mul_comm q₀ (starRingEnd ℂ q₀), ← mul_assoc,
        div_mul_cancel₀ _ hq₀c_ne, hqc]
      dsimp only [q₀]; push_cast; ring
    have hd₂ : (τ + starRingEnd ℂ τ) * (τ - starRingEnd ℂ τ) / 3 =
        (((a₀ * b₂ - a₂ * b₀ : ℚ) : ℂ) * (σ - starRingEnd ℂ σ)) / (q₀ * starRingEnd ℂ q₀) := by
      have hc2 := congrArg (starRingEnd ℂ) hr₂
      simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, map_ratCast,
        starRingEnd_self_apply] at hc2
      have hsub : (τ ^ 2 + 2 * τ * starRingEnd ℂ τ) / 3 -
          (starRingEnd ℂ τ ^ 2 + 2 * starRingEnd ℂ τ * τ) / 3 =
          ((a₂ : ℂ) * σ - (b₂ : ℂ)) / q₀ -
          ((a₂ : ℂ) * starRingEnd ℂ σ - (b₂ : ℂ)) / starRingEnd ℂ q₀ := by
        rw [hr₂, hc2]
      have hL : (τ ^ 2 + 2 * τ * starRingEnd ℂ τ) / 3 -
          (starRingEnd ℂ τ ^ 2 + 2 * starRingEnd ℂ τ * τ) / 3 =
          (τ + starRingEnd ℂ τ) * (τ - starRingEnd ℂ τ) / 3 := by ring
      rw [hL] at hsub
      rw [hsub]
      have hqc : starRingEnd ℂ q₀ = (a₀ : ℂ) * starRingEnd ℂ σ - (b₀ : ℂ) := by
        dsimp only [q₀]; simp
      rw [eq_div_iff (mul_ne_zero hq₀_ne hq₀c_ne), sub_mul, ← mul_assoc,
        div_mul_cancel₀ _ hq₀_ne, mul_comm q₀ (starRingEnd ℂ q₀), ← mul_assoc,
        div_mul_cancel₀ _ hq₀c_ne, hqc]
      dsimp only [q₀]; push_cast; ring
    have hdet1_ne : a₀ * b₁ - a₁ * b₀ ≠ 0 := by
      intro h0
      have hτ0 : (τ - starRingEnd ℂ τ) / 3 = 0 := by
        rw [hd₁, h0, Rat.cast_zero, zero_mul, zero_div]
      exact sub_ne_zero.mpr hτ (by linear_combination 3 * hτ0)
    let S : ℚ := (a₀ * b₂ - a₂ * b₀) / (a₀ * b₁ - a₁ * b₀)
    have hsum_rat : τ + starRingEnd ℂ τ = (S : ℂ) := by
      have hmul : (τ + starRingEnd ℂ τ) * ((τ - starRingEnd ℂ τ) / 3) =
          (S : ℂ) * ((τ - starRingEnd ℂ τ) / 3) := by
        rw [show (τ + starRingEnd ℂ τ) * ((τ - starRingEnd ℂ τ) / 3) =
            (τ + starRingEnd ℂ τ) * (τ - starRingEnd ℂ τ) / 3 by ring, hd₂, hd₁]
        have hd1C : ((a₀ * b₁ - a₁ * b₀ : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hdet1_ne
        dsimp only [S]; rw [Rat.cast_div]
        rw [div_mul_div_comm, mul_left_comm ((a₀ * b₂ - a₂ * b₀ : ℚ) : ℂ),
          mul_div_mul_left _ _ hd1C]
      exact mul_right_cancel₀ (div_ne_zero (sub_ne_zero.mpr hτ) (by norm_num)) hmul
    have hden_mob : (a₀ : ℂ) * σ + ((-b₀ : ℚ) : ℂ) ≠ 0 := by
      push_cast; simpa [q₀, sub_eq_add_neg] using hq₀_ne
    have hmob : τ = (((3 * a₁ - S * a₀ : ℚ) : ℂ) * σ + ((S * b₀ - 3 * b₁ : ℚ) : ℂ)) /
        ((a₀ : ℂ) * σ + ((-b₀ : ℚ) : ℂ)) := by
      have hτ_eq : τ = 3 * ((2 * τ + starRingEnd ℂ τ) / 3) - (S : ℂ) := by
        linear_combination -hsum_rat
      have hq_eq : q₀ = (a₀ : ℂ) * σ + ((-b₀ : ℚ) : ℂ) := by dsimp only [q₀]; push_cast; ring
      rw [eq_div_iff hden_mob, hτ_eq, hr₁, hq_eq, sub_mul, mul_assoc, div_mul_cancel₀ _ hden_mob]
      push_cast; ring
    exact hni (isIsogenous_symm hσ hτ (isIsogenous_of_mobius hτ hden_mob hmob))
  ext s
  have hs := hz s
  simp only [h12_14, h13_14, hz14, hz0, map_zero, zero_mul, add_zero] at hs
  exact Rat.cast_eq_zero.mp hs

/-- Helper: ring homomorphism pushforward identities for matrix maps. -/
private lemma matrix_map_transpose {m n R S : Type*} (M : Matrix m n R) (f : R → S) :
    M.transpose.map f = (M.map f).transpose := rfl

private lemma matrix_map_one {n R S : Type*} [DecidableEq n]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) :
    (1 : Matrix n n R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma matrix_map_zero {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) : (0 : Matrix m n R).map f = 0 := by ext i j; simp

private lemma matrix_map_add {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A B : Matrix m n R) : (A + B).map f = A.map f + B.map f := by ext i j; simp

private lemma matrix_map_sub {m n R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (A B : Matrix m n R) : (A - B).map f = A.map f - B.map f := by ext i j; simp

private lemma matrix_map_smul {m n R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (r : R) (A : Matrix m n R) : (r • A).map f = f r • A.map f := by ext i j; simp

private lemma matrix_map_pow {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix n n R) : ∀ k : ℕ, (A ^ k).map f = (A.map f) ^ k
  | 0 => by simp []
  | k + 1 => by rw [pow_succ, pow_succ, Matrix.map_mul, matrix_map_pow f A k]

/-- Helper: `3 × 3` symmetric form matrix `J₃` (`xᵀ J₃ y = x₀ y₂ - 2 x₁ y₁ + x₂ y₀`). -/
private def sym2J3 : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, 0, 1], ![0, -2, 0], ![1, 0, 0]]

/-- Helper: when `deg ≤ 2` polynomials satisfy `p₀ * p₂ = p₁²`, `p₁ / p₀` reduces to a fraction of
degree `≤ 1` (`ℚ[X]` Euclidean domain `gcd` proof!). -/
private lemma poly_deg_le_two_sq_mobius {p₀ p₁ p₂ : Polynomial ℚ}
    (hd₀ : p₀.natDegree ≤ 2) (hd₂ : p₂.natDegree ≤ 2)
    (hsq : p₀ * p₂ = p₁ ^ 2)
    {σ τ : ℂ} (hτ : τ ≠ starRingEnd ℂ τ)
    (he₀ : Polynomial.aeval σ p₀ ≠ 0)
    (he₁ : Polynomial.aeval σ p₁ = Polynomial.aeval σ p₀ * τ) :
    IsIsogenous σ τ := by
  have hp₀ : p₀ ≠ 0 := fun h0 ↦ he₀ (by rw [h0, map_zero])
  have hp₁ : p₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at he₁
    have hτ0 : τ ≠ 0 := fun hz ↦ hτ (by rw [hz, map_zero])
    exact mul_ne_zero he₀ hτ0 he₁.symm
  have hp₂ : p₂ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hsq
    exact hp₁ (sq_eq_zero_iff.mp hsq.symm)
  let g := EuclideanDomain.gcd p₀ p₁
  have hg₀ : g ∣ p₀ := EuclideanDomain.gcd_dvd_left p₀ p₁
  have hg₁ : g ∣ p₁ := EuclideanDomain.gcd_dvd_right p₀ p₁
  rcases hg₀ with ⟨q₀, hq₀⟩
  rcases hg₁ with ⟨q₁, hq₁⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hp₀ (by rw [hq₀, h0, zero_mul])
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hp₀ (by rw [hq₀, h0, mul_zero])
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hp₁ (by rw [hq₁, h0, mul_zero])
  have hcop : IsCoprime q₀ q₁ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p₀ p₁
    refine ⟨EuclideanDomain.gcdA p₀ p₁, EuclideanDomain.gcdB p₀ p₁, ?_⟩
    apply mul_left_cancel₀ hg_ne
    have h1 : g * (EuclideanDomain.gcdA p₀ p₁ * q₀ + EuclideanDomain.gcdB p₀ p₁ * q₁) =
        p₀ * EuclideanDomain.gcdA p₀ p₁ + p₁ * EuclideanDomain.gcdB p₀ p₁ := by
      rw [hq₀, hq₁]; ring
    rw [h1, ← hbez, mul_one]
  have hrel : q₀ * p₂ = g * q₁ ^ 2 := by
    apply mul_left_cancel₀ hg_ne
    have h1 : g * (q₀ * p₂) = p₀ * p₂ := by rw [hq₀]; ring
    have h2 : g * (g * q₁ ^ 2) = p₁ ^ 2 := by rw [hq₁]; ring
    rw [h1, h2, hsq]
  have hq₀_dvd_g : q₀ ∣ g := by
    have hdvd : q₀ ∣ g * q₁ ^ 2 := ⟨p₂, hrel.symm⟩
    exact (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right hdvd
  have hq₁_sq_dvd_p₂ : q₁ ^ 2 ∣ p₂ := by
    have hdvd : q₁ ^ 2 ∣ q₀ * p₂ := ⟨g, by rw [hrel, mul_comm]⟩
    exact (hcop.symm.pow_left (m := 2)).dvd_of_dvd_mul_left hdvd
  have hdeg_q₀ : q₀.natDegree ≤ 1 := by
    rcases hq₀_dvd_g with ⟨r, hr⟩
    have hmul : p₀ = q₀ * q₀ * r := by rw [hq₀, hr]; ring
    have hr_ne : r ≠ 0 := fun h0 ↦ hp₀ (by rw [hmul, h0, mul_zero])
    have hqq_ne : q₀ * q₀ ≠ 0 := mul_ne_zero hq₀_ne hq₀_ne
    have hd : p₀.natDegree = q₀.natDegree + q₀.natDegree + r.natDegree := by
      rw [hmul, Polynomial.natDegree_mul hqq_ne hr_ne, Polynomial.natDegree_mul hq₀_ne hq₀_ne]
    omega
  have hdeg_q₁ : q₁.natDegree ≤ 1 := by
    rcases hq₁_sq_dvd_p₂ with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ hp₂ (by rw [hr, h0, mul_zero])
    have hqq_ne : q₁ ^ 2 ≠ 0 := pow_ne_zero 2 hq₁_ne
    have hd : p₂.natDegree = q₁.natDegree + q₁.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul hqq_ne hr_ne, sq, Polynomial.natDegree_mul hq₁_ne hq₁_ne]
    omega
  have hlin : ∀ {q : Polynomial ℚ}, q.natDegree ≤ 1 →
      Polynomial.aeval σ q = (q.coeff 1 : ℂ) * σ + (q.coeff 0 : ℂ) := by
    intro q hq
    have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · have hgt : q.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    conv_lhs => rw [hq_eq]
    simp [add_comm]
  have heg_ne : Polynomial.aeval σ g ≠ 0 := fun h0 ↦ he₀ (by rw [hq₀, map_mul, h0, zero_mul])
  have heq₀_ne : Polynomial.aeval σ q₀ ≠ 0 := fun h0 ↦ he₀ (by rw [hq₀, map_mul, h0, mul_zero])
  have hden : (q₀.coeff 1 : ℂ) * σ + (q₀.coeff 0 : ℂ) ≠ 0 := by rwa [← hlin hdeg_q₀]
  refine isIsogenous_of_mobius hτ hden (a := q₁.coeff 1) (b := q₁.coeff 0) ?_
  rw [← hlin hdeg_q₀, ← hlin hdeg_q₁, eq_div_iff heq₀_ne]
  apply mul_left_cancel₀ heg_ne
  calc Polynomial.aeval σ g * (τ * Polynomial.aeval σ q₀)
      = (Polynomial.aeval σ g * Polynomial.aeval σ q₀) * τ := by ring
    _ = Polynomial.aeval σ p₀ * τ := by rw [hq₀, map_mul]
    _ = Polynomial.aeval σ p₁ := he₁.symm
    _ = Polynomial.aeval σ g * Polynomial.aeval σ q₁ := by rw [hq₁, map_mul]

/-- **PARTITION `(2, 2)` ISOGENY THEOREM (`symTwo_iso_implies_weightOne_iso`)**:
when `¬ IsIsogenous τ σ`, `mixedHodgeClasses ![τ, τ, σ, σ] ≤ mixedPairingSpan ![τ, τ, σ, σ]`! -/
theorem symTwo_iso_implies_weightOne_iso {τ σ : ℂ}
    (hτ : τ ≠ starRingEnd ℂ τ) (hσ : σ ≠ starRingEnd ℂ σ)
    (hni : ¬ IsIsogenous τ σ) :
    mixedHodgeClasses ![τ, τ, σ, σ] ≤ mixedPairingSpan ![τ, τ, σ, σ] := by
  have hτall : ∀ k : Fin 4, (![τ, τ, σ, σ] : Fin 4 → ℂ) k ≠
      starRingEnd ℂ ((![τ, τ, σ, σ] : Fin 4 → ℂ) k) := by
    intro k; fin_cases k <;> simp [hτ, hσ]
  have hJτ : sympJ2 ∈ mixedPairHodge τ τ := sympJ2_mem_mixedPairHodge hτ
  have hJσ : sympJ2 ∈ mixedPairHodge σ σ := sympJ2_mem_mixedPairHodge hσ
  intro c hc
  -- Step 1: Subtract `(0, 1)`-antisymmetric part in `mixedPairing12`:
  let k01 : CoordTensor 2 := fun t ↦ c ![0, 1, t 0, t 1] - c ![1, 0, t 0, t 1]
  have hk01_mem : k01 ∈ mixedPairHodge σ σ := by
    obtain ⟨z₁₂, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff ![τ, τ, σ, σ] hτall c).mp hc
    change (fun t ↦ (k01 t : ℂ)) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨(starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄),
      (τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄), funext fun t ↦ ?_⟩
    have h01 := hz ![0, 1, t 0, t 1]
    have h10 := hz ![1, 0, t 0, t 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k01, Rat.cast_sub, h01, h10,
      mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one]
    ring
  let p₁ : CoordTensor 4 := (1 / 2 : ℚ) • fun s ↦ sympJ2 ![s 0, s 1] * k01 ![s 2, s 3]
  have hp₁ : p₁ ∈ mixedPairingSpan ![τ, τ, σ, σ] :=
    Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨sympJ2, hJτ, k01, hk01_mem, rfl⟩)))
  let c₁ : CoordTensor 4 := c - p₁
  have hc₁_hdg : c₁ ∈ mixedHodgeClasses ![τ, τ, σ, σ] :=
    Submodule.sub_mem _ hc (mixedPairingSpan_le_mixedHodgeClasses _ hp₁)
  have hc₁_sym01 : ∀ a b : Fin 2, c₁ ![0, 1, a, b] = c₁ ![1, 0, a, b] := by
    intro a b; dsimp only [c₁, p₁, k01, sympJ2]; simp; ring
  -- Step 2: Subtract `(2, 3)`-antisymmetric part in `mixedPairing12`:
  let k23 : CoordTensor 2 := fun t ↦ c₁ ![t 0, t 1, 0, 1] - c₁ ![t 0, t 1, 1, 0]
  have hk23_mem : k23 ∈ mixedPairHodge τ τ := by
    obtain ⟨z₁₂, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff ![τ, τ, σ, σ] hτall c₁).mp hc₁_hdg
    change (fun t ↦ (k23 t : ℂ)) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨(starRingEnd ℂ σ - σ) * (z₁₃ - z₁₄),
      (σ - starRingEnd ℂ σ) * (starRingEnd ℂ z₁₃ - starRingEnd ℂ z₁₄), funext fun t ↦ ?_⟩
    have h01 := hz ![t 0, t 1, 0, 1]
    have h10 := hz ![t 0, t 1, 1, 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k23, Rat.cast_sub, h01, h10,
      mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, mul_one]
    ring
  let p₂ : CoordTensor 4 := (1 / 2 : ℚ) • fun s ↦ k23 ![s 0, s 1] * sympJ2 ![s 2, s 3]
  have hp₂ : p₂ ∈ mixedPairingSpan ![τ, τ, σ, σ] :=
    Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨k23, hk23_mem, sympJ2, hJσ, rfl⟩)))
  let c₂ : CoordTensor 4 := c₁ - p₂
  have hc₂_hdg : c₂ ∈ mixedHodgeClasses ![τ, τ, σ, σ] :=
    Submodule.sub_mem _ hc₁_hdg (mixedPairingSpan_le_mixedHodgeClasses _ hp₂)
  have hc₂_sym01 : ∀ a b : Fin 2, c₂ ![0, 1, a, b] = c₂ ![1, 0, a, b] := by
    intro a b
    have hk_sym : k23 ![0, 1] = k23 ![1, 0] := by
      simp only [k23, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc₁_sym01 0 1, hc₁_sym01 1 0]
    dsimp only [c₂, p₂]; simp [hc₁_sym01 a b, hk_sym]
  have hc₂_sym23 : ∀ a b : Fin 2, c₂ ![a, b, 0, 1] = c₂ ![a, b, 1, 0] := by
    intro a b; dsimp only [c₂, p₂, k23, sympJ2]; simp; ring
  have hc_eq : c = c₂ + p₁ + p₂ := by dsimp only [c₂, c₁]; abel
  rw [hc_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ hp₁) hp₂
  -- Step 3: Expand `c₂` via `mem_mixedHodgeClasses_conj_iff`; symmetries force `z₁₃ = z₁₄ = z̄₁₄`:
  obtain ⟨w, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff ![τ, τ, σ, σ] hτall c₂).mp hc₂_hdg
  have extract2 : ∀ {α : ℂ} (hα : α ≠ starRingEnd ℂ α) (a b : ℂ),
      (∀ t : Fin 2 → Fin 2, a * mixedPairHodgeBasis α α ![true, false] t +
        b * mixedPairHodgeBasis α α ![false, true] t = 0) → a = 0 := by
    intro α hα a b hab
    let g : (Fin 2 → Bool) → ℂ := fun f ↦
      if f = ![true, false] then a else if f = ![false, true] then b else 0
    have hsum : ∑ f : Fin 2 → Bool, g f • mixedPairHodgeBasis α α f = 0 := by
      ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h4 : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![true, true], ![true, false], ![false, true], ![false, false]} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hfe : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
        rw [hfe]; cases f 0 <;> cases f 1 <;> simp
      rw [h4]; simp [g, hab t]
    simpa [g] using Fintype.linearIndependent_iff.mp
      (mixedPairHodgeBasis_linearIndependent hα hα) g hsum ![true, false]
  have hz13_conj : z₁₃ = starRingEnd ℂ z₁₄ := by
    have h0 := extract2 hσ ((starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄))
      ((τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄)) (fun t ↦ by
        have hsym : (c₂ ![0, 1, t 0, t 1] : ℂ) - (c₂ ![1, 0, t 0, t 1] : ℂ) = 0 := by
          rw [hc₂_sym01 (t 0) (t 1), sub_self]
        rw [hz ![0, 1, t 0, t 1], hz ![1, 0, t 0, t 1]] at hsym
        simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero,
          Bool.false_eq_true, one_mul, mul_one] at hsym
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        linear_combination hsym)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hτ.symm))
  have hz13_eq : z₁₃ = z₁₄ := by
    have h0 := extract2 hτ ((starRingEnd ℂ σ - σ) * (z₁₃ - z₁₄))
      ((σ - starRingEnd ℂ σ) * (starRingEnd ℂ z₁₃ - starRingEnd ℂ z₁₄)) (fun t ↦ by
        have hsym : (c₂ ![t 0, t 1, 0, 1] : ℂ) - (c₂ ![t 0, t 1, 1, 0] : ℂ) = 0 := by
          rw [hc₂_sym23 (t 0) (t 1), sub_self]
        rw [hz ![t 0, t 1, 0, 1], hz ![t 0, t 1, 1, 0]] at hsym
        simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero,
          Bool.false_eq_true, mul_one] at hsym
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        linear_combination hsym)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hσ.symm))
  let r := z₁₃
  have hr_conj : starRingEnd ℂ r = r := by dsimp only [r]; rw [hz13_eq, ← hz13_conj, hz13_eq]
  have hz_sym : ∀ s : Fin 4 → Fin 2, (c₂ s : ℂ) =
      w * mixedHodgeBasis ![τ, τ, σ, σ] ![true, true, false, false] s +
      starRingEnd ℂ w * mixedHodgeBasis ![τ, τ, σ, σ] ![false, false, true, true] s +
      r * (mixedHodgeBasis ![τ, τ, σ, σ] ![true, false, true, false] s +
           mixedHodgeBasis ![τ, τ, σ, σ] ![false, true, false, true] s +
           mixedHodgeBasis ![τ, τ, σ, σ] ![true, false, false, true] s +
           mixedHodgeBasis ![τ, τ, σ, σ] ![false, true, true, false] s) := by
    intro s
    have hs := hz s
    have h14 : z₁₄ = r := hz13_eq.symm
    rw [h14] at hs
    change (c₂ s : ℂ) = w * _ + starRingEnd ℂ w * _ + r * _ + starRingEnd ℂ r * _ +
      r * _ + starRingEnd ℂ r * _ at hs
    rw [hr_conj] at hs
    linear_combination hs
  -- Step 4: Case split on `w = 0` vs `w ≠ 0`:
  by_cases hw : w = 0
  · by_cases hr : r = 0
    · have hc20 : c₂ = 0 := by
        ext s; have hs := hz_sym s; rw [hw, hr, map_zero] at hs
        simp only [zero_mul, add_zero] at hs; exact Rat.cast_eq_zero.mp hs
      rw [hc20]; exact Submodule.zero_mem _
    · -- `w = 0, r ≠ 0`: both `τ, σ` are CM and `c₂ = (r_q) • (m_τ ⊗ m_σ) ∈ mixedPairing12`!
      let r_q : ℚ := c₂ ![0, 0, 0, 0] / 4
      have hr_eq : (r_q : ℂ) = r := by
        have h00 := hz_sym ![0, 0, 0, 0]; rw [hw, map_zero] at h00
        simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ↓reduceIte, mul_one,
          zero_add] at h00
        dsimp only [r_q]; rw [Rat.cast_div, Rat.cast_ofNat, h00]; ring
      have hrq_ne : r_q ≠ 0 := fun h0 ↦ hr (by rw [← hr_eq, h0, Rat.cast_zero])
      let u_τ : CoordTensor 2 := fun t ↦ c₂ ![t 0, t 1, 0, 0] / (2 * r_q)
      let u_σ : CoordTensor 2 := fun t ↦ c₂ ![0, 0, t 0, t 1] / (2 * r_q)
      have hu_τ_val : ∀ t : Fin 2 → Fin 2, (u_τ t : ℂ) =
          mixedPairHodgeBasis τ τ ![true, false] t + mixedPairHodgeBasis τ τ ![false, true] t := by
        intro t
        have ht := hz_sym ![t 0, t 1, 0, 0]; rw [hw, map_zero] at ht
        simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ↓reduceIte, mul_one, zero_mul,
          zero_add] at ht
        dsimp only [u_τ]
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, hr_eq, ht]
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        field_simp [hr]; ring
      have hu_σ_val : ∀ t : Fin 2 → Fin 2, (u_σ t : ℂ) =
          mixedPairHodgeBasis σ σ ![true, false] t + mixedPairHodgeBasis σ σ ![false, true] t := by
        intro t
        have ht := hz_sym ![0, 0, t 0, t 1]; rw [hw, map_zero] at ht
        simp only [mixedHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ↓reduceIte, one_mul, mul_one, zero_mul,
          zero_add] at ht
        dsimp only [u_σ]
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, hr_eq, ht]
        simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.false_eq_true, ↓reduceIte]
        field_simp [hr]; ring
      have hu_τ_mem : u_τ ∈ mixedPairHodge τ τ := by
        change (fun t ↦ (u_τ t : ℂ)) ∈ Submodule.span ℂ _
        rw [Submodule.mem_span_pair]
        exact ⟨1, 1, funext fun t ↦ by simp [hu_τ_val t]⟩
      have hu_σ_mem : u_σ ∈ mixedPairHodge σ σ := by
        change (fun t ↦ (u_σ t : ℂ)) ∈ Submodule.span ℂ _
        rw [Submodule.mem_span_pair]
        exact ⟨1, 1, funext fun t ↦ by simp [hu_σ_val t]⟩
      have hc2_eq : c₂ = r_q • fun s ↦ u_τ ![s 0, s 1] * u_σ ![s 2, s 3] := by
        ext s
        apply Rat.cast_injective (α := ℂ)
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, hr_eq, hu_τ_val, hu_σ_val]
        rw [hz_sym s, hw, map_zero, zero_mul, zero_mul, zero_add, zero_add]
        simp only [mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, ↓reduceIte]
        ring
      rw [hc2_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨u_τ, hu_τ_mem, u_σ, hu_σ_mem, rfl⟩)))
  · -- `w ≠ 0`: derive contradiction with `¬ IsIsogenous τ σ` via `3 × 3` matrix `Φ, Ψ, A`!
    exfalso
    let idx2 : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]
    let M : Matrix (Fin 3) (Fin 3) ℚ := fun i j ↦
      c₂ ![(idx2 i).1, (idx2 i).2, (idx2 j).1, (idx2 j).2]
    let Φ : Matrix (Fin 3) (Fin 3) ℚ := M * sym2J3
    let Ψ : Matrix (Fin 3) (Fin 3) ℚ := M.transpose * sym2J3
    let A : Matrix (Fin 3) (Fin 3) ℚ := Ψ * Φ
    let vt : Fin 3 → ℂ := ![1, τ, τ ^ 2]
    let vtc : Fin 3 → ℂ := ![1, starRingEnd ℂ τ, starRingEnd ℂ τ ^ 2]
    let mt : Fin 3 → ℂ := ![2, τ + starRingEnd ℂ τ, 2 * τ * starRingEnd ℂ τ]
    let vs : Fin 3 → ℂ := ![1, σ, σ ^ 2]
    let vsc : Fin 3 → ℂ := ![1, starRingEnd ℂ σ, starRingEnd ℂ σ ^ 2]
    let ms : Fin 3 → ℂ := ![2, σ + starRingEnd ℂ σ, 2 * σ * starRingEnd ℂ σ]
    have hM_val : ∀ i j : Fin 3, (M i j : ℂ) =
        w * vt i * vsc j + starRingEnd ℂ w * vtc i * vs j + r * mt i * ms j := by
      intro i j
      dsimp only [M]
      rw [hz_sym]
      fin_cases i <;> fin_cases j <;>
        simp [idx2, vt, vtc, mt, vs, vsc, ms, mixedHodgeBasis, Fin.prod_univ_four] <;> ring
    let Δτ : ℂ := (τ - starRingEnd ℂ τ) ^ 2
    let Δσ : ℂ := (σ - starRingEnd ℂ σ) ^ 2
    have hΔτ_ne : Δτ ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hτ)
    have hΔσ_ne : Δσ ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hσ)
    have hΦ_vs : (Φ.map (algebraMap ℚ ℂ)).mulVec vs = (w * Δσ) • vt := by
      ext i
      dsimp only [Φ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δσ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases i <;> simp <;> ring
    have hΦ_vsc : (Φ.map (algebraMap ℚ ℂ)).mulVec vsc = (starRingEnd ℂ w * Δσ) • vtc := by
      ext i
      dsimp only [Φ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δσ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases i <;> simp <;> ring
    have hΦ_ms : (Φ.map (algebraMap ℚ ℂ)).mulVec ms = (-2 * r * Δσ) • mt := by
      ext i
      dsimp only [Φ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δσ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases i <;> simp <;> ring
    have hΨ_vt : (Ψ.map (algebraMap ℚ ℂ)).mulVec vt = (starRingEnd ℂ w * Δτ) • vs := by
      ext j
      dsimp only [Ψ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, Matrix.transpose_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δτ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases j <;> simp <;> ring
    have hΨ_vtc : (Ψ.map (algebraMap ℚ ℂ)).mulVec vtc = (w * Δτ) • vsc := by
      ext j
      dsimp only [Ψ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, Matrix.transpose_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δτ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases j <;> simp <;> ring
    have hΨ_mt : (Ψ.map (algebraMap ℚ ℂ)).mulVec mt = (-2 * r * Δτ) • ms := by
      ext j
      dsimp only [Ψ]; rw [Matrix.map_mul]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.map_apply, Matrix.transpose_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
      simp only [sym2J3, hM_val, vs, vsc, ms, vt, vtc, mt, Δτ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
      fin_cases j <;> simp <;> ring
    let lam : ℂ := w * starRingEnd ℂ w * Δτ * Δσ
    let mu : ℂ := 4 * r ^ 2 * Δτ * Δσ
    have hA_vs : (A.map (algebraMap ℚ ℂ)).mulVec vs = lam • vs := by
      dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_vs,
        Matrix.mulVec_smul, hΨ_vt, smul_smul]; congr 1; dsimp only [lam]; ring
    have hA_vsc : (A.map (algebraMap ℚ ℂ)).mulVec vsc = lam • vsc := by
      dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_vsc,
        Matrix.mulVec_smul, hΨ_vtc, smul_smul]; congr 1; dsimp only [lam]; ring
    have hA_ms : (A.map (algebraMap ℚ ℂ)).mulVec ms = mu • ms := by
      dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_ms,
        Matrix.mulVec_smul, hΨ_mt, smul_smul]; congr 1; dsimp only [mu]; ring
    -- Basis matrix `P` with columns `vs, vsc, ms` (`det P = (σ - σ̄)^3 ≠ 0`):
    let P : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
      if j = 0 then vs i else if j = 1 then vsc i else ms i
    have hP_det : P.det = (σ - starRingEnd ℂ σ) ^ 3 := by
      rw [Matrix.det_fin_three]
      simp only [P, vs, vsc, ms, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hP_unit : IsUnit P.det := by
      rw [hP_det, isUnit_iff_ne_zero]; exact pow_ne_zero 3 (sub_ne_zero.mpr hσ)
    have hAP : A.map (algebraMap ℚ ℂ) * P = P * Matrix.diagonal ![lam, lam, mu] := by
      ext i j
      have hcol : ∀ k : Fin 3, (A.map (algebraMap ℚ ℂ) * P) i k =
          ((A.map (algebraMap ℚ ℂ)).mulVec (fun l ↦ P l k)) i := fun _ ↦ rfl
      rw [hcol, Matrix.mul_diagonal]
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj3 with rfl | rfl | rfl
      · have h1 := congrFun hA_vs i
        simpa [P, mul_comm] using h1
      · have h1 := congrFun hA_vsc i
        simpa [P, mul_comm] using h1
      · have h1 := congrFun hA_ms i
        simpa [P, mul_comm] using h1
    have hAP_pow : ∀ n : ℕ, (A.map (algebraMap ℚ ℂ)) ^ n * P =
        P * Matrix.diagonal ![lam ^ n, lam ^ n, mu ^ n] := by
      intro n; induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]
      | succ n ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAP, Matrix.mul_assoc,
          Matrix.diagonal_mul_diagonal]
        congr 2; ext k; fin_cases k <;> simp [pow_succ']
    have htr_pow : ∀ n : ℕ, ((Matrix.trace (A ^ n) : ℚ) : ℂ) = 2 * lam ^ n + mu ^ n := by
      intro n
      have hmap : ((Matrix.trace (A ^ n) : ℚ) : ℂ) =
          Matrix.trace ((A.map (algebraMap ℚ ℂ)) ^ n) := by
        rw [← matrix_map_pow]; simp [Matrix.trace]
      rw [hmap]
      have hconj : (A.map (algebraMap ℚ ℂ)) ^ n =
          P * Matrix.diagonal ![lam ^ n, lam ^ n, mu ^ n] * P⁻¹ := by
        rw [← hAP_pow n, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one]
      rw [hconj, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_three]
      simp; ring
    by_cases hlm : lam = mu
    · -- Subcase `lam = mu`: `Φᵀ * J₃ * Φ = lam_q • J₃` ⇒ `p₀ * p₂ = p₁²` in `ℚ[X]`!
      have hA_scalar : A.map (algebraMap ℚ ℂ) = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have hdiag : Matrix.diagonal ![lam, lam, mu] = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          ext i j; rw [hlm]; fin_cases i <;> fin_cases j <;> simp
        rw [hdiag, Matrix.mul_smul, Matrix.mul_one] at hAP
        calc A.map (algebraMap ℚ ℂ) = (A.map (algebraMap ℚ ℂ) * P) * P⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one]
          _ = (lam • P) * P⁻¹ := by rw [hAP]
          _ = lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
              rw [Matrix.smul_mul, Matrix.mul_nonsing_inv P hP_unit]
      let lam_q : ℚ := A 0 0
      have hlam_eq : (lam_q : ℂ) = lam := by
        have h00 := congrFun (congrFun hA_scalar 0) 0
        simpa [lam_q] using h00
      have hΦ_orth_C : (Φ.transpose * sym2J3 * Φ).map (algebraMap ℚ ℂ) =
          (lam_q • sym2J3).map (algebraMap ℚ ℂ) := by
        have hP_orth : P.transpose * ((Φ.transpose * sym2J3 * Φ).map (algebraMap ℚ ℂ)) * P =
            P.transpose * ((lam_q • sym2J3).map (algebraMap ℚ ℂ)) * P := by
          have hL : P.transpose * ((Φ.transpose * sym2J3 * Φ).map (algebraMap ℚ ℂ)) * P =
              (Φ.map (algebraMap ℚ ℂ) * P).transpose * sym2J3.map (algebraMap ℚ ℂ) *
                (Φ.map (algebraMap ℚ ℂ) * P) := by
            rw [Matrix.map_mul, Matrix.map_mul, matrix_map_transpose, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
          rw [hL]
          have hΦP : ∀ i j : Fin 3, (Φ.map (algebraMap ℚ ℂ) * P) i j =
              if j = 0 then (w * Δσ) * vt i
              else if j = 1 then (starRingEnd ℂ w * Δσ) * vtc i
              else (-2 * r * Δσ) * mt i := by
            intro i j
            have hcol : (Φ.map (algebraMap ℚ ℂ) * P) i j =
                ((Φ.map (algebraMap ℚ ℂ)).mulVec (fun l ↦ P l j)) i := rfl
            rw [hcol]
            have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
            rcases hj3 with rfl | rfl | rfl
            · simpa [P] using congrFun hΦ_vs i
            · simpa [P] using congrFun hΦ_vsc i
            · simpa [P] using congrFun hΦ_ms i
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
            Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_ratCast, Rat.cast_mul, hlam_eq,
            hΦP]
          simp only [sym2J3, P, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
          have hmu_eq : 4 * r ^ 2 * Δτ * Δσ = lam := hlm.symm
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
          rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
            simp only [vs, vsc, ms, vt, vtc, mt, Fin.isValue, ↓reduceIte, one_ne_zero,
              show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
            dsimp only [lam, Δτ, Δσ] at hmu_eq ⊢
          · ring
          · ring
          · ring
          · ring
          · ring
          · ring
          · ring
          · ring
          · linear_combination -2 * (σ - starRingEnd ℂ σ) ^ 2 * hmu_eq
        have hPt_unit : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
        calc (Φ.transpose * sym2J3 * Φ).map (algebraMap ℚ ℂ)
            = P.transpose⁻¹ * (P.transpose *
                ((Φ.transpose * sym2J3 * Φ).map (algebraMap ℚ ℂ)) * P) * P⁻¹ := by
              rw [Matrix.mul_assoc P.transpose ((Φ.transpose * sym2J3 * Φ).map _),
                ← Matrix.mul_assoc P.transpose⁻¹ P.transpose,
                Matrix.nonsing_inv_mul _ hPt_unit, Matrix.one_mul,
                Matrix.mul_assoc ((Φ.transpose * sym2J3 * Φ).map _) P P⁻¹,
                Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]
          _ = P.transpose⁻¹ * (P.transpose *
                ((lam_q • sym2J3).map (algebraMap ℚ ℂ)) * P) * P⁻¹ := by rw [hP_orth]
          _ = (lam_q • sym2J3).map (algebraMap ℚ ℂ) := by
              rw [Matrix.mul_assoc P.transpose ((lam_q • sym2J3).map _),
                ← Matrix.mul_assoc P.transpose⁻¹ P.transpose,
                Matrix.nonsing_inv_mul _ hPt_unit, Matrix.one_mul,
                Matrix.mul_assoc ((lam_q • sym2J3).map _) P P⁻¹,
                Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]
      have hΦ_orth : Φ.transpose * sym2J3 * Φ = lam_q • sym2J3 := by
        ext i j; apply Rat.cast_injective (α := ℂ)
        have h := congrFun (congrFun hΦ_orth_C i) j
        simpa using h
      let polyRow (i : Fin 3) : Polynomial ℚ :=
        Polynomial.C (Φ i 0) + Polynomial.C (Φ i 1) * Polynomial.X +
        Polynomial.C (Φ i 2) * Polynomial.X ^ 2
      have hdeg : ∀ i : Fin 3, (polyRow i).natDegree ≤ 2 := fun i ↦ by
        dsimp only [polyRow]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
      have hsq : polyRow 0 * polyRow 2 = (polyRow 1) ^ 2 := by
        have hQ : 2 * (polyRow 0 * polyRow 2 - (polyRow 1) ^ 2) = 0 := by
          let vx : Fin 3 → Polynomial ℚ := ![1, Polynomial.X, Polynomial.X ^ 2]
          have h1 : dotProduct vx (((Φ.transpose * sym2J3 * Φ).map Polynomial.C).mulVec vx) =
              2 * (polyRow 0 * polyRow 2 - (polyRow 1) ^ 2) := by
            rw [Matrix.map_mul, Matrix.map_mul, matrix_map_transpose]
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
              Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
            simp only [sym2J3, vx, polyRow, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Fin.isValue, map_zero, map_one, map_neg,
              map_ofNat]
            ring
          have h2 : dotProduct vx (((lam_q • sym2J3).map Polynomial.C).mulVec vx) = 0 := by
            rw [matrix_map_smul Polynomial.C]
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.map_apply,
              Matrix.smul_apply, smul_eq_mul]
            simp only [sym2J3, vx, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Fin.isValue, map_zero, map_one, map_neg,
              map_ofNat]
            ring
          rw [← h1, hΦ_orth, h2]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_left (by norm_num))
      have heval : ∀ i : Fin 3, Polynomial.aeval σ (polyRow i) =
          (Φ.map (algebraMap ℚ ℂ)).mulVec vs i := fun i ↦ by
        simp only [polyRow, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, vs, eq_ratCast,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue]
        ring
      have he₀ : Polynomial.aeval σ (polyRow 0) = w * Δσ := by
        rw [heval 0, hΦ_vs]; simp [vt]
      have he₁ : Polynomial.aeval σ (polyRow 1) = (w * Δσ) * τ := by
        rw [heval 1, hΦ_vs]; simp [vt]
      have hiso := poly_deg_le_two_sq_mobius (hdeg 0) (hdeg 2) hsq hτ
        (by rw [he₀]; exact mul_ne_zero hw hΔσ_ne) (by rw [he₁, he₀])
      exact hni (isIsogenous_symm hσ hτ hiso)
    · -- Subcase `lam ≠ mu`: `T₁, T₂, T₃` give `lam, mu ∈ ℚ`, hence `σ` CM, hence Möbius!
      let T₁ : ℚ := Matrix.trace A
      let T₂ : ℚ := Matrix.trace (A ^ 2)
      let T₃ : ℚ := Matrix.trace (A ^ 3)
      have hT₁ : (T₁ : ℂ) = 2 * lam + mu := by simpa [T₁] using htr_pow 1
      have hT₂ : (T₂ : ℂ) = 2 * lam ^ 2 + mu ^ 2 := htr_pow 2
      have hT₃ : (T₃ : ℂ) = 2 * lam ^ 3 + mu ^ 3 := htr_pow 3
      have hden_q : 3 * T₂ - T₁ ^ 2 ≠ 0 := by
        intro h0
        have h0C : (3 * (T₂ : ℂ) - (T₁ : ℂ) ^ 2) = 0 := by exact_mod_cast h0
        rw [hT₁, hT₂] at h0C
        have hsq0 : 2 * (mu - lam) ^ 2 = 0 := by linear_combination h0C
        exact hlm (sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp hsq0).resolve_left (by norm_num)))).symm
      let δ_q : ℚ := (9 * T₃ - 9 * T₁ * T₂ + 2 * T₁ ^ 3) / (3 * T₂ - T₁ ^ 2)
      have hδ : (δ_q : ℂ) = mu - lam := by
        dsimp only [δ_q]
        have hdenC : (3 * (T₂ : ℂ) - (T₁ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_q
        push_cast; rw [div_eq_iff hdenC, hT₁, hT₂, hT₃]; ring
      let lam_q : ℚ := (T₁ - δ_q) / 3
      have hlam_eq : (lam_q : ℂ) = lam := by
        dsimp only [lam_q]; push_cast; rw [hT₁, hδ]; ring
      let B : Matrix (Fin 3) (Fin 3) ℚ := A - lam_q • 1
      have hB_map : B.map (algebraMap ℚ ℂ) = A.map (algebraMap ℚ ℂ) - lam • 1 := by
        dsimp only [B]
        rw [matrix_map_sub, matrix_map_smul, matrix_map_one, eq_ratCast, hlam_eq]
      have hB_vs : (B.map (algebraMap ℚ ℂ)).mulVec vs = 0 := by
        rw [hB_map, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA_vs, sub_self]
      have hB_vsc : (B.map (algebraMap ℚ ℂ)).mulVec vsc = 0 := by
        rw [hB_map, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA_vsc, sub_self]
      have hB_ms : (B.map (algebraMap ℚ ℂ)).mulVec ms = (mu - lam) • ms := by
        rw [hB_map, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA_ms, sub_smul]
      have hB_ne : B ≠ 0 := by
        intro h0
        have hms0 : (mu - lam) • ms = 0 := by
          rw [← hB_ms, h0, matrix_map_zero, Matrix.zero_mulVec]
        have h00 := congrFun hms0 0
        simp only [Pi.smul_apply, smul_eq_mul, ms, Matrix.cons_val_zero, Pi.zero_apply] at h00
        exact hlm (sub_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right (by norm_num))).symm
      -- Some column `k` of `B` is a nonzero rational multiple of `ms`:
      have hex_col : ∃ k : Fin 3, (fun i ↦ B i k) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hB_ne; ext i k; exact congrFun (hall k) i
      obtain ⟨k, hk_ne⟩ := hex_col
      let u : Fin 3 → ℚ := fun i ↦ B i k
      have hu_prop : ∃ c_sc : ℂ, c_sc ≠ 0 ∧ (fun i ↦ (u i : ℂ)) = c_sc • ms := by
        let coeff : Fin 3 → ℂ := P⁻¹.mulVec (Pi.single k 1)
        have hek : Pi.single k (1 : ℂ) =
            coeff 0 • vs + coeff 1 • vsc + coeff 2 • ms := by
          have h1 : P.mulVec coeff = Pi.single k 1 := by
            dsimp only [coeff]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]
          rw [← h1]; ext i
          have hP0 : P i 0 = vs i := rfl
          have hP1 : P i 1 = vsc i := rfl
          have hP2 : P i 2 = ms i := rfl
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hP0, hP1, hP2,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hBu : (fun i ↦ (u i : ℂ)) = (coeff 2 * (mu - lam)) • ms := by
          have h1 : (fun i ↦ (u i : ℂ)) = (B.map (algebraMap ℚ ℂ)).mulVec (Pi.single k 1) := by
            ext i; simp [u, Matrix.mulVec_single]
          rw [h1, hek, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hB_vs, hB_vsc, hB_ms, smul_zero, smul_zero, zero_add, zero_add,
            smul_smul]
        refine ⟨coeff 2 * (mu - lam), ?_, hBu⟩
        intro hc0; apply hk_ne; ext i
        apply Rat.cast_injective (α := ℂ)
        have := congrFun hBu i; rw [hc0, zero_smul] at this; simpa using this
      obtain ⟨c_sc, hc_ne, hu_eq⟩ := hu_prop
      have hu0_ne : u 0 ≠ 0 := by
        intro h0
        have := congrFun hu_eq 0
        simp only [h0, Rat.cast_zero, Pi.smul_apply, smul_eq_mul, ms, Matrix.cons_val_zero] at this
        exact mul_ne_zero hc_ne (by norm_num) this.symm
      let S_σ : ℚ := 2 * u 1 / u 0
      let N_σ : ℚ := u 2 / u 0
      have hS_σ : σ + starRingEnd ℂ σ = (S_σ : ℂ) := by
        have h0 := congrFun hu_eq 0; have h1 := congrFun hu_eq 1
        simp only [Pi.smul_apply, smul_eq_mul, ms, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1
        have hu0C : (u 0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hu0_ne
        dsimp only [S_σ]; push_cast; rw [eq_div_iff hu0C, h0, h1]; ring
      have hN_σ : σ * starRingEnd ℂ σ = (N_σ : ℂ) := by
        have h0 := congrFun hu_eq 0; have h2 := congrFun hu_eq 2
        simp only [Pi.smul_apply, smul_eq_mul, ms, Matrix.cons_val_zero,
          Matrix.cons_val] at h0 h2
        have hu0C : (u 0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hu0_ne
        dsimp only [N_σ]; push_cast; rw [eq_div_iff hu0C, h0, h2]; ring
      have hσ_sq : σ ^ 2 = (S_σ : ℂ) * σ - (N_σ : ℂ) := by
        rw [← hS_σ, ← hN_σ]; ring
      -- Now `vs = ![1, 0, -N_σ] + σ • ![0, 1, S_σ]` gives `τ` as a Möbius transform of `σ`!
      let a_vec : Fin 3 → ℚ := Φ.mulVec ![0, 1, S_σ]
      let b_vec : Fin 3 → ℚ := Φ.mulVec ![1, 0, -N_σ]
      have hlin_Φ : ∀ i : Fin 3, (a_vec i : ℂ) * σ + (b_vec i : ℂ) = (w * Δσ) * vt i := by
        intro i
        have hi := congrFun hΦ_vs i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [← hi]
        simp only [a_vec, b_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
          eq_ratCast, vs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, hσ_sq]
        push_cast; ring
      have hden_mob : (a_vec 0 : ℂ) * σ + (b_vec 0 : ℂ) ≠ 0 := by
        rw [hlin_Φ 0]; simp only [vt, Matrix.cons_val_zero, mul_one]
        exact mul_ne_zero hw hΔσ_ne
      have hmob : τ = ((a_vec 1 : ℂ) * σ + (b_vec 1 : ℂ)) /
          ((a_vec 0 : ℂ) * σ + (b_vec 0 : ℂ)) := by
        rw [hlin_Φ 0, hlin_Φ 1]
        simp only [vt, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        rw [eq_div_iff (mul_ne_zero hw hΔσ_ne)]; ring
      exact hni (isIsogenous_symm hσ hτ (isIsogenous_of_mobius hτ hden_mob hmob))

/-- Helper: `4 × 4` symmetric form `q4` on `Fin 4` (`x₀ y₃ - x₁ y₂ - x₂ y₁ + x₃ y₀`). -/
private def pairFormQ4 : Matrix (Fin 4) (Fin 4) ℚ :=
  ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]

/-- Equivalence between a `Fin 4` index and a `Fin 2 × Fin 2` pair. -/
def idx4 : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0), (1, 1)]

/-- `mixedPairHodgeBasis σ ρ f`'nin `Fin 4 → ℂ` vektörü. -/
def pairVec4 (σ ρ : ℂ) (f : Fin 2 → Bool) : Fin 4 → ℂ :=
  fun i ↦ mixedPairHodgeBasis σ ρ f ![(idx4 i).1, (idx4 i).2]

/-- Helper: converting a `Fin 4 → ℚ` vector into `CoordTensor 2`. -/
private def vec4ToCoord2 (v : Fin 4 → ℚ) : CoordTensor 2 := fun t ↦
  if t 0 = 0 then (if t 1 = 0 then v 0 else v 1) else (if t 1 = 0 then v 2 else v 3)

/-- **SIMPLICITY THEOREM (`weightOne_tensor_simple_of_noniso`)**:
when `¬ IsIsogenous σ ρ`, `V_σ ⊗ V_ρ ≅ ℚ⁴` is a simple pure `ℚ`-Hodge structure: every `ℚ`-subspace
`W ≤ (Fin 4 → ℚ)` whose complexification decomposes into `H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}` is either `⊥` or `⊤`! -/
theorem weightOne_tensor_simple_of_noniso {σ ρ : ℂ}
    (hσ : σ ≠ starRingEnd ℂ σ) (hρ : ρ ≠ starRingEnd ℂ ρ)
    (hni : ¬ IsIsogenous σ ρ)
    (W : Submodule ℚ (Fin 4 → ℚ))
    (hHodge :
      let WC : Submodule ℂ (Fin 4 → ℂ) :=
        Submodule.span ℂ {v : Fin 4 → ℂ | ∃ w ∈ W, v = fun i ↦ (w i : ℂ)}
      let H20 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![true, true]}
      let H02 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![false, false]}
      let H11 : Submodule ℂ (Fin 4 → ℂ) :=
        Submodule.span ℂ {pairVec4 σ ρ ![true, false], pairVec4 σ ρ ![false, true]}
      WC ≤ (WC ⊓ H20) ⊔ (WC ⊓ H11) ⊔ (WC ⊓ H02)) :
    W = ⊥ ∨ W = ⊤ := by
  have hpair_bot : mixedPairHodge σ ρ = ⊥ := by
    by_contra hne
    exact hni ((weightOne_dimTwo_hodgeOne_ne_bot_iff_iso hσ hρ).mp hne)
  let WC : Submodule ℂ (Fin 4 → ℂ) :=
    Submodule.span ℂ {v : Fin 4 → ℂ | ∃ w ∈ W, v = fun i ↦ (w i : ℂ)}
  let H20 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![true, true]}
  let H02 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![false, false]}
  let H11 : Submodule ℂ (Fin 4 → ℂ) :=
    Submodule.span ℂ {pairVec4 σ ρ ![true, false], pairVec4 σ ρ ![false, true]}
  have hconj_WC : ∀ v ∈ WC, (fun i ↦ starRingEnd ℂ (v i)) ∈ WC := by
    intro v hv
    refine Submodule.span_induction
      (p := fun z _ ↦ (fun i ↦ starRingEnd ℂ (z i)) ∈ WC)
      ?_ (by
        have h0 : (fun i : Fin 4 ↦ starRingEnd ℂ ((0 : Fin 4 → ℂ) i)) = 0 := by ext i; simp
        rw [h0]; exact Submodule.zero_mem WC)
      (fun a b _ _ ha hb ↦ by
        have heq : (fun i ↦ starRingEnd ℂ ((a + b) i)) =
            (fun i ↦ starRingEnd ℂ (a i)) + (fun i ↦ starRingEnd ℂ (b i)) := by ext i; simp
        rw [heq]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by
        have heq : (fun i ↦ starRingEnd ℂ ((c • a) i)) =
            (starRingEnd ℂ c) • (fun i ↦ starRingEnd ℂ (a i)) := by ext i; simp
        rw [heq]; exact Submodule.smul_mem _ _ ha) hv
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨w, hw, funext fun i ↦ ?_⟩
    simp
  have hconj_02_20 : ∀ v ∈ H02, (fun i ↦ starRingEnd ℂ (v i)) ∈ H20 := by
    intro v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    refine ⟨starRingEnd ℂ c, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [pairVec4, idx4, mixedPairHodgeBasis]
  have hconj_20_02 : ∀ v ∈ H20, (fun i ↦ starRingEnd ℂ (v i)) ∈ H02 := by
    intro v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    refine ⟨starRingEnd ℂ c, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [pairVec4, idx4, mixedPairHodgeBasis]
  have hH11_zero : ∀ w : Fin 4 → ℚ, (fun i ↦ (w i : ℂ)) ∈ H11 → w = 0 := by
    intro w hw
    rw [Submodule.mem_span_pair] at hw
    rcases hw with ⟨a, b, hab⟩
    have hmem : vec4ToCoord2 w ∈ mixedPairHodge σ ρ := by
      change (fun s ↦ (vec4ToCoord2 w s : ℂ)) ∈ Submodule.span ℂ _
      rw [Submodule.mem_span_pair]
      refine ⟨a, b, funext fun s ↦ ?_⟩
      have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
      rw [hs]
      generalize s 0 = a0; generalize s 1 = a1
      fin_cases a0 <;> fin_cases a1
      · simpa [vec4ToCoord2, pairVec4, idx4] using congrFun hab 0
      · simpa [vec4ToCoord2, pairVec4, idx4] using congrFun hab 1
      · simpa [vec4ToCoord2, pairVec4, idx4] using congrFun hab 2
      · simpa [vec4ToCoord2, pairVec4, idx4] using congrFun hab 3
    have hw0 : vec4ToCoord2 w = 0 := (Submodule.mem_bot ℚ).mp (hpair_bot ▸ hmem)
    ext i
    fin_cases i
    · simpa [vec4ToCoord2] using congrFun hw0 ![0, 0]
    · simpa [vec4ToCoord2] using congrFun hw0 ![0, 1]
    · simpa [vec4ToCoord2] using congrFun hw0 ![1, 0]
    · simpa [vec4ToCoord2] using congrFun hw0 ![1, 1]
  by_cases h20 : WC ⊓ H20 = ⊥
  · left
    have h02 : WC ⊓ H02 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v ⟨hvW, hv02⟩
      have hvc : (fun i ↦ starRingEnd ℂ (v i)) ∈ WC ⊓ H20 :=
        ⟨hconj_WC v hvW, hconj_02_20 v hv02⟩
      have h0 : (fun i ↦ starRingEnd ℂ (v i)) = 0 := (Submodule.mem_bot ℂ).mp (h20 ▸ hvc)
      ext i
      have hi := congrArg (starRingEnd ℂ) (congrFun h0 i); simpa using hi
    have hWC_11 : WC ≤ H11 := by
      refine le_trans hHodge ?_
      rw [h20, h02, bot_sup_eq, sup_bot_eq]
      exact inf_le_right
    rw [Submodule.eq_bot_iff]; intro w hw
    exact hH11_zero w (hWC_11 (Submodule.subset_span ⟨w, hw, rfl⟩))
  · right
    obtain ⟨v0, ⟨hv0W, hv020⟩, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h20
    change v0 ∈ Submodule.span ℂ {pairVec4 σ ρ ![true, true]} at hv020
    rw [Submodule.mem_span_singleton] at hv020
    rcases hv020 with ⟨c0, rfl⟩
    have hc0_ne : c0 ≠ 0 := fun h0 ↦ hv0_ne (by rw [h0, zero_smul])
    have hvTT_WC : pairVec4 σ ρ ![true, true] ∈ WC := by
      have h := Submodule.smul_mem WC c0⁻¹ hv0W
      rwa [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at h
    have hvFF_WC : pairVec4 σ ρ ![false, false] ∈ WC := by
      have h := hconj_WC _ hvTT_WC
      have heq : (fun i ↦ starRingEnd ℂ (pairVec4 σ ρ ![true, true] i)) =
          pairVec4 σ ρ ![false, false] := by
        ext i; fin_cases i <;> simp [pairVec4, idx4, mixedPairHodgeBasis]
      rwa [heq] at h
    -- Show `res : (Fin 4 → ℚ) →ₗ[ℚ] Module.Dual ℚ W` via `pairFormQ4` is injective:
    let res : (Fin 4 → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
      { toFun := fun x ↦
          { toFun := fun w ↦ dotProduct x (pairFormQ4.mulVec w.val)
            map_add' := fun a b ↦ by
              change dotProduct x (pairFormQ4.mulVec (a.val + b.val)) = _
              rw [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun q a ↦ by
              change dotProduct x (pairFormQ4.mulVec (q • a.val)) = _
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro w; exact add_dotProduct x₁ x₂ _
        map_smul' := fun q x ↦ by
          apply LinearMap.ext; intro w; exact smul_dotProduct q x _ }
    have hinj : Function.Injective res := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hxC : ∀ y ∈ WC, dotProduct (fun i ↦ (x i : ℂ))
          ((pairFormQ4.map (algebraMap ℚ ℂ)).mulVec y) = 0 := by
        intro y hy
        refine Submodule.span_induction
          (p := fun z _ ↦ dotProduct (fun i ↦ (x i : ℂ))
            ((pairFormQ4.map (algebraMap ℚ ℂ)).mulVec z) = 0)
          ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]) hy
        rintro _ ⟨w, hw, rfl⟩
        have hw0 : dotProduct x (pairFormQ4.mulVec w) = 0 := LinearMap.congr_fun hx ⟨w, hw⟩
        have hcast : dotProduct (fun i ↦ (x i : ℂ))
            ((pairFormQ4.map (algebraMap ℚ ℂ)).mulVec (fun i ↦ (w i : ℂ))) =
            ((dotProduct x (pairFormQ4.mulVec w) : ℚ) : ℂ) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
        rw [hcast, hw0, Rat.cast_zero]
      have hx_FF := hxC _ hvFF_WC
      have hx_TT := hxC _ hvTT_WC
      -- Expand `x` in the 4-vector basis `{vTT, vFF, vTF, vFT}`:
      let Δ : ℂ := (σ - starRingEnd ℂ σ) * (ρ - starRingEnd ℂ ρ)
      have hΔ_ne : Δ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hσ) (sub_ne_zero.mpr hρ)
      have hval_FF : (x 0 : ℂ) * starRingEnd ℂ σ * starRingEnd ℂ ρ - (x 1 : ℂ) * starRingEnd ℂ σ -
          (x 2 : ℂ) * starRingEnd ℂ ρ + (x 3 : ℂ) = 0 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply, eq_ratCast]
          at hx_FF
        simp only [pairFormQ4, pairVec4, idx4, mixedPairHodgeBasis, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
          one_ne_zero, Bool.false_eq_true, Rat.cast_zero, Rat.cast_one, Rat.cast_neg] at hx_FF
        linear_combination hx_FF
      have hval_TT : (x 0 : ℂ) * σ * ρ - (x 1 : ℂ) * σ - (x 2 : ℂ) * ρ + (x 3 : ℂ) = 0 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply, eq_ratCast]
          at hx_TT
        simp only [pairFormQ4, pairVec4, idx4, mixedPairHodgeBasis, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
          one_ne_zero, Rat.cast_zero, Rat.cast_one, Rat.cast_neg] at hx_TT
        linear_combination hx_TT
      have hx_H11 : (fun i ↦ (x i : ℂ)) ∈ H11 := by
        rw [Submodule.mem_span_pair]
        let a : ℂ := ((x 0 : ℂ) * starRingEnd ℂ σ * ρ - (x 1 : ℂ) * starRingEnd ℂ σ -
          (x 2 : ℂ) * ρ + (x 3 : ℂ)) / (-Δ)
        let b : ℂ := ((x 0 : ℂ) * σ * starRingEnd ℂ ρ - (x 1 : ℂ) * σ -
          (x 2 : ℂ) * starRingEnd ℂ ρ + (x 3 : ℂ)) / (-Δ)
        refine ⟨a, b, funext fun i ↦ ?_⟩
        have hnegΔ : -Δ ≠ 0 := neg_ne_zero.mpr hΔ_ne
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi4 with rfl | rfl | rfl | rfl <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairVec4, idx4, mixedPairHodgeBasis,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one, a, b]
        · rw [← add_div, div_eq_iff hnegΔ]; dsimp only [Δ]
          linear_combination hval_FF + hval_TT
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hnegΔ]; dsimp only [Δ]
          linear_combination ρ * hval_FF + starRingEnd ℂ ρ * hval_TT
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hnegΔ]; dsimp only [Δ]
          linear_combination σ * hval_FF + starRingEnd ℂ σ * hval_TT
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hnegΔ]; dsimp only [Δ]
          linear_combination σ * ρ * hval_FF + starRingEnd ℂ σ * starRingEnd ℂ ρ * hval_TT
      exact hH11_zero x hx_H11
    have hle : Module.finrank ℚ (Fin 4 → ℚ) ≤ Module.finrank ℚ W := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Subspace.dual_finrank_eq] at h1
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) hle)

/-- Helper (Partition `(2, 1, 1)`): when `τ, σ, ρ` are three pairwise non-isogenous periods,
`mixedHodgeClasses ![τ, τ, σ, ρ] = ⊥`! -/
private lemma mixedHodgeClasses_two_one_one {τ σ ρ : ℂ}
    (hτ : τ ≠ starRingEnd ℂ τ) (hσ : σ ≠ starRingEnd ℂ σ) (hρ : ρ ≠ starRingEnd ℂ ρ)
    (hσρ : ¬ IsIsogenous σ ρ) :
    mixedHodgeClasses ![τ, τ, σ, ρ] = ⊥ := by
  have hpair_bot : mixedPairHodge σ ρ = ⊥ := by
    by_contra hne; exact hσρ ((weightOne_dimTwo_hodgeOne_ne_bot_iff_iso hσ hρ).mp hne)
  have hτall : ∀ k : Fin 4, (![τ, τ, σ, ρ] : Fin 4 → ℂ) k ≠
      starRingEnd ℂ ((![τ, τ, σ, ρ] : Fin 4 → ℂ) k) := by
    intro k; fin_cases k <;> simp [hτ, hσ, hρ]
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨w, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff ![τ, τ, σ, ρ] hτall c).mp hc
  let k01 : CoordTensor 2 := fun t ↦ c ![0, 1, t 0, t 1] - c ![1, 0, t 0, t 1]
  have hk01_mem : k01 ∈ mixedPairHodge σ ρ := by
    change (fun t ↦ (k01 t : ℂ)) ∈ Submodule.span ℂ _
    rw [Submodule.mem_span_pair]
    refine ⟨(starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄),
      (τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄), funext fun t ↦ ?_⟩
    have h01 := hz ![0, 1, t 0, t 1]; have h10 := hz ![1, 0, t 0, t 1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k01, Rat.cast_sub, h01, h10,
      mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
      one_ne_zero, Bool.false_eq_true, one_mul, mul_one]
    ring
  have hk01_0 : k01 = 0 := (Submodule.mem_bot ℚ).mp (hpair_bot ▸ hk01_mem)
  have hz13_14 : z₁₃ = starRingEnd ℂ z₁₄ := by
    let g : (Fin 2 → Bool) → ℂ := fun f ↦
      if f = ![true, false] then (starRingEnd ℂ τ - τ) * (z₁₃ - starRingEnd ℂ z₁₄)
      else if f = ![false, true] then (τ - starRingEnd ℂ τ) * (starRingEnd ℂ z₁₃ - z₁₄)
      else 0
    have hsum : ∑ f : Fin 2 → Bool, g f • mixedPairHodgeBasis σ ρ f = 0 := by
      ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h4 : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![true, true], ![true, false], ![false, true], ![false, false]} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hfe : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
        rw [hfe]; cases f 0 <;> cases f 1 <;> simp
      rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [g, ↓reduceIte, show (![true, true] : Fin 2 → Bool) ≠ ![true, false] by decide,
        show (![true, true] : Fin 2 → Bool) ≠ ![false, true] by decide,
        show (![false, true] : Fin 2 → Bool) ≠ ![true, false] by decide,
        show (![false, false] : Fin 2 → Bool) ≠ ![true, false] by decide,
        show (![false, false] : Fin 2 → Bool) ≠ ![false, true] by decide,
        zero_mul, zero_add, add_zero]
      have ht : (k01 t : ℂ) = 0 := by rw [hk01_0]; simp
      have h01 := hz ![0, 1, t 0, t 1]; have h10 := hz ![1, 0, t 0, t 1]
      simp only [k01, Rat.cast_sub, h01, h10, mixedHodgeBasis, Fin.prod_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one] at ht
      simp only [mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, ↓reduceIte]
      linear_combination ht
    have h0 := Fintype.linearIndependent_iff.mp
      (mixedPairHodgeBasis_linearIndependent hσ hρ) g hsum ![true, false]
    simp only [g, ↓reduceIte] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hτ.symm))
  -- Build `Φ : Matrix (Fin 4) (Fin 3) ℚ` whose range is a Hodge substructure of `V_σ ⊗ V_ρ`:
  let idx2 : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]
  let M : Matrix (Fin 4) (Fin 3) ℚ := fun i j ↦
    c ![(idx2 j).1, (idx2 j).2, (idx4 i).1, (idx4 i).2]
  let Φ : Matrix (Fin 4) (Fin 3) ℚ := M * sym2J3
  let vt : Fin 3 → ℂ := ![1, τ, τ ^ 2]
  let vtc : Fin 3 → ℂ := ![1, starRingEnd ℂ τ, starRingEnd ℂ τ ^ 2]
  let mt : Fin 3 → ℂ := ![2, τ + starRingEnd ℂ τ, 2 * τ * starRingEnd ℂ τ]
  let Δτ : ℂ := (τ - starRingEnd ℂ τ) ^ 2
  have hz14_eq : z₁₄ = starRingEnd ℂ z₁₃ := by
    have := congrArg (starRingEnd ℂ) hz13_14; simpa using this.symm
  have hM_val : ∀ i : Fin 4, ∀ j : Fin 3, (M i j : ℂ) =
      w * vt j * pairVec4 σ ρ ![false, false] i +
      starRingEnd ℂ w * vtc j * pairVec4 σ ρ ![true, true] i +
      mt j * (z₁₃ * pairVec4 σ ρ ![true, false] i +
        starRingEnd ℂ z₁₃ * pairVec4 σ ρ ![false, true] i) := by
    intro i j; dsimp only [M]; rw [hz, hz14_eq]
    fin_cases i <;> fin_cases j <;>
      simp [idx2, idx4, vt, vtc, mt, pairVec4, mixedHodgeBasis, mixedPairHodgeBasis,
        Fin.prod_univ_four] <;> ring
  have hΦ_vt : (Φ.map (algebraMap ℚ ℂ)).mulVec vt =
      (starRingEnd ℂ w * Δτ) • pairVec4 σ ρ ![true, true] := by
    ext i
    dsimp only [Φ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [sym2J3, hM_val, vt, vtc, mt, Δτ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
    ring
  have hΦ_vtc : (Φ.map (algebraMap ℚ ℂ)).mulVec vtc =
      (w * Δτ) • pairVec4 σ ρ ![false, false] := by
    ext i
    dsimp only [Φ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [sym2J3, hM_val, vt, vtc, mt, Δτ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
    ring
  have hΦ_mt : (Φ.map (algebraMap ℚ ℂ)).mulVec mt =
      (-2 * Δτ) • (z₁₃ • pairVec4 σ ρ ![true, false] +
        starRingEnd ℂ z₁₃ • pairVec4 σ ρ ![false, true]) := by
    ext i
    dsimp only [Φ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [sym2J3, hM_val, vt, vtc, mt, Δτ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
      Rat.cast_ofNat]
    ring
  let W : Submodule ℚ (Fin 4 → ℚ) := LinearMap.range (Matrix.mulVecLin Φ)
  have hW_hodge :
      let WC : Submodule ℂ (Fin 4 → ℂ) :=
        Submodule.span ℂ {v : Fin 4 → ℂ | ∃ u ∈ W, v = fun i ↦ (u i : ℂ)}
      let H20 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![true, true]}
      let H02 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {pairVec4 σ ρ ![false, false]}
      let H11 : Submodule ℂ (Fin 4 → ℂ) :=
        Submodule.span ℂ {pairVec4 σ ρ ![true, false], pairVec4 σ ρ ![false, true]}
      WC ≤ (WC ⊓ H20) ⊔ (WC ⊓ H11) ⊔ (WC ⊓ H02) := by
    intro WC H20 H02 H11
    -- Any `Φ_ℂ *ᵥ y` (`y : Fin 3 → ℂ`) lies in `WC`:
    have hmul_WC : ∀ y : Fin 3 → ℂ, (Φ.map (algebraMap ℚ ℂ)).mulVec y ∈ WC := by
      intro y
      have hy : y = ∑ k : Fin 3, y k • Pi.single k (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, Matrix.mulVec_sum]
      refine Submodule.sum_mem WC fun k _ ↦ ?_
      rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem WC (y k) (Submodule.subset_span ?_)
      refine ⟨Φ.mulVec (Pi.single k 1), ⟨Pi.single k 1, rfl⟩, funext fun i ↦ ?_⟩
      simp [Matrix.mulVec_single]
    -- `{vt, vtc, mt}` spans `Fin 3 → ℂ`:
    let P : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
      if j = 0 then vt i else if j = 1 then vtc i else mt i
    have hP_unit : IsUnit P.det := by
      have hdet : P.det = (τ - starRingEnd ℂ τ) ^ 3 := by
        rw [Matrix.det_fin_three]
        simp only [P, vt, vtc, mt, Fin.isValue, ↓reduceIte, one_ne_zero,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hdet, isUnit_iff_ne_zero]; exact pow_ne_zero 3 (sub_ne_zero.mpr hτ)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    let xC : Fin 3 → ℂ := fun j ↦ (x j : ℂ)
    have hx_eq : (fun i ↦ ((Matrix.mulVecLin Φ x) i : ℂ)) =
        (Φ.map (algebraMap ℚ ℂ)).mulVec xC := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, xC]
    rw [SetLike.mem_coe, hx_eq]
    let coeff := P⁻¹.mulVec xC
    have hxC : xC = coeff 0 • vt + coeff 1 • vtc + coeff 2 • mt := by
      have h1 : P.mulVec coeff = xC := by
        dsimp only [coeff]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]
      rw [← h1]; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    rw [hxC, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.mem_sup_left (Submodule.mem_sup_left ⟨Submodule.smul_mem WC _ (hmul_WC vt),
        ?_⟩)
      rw [hΦ_vt, smul_smul]; exact Submodule.smul_mem H20 _ (Submodule.subset_span rfl)
    · refine Submodule.mem_sup_right ⟨Submodule.smul_mem WC _ (hmul_WC vtc), ?_⟩
      rw [hΦ_vtc, smul_smul]; exact Submodule.smul_mem H02 _ (Submodule.subset_span rfl)
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨Submodule.smul_mem WC _ (hmul_WC mt),
        ?_⟩)
      rw [hΦ_mt, smul_smul]
      exact Submodule.smul_mem H11 _ (Submodule.add_mem H11
        (Submodule.smul_mem H11 _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem H11 _ (Submodule.subset_span (Or.inr rfl))))
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hle : Module.finrank ℚ W ≤ Module.finrank ℚ (Fin 3 → ℚ) :=
      LinearMap.finrank_range_le (Matrix.mulVecLin Φ)
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  have hW_bot : W = ⊥ := (weightOne_tensor_simple_of_noniso hσ hρ hσρ W hW_hodge).resolve_right
    hW_ne_top
  have hΦ0 : Φ = 0 := by
    ext i j
    have hm : Φ.mulVec (Pi.single j 1) ∈ W := ⟨Pi.single j 1, rfl⟩
    rw [hW_bot, Submodule.mem_bot] at hm
    simpa [Matrix.mulVec_single] using congrFun hm i
  have hM0 : M = 0 := by
    let J3inv : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, -(1 / 2 : ℚ), 0], ![1, 0, 0]]
    have hJ : sym2J3 * J3inv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [sym2J3, J3inv]
    calc M = M * (sym2J3 * J3inv) := by rw [hJ, Matrix.mul_one]
      _ = Φ * J3inv := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [hΦ0, Matrix.zero_mul]
  ext s
  have hsym01 : c ![0, 1, s 2, s 3] = c ![1, 0, s 2, s 3] :=
    sub_eq_zero.mp (by simpa [k01] using congrFun hk01_0 ![s 2, s 3])
  have hs : s = ![s 0, s 1, s 2, s 3] := by ext k; fin_cases k <;> rfl
  rw [hs]
  have hMij : ∀ (a b : Fin 2) (i : Fin 4), c ![a, b, (idx4 i).1, (idx4 i).2] = 0 := by
    intro a b i
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · simpa [M, idx2] using congrFun (congrFun hM0 i) 0
    · simpa [M, idx2] using congrFun (congrFun hM0 i) 1
    · have hsym : c ![0, 1, (idx4 i).1, (idx4 i).2] = c ![1, 0, (idx4 i).1, (idx4 i).2] :=
        sub_eq_zero.mp (by simpa [k01] using congrFun hk01_0 ![(idx4 i).1, (idx4 i).2])
      rw [← hsym]
      simpa [M, idx2] using congrFun (congrFun hM0 i) 1
    · simpa [M, idx2] using congrFun (congrFun hM0 i) 2
  generalize s 2 = a2; generalize s 3 = a3
  fin_cases a2 <;> fin_cases a3
  · exact hMij (s 0) (s 1) 0
  · exact hMij (s 0) (s 1) 1
  · exact hMij (s 0) (s 1) 2
  · exact hMij (s 0) (s 1) 3

/-- Helper: in the space `Fin 4 → ℂ`, if a polynomial `h` not divisible by `(X - C r)` for `r : ℂ`
satisfies `h ∣ (X - C r)^k`, then `h` is a unit (constant). -/
private lemma eq_one_of_monic_dvd_X_sub_C_pow {h : Polynomial ℂ} (hmon : h.Monic)
    {r : ℂ} {k : ℕ} (hdvd : h ∣ (Polynomial.X - Polynomial.C r) ^ k)
    (hndvd : ¬ (Polynomial.X - Polynomial.C r) ∣ h) : h = 1 := by
  have hev : h.eval r ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hcop : IsCoprime h (Polynomial.X - Polynomial.C r) := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show (h - Polynomial.C (h.eval r)).IsRoot r by simp)
    refine ⟨Polynomial.C (h.eval r)⁻¹, -Polynomial.C (h.eval r)⁻¹ * q, ?_⟩
    have h1 : h - Polynomial.C (h.eval r) = (Polynomial.X - Polynomial.C r) * q := hq
    have h2 : Polynomial.C (h.eval r)⁻¹ * (h - Polynomial.C (h.eval r)) =
        Polynomial.C (h.eval r)⁻¹ * h - 1 := by
      rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hev, Polynomial.C_1]
    linear_combination -h2 + Polynomial.C (h.eval r)⁻¹ * h1
  have hunit : IsUnit h := isUnit_of_dvd_one
    ((hcop.pow_right (n := k)).dvd_of_dvd_mul_left (by simpa using hdvd))
  exact Polynomial.eq_one_of_monic_natDegree_zero hmon
    (Polynomial.natDegree_eq_zero_of_isUnit hunit)

/-- Helper: the image in `ℂ[X]` of an irreducible monic polynomial `m` in `ℚ[X]` is
squarefree (`∀ r : ℂ, ¬ (X - C r)^2 ∣ m.map (algebraMap ℚ ℂ)`). -/
private lemma irreducible_monic_rat_map_squarefree {m : Polynomial ℚ}
    (hirr : Irreducible m) (hmon : m.Monic) (r : ℂ) :
    ¬ (Polynomial.X - Polynomial.C r) ^ 2 ∣ m.map (algebraMap ℚ ℂ) := by
  have hpos : 1 ≤ m.natDegree := by
    by_contra h0
    have hd0 : m.natDegree = 0 := by omega
    have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    exact hirr.not_isUnit (by rw [hm1]; exact isUnit_one)
  have hder_ne : Polynomial.derivative m ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff (m.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show m.natDegree - 1 + 1 = m.natDegree by omega] at hc
    have hlc : m.coeff m.natDegree = 1 := hmon.leadingCoeff
    rw [hlc, one_mul, show ((m.natDegree - 1 : ℕ) : ℚ) + 1 = (m.natDegree : ℚ) by
      norm_cast; omega] at hc
    have hn : (m.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hn hc
  have hder_lt : (Polynomial.derivative m).natDegree < m.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  let g := EuclideanDomain.gcd m (Polynomial.derivative m)
  have hg_dvd_m : g ∣ m := EuclideanDomain.gcd_dvd_left m (Polynomial.derivative m)
  have hg_dvd_d : g ∣ Polynomial.derivative m :=
    EuclideanDomain.gcd_dvd_right m (Polynomial.derivative m)
  have hg_unit : IsUnit g := by
    rcases hirr.dvd_iff.mp hg_dvd_m with hu | hass
    · exact hu
    · exfalso
      have hm_dvd_d : m ∣ Polynomial.derivative m := dvd_trans hass.dvd hg_dvd_d
      have hle := Polynomial.natDegree_le_of_dvd hm_dvd_d hder_ne
      omega
  have hbez : ∃ a b : Polynomial ℚ, a * m + b * Polynomial.derivative m = 1 := by
    rcases hg_unit with ⟨u, hu⟩
    refine ⟨(u⁻¹ : (Polynomial ℚ)ˣ).val * EuclideanDomain.gcdA m (Polynomial.derivative m),
      (u⁻¹ : (Polynomial ℚ)ˣ).val * EuclideanDomain.gcdB m (Polynomial.derivative m), ?_⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab m (Polynomial.derivative m)
    have h2 : (u⁻¹ : (Polynomial ℚ)ˣ).val * g = 1 := by rw [← hu]; exact u.inv_mul
    calc (u⁻¹ : (Polynomial ℚ)ˣ).val * EuclideanDomain.gcdA m (Polynomial.derivative m) * m +
          (u⁻¹ : (Polynomial ℚ)ˣ).val * EuclideanDomain.gcdB m (Polynomial.derivative m) *
            Polynomial.derivative m
        = (u⁻¹ : (Polynomial ℚ)ˣ).val *
            (m * EuclideanDomain.gcdA m (Polynomial.derivative m) +
             Polynomial.derivative m * EuclideanDomain.gcdB m (Polynomial.derivative m)) := by ring
      _ = (u⁻¹ : (Polynomial ℚ)ˣ).val * g := by rw [← h1]
      _ = 1 := h2
  rcases hbez with ⟨a, b, hab⟩
  intro hdvd2
  have hbezC : a.map (algebraMap ℚ ℂ) * m.map (algebraMap ℚ ℂ) +
      b.map (algebraMap ℚ ℂ) * Polynomial.derivative (m.map (algebraMap ℚ ℂ)) = 1 := by
    have h1 := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at h1
    rwa [← Polynomial.derivative_map] at h1
  rcases hdvd2 with ⟨q, hq⟩
  have hX_dvd_m : (Polynomial.X - Polynomial.C r) ∣ m.map (algebraMap ℚ ℂ) :=
    ⟨(Polynomial.X - Polynomial.C r) * q, by rw [hq]; ring⟩
  have hX_dvd_dm : (Polynomial.X - Polynomial.C r) ∣
      Polynomial.derivative (m.map (algebraMap ℚ ℂ)) := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    refine dvd_add (dvd_mul_of_dvd_left ?_ q) (dvd_mul_of_dvd_left ?_ _)
    · exact ⟨2, by simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]; ring⟩
    · exact ⟨Polynomial.X - Polynomial.C r, by ring⟩
  have hX_dvd_1 : (Polynomial.X - Polynomial.C r) ∣ (1 : Polynomial ℂ) := by
    rw [← hbezC]
    exact dvd_add (dvd_mul_of_dvd_right hX_dvd_m _) (dvd_mul_of_dvd_right hX_dvd_dm _)
  have h10 := Polynomial.dvd_iff_isRoot.mp hX_dvd_1
  simp at h10

set_option maxHeartbeats 800000 in
-- Extra heartbeat for verifying the 4×4 eigenvalue / minimal polynomial decomposition in a single block
/-- **PARTITION `(1, 1, 1, 1)` VANISHING (`weightOne_tensor_iso_implies_pair_iso`)**:
for any 4 pairwise non-isogenous periods `τ : Fin 4 → ℂ` (`∀ i ≠ j, ¬ IsIsogenous (τ i) (τ j)`),
`mixedHodgeClasses τ = ⊥`! -/
theorem weightOne_tensor_iso_implies_pair_iso {τ : Fin 4 → ℂ}
    (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k))
    (hpair : ∀ i j : Fin 4, i ≠ j → ¬ IsIsogenous (τ i) (τ j)) :
    mixedHodgeClasses τ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  by_contra hc_ne
  obtain ⟨z₁₂, z₁₃, z₁₄, hz⟩ := (mem_mixedHodgeClasses_conj_iff τ hτ c).mp hc
  let Mc : Matrix (Fin 4) (Fin 4) ℚ := fun i j ↦
    c ![(idx4 i).1, (idx4 i).2, (idx4 j).1, (idx4 j).2]
  let Φ : Matrix (Fin 4) (Fin 4) ℚ := Mc.transpose * pairFormQ4
  let Ψ : Matrix (Fin 4) (Fin 4) ℚ := Mc * pairFormQ4
  let A : Matrix (Fin 4) (Fin 4) ℚ := Ψ * Φ
  let vTT := pairVec4 (τ 0) (τ 1) ![true, true]
  let vFF := pairVec4 (τ 0) (τ 1) ![false, false]
  let vTF := pairVec4 (τ 0) (τ 1) ![true, false]
  let vFT := pairVec4 (τ 0) (τ 1) ![false, true]
  let wTT := pairVec4 (τ 2) (τ 3) ![true, true]
  let wFF := pairVec4 (τ 2) (τ 3) ![false, false]
  let wTF := pairVec4 (τ 2) (τ 3) ![true, false]
  let wFT := pairVec4 (τ 2) (τ 3) ![false, true]
  let Δ₀₁ : ℂ := (τ 0 - starRingEnd ℂ (τ 0)) * (τ 1 - starRingEnd ℂ (τ 1))
  let Δ₂₃ : ℂ := (τ 2 - starRingEnd ℂ (τ 2)) * (τ 3 - starRingEnd ℂ (τ 3))
  have hΔ₀₁_ne : Δ₀₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hτ 0)) (sub_ne_zero.mpr (hτ 1))
  have hΔ₂₃_ne : Δ₂₃ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hτ 2)) (sub_ne_zero.mpr (hτ 3))
  have hMc_val : ∀ i j : Fin 4, (Mc i j : ℂ) =
      z₁₂ * vTT i * wFF j + starRingEnd ℂ z₁₂ * vFF i * wTT j +
      z₁₃ * vTF i * wTF j + starRingEnd ℂ z₁₃ * vFT i * wFT j +
      z₁₄ * vTF i * wFT j + starRingEnd ℂ z₁₄ * vFT i * wTF j := by
    intro i j; dsimp only [Mc]; rw [hz]
    fin_cases i <;> fin_cases j <;>
      simp [idx4, vTT, vFF, vTF, vFT, wTT, wFF, wTF, wFT, pairVec4,
        mixedHodgeBasis, mixedPairHodgeBasis, Fin.prod_univ_four] <;> ring
  have hΦ_TT : (Φ.map (algebraMap ℚ ℂ)).mulVec vTT = (Δ₀₁ * starRingEnd ℂ z₁₂) • wTT := by
    ext j; dsimp only [Φ]; rw [Matrix.map_mul, matrix_map_transpose]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₀₁, vTT, vFF, vTF, vFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΦ_FF : (Φ.map (algebraMap ℚ ℂ)).mulVec vFF = (Δ₀₁ * z₁₂) • wFF := by
    ext j; dsimp only [Φ]; rw [Matrix.map_mul, matrix_map_transpose]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₀₁, vTT, vFF, vTF, vFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΦ_TF : (Φ.map (algebraMap ℚ ℂ)).mulVec vTF =
      (-Δ₀₁ * starRingEnd ℂ z₁₄) • wTF + (-Δ₀₁ * starRingEnd ℂ z₁₃) • wFT := by
    ext j; dsimp only [Φ]; rw [Matrix.map_mul, matrix_map_transpose]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₀₁, vTT, vFF, vTF, vFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΦ_FT : (Φ.map (algebraMap ℚ ℂ)).mulVec vFT =
      (-Δ₀₁ * z₁₃) • wTF + (-Δ₀₁ * z₁₄) • wFT := by
    ext j; dsimp only [Φ]; rw [Matrix.map_mul, matrix_map_transpose]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₀₁, vTT, vFF, vTF, vFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΨ_TT : (Ψ.map (algebraMap ℚ ℂ)).mulVec wTT = (Δ₂₃ * z₁₂) • vTT := by
    ext i; dsimp only [Ψ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₂₃, wTT, wFF, wTF, wFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΨ_FF : (Ψ.map (algebraMap ℚ ℂ)).mulVec wFF = (Δ₂₃ * starRingEnd ℂ z₁₂) • vFF := by
    ext i; dsimp only [Ψ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₂₃, wTT, wFF, wTF, wFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΨ_TF : (Ψ.map (algebraMap ℚ ℂ)).mulVec wTF =
      (-Δ₂₃ * z₁₄) • vTF + (-Δ₂₃ * starRingEnd ℂ z₁₃) • vFT := by
    ext i; dsimp only [Ψ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₂₃, wTT, wFF, wTF, wFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  have hΨ_FT : (Ψ.map (algebraMap ℚ ℂ)).mulVec wFT =
      (-Δ₂₃ * z₁₃) • vTF + (-Δ₂₃ * starRingEnd ℂ z₁₄) • vFT := by
    ext i; dsimp only [Ψ]; rw [Matrix.map_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.map_apply, eq_ratCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [pairFormQ4, hMc_val, Δ₂₃, wTT, wFF, wTF, wFT, pairVec4, idx4,
      mixedPairHodgeBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul,
      mul_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    ring
  -- Helper: any rational `4 × 4` matrix preserving `(2,0), (1,1), (0,2)` of `V₀₁ → V_target` has
  -- `ker M = ⊥ ∨ ker M = ⊤` by simplicity of `V₀₁`!
  have hbasis_mat : ∀ (α β : ℂ), α ≠ starRingEnd ℂ α → β ≠ starRingEnd ℂ β →
      let Q : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
        if j = 0 then pairVec4 α β ![true, true] i
        else if j = 1 then pairVec4 α β ![false, false] i
        else if j = 2 then pairVec4 α β ![true, false] i
        else pairVec4 α β ![false, true] i
      IsUnit Q.det := by
    intro α β hα hβ Q
    let d : ℂ := (α - starRingEnd ℂ α) * (β - starRingEnd ℂ β)
    let R : Matrix (Fin 4) (Fin 4) ℂ :=
      ![![starRingEnd ℂ α * starRingEnd ℂ β, -starRingEnd ℂ α, -starRingEnd ℂ β, 1],
        ![α * β, -α, -β, 1],
        ![-starRingEnd ℂ α * β, starRingEnd ℂ α, β, -1],
        ![-α * starRingEnd ℂ β, α, starRingEnd ℂ β, -1]]
    have hRQ : R * Q = d • 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
        simp [R, Q, d, pairVec4, idx4, mixedPairHodgeBasis] <;> ring
    have hd_ne : d ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hα) (sub_ne_zero.mpr hβ)
    rw [isUnit_iff_ne_zero]; intro hQ0
    have hdet : (R * Q).det = 0 := by rw [Matrix.det_mul, hQ0, mul_zero]
    rw [hRQ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    exact pow_ne_zero 4 hd_ne hdet
  have hker_simple : ∀ (α β : ℂ) (hα : α ≠ starRingEnd ℂ α) (hβ : β ≠ starRingEnd ℂ β)
      (M : Matrix (Fin 4) (Fin 4) ℚ),
      (M.map (algebraMap ℚ ℂ)).mulVec vTT ∈ Submodule.span ℂ {pairVec4 α β ![true, true]} →
      (M.map (algebraMap ℚ ℂ)).mulVec vFF ∈ Submodule.span ℂ {pairVec4 α β ![false, false]} →
      (M.map (algebraMap ℚ ℂ)).mulVec vTF ∈
        Submodule.span ℂ {pairVec4 α β ![true, false], pairVec4 α β ![false, true]} →
      (M.map (algebraMap ℚ ℂ)).mulVec vFT ∈
        Submodule.span ℂ {pairVec4 α β ![true, false], pairVec4 α β ![false, true]} →
      LinearMap.ker (Matrix.mulVecLin M) = ⊥ ∨ LinearMap.ker (Matrix.mulVecLin M) = ⊤ := by
    intro α β hα hβ M hMTT hMFF hMTF hMFT
    refine weightOne_tensor_simple_of_noniso (hτ 0) (hτ 1)
      (hpair 0 1 (by decide)) (LinearMap.ker (Matrix.mulVecLin M)) ?_
    intro KC H20 H02 H11
    -- Any `v ∈ Fin 4 → ℂ` with `M_ℂ *ᵥ v = 0` lies in `KC`:
    have hker_eq : ∀ v : Fin 4 → ℂ, (M.map (algebraMap ℚ ℂ)).mulVec v = 0 → v ∈ KC := by
      -- Choose a ℚ-complement `L` of `K := ker (mulVecLin M)`:
      let K := LinearMap.ker (Matrix.mulVecLin M)
      obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
      let fL : L →ₗ[ℚ] (Fin 4 → ℚ) := (Matrix.mulVecLin M).comp L.subtype
      have hfL_inj : Function.Injective fL := by
        rw [injective_iff_map_eq_zero]; intro x hx
        exact Subtype.ext (Submodule.disjoint_def.mp hKL.disjoint x.val hx x.prop)
      obtain ⟨gL, hgL⟩ := LinearMap.exists_leftInverse_of_injective fL
        (LinearMap.ker_eq_bot.mpr hfL_inj)
      let pK : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) := K.subtype.comp (Submodule.projectionOnto K L hKL)
      let pL : (Fin 4 → ℚ) →ₗ[ℚ] L := Submodule.projectionOnto L K hKL.symm
      have hp_add : ∀ x : Fin 4 → ℚ, pK x + (pL x).val = x := fun x ↦ by
        have hx : x ∈ K ⊔ L := by rw [hKL.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add, map_add]
        have ha1 : pK a = a :=
          congrArg Subtype.val (Submodule.projectionOnto_apply_left hKL ⟨a, ha⟩)
        have hb1 : pK b = 0 :=
          congrArg Subtype.val (Submodule.projectionOnto_apply_right hKL ⟨b, hb⟩)
        have ha2 : (pL a).val = 0 :=
          congrArg Subtype.val (Submodule.projectionOnto_apply_right hKL.symm ⟨a, ha⟩)
        have hb2 : (pL b).val = b :=
          congrArg Subtype.val (Submodule.projectionOnto_apply_left hKL.symm ⟨b, hb⟩)
        change (pK a + pK b) + ((pL a).val + (pL b).val) = a + b
        rw [ha1, hb1, ha2, hb2, add_zero, zero_add]
      -- Express `pK` and `L.subtype ∘ pL` as matrices:
      let MK := LinearMap.toMatrix' pK
      let ML := LinearMap.toMatrix' (L.subtype.comp pL)
      let MG := LinearMap.toMatrix' (L.subtype.comp gL)
      have hM_sum : MK + ML = 1 := by
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
        simp [MK, ML, hp_add]
      have hM_K : M * MK = 0 := by
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, map_zero, LinearMap.zero_apply]
        dsimp only [MK]; rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
        exact (Submodule.projectionOnto K L hKL x).prop
      have hM_G : MG * M * ML = ML := by
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [MG, ML]
        rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
        have h1 : gL (fL (pL x)) = pL x := LinearMap.congr_fun hgL (pL x)
        exact congrArg Subtype.val h1
      intro v hv
      have hMLv : (ML.map (algebraMap ℚ ℂ)).mulVec v = 0 := by
        have h1 : ((MG * M * ML).map (algebraMap ℚ ℂ)).mulVec v =
            (ML.map (algebraMap ℚ ℂ)).mulVec v := by rw [hM_G]
        rw [← h1]
        have hMML : M * ML = M := by
          calc M * ML = M * MK + M * ML := by rw [hM_K, zero_add]
            _ = M * (MK + ML) := by rw [Matrix.mul_add]
            _ = M := by rw [hM_sum, Matrix.mul_one]
        rw [Matrix.mul_assoc MG M ML, hMML, Matrix.map_mul, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]
      have hv_eq : v = (MK.map (algebraMap ℚ ℂ)).mulVec v := by
        have h1 : ((MK + ML).map (algebraMap ℚ ℂ)).mulVec v = v := by
          rw [hM_sum, matrix_map_one, Matrix.one_mulVec]
        rw [matrix_map_add, Matrix.add_mulVec, hMLv, add_zero] at h1
        exact h1.symm
      rw [hv_eq]
      have hvec : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec, Matrix.mulVec_sum]
      refine Submodule.sum_mem KC fun j _ ↦ ?_
      rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem KC (v j) (Submodule.subset_span ?_)
      refine ⟨pK (Pi.single j 1), (Submodule.projectionOnto K L hKL (Pi.single j 1)).prop,
        funext fun i ↦ ?_⟩
      simp [MK, Matrix.mulVec_single, LinearMap.toMatrix'_apply]
    -- Now decompose any generator of `KC` into `{vTT, vFF, vTF, vFT}`:
    let Q₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
      if j = 0 then vTT i else if j = 1 then vFF i else if j = 2 then vTF i else vFT i
    have hQ₀_unit : IsUnit Q₀.det := hbasis_mat (τ 0) (τ 1) (hτ 0) (hτ 1)
    let Q₁ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
      if j = 0 then pairVec4 α β ![true, true] i
      else if j = 1 then pairVec4 α β ![false, false] i
      else if j = 2 then pairVec4 α β ![true, false] i
      else pairVec4 α β ![false, true] i
    have hQ₁_unit : IsUnit Q₁.det := hbasis_mat α β hα hβ
    have hindep1 : ∀ a b c₁ d₁ : ℂ,
        a • pairVec4 α β ![true, true] + b • pairVec4 α β ![false, false] +
        c₁ • pairVec4 α β ![true, false] + d₁ • pairVec4 α β ![false, true] = 0 →
        a = 0 ∧ b = 0 ∧ c₁ = 0 ∧ d₁ = 0 := by
      intro a b c₁ d₁ h0
      let vec : Fin 4 → ℂ := ![a, b, c₁, d₁]
      have hQv : Q₁.mulVec vec = 0 := by
        ext i; have hi := congrFun h0 i
        have hQ0 : Q₁ i 0 = pairVec4 α β ![true, true] i := rfl
        have hQ1 : Q₁ i 1 = pairVec4 α β ![false, false] i := rfl
        have hQ2 : Q₁ i 2 = pairVec4 α β ![true, false] i := rfl
        have hQ3 : Q₁ i 3 = pairVec4 α β ![false, true] i := rfl
        have hv0 : vec 0 = a := rfl
        have hv1 : vec 1 = b := rfl
        have hv2 : vec 2 = c₁ := rfl
        have hv3 : vec 3 = d₁ := rfl
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hQ0, hQ1, hQ2, hQ3,
          hv0, hv1, hv2, hv3, Pi.zero_apply]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        linear_combination hi
      have hv0 : vec = 0 := by
        have := congrArg Q₁⁻¹.mulVec hQv
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q₁ hQ₁_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      exact ⟨congrFun hv0 0, congrFun hv0 1, congrFun hv0 2, congrFun hv0 3⟩
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    let wC : Fin 4 → ℂ := fun i ↦ (w i : ℂ)
    have hMw0 : (M.map (algebraMap ℚ ℂ)).mulVec wC = 0 := by
      have h0 : M.mulVec w = 0 := hw
      ext i
      have hcast : ((M.map (algebraMap ℚ ℂ)).mulVec wC) i = ((M.mulVec w i : ℚ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast, wC,
          Rat.cast_sum, Rat.cast_mul]
      rw [hcast, congrFun h0 i, Pi.zero_apply, Rat.cast_zero]; rfl
    let coeff := Q₀⁻¹.mulVec wC
    have hwC : wC = coeff 0 • vTT + coeff 1 • vFF + coeff 2 • vTF + coeff 3 • vFT := by
      have h1 : Q₀.mulVec coeff = wC := by
        dsimp only [coeff]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q₀ hQ₀_unit, Matrix.one_mulVec]
      rw [← h1]; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Q₀, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide]
      ring
    rw [Submodule.mem_span_singleton] at hMTT hMFF
    rw [Submodule.mem_span_pair] at hMTF hMFT
    rcases hMTT with ⟨aTT, haTT⟩; rcases hMFF with ⟨aFF, haFF⟩
    rcases hMTF with ⟨aTF1, aTF2, haTF⟩; rcases hMFT with ⟨aFT1, aFT2, haFT⟩
    have hM_parts : (M.map (algebraMap ℚ ℂ)).mulVec (coeff 0 • vTT) = 0 ∧
        (M.map (algebraMap ℚ ℂ)).mulVec (coeff 1 • vFF) = 0 ∧
        (M.map (algebraMap ℚ ℂ)).mulVec (coeff 2 • vTF + coeff 3 • vFT) = 0 := by
      rw [hwC, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        ← haTT, ← haFF, ← haTF, ← haFT] at hMw0
      have hlin : (coeff 0 * aTT) • pairVec4 α β ![true, true] +
          (coeff 1 * aFF) • pairVec4 α β ![false, false] +
          (coeff 2 * aTF1 + coeff 3 * aFT1) • pairVec4 α β ![true, false] +
          (coeff 2 * aTF2 + coeff 3 * aFT2) • pairVec4 α β ![false, true] = 0 := by
        ext i; have hi := congrFun hMw0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨h1, h2, h3, h4⟩ := hindep1 _ _ _ _ hlin
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mulVec_smul, ← haTT, smul_smul, h1, zero_smul]
      · rw [Matrix.mulVec_smul, ← haFF, smul_smul, h2, zero_smul]
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← haTF, ← haFT]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        calc coeff 2 * (aTF1 * pairVec4 α β ![true, false] i +
              aTF2 * pairVec4 α β ![false, true] i) +
              coeff 3 * (aFT1 * pairVec4 α β ![true, false] i +
                aFT2 * pairVec4 α β ![false, true] i)
            = (coeff 2 * aTF1 + coeff 3 * aFT1) * pairVec4 α β ![true, false] i +
              (coeff 2 * aTF2 + coeff 3 * aFT2) * pairVec4 α β ![false, true] i := by ring
          _ = 0 := by rw [h3, h4, zero_mul, zero_mul, add_zero]
    rw [SetLike.mem_coe]
    change wC ∈ _
    rw [show wC = (coeff 0 • vTT) + (coeff 2 • vTF + coeff 3 • vFT) + (coeff 1 • vFF) by
      rw [hwC]; abel]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        ⟨hker_eq _ hM_parts.1, Submodule.smul_mem H20 _ (Submodule.subset_span rfl)⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨hker_eq _ hM_parts.2.2, Submodule.add_mem H11
          (Submodule.smul_mem H11 _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem H11 _ (Submodule.subset_span (Or.inr rfl)))⟩)
    · exact Submodule.mem_sup_right
        ⟨hker_eq _ hM_parts.2.1, Submodule.smul_mem H02 _ (Submodule.subset_span rfl)⟩
  -- 1. `Φ` is invertible (and `z₁₂ ≠ 0`):
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hq4_sq : pairFormQ4 * pairFormQ4 = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [pairFormQ4]
    have hMc0 : Mc = 0 := by
      have ht : Mc.transpose = 0 := by
        calc Mc.transpose = Mc.transpose * (pairFormQ4 * pairFormQ4) := by
              rw [hq4_sq, Matrix.mul_one]
          _ = Φ * pairFormQ4 := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mul]
      ext i j; exact congrFun (congrFun ht j) i
    apply hc_ne; ext s
    have hs : s = ![s 0, s 1, s 2, s 3] := by ext k; fin_cases k <;> rfl
    rw [hs]
    generalize s 0 = a0; generalize s 1 = a1; generalize s 2 = a2; generalize s 3 = a3
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3
    · exact congrFun (congrFun hMc0 0) 0
    · exact congrFun (congrFun hMc0 0) 1
    · exact congrFun (congrFun hMc0 0) 2
    · exact congrFun (congrFun hMc0 0) 3
    · exact congrFun (congrFun hMc0 1) 0
    · exact congrFun (congrFun hMc0 1) 1
    · exact congrFun (congrFun hMc0 1) 2
    · exact congrFun (congrFun hMc0 1) 3
    · exact congrFun (congrFun hMc0 2) 0
    · exact congrFun (congrFun hMc0 2) 1
    · exact congrFun (congrFun hMc0 2) 2
    · exact congrFun (congrFun hMc0 2) 3
    · exact congrFun (congrFun hMc0 3) 0
    · exact congrFun (congrFun hMc0 3) 1
    · exact congrFun (congrFun hMc0 3) 2
    · exact congrFun (congrFun hMc0 3) 3
  have hΦ_ker : LinearMap.ker (Matrix.mulVecLin Φ) = ⊥ := by
    have hres := hker_simple (τ 2) (τ 3) (hτ 2) (hτ 3) Φ
      (by rw [hΦ_TT]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (by rw [hΦ_FF]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (by
        rw [hΦ_TF]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))))
      (by
        rw [hΦ_FT]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))))
    refine hres.resolve_right fun htop ↦ hΦ_ne ?_
    ext i j
    have hm : Pi.single j (1 : ℚ) ∈ LinearMap.ker (Matrix.mulVecLin Φ) := by rw [htop]; trivial
    simpa [Matrix.mulVec_single] using congrFun hm i
  have hΦ_unit : IsUnit (Φ.map (algebraMap ℚ ℂ)).det := by
    have hdetQ : Φ.det ≠ 0 := by
      intro hd0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      have hm : v ∈ LinearMap.ker (Matrix.mulVecLin Φ) := hv0
      rw [hΦ_ker, Submodule.mem_bot] at hm; exact hv_ne hm
    change IsUnit ((algebraMap ℚ ℂ).mapMatrix Φ).det
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact Rat.cast_ne_zero.mpr hdetQ
  -- 2. Split on `z₁₃ = 0`, `z₁₄ = 0`, or (`z₁₃ ≠ 0 ∧ z₁₄ ≠ 0`):
  let e0τ : Fin 4 → ℂ := ![1, 0, τ 0, 0]
  have he0_eq : e0τ = (τ 1 - starRingEnd ℂ (τ 1))⁻¹ •
      ((-starRingEnd ℂ (τ 1)) • vTT + (τ 1) • vTF) := by
    have hd1 : τ 1 - starRingEnd ℂ (τ 1) ≠ 0 := sub_ne_zero.mpr (hτ 1)
    ext i
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi4 with rfl | rfl | rfl | rfl <;>
      simp only [e0τ, vTT, vTF, pairVec4, idx4, mixedPairHodgeBasis, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true, one_mul, mul_one] <;>
      field_simp [hd1] <;> ring
  have he0_ne : (Φ.map (algebraMap ℚ ℂ)).mulVec e0τ ≠ 0 := by
    intro h0
    have h1 := congrArg (Φ.map (algebraMap ℚ ℂ))⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΦ_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have := congrFun h1 0; simp [e0τ] at this
  have hΦ_e0 : ∀ i : Fin 4, ((Φ.map (algebraMap ℚ ℂ)).mulVec e0τ) i =
      (Φ i 2 : ℂ) * τ 0 + (Φ i 0 : ℂ) := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, e0τ]; ring
  by_cases hz13 : z₁₃ = 0
  · -- `z₁₃ = 0` ⇒ `Φ_ℂ *ᵥ e0τ ∈ (1, τ 2) ⊗ ℂ²` ⇒ `IsIsogenous (τ 0) (τ 2)`!
    let y := (Φ.map (algebraMap ℚ ℂ)).mulVec e0τ
    have hy_prop : y 2 = τ 2 * y 0 ∧ y 3 = τ 2 * y 1 := by
      have hy_lin : y = (τ 1 - starRingEnd ℂ (τ 1))⁻¹ •
          (((-starRingEnd ℂ (τ 1)) * (Δ₀₁ * starRingEnd ℂ z₁₂)) • wTT +
           ((τ 1) * (-Δ₀₁ * starRingEnd ℂ z₁₄)) • wTF) := by
        dsimp only [y]; rw [he0_eq, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hΦ_TT, hΦ_TF, hz13, map_zero, mul_zero,
          zero_smul, add_zero, smul_smul, smul_smul]
      rw [hy_lin]
      constructor <;>
        simp [wTT, wTF, pairVec4, idx4, mixedPairHodgeBasis] <;> ring
    by_cases hy0 : y 0 ≠ 0
    · have hden : (Φ 0 2 : ℂ) * τ 0 + (Φ 0 0 : ℂ) ≠ 0 := by rwa [← hΦ_e0 0]
      have hmob : τ 2 = ((Φ 2 2 : ℂ) * τ 0 + (Φ 2 0 : ℂ)) /
          ((Φ 0 2 : ℂ) * τ 0 + (Φ 0 0 : ℂ)) := by
        rw [← hΦ_e0 2, ← hΦ_e0 0]; exact eq_div_of_mul_eq hy0 hy_prop.1.symm
      exact hpair 0 2 (by decide) (isIsogenous_of_mobius (hτ 2) hden hmob)
    · push Not at hy0
      have hy1 : y 1 ≠ 0 := by
        intro hy10; apply he0_ne; ext i
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact hy0
        · exact hy10
        · change y 2 = 0; rw [hy_prop.1, hy0, mul_zero]
        · change y 3 = 0; rw [hy_prop.2, hy10, mul_zero]
      have hden : (Φ 1 2 : ℂ) * τ 0 + (Φ 1 0 : ℂ) ≠ 0 := by rwa [← hΦ_e0 1]
      have hmob : τ 2 = ((Φ 3 2 : ℂ) * τ 0 + (Φ 3 0 : ℂ)) /
          ((Φ 1 2 : ℂ) * τ 0 + (Φ 1 0 : ℂ)) := by
        rw [← hΦ_e0 3, ← hΦ_e0 1]; exact eq_div_of_mul_eq hy1 hy_prop.2.symm
      exact hpair 0 2 (by decide) (isIsogenous_of_mobius (hτ 2) hden hmob)
  by_cases hz14 : z₁₄ = 0
  · -- `z₁₄ = 0` ⇒ `Φ_ℂ *ᵥ e0τ ∈ ℂ² ⊗ (1, τ 3)` ⇒ `IsIsogenous (τ 0) (τ 3)`!
    let y := (Φ.map (algebraMap ℚ ℂ)).mulVec e0τ
    have hy_prop : y 1 = τ 3 * y 0 ∧ y 3 = τ 3 * y 2 := by
      have hy_lin : y = (τ 1 - starRingEnd ℂ (τ 1))⁻¹ •
          (((-starRingEnd ℂ (τ 1)) * (Δ₀₁ * starRingEnd ℂ z₁₂)) • wTT +
           ((τ 1) * (-Δ₀₁ * starRingEnd ℂ z₁₃)) • wFT) := by
        dsimp only [y]; rw [he0_eq, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hΦ_TT, hΦ_TF, hz14, map_zero, mul_zero,
          zero_smul, zero_add, smul_smul, smul_smul]
      rw [hy_lin]
      constructor <;>
        simp [wTT, wFT, pairVec4, idx4, mixedPairHodgeBasis] <;> ring
    by_cases hy0 : y 0 ≠ 0
    · have hden : (Φ 0 2 : ℂ) * τ 0 + (Φ 0 0 : ℂ) ≠ 0 := by rwa [← hΦ_e0 0]
      have hmob : τ 3 = ((Φ 1 2 : ℂ) * τ 0 + (Φ 1 0 : ℂ)) /
          ((Φ 0 2 : ℂ) * τ 0 + (Φ 0 0 : ℂ)) := by
        rw [← hΦ_e0 1, ← hΦ_e0 0]; exact eq_div_of_mul_eq hy0 hy_prop.1.symm
      exact hpair 0 3 (by decide) (isIsogenous_of_mobius (hτ 3) hden hmob)
    · push Not at hy0
      have hy2 : y 2 ≠ 0 := by
        intro hy20; apply he0_ne; ext i
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact hy0
        · change y 1 = 0; rw [hy_prop.1, hy0, mul_zero]
        · exact hy20
        · change y 3 = 0; rw [hy_prop.2, hy20, mul_zero]
      have hden : (Φ 2 2 : ℂ) * τ 0 + (Φ 2 0 : ℂ) ≠ 0 := by rwa [← hΦ_e0 2]
      have hmob : τ 3 = ((Φ 3 2 : ℂ) * τ 0 + (Φ 3 0 : ℂ)) /
          ((Φ 2 2 : ℂ) * τ 0 + (Φ 2 0 : ℂ)) := by
        rw [← hΦ_e0 3, ← hΦ_e0 2]; exact eq_div_of_mul_eq hy2 hy_prop.2.symm
      exact hpair 0 3 (by decide) (isIsogenous_of_mobius (hτ 3) hden hmob)
  -- 3. Both `z₁₃ ≠ 0` and `z₁₄ ≠ 0`: diagonalize `A = Ψ * Φ` with eigenvalues `(λ, λ, μ₊, μ₋)`!
  let r13 : ℝ := ‖z₁₃‖
  let r14 : ℝ := ‖z₁₄‖
  have hr13_pos : (0 : ℝ) < r13 := norm_pos_iff.mpr hz13
  have hr14_pos : (0 : ℝ) < r14 := norm_pos_iff.mpr hz14
  have hr13_sq : ((r13 : ℂ) ^ 2) = z₁₃ * starRingEnd ℂ z₁₃ := by
    have h1 := Complex.mul_conj z₁₃
    rw [Complex.normSq_eq_norm_sq] at h1; exact_mod_cast h1.symm
  have hr14_sq : ((r14 : ℂ) ^ 2) = z₁₄ * starRingEnd ℂ z₁₄ := by
    have h1 := Complex.mul_conj z₁₄
    rw [Complex.normSq_eq_norm_sq] at h1; exact_mod_cast h1.symm
  let lam : ℂ := Δ₀₁ * Δ₂₃ * (z₁₂ * starRingEnd ℂ z₁₂)
  let muP : ℂ := Δ₀₁ * Δ₂₃ * ((r13 : ℂ) + (r14 : ℂ)) ^ 2
  let muM : ℂ := Δ₀₁ * Δ₂₃ * ((r13 : ℂ) - (r14 : ℂ)) ^ 2
  have hmu_ne : muP ≠ muM := by
    intro h0
    have hdiff : 4 * Δ₀₁ * Δ₂₃ * (r13 : ℂ) * (r14 : ℂ) = 0 := by
      dsimp only [muP, muM] at h0; linear_combination h0
    have h4 : (4 : ℂ) * Δ₀₁ * Δ₂₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hΔ₀₁_ne) hΔ₂₃_ne
    have hr13C : (r13 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr13_pos.ne'
    have hr14C : (r14 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr14_pos.ne'
    exact mul_ne_zero (mul_ne_zero h4 hr13C) hr14C hdiff
  let vP : Fin 4 → ℂ := (z₁₃ * z₁₄) • vTF + ((r13 : ℂ) * (r14 : ℂ)) • vFT
  let vM : Fin 4 → ℂ := (z₁₃ * z₁₄) • vTF - ((r13 : ℂ) * (r14 : ℂ)) • vFT
  have hA_TT : (A.map (algebraMap ℚ ℂ)).mulVec vTT = lam • vTT := by
    dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_TT, Matrix.mulVec_smul,
      hΨ_TT, smul_smul]; congr 1; dsimp only [lam]; ring
  have hA_FF : (A.map (algebraMap ℚ ℂ)).mulVec vFF = lam • vFF := by
    dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_FF, Matrix.mulVec_smul,
      hΨ_FF, smul_smul]; congr 1; dsimp only [lam]; ring
  have hA_TF : (A.map (algebraMap ℚ ℂ)).mulVec vTF =
      (Δ₀₁ * Δ₂₃ * (z₁₃ * starRingEnd ℂ z₁₃ + z₁₄ * starRingEnd ℂ z₁₄)) • vTF +
      (2 * Δ₀₁ * Δ₂₃ * (starRingEnd ℂ z₁₃ * starRingEnd ℂ z₁₄)) • vFT := by
    dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_TF, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hΨ_TF, hΨ_FT]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hA_FT : (A.map (algebraMap ℚ ℂ)).mulVec vFT =
      (2 * Δ₀₁ * Δ₂₃ * (z₁₃ * z₁₄)) • vTF +
      (Δ₀₁ * Δ₂₃ * (z₁₃ * starRingEnd ℂ z₁₃ + z₁₄ * starRingEnd ℂ z₁₄)) • vFT := by
    dsimp only [A]; rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hΦ_FT, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hΨ_TF, hΨ_FT]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hA_vP : (A.map (algebraMap ℚ ℂ)).mulVec vP = muP • vP := by
    dsimp only [vP]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA_TF, hA_FT]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muP]
    linear_combination (Δ₀₁ * Δ₂₃ * (z₁₃ * z₁₄) * vTF i +
      Δ₀₁ * Δ₂₃ * (r13 : ℂ) * (r14 : ℂ) * vFT i) * (-hr13_sq - hr14_sq) +
      (2 * Δ₀₁ * Δ₂₃ * vFT i) * (z₁₄ * starRingEnd ℂ z₁₄ * (-hr13_sq) +
        (r13 : ℂ) ^ 2 * (-hr14_sq))
  have hA_vM : (A.map (algebraMap ℚ ℂ)).mulVec vM = muM • vM := by
    dsimp only [vM]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA_TF, hA_FT]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muM]
    linear_combination (Δ₀₁ * Δ₂₃ * (z₁₃ * z₁₄) * vTF i -
      Δ₀₁ * Δ₂₃ * (r13 : ℂ) * (r14 : ℂ) * vFT i) * (-hr13_sq - hr14_sq) +
      (2 * Δ₀₁ * Δ₂₃ * vFT i) * (z₁₄ * starRingEnd ℂ z₁₄ * (-hr13_sq) +
        (r13 : ℂ) ^ 2 * (-hr14_sq))
  -- Basis matrix `P` with columns `vTT, vFF, vP, vM`:
  let Q₀ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦
    if j = 0 then vTT i else if j = 1 then vFF i else if j = 2 then vTF i else vFT i
  let C_mat : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, z₁₃ * z₁₄, z₁₃ * z₁₄],
      ![0, 0, (r13 : ℂ) * (r14 : ℂ), -((r13 : ℂ) * (r14 : ℂ))]]
  let P : Matrix (Fin 4) (Fin 4) ℂ := Q₀ * C_mat
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_mul, IsUnit.mul_iff]
    refine ⟨hbasis_mat (τ 0) (τ 1) (hτ 0) (hτ 1), ?_⟩
    let dC : ℂ := 2 * (z₁₃ * z₁₄) * ((r13 : ℂ) * (r14 : ℂ))
    let C_adj : Matrix (Fin 4) (Fin 4) ℂ :=
      ![![dC, 0, 0, 0], ![0, dC, 0, 0],
        ![0, 0, (r13 : ℂ) * (r14 : ℂ), z₁₃ * z₁₄],
        ![0, 0, (r13 : ℂ) * (r14 : ℂ), -(z₁₃ * z₁₄)]]
    have hCC : C_adj * C_mat = dC • 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
        (simp only [C_adj, C_mat, dC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte]; ring)
    have hdC_ne : dC ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hz13 hz14))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr13_pos.ne')
          (Complex.ofReal_ne_zero.mpr hr14_pos.ne'))
    rw [isUnit_iff_ne_zero]; intro hC0
    have hdet : (C_adj * C_mat).det = 0 := by rw [Matrix.det_mul, hC0, mul_zero]
    rw [hCC, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    exact pow_ne_zero 4 hdC_ne hdet
  have hAP : A.map (algebraMap ℚ ℂ) * P = P * Matrix.diagonal ![lam, lam, muP, muM] := by
    have hQ : ∀ i : Fin 4, Q₀ i 0 = vTT i ∧ Q₀ i 1 = vFF i ∧ Q₀ i 2 = vTF i ∧ Q₀ i 3 = vFT i :=
      fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    have hP_col0 : ∀ i : Fin 4, P i 0 = vTT i := fun i ↦ by
      dsimp only [P, Matrix.mul_apply]; rw [Fin.sum_univ_four]
      have h0 : C_mat 0 0 = 1 := rfl; have h1 : C_mat 1 0 = 0 := rfl
      have h2 : C_mat 2 0 = 0 := rfl; have h3 : C_mat 3 0 = 0 := rfl
      rw [(hQ i).1, (hQ i).2.1, (hQ i).2.2.1, (hQ i).2.2.2, h0, h1, h2, h3]; ring
    have hP_col1 : ∀ i : Fin 4, P i 1 = vFF i := fun i ↦ by
      dsimp only [P, Matrix.mul_apply]; rw [Fin.sum_univ_four]
      have h0 : C_mat 0 1 = 0 := rfl; have h1 : C_mat 1 1 = 1 := rfl
      have h2 : C_mat 2 1 = 0 := rfl; have h3 : C_mat 3 1 = 0 := rfl
      rw [(hQ i).1, (hQ i).2.1, (hQ i).2.2.1, (hQ i).2.2.2, h0, h1, h2, h3]; ring
    have hP_col2 : ∀ i : Fin 4, P i 2 = vP i := fun i ↦ by
      dsimp only [P, Matrix.mul_apply]; rw [Fin.sum_univ_four]
      have h0 : C_mat 0 2 = 0 := rfl; have h1 : C_mat 1 2 = 0 := rfl
      have h2 : C_mat 2 2 = z₁₃ * z₁₄ := rfl
      have h3 : C_mat 3 2 = (r13 : ℂ) * (r14 : ℂ) := rfl
      rw [(hQ i).1, (hQ i).2.1, (hQ i).2.2.1, (hQ i).2.2.2, h0, h1, h2, h3]
      dsimp only [vP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hP_col3 : ∀ i : Fin 4, P i 3 = vM i := fun i ↦ by
      dsimp only [P, Matrix.mul_apply]; rw [Fin.sum_univ_four]
      have h0 : C_mat 0 3 = 0 := rfl; have h1 : C_mat 1 3 = 0 := rfl
      have h2 : C_mat 2 3 = z₁₃ * z₁₄ := rfl
      have h3 : C_mat 3 3 = -((r13 : ℂ) * (r14 : ℂ)) := rfl
      rw [(hQ i).1, (hQ i).2.1, (hQ i).2.2.1, (hQ i).2.2.2, h0, h1, h2, h3]
      dsimp only [vM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    ext i j
    have hcol : (A.map (algebraMap ℚ ℂ) * P) i j =
        ((A.map (algebraMap ℚ ℂ)).mulVec (fun l ↦ P l j)) i := rfl
    rw [hcol, Matrix.mul_diagonal]
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj4 with rfl | rfl | rfl | rfl
    · rw [funext hP_col0, hP_col0 i]
      exact (congrFun hA_TT i).trans (mul_comm _ _)
    · rw [funext hP_col1, hP_col1 i]
      exact (congrFun hA_FF i).trans (mul_comm _ _)
    · rw [funext hP_col2, hP_col2 i]
      exact (congrFun hA_vP i).trans (mul_comm _ _)
    · rw [funext hP_col3, hP_col3 i]
      exact (congrFun hA_vM i).trans (mul_comm _ _)
  have htr_A : ((Matrix.trace A : ℚ) : ℂ) = 2 * lam + muP + muM := by
    have hmap : ((Matrix.trace A : ℚ) : ℂ) = Matrix.trace (A.map (algebraMap ℚ ℂ)) := by
      simp [Matrix.trace]
    rw [hmap]
    have hconj : A.map (algebraMap ℚ ℂ) = P * Matrix.diagonal ![lam, lam, muP, muM] * P⁻¹ := by
      rw [← hAP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one]
    rw [hconj, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul,
      Matrix.trace_diagonal, Fin.sum_univ_four]
    simp; ring
  -- Minimal polynomial `m := minpoly ℚ A` is irreducible over `ℚ` and divides `charpoly A`!
  have hA_int : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  let m : Polynomial ℚ := minpoly ℚ A
  have hm_mon : m.Monic := minpoly.monic hA_int
  have hm_aeval : Polynomial.aeval A m = 0 := minpoly.aeval ℚ A
  have hpoly_pres : ∀ (f : Polynomial ℚ),
      ((Polynomial.aeval A f).map (algebraMap ℚ ℂ)).mulVec vTT ∈
        Submodule.span ℂ {vTT} ∧
      ((Polynomial.aeval A f).map (algebraMap ℚ ℂ)).mulVec vFF ∈
        Submodule.span ℂ {vFF} ∧
      ((Polynomial.aeval A f).map (algebraMap ℚ ℂ)).mulVec vTF ∈
        Submodule.span ℂ {vTF, vFT} ∧
      ((Polynomial.aeval A f).map (algebraMap ℚ ℂ)).mulVec vFT ∈
        Submodule.span ℂ {vTF, vFT} := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, matrix_map_add, Matrix.add_mulVec]
      exact ⟨Submodule.add_mem _ hp.1 hq.1, Submodule.add_mem _ hp.2.1 hq.2.1,
        Submodule.add_mem _ hp.2.2.1 hq.2.2.1, Submodule.add_mem _ hp.2.2.2 hq.2.2.2⟩
    | monomial n a =>
      have hpow : ∀ k : ℕ,
          ((A ^ k).map (algebraMap ℚ ℂ)).mulVec vTT ∈ Submodule.span ℂ {vTT} ∧
          ((A ^ k).map (algebraMap ℚ ℂ)).mulVec vFF ∈ Submodule.span ℂ {vFF} ∧
          ((A ^ k).map (algebraMap ℚ ℂ)).mulVec vTF ∈ Submodule.span ℂ {vTF, vFT} ∧
          ((A ^ k).map (algebraMap ℚ ℂ)).mulVec vFT ∈ Submodule.span ℂ {vTF, vFT} := by
        intro k; induction k with
        | zero =>
          simp only [pow_zero, matrix_map_one, Matrix.one_mulVec]
          exact ⟨Submodule.subset_span rfl, Submodule.subset_span rfl,
            Submodule.subset_span (Or.inl rfl), Submodule.subset_span (Or.inr rfl)⟩
        | succ k ih =>
          rcases ih with ⟨ih1, ih2, ih3, ih4⟩
          rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Submodule.mem_span_singleton] at ih1
            rcases ih1 with ⟨c1, hc1⟩
            rw [← hc1, Matrix.mulVec_smul, hA_TT, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · rw [Submodule.mem_span_singleton] at ih2
            rcases ih2 with ⟨c1, hc1⟩
            rw [← hc1, Matrix.mulVec_smul, hA_FF, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · rw [Submodule.mem_span_pair] at ih3
            rcases ih3 with ⟨c1, c2, hc⟩
            rw [← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA_TF, hA_FT]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))))
              (Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))))
          · rw [Submodule.mem_span_pair] at ih4
            rcases ih4 with ⟨c1, c2, hc⟩
            rw [← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA_TF, hA_FT]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))))
              (Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))))
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        matrix_map_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
      exact ⟨Submodule.smul_mem _ _ (hpow n).1, Submodule.smul_mem _ _ (hpow n).2.1,
        Submodule.smul_mem _ _ (hpow n).2.2.1, Submodule.smul_mem _ _ (hpow n).2.2.2⟩
  have hm_irr : Irreducible m := by
    refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
    · have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_mon
        (Polynomial.natDegree_eq_zero_of_isUnit hu)
      rw [hm1, map_one] at hm_aeval
      have := congrFun (congrFun hm_aeval 0) 0; simp at this
    · have hprod : Polynomial.aeval A p * Polynomial.aeval A q = 0 := by
        rw [← map_mul, ← hpq]; exact hm_aeval
      have hp_sim := hker_simple (τ 0) (τ 1) (hτ 0) (hτ 1) (Polynomial.aeval A p)
        (hpoly_pres p).1 (hpoly_pres p).2.1 (hpoly_pres p).2.2.1 (hpoly_pres p).2.2.2
      rcases hp_sim with hker_bot | hker_top
      · left
        have hq0 : Polynomial.aeval A q = 0 := by
          ext i j
          have hm : (Polynomial.aeval A q).mulVec (Pi.single j 1) ∈
              LinearMap.ker (Matrix.mulVecLin (Polynomial.aeval A p)) := by
            change (Polynomial.aeval A p).mulVec ((Polynomial.aeval A q).mulVec (Pi.single j 1)) = 0
            rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]
          rw [hker_bot, Submodule.mem_bot] at hm
          simpa [Matrix.mulVec_single] using congrFun hm i
        have hdvd : m ∣ q := minpoly.dvd ℚ A hq0
        rcases hdvd with ⟨r, hr⟩
        have hm_ne : m ≠ 0 := hm_mon.ne_zero
        have hp_unit : p * r = 1 := mul_left_cancel₀ hm_ne (by
          calc m * (p * r) = p * (m * r) := by ring
            _ = p * q := by rw [← hr]
            _ = m := hpq.symm
            _ = m * 1 := (mul_one m).symm)
        exact isUnit_iff_exists_inv.mpr ⟨r, hp_unit⟩
      · right
        have hp0 : Polynomial.aeval A p = 0 := by
          ext i j
          have hm : Pi.single j (1 : ℚ) ∈
              LinearMap.ker (Matrix.mulVecLin (Polynomial.aeval A p)) := by rw [hker_top]; trivial
          simpa [Matrix.mulVec_single] using congrFun hm i
        have hdvd : m ∣ p := minpoly.dvd ℚ A hp0
        rcases hdvd with ⟨r, hr⟩
        have hm_ne : m ≠ 0 := hm_mon.ne_zero
        have hq_unit : q * r = 1 := mul_left_cancel₀ hm_ne (by
          calc m * (q * r) = (m * r) * q := by ring
            _ = p * q := by rw [← hr]
            _ = m := hpq.symm
            _ = m * 1 := (mul_one m).symm)
        exact isUnit_iff_exists_inv.mpr ⟨r, hq_unit⟩
  -- `m_ℂ` has roots `lam, muP, muM` and divides `(X - C lam)^2 * (X - C muP) * (X - C muM)`:
  let mC : Polynomial ℂ := m.map (algebraMap ℚ ℂ)
  have hmC_mon : mC.Monic := hm_mon.map (algebraMap ℚ ℂ)
  have hdiag_aeval : ∀ f : Polynomial ℚ,
      (Polynomial.aeval A f).map (algebraMap ℚ ℂ) * P =
      P * Matrix.diagonal ![Polynomial.aeval lam f, Polynomial.aeval lam f,
        Polynomial.aeval muP f, Polynomial.aeval muM f] := by
    intro f; induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, matrix_map_add, Matrix.add_mul, hp, hq, ← Matrix.mul_add]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    | monomial n a =>
      have hpow : ∀ k : ℕ, (A.map (algebraMap ℚ ℂ)) ^ k * P =
          P * Matrix.diagonal ![lam ^ k, lam ^ k, muP ^ k, muM ^ k] := by
        intro k; induction k with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]
        | succ k ih =>
          rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAP, Matrix.mul_assoc,
            Matrix.diagonal_mul_diagonal]
          congr 2; ext l; fin_cases l <;> simp [pow_succ']
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        matrix_map_smul, matrix_map_pow, Matrix.smul_mul, hpow n, ← Matrix.mul_smul, eq_ratCast]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have hmC_roots : mC.IsRoot lam ∧ mC.IsRoot muP ∧ mC.IsRoot muM := by
    have h0 := hdiag_aeval m
    rw [hm_aeval, matrix_map_zero, Matrix.zero_mul] at h0
    have h1 := congrArg (P⁻¹ * ·) h0.symm
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul, Matrix.mul_zero] at h1
    have hrl : Polynomial.aeval lam m = 0 := by simpa using congrFun (congrFun h1 0) 0
    have hrp : Polynomial.aeval muP m = 0 := by simpa using congrFun (congrFun h1 2) 2
    have hrm : Polynomial.aeval muM m = 0 := by simpa using congrFun (congrFun h1 3) 3
    refine ⟨?_, ?_, ?_⟩
    · simpa [mC, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hrl
    · simpa [mC, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hrp
    · simpa [mC, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hrm
  have hmC_dvd_char : mC ∣ (Polynomial.X - Polynomial.C lam) ^ 2 *
      (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) := by
    have hdvdQ : m ∣ A.charpoly := minpoly.dvd ℚ A (Matrix.aeval_self_charpoly A)
    have hdvdC : mC ∣ A.charpoly.map (algebraMap ℚ ℂ) := Polynomial.map_dvd _ hdvdQ
    have hchar_eq : A.charpoly.map (algebraMap ℚ ℂ) =
        (Polynomial.X - Polynomial.C lam) ^ 2 *
        (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) := by
      have hmap_char : A.charpoly.map (algebraMap ℚ ℂ) =
          (A.map (algebraMap ℚ ℂ)).charpoly := by
        change (Polynomial.mapRingHom (algebraMap ℚ ℂ)) A.charmatrix.det =
          (A.map (algebraMap ℚ ℂ)).charmatrix.det
        rw [RingHom.map_det]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [hmap_char]
      let PX : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := P.map Polynomial.C
      let PinvX : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := P⁻¹.map Polynomial.C
      have hPPinv : PX * PinvX = 1 := by
        dsimp only [PX, PinvX]; rw [← Matrix.map_mul, Matrix.mul_nonsing_inv P hP_unit,
          matrix_map_one]
      have hconj : (A.map (algebraMap ℚ ℂ)).charmatrix =
          PX * (Matrix.diagonal ![lam, lam, muP, muM]).charmatrix * PinvX := by
        have hA_eq : A.map (algebraMap ℚ ℂ) = P * Matrix.diagonal ![lam, lam, muP, muM] * P⁻¹ := by
          rw [← hAP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one]
        have hcomm : PX * Matrix.scalar (Fin 4) Polynomial.X =
            Matrix.scalar (Fin 4) Polynomial.X * PX := by
          ext i j
          simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
        dsimp only [Matrix.charmatrix]
        rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
        congr 1
        dsimp only [PX, PinvX]
        rw [hA_eq, map_mul, map_mul]; rfl
      dsimp only [Matrix.charpoly]
      rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm PX.det, mul_assoc, ← Matrix.det_mul,
        hPPinv, Matrix.det_one, mul_one]
      have hdiag_cm : (Matrix.diagonal ![lam, lam, muP, muM]).charmatrix =
          Matrix.diagonal ![Polynomial.X - Polynomial.C lam, Polynomial.X - Polynomial.C lam,
            Polynomial.X - Polynomial.C muP, Polynomial.X - Polynomial.C muM] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, Matrix.scalar_apply]
      rw [hdiag_cm, Matrix.det_diagonal, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rwa [← hchar_eq]
  -- Helper: showing `lam = (q : ℂ)` contradicts `hm_irr` + `hdeg ≥ 2`:
  have contra_of_lam_rat : ∀ (q : ℚ), lam = (q : ℂ) → 2 ≤ m.natDegree → False := by
    intro q hq hdeg2
    have hrootQ : m.IsRoot q := by
      have h1 : mC.eval (q : ℂ) = 0 := hq ▸ hmC_roots.1
      have h2 : ((m.eval q : ℚ) : ℂ) = 0 := by
        have hhom : ∀ p : Polynomial ℚ, ((p.eval q : ℚ) : ℂ) =
            (p.map (algebraMap ℚ ℂ)).eval (q : ℂ) := by
          intro p; induction p using Polynomial.induction_on' with
          | add a b ha hb => simp [Polynomial.eval_add, ha, hb]
          | monomial n a => simp [Polynomial.eval_monomial]
        rw [hhom m]; exact h1
      exact Rat.cast_eq_zero.mp h2
    have hdvd : Polynomial.X - Polynomial.C q ∣ m := Polynomial.dvd_iff_isRoot.mpr hrootQ
    rcases hm_irr.dvd_iff.mp hdvd with hu | hass
    · have hd1 : (Polynomial.X - Polynomial.C q).natDegree = 1 := Polynomial.natDegree_X_sub_C q
      have hd0 : (Polynomial.X - Polynomial.C q).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hle := Polynomial.natDegree_le_of_dvd hass.dvd (Polynomial.X_sub_C_ne_zero q)
      rw [Polynomial.natDegree_X_sub_C] at hle; omega
  have hsqfree : ∀ r : ℂ, ¬ (Polynomial.X - Polynomial.C r) ^ 2 ∣ mC :=
    irreducible_monic_rat_map_squarefree hm_irr hm_mon
  -- Now compare `tr(A) = 2 lam + muP + muM` with coefficients of `mC`:
  by_cases hlp : lam = muP ∨ lam = muM
  · -- Subcase 1: `lam = muP` or `lam = muM`; let `mu` be the distinct eigenvalue!
    obtain ⟨mu, hmu_ne_lam, hmu_root, hchar_red⟩ :
        ∃ mu : ℂ, mu ≠ lam ∧ mC.IsRoot mu ∧
          (Polynomial.X - Polynomial.C lam) ^ 2 *
          (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) =
          (Polynomial.X - Polynomial.C lam) ^ 3 * (Polynomial.X - Polynomial.C mu) ∧
          2 * lam + muP + muM = 3 * lam + mu := by
      rcases hlp with h1 | h1
      · exact ⟨muM, h1 ▸ hmu_ne.symm, hmC_roots.2.2, by rw [h1]; ring, by rw [h1]; ring⟩
      · exact ⟨muP, h1 ▸ hmu_ne, hmC_roots.2.1, by rw [h1]; ring, by rw [h1]; ring⟩
    obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hmC_roots.1
    have hq1_root : q1.IsRoot mu := by
      have h1 : mC.eval mu = 0 := hmu_root
      rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hmu_ne_lam)
    obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
    have hmC_fac :
        mC = (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) * h := by
      rw [hq1, hh]; ring
    have hprod_mon : ((Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu)).Monic :=
      (Polynomial.monic_X_sub_C lam).mul (Polynomial.monic_X_sub_C mu)
    have hh_mon : h.Monic := by
      change h.leadingCoeff = 1
      have h1 := hmC_mon.leadingCoeff
      rw [hmC_fac, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at h1
      exact h1
    have hh_dvd : h ∣ (Polynomial.X - Polynomial.C lam) ^ 2 := by
      rw [hmC_fac, hchar_red.1] at hmC_dvd_char
      rcases hmC_dvd_char with ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ hprod_mon.ne_zero ?_⟩
      linear_combination hk
    have hh_ndvd : ¬ (Polynomial.X - Polynomial.C lam) ∣ h := fun hd ↦ by
      rcases hd with ⟨r, hr⟩
      exact hsqfree lam ⟨(Polynomial.X - Polynomial.C mu) * r, by rw [hmC_fac, hr]; ring⟩
    have hh1 : h = 1 := eq_one_of_monic_dvd_X_sub_C_pow hh_mon hh_dvd hh_ndvd
    have hmC_eq : mC = (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) := by
      rw [hmC_fac, hh1, mul_one]
    have hcoeff1 : (m.coeff 1 : ℂ) = -(lam + mu) := by
      have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hmC_eq
      have hL : mC.coeff 1 = (m.coeff 1 : ℂ) := by simp [mC]
      rw [hL] at h1
      have hR : ((Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu)).coeff 1 =
          -(lam + mu) := by
        rw [show (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) =
          Polynomial.X ^ 2 + Polynomial.C (-(lam + mu)) * Polynomial.X +
            Polynomial.C (lam * mu) by simp [sub_eq_add_neg]; ring]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [hR] at h1; exact h1
    have hlam_rat : lam = (((Matrix.trace A + m.coeff 1) / 2 : ℚ) : ℂ) := by
      push_cast; rw [htr_A, hchar_red.2, hcoeff1]; ring
    have hdeg2 : m.natDegree = 2 := by
      have h1 : mC.natDegree = 2 := by
        rw [hmC_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_X_sub_C]
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    exact contra_of_lam_rat ((Matrix.trace A + m.coeff 1) / 2) hlam_rat (by omega)
  · -- Subcase 2: `lam, muP, muM` pairwise distinct!
    push Not at hlp
    obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hmC_roots.1
    have hq1_root : q1.IsRoot muP := by
      have h1 : mC.eval muP = 0 := hmC_roots.2.1
      rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hlp.1.symm)
    obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
    have hq2_root : q2.IsRoot muM := by
      have h1 : mC.eval muM = 0 := hmC_roots.2.2
      rw [hq1, hq2, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
        (sub_ne_zero.mpr hlp.2.symm))).resolve_left (sub_ne_zero.mpr hmu_ne.symm)
    obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_root
    have hmC_fac : mC = (Polynomial.X - Polynomial.C lam) *
        (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) * h := by
      rw [hq1, hq2, hh]; ring
    have hprod_mon : ((Polynomial.X - Polynomial.C lam) *
        (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM)).Monic :=
      ((Polynomial.monic_X_sub_C lam).mul (Polynomial.monic_X_sub_C muP)).mul
        (Polynomial.monic_X_sub_C muM)
    have hh_mon : h.Monic := by
      change h.leadingCoeff = 1
      have h1 := hmC_mon.leadingCoeff
      rw [hmC_fac, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at h1
      exact h1
    have hh_dvd : h ∣ (Polynomial.X - Polynomial.C lam) ^ 1 := by
      rw [hmC_fac] at hmC_dvd_char
      rcases hmC_dvd_char with ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ hprod_mon.ne_zero ?_⟩
      simp only [pow_one]
      linear_combination hk
    have hh_ndvd : ¬ (Polynomial.X - Polynomial.C lam) ∣ h := fun hd ↦ by
      rcases hd with ⟨r, hr⟩
      exact hsqfree lam ⟨(Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) * r,
        by rw [hmC_fac, hr]; ring⟩
    have hh1 : h = 1 := eq_one_of_monic_dvd_X_sub_C_pow hh_mon hh_dvd hh_ndvd
    have hmC_eq : mC = (Polynomial.X - Polynomial.C lam) *
        (Polynomial.X - Polynomial.C muP) * (Polynomial.X - Polynomial.C muM) := by
      rw [hmC_fac, hh1, mul_one]
    have hcoeff2 : (m.coeff 2 : ℂ) = -(lam + muP + muM) := by
      have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) hmC_eq
      have hL : mC.coeff 2 = (m.coeff 2 : ℂ) := by simp [mC]
      rw [hL] at h1
      have hR : ((Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C muP) *
          (Polynomial.X - Polynomial.C muM)).coeff 2 = -(lam + muP + muM) := by
        rw [show (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C muP) *
            (Polynomial.X - Polynomial.C muM) =
            Polynomial.X ^ 3 + Polynomial.C (-(lam + muP + muM)) * Polynomial.X ^ 2 +
            Polynomial.C (lam * muP + lam * muM + muP * muM) * Polynomial.X +
            Polynomial.C (-(lam * muP * muM)) by simp [sub_eq_add_neg]; ring]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [hR] at h1; exact h1
    have hlam_rat : lam = ((Matrix.trace A + m.coeff 2 : ℚ) : ℂ) := by
      push_cast; rw [htr_A, hcoeff2]; ring
    have hdeg3 : m.natDegree = 3 := by
      have h1 : mC.natDegree = 3 := by
        rw [hmC_eq, Polynomial.natDegree_mul
            (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
            (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    exact contra_of_lam_rat (Matrix.trace A + m.coeff 2) hlam_rat (by omega)

/-- **MAIN ALGEBRAIC THEOREM (`weightOne_dimTwo_fourGeneral_hodge_eq_pairings`)**:
for **ANY 4** weight-1, dimension-2 pure `ℚ`-Hodge structures `τ : Fin 4 → ℂ` (`∀ k, τ k ≠ τ̄ k` —
CM or non-CM, across all 5 isogeny partitions `(4), (3,1), (2,2), (2,1,1), (1,1,1,1)`!):
`Hdg²(V₀ ⊗ V₁ ⊗ V₂ ⊗ V₃) = P₁₂ ⊔ P₁₃ ⊔ P₁₄`! -/
theorem weightOne_dimTwo_fourGeneral_hodge_eq_pairings (τ : Fin 4 → ℂ)
    (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k)) :
    mixedHodgeClasses τ = mixedPairingSpan τ := by
  apply le_antisymm _ (mixedPairingSpan_le_mixedHodgeClasses τ)
  -- Helper: replace two or three isogenous slots with the representative period!
  have hrep1 : ∀ (k : Fin 4) (τ₀ : ℂ), τ₀ ≠ starRingEnd ℂ τ₀ → IsIsogenous τ₀ (τ k) →
      mixedHodgeClasses (Function.update τ k τ₀) ≤ mixedPairingSpan (Function.update τ k τ₀) →
      mixedHodgeClasses τ ≤ mixedPairingSpan τ :=
    fun k τ₀ hτ₀ hiso hupd ↦ mixedHodge_eq_pairings_of_isogenous_slot hτ k hτ₀ hiso hupd
  -- Helper: given a permutation `σ`, prove for `τ ∘ σ`:
  have hperm_norm : ∀ (σ : Equiv.Perm (Fin 4)),
      let τ' := τ ∘ σ
      (IsIsogenous (τ' 0) (τ' 1) ∧ IsIsogenous (τ' 0) (τ' 2) ∧ IsIsogenous (τ' 0) (τ' 3)) ∨
      (IsIsogenous (τ' 0) (τ' 1) ∧ IsIsogenous (τ' 0) (τ' 2) ∧ ¬ IsIsogenous (τ' 0) (τ' 3)) ∨
      (IsIsogenous (τ' 0) (τ' 1) ∧ IsIsogenous (τ' 2) (τ' 3) ∧ ¬ IsIsogenous (τ' 0) (τ' 2)) ∨
      (IsIsogenous (τ' 0) (τ' 1) ∧ ¬ IsIsogenous (τ' 0) (τ' 2) ∧
        ¬ IsIsogenous (τ' 0) (τ' 3) ∧ ¬ IsIsogenous (τ' 2) (τ' 3)) ∨
      (∀ i j : Fin 4, i ≠ j → ¬ IsIsogenous (τ' i) (τ' j)) →
      mixedHodgeClasses τ ≤ mixedPairingSpan τ := by
    intro σ τ' hcase
    refine mixedHodge_eq_pairings_of_perm σ ?_
    have hτ' : ∀ k : Fin 4, τ' k ≠ starRingEnd ℂ (τ' k) := fun k ↦ hτ (σ k)
    rcases hcase with ⟨h01, h02, h03⟩ | ⟨h01, h02, h03⟩ | ⟨h01, h23, h02⟩ |
      ⟨h01, h02, h03, h23⟩ | hall
    · -- Partition `(4)`:
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ' 1 (hτ' 0) h01 ?_
      have hτ1 : ∀ k : Fin 4, Function.update τ' 1 (τ' 0) k ≠
          starRingEnd ℂ (Function.update τ' 1 (τ' 0) k) := by
        intro k; by_cases hk : k = 1 <;> simp [hk, hτ']
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ1 2 (hτ' 0) (by simpa [τ'] using h02) ?_
      have hτ2 : ∀ k : Fin 4, Function.update (Function.update τ' 1 (τ' 0)) 2 (τ' 0) k ≠
          starRingEnd ℂ (Function.update (Function.update τ' 1 (τ' 0)) 2 (τ' 0) k) := by
        intro k; by_cases hk2 : k = 2 <;> by_cases hk1 : k = 1 <;> simp [hk1, hk2, hτ']
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ2 3 (hτ' 0) (by simpa [τ'] using h03) ?_
      have heq : Function.update (Function.update (Function.update τ' 1 (τ' 0)) 2 (τ' 0)) 3 (τ' 0) =
          fun _ ↦ τ' 0 := by ext k; fin_cases k <;> simp
      rw [heq]; exact mixedHodgeClasses_four_same (τ' 0) (hτ' 0)
    · -- Partition `(3, 1)`:
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ' 1 (hτ' 0) h01 ?_
      have hτ1 : ∀ k : Fin 4, Function.update τ' 1 (τ' 0) k ≠
          starRingEnd ℂ (Function.update τ' 1 (τ' 0) k) := by
        intro k; by_cases hk : k = 1 <;> simp [hk, hτ']
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ1 2 (hτ' 0) (by simpa [τ'] using h02) ?_
      have heq : Function.update (Function.update τ' 1 (τ' 0)) 2 (τ' 0) =
          ![τ' 0, τ' 0, τ' 0, τ' 3] := by ext k; fin_cases k <;> simp
      rw [heq, symThree_tensor_weightOne_hodge_eq_bot (hτ' 0) (hτ' 3) h03]; exact bot_le
    · -- Partition `(2, 2)`:
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ' 1 (hτ' 0) h01 ?_
      have hτ1 : ∀ k : Fin 4, Function.update τ' 1 (τ' 0) k ≠
          starRingEnd ℂ (Function.update τ' 1 (τ' 0) k) := by
        intro k; by_cases hk : k = 1 <;> simp [hk, hτ']
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ1 3 (hτ' 2) (by simpa [τ'] using h23) ?_
      have heq : Function.update (Function.update τ' 1 (τ' 0)) 3 (τ' 2) =
          ![τ' 0, τ' 0, τ' 2, τ' 2] := by ext k; fin_cases k <;> simp
      rw [heq]; exact symTwo_iso_implies_weightOne_iso (hτ' 0) (hτ' 2) h02
    · -- Partition `(2, 1, 1)`:
      refine mixedHodge_eq_pairings_of_isogenous_slot hτ' 1 (hτ' 0) h01 ?_
      have heq : Function.update τ' 1 (τ' 0) = ![τ' 0, τ' 0, τ' 2, τ' 3] := by
        ext k; fin_cases k <;> simp
      rw [heq, mixedHodgeClasses_two_one_one (hτ' 0) (hτ' 2) (hτ' 3) h23]; exact bot_le
    · -- Partition `(1, 1, 1, 1)`:
      rw [weightOne_tensor_iso_implies_pair_iso hτ' hall]; exact bot_le
  -- Exhaustive case split on whether ANY pair `i ≠ j` is isogenous:
  by_cases hex : ∃ i j : Fin 4, i ≠ j ∧ IsIsogenous (τ i) (τ j)
  · rcases hex with ⟨i, j, hij, hiso_ij⟩
    -- Construct `σ` with `σ 0 = i` and `σ 1 = j`:
    have hex_perm' : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let j' := σ₁.symm j
      have hj'0 : j' ≠ 0 := fun h0 ↦ hij (by
        have := congrArg σ₁ h0; simpa [j', σ₁] using this.symm)
      refine ⟨(Equiv.swap 1 j').trans σ₁, ?_, ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj'0.symm, σ₁]
      · simp [j']
    rcases hex_perm' with ⟨σ, hσ0, hσ1⟩
    let τ' := τ ∘ σ
    have h01 : IsIsogenous (τ' 0) (τ' 1) := by simpa [τ', hσ0, hσ1] using hiso_ij
    by_cases h02 : IsIsogenous (τ' 0) (τ' 2)
    · by_cases h03 : IsIsogenous (τ' 0) (τ' 3)
      · exact hperm_norm σ (Or.inl ⟨h01, h02, h03⟩)
      · exact hperm_norm σ (Or.inr (Or.inl ⟨h01, h02, h03⟩))
    · by_cases h03 : IsIsogenous (τ' 0) (τ' 3)
      · -- Swap slots 2 and 3 so `(0, 1, 2)` are isogenous and `3` is not!
        let σ' := (Equiv.swap (2 : Fin 4) 3).trans σ
        have hs0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
        have hs1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
        have hs2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
        have hs3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
        have h01' : IsIsogenous ((τ ∘ σ') 0) ((τ ∘ σ') 1) := by
          change IsIsogenous (τ (σ (Equiv.swap (2 : Fin 4) 3 0)))
            (τ (σ (Equiv.swap (2 : Fin 4) 3 1)))
          rw [hs0, hs1]; exact h01
        have h03' : IsIsogenous ((τ ∘ σ') 0) ((τ ∘ σ') 2) := by
          change IsIsogenous (τ (σ (Equiv.swap (2 : Fin 4) 3 0)))
            (τ (σ (Equiv.swap (2 : Fin 4) 3 2)))
          rw [hs0, hs2]; exact h03
        have h02' : ¬ IsIsogenous ((τ ∘ σ') 0) ((τ ∘ σ') 3) := by
          change ¬ IsIsogenous (τ (σ (Equiv.swap (2 : Fin 4) 3 0)))
            (τ (σ (Equiv.swap (2 : Fin 4) 3 3)))
          rw [hs0, hs3]; exact h02
        exact hperm_norm σ' (Or.inr (Or.inl ⟨h01', h03', h02'⟩))
      · by_cases h23 : IsIsogenous (τ' 2) (τ' 3)
        · exact hperm_norm σ (Or.inr (Or.inr (Or.inl ⟨h01, h23, h02⟩)))
        · exact hperm_norm σ (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, h03, h23⟩))))
  · push Not at hex
    exact hperm_norm (Equiv.refl (Fin 4)) (Or.inr (Or.inr (Or.inr (Or.inr hex))))

end MixedFourEllipticAlgebra

-- === SECTION 2: Geometric Mixed Elliptic 4-Fold `(E₁ × E₂) × (E₃ × E₄)` ===

section MixedEllipticFourfoldGeometry

/-- Helper: coordinate-swap morphism `(E₀ × E₁) × (E₂ × E₃) ⟶ (E₀ × E₂) × (E₁ × E₃)` for 4
elliptic curves (`mixedFourfoldSwap23`). -/
private def mixedFourfoldSwap23 {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3) ⟶
    fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec2) (fiberProdToSpecC toSpec1 toSpec3) :=
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let p₁ := fiberProdFst s01 s23 ≫ fiberProdFst toSpec0 toSpec1
  let p₂ := fiberProdFst s01 s23 ≫ fiberProdSnd toSpec0 toSpec1
  let p₃ := fiberProdSnd s01 s23 ≫ fiberProdFst toSpec2 toSpec3
  let p₄ := fiberProdSnd s01 s23 ≫ fiberProdSnd toSpec2 toSpec3
  let h1 : p₁ ≫ toSpec0 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₁, s01, s23]; rw [Category.assoc, fiberProdFst_comm]
  let h2 : p₂ ≫ toSpec1 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₂, s01, s23]; rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  let h3 : p₃ ≫ toSpec2 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₃, s01, s23]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  let h4 : p₄ ≫ toSpec3 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₄, s01, s23]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  let L := pullback.lift p₁ p₃ (h1.trans h3.symm)
  let R := pullback.lift p₂ p₄ (h2.trans h4.symm)
  have hL : L ≫ fiberProdToSpecC toSpec0 toSpec2 = fiberProdToSpecC s01 s23 := by
    dsimp only [L, fiberProdToSpecC]; rw [pullback.lift_fst_assoc]; exact h1
  have hR : R ≫ fiberProdToSpecC toSpec1 toSpec3 = fiberProdToSpecC s01 s23 := by
    dsimp only [R, fiberProdToSpecC]; rw [pullback.lift_fst_assoc]; exact h2
  pullback.lift L R (hL.trans hR.symm)

private lemma mixedFourfoldSwap23_comm {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3 ≫
      fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2) (fiberProdToSpecC toSpec1 toSpec3) =
      fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3) := by
  dsimp only [mixedFourfoldSwap23, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, fiberProdFst_comm]

private lemma mixedFourfoldSwap23_comp_inv {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3 ≫
      mixedFourfoldSwap23 toSpec0 toSpec2 toSpec1 toSpec3 = 𝟙 _ := by
  dsimp only [mixedFourfoldSwap23, fiberProdSpecComplex, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]

/-- Helper: pullback of the 4-fold exterior product under `mixedFourfoldSwap23`:
`swap23^*((x₀ ⊠ x₂) ⊠ (x₁ ⊠ x₃)) = (-1)^{k₂ k₁} ((x₀ ⊠ x₁) ⊠ (x₂ ⊠ x₃))`. -/
private lemma mixedFourfoldSwap23_pullback_quadExt {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (k₀ k₁ k₂ k₃ : ℕ)
    (x₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) k₀)
    (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) k₁)
    (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) k₂)
    (x₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) k₃) :
    cohomCast (by omega : (k₀ + k₂) + (k₁ + k₃) = (k₀ + k₁) + (k₂ + k₃))
      (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
          (fiberProdToSpecC toSpec1 toSpec3))
        (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3)
        (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3)
        ((k₀ + k₂) + (k₁ + k₃))
        (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec2)
          (toSpecY := fiberProdToSpecC toSpec1 toSpec3) (k₀ + k₂) (k₁ + k₃)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec2) k₀ k₂ x₀ x₂)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec1) (toSpecY := toSpec3) k₁ k₃ x₁ x₃))) =
      ((-1 : ℚ) ^ (k₂ * k₁)) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) (k₀ + k₁) (k₂ + k₃)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) k₀ k₁ x₀ x₁)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec2) (toSpecY := toSpec3) k₂ k₃ x₂ x₃) := by
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let s02 := fiberProdToSpecC toSpec0 toSpec2
  let s13 := fiberProdToSpecC toSpec1 toSpec3
  let sL := fiberProdToSpecC s01 s23
  let sR := fiberProdToSpecC s02 s13
  let sw := mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3
  have hsw := mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3
  let π₁L := fiberProdFst s01 s23; let π₂L := fiberProdSnd s01 s23
  let π₁R := fiberProdFst s02 s13; let π₂R := fiberProdSnd s02 s13
  let p₁L := π₁L ≫ fiberProdFst toSpec0 toSpec1
  let p₂L := π₁L ≫ fiberProdSnd toSpec0 toSpec1
  let p₃L := π₂L ≫ fiberProdFst toSpec2 toSpec3
  let p₄L := π₂L ≫ fiberProdSnd toSpec2 toSpec3
  let p₁R := π₁R ≫ fiberProdFst toSpec0 toSpec2
  let p₂R := π₁R ≫ fiberProdSnd toSpec0 toSpec2
  let p₃R := π₂R ≫ fiberProdFst toSpec1 toSpec3
  let p₄R := π₂R ≫ fiberProdSnd toSpec1 toSpec3
  have hp₁L : p₁L ≫ toSpec0 = sL := by
    dsimp only [p₁L, π₁L, s01, sL]; rw [Category.assoc, fiberProdFst_comm]
  have hp₂L : p₂L ≫ toSpec1 = sL := by
    dsimp only [p₂L, π₁L, s01, sL]; rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  have hp₃L : p₃L ≫ toSpec2 = sL := by
    dsimp only [p₃L, π₂L, s23, sL]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  have hp₄L : p₄L ≫ toSpec3 = sL := by
    dsimp only [p₄L, π₂L, s23, sL]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  have hp₁R : p₁R ≫ toSpec0 = sR := by
    dsimp only [p₁R, π₁R, s02, sR]; rw [Category.assoc, fiberProdFst_comm]
  have hp₂R : p₂R ≫ toSpec2 = sR := by
    dsimp only [p₂R, π₁R, s02, sR]; rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  have hp₃R : p₃R ≫ toSpec1 = sR := by
    dsimp only [p₃R, π₂R, s13, sR]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  have hp₄R : p₄R ≫ toSpec3 = sR := by
    dsimp only [p₄R, π₂R, s13, sR]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  have hsw1 : sw ≫ p₁R = p₁L := by
    dsimp only [sw, mixedFourfoldSwap23, p₁R, p₁L, π₁R, π₁L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hsw2 : sw ≫ p₂R = p₃L := by
    dsimp only [sw, mixedFourfoldSwap23, p₂R, p₃L, π₁R, π₂L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hsw3 : sw ≫ p₃R = p₂L := by
    dsimp only [sw, mixedFourfoldSwap23, p₃R, p₂L, π₂R, π₁L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hsw4 : sw ≫ p₄R = p₄L := by
    dsimp only [sw, mixedFourfoldSwap23, p₄R, p₄L, π₂R, π₂L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hR_exp :
      smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := s02) (toSpecY := s13) (k₀ + k₂) (k₁ + k₃)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec2) k₀ k₂ x₀ x₂)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec1) (toSpecY := toSpec3) k₁ k₃ x₁ x₃) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints sR)) (k₀ + k₂) (k₁ + k₃)
        (rationalSingularCupProduct _ k₀ k₂
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₁R hp₁R k₀ x₀)
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₂R hp₂R k₂ x₂))
        (rationalSingularCupProduct _ k₁ k₃
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₃R hp₃R k₁ x₁)
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₄R hp₄R k₃ x₃)) := by
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
      smoothProjective_externalProd_apply,
      smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
        π₁R (fiberProdFst_comm _ _) k₀ k₂,
      smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
        π₂R (fiberProdSnd_comm _ _) k₁ k₃,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₁R _ (fiberProdFst toSpec0 toSpec2) _ hp₁R,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₁R _ (fiberProdSnd toSpec0 toSpec2) _ hp₂R,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₂R _ (fiberProdFst toSpec1 toSpec3) _ hp₃R,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₂R _ (fiberProdSnd toSpec1 toSpec3) _ hp₄R]
  have hL_exp :
      smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := s01) (toSpecY := s23) (k₀ + k₁) (k₂ + k₃)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) k₀ k₁ x₀ x₁)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec2) (toSpecY := toSpec3) k₂ k₃ x₂ x₃) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints sL)) (k₀ + k₁) (k₂ + k₃)
        (rationalSingularCupProduct _ k₀ k₁
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₁L hp₁L k₀ x₀)
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₂L hp₂L k₁ x₁))
        (rationalSingularCupProduct _ k₂ k₃
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₃L hp₃L k₂ x₂)
          (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₄L hp₄L k₃ x₃)) := by
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
      smoothProjective_externalProd_apply,
      smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
        π₁L (fiberProdFst_comm _ _) k₀ k₁,
      smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
        π₂L (fiberProdSnd_comm _ _) k₂ k₃,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₁L _ (fiberProdFst toSpec0 toSpec1) _ hp₁L,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₁L _ (fiberProdSnd toSpec0 toSpec1) _ hp₂L,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₂L _ (fiberProdFst toSpec2 toSpec3) _ hp₃L,
      ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
        π₂L _ (fiberProdSnd toSpec2 toSpec3) _ hp₄L]
  change cohomCast _ (smoothProjective_pullback _ _ _ _) = _
  rw [hR_exp, hL_exp]
  rw [smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      sw hsw (k₀ + k₂) (k₁ + k₃),
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      sw hsw k₀ k₂,
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      sw hsw k₁ k₃,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₁R hp₁R (by rw [Category.assoc, hp₁R, hsw]),
    smoothProjective_pullback_congr hsw1 _ hp₁L k₀,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₂R hp₂R (by rw [Category.assoc, hp₂R, hsw]),
    smoothProjective_pullback_congr hsw2 _ hp₃L k₂,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₃R hp₃R (by rw [Category.assoc, hp₃R, hsw]),
    smoothProjective_pullback_congr hsw3 _ hp₂L k₁,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₄R hp₄R (by rw [Category.assoc, hp₄R, hsw]),
    smoothProjective_pullback_congr hsw4 _ hp₄L k₃]
  let y₀ := smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₁L hp₁L k₀ x₀
  let y₁ := smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₂L hp₂L k₁ x₁
  let y₂ := smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₃L hp₃L k₂ x₂
  let y₃ := smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₄L hp₄L k₃ x₃
  let cup := rationalSingularCupProduct (TopCat.of (ComplexPoints sL))
  have hA1 := smoothProjective_cup_assoc (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
    y₀ y₂ (cup k₁ k₃ y₁ y₃)
  have hA2 := smoothProjective_cup_assoc (d := (1 + 1) + (1 + 1)) (toSpecC := sL) y₂ y₁ y₃
  have hC := smoothProjective_cup_comm (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
    (p := k₁) (q := k₂) y₁ y₂
  have hA3 := smoothProjective_cup_assoc (d := (1 + 1) + (1 + 1)) (toSpecC := sL) y₁ y₂ y₃
  have hA4 := smoothProjective_cup_assoc (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
    y₀ y₁ (cup k₂ k₃ y₂ y₃)
  have hmid : cohomCast (by omega : k₂ + (k₁ + k₃) = k₁ + (k₂ + k₃))
      (cup k₂ (k₁ + k₃) y₂ (cup k₁ k₃ y₁ y₃)) =
      ((-1 : ℚ) ^ (k₂ * k₁)) • cup k₁ (k₂ + k₃) y₁ (cup k₂ k₃ y₂ y₃) := by
    have h1 := congrArg (cohomCast (by omega : k₂ + (k₁ + k₃) = (k₁ + k₂) + k₃)) hA2.symm
    rw [cohomCast_comp] at h1
    have hstep1 : cohomCast (by omega : (k₂ + k₁) + k₃ = (k₁ + k₂) + k₃)
        (cup (k₂ + k₁) k₃ (cup k₂ k₁ y₂ y₁) y₃) =
        ((-1 : ℚ) ^ (k₂ * k₁)) • cup (k₁ + k₂) k₃ (cup k₁ k₂ y₁ y₂) y₃ := by
      have haux : ∀ {m : ℕ} (hm : k₂ + k₁ = m) (h1' : (k₂ + k₁) + k₃ = m + k₃)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) (k₂ + k₁)),
          cohomCast h1' (cup (k₂ + k₁) k₃ z y₃) = cup m k₃ (cohomCast hm z) y₃ := by
        rintro _ rfl _ z; rfl
      rw [haux (by omega : k₂ + k₁ = k₁ + k₂) _]
      dsimp only [cup]; rw [hC, mul_comm k₁ k₂, map_smul, LinearMap.smul_apply]
    have h2 := congrArg (cohomCast (by omega : (k₁ + k₂) + k₃ = k₁ + (k₂ + k₃))) (h1.trans hstep1)
    rw [cohomCast_comp, map_smul, hA3] at h2
    exact h2
  have hL : cohomCast (by omega : (k₀ + k₂) + (k₁ + k₃) = k₀ + (k₁ + (k₂ + k₃)))
      (cup (k₀ + k₂) (k₁ + k₃) (cup k₀ k₂ y₀ y₂) (cup k₁ k₃ y₁ y₃)) =
      ((-1 : ℚ) ^ (k₂ * k₁)) • cup k₀ (k₁ + (k₂ + k₃)) y₀
        (cup k₁ (k₂ + k₃) y₁ (cup k₂ k₃ y₂ y₃)) := by
    have h1 := congrArg (cohomCast (by omega : k₀ + (k₂ + (k₁ + k₃)) = k₀ + (k₁ + (k₂ + k₃)))) hA1
    rw [cohomCast_comp] at h1
    refine h1.trans ?_
    have haux : ∀ {m : ℕ} (hm : k₂ + (k₁ + k₃) = m) (h1' : k₀ + (k₂ + (k₁ + k₃)) = k₀ + m)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) (k₂ + (k₁ + k₃))),
        cohomCast h1' (cup k₀ (k₂ + (k₁ + k₃)) y₀ z) = cup k₀ m y₀ (cohomCast hm z) := by
      rintro _ rfl _ z; rfl
    rw [haux (by omega : k₂ + (k₁ + k₃) = k₁ + (k₂ + k₃)) _, hmid, map_smul]
  have hfin := congrArg (cohomCast (by omega : k₀ + (k₁ + (k₂ + k₃)) = (k₀ + k₁) + (k₂ + k₃))) hL
  rw [cohomCast_comp, map_smul] at hfin
  refine hfin.trans ?_
  congr 1
  have h4 := congrArg (cohomCast (by omega : k₀ + (k₁ + (k₂ + k₃)) = (k₀ + k₁) + (k₂ + k₃)))
    hA4.symm
  rw [cohomCast_comp] at h4; exact h4

/-- Helper: the top-degree trace is preserved under `mixedFourfoldSwap23`
(`traceTop (sw^* β) = traceTop β`). -/
private lemma mixedFourfoldSwap23_traceTop_pullback {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
        (fiberProdToSpecC toSpec1 toSpec3)))) (2 * ((1 + 1) + (1 + 1)))) :
    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
            (fiberProdToSpecC toSpec1 toSpec3))
          (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3)
          (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3)
          (2 * ((1 + 1) + (1 + 1))) β) =
      smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
          (fiberProdToSpecC toSpec1 toSpec3)) β := by
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let s02 := fiberProdToSpecC toSpec0 toSpec2
  let s13 := fiberProdToSpecC toSpec1 toSpec3
  let sL := fiberProdToSpecC s01 s23
  let sR := fiberProdToSpecC s02 s13
  let sw := mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3
  have hsw := mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3
  rw [kunneth_decomp_sum (d₁ := 1 + 1) (d₂ := 1 + 1) s02 s13 8 β, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := 1 + 1) (d₂ := 1 + 1)
    (toSpecX := s02) (toSpecY := s13) 8).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul u v =>
    by_cases ha4 : a.val = 4
    · have hu_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpec0 toSpec2 a.val u
      have hv_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpec1 toSpec3 (8 - a.val) v
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply, hu_sum, hv_sum]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec2) a.val).symm u b = s₁
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec1) (toSpecY := toSpec3) (8 - a.val)).symm v c = s₂
      induction s₁ using TensorProduct.inductionOn with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply]; rw [hp₁, hp₂]
      | tmul x₀ x₂ =>
        induction s₂ using TensorProduct.inductionOn with
        | add q₁ q₂ hq₁ hq₂ => simp only [map_add]; rw [hq₁, hq₂]
        | tmul x₁ x₃ =>
          by_cases hb2 : b.val = 2
          · by_cases hc2 : c.val = 2
            · have hx_cast : ∀ {m₀ m₂ m₁ m₃ : ℕ}
                  (h0 : m₀ = 2) (h2 : m₂ = 2) (h1 : m₁ = 2) (h3 : m₃ = 2)
                  (hsum : (m₀ + m₂) + (m₁ + m₃) = 8)
                  (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) m₀)
                  (y₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) m₂)
                  (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) m₁)
                  (y₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) m₃),
                  smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
                      (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
                        (toSpecX := sL) (toSpecY := sR) sw hsw 8
                        (cohomCast hsum (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                          (toSpecX := s02) (toSpecY := s13) (m₀ + m₂) (m₁ + m₃)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpec0) (toSpecY := toSpec2) m₀ m₂ y₀ y₂)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpec1) (toSpecY := toSpec3) m₁ m₃ y₁ y₃)))) =
                    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1)) (toSpecC := sR)
                      (cohomCast hsum (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                        (toSpecX := s02) (toSpecY := s13) (m₀ + m₂) (m₁ + m₃)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpec0) (toSpecY := toSpec2) m₀ m₂ y₀ y₂)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpec1) (toSpecY := toSpec3) m₁ m₃ y₁ y₃))) := by
                rintro _ _ _ _ rfl rfl rfl rfl _ y₀ y₂ y₁ y₃
                have hq := mixedFourfoldSwap23_pullback_quadExt toSpec0 toSpec1 toSpec2 toSpec3
                  2 2 2 2 y₀ y₁ y₂ y₃
                have hsign : ((-1 : ℚ) ^ (2 * 2)) = 1 := by norm_num
                rw [hsign, one_smul] at hq
                have hcid : ∀ (z : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) 8),
                    cohomCast (rfl : (2 + 2) + (2 + 2) = (2 + 2) + (2 + 2)) z = z := fun _ ↦ rfl
                have hcidR : ∀ (h8 : (2 + 2) + (2 + 2) = 8)
                    (z : RationalSingularCohomology (TopCat.of (ComplexPoints sR))
                      ((2 + 2) + (2 + 2))), cohomCast h8 z = z := fun _ _ ↦ rfl
                rw [hcid] at hq; rw [hcidR]
                dsimp only [sw, hsw]
                rw [hq]
                have htr_ext : ∀ {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension d₁ tX] [SmoothOfRelativeDimension d₂ tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) (2 * d₁))
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) (2 * d₂)),
                    smoothProjective_canonicalTraceTop (d := d₁ + d₂)
                      (toSpecC := fiberProdToSpecC tX tY)
                      (cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
                        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                          (toSpecX := tX) (toSpecY := tY) (2 * d₁) (2 * d₂) α β)) =
                    smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := tY) β := by
                  intro X Y d₁ d₂ tX tY _ _ _ _ α β
                  rw [smoothProjective_externalProd_apply]
                  exact smoothProjective_traceTop_prod_cup (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := tX) (toSpecY := tY) α β
                have htr_ext4 : ∀ {X Y : Scheme.{u}}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension (1 + 1) tX] [SmoothOfRelativeDimension (1 + 1) tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) 4)
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) 4),
                    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
                      (toSpecC := fiberProdToSpecC tX tY)
                      (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                        (toSpecX := tX) (toSpecY := tY) 4 4 α β) =
                    smoothProjective_canonicalTraceTop (d := 1 + 1) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := 1 + 1) (toSpecC := tY) β :=
                  fun α β ↦ htr_ext (d₁ := 1 + 1) (d₂ := 1 + 1) α β
                have htr_ext2 : ∀ {X Y : Scheme.{u}}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension 1 tX] [SmoothOfRelativeDimension 1 tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) 2)
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) 2),
                    smoothProjective_canonicalTraceTop (d := 1 + 1)
                      (toSpecC := fiberProdToSpecC tX tY)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := tX) (toSpecY := tY) 2 2 α β) =
                    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := 1) (toSpecC := tY) β :=
                  fun α β ↦ htr_ext (d₁ := 1) (d₂ := 1) α β
                rw [htr_ext4 (tX := s01) (tY := s23), htr_ext4 (tX := s02) (tY := s13),
                  htr_ext2 (tX := toSpec0) (tY := toSpec1),
                  htr_ext2 (tX := toSpec2) (tY := toSpec3),
                  htr_ext2 (tX := toSpec0) (tY := toSpec2),
                  htr_ext2 (tX := toSpec1) (tY := toSpec3)]
                ring
              have hinner :
                  cohomCast (by omega : a.val + (8 - a.val) = 8)
                    (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s02) (toSpecY := s13) a.val (8 - a.val)
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec2 a.val b (x₀ ⊗ₜ[ℚ] x₂))
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec1 toSpec3 (8 - a.val) c
                        (x₁ ⊗ₜ[ℚ] x₃))) =
                  cohomCast (by omega : (b.val + (a.val - b.val)) +
                      (c.val + (8 - a.val - c.val)) = 8)
                    (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s02) (toSpecY := s13)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val))
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpec0) (toSpecY := toSpec2) b.val (a.val - b.val) x₀ x₂)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpec1) (toSpecY := toSpec3) c.val (8 - a.val - c.val)
                        x₁ x₃)) := by
                dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
                  LinearEquiv.coe_toLinearMap]
                rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
                have haux : ∀ {p₁ p₂ : ℕ} (hp₁ : b.val + (a.val - b.val) = p₁)
                    (hp₂ : c.val + (8 - a.val - c.val) = p₂) (h1 : p₁ + p₂ = 8)
                    (h2 : (b.val + (a.val - b.val)) + (c.val + (8 - a.val - c.val)) = 8)
                    (z₁ : RationalSingularCohomology _ (b.val + (a.val - b.val)))
                    (z₂ : RationalSingularCohomology _ (c.val + (8 - a.val - c.val))),
                    cohomCast h1 (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s02) (toSpecY := s13) p₁ p₂
                      (cohomCast hp₁ z₁) (cohomCast hp₂ z₂)) =
                    cohomCast h2 (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s02) (toSpecY := s13)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val)) z₁ z₂) := by
                  rintro _ _ rfl rfl _ _ _ _; rfl
                exact haux (by omega) (by omega) _ _ _ _
              rw [hinner]
              exact hx_cast hb2 (by omega) hc2 (by omega) _ x₀ x₂ x₁ x₃
            · rcases lt_or_gt_of_ne hc2 with hlt | hgt
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpec3) (m := 8 - a.val - c.val) (by omega)
                simp only [hsub.elim x₃ 0, TensorProduct.tmul_zero, map_zero]
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpec1) (m := c.val) (by omega)
                simp only [hsub.elim x₁ 0, TensorProduct.zero_tmul, map_zero]
          · rcases lt_or_gt_of_ne hb2 with hlt | hgt
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpec2) (m := a.val - b.val) (by omega)
              simp only [hsub.elim x₂ 0, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpec0) (m := b.val) (by omega)
              simp only [hsub.elim x₀ 0, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    · rcases lt_or_gt_of_ne ha4 with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1 + 1)
          (toSpecC := s13) (m := 8 - a.val) (by omega)
        simp only [hsub.elim v 0, TensorProduct.tmul_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1 + 1)
          (toSpecC := s02) (m := a.val) (by omega)
        simp only [hsub.elim u 0, TensorProduct.zero_tmul, map_zero]

/-- Helper: swap of the last two factors `(E₀ × E₁) × (E₂ × E₃) ⟶ (E₀ × E₁) × (E₃ × E₂)` for 4
elliptic curves (`mixedFourfoldSwap34`). -/
private def mixedFourfoldSwap34 {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3) ⟶
    fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec3 toSpec2) :=
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let p₁ := fiberProdFst s01 s23
  let p₃ := fiberProdSnd s01 s23 ≫ fiberProdFst toSpec2 toSpec3
  let p₄ := fiberProdSnd s01 s23 ≫ fiberProdSnd toSpec2 toSpec3
  let h3 : p₃ ≫ toSpec2 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₃, s01, s23]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  let h4 : p₄ ≫ toSpec3 = fiberProdToSpecC s01 s23 := by
    dsimp only [p₄, s01, s23]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  let R := pullback.lift p₄ p₃ (h4.trans h3.symm)
  have h1 : p₁ ≫ s01 = fiberProdToSpecC s01 s23 := fiberProdFst_comm s01 s23
  have hR : R ≫ fiberProdToSpecC toSpec3 toSpec2 = fiberProdToSpecC s01 s23 := by
    dsimp only [R, fiberProdToSpecC]; rw [pullback.lift_fst_assoc]; exact h4
  pullback.lift p₁ R (h1.trans hR.symm)

private lemma mixedFourfoldSwap34_comm {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3 ≫
      fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec3 toSpec2) =
      fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3) := by
  dsimp only [mixedFourfoldSwap34, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, fiberProdFst_comm]

private lemma mixedFourfoldSwap34_comp_inv {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u}) :
    mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3 ≫
      mixedFourfoldSwap34 toSpec0 toSpec1 toSpec3 toSpec2 = 𝟙 _ := by
  dsimp only [mixedFourfoldSwap34, fiberProdSpecComplex, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp]

/-- Helper: pullback of the 4-fold exterior product under `mixedFourfoldSwap34`:
`swap34^*((x₀ ⊠ x₁) ⊠ (x₃ ⊠ x₂)) = (-1)^{k₃ k₂} ((x₀ ⊠ x₁) ⊠ (x₂ ⊠ x₃))`. -/
private lemma mixedFourfoldSwap34_pullback_quadExt {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (k₀ k₁ k₂ k₃ : ℕ)
    (x₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) k₀)
    (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) k₁)
    (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) k₂)
    (x₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) k₃) :
    cohomCast (by omega : (k₀ + k₁) + (k₃ + k₂) = (k₀ + k₁) + (k₂ + k₃))
      (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec3 toSpec2))
        (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3)
        (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3)
        ((k₀ + k₁) + (k₃ + k₂))
        (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec3 toSpec2) (k₀ + k₁) (k₃ + k₂)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) k₀ k₁ x₀ x₁)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec3) (toSpecY := toSpec2) k₃ k₂ x₃ x₂))) =
      ((-1 : ℚ) ^ (k₃ * k₂)) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) (k₀ + k₁) (k₂ + k₃)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) k₀ k₁ x₀ x₁)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec2) (toSpecY := toSpec3) k₂ k₃ x₂ x₃) := by
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let s32 := fiberProdToSpecC toSpec3 toSpec2
  let sL := fiberProdToSpecC s01 s23
  let sR := fiberProdToSpecC s01 s32
  let sw := mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3
  have hsw := mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3
  let π₁L := fiberProdFst s01 s23; let π₂L := fiberProdSnd s01 s23
  let π₁R := fiberProdFst s01 s32; let π₂R := fiberProdSnd s01 s32
  let p₃L := π₂L ≫ fiberProdFst toSpec2 toSpec3
  let p₄L := π₂L ≫ fiberProdSnd toSpec2 toSpec3
  let p₃R := π₂R ≫ fiberProdFst toSpec3 toSpec2
  let p₄R := π₂R ≫ fiberProdSnd toSpec3 toSpec2
  have hp₃L : p₃L ≫ toSpec2 = sL := by
    dsimp only [p₃L, π₂L, s23, sL]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  have hp₄L : p₄L ≫ toSpec3 = sL := by
    dsimp only [p₄L, π₂L, s23, sL]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  have hp₃R : p₃R ≫ toSpec3 = sR := by
    dsimp only [p₃R, π₂R, s32, sR]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  have hp₄R : p₄R ≫ toSpec2 = sR := by
    dsimp only [p₄R, π₂R, s32, sR]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  have hsw1 : sw ≫ π₁R = π₁L := by
    dsimp only [sw, mixedFourfoldSwap34, π₁R, π₁L, fiberProdFst]; exact pullback.lift_fst _ _ _
  have hsw3 : sw ≫ p₃R = p₄L := by
    dsimp only [sw, mixedFourfoldSwap34, p₃R, p₄L, π₂R, π₂L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hsw4 : sw ≫ p₄R = p₃L := by
    dsimp only [sw, mixedFourfoldSwap34, p₄R, p₃L, π₂R, π₂L, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  let u01 := smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec0) (toSpecY := toSpec1) k₀ k₁ x₀ x₁
  change cohomCast (by omega : (k₀ + k₁) + (k₃ + k₂) = (k₀ + k₁) + (k₂ + k₃))
      (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
        (toSpecX := sL) (toSpecY := sR) sw hsw ((k₀ + k₁) + (k₃ + k₂))
        (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1) (toSpecX := s01) (toSpecY := s32)
          (k₀ + k₁) (k₃ + k₂) u01
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec3)
            (toSpecY := toSpec2) k₃ k₂ x₃ x₂))) =
    ((-1 : ℚ) ^ (k₃ * k₂)) •
      smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1) (toSpecX := s01) (toSpecY := s23)
        (k₀ + k₁) (k₂ + k₃) u01
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec2)
          (toSpecY := toSpec3) k₂ k₃ x₂ x₃)
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
      π₂R (fiberProdSnd_comm _ _) k₃ k₂,
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1)
      π₂L (fiberProdSnd_comm _ _) k₂ k₃,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
      π₂R _ (fiberProdFst toSpec3 toSpec2) _ hp₃R,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
      π₂R _ (fiberProdSnd toSpec3 toSpec2) _ hp₄R,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
      π₂L _ (fiberProdFst toSpec2 toSpec3) _ hp₃L,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1 + 1) (d₃ := 1)
      π₂L _ (fiberProdSnd toSpec2 toSpec3) _ hp₄L,
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      sw hsw (k₀ + k₁) (k₃ + k₂),
    smoothProjective_pullback_cup (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      sw hsw k₃ k₂,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
      (d₃ := 1 + 1) sw hsw π₁R (fiberProdFst_comm _ _)
      (by rw [Category.assoc, fiberProdFst_comm, hsw]),
    smoothProjective_pullback_congr hsw1 _ (fiberProdFst_comm _ _) (k₀ + k₁),
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₃R hp₃R (by rw [Category.assoc, hp₃R, hsw]),
    smoothProjective_pullback_congr hsw3 _ hp₄L k₃,
    ← smoothProjective_pullback_comp (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1)) (d₃ := 1)
      sw hsw p₄R hp₄R (by rw [Category.assoc, hp₄R, hsw]),
    smoothProjective_pullback_congr hsw4 _ hp₃L k₂]
  have haux : ∀ {m : ℕ} (hm : k₃ + k₂ = m) (h1' : (k₀ + k₁) + (k₃ + k₂) = (k₀ + k₁) + m)
      (a : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) (k₀ + k₁))
      (b : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) (k₃ + k₂)),
      cohomCast h1' (rationalSingularCupProduct _ (k₀ + k₁) (k₃ + k₂) a b) =
      rationalSingularCupProduct _ (k₀ + k₁) m a (cohomCast hm b) := by
    rintro _ rfl _ _ _; rfl
  rw [haux (by omega : k₃ + k₂ = k₂ + k₃) _]
  have hC := smoothProjective_cup_comm (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
    (p := k₂) (q := k₃)
    (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₃L hp₃L k₂ x₂)
    (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := 1) p₄L hp₄L k₃ x₃)
  rw [hC, mul_comm k₂ k₃, map_smul]

/-- Helper: the top-degree trace is preserved under `mixedFourfoldSwap34`
(`traceTop (sw^* β) = traceTop β`). -/
private lemma mixedFourfoldSwap34_traceTop_pullback {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec3 toSpec2)))) (2 * ((1 + 1) + (1 + 1)))) :
    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec3 toSpec2))
          (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3)
          (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3)
          (2 * ((1 + 1) + (1 + 1))) β) =
      smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec3 toSpec2)) β := by
  let s01 := fiberProdToSpecC toSpec0 toSpec1
  let s23 := fiberProdToSpecC toSpec2 toSpec3
  let s32 := fiberProdToSpecC toSpec3 toSpec2
  let sL := fiberProdToSpecC s01 s23
  let sR := fiberProdToSpecC s01 s32
  let sw := mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3
  have hsw := mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3
  rw [kunneth_decomp_sum (d₁ := 1 + 1) (d₂ := 1 + 1) s01 s32 8 β, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := 1 + 1) (d₂ := 1 + 1)
    (toSpecX := s01) (toSpecY := s32) 8).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul u v =>
    by_cases ha4 : a.val = 4
    · have hu_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 a.val u
      have hv_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpec3 toSpec2 (8 - a.val) v
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply, hu_sum, hv_sum]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec1) a.val).symm u b = s₁
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec3) (toSpecY := toSpec2) (8 - a.val)).symm v c = s₂
      induction s₁ using TensorProduct.inductionOn with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply]; rw [hp₁, hp₂]
      | tmul x₀ x₁ =>
        induction s₂ using TensorProduct.inductionOn with
        | add q₁ q₂ hq₁ hq₂ => simp only [map_add]; rw [hq₁, hq₂]
        | tmul x₃ x₂ =>
          by_cases hb2 : b.val = 2
          · by_cases hc2 : c.val = 2
            · have hx_cast : ∀ {m₀ m₁ m₃ m₂ : ℕ}
                  (h0 : m₀ = 2) (h1 : m₁ = 2) (h3 : m₃ = 2) (h2 : m₂ = 2)
                  (hsum : (m₀ + m₁) + (m₃ + m₂) = 8)
                  (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) m₀)
                  (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) m₁)
                  (y₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) m₃)
                  (y₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) m₂),
                  smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1)) (toSpecC := sL)
                      (smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
                        (toSpecX := sL) (toSpecY := sR) sw hsw 8
                        (cohomCast hsum (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                          (toSpecX := s01) (toSpecY := s32) (m₀ + m₁) (m₃ + m₂)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpec0) (toSpecY := toSpec1) m₀ m₁ y₀ y₁)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpec3) (toSpecY := toSpec2) m₃ m₂ y₃ y₂)))) =
                    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1)) (toSpecC := sR)
                      (cohomCast hsum (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                        (toSpecX := s01) (toSpecY := s32) (m₀ + m₁) (m₃ + m₂)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpec0) (toSpecY := toSpec1) m₀ m₁ y₀ y₁)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpec3) (toSpecY := toSpec2) m₃ m₂ y₃ y₂))) := by
                rintro _ _ _ _ rfl rfl rfl rfl _ y₀ y₁ y₃ y₂
                have hq := mixedFourfoldSwap34_pullback_quadExt toSpec0 toSpec1 toSpec2 toSpec3
                  2 2 2 2 y₀ y₁ y₂ y₃
                have hsign : ((-1 : ℚ) ^ (2 * 2)) = 1 := by norm_num
                rw [hsign, one_smul] at hq
                have hcid : ∀ (z : RationalSingularCohomology (TopCat.of (ComplexPoints sL)) 8),
                    cohomCast (rfl : (2 + 2) + (2 + 2) = (2 + 2) + (2 + 2)) z = z := fun _ ↦ rfl
                have hcidR : ∀ (h8 : (2 + 2) + (2 + 2) = 8)
                    (z : RationalSingularCohomology (TopCat.of (ComplexPoints sR))
                      ((2 + 2) + (2 + 2))), cohomCast h8 z = z := fun _ _ ↦ rfl
                rw [hcid] at hq; rw [hcidR]
                dsimp only [sw, hsw]
                rw [hq]
                have htr_ext : ∀ {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension d₁ tX] [SmoothOfRelativeDimension d₂ tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) (2 * d₁))
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) (2 * d₂)),
                    smoothProjective_canonicalTraceTop (d := d₁ + d₂)
                      (toSpecC := fiberProdToSpecC tX tY)
                      (cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
                        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                          (toSpecX := tX) (toSpecY := tY) (2 * d₁) (2 * d₂) α β)) =
                    smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := tY) β := by
                  intro X Y d₁ d₂ tX tY _ _ _ _ α β
                  rw [smoothProjective_externalProd_apply]
                  exact smoothProjective_traceTop_prod_cup (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := tX) (toSpecY := tY) α β
                have htr_ext4 : ∀ {X Y : Scheme.{u}}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension (1 + 1) tX] [SmoothOfRelativeDimension (1 + 1) tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) 4)
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) 4),
                    smoothProjective_canonicalTraceTop (d := (1 + 1) + (1 + 1))
                      (toSpecC := fiberProdToSpecC tX tY)
                      (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                        (toSpecX := tX) (toSpecY := tY) 4 4 α β) =
                    smoothProjective_canonicalTraceTop (d := 1 + 1) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := 1 + 1) (toSpecC := tY) β :=
                  fun α β ↦ htr_ext (d₁ := 1 + 1) (d₂ := 1 + 1) α β
                have htr_ext2 : ∀ {X Y : Scheme.{u}}
                    {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
                    [SmoothOfRelativeDimension 1 tX] [SmoothOfRelativeDimension 1 tY]
                    [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
                    (α : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) 2)
                    (β : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) 2),
                    smoothProjective_canonicalTraceTop (d := 1 + 1)
                      (toSpecC := fiberProdToSpecC tX tY)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := tX) (toSpecY := tY) 2 2 α β) =
                    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := tX) α *
                      smoothProjective_canonicalTraceTop (d := 1) (toSpecC := tY) β :=
                  fun α β ↦ htr_ext (d₁ := 1) (d₂ := 1) α β
                rw [htr_ext4 (tX := s01) (tY := s23), htr_ext4 (tX := s01) (tY := s32),
                  htr_ext2 (tX := toSpec2) (tY := toSpec3),
                  htr_ext2 (tX := toSpec3) (tY := toSpec2)]
                ring
              have hinner :
                  cohomCast (by omega : a.val + (8 - a.val) = 8)
                    (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s01) (toSpecY := s32) a.val (8 - a.val)
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 a.val b (x₀ ⊗ₜ[ℚ] x₁))
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec3 toSpec2 (8 - a.val) c
                        (x₃ ⊗ₜ[ℚ] x₂))) =
                  cohomCast (by omega : (b.val + (a.val - b.val)) +
                      (c.val + (8 - a.val - c.val)) = 8)
                    (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s01) (toSpecY := s32)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val))
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpec0) (toSpecY := toSpec1) b.val (a.val - b.val) x₀ x₁)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpec3) (toSpecY := toSpec2) c.val (8 - a.val - c.val)
                        x₃ x₂)) := by
                dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
                  LinearEquiv.coe_toLinearMap]
                rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
                have haux : ∀ {p₁ p₂ : ℕ} (hp₁ : b.val + (a.val - b.val) = p₁)
                    (hp₂ : c.val + (8 - a.val - c.val) = p₂) (h1 : p₁ + p₂ = 8)
                    (h2 : (b.val + (a.val - b.val)) + (c.val + (8 - a.val - c.val)) = 8)
                    (z₁ : RationalSingularCohomology _ (b.val + (a.val - b.val)))
                    (z₂ : RationalSingularCohomology _ (c.val + (8 - a.val - c.val))),
                    cohomCast h1 (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s01) (toSpecY := s32) p₁ p₂
                      (cohomCast hp₁ z₁) (cohomCast hp₂ z₂)) =
                    cohomCast h2 (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
                      (toSpecX := s01) (toSpecY := s32)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val)) z₁ z₂) := by
                  rintro _ _ rfl rfl _ _ _ _; rfl
                exact haux (by omega) (by omega) _ _ _ _
              rw [hinner]
              exact hx_cast hb2 (by omega) hc2 (by omega) _ x₀ x₁ x₃ x₂
            · rcases lt_or_gt_of_ne hc2 with hlt | hgt
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpec2) (m := 8 - a.val - c.val) (by omega)
                simp only [hsub.elim x₂ 0, TensorProduct.tmul_zero, map_zero]
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpec3) (m := c.val) (by omega)
                simp only [hsub.elim x₃ 0, TensorProduct.zero_tmul, map_zero]
          · rcases lt_or_gt_of_ne hb2 with hlt | hgt
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpec1) (m := a.val - b.val) (by omega)
              simp only [hsub.elim x₁ 0, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpec0) (m := b.val) (by omega)
              simp only [hsub.elim x₀ 0, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    · rcases lt_or_gt_of_ne ha4 with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1 + 1)
          (toSpecC := s32) (m := 8 - a.val) (by omega)
        simp only [hsub.elim v 0, TensorProduct.tmul_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1 + 1)
          (toSpecC := s01) (m := a.val) (by omega)
        simp only [hsub.elim u 0, TensorProduct.zero_tmul, map_zero]

/-- Helper: the `mixedFourfoldSwap23` pullback preserves the subspace `Alg^p`. -/
private lemma mixedFourfoldSwap23_pullback_mem_alg {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (p : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
        (fiberProdToSpecC toSpec1 toSpec3)))) (2 * p))
    (hα : α ∈ canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
        (fiberProdToSpecC toSpec1 toSpec3)) p) :
    smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
          (fiberProdToSpecC toSpec1 toSpec3))
        (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3)
        (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3) (2 * p) α ∈
      canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) p :=
  (iso_pullback_preserves_alg_and_coniveau
    (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap23 toSpec0 toSpec2 toSpec1 toSpec3)
    (mixedFourfoldSwap23_comm toSpec0 toSpec2 toSpec1 toSpec3)
    (mixedFourfoldSwap23_comp_inv toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap23_comp_inv toSpec0 toSpec2 toSpec1 toSpec3)
    (mixedFourfoldSwap23_traceTop_pullback toSpec0 toSpec1 toSpec2 toSpec3) p α).1 hα

/-- Helper: the `mixedFourfoldSwap34` pullback preserves the subspace `Alg^p`. -/
private lemma mixedFourfoldSwap34_pullback_mem_alg {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (p : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec3 toSpec2)))) (2 * p))
    (hα : α ∈ canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec3 toSpec2)) p) :
    smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec3 toSpec2))
        (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3)
        (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3) (2 * p) α ∈
      canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) p :=
  (iso_pullback_preserves_alg_and_coniveau
    (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec3 toSpec2)
    (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec3 toSpec2)
    (mixedFourfoldSwap34_comp_inv toSpec0 toSpec1 toSpec2 toSpec3)
    (mixedFourfoldSwap34_comp_inv toSpec0 toSpec1 toSpec3 toSpec2)
    (mixedFourfoldSwap34_traceTop_pullback toSpec0 toSpec1 toSpec2 toSpec3) p α).1 hα

/-- Helper: cup product of exterior products
`(u₁ ⊠ v₁) ⌣ (u₂ ⊠ v₂) = (-1)^{b₁ a₂} (u₁ ⌣ u₂) ⊠ (v₁ ⌣ v₂)`. -/
private lemma mixed_externalProd_cup_externalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a₁ b₁ a₂ b₂ : ℕ)
    (u₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₁)
    (v₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁)
    (u₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₂)
    (v₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₂) :
    cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂))
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (a₁ + b₁) (a₂ + b₂)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₁ b₁ u₁ v₁)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ u₂ v₂)) =
    ((-1 : ℚ) ^ (b₁ * a₂)) •
      smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (a₁ + a₂) (b₁ + b₂)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a₁ a₂ u₁ u₂)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) b₁ b₂ v₁ v₂) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  let U₁ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₁ u₁
  let V₁ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁ v₁
  let U₂ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₂ u₂
  let V₂ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₂ v₂
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₁ a₂ u₁ u₂,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁ b₂ v₁ v₂]
  change cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂))
      (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
        (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
        (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
    ((-1 : ℚ) ^ (b₁ * a₂)) •
      rationalSingularCupProduct _ (a₁ + a₂) (b₁ + b₂)
        (rationalSingularCupProduct _ a₁ a₂ U₁ U₂)
        (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)
  have h1 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    U₁ V₁ (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)
  have h2 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) V₁ U₂ V₂
  have h3 := smoothProjective_cup_comm (d := d₁ + d₂) (toSpecC := toSpecXY) U₂ V₁
  have h4 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) U₂ V₁ V₂
  have h5 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    U₁ U₂ (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)
  have hmid :
      cohomCast (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂))
        (rationalSingularCupProduct _ b₁ (a₂ + b₂) V₁
          (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        rationalSingularCupProduct _ a₂ (b₁ + b₂) U₂
          (rationalSingularCupProduct _ b₁ b₂ V₁ V₂) := by
    rw [← h2, ← h4]
    have hswap : ∀ {m : ℕ} (hm : b₁ + a₂ = m) (hsum : m + b₂ = a₂ + (b₁ + b₂))
        (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + a₂)),
        cohomCast (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂))
          (cohomCast (Nat.add_assoc b₁ a₂ b₂) (rationalSingularCupProduct _ (b₁ + a₂) b₂ w V₂)) =
        cohomCast hsum (rationalSingularCupProduct _ m b₂ (cohomCast hm w) V₂) := by
      rintro _ rfl hsum w; rw [cohomCast_comp]; rfl
    rw [hswap (Nat.add_comm b₁ a₂) (Nat.add_assoc a₂ b₁ b₂), h3, map_smul, LinearMap.smul_apply,
      map_smul, mul_comm a₂ b₁]
  have hstep1 :
      cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = a₁ + (a₂ + (b₁ + b₂)))
        (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
          (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
          (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        rationalSingularCupProduct _ a₁ (a₂ + (b₁ + b₂)) U₁
          (rationalSingularCupProduct _ a₂ (b₁ + b₂) U₂
            (rationalSingularCupProduct _ b₁ b₂ V₁ V₂)) := by
    have haux1 :
        cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = a₁ + (a₂ + (b₁ + b₂)))
          (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
            (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
            (rationalSingularCupProduct _ a₂ b₂ U₂ V₂)) =
        cohomCast (by omega : a₁ + (b₁ + (a₂ + b₂)) = a₁ + (a₂ + (b₁ + b₂)))
          (cohomCast (Nat.add_assoc a₁ b₁ (a₂ + b₂))
            (rationalSingularCupProduct _ (a₁ + b₁) (a₂ + b₂)
              (rationalSingularCupProduct _ a₁ b₁ U₁ V₁)
              (rationalSingularCupProduct _ a₂ b₂ U₂ V₂))) := by
      rw [cohomCast_comp]
    rw [haux1, h1]
    have haux2 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (hs : a₁ + m₁ = a₁ + m₂)
        (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) m₁),
        cohomCast hs (rationalSingularCupProduct _ a₁ m₁ U₁ w) =
        rationalSingularCupProduct _ a₁ m₂ U₁ (cohomCast hm w) := by
      rintro _ _ rfl _ w; rfl
    rw [haux2 (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂)) _, hmid, map_smul]
  have hstep2 := congrArg
    (cohomCast (by omega : a₁ + (a₂ + (b₁ + b₂)) = (a₁ + a₂) + (b₁ + b₂))) hstep1
  rw [cohomCast_comp] at hstep2
  rw [hstep2, map_smul, ← h5, cohomCast_comp]; rfl

/-- Helper: on a curve (`d = 1`), `H^{2q}(E)` (`q ≤ 1`) is entirely Hodge. -/
private lemma mixed_curve_evenCohom_hodgeClasses_eq_top {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (q : ℕ) (hq : q ≤ 1) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 1) (toSpecC := toSpecE)
      q).hodgeClasses = ⊤ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) (2 * q)
  have hneg : ∀ r : ℤ, r < 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]; rfl
  have hgt1 : ∀ r : ℤ, (1 : ℤ) < r → V.hodgePiece r = ⊥ := fun r hr ↦ by
    have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 1) (k := 2 * q)
      (r := r.toNat) (toSpecZ := toSpecE) (Or.inl (by omega))
    have heq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rwa [heq] at hbot
  have hsym_kill : ∀ r : ℤ, V.hodgePiece ((2 * q : ℕ) - r) = ⊥ → V.hodgePiece r = ⊥ := by
    intro r hb; rw [Submodule.eq_bot_iff]; intro z hz
    have hzc := V.hodgeSymmetry r z hz
    have h0 : complexificationConj V.carrier z = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ hzc)
    have h1 := congrArg (complexificationConj V.carrier) h0
    rw [complexificationConj_involutive, map_zero] at h1
    exact (Submodule.mem_bot ℂ).mpr h1
  have htop : V.hodgePiece (q : ℤ) = ⊤ := by
    have hi := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V.isInternal).2
    rw [eq_top_iff, ← hi]; refine iSup_le fun s ↦ ?_
    by_cases hs : s = (q : ℤ)
    · subst hs; exact le_rfl
    · have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl
      · by_cases hlt : s < 0
        · rw [hneg s hlt]; exact bot_le
        · rw [hsym_kill s (hneg _ (by omega))]; exact bot_le
      · by_cases hlt : s < 0
        · rw [hneg s hlt]; exact bot_le
        by_cases hgt : (1 : ℤ) < s
        · rw [hgt1 s hgt]; exact bot_le
        · rw [hsym_kill s (hgt1 _ (by omega))]; exact bot_le
  rw [eq_top_iff]; intro v _; change complexificationMap V.carrier v ∈ V.hodgePiece (q : ℤ)
  rw [htop]; trivial

/-- Helper: the exterior product of two Hodge classes is a Hodge class (`Hdg^p ⊠ Hdg^q ≤ Hdg^{p+q}`). -/
private lemma mixed_prod_externalProd_mem_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    {v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hu : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) p).hodgeClasses)
    (hv : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) q).hodgeClasses) :
    cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) u v) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) (p + q)).hodgeClasses := by
  let Hprod := RationalSingularCohomology
    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * (p + q))
  have hmem_iSup : complexificationMap Hprod
      (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) u v)) ∈
      ⨆ a : Fin (2 * (p + q) + 1), ⨆ r₁ : ℤ, Submodule.span ℂ
        {z : Complexification Hprod |
          ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
              a.val).hodgePiece r₁,
          ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
              (2 * (p + q) - a.val)).hodgePiece (((p + q : ℕ) : ℤ) - r₁),
          z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * (p + q) - a.val) =
              2 * (p + q)))
            (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (p + q) - a.val) x y)} := by
    let a : Fin (2 * (p + q) + 1) := ⟨2 * p, by omega⟩
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (p : ℤ) ?_)
    refine Submodule.subset_span ⟨complexificationMap _ u, hu,
      complexificationMap _ (cohomCast (by dsimp [a]; omega : 2 * q = 2 * (p + q) - a.val) v),
      ?_, ?_⟩
    · have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₁) (r₁ r₂ : ℤ)
          (hr : r₁ = r₂),
          complexificationMap _ w ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂)
            (toSpecC := toSpecY) k₁).hodgePiece r₁ →
          complexificationMap _ (cohomCast hk w) ∈ (smoothProjective_canonicalPureHodgeStructure
            (d := d₂) (toSpecC := toSpecY) k₂).hodgePiece r₂ := by
        rintro _ _ rfl _ _ _ rfl hw; exact hw
      exact hcast (by dsimp [a]; omega) v (q : ℤ) (((p + q : ℕ) : ℤ) - (p : ℤ)) (by omega) hv
    · have haux : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : 2 * p + k₁ = 2 * (p + q))
          (h2 : 2 * p + k₂ = 2 * (p + q))
          (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₁),
          complexificationMap _ (cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁ u w)) =
          LinearMap.baseChange ℂ (cohomCast h2)
            (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₂
              (complexificationMap _ u) (complexificationMap _ (cohomCast hk w))) := by
        rintro k₁ _ rfl _ _ w
        change (1 : ℂ) ⊗ₜ[ℚ] cohomCast _ _ =
          LinearMap.baseChange ℂ (cohomCast _) (smoothProjective_complexExternalProd _ _
            ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] w))
        have hce : smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁
            ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] w) =
            (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁ u w := by
          dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
            LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
          rw [complexSingularCupProduct_tmul, mul_one]
        rw [hce, LinearMap.baseChange_tmul]
      exact haux (by dsimp [a]; omega) _ _ v
  change complexificationMap _ _ ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY) (2 * (p + q))).hodgePiece ((p + q : ℕ) : ℤ)
  rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * (p + q)) ((p + q : ℕ) : ℤ)]
  exact hmem_iSup

set_option maxHeartbeats 600000 in
-- Extra heartbeat for the 3-part Künneth Poincaré orthogonality expansion
/-- Helper: in the product of any two curves `E₀, E₁`, the transcendental subspace `T(E₀ × E₁)`
lies entirely inside the Künneth piece `H¹(E₀) ⊠ H¹(E₁)`! -/
private lemma curveProdSurface_transcendental_le_H1_H1 {E₀ E₁ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [hS01 : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1)] :
    surfaceTranscendentalSubspace (fiberProdToSpecC toSpec0 toSpec1) ≤
      LinearMap.range (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 1) := by
  have hmem_even : ∀ (i : Fin 3) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1)
      (hi : i.val = 2 * p) (hi' : 2 - i.val = 2 * q) (hpq : p + q = 1)
      (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) i.val ⊗[ℚ]
           RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) (2 - i.val)),
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 i t ∈
        (@smoothProjective_canonicalPureHodgeStructureEven _ 2
          (fiberProdToSpecC toSpec0 toSpec1) hS01 _ 1).hodgeClasses := by
    intro i p q hp hq hi hi' hpq t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | tmul u v =>
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply]
      let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) (2 * p) :=
        cohomCast hi u
      let v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) (2 * q) :=
        cohomCast hi' v
      have hu : u' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
          (toSpecC := toSpec0) p).hodgeClasses := by
        rw [mixed_curve_evenCohom_hodgeClasses_eq_top toSpec0 p hp]; trivial
      have hv : v' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
          (toSpecC := toSpec1) q).hodgeClasses := by
        rw [mixed_curve_evenCohom_hodgeClasses_eq_top toSpec1 q hq]; trivial
      have hprod := mixed_prod_externalProd_mem_hodgeClasses (d₁ := 1) (d₂ := 1) (p := p) (q := q)
        hu hv
      have hcast_hdg : ∀ {d₁ d₂ p₁ p₂ : ℕ} (hd' : d₁ = d₂) (hp' : p₁ = p₂)
          (h₁ : SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpec0 toSpec1))
          (h₂ : SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpec0 toSpec1))
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints
            (fiberProdToSpecC toSpec0 toSpec1))) (2 * p₁)),
          z ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ d₁
            (fiberProdToSpecC toSpec0 toSpec1) h₁ _ p₁).hodgeClasses →
          cohomCast (by rw [hp']) z ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ d₂
            (fiberProdToSpecC toSpec0 toSpec1) h₂ _ p₂).hodgeClasses := by
        rintro _ _ _ _ rfl rfl h₁ h₂ _ hz; rw [Subsingleton.elim h₂ h₁]; exact hz
      have hcast := hcast_hdg (d₁ := 1 + 1) (d₂ := 2) rfl hpq
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hS01 _ hprod
      have heq_ext : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h1 : a₁ + b₁ = 2) (h2 : a₂ + b₂ = 2 * (p + q)) (h3 : 2 * (p + q) = 2)
          (x0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) a₁)
          (y0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) b₁),
          cohomCast h3 (cohomCast h2 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) a₂ b₂
            (cohomCast ha x0) (cohomCast hb y0))) =
          cohomCast h1 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) a₁ b₁ x0 y0) := by
        rintro _ _ _ _ rfl rfl _ _ _ _ _; rw [cohomCast_comp]; rfl
      rw [heq_ext hi hi' _ _ _ u v] at hcast
      exact hcast
  have horth : ∀ (i j : Fin 3) (_ : i.val + j.val ≠ 2)
      (t₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) i.val ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) (2 - i.val))
      (t₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) j.val ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) (2 - j.val)),
      smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpec0 toSpec1) (k := 2) (by omega)
        (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 i t₁)
        (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 j t₂) = 0 := by
    intro i j hij t₁ t₂
    induction t₁ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | tmul x₀ x₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
      | tmul y₀ y₁ =>
        dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
          LinearEquiv.coe_toLinearMap, smoothProjective_rationalPoincarePairing, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
        have hcup_cast : ∀ {m₁ m₂ : ℕ} (h1 : m₁ = 2) (h2 : m₂ = 2)
            (h3 : m₁ + m₂ = 2 * 2) (h4 : 2 + (2 * 2 - 2) = 2 * 2)
            (w₁ : RationalSingularCohomology (TopCat.of (ComplexPoints
              (fiberProdToSpecC toSpec0 toSpec1))) m₁)
            (w₂ : RationalSingularCohomology (TopCat.of (ComplexPoints
              (fiberProdToSpecC toSpec0 toSpec1))) m₂),
            cohomCast h4 (rationalSingularCupProduct _ 2 (2 * 2 - 2)
              (cohomCast h1 w₁) (cohomCast h2 w₂)) =
            cohomCast h3 (rationalSingularCupProduct _ m₁ m₂ w₁ w₂) := by
          rintro _ _ rfl rfl _ _ _ _; rfl
        have hcup := mixed_externalProd_cup_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) i.val (2 - i.val) j.val (2 - j.val)
          x₀ x₁ y₀ y₁
        have hcup0 :
            cohomCast (by omega : (i.val + (2 - i.val)) + (j.val + (2 - j.val)) = 2 * 2)
              (rationalSingularCupProduct _ (i.val + (2 - i.val)) (j.val + (2 - j.val))
                (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                  (toSpecX := toSpec0) (toSpecY := toSpec1) i.val (2 - i.val) x₀ x₁)
                (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                  (toSpecX := toSpec0) (toSpecY := toSpec1) j.val (2 - j.val) y₀ y₁)) = 0 := by
          have hstep := congrArg
            (cohomCast (by omega : (i.val + j.val) + ((2 - i.val) + (2 - j.val)) = 2 * 2)) hcup
          rw [cohomCast_comp] at hstep
          rw [hstep, map_smul]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
              (toSpecC := toSpec1) (m := (2 - i.val) + (2 - j.val)) (by omega)
            rw [hsub.elim (rationalSingularCupProduct _ (2 - i.val) (2 - j.val) x₁ y₁) 0,
              map_zero, map_zero, smul_zero]
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
              (toSpecC := toSpec0) (m := i.val + j.val) (by omega)
            rw [hsub.elim (rationalSingularCupProduct _ i.val j.val x₀ y₀) 0,
              map_zero, LinearMap.zero_apply, map_zero, smul_zero]
        rw [hcup_cast (by omega) (by omega) (by omega) (by omega), hcup0, map_zero]
  intro x hx
  have hsum3 : ∀ y : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec0 toSpec1))) 2,
      y = kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 0
            ((smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm y 0) +
          kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 1
            ((smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm y 1) +
          kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 2
            ((smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm y 2) := fun y ↦ by
    have hd := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 y
    rw [Fin.sum_univ_three] at hd; exact hd
  let s0 := (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm x 0
  let s1 := (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm x 1
  let s2 := (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm x 2
  have hx_sum : x = kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 0 s0 +
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 1 s1 +
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 2 s2 := hsum3 x
  have hx0_zero : kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 0 s0 = 0 := by
    apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2)
      (toSpecC := fiberProdToSpecC toSpec0 toSpec1) (k := 2) (by omega)
    ext z
    rw [map_zero, LinearMap.zero_apply]
    have hz_sum := hsum3 z
    rw [hz_sum, map_add, map_add, horth 0 0 (by decide), horth 0 1 (by decide), zero_add, zero_add]
    generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm z 2 = t2
    have hz2_NS := hmem_even 2 1 0 (by omega) (by omega) rfl rfl rfl t2
    have hxz2 := hx _ hz2_NS
    rw [hx_sum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      horth 1 2 (by decide), horth 2 2 (by decide), add_zero, add_zero] at hxz2
    exact hxz2
  have hx2_zero : kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpec0 toSpec1 2 2 s2 = 0 := by
    apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2)
      (toSpecC := fiberProdToSpecC toSpec0 toSpec1) (k := 2) (by omega)
    ext z
    rw [map_zero, LinearMap.zero_apply]
    have hz_sum := hsum3 z
    rw [hz_sum, map_add, map_add, horth 2 1 (by decide), horth 2 2 (by decide), add_zero, add_zero]
    generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 2).symm z 0 = t0
    have hz0_NS := hmem_even 0 0 1 (by omega) (by omega) rfl rfl rfl t0
    have hxz0 := hx _ hz0_NS
    rw [hx_sum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      horth 0 0 (by decide), horth 1 0 (by decide), zero_add, zero_add] at hxz0
    exact hxz0
  rw [hx_sum, hx0_zero, hx2_zero, zero_add, add_zero]
  exact ⟨s1, rfl⟩

/-- The Künneth subspace `H¹(E₀) ⊠ H¹(E₁) ⊠ H¹(E₂) ⊠ H¹(E₃)` on the product of 4 curves
`(E₀ × E₁) × (E₂ × E₃)` (`mixedH1111Subspace`). -/
def mixedH1111Subspace {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)))) 4) :=
  Submodule.span ℚ {z |
    ∃ (x₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1)
      (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1)
      (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1)
      (x₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1),
      z = smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
        (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 x₀ x₁)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 x₂ x₃)}

/-- **CLAY HODGE ON MIXED 4-CURVE PRODUCT ⇔ `H¹¹¹¹ ∩ Hdg² ≤ Alg²`
(`mixedEllipticFourfold_clayHodge_iff_H1111`)**:
for any 4 smooth projective curves `E₀, E₁, E₂, E₃` (of arbitrary genus!), the full Clay Hodge
Conjecture for the 4-fold `(E₀ × E₁) × (E₂ × E₃)` is equivalent to the algebraicity of Hodge
classes solely in the pure `(1, 1, 1, 1)` Künneth piece! -/
theorem mixedEllipticFourfold_clayHodge_iff_H1111 {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3] :
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) ↔
      mixedH1111Subspace toSpec0 toSpec1 toSpec2 toSpec3 ⊓
        (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) 2).hodgeClasses ≤
        canonicalAlgebraicClasses 4
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) 2 := by
  let hS01 : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let hS23 : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _hS4 : SmoothOfRelativeDimension 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) :=
    @instSmoothOfRelativeDimension_fiberProd _ _ 2 2 _ _ hS01 hS23
  constructor
  · intro hHC α hα
    exact hHC 2 α hα.2
  · intro h1111
    rw [surface_prod_clayHodge_iff_transcendental_algebraic
      (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3)]
    intro α hα
    have hα_hdg22 := surfaceProdTranscendentalHodge_mem_hodgeClasses
      (fiberProdToSpecC toSpec0 toSpec1) (fiberProdToSpecC toSpec2 toSpec3) hα
    have hcast_hdg4 : ∀ {a b : ℕ} (hab : a = b)
        {h₁ : SmoothOfRelativeDimension a
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))}
        {h₂ : SmoothOfRelativeDimension b
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))},
        α ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ a _ h₁ _ 2).hodgeClasses →
        α ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ b _ h₂ _ 2).hodgeClasses := by
      rintro _ _ rfl h₁ h₂ h; rw [Subsingleton.elim h₂ h₁]; exact h
    refine h1111 ⟨?_, hcast_hdg4 (a := 2 + 2) (b := 4) rfl hα_hdg22⟩
    refine Submodule.span_induction (p := fun z _ ↦
        z ∈ mixedH1111Subspace toSpec0 toSpec1 toSpec2 toSpec3)
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun q _ _ h ↦ Submodule.smul_mem _ q h) hα.1
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨t₀₁, ht₀₁⟩ := curveProdSurface_transcendental_le_H1_H1 toSpec0 toSpec1 hu
    obtain ⟨t₂₃, ht₂₃⟩ := curveProdSurface_transcendental_le_H1_H1 toSpec2 toSpec3 hv
    rw [← ht₀₁, ← ht₂₃]; clear ht₀₁ ht₂₃
    induction t₀₁ using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
    | tmul x₀ x₁ =>
      induction t₂₃ using TensorProduct.inductionOn with
      | add c d hc hd => rw [map_add, map_add]; exact Submodule.add_mem _ hc hd
      | tmul x₂ x₃ =>
        exact Submodule.subset_span ⟨x₀, x₁, x₂, x₃, rfl⟩

/-- Helper: map `CoordTensor 2 → H²(E_A × E_B)` over two elliptic curve bases `B_A, B_B`. -/
private def mixedPairMap {E_A E_B : Scheme.{u}}
    (toSpecA : E_A ⟶ SpecComplex.{u}) (toSpecB : E_B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension 1 toSpecB] [IsProjectiveOverSpecC toSpecB]
    (B_A : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 1))
    (B_B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 1)) :
    CoordTensor 2 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB)))
        2 where
  toFun u := ∑ s : Fin 2 → Fin 2, u s •
    smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpecA) (toSpecY := toSpecB)
      1 1 (B_A (s 0)) (B_B (s 1))
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' q u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Helper: for `u ∈ mixedPairHodge τ_A τ_B`, `mixedPairMap B_A B_B u` is both Hodge and
algebraic with Lefschetz `(1, 1)`! -/
private lemma mixedPairMap_mem_hodge_and_alg {E_A E_B : Scheme.{u}}
    (toSpecA : E_A ⟶ SpecComplex.{u}) (toSpecB : E_B ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension 1 toSpecB] [IsProjectiveOverSpecC toSpecB]
    (B_A : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 1))
    (B_B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 1))
    (τ_A τ_B : ℂ)
    (h1A : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecA)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B_A 0) + τ_A • complexificationMap _ (B_A 1)})
    (h0A : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecA)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B_A 0) + (starRingEnd ℂ τ_A) • complexificationMap _ (B_A 1)})
    (h1B : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecB)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B_B 0) + τ_B • complexificationMap _ (B_B 1)})
    (h0B : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecB)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B_B 0) + (starRingEnd ℂ τ_B) • complexificationMap _ (B_B 1)})
    {u : CoordTensor 2} (hu : u ∈ mixedPairHodge τ_A τ_B) :
    mixedPairMap toSpecA toSpecB B_A B_B u ∈
      canonicalAlgebraicClasses (1 + 1) (fiberProdToSpecC toSpecA toSpecB) 1 := by
  let φ : CoordTensorC 2 →ₗ[ℂ]
      Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) 2) :=
    (LinearMap.baseChange ℂ (mixedPairMap toSpecA toSpecB B_A B_B)).comp
      (coordComplexEquiv 2).symm.toLinearMap
  have hφ_rat : φ (fun s ↦ (u s : ℂ)) =
      complexificationMap _ (mixedPairMap toSpecA toSpecB B_A B_B u) := by
    have hsymm : (coordComplexEquiv 2).symm (fun s ↦ (u s : ℂ)) = (1 : ℂ) ⊗ₜ[ℚ] u := by
      apply (coordComplexEquiv 2).injective
      rw [(coordComplexEquiv 2).apply_symm_apply]
      ext s
      rw [coordComplexEquiv_tmul, one_mul]
    dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hsymm, LinearMap.baseChange_tmul]; rfl
  have hφ_apply : ∀ w : CoordTensorC 2, φ w = ∑ s : Fin 2 → Fin 2, w s •
      complexificationMap _ (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1 (B_A (s 0)) (B_B (s 1))) := by
    intro w
    have hw : w = ∑ s : Fin 2 → Fin 2, w s • Pi.single s (1 : ℂ) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hsingle : ∀ s : Fin 2 → Fin 2,
        (coordComplexEquiv 2).symm (Pi.single s (1 : ℂ)) =
          (1 : ℂ) ⊗ₜ[ℚ] (Pi.single s (1 : ℚ) : CoordTensor 2) := fun s ↦ by
      apply (coordComplexEquiv 2).injective
      rw [(coordComplexEquiv 2).apply_symm_apply]
      ext t
      rw [coordComplexEquiv_tmul, one_mul]
      by_cases h : t = s <;> simp [h]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul]
    congr 1
    dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hsingle s, LinearMap.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℚ] (∑ t : Fin 2 → Fin 2, (Pi.single s (1 : ℚ) : CoordTensor 2) t •
      smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpecA) (toSpecY := toSpecB)
        1 1 (B_A (t 0)) (B_B (t 1))) = _
    rw [Finset.sum_eq_single s]
    · simp [Pi.single_eq_same]
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hbasis_mem : ∀ f : Fin 2 → Bool,
      (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card = 1 →
      φ (mixedPairHodgeBasis τ_A τ_B f) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
          (toSpecC := fiberProdToSpecC toSpecA toSpecB) 2).hodgePiece 1 := by
    intro f hf_card
    let τ0 : ℂ := if f 0 then τ_A else starRingEnd ℂ τ_A
    let τ1 : ℂ := if f 1 then τ_B else starRingEnd ℂ τ_B
    let w0 := complexificationMap _ (B_A 0) + τ0 • complexificationMap _ (B_A 1)
    let w1 := complexificationMap _ (B_B 0) + τ1 • complexificationMap _ (B_B 1)
    have hce : ∀ a b : Fin 2,
        smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1
          (complexificationMap _ (B_A a)) (complexificationMap _ (B_B b)) =
        complexificationMap _ (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1 (B_A a) (B_B b)) := fun a b ↦ by
      change smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1
          ((1 : ℂ) ⊗ₜ[ℚ] B_A a) ((1 : ℂ) ⊗ₜ[ℚ] B_B b) =
        (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1 (B_A a) (B_B b)
      dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
        LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
      rw [complexSingularCupProduct_tmul, mul_one]
    have hφ_f : φ (mixedPairHodgeBasis τ_A τ_B f) =
        smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecB) 1 1 w0 w1 := by
      rw [hφ_apply]
      have hsum4 : ∀ g : (Fin 2 → Fin 2) →
          Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) 2),
          ∑ s : Fin 2 → Fin 2, g s = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
        intro g
        have hEq : (Finset.univ : Finset (Fin 2 → Fin 2)) =
            {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
          ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
          rw [hs]; generalize s 0 = a0; generalize s 1 = a1
          fin_cases a0 <;> fin_cases a1 <;> simp
        rw [hEq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; abel
      rw [hsum4]
      dsimp only [w0, w1, mixedPairHodgeBasis, τ0, τ1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        one_ne_zero, one_mul, mul_one, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, hce]
      module
    rw [hφ_f, smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecA) (toSpecY := toSpecB) (k := 2) (r := 1)]
    let r0 : ℤ := if f 0 then 1 else 0
    let r1 : ℤ := if f 1 then 1 else 0
    have hr_sum : r0 + r1 = 1 := by
      have h2 : (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card =
          (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_two]
      dsimp only [r0, r1]; cases hf0 : f 0 <;> cases hf1 : f 1 <;> simp_all
    have hw0 : w0 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecA) 1).hodgePiece r0 := by
      cases hf0 : f 0 <;> dsimp only [w0, τ0, r0] <;>
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      · rw [h0A]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 1)) rfl
      · rw [h1A]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 1)) rfl
    have hw1 : w1 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecB) 1).hodgePiece (1 - r0) := by
      have heq : 1 - r0 = r1 := by omega
      rw [heq]
      cases hf1 : f 1 <;> dsimp only [w1, τ1, r1] <;>
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
      · rw [h0B]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 1)) rfl
      · rw [h1B]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 1)) rfl
    refine Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) 2))
      ⟨1, by omega⟩
      (Submodule.mem_iSup_of_mem
        (M := Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) 2)) r0
        (Submodule.subset_span ⟨w0, hw0, w1, hw1, ?_⟩))
    change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ)
      (M := RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB))) 2)) _
    rw [LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hhdg : mixedPairMap toSpecA toSpecB B_A B_B u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
        (toSpecC := fiberProdToSpecC toSpecA toSpecB) 1).hodgeClasses := by
    change complexificationMap _ (mixedPairMap toSpecA toSpecB B_A B_B u) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
        (toSpecC := fiberProdToSpecC toSpecA toSpecB) 2).hodgePiece 1
    rw [← hφ_rat]
    have hu' : (fun s ↦ (u s : ℂ)) ∈ Submodule.span ℂ
        {mixedPairHodgeBasis τ_A τ_B ![true, false],
         mixedPairHodgeBasis τ_A τ_B ![false, true]} := hu
    rw [Submodule.mem_span_pair] at hu'
    rcases hu' with ⟨a, b, hab⟩
    rw [← hab, map_add, map_smul, map_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (hbasis_mem ![true, false] (by decide)))
      (Submodule.smul_mem _ b (hbasis_mem ![false, true] (by decide)))
  exact clay_lefschetz_one_one_unconditional (1 + 1) (fiberProdToSpecC toSpecA toSpecB) _ hhdg

/-- Helper: `CoordTensor 4 → H⁴((E₀ × E₁) × (E₂ × E₃))` over a basis of 4 elliptic curves. -/
private def mixedQuadMap {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1)) :
    CoordTensor 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)))) 4 where
  toFun c := ∑ s : Fin 4 → Fin 2, c s •
    smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
      (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
      (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 (B₀ (s 0)) (B₁ (s 1)))
      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 (B₂ (s 2)) (B₃ (s 3)))
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' q c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

/-- Helper: `mixedQuadMap` has an explicit left inverse, so both it and its `baseChange ℂ`
extension are injective! -/
private lemma mixedQuadMap_exists_leftInverse {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1)) :
    ∃ L : RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)))) 4 →ₗ[ℚ] CoordTensor 4,
      L.comp (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃) = LinearMap.id := by
  let K₄ := smoothProjective_kunneth_equiv (d₁ := 1 + 1) (d₂ := 1 + 1)
    (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
    (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 4
  let K₀₁ := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec0) (toSpecY := toSpec1) 2
  let K₂₃ := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpec2) (toSpecY := toSpec3) 2
  let φ₀₁ (a b : Fin 2) : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec0 toSpec1))) 2 →ₗ[ℚ] ℚ :=
    (TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y ↦ B₀.coord a x * B₁.coord b y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))).comp
      ((LinearMap.proj (1 : Fin 3)).comp K₀₁.symm.toLinearMap)
  let φ₂₃ (a b : Fin 2) : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec2 toSpec3))) 2 →ₗ[ℚ] ℚ :=
    (TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y ↦ B₂.coord a x * B₃.coord b y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))).comp
      ((LinearMap.proj (1 : Fin 3)).comp K₂₃.symm.toLinearMap)
  let Ls (s : Fin 4 → Fin 2) : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)))) 4 →ₗ[ℚ] ℚ :=
    (TensorProduct.lift (LinearMap.mk₂ ℚ (fun u v ↦ φ₀₁ (s 0) (s 1) u * φ₂₃ (s 2) (s 3) v)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))).comp
      ((LinearMap.proj (2 : Fin 5)).comp K₄.symm.toLinearMap)
  let L : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)))) 4 →ₗ[ℚ] CoordTensor 4 :=
    LinearMap.pi Ls
  have hK₀₁ : ∀ x₀ x₁, K₀₁.symm (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 x₀ x₁) 1 = x₀ ⊗ₜ[ℚ] x₁ := fun x₀ x₁ ↦ by
    have h : K₀₁.symm (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 x₀ x₁) =
        Pi.single (1 : Fin 3) (x₀ ⊗ₜ[ℚ] x₁) := by
      apply K₀₁.injective; rw [K₀₁.apply_symm_apply]
      change _ = smoothProjective_kunnethMap (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec1) 2 (Pi.single (1 : Fin 3) (x₀ ⊗ₜ[ℚ] x₁))
      rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (1 : Fin 3)]
      · rw [Pi.single_eq_same]; rfl
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Pi.single_eq_same]
  have hK₂₃ : ∀ x₂ x₃, K₂₃.symm (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 x₂ x₃) 1 = x₂ ⊗ₜ[ℚ] x₃ := fun x₂ x₃ ↦ by
    have h : K₂₃.symm (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 x₂ x₃) =
        Pi.single (1 : Fin 3) (x₂ ⊗ₜ[ℚ] x₃) := by
      apply K₂₃.injective; rw [K₂₃.apply_symm_apply]
      change _ = smoothProjective_kunnethMap (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec2) (toSpecY := toSpec3) 2 (Pi.single (1 : Fin 3) (x₂ ⊗ₜ[ℚ] x₃))
      rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (1 : Fin 3)]
      · rw [Pi.single_eq_same]; rfl
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Pi.single_eq_same]
  have hK₄ : ∀ u v, K₄.symm (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
      (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
      (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2 u v) 2 = u ⊗ₜ[ℚ] v := fun u v ↦ by
    have h : K₄.symm (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
        (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2 u v) =
        Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v) := by
      apply K₄.injective; rw [K₄.apply_symm_apply]
      change _ = smoothProjective_kunnethMap (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
        (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 4 (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v))
      rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
      · rw [Pi.single_eq_same]; rfl
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Pi.single_eq_same]
  refine ⟨L, ?_⟩
  apply LinearMap.ext; intro c; ext s
  change Ls s (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ c) = c s
  dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, Finset.sum_eq_single s]
  · rw [map_smul, smul_eq_mul]
    dsimp only [Ls, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    rw [hK₄, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    dsimp only [φ₀₁, φ₂₃, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    rw [hK₀₁, hK₂₃, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.mk₂_apply]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  · intro t _ hts
    rw [map_smul, smul_eq_mul]
    dsimp only [Ls, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    rw [hK₄, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    dsimp only [φ₀₁, φ₂₃, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    rw [hK₀₁, hK₂₃, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.mk₂_apply]
    have hex : ∃ k : Fin 4, t k ≠ s k := by
      by_contra h; push Not at h; exact hts (funext h)
    rcases hex with ⟨k, hk⟩
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk4 with rfl | rfl | rfl | rfl <;>
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hk]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Helper: the image of `mixedQuadMap` equals the subspace `mixedH1111Subspace`. -/
private lemma mixedQuadMap_range_eq_H1111 {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1)) :
    LinearMap.range (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃) =
      mixedH1111Subspace toSpec0 toSpec1 toSpec2 toSpec3 := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem (mixedH1111Subspace toSpec0 toSpec1 toSpec2 toSpec3) fun s _ ↦
      Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨B₀ (s 0), B₁ (s 1), B₂ (s 2), B₃ (s 3), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x₀, x₁, x₂, x₃, rfl⟩
    let c : CoordTensor 4 := fun s ↦
      B₀.repr x₀ (s 0) * B₁.repr x₁ (s 1) * B₂.repr x₂ (s 2) * B₃.repr x₃ (s 3)
    refine ⟨c, ?_⟩
    have h0 := B₀.sum_repr x₀; have h1 := B₁.sum_repr x₁
    have h2 := B₂.sum_repr x₂; have h3 := B₃.sum_repr x₃
    conv_rhs => rw [← h0, ← h1, ← h2, ← h3]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk, c]
    let e : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun s ↦ (s 3, s 2, s 1, s 0)
        invFun := fun p ↦ ![p.2.2.2, p.2.2.1, p.2.1, p.1]
        left_inv := fun s ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    refine (Fintype.sum_equiv e _ (fun p ↦
      (B₃.repr x₃ p.1 * B₂.repr x₂ p.2.1 * B₁.repr x₁ p.2.2.1 * B₀.repr x₀ p.2.2.2) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 (B₀ p.2.2.2) (B₁ p.2.2.1))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 (B₂ p.2.1) (B₃ p.1)))
      (fun s ↦ by dsimp only [e, Equiv.coe_fn_mk]; congr 1; ring)).trans ?_
    simp only [Fintype.sum_prod_type, mul_smul]

/-- Helper: when `τ k ≠ τ̄ k`, `{mixedHodgeBasis τ f | f : Fin 4 → Bool}` spans the entire
`CoordTensorC 4` space! -/
private lemma mixedHodgeBasis_span_top {τ : Fin 4 → ℂ}
    (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k)) :
    Submodule.span ℂ (Set.range (mixedHodgeBasis τ)) = ⊤ := by
  rw [eq_top_iff]; intro w _
  have hw : w = ∑ t : Fin 4 → Fin 2, w t • Pi.single t (1 : ℂ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  let α : Fin 4 → Fin 2 → Bool → ℂ := fun k j b ↦
    let d := starRingEnd ℂ (τ k) - τ k
    if j = 0 then (if b then starRingEnd ℂ (τ k) / d else -τ k / d)
    else (if b then -1 / d else 1 / d)
  have hα_orth : ∀ (k : Fin 4) (j a : Fin 2),
      ∑ b : Bool, α k j b *
        (if a = 0 then (1 : ℂ) else if b then τ k else starRingEnd ℂ (τ k)) =
      if a = j then 1 else 0 := by
    intro k j a
    have hd : starRingEnd ℂ (τ k) - τ k ≠ 0 := sub_ne_zero.mpr (hτ k).symm
    rw [Fintype.sum_bool]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 j with rfl | rfl <;> rcases hfin2 a with rfl | rfl <;> dsimp only [α] <;>
      simp only [↓reduceIte, one_ne_zero, zero_ne_one, Bool.false_eq_true, mul_one] <;>
      field_simp [hd] <;> ring
  have hsingle : Pi.single t (1 : ℂ) =
      ∑ f : Fin 4 → Bool, (∏ k : Fin 4, α k (t k) (f k)) • mixedHodgeBasis τ f := by
    ext s
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mixedHodgeBasis, ← Finset.prod_mul_distrib]
    have hprod := Fintype.prod_sum (fun (k : Fin 4) (b : Bool) ↦
      α k (t k) b * (if s k = 0 then (1 : ℂ) else if b then τ k else starRingEnd ℂ (τ k)))
    rw [← hprod]
    have hterm : (∏ k : Fin 4, ∑ b : Bool, α k (t k) b *
        (if s k = 0 then (1 : ℂ) else if b then τ k else starRingEnd ℂ (τ k))) =
        ∏ k : Fin 4, (if s k = t k then (1 : ℂ) else 0) :=
      Finset.prod_congr rfl fun k _ ↦ hα_orth k (t k) (s k)
    rw [hterm]
    by_cases hst : s = t
    · subst hst; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hst]
      have hex : ∃ k : Fin 4, s k ≠ t k := by
        by_contra h; push Not at h; exact hst (funext h)
      rcases hex with ⟨k, hk⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  rw [hsingle]
  exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

/-- Helper: expansion of the complexification of `mixedQuadMap` on `mixedHodgeBasis τ f`. -/
private lemma mixedQuadMap_baseChange_hodgeBasis_eq {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ) (f : Fin 4 → Bool) :
    LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)
      ((coordComplexEquiv 4).symm (mixedHodgeBasis τ f)) =
    smoothProjective_complexExternalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
      (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
      (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
      (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1
        (complexificationMap _ (B₀ 0) +
          (if f 0 then τ 0 else starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1))
        (complexificationMap _ (B₁ 0) +
          (if f 1 then τ 1 else starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)))
      (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1
        (complexificationMap _ (B₂ 0) +
          (if f 2 then τ 2 else starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1))
        (complexificationMap _ (B₃ 0) +
          (if f 3 then τ 3 else starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1))) := by
  let c0 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 0 then τ 0 else starRingEnd ℂ (τ 0)
  let c1 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 1 then τ 1 else starRingEnd ℂ (τ 1)
  let c2 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 2 then τ 2 else starRingEnd ℂ (τ 2)
  let c3 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 3 then τ 3 else starRingEnd ℂ (τ 3)
  let w0 := complexificationMap _ (B₀ 0) + c0 1 • complexificationMap _ (B₀ 1)
  let w1 := complexificationMap _ (B₁ 0) + c1 1 • complexificationMap _ (B₁ 1)
  let w2 := complexificationMap _ (B₂ 0) + c2 1 • complexificationMap _ (B₂ 1)
  let w3 := complexificationMap _ (B₃ 0) + c3 1 • complexificationMap _ (B₃ 1)
  have hce1 : ∀ {X Y : Scheme.{u}} {d₁ d₂ a b : ℕ}
      {tX : X ⟶ SpecComplex.{u}} {tY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d₁ tX] [SmoothOfRelativeDimension d₂ tY]
      [IsProjectiveOverSpecC tX] [IsProjectiveOverSpecC tY]
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints tX)) a)
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints tY)) b),
      smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂) (toSpecX := tX) (toSpecY := tY)
        a b (complexificationMap _ x) (complexificationMap _ y) =
      complexificationMap _ (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := tX) (toSpecY := tY) a b x y) := by
    intro X Y d₁ d₂ a b tX tY _ _ _ _ x y
    change smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂) (toSpecX := tX)
        (toSpecY := tY) a b ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] y) =
      (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := tX) (toSpecY := tY) a b x y
    dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    rw [complexSingularCupProduct_tmul, mul_one]
  change _ = smoothProjective_complexExternalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
    (toSpecX := fiberProdToSpecC toSpec0 toSpec1) (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
    (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 w0 w1)
    (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 w2 w3)
  have hL : ∀ w : CoordTensorC 4,
      LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)
        ((coordComplexEquiv 4).symm w) =
      ∑ s : Fin 4 → Fin 2, w s • complexificationMap _
        (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 (B₀ (s 0)) (B₁ (s 1)))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 (B₂ (s 2)) (B₃ (s 3)))) := by
    intro w
    have hw : w = ∑ s : Fin 4 → Fin 2, w s • Pi.single s (1 : ℂ) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hsingle : ∀ s : Fin 4 → Fin 2,
        (coordComplexEquiv 4).symm (Pi.single s (1 : ℂ)) =
          (1 : ℂ) ⊗ₜ[ℚ] (Pi.single s (1 : ℚ) : CoordTensor 4) := fun s ↦ by
      apply (coordComplexEquiv 4).injective
      rw [(coordComplexEquiv 4).apply_symm_apply]
      ext t
      rw [coordComplexEquiv_tmul, one_mul]
      by_cases h : t = s <;> simp [h]
    conv_lhs => rw [hw]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, hsingle s, LinearMap.baseChange_tmul]
    congr 1
    dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single s]
    · simp only [Pi.single_eq_same, one_smul]; rfl
    · intro t _ ht; simp only [Pi.single_eq_of_ne ht, zero_smul]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hL]
  have hR0 : w0 = ∑ a : Fin 2, c0 a • complexificationMap _ (B₀ a) := by
    rw [Fin.sum_univ_two]; dsimp only [w0, c0]; simp
  have hR1 : w1 = ∑ a : Fin 2, c1 a • complexificationMap _ (B₁ a) := by
    rw [Fin.sum_univ_two]; dsimp only [w1, c1]; simp
  have hR2 : w2 = ∑ a : Fin 2, c2 a • complexificationMap _ (B₂ a) := by
    rw [Fin.sum_univ_two]; dsimp only [w2, c2]; simp
  have hR3 : w3 = ∑ a : Fin 2, c3 a • complexificationMap _ (B₃ a) := by
    rw [Fin.sum_univ_two]; dsimp only [w3, c3]; simp
  have hR01 : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 w0 w1 =
      ∑ a₁ : Fin 2, ∑ a₀ : Fin 2, c1 a₁ • c0 a₀ • complexificationMap _
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 (B₀ a₀) (B₁ a₁)) := by
    rw [hR0, hR1]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, hce1]
  have hR23 : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 w2 w3 =
      ∑ a₃ : Fin 2, ∑ a₂ : Fin 2, c3 a₃ • c2 a₂ • complexificationMap _
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 (B₂ a₂) (B₃ a₃)) := by
    rw [hR2, hR3]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, hce1]
  rw [hR01, hR23]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, hce1]
  let e : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun s ↦ (s 3, s 2, s 1, s 0)
      invFun := fun p ↦ ![p.2.2.2, p.2.2.1, p.2.1, p.1]
      left_inv := fun s ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  refine (Fintype.sum_equiv e _ (fun p ↦
    (c3 p.1 * c2 p.2.1 * c1 p.2.2.1 * c0 p.2.2.2) • complexificationMap _
      (smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
        (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 (B₀ p.2.2.2) (B₁ p.2.2.1))
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 (B₂ p.2.1) (B₃ p.1))))
    (fun s ↦ by
      dsimp only [mixedHodgeBasis, e, Equiv.coe_fn_mk, c0, c1, c2, c3]
      congr 1; rw [Fin.prod_univ_four]; ring)).trans ?_
  simp only [Fintype.sum_prod_type, mul_smul]

/-- Helper: the complexification of `mixedQuadMap` maps each vector `mixedHodgeBasis τ f`
into `H^{r(f), 4 - r(f)}((E₀ × E₁) × (E₂ × E₃))`! -/
private lemma mixedQuadMap_baseChange_hodgeBasis {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ)
    (h10 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + τ 0 • complexificationMap _ (B₀ 1)})
    (h00 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + (starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1)})
    (h11 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + τ 1 • complexificationMap _ (B₁ 1)})
    (h01 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + (starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)})
    (h12 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + τ 2 • complexificationMap _ (B₂ 1)})
    (h02 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + (starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1)})
    (h13 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + τ 3 • complexificationMap _ (B₃ 1)})
    (h03 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + (starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1)})
    (f : Fin 4 → Bool) :
    LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)
        ((coordComplexEquiv 4).symm (mixedHodgeBasis τ f)) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) 4).hodgePiece
        ((Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card : ℤ) := by
  let c0 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 0 then τ 0 else starRingEnd ℂ (τ 0)
  let c1 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 1 then τ 1 else starRingEnd ℂ (τ 1)
  let c2 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 2 then τ 2 else starRingEnd ℂ (τ 2)
  let c3 : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else if f 3 then τ 3 else starRingEnd ℂ (τ 3)
  let w0 := complexificationMap _ (B₀ 0) + c0 1 • complexificationMap _ (B₀ 1)
  let w1 := complexificationMap _ (B₁ 0) + c1 1 • complexificationMap _ (B₁ 1)
  let w2 := complexificationMap _ (B₂ 0) + c2 1 • complexificationMap _ (B₂ 1)
  let w3 := complexificationMap _ (B₃ 0) + c3 1 • complexificationMap _ (B₃ 1)
  let r0 : ℤ := if f 0 then 1 else 0
  let r1 : ℤ := if f 1 then 1 else 0
  let r2 : ℤ := if f 2 then 1 else 0
  let r3 : ℤ := if f 3 then 1 else 0
  have hcard : ((Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card : ℤ) =
      (r0 + r1) + (r2 + r3) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    dsimp only [r0, r1, r2, r3]
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> norm_num
  have heq_ext :
      LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)
        ((coordComplexEquiv 4).symm (mixedHodgeBasis τ f)) =
      smoothProjective_complexExternalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
        (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
        (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 w0 w1)
        (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 w2 w3) :=
    mixedQuadMap_baseChange_hodgeBasis_eq toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ τ f
  have hw0 : w0 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece r0 := by
    cases hf0 : f 0 <;> dsimp only [w0, c0, r0] <;> simp only [hf0, Bool.false_eq_true, ↓reduceIte,
      one_ne_zero]
    · rw [h00]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
        rfl
    · rw [h10]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
        rfl
  have hw1 : w1 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece r1 := by
    cases hf1 : f 1 <;> dsimp only [w1, c1, r1] <;> simp only [hf1, Bool.false_eq_true, ↓reduceIte,
      one_ne_zero]
    · rw [h01]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
        rfl
    · rw [h11]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
        rfl
  have hw2 : w2 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece r2 := by
    cases hf2 : f 2 <;> dsimp only [w2, c2, r2] <;> simp only [hf2, Bool.false_eq_true, ↓reduceIte,
      one_ne_zero]
    · rw [h02]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
        rfl
    · rw [h12]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
        rfl
  have hw3 : w3 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece r3 := by
    cases hf3 : f 3 <;> dsimp only [w3, c3, r3] <;> simp only [hf3, Bool.false_eq_true, ↓reduceIte,
      one_ne_zero]
    · rw [h03]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
        rfl
    · rw [h13]
      exact Submodule.subset_span
        (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
        rfl
  have hw01 : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) 1 1 w0 w1 ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
        (toSpecC := fiberProdToSpecC toSpec0 toSpec1) 2).hodgePiece (r0 + r1) := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec0) (toSpecY := toSpec1) (k := 2) (r := r0 + r1)]
    refine Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec0 toSpec1))) 2)) ⟨1, by omega⟩
      (Submodule.mem_iSup_of_mem
        (M := Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec0 toSpec1))) 2)) r0
        (Submodule.subset_span ⟨w0, hw0, w1, by rwa [show (r0 + r1) - r0 = r1 by omega], ?_⟩))
    change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ) (M := _)) _
    rw [LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hw23 : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec2) (toSpecY := toSpec3) 1 1 w2 w3 ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
        (toSpecC := fiberProdToSpecC toSpec2 toSpec3) 2).hodgePiece (r2 + r3) := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpec2) (toSpecY := toSpec3) (k := 2) (r := r2 + r3)]
    refine Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec2 toSpec3))) 2)) ⟨1, by omega⟩
      (Submodule.mem_iSup_of_mem
        (M := Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpec2 toSpec3))) 2)) r2
        (Submodule.subset_span ⟨w2, hw2, w3, by rwa [show (r2 + r3) - r2 = r3 by omega], ?_⟩))
    change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ) (M := _)) _
    rw [LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  rw [heq_ext, hcard, smoothProjective_kunneth_hodgePiece_eq (d₁ := 1 + 1) (d₂ := 1 + 1)
    (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
    (toSpecY := fiberProdToSpecC toSpec2 toSpec3) (k := 4) (r := (r0 + r1) + (r2 + r3))]
  refine Submodule.mem_iSup_of_mem
    (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)))) 4)) ⟨2, by omega⟩
    (Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)))) 4)) (r0 + r1)
      (Submodule.subset_span ⟨_, hw01, _,
        by rwa [show ((r0 + r1) + (r2 + r3)) - (r0 + r1) = r2 + r3 by omega], ?_⟩))
  change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ) (M := _)) _
  rw [LinearMap.baseChange_id, LinearMap.id_apply]; rfl

/-- Helper: if `mixedQuadMap c` is a `(2, 2)`-Hodge class, then `c ∈ mixedHodgeClasses τ`! -/
private lemma mixedQuadMap_mem_mixedHodgeClasses_of_hodge {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ) (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k))
    (h10 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + τ 0 • complexificationMap _ (B₀ 1)})
    (h00 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + (starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1)})
    (h11 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + τ 1 • complexificationMap _ (B₁ 1)})
    (h01 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + (starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)})
    (h12 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + τ 2 • complexificationMap _ (B₂ 1)})
    (h02 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + (starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1)})
    (h13 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + τ 3 • complexificationMap _ (B₃ 1)})
    (h03 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + (starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1)})
    {c : CoordTensor 4}
    (hc : mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ c ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := (1 + 1) + (1 + 1))
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) 2).hodgeClasses) :
    c ∈ mixedHodgeClasses τ := by
  have hmem_top : (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ (Set.range (mixedHodgeBasis τ)) := by
    rw [mixedHodgeBasis_span_top hτ]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_top
  rcases hmem_top with ⟨coeff, hcoeff⟩
  let Φ : CoordTensorC 4 →ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)))) 4) :=
    (LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)).comp
      (coordComplexEquiv 4).symm.toLinearMap
  have hΦ_inj : Function.Injective Φ := by
    obtain ⟨L, hL⟩ := mixedQuadMap_exists_leftInverse toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃
    intro x y hxy
    have h1 := congrArg (LinearMap.baseChange ℂ L) hxy
    dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hL,
      LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.id_apply] at h1
    exact (coordComplexEquiv 4).symm.injective h1
  have hΦ_rat : Φ (fun s ↦ (c s : ℂ)) =
      complexificationMap _ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ c) := by
    have hsymm : (coordComplexEquiv 4).symm (fun s ↦ (c s : ℂ)) = (1 : ℂ) ⊗ₜ[ℚ] c := by
      apply (coordComplexEquiv 4).injective
      rw [(coordComplexEquiv 4).apply_symm_apply]
      ext s
      rw [coordComplexEquiv_tmul, one_mul]
    dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hsymm, LinearMap.baseChange_tmul]; rfl
  let V₄ := smoothProjective_canonicalPureHodgeStructure (d := (1 + 1) + (1 + 1))
    (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
      (fiberProdToSpecC toSpec2 toSpec3)) 4
  let part (r : ℕ) : CoordTensorC 4 :=
    ∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Bool ↦
      (Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card = r),
      coeff f • mixedHodgeBasis τ f
  have hpart_mem : ∀ r : ℕ, Φ (part r) ∈ V₄.hodgePiece (r : ℤ) := fun r ↦ by
    dsimp only [part]; rw [map_sum]
    refine Submodule.sum_mem _ fun f hf ↦ ?_
    rw [Finset.mem_filter] at hf
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hb := mixedQuadMap_baseChange_hodgeBasis toSpec0 toSpec1 toSpec2 toSpec3
      B₀ B₁ B₂ B₃ τ h10 h00 h11 h01 h12 h02 h13 h03 f
    rwa [hf.2] at hb
  have hsum_parts : (fun s ↦ (c s : ℂ)) = part 0 + part 1 + part 2 + part 3 + part 4 := by
    rw [← hcoeff]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 4 → Bool)))
      (t := (Finset.univ : Finset (Fin 5)))
      (g := fun f : Fin 4 → Bool ↦
        (⟨(Finset.univ.filter (fun k : Fin 4 ↦ f k = true)).card, by
          have := Finset.card_le_univ (Finset.univ.filter (fun k : Fin 4 ↦ f k = true))
          simp only [Fintype.card_fin] at this; omega⟩ : Fin 5))
      (fun _ _ ↦ Finset.mem_univ _) (fun f ↦ coeff f • mixedHodgeBasis τ f)
    rw [← hfib, Fin.sum_univ_five]
    dsimp only [part]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      ?_ ?_) ?_) ?_) ?_ <;>
      refine Finset.sum_congr (by ext f; simp [Fin.ext_iff]) fun _ _ ↦ rfl
  have hΦ_eq : Φ (part 2) = Φ (fun s ↦ (c s : ℂ)) := by
    have hdiff : Φ (part 2) - Φ (fun s ↦ (c s : ℂ)) =
        -(Φ (part 0) + Φ (part 1) + Φ (part 3) + Φ (part 4)) := by
      rw [hsum_parts, map_add, map_add, map_add, map_add]; abel
    have hL_in : Φ (part 2) - Φ (fun s ↦ (c s : ℂ)) ∈ V₄.hodgePiece 2 := by
      refine Submodule.sub_mem _ (hpart_mem 2) ?_
      rw [hΦ_rat]; exact hc
    have hR_in : -(Φ (part 0) + Φ (part 1) + Φ (part 3) + Φ (part 4)) ∈
        ⨆ (j : ℤ) (_ : j ≠ 2), V₄.hodgePiece j := by
      refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_
        ?_) ?_) ?_)
      · exact Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (0 : ℤ)
          (Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (by omega) (hpart_mem 0))
      · exact Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (1 : ℤ)
          (Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (by omega) (hpart_mem 1))
      · exact Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (3 : ℤ)
          (Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (by omega) (hpart_mem 3))
      · exact Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (4 : ℤ)
          (Submodule.mem_iSup_of_mem (M := Complexification V₄.carrier) (by omega) (hpart_mem 4))
    have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V₄.isInternal).1
    have h0 : Φ (part 2) - Φ (fun s ↦ (c s : ℂ)) = 0 :=
      Submodule.disjoint_def.mp (hind (2 : ℤ)) _ hL_in (hdiff ▸ hR_in)
    exact sub_eq_zero.mp h0
  have hpart2_eq : (fun s ↦ (c s : ℂ)) = part 2 := (hΦ_inj hΦ_eq).symm
  change (fun s ↦ (c s : ℂ)) ∈ Submodule.span ℂ _
  rw [hpart2_eq]
  refine Submodule.sum_mem _ fun f hf ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_filter] at hf
  exact Submodule.subset_span ⟨f, hf.2, rfl⟩

/-- Helper: if `c ∈ mixedPairingSpan τ`, then `mixedQuadMap c ∈ Alg²((E₀ × E₁) × (E₂ × E₃))`! -/
private lemma mixedQuadMap_mem_alg_of_pairingSpan {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ)
    (h10 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + τ 0 • complexificationMap _ (B₀ 1)})
    (h00 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + (starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1)})
    (h11 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + τ 1 • complexificationMap _ (B₁ 1)})
    (h01 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + (starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)})
    (h12 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + τ 2 • complexificationMap _ (B₂ 1)})
    (h02 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + (starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1)})
    (h13 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + τ 3 • complexificationMap _ (B₃ 1)})
    (h03 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + (starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1)})
    {c : CoordTensor 4} (hc : c ∈ mixedPairingSpan τ) :
    mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ c ∈
      canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) 2 := by
  have h12_eq : ∀ {F₀ F₁ F₂ F₃ : Scheme.{u}}
      (t0 : F₀ ⟶ SpecComplex.{u}) (t1 : F₁ ⟶ SpecComplex.{u})
      (t2 : F₂ ⟶ SpecComplex.{u}) (t3 : F₃ ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 1 t0] [IsProjectiveOverSpecC t0]
      [SmoothOfRelativeDimension 1 t1] [IsProjectiveOverSpecC t1]
      [SmoothOfRelativeDimension 1 t2] [IsProjectiveOverSpecC t2]
      [SmoothOfRelativeDimension 1 t3] [IsProjectiveOverSpecC t3]
      (C₀ : Module.Basis (Fin 2) ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints t0)) 1))
      (C₁ : Module.Basis (Fin 2) ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints t1)) 1))
      (C₂ : Module.Basis (Fin 2) ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints t2)) 1))
      (C₃ : Module.Basis (Fin 2) ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints t3)) 1))
      (u v : CoordTensor 2),
      smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC t0 t1) (toSpecY := fiberProdToSpecC t2 t3) 2 2
        (mixedPairMap t0 t1 C₀ C₁ u) (mixedPairMap t2 t3 C₂ C₃ v) =
      mixedQuadMap t0 t1 t2 t3 C₀ C₁ C₂ C₃ (fun s ↦ u ![s 0, s 1] * v ![s 2, s 3]) := by
    intro F₀ F₁ F₂ F₃ t0 t1 t2 t3 _ _ _ _ _ _ _ _ C₀ C₁ C₂ C₃ u v
    dsimp only [mixedPairMap, mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    let e : (Fin 4 → Fin 2) ≃ (Fin 2 → Fin 2) × (Fin 2 → Fin 2) :=
      { toFun := fun s ↦ (![s 2, s 3], ![s 0, s 1])
        invFun := fun p ↦ ![p.2 0, p.2 1, p.1 0, p.1 1]
        left_inv := fun s ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ by
          ext i <;> fin_cases i <;> rfl }
    symm
    refine (Fintype.sum_equiv e _ (fun p ↦ (v p.1 * u p.2) •
      smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC t0 t1) (toSpecY := fiberProdToSpecC t2 t3) 2 2
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := t0) (toSpecY := t1)
          1 1 (C₀ (p.2 0)) (C₁ (p.2 1)))
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := t2) (toSpecY := t3)
          1 1 (C₂ (p.1 0)) (C₃ (p.1 1))))
      (fun s ↦ by dsimp only [e, Equiv.coe_fn_mk]; rw [mul_comm]; rfl)).trans ?_
    simp only [Fintype.sum_prod_type, mul_smul]
  have hP12 : ∀ z ∈ mixedPairing12 τ,
      mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ z ∈
        canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) 2 := by
    intro z hz
    refine Submodule.span_induction (p := fun w _ ↦
        mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ w ∈
          canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
            (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
              (fiberProdToSpecC toSpec2 toSpec3)) 2)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hz
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [← h12_eq]
    exact externalProd_mem_canonicalAlgebraicClasses (d₁ := 1 + 1) (d₂ := 1 + 1)
      (toSpecX := fiberProdToSpecC toSpec0 toSpec1) (toSpecY := fiberProdToSpecC toSpec2 toSpec3)
      (p := 1) (q := 1)
      (mixedPairMap_mem_hodge_and_alg toSpec0 toSpec1 B₀ B₁ (τ 0) (τ 1) h10 h00 h11 h01 hu)
      (mixedPairMap_mem_hodge_and_alg toSpec2 toSpec3 B₂ B₃ (τ 2) (τ 3) h12 h02 h13 h03 hv)
  have hP13 : ∀ z ∈ mixedPairing13 τ,
      mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ z ∈
        canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) 2 := by
    intro z hz
    refine Submodule.span_induction (p := fun w _ ↦
        mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ w ∈
          canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
            (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
              (fiberProdToSpecC toSpec2 toSpec3)) 2)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hz
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have halgR : mixedQuadMap toSpec0 toSpec2 toSpec1 toSpec3 B₀ B₂ B₁ B₃
        (fun t ↦ u ![t 0, t 1] * v ![t 2, t 3]) ∈
        canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
            (fiberProdToSpecC toSpec1 toSpec3)) 2 := by
      rw [← h12_eq]
      exact externalProd_mem_canonicalAlgebraicClasses (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec2) (toSpecY := fiberProdToSpecC toSpec1 toSpec3)
        (p := 1) (q := 1)
        (mixedPairMap_mem_hodge_and_alg toSpec0 toSpec2 B₀ B₂ (τ 0) (τ 2) h10 h00 h12 h02 hu)
        (mixedPairMap_mem_hodge_and_alg toSpec1 toSpec3 B₁ B₃ (τ 1) (τ 3) h11 h01 h13 h03 hv)
    have hpb := mixedFourfoldSwap23_pullback_mem_alg toSpec0 toSpec1 toSpec2 toSpec3 2 _ halgR
    have hpb_eq :
        smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec2)
            (fiberProdToSpecC toSpec1 toSpec3))
          (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec2 toSpec3)
          (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec2 toSpec3) 4
          (mixedQuadMap toSpec0 toSpec2 toSpec1 toSpec3 B₀ B₂ B₁ B₃
            (fun t ↦ u ![t 0, t 1] * v ![t 2, t 3])) =
        -mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃
          (fun s ↦ u ![s 0, s 2] * v ![s 1, s 3]) := by
      dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, ← Finset.sum_neg_distrib]
      let e : (Fin 4 → Fin 2) ≃ (Fin 4 → Fin 2) :=
        Equiv.arrowCongr (Equiv.swap (1 : Fin 4) 2) (Equiv.refl (Fin 2))
      rw [Fintype.sum_equiv e _ (fun s ↦ -(u ![s 0, s 2] * v ![s 1, s 3]) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec0)
            (toSpecY := toSpec1) 1 1 (B₀ (s 0)) (B₁ (s 1)))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec2)
            (toSpecY := toSpec3) 1 1 (B₂ (s 2)) (B₃ (s 3))))]
      · simp only [neg_smul]
      · intro t
        rw [map_smul]
        have hq := mixedFourfoldSwap23_pullback_quadExt toSpec0 toSpec1 toSpec2 toSpec3
          1 1 1 1 (B₀ (t 0)) (B₁ (t 2)) (B₂ (t 1)) (B₃ (t 3))
        have hcid : ∀ (w : RationalSingularCohomology (TopCat.of (ComplexPoints
            (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
              (fiberProdToSpecC toSpec2 toSpec3)))) 4),
            cohomCast (rfl : (1 + 1) + (1 + 1) = (1 + 1) + (1 + 1)) w = w := fun _ ↦ rfl
        rw [hcid] at hq
        have hsign : ((-1 : ℚ) ^ (1 * 1)) = -1 := by norm_num
        rw [hsign, neg_one_smul] at hq
        rw [hq]
        have he0 : e t 0 = t 0 := rfl
        have he1 : e t 1 = t 2 := rfl
        have he2 : e t 2 = t 1 := rfl
        have he3 : e t 3 = t 3 := rfl
        rw [he0, he1, he2, he3, smul_neg, neg_smul]
    rw [hpb_eq] at hpb
    simpa using Submodule.neg_mem _ hpb
  have hP14 : ∀ z ∈ mixedPairing14 τ,
      mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ z ∈
        canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) 2 := by
    intro z hz
    refine Submodule.span_induction (p := fun w _ ↦
        mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃ w ∈
          canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
            (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
              (fiberProdToSpecC toSpec2 toSpec3)) 2)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) hz
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have halgR : mixedQuadMap toSpec0 toSpec3 toSpec1 toSpec2 B₀ B₃ B₁ B₂
        (fun t ↦ u ![t 0, t 1] * v ![t 2, t 3]) ∈
        canonicalAlgebraicClasses ((1 + 1) + (1 + 1))
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec3)
            (fiberProdToSpecC toSpec1 toSpec2)) 2 := by
      rw [← h12_eq]
      exact externalProd_mem_canonicalAlgebraicClasses (d₁ := 1 + 1) (d₂ := 1 + 1)
        (toSpecX := fiberProdToSpecC toSpec0 toSpec3) (toSpecY := fiberProdToSpecC toSpec1 toSpec2)
        (p := 1) (q := 1)
        (mixedPairMap_mem_hodge_and_alg toSpec0 toSpec3 B₀ B₃ (τ 0) (τ 3) h10 h00 h13 h03 hu)
        (mixedPairMap_mem_hodge_and_alg toSpec1 toSpec2 B₁ B₂ (τ 1) (τ 2) h11 h01 h12 h02 hv)
    have hpb1 := mixedFourfoldSwap23_pullback_mem_alg toSpec0 toSpec1 toSpec3 toSpec2 2 _ halgR
    have hpb1_eq :
        smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec3 toSpec2))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec3)
            (fiberProdToSpecC toSpec1 toSpec2))
          (mixedFourfoldSwap23 toSpec0 toSpec1 toSpec3 toSpec2)
          (mixedFourfoldSwap23_comm toSpec0 toSpec1 toSpec3 toSpec2) 4
          (mixedQuadMap toSpec0 toSpec3 toSpec1 toSpec2 B₀ B₃ B₁ B₂
            (fun t ↦ u ![t 0, t 1] * v ![t 2, t 3])) =
        -mixedQuadMap toSpec0 toSpec1 toSpec3 toSpec2 B₀ B₁ B₃ B₂
          (fun s ↦ u ![s 0, s 2] * v ![s 1, s 3]) := by
      dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, ← Finset.sum_neg_distrib]
      let e : (Fin 4 → Fin 2) ≃ (Fin 4 → Fin 2) :=
        Equiv.arrowCongr (Equiv.swap (1 : Fin 4) 2) (Equiv.refl (Fin 2))
      rw [Fintype.sum_equiv e _ (fun s ↦ -(u ![s 0, s 2] * v ![s 1, s 3]) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec3 toSpec2) 2 2
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec0)
            (toSpecY := toSpec1) 1 1 (B₀ (s 0)) (B₁ (s 1)))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec3)
            (toSpecY := toSpec2) 1 1 (B₃ (s 2)) (B₂ (s 3))))]
      · simp only [neg_smul]
      · intro t
        rw [map_smul]
        have hq := mixedFourfoldSwap23_pullback_quadExt toSpec0 toSpec1 toSpec3 toSpec2
          1 1 1 1 (B₀ (t 0)) (B₁ (t 2)) (B₃ (t 1)) (B₂ (t 3))
        have hcid : ∀ (w : RationalSingularCohomology (TopCat.of (ComplexPoints
            (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
              (fiberProdToSpecC toSpec3 toSpec2)))) 4),
            cohomCast (rfl : (1 + 1) + (1 + 1) = (1 + 1) + (1 + 1)) w = w := fun _ ↦ rfl
        rw [hcid] at hq
        have hsign : ((-1 : ℚ) ^ (1 * 1)) = -1 := by norm_num
        rw [hsign, neg_one_smul] at hq
        rw [hq]
        have he0 : e t 0 = t 0 := rfl
        have he1 : e t 1 = t 2 := rfl
        have he2 : e t 2 = t 1 := rfl
        have he3 : e t 3 = t 3 := rfl
        rw [he0, he1, he2, he3, smul_neg, neg_smul]
    rw [hpb1_eq] at hpb1
    have hpb2 := mixedFourfoldSwap34_pullback_mem_alg toSpec0 toSpec1 toSpec2 toSpec3 2 _ hpb1
    have hpb2_eq :
        smoothProjective_pullback (d₁ := (1 + 1) + (1 + 1)) (d₂ := (1 + 1) + (1 + 1))
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec3 toSpec2))
          (mixedFourfoldSwap34 toSpec0 toSpec1 toSpec2 toSpec3)
          (mixedFourfoldSwap34_comm toSpec0 toSpec1 toSpec2 toSpec3) 4
          (-mixedQuadMap toSpec0 toSpec1 toSpec3 toSpec2 B₀ B₁ B₃ B₂
            (fun s ↦ u ![s 0, s 2] * v ![s 1, s 3])) =
        mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃
          (fun s ↦ u ![s 0, s 3] * v ![s 1, s 2]) := by
      rw [map_neg]
      dsimp only [mixedQuadMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, ← Finset.sum_neg_distrib]
      let e : (Fin 4 → Fin 2) ≃ (Fin 4 → Fin 2) :=
        Equiv.arrowCongr (Equiv.swap (2 : Fin 4) 3) (Equiv.refl (Fin 2))
      rw [Fintype.sum_equiv e _ (fun s ↦ (u ![s 0, s 3] * v ![s 1, s 2]) •
        smoothProjective_externalProd (d₁ := 1 + 1) (d₂ := 1 + 1)
          (toSpecX := fiberProdToSpecC toSpec0 toSpec1)
          (toSpecY := fiberProdToSpecC toSpec2 toSpec3) 2 2
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec0)
            (toSpecY := toSpec1) 1 1 (B₀ (s 0)) (B₁ (s 1)))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpec2)
            (toSpecY := toSpec3) 1 1 (B₂ (s 2)) (B₃ (s 3))))]
      intro t
      rw [map_smul]
      have hq := mixedFourfoldSwap34_pullback_quadExt toSpec0 toSpec1 toSpec2 toSpec3
        1 1 1 1 (B₀ (t 0)) (B₁ (t 1)) (B₂ (t 3)) (B₃ (t 2))
      have hcid : ∀ (w : RationalSingularCohomology (TopCat.of (ComplexPoints
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)))) 4),
          cohomCast (rfl : (1 + 1) + (1 + 1) = (1 + 1) + (1 + 1)) w = w := fun _ ↦ rfl
      rw [hcid] at hq
      have hsign : ((-1 : ℚ) ^ (1 * 1)) = -1 := by norm_num
      rw [hsign, neg_one_smul] at hq
      rw [hq]
      have he0 : e t 0 = t 0 := rfl
      have he1 : e t 1 = t 1 := rfl
      have he2 : e t 2 = t 3 := rfl
      have he3 : e t 3 = t 2 := rfl
      rw [he0, he1, he2, he3, smul_neg, neg_neg]
    rwa [hpb2_eq] at hpb2
  rcases Submodule.mem_sup.mp hc with ⟨c123, hc123, c14, hc14, rfl⟩
  rcases Submodule.mem_sup.mp hc123 with ⟨c12, hc12, c13, hc13, rfl⟩
  rw [map_add, map_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hP12 c12 hc12) (hP13 c13 hc13)) (hP14 c14 hc14)

/-- Helper: independence of the `SmoothOfRelativeDimension` instance on an abstract scheme (`hodgeClasses`). -/
private lemma smooth_cast_hodgeClasses {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] {a b p : ℕ} (hab : a = b)
    {h₁ : SmoothOfRelativeDimension a toSpecX} {h₂ : SmoothOfRelativeDimension b toSpecX}
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hx : x ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ a _ h₁ _ p).hodgeClasses) :
    x ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ b _ h₂ _ p).hodgeClasses := by
  subst hab; rw [Subsingleton.elim h₂ h₁]; exact hx

/-- Helper: independence of the `SmoothOfRelativeDimension` instance on an abstract scheme (`Alg`). -/
private lemma smooth_cast_alg {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] {a b p : ℕ} (hab : a = b)
    {h₁ : SmoothOfRelativeDimension a toSpecX} {h₂ : SmoothOfRelativeDimension b toSpecX}
    {x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hx : x ∈ @canonicalAlgebraicClasses _ a _ h₁ _ p) :
    x ∈ @canonicalAlgebraicClasses _ b _ h₂ _ p := by
  subst hab; rw [Subsingleton.elim h₂ h₁]; exact hx

/-- Helper: independence of the `SmoothOfRelativeDimension` instance on an abstract scheme (`hodgePiece`). -/
private lemma smooth_cast_hodgePiece {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] {a b k : ℕ} {r : ℤ} (hab : a = b)
    {h₁ : SmoothOfRelativeDimension a toSpecX} {h₂ : SmoothOfRelativeDimension b toSpecX}
    {z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)}
    (hz : z ∈ (@smoothProjective_canonicalPureHodgeStructure _ a _ h₁ _ k).hodgePiece r) :
    z ∈ (@smoothProjective_canonicalPureHodgeStructure _ b _ h₂ _ k).hodgePiece r := by
  subst hab; rw [Subsingleton.elim h₂ h₁]; exact hz

/-- Helper: mixed 4-fold Clay Hodge over abstract bases `B₀..B₃` and periods `τ`. -/
private lemma ellipticFourfold_mixed_clayHodge_of_bases_clay {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ) (hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k))
    (h10 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + τ 0 • complexificationMap _ (B₀ 1)})
    (h00 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + (starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1)})
    (h11 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + τ 1 • complexificationMap _ (B₁ 1)})
    (h01 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + (starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)})
    (h12 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + τ 2 • complexificationMap _ (B₂ 1)})
    (h02 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + (starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1)})
    (h13 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + τ 3 • complexificationMap _ (B₃ 1)})
    (h03 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + (starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1)}) :
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) := by
  refine (mixedEllipticFourfold_clayHodge_iff_H1111 toSpec0 toSpec1 toSpec2 toSpec3).mpr ?_
  intro α hα
  have hmem_ran : α ∈ LinearMap.range
      (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃) := by
    rw [mixedQuadMap_range_eq_H1111 toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃]
    exact hα.1
  rcases hmem_ran with ⟨c, rfl⟩
  have hc_hdg : c ∈ mixedHodgeClasses τ :=
    mixedQuadMap_mem_mixedHodgeClasses_of_hodge toSpec0 toSpec1 toSpec2 toSpec3
      B₀ B₁ B₂ B₃ τ hτ h10 h00 h11 h01 h12 h02 h13 h03
      (smooth_cast_hodgeClasses (a := 4) (b := (1 + 1) + (1 + 1)) rfl hα.2)
  have hc_pair : c ∈ mixedPairingSpan τ :=
    (weightOne_dimTwo_fourGeneral_hodge_eq_pairings τ hτ).le hc_hdg
  exact smooth_cast_alg (a := (1 + 1) + (1 + 1)) (b := 4) rfl
    (mixedQuadMap_mem_alg_of_pairingSpan toSpec0 toSpec1 toSpec2 toSpec3
      B₀ B₁ B₂ B₃ τ h10 h00 h11 h01 h12 h02 h13 h03 hc_pair)

/-- Helper: `H^{4,0} ≠ ⊥` over abstract bases `B₀..B₃` and periods `τ`. -/
private lemma ellipticFourfold_mixed_clayHodge_of_bases_h40 {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (B₀ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1))
    (B₁ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1))
    (B₂ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1))
    (B₃ : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1))
    (τ : Fin 4 → ℂ)
    (h10 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + τ 0 • complexificationMap _ (B₀ 1)})
    (h00 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec0)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₀ 0) + (starRingEnd ℂ (τ 0)) • complexificationMap _ (B₀ 1)})
    (h11 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + τ 1 • complexificationMap _ (B₁ 1)})
    (h01 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec1)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₁ 0) + (starRingEnd ℂ (τ 1)) • complexificationMap _ (B₁ 1)})
    (h12 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + τ 2 • complexificationMap _ (B₂ 1)})
    (h02 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec2)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₂ 0) + (starRingEnd ℂ (τ 2)) • complexificationMap _ (B₂ 1)})
    (h13 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 1 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + τ 3 • complexificationMap _ (B₃ 1)})
    (h03 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpec3)
      1).hodgePiece 0 = Submodule.span ℂ
        {complexificationMap _ (B₃ 0) + (starRingEnd ℂ (τ 3)) • complexificationMap _ (B₃ 1)}) :
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) 4).hodgePiece 4 ≠ ⊥ := by
  intro hbot
  let z0 : Complexification (CoordTensor 4) :=
    (coordComplexEquiv 4).symm (mixedHodgeBasis τ (fun _ ↦ true))
  let z := LinearMap.baseChange ℂ (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃) z0
  have hm := mixedQuadMap_baseChange_hodgeBasis toSpec0 toSpec1 toSpec2 toSpec3
    B₀ B₁ B₂ B₃ τ h10 h00 h11 h01 h12 h02 h13 h03 (fun _ ↦ true)
  have hcard : (Finset.univ.filter (fun _ : Fin 4 ↦ true = true)).card = 4 := by
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hm
  have hz_zero : z = 0 := (Submodule.eq_bot_iff _).mp hbot z
    (smooth_cast_hodgePiece (a := (1 + 1) + (1 + 1)) (b := 4) rfl hm)
  have hz0_ne : z0 ≠ 0 := by
    intro h0z
    have h1z := congrArg (coordComplexEquiv 4) h0z
    rw [(coordComplexEquiv 4).apply_symm_apply, map_zero] at h1z
    have hval := congrFun h1z (fun _ : Fin 4 ↦ (0 : Fin 2))
    simp only [mixedHodgeBasis, Pi.zero_apply, Finset.prod_const_one, ↓reduceIte] at hval
    exact one_ne_zero hval
  have hbc_inj : Function.Injective (LinearMap.baseChange ℂ
      (mixedQuadMap toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃)) := by
    obtain ⟨L, hL⟩ := mixedQuadMap_exists_leftInverse toSpec0 toSpec1 toSpec2 toSpec3 B₀ B₁ B₂ B₃
    intro x y hxy
    have h1 := congrArg (LinearMap.baseChange ℂ L) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hL,
      LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.id_apply] at h1
    exact h1
  exact hz0_ne (hbc_inj (hz_zero.trans (map_zero _).symm))

/-- **FULL TATE–IMAI–MURASAKI THEOREM: ARBITRARY PRODUCT OF 4 ELLIPTIC CURVES IS UNCONDITIONALLY FULL CLAY HODGE
(`ellipticFourfold_mixed_clayHodge_unconditional`)**:
For **ANY 4 elliptic curves** `E₀, E₁, E₂, E₃ / Spec ℂ` (`finrank ℚ H¹(E_k) = 2` — CM or
non-CM, in **EVERY ONE** of the 5 isogeny partitions `(4), (3,1), (2,2), (2,1,1), (1,1,1,1)`!)
the 4-fold `(E₀ × E₁) × (E₂ × E₃)` satisfies:
1. Unconditional full 4-fold `SatisfiesClayHodgeConjecture 4`,
2. `H^{4, 0}((E₀ × E₁) × (E₂ × E₃)) ≠ ⊥` (non-uniruled!),
3. `¬ HasCohomologicalDiagonalDecomposition` (definitely has no diagonal decomposition!). -/
theorem ellipticFourfold_mixed_clayHodge_unconditional {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (hdim0 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1) = 2)
    (hdim1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1) = 2)
    (hdim2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1) = 2)
    (hdim3 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1) = 2) :
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4)
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) := by
  have heff : ∀ {E : Scheme.{u}} (tE : E ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 1 tE] [IsProjectiveOverSpecC tE],
      ∀ s : ℤ, s < 0 ∨ 1 < s →
        (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := tE) 1).hodgePiece s =
          ⊥ := by
    intro E tE _ _ s hs
    let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := tE) 1
    have hneg : ∀ q : ℤ, q < 0 → V.hodgePiece q = ⊥ := fun q hq ↦ by
      dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
        canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
      simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
    rcases hs with hlt | hgt
    · exact hneg s hlt
    · rw [Submodule.eq_bot_iff]; intro z hz
      have hzc := V.hodgeSymmetry s z hz
      rw [hneg ((1 : ℕ) - s) (by omega), Submodule.mem_bot] at hzc
      have h1' := congrArg (complexificationConj V.carrier) hzc
      rwa [complexificationConj_involutive, map_zero] at h1'
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpec0) 1
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpec1) 1
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpec2) 1
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpec3) 1
  let B₀ := Module.finBasisOfFinrankEq ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1) hdim0
  let B₁ := Module.finBasisOfFinrankEq ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1) hdim1
  let B₂ := Module.finBasisOfFinrankEq ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1) hdim2
  let B₃ := Module.finBasisOfFinrankEq ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1) hdim3
  obtain ⟨τ₀, hτ₀, h10, h00⟩ := weightOne_dimTwo_exists_tau_public _ (heff toSpec0) B₀
  obtain ⟨τ₁, hτ₁, h11, h01⟩ := weightOne_dimTwo_exists_tau_public _ (heff toSpec1) B₁
  obtain ⟨τ₂, hτ₂, h12, h02⟩ := weightOne_dimTwo_exists_tau_public _ (heff toSpec2) B₂
  obtain ⟨τ₃, hτ₃, h13, h03⟩ := weightOne_dimTwo_exists_tau_public _ (heff toSpec3) B₃
  let τ : Fin 4 → ℂ := ![τ₀, τ₁, τ₂, τ₃]
  have hτ : ∀ k : Fin 4, τ k ≠ starRingEnd ℂ (τ k) := fun k ↦ by
    fin_cases k <;> simpa [τ]
  have hτ0 : τ 0 = τ₀ := rfl
  have hτ1 : τ 1 = τ₁ := rfl
  have hτ2 : τ 2 = τ₂ := rfl
  have hτ3 : τ 3 = τ₃ := rfl
  have hClay := ellipticFourfold_mixed_clayHodge_of_bases_clay toSpec0 toSpec1 toSpec2 toSpec3
    B₀ B₁ B₂ B₃ τ hτ (by rw [hτ0]; exact h10) (by rw [hτ0]; exact h00)
    (by rw [hτ1]; exact h11) (by rw [hτ1]; exact h01)
    (by rw [hτ2]; exact h12) (by rw [hτ2]; exact h02)
    (by rw [hτ3]; exact h13) (by rw [hτ3]; exact h03)
  have h40 := ellipticFourfold_mixed_clayHodge_of_bases_h40 toSpec0 toSpec1 toSpec2 toSpec3
    B₀ B₁ B₂ B₃ τ (by rw [hτ0]; exact h10) (by rw [hτ0]; exact h00)
    (by rw [hτ1]; exact h11) (by rw [hτ1]; exact h01)
    (by rw [hτ2]; exact h12) (by rw [hτ2]; exact h02)
    (by rw [hτ3]; exact h13) (by rw [hτ3]; exact h03)
  exact ⟨hClay, h40,
    @not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot _ 4 _
      (@instSmoothOfRelativeDimension_fiberProd _ _ 2 2 _ _
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1))
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1))) _ h40⟩

/-- **CLAY HODGE FOR EVERY 4-FOLD DOMINATED BY / ISOGENOUS TO `(E₀ × E₁) × (E₂ × E₃)`
(`isogenous_to_mixedEllipticFourfold_clayHodge`)**:
**EVERY** smooth projective 4-fold `A⁴` admitting a dominant morphism
`(E₀ × E₁) × (E₂ × E₃) ⟶ A⁴` (`f_*(1) = deg • 1`, `deg ≠ 0`) from an arbitrary product of 4 elliptic curves
(in particular, every Abelian 4-fold isogenous to `E₀ × E₁ × E₂ × E₃` and smooth finite quotients!)
unconditionally satisfies full `SatisfiesClayHodgeConjecture 4 toSpecA`! -/
theorem isogenous_to_mixedEllipticFourfold_clayHodge {E₀ E₁ E₂ E₃ A : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (hdim0 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1) = 2)
    (hdim1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1) = 2)
    (hdim2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1) = 2)
    (hdim3 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1) = 2)
    {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecA] [IsProjectiveOverSpecC toSpecA]
    (f : fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1)
      (fiberProdToSpecC toSpec2 toSpec3) ⟶ A)
    (hf : f ≫ toSpecA = fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
      (fiberProdToSpecC toSpec2 toSpec3))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      letI : SmoothOfRelativeDimension 4
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3))))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecA))) :
    SatisfiesClayHodgeConjecture 4 toSpecA := by
  let _ : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  exact satisfiesClayHodgeConjecture_of_dominated f hf deg hdeg hdom
    (ellipticFourfold_mixed_clayHodge_unconditional toSpec0 toSpec1 toSpec2 toSpec3
      hdim0 hdim1 hdim2 hdim3).1

/-- **MIXED ELLIPTIC 4-FOLD × HODGE–TATE MONOID & BLOWUP CHAIN CLOSURE
(`mixedEllipticFourfold_prod_hodgeTate_and_blowup_clayHodge`)**:
For arbitrary 4 elliptic curves `E₀, E₁, E₂, E₃`, `(E₀ × E₁) × (E₂ × E₃)`:
1. When multiplied by any `T_HT^{d_T}` in the Hodge–Tate monoid (in all dimensions `d ≥ 4`!),
   unconditionally satisfies full Clay Hodge on both the right and the left,
2. Every 4-fold connected to it by `SmoothBlowupChainGeneral 4` satisfies full Clay Hodge,
3. Is a member of the `ClayHodgeCenter` class! -/
theorem mixedEllipticFourfold_prod_hodgeTate_and_blowup_clayHodge {E₀ E₁ E₂ E₃ : Scheme.{u}}
    (toSpec0 : E₀ ⟶ SpecComplex.{u}) (toSpec1 : E₁ ⟶ SpecComplex.{u})
    (toSpec2 : E₂ ⟶ SpecComplex.{u}) (toSpec3 : E₃ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpec0] [IsProjectiveOverSpecC toSpec0]
    [SmoothOfRelativeDimension 1 toSpec1] [IsProjectiveOverSpecC toSpec1]
    [SmoothOfRelativeDimension 1 toSpec2] [IsProjectiveOverSpecC toSpec2]
    [SmoothOfRelativeDimension 1 toSpec3] [IsProjectiveOverSpecC toSpec3]
    (hdim0 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec0)) 1) = 2)
    (hdim1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec1)) 1) = 2)
    (hdim2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec2)) 1) = 2)
    (hdim3 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpec3)) 1) = 2) :
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (∀ (T : Scheme.{u}) (d_T : ℕ) (toSpecT : T ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT],
      IsHodgeTateVariety T d_T toSpecT →
      SatisfiesClayHodgeConjecture (4 + d_T)
        (fiberProdToSpecC
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)) toSpecT) ∧
      SatisfiesClayHodgeConjecture (d_T + 4)
        (fiberProdToSpecC toSpecT
          (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
            (fiberProdToSpecC toSpec2 toSpec3)))) ∧
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChainGeneral 4 X toSpecX
        (fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3))
        (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
          (fiberProdToSpecC toSpec2 toSpec3)) →
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    ClayHodgeCenter
      (fiberProdSpecComplex (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) := by
  let _ : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec0 toSpec1) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpec2 toSpec3) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 4
      (fiberProdToSpecC (fiberProdToSpecC toSpec0 toSpec1)
        (fiberProdToSpecC toSpec2 toSpec3)) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hBase := (ellipticFourfold_mixed_clayHodge_unconditional toSpec0 toSpec1 toSpec2 toSpec3
    hdim0 hdim1 hdim2 hdim3).1
  refine ⟨fun T d_T toSpecT _ _ hHT ↦
      ⟨hodgeTate_prod_clayHodge_of_base hHT.1 hHT.2.1 hBase hHT.2.2,
       hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hBase⟩,
    fun _ _ _ _ hChain ↦ allDim_smoothBlowupChain_clayHodge hChain hBase,
    hBase⟩

end MixedEllipticFourfoldGeometry

end HodgeConjecture.Research
