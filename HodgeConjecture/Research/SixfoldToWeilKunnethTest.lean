/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.WeilIrreducibilityAndSixfoldLift
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Phase 39: `Ω₂₀(δ)` on the 6-Fold `B_t = A_t × E²` and Recovery of `W_K(A_t)`

Without defining **even a single new `structure`** (`0 structure`), this standalone module
unconditionally proves from first principles (`0 sorry`, `0 axiom`, `0 opaque`) that for every
`δ ≠ 0` (in particular the non-norm `δ = 3` and `δ = 2`!), the 2-dimensional Weil classes
`W_K(A_t) ⊂ H⁴(A_t, ℚ)` on the 4-fold `A_t` are **exactly and purely recovered** via Künneth
contraction from the 20-dimensional Calabi–Yau 3-fold-type subspace
`W₂₀⁺(δ) = sixfoldCY3Subspace δ ⊂ H³(B_t, ℚ)` constructed in Phase 38:

1. **Section 1 — `K`-Amplitude `B`, `Re B = 0`, and Full-Rank Symplectic Polarization `M = Im B`**:
   - `sixfoldWedgeAmp_skew`: `B(ξ, η) = -B(η, ξ)`.
   - `sixfoldWedgeAmp_re_eq_zero_on_CY3`: For every `δ ≠ 0`, `Re B = 0` vanishes identically on
     `W₂₀⁺(δ)`.
   - `sixfoldSympMatrix_skew_and_inv` and `sixfoldSympForm_nondegenerate`: The matrix `M = Im B`
     is a skew-symmetric, block-diagonal `2 × 2`-structured, and **full-rank (`rank = 20`)**
     symplectic polarization on `W₂₀⁺(δ)` (`M * M⁻¹ = 1`, `M⁻¹ * M = 1`).

2. **Section 2 — Real Exterior Algebras `H•(B_t), H•(A_t), H•(E²)` and Fiber Integral / Projection Formula**:
   - Over Mathlib's `ExteriorAlgebra ℚ`, `CohB`, `CohA`, `CohE`, the pullbacks `pullA`, `pullE`,
     the fundamental class integral `intE2`, and the fiber pushforward `pushforwardA` are
     constructed.
   - `pushforwardA_pullA_mul_pullE`: For all `α : CohA`, `β : CohE`, the exact projection formula
     `π₁*(π₁* α ∧ π₂* β) = (∫_{E²} β) · α` is proved.

3. **Section 3 — Canonical Casimir `(3,3)`-Class `Ω₂₀(δ)` and Universal Decomposition Identity**:
   - `Ω₂₀(δ) := (1/2) ∑_{p,q} (M⁻¹)_{pq} · φ(w_p) ∧ φ(w_q) ∈ ⋀² W₂₀⁺(δ) ⊂ H⁶(B_t, ℚ)`.
   - `omega20_exact_decomposition`: **For every `δ ≠ 0`**,
     `Ω₂₀(δ) = -(4δ/3) · Ω_{6,inv}(δ)³ + 20 · Im(g₀ ∧ g₁ ∧ g₂ ∧ g₃ ∧ g₄ ∧ g₅)`.

4. **Section 4 — Full 35-Dimensional `su(h₆(δ))`-Invariance, Pure Hodge `(3,3)`, and `(1,1)` on `E²`**:
   - Via the `TrivSqZeroExt` derivation `extDeriv`, `omega20_suH6_invariant` (for the full
     `su(h₆(δ))` algebra), `omega20_is_pure_hodge33` (`D_{J_B} Ω₂₀ = 0`), and
     `e2_contraction_classes_are_hodge11` (that the classes `Re(g₂∧g₅)`, `Im(g₂∧g₅)`, `Ω_{E,inv}`
     are `(1,1)` on `E²`) are proved.

5. **Section 5 — Pure Künneth Contraction, Linear Independence, and Algebraicity Equivalence**:
   - `omega20_exact_kunneth_contractions`: For every `δ ≠ 0`, contractions of `Ω₂₀(δ)` with
     `(1,1)` classes on `E²` yield pure Weil and polarization classes with zero contamination:
     `⟨Ω₂₀(δ), Im(g₂∧g₅)⟩ = -40 · w_re`, `⟨Ω₂₀(δ), Re(g₂∧g₅)⟩ = -40 · w_im`,
     `⟨Ω₂₀(δ), Ω_{E,inv}(δ)⟩ = -8 · Ω_{A,inv}(δ)²`.
   - `suInvariantsA_linearIndependent` and `weilSpaceA_finrank_eq_two`: `{Ω_{A,inv}², w_re, w_im}`
     is linearly independent (`dim = 3`), and `W_K(A_t)` is strictly 2-dimensional.
   - `sixfold_omega20_algebraicity_equiv` & `phase39_sixfold_casimir_weil_recovery_synthesis`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open scoped BigOperators Matrix

-- === SECTION 1: K-Amplitude B(ξ, η), Re B = 0, and Full-Rank Symplectic Polarization Im B ===

section SixfoldSymplecticPolarization

/-- The 20 lexicographically ordered 3-element subsets of `{0..5}` (`j ↔ j.rev = 19 - j`
are complementary pairs). -/
def triple6 : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3),
    (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 4, 5),
    (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5),
    (1, 4, 5), (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)]

/-- The joining sign in `g_{I_j} ∧ g_{I_j^c} = ε_j · g_{012345}` (`ε_{19-j} = -ε_j`). -/
def tripleMergeSign : Fin 20 → ℚ :=
  ![1, -1, 1, -1, 1, -1, 1, 1, -1, 1,
    -1, 1, -1, -1, 1, -1, 1, -1, 1, -1]

/-- Diagonal entries of `h₆(δ) = diag(1, 1, 1, -1, -δ, -δ)`. -/
def sixfoldDiag (δ : ℚ) : Fin 6 → ℚ := ![1, 1, 1, -1, -δ, -δ]

/-- The `J`-sign of the basis elements of `V⁺` (`+1` for `(1,0)`, `-1` for `(0,1)`). -/
def sixfoldGSign : Fin 6 → ℚ := ![1, 1, 1, -1, -1, -1]

/-- Contravariant Kähler weights `|c_a|⁻¹ = (1, 1, 1, 1, δ⁻¹, δ⁻¹)`. -/
def sixfoldInvWeight (δ : ℚ) : Fin 6 → ℚ := ![1, 1, 1, 1, δ⁻¹, δ⁻¹]

lemma tripleMergeSign_rev (j : Fin 20) : tripleMergeSign j.rev = -tripleMergeSign j := by
  fin_cases j <;> rfl

lemma tripleMergeSign_sq (j : Fin 20) : tripleMergeSign j ^ 2 = 1 := by
  fin_cases j <;> norm_num [tripleMergeSign]

lemma tripleMergeSign_ne_zero (j : Fin 20) : tripleMergeSign j ≠ 0 := by
  fin_cases j <;> norm_num [tripleMergeSign]

lemma sixfoldStarCoeff_ne_zero {δ : ℚ} (hδ : δ ≠ 0) (j : Fin 20) :
    sixfoldStarCoeff δ j ≠ 0 := by
  fin_cases j <;> simp [sixfoldStarCoeff, hδ]

/-- Canonical `K`-bilinear wedge-product amplitude on `ExtThreeK6 = ⋀³_K K⁶`:
`B(ξ, η) = ∑_{j=0}^{19} ε_j · ξ_j · η_{19-j} ∈ K = ℚ(i)`. -/
def sixfoldWedgeAmp (ξ η : ExtThreeK6) : ℚ × ℚ :=
  (∑ j : Fin 20, tripleMergeSign j * (qmul 1 (ξ j) (η j.rev)).1,
   ∑ j : Fin 20, tripleMergeSign j * (qmul 1 (ξ j) (η j.rev)).2)

private lemma sum_fin20_expand {M : Type*} [AddCommMonoid M] (f : Fin 20 → M) :
    ∑ j : Fin 20, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 +
      (f 16 + (f 17 + (f 18 + f 19)))))))))))))))))) = _
  simp only [add_assoc]

private lemma sum_fin10_expand {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ o : Fin 10, f o =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  simp only [add_assoc]

private lemma sum_fin20_eq_pairs {M : Type*} [AddCommMonoid M] (f : Fin 20 → M) :
    ∑ j : Fin 20, f j =
      ∑ o : Fin 10, (f ⟨o.val, by omega⟩ + f (⟨o.val, by omega⟩ : Fin 20).rev) := by
  rw [sum_fin20_expand, sum_fin10_expand]
  change _ = (f 0 + f 19) + (f 1 + f 18) + (f 2 + f 17) + (f 3 + f 16) + (f 4 + f 15) +
    (f 5 + f 14) + (f 6 + f 13) + (f 7 + f 12) + (f 8 + f 11) + (f 9 + f 10)
  ac_rfl

/-- **`B(ξ, η)` IS SKEW-SYMMETRIC (`sixfoldWedgeAmp_skew`)**:
Due to the sign `(-1)^{3·3} = -1`, `B(ξ, η) = -B(η, ξ)` for all `ξ, η ∈ ExtThreeK6`. -/
theorem sixfoldWedgeAmp_skew (ξ η : ExtThreeK6) :
    sixfoldWedgeAmp ξ η = -(sixfoldWedgeAmp η ξ) := by
  ext
  · change ∑ j : Fin 20, tripleMergeSign j * (qmul 1 (ξ j) (η j.rev)).1 =
      -(∑ j : Fin 20, tripleMergeSign j * (qmul 1 (η j) (ξ j.rev)).1)
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Fin.revPerm (n := 20)) _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, tripleMergeSign_rev, qmul]
    ring
  · change ∑ j : Fin 20, tripleMergeSign j * (qmul 1 (ξ j) (η j.rev)).2 =
      -(∑ j : Fin 20, tripleMergeSign j * (qmul 1 (η j) (ξ j.rev)).2)
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Fin.revPerm (n := 20)) _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, tripleMergeSign_rev, qmul]
    ring

/-- **IDENTICAL VANISHING `Re B|_{W₂₀⁺} = 0` (`sixfoldWedgeAmp_re_eq_zero_on_CY3`)**:
For every `δ ≠ 0`, the real part of the `K`-amplitude of any two vectors in `W₂₀⁺(δ)` vanishes identically! -/
theorem sixfoldWedgeAmp_re_eq_zero_on_CY3 (δ : ℚ) (u v : sixfoldCY3Subspace δ) :
    (sixfoldWedgeAmp u.val v.val).1 = 0 := by
  change ∑ j : Fin 20, tripleMergeSign j * (qmul 1 (u.val j) (v.val j.rev)).1 = 0
  rw [sum_fin20_eq_pairs]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  set j : Fin 20 := ⟨o.val, by omega⟩
  have hu := congrFun u.prop j.rev
  have hv := congrFun v.prop j.rev
  dsimp only [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj] at hu hv
  rw [Fin.rev_rev] at hu hv
  rw [tripleMergeSign_rev, Fin.rev_rev, ← hu, ← hv]
  dsimp only [qmul]
  ring

/-- The `u_o` (real) half-family of the `20`-element canonical `ℚ`-basis on `W₂₀⁺(δ)`. -/
def sixfoldBasisURaw (δ : ℚ) (o : Fin 10) : ExtThreeK6 := fun j ↦
  if j = ⟨o.val, by omega⟩ then (1, 0)
  else if j = (⟨o.val, by omega⟩ : Fin 20).rev then
    (δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev, 0)
  else (0, 0)

/-- The `v_o` (imaginary) half-family of the `20`-element canonical `ℚ`-basis on `W₂₀⁺(δ)`. -/
def sixfoldBasisVRaw (δ : ℚ) (o : Fin 10) : ExtThreeK6 := fun j ↦
  if j = ⟨o.val, by omega⟩ then (0, 1)
  else if j = (⟨o.val, by omega⟩ : Fin 20).rev then
    (0, -(δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev))
  else (0, 0)

private lemma sixfoldStarCoeff_mul_rev_self (δ : ℚ) (j : Fin 20) :
    sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev = δ ^ 2 := by
  fin_cases j <;> (dsimp [sixfoldStarCoeff, Fin.rev]; ring)

lemma sixfoldBasisURaw_fixed (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) :
    sixfoldInvolution δ (sixfoldBasisURaw δ o) = sixfoldBasisURaw δ o := by
  have hne : (⟨o.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    omega
  funext j
  dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldBasisURaw, qsmul, qconj]
  by_cases h1 : j = ⟨o.val, by omega⟩
  · subst h1
    simp only [hne.symm, ↓reduceIte]
    have hmul := sixfoldStarCoeff_mul_rev_self δ ⟨o.val, by omega⟩
    ext
    · have halg : δ⁻¹ * (sixfoldStarCoeff δ ⟨o.val, by omega⟩ *
          (δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev)) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ ⟨o.val, by omega⟩ *
            sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev) := by ring
      rw [halg, hmul]; field_simp [hδ]
    · ring
  · by_cases h2 : j = (⟨o.val, by omega⟩ : Fin 20).rev
    · subst h2
      rw [Fin.rev_rev]
      simp only [h1, ↓reduceIte]
      ext <;> ring
    · have hr1 : j.rev ≠ ⟨o.val, by omega⟩ := fun h ↦ h2 (by rw [← Fin.rev_rev j, h])
      have hr2 : j.rev ≠ (⟨o.val, by omega⟩ : Fin 20).rev :=
        fun h ↦ h1 (by have := congrArg Fin.rev h; simpa using this)
      simp only [h1, h2, hr1, hr2, ↓reduceIte]
      ext <;> ring

lemma sixfoldBasisVRaw_fixed (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) :
    sixfoldInvolution δ (sixfoldBasisVRaw δ o) = sixfoldBasisVRaw δ o := by
  have hne : (⟨o.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    omega
  funext j
  dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldBasisVRaw, qsmul, qconj]
  by_cases h1 : j = ⟨o.val, by omega⟩
  · subst h1
    simp only [hne.symm, ↓reduceIte]
    have hmul := sixfoldStarCoeff_mul_rev_self δ ⟨o.val, by omega⟩
    ext
    · ring
    · have halg : δ⁻¹ * (sixfoldStarCoeff δ ⟨o.val, by omega⟩ *
          -(-(δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev))) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ ⟨o.val, by omega⟩ *
            sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev) := by ring
      rw [halg, hmul]; field_simp [hδ]
  · by_cases h2 : j = (⟨o.val, by omega⟩ : Fin 20).rev
    · subst h2
      rw [Fin.rev_rev]
      simp only [h1, ↓reduceIte]
      ext <;> ring
    · have hr1 : j.rev ≠ ⟨o.val, by omega⟩ := fun h ↦ h2 (by rw [← Fin.rev_rev j, h])
      have hr2 : j.rev ≠ (⟨o.val, by omega⟩ : Fin 20).rev :=
        fun h ↦ h1 (by have := congrArg Fin.rev h; simpa using this)
      simp only [h1, h2, hr1, hr2, ↓reduceIte]
      ext <;> ring

/-- The canonical basis vector `u_o` (`o : Fin 10`) in `W₂₀⁺(δ)`. -/
def sixfoldCY3BasisU (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) : sixfoldCY3Subspace δ :=
  ⟨sixfoldBasisURaw δ o, sixfoldBasisURaw_fixed δ hδ o⟩

/-- The canonical basis vector `v_o` (`o : Fin 10`) in `W₂₀⁺(δ)`. -/
def sixfoldCY3BasisV (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) : sixfoldCY3Subspace δ :=
  ⟨sixfoldBasisVRaw δ o, sixfoldBasisVRaw_fixed δ hδ o⟩

/-- The 20-element canonical `ℚ`-basis for `W₂₀⁺(δ)`: `2o ↦ u_o`, `2o+1 ↦ v_o`. -/
def sixfoldCY3Basis (δ : ℚ) (hδ : δ ≠ 0) (p : Fin 20) : sixfoldCY3Subspace δ :=
  if p.val % 2 = 0 then sixfoldCY3BasisU δ hδ ⟨p.val / 2, by omega⟩
  else sixfoldCY3BasisV δ hδ ⟨p.val / 2, by omega⟩

/-- `W₂₀⁺(δ)` üzerindeki kanonik simplektik polarizasyon formu: `ω(u, v) := Im B(u, v)`. -/
def sixfoldSympForm (δ : ℚ) (u v : sixfoldCY3Subspace δ) : ℚ :=
  (sixfoldWedgeAmp u.val v.val).2

/-- Symplectic entry of each `(o, o.rev)` block:
`m_o(δ) := -2 · ε_o · (δ⁻¹ · cf_{19-o}(δ))`. -/
def sixfoldSympBlockEntry (δ : ℚ) (o : Fin 10) : ℚ :=
  let j : Fin 20 := ⟨o.val, by omega⟩
  (-2 : ℚ) * tripleMergeSign j * (δ⁻¹ * sixfoldStarCoeff δ j.rev)

lemma sixfoldSympBlockEntry_ne_zero {δ : ℚ} (hδ : δ ≠ 0) (o : Fin 10) :
    sixfoldSympBlockEntry δ o ≠ 0 := by
  dsimp only [sixfoldSympBlockEntry]
  have h1 : (-2 : ℚ) ≠ 0 := by norm_num
  have h2 := tripleMergeSign_ne_zero ⟨o.val, by omega⟩
  have h3 : δ⁻¹ ≠ 0 := inv_ne_zero hδ
  have h4 := sixfoldStarCoeff_ne_zero hδ (⟨o.val, by omega⟩ : Fin 20).rev
  exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

private lemma sixfoldSympForm_pair_formula (δ : ℚ) (u v : sixfoldCY3Subspace δ) :
    sixfoldSympForm δ u v =
      ∑ o : Fin 10, sixfoldSympBlockEntry δ o *
        ((u.val ⟨o.val, by omega⟩).1 * (v.val ⟨o.val, by omega⟩).2 -
         (u.val ⟨o.val, by omega⟩).2 * (v.val ⟨o.val, by omega⟩).1) := by
  change ∑ j : Fin 20, tripleMergeSign j * (qmul 1 (u.val j) (v.val j.rev)).2 = _
  rw [sum_fin20_eq_pairs]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  set j : Fin 20 := ⟨o.val, by omega⟩
  have hu := congrFun u.prop j.rev
  have hv := congrFun v.prop j.rev
  dsimp only [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj] at hu hv
  rw [Fin.rev_rev] at hu hv
  rw [tripleMergeSign_rev, Fin.rev_rev, ← hu, ← hv]
  dsimp only [sixfoldSympBlockEntry, qmul]
  ring

private lemma sixfoldCY3BasisU_val_lt (δ : ℚ) (hδ : δ ≠ 0) (o k : Fin 10) :
    (sixfoldCY3BasisU δ hδ o).val ⟨k.val, by omega⟩ = if k = o then (1, 0) else (0, 0) := by
  dsimp only [sixfoldCY3BasisU, sixfoldBasisURaw]
  have hne_rev : (⟨k.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    omega
  by_cases hko : k = o
  · subst hko; simp
  · have hne : (⟨k.val, by omega⟩ : Fin 20) ≠ ⟨o.val, by omega⟩ := by
      intro h; apply hko; exact Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) h)
    simp [hko, hne, hne_rev]

private lemma sixfoldCY3BasisV_val_lt (δ : ℚ) (hδ : δ ≠ 0) (o k : Fin 10) :
    (sixfoldCY3BasisV δ hδ o).val ⟨k.val, by omega⟩ = if k = o then (0, 1) else (0, 0) := by
  dsimp only [sixfoldCY3BasisV, sixfoldBasisVRaw]
  have hne_rev : (⟨k.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    omega
  by_cases hko : k = o
  · subst hko; simp
  · have hne : (⟨k.val, by omega⟩ : Fin 20) ≠ ⟨o.val, by omega⟩ := by
      intro h; apply hko; exact Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) h)
    simp [hko, hne, hne_rev]

/-- The symplectic Gram matrix `M = Im B` (`20 × 20`) in the basis `sixfoldCY3Basis`. -/
def sixfoldSympMatrix (δ : ℚ) (hδ : δ ≠ 0) : Matrix (Fin 20) (Fin 20) ℚ :=
  fun p q ↦ sixfoldSympForm δ (sixfoldCY3Basis δ hδ p) (sixfoldCY3Basis δ hδ q)

/-- Explicit block-diagonal inverse matrix `M⁻¹` (`(2o, 2o+1) ↦ -m_o⁻¹`, `(2o+1, 2o) ↦ +m_o⁻¹`). -/
def sixfoldSympMatrixInv (δ : ℚ) : Matrix (Fin 20) (Fin 20) ℚ :=
  fun p q ↦
    if p.val / 2 = q.val / 2 then
      if p.val % 2 = 0 ∧ q.val % 2 = 1 then
        -(sixfoldSympBlockEntry δ ⟨p.val / 2, by omega⟩)⁻¹
      else if p.val % 2 = 1 ∧ q.val % 2 = 0 then
        (sixfoldSympBlockEntry δ ⟨p.val / 2, by omega⟩)⁻¹
      else 0
    else 0

lemma sixfoldSympMatrix_apply (δ : ℚ) (hδ : δ ≠ 0) (p q : Fin 20) :
    sixfoldSympMatrix δ hδ p q =
      if p.val / 2 = q.val / 2 then
        if p.val % 2 = 0 ∧ q.val % 2 = 1 then
          sixfoldSympBlockEntry δ ⟨p.val / 2, by omega⟩
        else if p.val % 2 = 1 ∧ q.val % 2 = 0 then
          -sixfoldSympBlockEntry δ ⟨p.val / 2, by omega⟩
        else 0
      else 0 := by
  dsimp only [sixfoldSympMatrix, sixfoldCY3Basis]
  rw [sixfoldSympForm_pair_formula]
  set op : Fin 10 := ⟨p.val / 2, by omega⟩
  set oq : Fin 10 := ⟨q.val / 2, by omega⟩
  by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
  · simp only [hp, hq, ↓reduceIte, Nat.zero_ne_one, and_false, false_and, ite_self,
      sixfoldCY3BasisU_val_lt]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> simp
  · simp only [hp, hq, ↓reduceIte]
    have hq1 : q.val % 2 = 1 := by omega
    simp only [hq1, and_self, ↓reduceIte, sixfoldCY3BasisU_val_lt, sixfoldCY3BasisV_val_lt]
    by_cases heq : p.val / 2 = q.val / 2
    · have hopq : op = oq := Fin.ext heq
      simp only [heq, ↓reduceIte, hopq]
      rw [Finset.sum_eq_single oq]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ oq) h
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : k = op
      · subst h1
        have h2 : op ≠ oq := fun h ↦ heq (congrArg Fin.val h)
        simp [h2]
      · simp [h1]
  · simp only [hp, hq, ↓reduceIte]
    have hp1 : p.val % 2 = 1 := by omega
    simp only [hp1, false_and, and_self, ↓reduceIte, sixfoldCY3BasisU_val_lt,
      sixfoldCY3BasisV_val_lt]
    by_cases heq : p.val / 2 = q.val / 2
    · have hopq : op = oq := Fin.ext heq
      simp only [heq, ↓reduceIte, hopq]
      rw [Finset.sum_eq_single oq]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ oq) h
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : k = op
      · subst h1
        have h2 : op ≠ oq := fun h ↦ heq (congrArg Fin.val h)
        simp [h2]
      · simp [h1]
  · simp only [hp, hq, ↓reduceIte, false_and, and_false, ite_self, sixfoldCY3BasisV_val_lt]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> simp

/-- **`M = Im B` IS A FULL-RANK (`rank = 20`) SKEW-SYMMETRIC SYMPLECTIC MATRIX
(`sixfoldSympMatrix_skew_and_inv`)**:
For every `δ ≠ 0`, `Mᵀ = -M`, `M * M⁻¹ = 1`, and `M⁻¹ * M = 1`. -/
theorem sixfoldSympMatrix_skew_and_inv (δ : ℚ) (hδ : δ ≠ 0) :
    (sixfoldSympMatrix δ hδ)ᵀ = -sixfoldSympMatrix δ hδ ∧
    sixfoldSympMatrix δ hδ * sixfoldSympMatrixInv δ = 1 ∧
    sixfoldSympMatrixInv δ * sixfoldSympMatrix δ hδ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    simp only [Matrix.transpose_apply, Matrix.neg_apply, sixfoldSympMatrix_apply]
    by_cases h : q.val / 2 = p.val / 2
    · have h1 : (q.val / 2 = p.val / 2) = True := eq_true h
      have h2 : (p.val / 2 = q.val / 2) = True := eq_true h.symm
      have hfin : (⟨q.val / 2, by omega⟩ : Fin 10) = ⟨p.val / 2, by omega⟩ := Fin.ext h
      simp only [h1, h2, ↓reduceIte, hfin]
      by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
      · simp [hp, hq]
      · have hq1 : q.val % 2 = 1 := by omega
        simp [hp, hq1]
      · have hp1 : p.val % 2 = 1 := by omega
        simp [hq, hp1]
      · have hp1 : p.val % 2 = 1 := by omega
        have hq1 : q.val % 2 = 1 := by omega
        simp [hp1, hq1]
    · have h' : ¬ p.val / 2 = q.val / 2 := fun hh ↦ h hh.symm
      simp [h, h']
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    set op : Fin 10 := ⟨p.val / 2, by omega⟩
    have hmne := sixfoldSympBlockEntry_ne_zero hδ op
    by_cases hp : p.val % 2 = 0
    · set r : Fin 20 := ⟨2 * op.val + 1, by omega⟩
      rw [Finset.sum_eq_single r]
      · simp only [sixfoldSympMatrix_apply, sixfoldSympMatrixInv]
        have hpr : p.val / 2 = r.val / 2 := by simp only [r, op]; omega
        have hr1 : r.val % 2 = 1 := by simp only [r]; omega
        have hrfin : (⟨r.val / 2, by omega⟩ : Fin 10) = op := Fin.ext hpr.symm
        simp only [hpr, hp, hr1, and_self, ↓reduceIte, hrfin]
        by_cases hpq : p = q
        · subst hpq
          simp only [hpr.symm, hp, and_self, ↓reduceIte]
          exact mul_inv_cancel₀ hmne
        · simp only [hpq, ↓reduceIte]
          by_cases hdiv : r.val / 2 = q.val / 2
          · have hq0 : ¬ q.val % 2 = 0 := by
              intro hq0; apply hpq; ext; simp only [r, op] at hdiv; omega
            simp [hdiv, hq0]
          · simp [hdiv]
      · intro k _ hkr
        simp only [sixfoldSympMatrix_apply]
        by_cases hdiv : p.val / 2 = k.val / 2
        · have hk1 : ¬ k.val % 2 = 1 := by
            intro hk1; apply hkr; ext; simp only [r, op]; omega
          have hp1 : ¬ p.val % 2 = 1 := by omega
          simp [hdiv, hk1, hp1]
        · simp [hdiv]
      · intro h; exact absurd (Finset.mem_univ r) h
    · have hp1 : p.val % 2 = 1 := by omega
      set r : Fin 20 := ⟨2 * op.val, by omega⟩
      rw [Finset.sum_eq_single r]
      · simp only [sixfoldSympMatrix_apply, sixfoldSympMatrixInv]
        have hpr : p.val / 2 = r.val / 2 := by simp only [r, op]; omega
        have hr0 : r.val % 2 = 0 := by simp only [r]; omega
        have hrfin : (⟨r.val / 2, by omega⟩ : Fin 10) = op := Fin.ext hpr.symm
        simp only [hpr, hp1, hr0, Nat.one_ne_zero, and_self, false_and, ↓reduceIte, hrfin]
        by_cases hpq : p = q
        · subst hpq
          simp only [hpr.symm, hp1, and_self, ↓reduceIte, mul_neg]
          rw [neg_mul, neg_neg]
          exact mul_inv_cancel₀ hmne
        · simp only [hpq, ↓reduceIte]
          by_cases hdiv : r.val / 2 = q.val / 2
          · have hq1 : ¬ q.val % 2 = 1 := by
              intro hq1; apply hpq; ext; simp only [r, op] at hdiv; omega
            simp [hdiv, hq1]
          · simp [hdiv]
      · intro k _ hkr
        simp only [sixfoldSympMatrix_apply]
        by_cases hdiv : p.val / 2 = k.val / 2
        · have hk0 : ¬ k.val % 2 = 0 := by
            intro hk0; apply hkr; ext; simp only [r, op]; omega
          simp [hdiv, hp, hk0]
        · simp [hdiv]
      · intro h; exact absurd (Finset.mem_univ r) h
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    set op : Fin 10 := ⟨p.val / 2, by omega⟩
    have hmne := sixfoldSympBlockEntry_ne_zero hδ op
    by_cases hp : p.val % 2 = 0
    · set r : Fin 20 := ⟨2 * op.val + 1, by omega⟩
      rw [Finset.sum_eq_single r]
      · simp only [sixfoldSympMatrix_apply, sixfoldSympMatrixInv]
        have hpr : p.val / 2 = r.val / 2 := by simp only [r, op]; omega
        have hr1 : r.val % 2 = 1 := by simp only [r]; omega
        have hrfin : (⟨r.val / 2, by omega⟩ : Fin 10) = op := Fin.ext hpr.symm
        simp only [hpr, hp, hr1, Nat.one_ne_zero, and_self, false_and, ↓reduceIte, hrfin]
        by_cases hpq : p = q
        · subst hpq
          simp only [hpr.symm, hp, and_self, ↓reduceIte, neg_mul, mul_neg, neg_neg]
          exact inv_mul_cancel₀ hmne
        · simp only [hpq, ↓reduceIte]
          by_cases hdiv : r.val / 2 = q.val / 2
          · have hq0 : ¬ q.val % 2 = 0 := by
              intro hq0; apply hpq; ext; simp only [r, op] at hdiv; omega
            simp [hdiv, hq0]
          · simp [hdiv]
      · intro k _ hkr
        simp only [sixfoldSympMatrixInv]
        by_cases hdiv : p.val / 2 = k.val / 2
        · have hk1 : ¬ k.val % 2 = 1 := by
            intro hk1; apply hkr; ext; simp only [r, op]; omega
          have hp1 : ¬ p.val % 2 = 1 := by omega
          simp [hdiv, hk1, hp1]
        · simp [hdiv]
      · intro h; exact absurd (Finset.mem_univ r) h
    · have hp1 : p.val % 2 = 1 := by omega
      set r : Fin 20 := ⟨2 * op.val, by omega⟩
      rw [Finset.sum_eq_single r]
      · simp only [sixfoldSympMatrix_apply, sixfoldSympMatrixInv]
        have hpr : p.val / 2 = r.val / 2 := by simp only [r, op]; omega
        have hr0 : r.val % 2 = 0 := by simp only [r]; omega
        have hrfin : (⟨r.val / 2, by omega⟩ : Fin 10) = op := Fin.ext hpr.symm
        simp only [hpr, hp1, hr0, Nat.one_ne_zero, and_self, false_and, ↓reduceIte, hrfin]
        by_cases hpq : p = q
        · subst hpq
          simp only [hpr.symm, hp1, and_self, ↓reduceIte]
          exact inv_mul_cancel₀ hmne
        · simp only [hpq, ↓reduceIte]
          by_cases hdiv : r.val / 2 = q.val / 2
          · have hq1 : ¬ q.val % 2 = 1 := by
              intro hq1; apply hpq; ext; simp only [r, op] at hdiv; omega
            simp [hdiv, hq1]
          · simp [hdiv]
      · intro k _ hkr
        simp only [sixfoldSympMatrixInv]
        by_cases hdiv : p.val / 2 = k.val / 2
        · have hk0 : ¬ k.val % 2 = 0 := by
            intro hk0; apply hkr; ext; simp only [r, op]; omega
          simp [hdiv, hp, hk0]
        · simp [hdiv]
      · intro h; exact absurd (Finset.mem_univ r) h

/-- **`Im B` IS A NONDEGENERATE SYMPLECTIC FORM (`sixfoldSympForm_nondegenerate`)**:
For every `δ ≠ 0`, the only vector in `W₂₀⁺(δ)` whose pairing with every `v` vanishes is `0`. -/
theorem sixfoldSympForm_nondegenerate (δ : ℚ) (hδ : δ ≠ 0) (u : sixfoldCY3Subspace δ)
    (hu : ∀ v : sixfoldCY3Subspace δ, sixfoldSympForm δ u v = 0) :
    u = 0 := by
  have hlt : ∀ o : Fin 10, u.val ⟨o.val, by omega⟩ = (0, 0) := by
    intro o
    have h1 := hu (sixfoldCY3BasisV δ hδ o)
    have h2 := hu (sixfoldCY3BasisU δ hδ o)
    rw [sixfoldSympForm_pair_formula] at h1 h2
    have hm := sixfoldSympBlockEntry_ne_zero hδ o
    have hu1 : (u.val ⟨o.val, by omega⟩).1 = 0 := by
      rw [Finset.sum_eq_single o] at h1
      · simp only [sixfoldCY3BasisV_val_lt, ↓reduceIte, mul_one, mul_zero, sub_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hm
      · intro k _ hk; simp [sixfoldCY3BasisV_val_lt, hk]
      · intro h; exact absurd (Finset.mem_univ o) h
    have hu2 : (u.val ⟨o.val, by omega⟩).2 = 0 := by
      rw [Finset.sum_eq_single o] at h2
      · simp only [sixfoldCY3BasisU_val_lt, ↓reduceIte, mul_zero, mul_one, zero_sub,
          mul_neg] at h2
        have h2' : sixfoldSympBlockEntry δ o * (u.val ⟨o.val, by omega⟩).2 = 0 := by linarith
        exact (mul_eq_zero.mp h2').resolve_left hm
      · intro k _ hk; simp [sixfoldCY3BasisU_val_lt, hk]
      · intro h; exact absurd (Finset.mem_univ o) h
    exact Prod.ext hu1 hu2
  apply Subtype.ext; funext j
  by_cases hj : j.val < 10
  · exact hlt ⟨j.val, hj⟩
  · have hrev : j.rev.val < 10 := by simp [Fin.rev]; omega
    have hj_eq := congrFun u.prop j
    rw [← hj_eq]
    dsimp only [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj]
    have hz := hlt ⟨j.rev.val, hrev⟩
    have hidx : (⟨j.rev.val, by omega⟩ : Fin 20) = j.rev := by ext; rfl
    rw [hidx] at hz
    rw [hz]
    change (δ⁻¹ * (sixfoldStarCoeff δ j * 0), δ⁻¹ * (sixfoldStarCoeff δ j * -0)) = (0, 0)
    ext <;> ring

end SixfoldSymplecticPolarization

-- === SECTION 2: Real Exterior Algebras, Fiber Integral intE2, and Projection Formula π₁* ===

section ExteriorAlgebraPushforward

/-- `H•(B_t, ℚ) = ⋀• ℚ¹²` (`B_t = A_t × E²`). -/
abbrev CohB : Type := ExteriorAlgebra ℚ (Fin 12 → ℚ)

/-- `H•(A_t, ℚ) = ⋀• ℚ⁸`. -/
abbrev CohA : Type := ExteriorAlgebra ℚ (Fin 8 → ℚ)

/-- `H•(E², ℚ) = ⋀• ℚ⁴`. -/
abbrev CohE : Type := ExteriorAlgebra ℚ (Fin 4 → ℚ)

/-- Generator 1-forms `e_0, ..., e_{11}` of `CohB`. -/
def eB (k : Fin 12) : CohB := ExteriorAlgebra.ι ℚ (Pi.single k 1)

/-- Generator 1-forms `e_0, ..., e_7` of `CohA`. -/
def eA (k : Fin 8) : CohA := ExteriorAlgebra.ι ℚ (Pi.single k 1)

/-- Generator 1-forms `e_0, ..., e_3` of `CohE` (`e_8, ..., e_{11}` on `B_t`). -/
def eE (k : Fin 4) : CohE := ExteriorAlgebra.ι ℚ (Pi.single k 1)

/-- `H¹(A_t, ℚ) ↪ H¹(B_t, ℚ)` gömülmesi (`k ↦ k`). -/
def inclA : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v j := if hj : j.val < 8 then v ⟨j.val, hj⟩ else 0
  map_add' x y := by funext j; by_cases hj : j.val < 8 <;> simp [hj]
  map_smul' c x := by funext j; by_cases hj : j.val < 8 <;> simp [hj]

/-- `H¹(E², ℚ) ↪ H¹(B_t, ℚ)` gömülmesi (`r ↦ 8 + r`). -/
def inclE : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v j := if hj : 8 ≤ j.val then v ⟨j.val - 8, by omega⟩ else 0
  map_add' x y := by funext j; by_cases hj : 8 ≤ j.val <;> simp [hj]
  map_smul' c x := by funext j; by_cases hj : 8 ≤ j.val <;> simp [hj]

/-- Projection pullback `π₁* : H•(A_t, ℚ) →ₐ[ℚ] H•(B_t, ℚ)`. -/
def pullA : CohA →ₐ[ℚ] CohB := ExteriorAlgebra.map inclA

/-- Projection pullback `π₂* : H•(E², ℚ) →ₐ[ℚ] H•(B_t, ℚ)`. -/
def pullE : CohE →ₐ[ℚ] CohB := ExteriorAlgebra.map inclE

lemma pullA_eA (k : Fin 8) : pullA (eA k) = eB (Fin.castAdd 4 k) := by
  dsimp only [pullA, eA, eB]
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1; funext j
  dsimp only [inclA, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j.val < 8
  · simp only [hj, ↓reduceDIte, Pi.single_apply]
    by_cases h : (⟨j.val, hj⟩ : Fin 8) = k
    · have h' : j = Fin.castAdd 4 k := Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h)
      simp [h']
    · have h' : j ≠ Fin.castAdd 4 k := by
        intro hh; apply h; exact Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) hh)
      simp [h, h']
  · have h' : j ≠ Fin.castAdd 4 k := by
      intro hh; apply hj; rw [hh]; exact k.isLt
    simp [hj, h']

lemma pullE_eE (r : Fin 4) : pullE (eE r) = eB (Fin.natAdd 8 r) := by
  dsimp only [pullE, eE, eB]
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1; funext j
  dsimp only [inclE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : 8 ≤ j.val
  · simp only [hj, ↓reduceDIte, Pi.single_apply]
    by_cases h : (⟨j.val - 8, by omega⟩ : Fin 4) = r
    · have h' : j = Fin.natAdd 8 r := by
        ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
      simp [h']
    · have h' : j ≠ Fin.natAdd 8 r := by
        intro hh; apply h; ext; have hv := congrArg Fin.val hh; dsimp at hv ⊢; omega
      simp [h, h']
  · have h' : j ≠ Fin.natAdd 8 r := by
      intro hh; apply hj; rw [hh]; simp
    simp [hj, h']

lemma ι_anticomm {V : Type*} [AddCommGroup V] [Module ℚ V] (x y : V) :
    ExteriorAlgebra.ι ℚ x * ExteriorAlgebra.ι ℚ y =
      -(ExteriorAlgebra.ι ℚ y * ExteriorAlgebra.ι ℚ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

/-- Degree parity automorphism on `CohA` (`(-1)^deg`). -/
def parityA : CohA →ₐ[ℚ] CohA := ExteriorAlgebra.map (-LinearMap.id)

lemma parityA_eA (k : Fin 8) : parityA (eA k) = -eA k := by
  simp [parityA, eA]

lemma parityA_involutive (x : CohA) : parityA (parityA x) = x := by
  have hcomp : parityA.comp parityA = AlgHom.id ℚ CohA := by
    apply ExteriorAlgebra.hom_ext
    ext v; simp [parityA]
  exact AlgHom.congr_fun hcomp x

private lemma finset_card_filter_lt_erase {n : ℕ} (s : Finset (Fin n)) (a b : Fin n) (h : a < b) :
    ((s.erase a).filter (· < b)).card + (if a ∈ s then 1 else 0) =
      (s.filter (· < b)).card := by
  by_cases ha : a ∈ s
  · simp only [ha, ↓reduceIte]
    have hmem : a ∈ s.filter (· < b) := Finset.mem_filter.mpr ⟨ha, h⟩
    have heq : (s.erase a).filter (· < b) = (s.filter (· < b)).erase a := by
      ext x; simp [and_assoc]
    rw [heq, Finset.card_erase_add_one hmem]
  · simp only [ha, ↓reduceIte, Finset.erase_eq_of_notMem ha, add_zero]

private lemma finset_filter_lt_erase_of_gt {n : ℕ} (s : Finset (Fin n)) (a b : Fin n) (h : b < a) :
    (s.erase a).filter (· < b) = s.filter (· < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · exact fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩
  · exact fun ⟨hx, hlt⟩ ↦ ⟨⟨ne_of_lt (lt_trans hlt h), hx⟩, hlt⟩

/-- Left-multiplication operator `extMulOp n k` of `ExteriorAlgebra ℚ (Fin n → ℚ)` on the
coordinate space `Finset (Fin n) → ℚ`. -/
def extMulOp (n : ℕ) (k : Fin n) : Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun F s :=
    if k ∈ s then ((-1 : ℚ) ^ (s.filter (· < k)).card) * F (s.erase k) else 0
  map_add' F G := by
    funext s; by_cases hk : k ∈ s <;> simp [hk, mul_add]
  map_smul' c F := by
    funext s; by_cases hk : k ∈ s <;> simp [hk]; ring

private lemma extMulOp_anticomm (n : ℕ) (j k : Fin n) :
    extMulOp n j * extMulOp n k + extMulOp n k * extMulOp n j = 0 := by
  apply LinearMap.ext; intro F; funext s
  change (extMulOp n j (extMulOp n k F)) s + (extMulOp n k (extMulOp n j F)) s = 0
  dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j ∈ s
    · simp [hj]
    · simp [hj]
  · by_cases hj : j ∈ s <;> by_cases hk : k ∈ s
    · have hj' : j ∈ s.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
      have hk' : k ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩
      simp only [hj, hk, hj', hk', ↓reduceIte]
      rw [Finset.erase_right_comm]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hc1 := finset_card_filter_lt_erase s j k hlt
        simp only [hj, ↓reduceIte] at hc1
        have hc2 := finset_filter_lt_erase_of_gt s k j hlt
        rw [hc2, ← hc1, pow_succ]
        ring
      · have hc1 := finset_card_filter_lt_erase s k j hgt
        simp only [hk, ↓reduceIte] at hc1
        have hc2 := finset_filter_lt_erase_of_gt s j k hgt
        rw [hc2, ← hc1, pow_succ]
        ring
    · simp [hj, hk, Finset.mem_erase]
    · simp [hj, hk, Finset.mem_erase]
    · simp [hj, hk]

def extRepLin (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun v := ∑ k : Fin n, v k • extMulOp n k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

lemma extRepLin_sq (n : ℕ) (v : Fin n → ℚ) :
    extRepLin n v * extRepLin n v = 0 := by
  have h2 : (2 : ℚ) • (extRepLin n v * extRepLin n v) = 0 := by
    rw [two_smul]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      smul_smul]
    calc
      ∑ j : Fin n, ∑ k : Fin n, (v j * v k) • (extMulOp n k * extMulOp n j) +
          ∑ j : Fin n, ∑ k : Fin n, (v j * v k) • (extMulOp n k * extMulOp n j)
        = ∑ j : Fin n, ∑ k : Fin n, (v j * v k) •
            (extMulOp n k * extMulOp n j + extMulOp n j * extMulOp n k) := by
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm (v k) (v j), smul_add]
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          rw [extMulOp_anticomm, smul_zero]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Full coordinate representation of `ExteriorAlgebra ℚ (Fin n → ℚ)`. -/
def extRep (n : ℕ) : ExteriorAlgebra ℚ (Fin n → ℚ) →ₐ[ℚ] Module.End ℚ (Finset (Fin n) → ℚ) :=
  ExteriorAlgebra.lift ℚ ⟨extRepLin n, extRepLin_sq n⟩

/-- Coefficient map of an element of `ExteriorAlgebra ℚ (Fin n → ℚ)` in the `Finset (Fin n)` basis. -/
def extCoord (n : ℕ) : ExteriorAlgebra ℚ (Fin n → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) where
  toFun x := extRep n x (fun s ↦ if s = ∅ then 1 else 0)
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma extRep_ι_single (n : ℕ) (k : Fin n) :
    extRep n (ExteriorAlgebra.ι ℚ (Pi.single k 1)) = extMulOp n k := by
  dsimp only [extRep]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Fundamental class integral on `E²`, `∫_{E²} : H•(E², ℚ) →ₗ[ℚ] ℚ` (coefficient of `e₀∧e₁∧e₂∧e₃`). -/
def intE2 : CohE →ₗ[ℚ] ℚ where
  toFun β := extCoord 4 β Finset.univ
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Left-multiplication operator of `CohB` on the Künneth graded space `Finset (Fin 4) → CohA`. -/
def splitOp (k : Fin 12) : Module.End ℚ (Finset (Fin 4) → CohA) where
  toFun F s :=
    if hk : k.val < 8 then eA ⟨k.val, hk⟩ * F s
    else
      let r : Fin 4 := ⟨k.val - 8, by omega⟩
      if r ∈ s then
        ((-1 : ℚ) ^ (s.filter (· < r)).card) • parityA (F (s.erase r))
      else 0
  map_add' F G := by
    funext s
    by_cases hk : k.val < 8
    · simp [hk, mul_add]
    · simp only [hk, ↓reduceDIte]
      by_cases hr : (⟨k.val - 8, by omega⟩ : Fin 4) ∈ s <;> simp [hr, map_add, smul_add]
  map_smul' c F := by
    funext s
    by_cases hk : k.val < 8
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      by_cases hr : (⟨k.val - 8, by omega⟩ : Fin 4) ∈ s
      · simp only [hr, ↓reduceIte, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact smul_comm _ c _
      · simp [hr]

private lemma splitOp_anticomm (j k : Fin 12) :
    splitOp j * splitOp k + splitOp k * splitOp j = 0 := by
  apply LinearMap.ext; intro F; funext s
  change (splitOp j (splitOp k F)) s + (splitOp k (splitOp j F)) s = 0
  dsimp only [splitOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j.val < 8 <;> by_cases hk : k.val < 8
  · simp only [hj, hk, ↓reduceDIte]
    have hanti : eA ⟨j.val, hj⟩ * eA ⟨k.val, hk⟩ + eA ⟨k.val, hk⟩ * eA ⟨j.val, hj⟩ = 0 :=
      ExteriorAlgebra.ι_add_mul_swap _ _
    calc eA ⟨j.val, hj⟩ * (eA ⟨k.val, hk⟩ * F s) + eA ⟨k.val, hk⟩ * (eA ⟨j.val, hj⟩ * F s)
        = (eA ⟨j.val, hj⟩ * eA ⟨k.val, hk⟩ + eA ⟨k.val, hk⟩ * eA ⟨j.val, hj⟩) * F s := by
          simp [mul_assoc, add_mul]
      _ = 0 := by rw [hanti, zero_mul]
  · simp only [hj, hk, ↓reduceDIte]
    set r : Fin 4 := ⟨k.val - 8, by omega⟩
    by_cases hr : r ∈ s
    · simp only [hr, ↓reduceIte, map_mul, parityA_eA, neg_mul, smul_neg, mul_smul_comm]
      abel
    · simp [hr]
  · simp only [hj, hk, ↓reduceDIte]
    set r : Fin 4 := ⟨j.val - 8, by omega⟩
    by_cases hr : r ∈ s
    · simp only [hr, ↓reduceIte, map_mul, parityA_eA, neg_mul, smul_neg, mul_smul_comm]
      abel
    · simp [hr]
  · simp only [hj, hk, ↓reduceDIte]
    set r₁ : Fin 4 := ⟨j.val - 8, by omega⟩
    set r₂ : Fin 4 := ⟨k.val - 8, by omega⟩
    by_cases hrr : r₁ = r₂
    · rw [hrr]; by_cases hr : r₂ ∈ s <;> simp [hr]
    · by_cases hr1 : r₁ ∈ s <;> by_cases hr2 : r₂ ∈ s
      · have hr1' : r₁ ∈ s.erase r₂ := Finset.mem_erase.mpr ⟨hrr, hr1⟩
        have hr2' : r₂ ∈ s.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm hrr, hr2⟩
        simp only [hr1, hr2, hr1', hr2', ↓reduceIte, map_smul, parityA_involutive, smul_smul]
        rw [Finset.erase_right_comm, ← add_smul]
        suffices hcoef :
            (-1 : ℚ) ^ (s.filter (· < r₁)).card * (-1 : ℚ) ^ ((s.erase r₁).filter (· < r₂)).card +
            (-1 : ℚ) ^ (s.filter (· < r₂)).card * (-1 : ℚ) ^ ((s.erase r₂).filter (· < r₁)).card = 0
          by rw [hcoef, zero_smul]
        rcases lt_or_gt_of_ne hrr with hlt | hgt
        · have hc1 := finset_card_filter_lt_erase s r₁ r₂ hlt
          simp only [hr1, ↓reduceIte] at hc1
          have hc2 := finset_filter_lt_erase_of_gt s r₂ r₁ hlt
          rw [hc2, ← hc1, pow_succ]; ring
        · have hc1 := finset_card_filter_lt_erase s r₂ r₁ hgt
          simp only [hr2, ↓reduceIte] at hc1
          have hc2 := finset_filter_lt_erase_of_gt s r₁ r₂ hgt
          rw [hc2, ← hc1, pow_succ]; ring
      · simp [hr1, hr2, Finset.mem_erase]
      · simp [hr1, hr2, Finset.mem_erase]
      · simp [hr1, hr2]

def splitLin : (Fin 12 → ℚ) →ₗ[ℚ] Module.End ℚ (Finset (Fin 4) → CohA) where
  toFun v := ∑ k : Fin 12, v k • splitOp k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

lemma splitLin_sq (v : Fin 12 → ℚ) : splitLin v * splitLin v = 0 := by
  have h2 : (2 : ℚ) • (splitLin v * splitLin v) = 0 := by
    rw [two_smul]
    dsimp only [splitLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      smul_smul]
    calc
      ∑ j : Fin 12, ∑ k : Fin 12, (v j * v k) • (splitOp k * splitOp j) +
          ∑ j : Fin 12, ∑ k : Fin 12, (v j * v k) • (splitOp k * splitOp j)
        = ∑ j : Fin 12, ∑ k : Fin 12, (v j * v k) •
            (splitOp k * splitOp j + splitOp j * splitOp k) := by
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm (v k) (v j), smul_add]
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          rw [splitOp_anticomm, smul_zero]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Künneth decomposition representation `CohB →ₐ[ℚ] End(Finset (Fin 4) → CohA)`. -/
def splitAlg : CohB →ₐ[ℚ] Module.End ℚ (Finset (Fin 4) → CohA) :=
  ExteriorAlgebra.lift ℚ ⟨splitLin, splitLin_sq⟩

private lemma splitAlg_eB (k : Fin 12) : splitAlg (eB k) = splitOp k := by
  dsimp only [splitAlg, eB]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [splitLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **EXACT FIBER PUSHFORWARD `π₁* : H•(A_t × E², ℚ) →ₗ[ℚ] H^{•-4}(A_t, ℚ)`**:
Extracts the coefficient of `e₈ ∧ e₉ ∧ e₁₀ ∧ e₁₁` into `CohA`. -/
def pushforwardA : CohB →ₗ[ℚ] CohA where
  toFun x := splitAlg x (fun s ↦ if s = ∅ then 1 else 0) Finset.univ
  map_add' x y := by simp
  map_smul' c x := by simp

/-- **EXACT KÜNNETH / POINCARÉ CONTRACTION `contractE2`**:
`⟨α, ν⟩_{E²} := π₁*(α ∧ π₂* ν) ∈ H•(A_t, ℚ)`. -/
def contractE2 (α : CohB) (ν : CohE) : CohA :=
  pushforwardA (α * pullE ν)

private lemma splitAlg_pullA_apply (α : CohA) (F : Finset (Fin 4) → CohA) (s : Finset (Fin 4)) :
    splitAlg (pullA α) F s = α * F s := by
  induction α using ExteriorAlgebra.induction generalizing F with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    have hv : v = ∑ k : Fin 8, v k • Pi.single k (1 : ℚ) := by
      funext i; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, Finset.sum_mul]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_mul_assoc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change splitAlg (pullA (eA k)) F s = eA k * F s
    rw [pullA_eA, splitAlg_eB]
    dsimp only [splitOp, LinearMap.coe_mk, AddHom.coe_mk]
    simp [k.isLt]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul]
    change splitAlg (pullA x) (splitAlg (pullA y) F) s = x * y * F s
    rw [ihx, ihy, mul_assoc]
  | add x y ihx ihy =>
    rw [map_add, map_add]
    change splitAlg (pullA x) F s + splitAlg (pullA y) F s = (x + y) * F s
    rw [ihx, ihy, add_mul]

private lemma splitAlg_pullE_apply (β : CohE) (f : Finset (Fin 4) → ℚ) (s : Finset (Fin 4)) :
    splitAlg (pullE β) (fun t ↦ algebraMap ℚ CohA (f t)) s =
      algebraMap ℚ CohA (extRep 4 β f s) := by
  induction β using ExteriorAlgebra.induction generalizing f s with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, mul_smul]
  | ι v =>
    have hv : v = ∑ r : Fin 4, v r • Pi.single r (1 : ℚ) := by
      funext i; simp [Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Algebra.smul_def]
    congr 1
    change splitAlg (pullE (eE r)) (fun t ↦ algebraMap ℚ CohA (f t)) s =
      algebraMap ℚ CohA (extRep 4 (eE r) f s)
    rw [pullE_eE, splitAlg_eB, eE, extRep_ι_single]
    dsimp only [splitOp, extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hlt : ¬ (Fin.natAdd 8 r).val < 8 := by simp
    have hsub : (⟨(Fin.natAdd 8 r).val - 8, by omega⟩ : Fin 4) = r := by ext; simp
    simp only [hlt, ↓reduceDIte, hsub]
    by_cases hr : r ∈ s
    · simp only [hr, ↓reduceIte, AlgHom.commutes, map_mul, Algebra.smul_def]
    · simp [hr]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, map_mul]
    change splitAlg (pullE x) (splitAlg (pullE y) (fun t ↦ algebraMap ℚ CohA (f t))) s =
      algebraMap ℚ CohA (extRep 4 x (extRep 4 y f) s)
    have hfun : splitAlg (pullE y) (fun t ↦ algebraMap ℚ CohA (f t)) =
        fun t ↦ algebraMap ℚ CohA (extRep 4 y f t) := funext fun t ↦ ihy f t
    rw [hfun, ihx]
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add]
    change splitAlg (pullE x) (fun t ↦ algebraMap ℚ CohA (f t)) s +
      splitAlg (pullE y) (fun t ↦ algebraMap ℚ CohA (f t)) s =
      algebraMap ℚ CohA (extRep 4 x f s + extRep 4 y f s)
    rw [ihx, ihy, map_add]

/-- **EXACT PROJECTION FORMULA (`pushforwardA_pullA_mul_pullE`)**:
For all `α ∈ H•(A_t, ℚ)` and `β ∈ H•(E², ℚ)`, `π₁*(π₁* α ∧ π₂* β) = (∫_{E²} β) · α`. -/
theorem pushforwardA_pullA_mul_pullE (α : CohA) (β : CohE) :
    pushforwardA (pullA α * pullE β) = intE2 β • α := by
  dsimp only [pushforwardA, intE2, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul]
  change splitAlg (pullA α) (splitAlg (pullE β) (fun t ↦ if t = ∅ then 1 else 0)) Finset.univ = _
  have hunit : (fun t : Finset (Fin 4) ↦ if t = ∅ then (1 : CohA) else 0) =
      fun t ↦ algebraMap ℚ CohA (if t = ∅ then 1 else 0) := by
    funext t; split_ifs <;> simp
  rw [hunit, splitAlg_pullA_apply, splitAlg_pullE_apply, Algebra.smul_def, Algebra.commutes]
  rfl

/-- Projection formula for contraction: `⟨π₁* α ∧ π₂* β, ν⟩_{E²} = (∫_{E²} β ∧ ν) · α`. -/
theorem contractE2_pullA_mul_pullE (α : CohA) (β ν : CohE) :
    contractE2 (pullA α * pullE β) ν = intE2 (β * ν) • α := by
  dsimp only [contractE2]
  rw [mul_assoc, ← map_mul, pushforwardA_pullA_mul_pullE]

end ExteriorAlgebraPushforward

-- === SECTION 3: W₂₀⁺(δ) ↪ H³(B_t), Canonical Class Ω₂₀(δ), and Universal Decomposition ===

section CanonicalOmega20Decomposition

/-- Product on `CohB ⊗_ℚ ℚ(i)`: `(a, b) ⋆ (c, d) = (ac - bd, ad + bc)`. -/
def cmulB (x y : CohB × CohB) : CohB × CohB :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Product on `CohA ⊗_ℚ ℚ(i)`. -/
def cmulA (x y : CohA × CohA) : CohA × CohA :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Complex conjugation on `CohB ⊗_ℚ ℚ(i)`. -/
def cconjB (x : CohB × CohB) : CohB × CohB := (x.1, -x.2)

private lemma cmulB_assoc (x y z : CohB × CohB) :
    cmulB (cmulB x y) z = cmulB x (cmulB y z) := by
  ext <;> dsimp only [cmulB] <;> noncomm_ring

private lemma cmulB_neg_left (x y : CohB × CohB) : cmulB (-x) y = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma cmulB_neg_right (x y : CohB × CohB) : cmulB x (-y) = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma cmulB_smul_left (c : ℚ) (x y : CohB × CohB) :
    cmulB (c • x) y = c • cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.smul_fst, Prod.smul_snd] <;>
    simp only [smul_mul_assoc, smul_sub, smul_add]

private lemma cmulB_smul_right (c : ℚ) (x y : CohB × CohB) :
    cmulB x (c • y) = c • cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.smul_fst, Prod.smul_snd] <;>
    simp only [mul_smul_comm, smul_sub, smul_add]

/-- Basis 1-forms `g₀, ..., g₅` of `V⁺ ⊂ H¹(B_t, ℂ)` (Phase 38 ordering:
`dz₀, dz₁, dz₄, d̄z₂, d̄z₃, d̄z₅`). -/
def gVec : Fin 6 → CohB × CohB
  | 0 => (eB 0, eB 1)
  | 1 => (eB 2, eB 3)
  | 2 => (eB 8, eB 9)
  | 3 => (eB 4, -eB 5)
  | 4 => (eB 6, -eB 7)
  | 5 => (eB 10, -eB 11)

/-- The `6` diagonal 2-forms `ω_0..ω_5`: `e₀e₁, e₂e₃, e₈e₉, e₄e₅, e₆e₇, e₁₀e₁₁`. -/
def omegaPair : Fin 6 → CohB
  | 0 => eB 0 * eB 1
  | 1 => eB 2 * eB 3
  | 2 => eB 8 * eB 9
  | 3 => eB 4 * eB 5
  | 4 => eB 6 * eB 7
  | 5 => eB 10 * eB 11

/-- `g_{I_j} = g_a ∧ g_b ∧ g_c ∈ H³(B_t, ℚ(i))` (`j : Fin 20`). -/
def gTriple (j : Fin 20) : CohB × CohB :=
  let t := triple6 j
  cmulB (cmulB (gVec t.1) (gVec t.2.1)) (gVec t.2.2)

/-- Canonical real embedding `⋀³_K K⁶ ↪ H³(B_t, ℚ)`:
`φ(ξ) = ∑_j (ξ_j g_j + ξ̄_j ḡ_j) = 2 Re(∑ ξ_j g_j)`. -/
def sixfoldEmbed : ExtThreeK6 →ₗ[ℚ] CohB where
  toFun ξ := ∑ j : Fin 20, (2 : ℚ) • ((ξ j).1 • (gTriple j).1 - (ξ j).2 • (gTriple j).2)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (2 : ℚ) • (((x j).1 + (y j).1) • (gTriple j).1 - ((x j).2 + (y j).2) • (gTriple j).2) = _
    simp only [add_smul, smul_sub, smul_add]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (2 : ℚ) • ((c * (x j).1) • (gTriple j).1 - (c * (x j).2) • (gTriple j).2) = _
    simp only [mul_smul, smul_sub, smul_comm c (2 : ℚ)]

/-- **CANONICAL SYMPLECTIC CASIMIR `(3,3)`-CLASS `Ω₂₀(δ) ∈ ⋀² W₂₀⁺(δ) ⊂ H⁶(B_t, ℚ)`**:
Constructed from the inverse of the full-rank matrix `M = Im B`:
`Ω₂₀(δ) := (1/2) ∑_{p,q} (M⁻¹)_{pq} · φ(w_p) ∧ φ(w_q)`. -/
def omega20 (δ : ℚ) (hδ : δ ≠ 0) : CohB :=
  (1 / 2 : ℚ) • ∑ p : Fin 20, ∑ q : Fin 20,
    sixfoldSympMatrixInv δ p q •
      (sixfoldEmbed (sixfoldCY3Basis δ hδ p).val * sixfoldEmbed (sixfoldCY3Basis δ hδ q).val)

/-- Contravariant `su(h_δ)`-invariant Kähler 2-form `Ω_{A,inv}(δ)` on `A_t`. -/
def kahlerA (δ : ℚ) : CohA :=
  eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + δ⁻¹ • (eA 6 * eA 7)

/-- Contravariant `su(h_E)`-invariant Kähler 2-form `Ω_{E,inv}(δ)` on `E²`. -/
def kahlerE (δ : ℚ) : CohE :=
  eE 0 * eE 1 + δ⁻¹ • (eE 2 * eE 3)

/-- `su(h₆(δ))`-invariant Kähler 2-form `Ω_{6,inv}(δ)` on `B_t = A_t × E²`. -/
def kahlerB (δ : ℚ) : CohB :=
  pullA (kahlerA δ) + pullE (kahlerE δ)

/-- `(1,1)`-divisor class `Re(g₂ ∧ g₅) = e₀e₂ + e₁e₃` on `E²`. -/
def reG25E : CohE := eE 0 * eE 2 + eE 1 * eE 3

/-- `(1,1)`-divisor class `Im(g₂ ∧ g₅) = e₁e₂ - e₀e₃` on `E²`. -/
def imG25E : CohE := eE 1 * eE 2 - eE 0 * eE 3

/-- Complex Weil 4-form `w_K(A_t) = g₀ ∧ g₁ ∧ g₃ ∧ g₄` on `A_t`. -/
def weilFormA : CohA × CohA :=
  cmulA (cmulA (cmulA (eA 0, eA 1) (eA 2, eA 3)) (eA 4, -eA 5)) (eA 6, -eA 7)

/-- Real Weil 4-class `w_re ∈ H⁴(A_t, ℚ)` on `A_t`. -/
def weilReA : CohA := weilFormA.1

/-- Imaginary Weil 4-class `w_im ∈ H⁴(A_t, ℚ)` on `A_t`. -/
def weilImA : CohA := weilFormA.2

/-- Complex Weil 6-form `g₀ ∧ g₁ ∧ g₂ ∧ g₃ ∧ g₄ ∧ g₅` on `B_t`. -/
def weilFormB : CohB × CohB :=
  cmulB (cmulB (cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 2)) (gVec 3)) (gVec 4)) (gVec 5)

/-- Exterior-product span `W₂₀⁺(δ) ∧ W₂₀⁺(δ)` inside `H⁶(B_t, ℚ)`. -/
def sixfoldWedgeSpan (δ : ℚ) : Submodule ℚ CohB :=
  Submodule.span ℚ {x | ∃ u v : sixfoldCY3Subspace δ, x = sixfoldEmbed u.val * sixfoldEmbed v.val}

/-- By definition, `Ω₂₀(δ)` belongs to the subspace `W₂₀⁺(δ) ∧ W₂₀⁺(δ)`. -/
theorem omega20_mem_wedgeSpan (δ : ℚ) (hδ : δ ≠ 0) :
    omega20 δ hδ ∈ sixfoldWedgeSpan δ := by
  dsimp only [omega20]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ ?_)
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨sixfoldCY3Basis δ hδ p, sixfoldCY3Basis δ hδ q, rfl⟩

-- --- Helper degree-1 / degree-2 / degree-3 exterior algebra identities ---

private lemma eB_sq_zero (k : Fin 12) : eB k * eB k = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma eB_swap (j k : Fin 12) : eB j * eB k = -(eB k * eB j) :=
  ι_anticomm _ _

private lemma eA_sq_zero (k : Fin 8) : eA k * eA k = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma eA_swap (j k : Fin 8) : eA j * eA k = -(eA k * eA j) :=
  ι_anticomm _ _

private lemma eE_sq_zero (k : Fin 4) : eE k * eE k = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma eE_swap (j k : Fin 4) : eE j * eE k = -(eE k * eE j) :=
  ι_anticomm _ _

private lemma isDeg1_anticomm {x y : CohB}
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB))
    (hy : y ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB)) :
    x * y = -(y * x) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩; exact ι_anticomm u v

private lemma gVec_mem_deg1 (a : Fin 6) :
    (gVec a).1 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
    (gVec a).2 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) := by
  fin_cases a
  · exact ⟨⟨Pi.single 0 1, rfl⟩, ⟨Pi.single 1 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 2 1, rfl⟩, ⟨Pi.single 3 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 8 1, rfl⟩, ⟨Pi.single 9 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 4 1, rfl⟩, ⟨-Pi.single 5 1, by simp [gVec, eB]⟩⟩
  · exact ⟨⟨Pi.single 6 1, rfl⟩, ⟨-Pi.single 7 1, by simp [gVec, eB]⟩⟩
  · exact ⟨⟨Pi.single 10 1, rfl⟩, ⟨-Pi.single 11 1, by simp [gVec, eB]⟩⟩

private lemma cmulB_deg1_swap {x y : CohB × CohB}
    (hx1 : x.1 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB))
    (hx2 : x.2 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB))
    (hy1 : y.1 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB))
    (hy2 : y.2 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB)) :
    cmulB x y = -cmulB y x := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg]
  · rw [isDeg1_anticomm hx1 hy1, isDeg1_anticomm hx2 hy2]; abel
  · rw [isDeg1_anticomm hx1 hy2, isDeg1_anticomm hx2 hy1]; abel

private lemma cmulB_gVec_swap (a b : Fin 6) :
    cmulB (gVec a) (gVec b) = -cmulB (gVec b) (gVec a) :=
  cmulB_deg1_swap (gVec_mem_deg1 a).1 (gVec_mem_deg1 a).2 (gVec_mem_deg1 b).1 (gVec_mem_deg1 b).2

private lemma cmulB_gVec_conj_swap (a b : Fin 6) :
    cmulB (gVec a) (cconjB (gVec b)) = -cmulB (cconjB (gVec b)) (gVec a) := by
  have hb2 : (cconjB (gVec b)).2 ∈
      LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) := by
    rcases (gVec_mem_deg1 b).2 with ⟨v, hv⟩
    exact ⟨-v, by simp [cconjB, hv]⟩
  exact cmulB_deg1_swap (gVec_mem_deg1 a).1 (gVec_mem_deg1 a).2 (gVec_mem_deg1 b).1 hb2

private lemma cmulB_gVec_sq_zero (a : Fin 6) : cmulB (gVec a) (gVec a) = 0 := by
  have h := cmulB_gVec_swap a a
  have h2 : (2 : ℚ) • cmulB (gVec a) (gVec a) = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma cmulB_gVec_self_conj (a : Fin 6) :
    cmulB (gVec a) (cconjB (gVec a)) = (0, (-2 * sixfoldGSign a) • omegaPair a) := by
  fin_cases a <;>
  · ext <;> dsimp [cmulB, cconjB, gVec, sixfoldGSign, omegaPair]
    · simp only [mul_neg, neg_mul, neg_neg, eB_sq_zero, sub_self, neg_zero]
    · simp only [mul_neg, neg_mul, neg_neg]
      rw [eB_swap _ _]
      try rw [neg_neg]
      module

private lemma omegaPair_comm (a b : Fin 6) :
    omegaPair a * omegaPair b = omegaPair b * omegaPair a := by
  have h2 : ∀ i j k l : Fin 12,
      (eB i * eB j) * (eB k * eB l) = (eB k * eB l) * (eB i * eB j) := by
    intro i j k l
    calc eB i * eB j * (eB k * eB l)
        = eB i * (eB j * eB k) * eB l := by simp [mul_assoc]
      _ = -(eB i * eB k * eB j * eB l) := by rw [eB_swap j k]; noncomm_ring
      _ = eB k * eB i * (eB j * eB l) := by rw [eB_swap i k]; noncomm_ring
      _ = -(eB k * (eB i * eB l) * eB j) := by rw [eB_swap j l]; noncomm_ring
      _ = eB k * eB l * (eB i * eB j) := by rw [eB_swap i l]; noncomm_ring
  fin_cases a <;> fin_cases b <;> exact h2 _ _ _ _

private lemma omegaPair_sq_zero (a : Fin 6) : omegaPair a * omegaPair a = 0 := by
  have h2 : ∀ i j : Fin 12, (eB i * eB j) * (eB i * eB j) = 0 := by
    intro i j
    calc eB i * eB j * (eB i * eB j)
        = eB i * (eB j * eB i) * eB j := by simp [mul_assoc]
      _ = -((eB i * eB i) * (eB j * eB j)) := by rw [eB_swap j i]; noncomm_ring
      _ = 0 := by rw [eB_sq_zero, zero_mul, neg_zero]
  fin_cases a <;> exact h2 _ _

/-- Anticommutativity of degree-3 forms: `gTriple` components anticommute with one another. -/
private lemma deg3_anticomm_pair {x y : CohB}
    (hx : ∀ z ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB), x * z = -(z * x))
    (hy : y ∈ Submodule.span ℚ {p : CohB | ∃ u v w,
      u ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
      v ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
      w ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
      p = u * v * w}) :
    x * y = -(y * x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨u, v, w, hu, hv, hw, rfl⟩
    calc x * (u * v * w) = (x * u) * v * w := by simp [mul_assoc]
      _ = -(u * (x * v) * w) := by rw [hx u hu]; noncomm_ring
      _ = u * v * (x * w) := by rw [hx v hv]; noncomm_ring
      _ = -(u * v * w * x) := by rw [hx w hw]; noncomm_ring
  · simp
  · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb, neg_add]
  · intro c a _ ha; rw [mul_smul_comm, smul_mul_assoc, ha, smul_neg]

private def deg3Submodule : Submodule ℚ CohB :=
  Submodule.span ℚ {p : CohB | ∃ u v w,
    u ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
    v ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
    w ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
    p = u * v * w}

private lemma deg3_anticomm_deg1 {x : CohB} (hx : x ∈ deg3Submodule)
    {z : CohB} (hz : z ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB)) :
    x * z = -(z * x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, v, w, hu, hv, hw, rfl⟩
    calc u * v * w * z = u * v * (w * z) := by simp [mul_assoc]
      _ = -(u * (v * z) * w) := by rw [isDeg1_anticomm hw hz]; noncomm_ring
      _ = (u * z) * v * w := by rw [isDeg1_anticomm hv hz]; noncomm_ring
      _ = -(z * (u * v * w)) := by rw [isDeg1_anticomm hu hz]; noncomm_ring
  · simp
  · intro a b _ _ ha hb; rw [add_mul, mul_add, ha, hb, neg_add]
  · intro c a _ ha; rw [smul_mul_assoc, mul_smul_comm, ha, smul_neg]

private lemma deg3_anticomm {x y : CohB} (hx : x ∈ deg3Submodule) (hy : y ∈ deg3Submodule) :
    x * y = -(y * x) :=
  deg3_anticomm_pair (fun _ hz ↦ deg3_anticomm_deg1 hx hz) hy

private lemma deg3_sq_zero {x : CohB} (hx : x ∈ deg3Submodule) : x * x = 0 := by
  have h := deg3_anticomm hx hx
  have h2 : (2 : ℚ) • (x * x) = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma gTriple_mem_deg3 (j : Fin 20) :
    (gTriple j).1 ∈ deg3Submodule ∧ (gTriple j).2 ∈ deg3Submodule := by
  dsimp only [gTriple, cmulB]
  have h1 := gVec_mem_deg1 (triple6 j).1
  have h2 := gVec_mem_deg1 (triple6 j).2.1
  have h3 := gVec_mem_deg1 (triple6 j).2.2
  have mk : ∀ {u v w},
      u ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) →
      v ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) →
      w ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) →
      u * v * w ∈ deg3Submodule := fun {u v w} hu hv hw ↦
    Submodule.subset_span ⟨u, v, w, hu, hv, hw, rfl⟩
  constructor
  · simp only [sub_mul, add_mul]
    exact sub_mem (sub_mem (mk h1.1 h2.1 h3.1) (mk h1.2 h2.2 h3.1))
      (add_mem (mk h1.1 h2.2 h3.2) (mk h1.2 h2.1 h3.2))
  · simp only [sub_mul, add_mul]
    exact add_mem (sub_mem (mk h1.1 h2.1 h3.2) (mk h1.2 h2.2 h3.2))
      (add_mem (mk h1.1 h2.2 h3.1) (mk h1.2 h2.1 h3.1))

private lemma sixfoldEmbed_mem_deg3 (ξ : ExtThreeK6) : sixfoldEmbed ξ ∈ deg3Submodule := by
  dsimp only [sixfoldEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact sub_mem (Submodule.smul_mem _ _ (gTriple_mem_deg3 j).1)
    (Submodule.smul_mem _ _ (gTriple_mem_deg3 j).2)

/-- Exact expansion of `Ω₂₀(δ)` over the 10 canonical `(u_o, v_o)` pairs. -/
private lemma omega20_eq_sum_pairs (δ : ℚ) (hδ : δ ≠ 0) :
    omega20 δ hδ =
      ∑ o : Fin 10, (-(sixfoldSympBlockEntry δ o)⁻¹) •
        (sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val *
         sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val) := by
  dsimp only [omega20]
  rw [Finset.smul_sum]
  have hsum20 : ∀ f : Fin 20 → CohB,
      ∑ p : Fin 20, f p =
        ∑ o : Fin 10, (f ⟨2 * o.val, by omega⟩ + f ⟨2 * o.val + 1, by omega⟩) := by
    intro f
    rw [sum_fin20_expand, sum_fin10_expand]
    change _ = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) + (f 8 + f 9) +
      (f 10 + f 11) + (f 12 + f 13) + (f 14 + f 15) + (f 16 + f 17) + (f 18 + f 19)
    ac_rfl
  rw [hsum20]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  set p0 : Fin 20 := ⟨2 * o.val, by omega⟩
  set p1 : Fin 20 := ⟨2 * o.val + 1, by omega⟩
  have hp0_eq : sixfoldCY3Basis δ hδ p0 = sixfoldCY3BasisU δ hδ o := by
    dsimp only [sixfoldCY3Basis, p0]
    have hm : (2 * o.val) % 2 = 0 := by omega
    simp [hm]
  have hp1_eq : sixfoldCY3Basis δ hδ p1 = sixfoldCY3BasisV δ hδ o := by
    dsimp only [sixfoldCY3Basis, p1]
    have hd : (⟨(2 * o.val + 1) / 2, by omega⟩ : Fin 10) = o := Fin.ext (by dsimp; omega)
    simp [hd]
  have ho0 : (⟨p0.val / 2, by omega⟩ : Fin 10) = o := Fin.ext (by dsimp [p0]; omega)
  have ho1 : (⟨p1.val / 2, by omega⟩ : Fin 10) = o := Fin.ext (by dsimp [p1]; omega)
  have hs0 : ∑ q : Fin 20, sixfoldSympMatrixInv δ p0 q •
      (sixfoldEmbed (sixfoldCY3Basis δ hδ p0).val * sixfoldEmbed (sixfoldCY3Basis δ hδ q).val) =
      (-(sixfoldSympBlockEntry δ o)⁻¹) •
        (sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val *
         sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val) := by
    rw [Finset.sum_eq_single p1]
    · simp only [sixfoldSympMatrixInv, hp0_eq, hp1_eq]
      have hdiv : p0.val / 2 = p1.val / 2 := by simp only [p0, p1]; omega
      have h0 : p0.val % 2 = 0 := by simp only [p0]; omega
      have h1 : p1.val % 2 = 1 := by simp only [p1]; omega
      simp [hdiv, h0, h1, ho1]
    · intro q _ hqp1
      simp only [sixfoldSympMatrixInv]
      by_cases hdiv : p0.val / 2 = q.val / 2
      · have hq1 : ¬ q.val % 2 = 1 := by
          intro hq1; apply hqp1; ext; simp only [p0, p1] at hdiv ⊢; omega
        have hp01 : ¬ p0.val % 2 = 1 := by simp only [p0]; omega
        simp [hdiv, hq1, hp01]
      · simp [hdiv]
    · intro h; exact absurd (Finset.mem_univ p1) h
  have hs1 : ∑ q : Fin 20, sixfoldSympMatrixInv δ p1 q •
      (sixfoldEmbed (sixfoldCY3Basis δ hδ p1).val * sixfoldEmbed (sixfoldCY3Basis δ hδ q).val) =
      (sixfoldSympBlockEntry δ o)⁻¹ •
        (sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val *
         sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val) := by
    rw [Finset.sum_eq_single p0]
    · simp only [sixfoldSympMatrixInv, hp0_eq, hp1_eq]
      have hdiv : p1.val / 2 = p0.val / 2 := by simp only [p0, p1]; omega
      have h1 : p1.val % 2 = 1 := by simp only [p1]; omega
      have h0 : p0.val % 2 = 0 := by simp only [p0]; omega
      simp [hdiv, h1, h0, ho0]
    · intro q _ hqp0
      simp only [sixfoldSympMatrixInv]
      by_cases hdiv : p1.val / 2 = q.val / 2
      · have hq0 : ¬ q.val % 2 = 0 := by
          intro hq0; apply hqp0; ext; simp only [p0, p1] at hdiv ⊢; omega
        have hp10 : ¬ p1.val % 2 = 0 := by simp only [p1]; omega
        simp [hdiv, hq0, hp10]
      · simp [hdiv]
    · intro h; exact absurd (Finset.mem_univ p0) h
  rw [hs0, hs1]
  have hswap : sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val *
      sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val =
      -(sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val *
        sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val) :=
    deg3_anticomm (sixfoldEmbed_mem_deg3 _) (sixfoldEmbed_mem_deg3 _)
  rw [hswap, smul_neg, ← neg_smul, ← add_smul, smul_smul]
  congr 1; ring

private lemma sixfoldEmbed_basisU (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) :
    sixfoldEmbed (sixfoldCY3BasisU δ hδ o).val =
      (2 : ℚ) • ((gTriple ⟨o.val, by omega⟩).1 +
        (δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev) •
          (gTriple (⟨o.val, by omega⟩ : Fin 20).rev).1) := by
  have hne : (⟨o.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_rev] at this; omega
  dsimp only [sixfoldEmbed, sixfoldCY3BasisU, sixfoldBasisURaw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_add (⟨o.val, by omega⟩ : Fin 20) (⟨o.val, by omega⟩ : Fin 20).rev hne]
  · simp [hne.symm, smul_add]
  · intro j _ h2; simp [h2.1, h2.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sixfoldEmbed_basisV (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) :
    sixfoldEmbed (sixfoldCY3BasisV δ hδ o).val =
      (2 : ℚ) • (-(gTriple ⟨o.val, by omega⟩).2 +
        (δ⁻¹ * sixfoldStarCoeff δ (⟨o.val, by omega⟩ : Fin 20).rev) •
          (gTriple (⟨o.val, by omega⟩ : Fin 20).rev).2) := by
  have hne : (⟨o.val, by omega⟩ : Fin 20) ≠ (⟨o.val, by omega⟩ : Fin 20).rev := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_rev] at this; omega
  dsimp only [sixfoldEmbed, sixfoldCY3BasisV, sixfoldBasisVRaw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_add (⟨o.val, by omega⟩ : Fin 20) (⟨o.val, by omega⟩ : Fin 20).rev hne]
  · simp [hne.symm, smul_add]
  · intro j _ h2; simp [h2.1, h2.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pair_wedge_identity {a b : CohB × CohB} (γ : ℚ)
    (ha1 : a.1 ∈ deg3Submodule) (ha2 : a.2 ∈ deg3Submodule)
    (hb1 : b.1 ∈ deg3Submodule) (hb2 : b.2 ∈ deg3Submodule) :
    ((2 : ℚ) • (a.1 + γ • b.1)) * ((2 : ℚ) • (-a.2 + γ • b.2)) =
      (2 : ℚ) • (cmulB a (cconjB a)).2 -
        (2 * γ ^ 2) • (cmulB b (cconjB b)).2 +
        (4 * γ) • (cmulB a b).2 := by
  have ha12 : a.2 * a.1 = -(a.1 * a.2) := deg3_anticomm ha2 ha1
  have hb12 : b.2 * b.1 = -(b.1 * b.2) := deg3_anticomm hb2 hb1
  have hab : b.1 * a.2 = -(a.2 * b.1) := deg3_anticomm hb1 ha2
  dsimp only [cmulB, cconjB]
  simp only [add_mul, mul_add, mul_neg, smul_mul_assoc, mul_smul_comm, ha12, hb12, hab]
  module

/-- 3-fold complex conjugate product: imaginary part of `(g_a g_b g_c) ⋆ (ḡ_a ḡ_b ḡ_c)`. -/
private lemma cmulB_triple_conj (a b c : Fin 6) :
    (cmulB (cmulB (cmulB (gVec a) (gVec b)) (gVec c))
      (cconjB (cmulB (cmulB (gVec a) (gVec b)) (gVec c)))).2 =
      (-8 * (sixfoldGSign a * sixfoldGSign b * sixfoldGSign c)) •
        (omegaPair a * omegaPair b * omegaPair c) := by
  have hconj : ∀ x y : CohB × CohB, cconjB (cmulB x y) = cmulB (cconjB x) (cconjB y) := by
    intro x y; ext <;> dsimp only [cconjB, cmulB] <;> noncomm_ring
  rw [hconj, hconj]
  set ga := gVec a; set gb := gVec b; set gc := gVec c
  set ba := cconjB ga; set bb := cconjB gb; set bc := cconjB gc
  have hba_c : cmulB gc ba = -cmulB ba gc := cmulB_gVec_conj_swap c a
  have hba_b : cmulB gb ba = -cmulB ba gb := cmulB_gVec_conj_swap b a
  have hbb_c : cmulB gc bb = -cmulB bb gc := cmulB_gVec_conj_swap c b
  have hreord : cmulB (cmulB (cmulB ga gb) gc) (cmulB (cmulB ba bb) bc) =
      -cmulB (cmulB (cmulB ga ba) (cmulB gb bb)) (cmulB gc bc) := by
    calc cmulB (cmulB (cmulB ga gb) gc) (cmulB (cmulB ba bb) bc)
        = cmulB (cmulB ga (cmulB gb (cmulB gc ba))) (cmulB bb bc) := by simp only [cmulB_assoc]
      _ = -cmulB (cmulB ga (cmulB (cmulB gb ba) gc)) (cmulB bb bc) := by
          rw [hba_c]; simp only [cmulB_neg_right, cmulB_neg_left, cmulB_assoc]
      _ = cmulB (cmulB (cmulB ga ba) (cmulB gb (cmulB gc bb))) bc := by
          rw [hba_b]; simp only [cmulB_neg_left, cmulB_neg_right, neg_neg, cmulB_assoc]
      _ = -cmulB (cmulB (cmulB ga ba) (cmulB gb bb)) (cmulB gc bc) := by
          rw [hbb_c]; simp only [cmulB_neg_right, cmulB_neg_left, cmulB_assoc]
  rw [hreord, Prod.snd_neg, cmulB_gVec_self_conj a, cmulB_gVec_self_conj b,
    cmulB_gVec_self_conj c]
  dsimp only [cmulB]
  simp only [zero_mul, mul_zero, zero_sub, add_zero,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← neg_smul, ← mul_assoc]
  congr 1; ring

private lemma gTriple_mul_rev (o : Fin 10) :
    cmulB (gTriple ⟨o.val, by omega⟩) (gTriple (⟨o.val, by omega⟩ : Fin 20).rev) =
      tripleMergeSign ⟨o.val, by omega⟩ • weilFormB := by
  have hsw : ∀ a b : Fin 6, cmulB (gVec a) (gVec b) = -cmulB (gVec b) (gVec a) := cmulB_gVec_swap
  have hswL : ∀ (a b : Fin 6) (z : CohB × CohB),
      cmulB (gVec a) (cmulB (gVec b) z) = -cmulB (gVec b) (cmulB (gVec a) z) := fun a b z ↦ by
    rw [← cmulB_assoc, hsw a b, cmulB_neg_left, cmulB_assoc]
  fin_cases o <;>
  · dsimp [gTriple, triple6, tripleMergeSign, weilFormB, Fin.rev]
    simp only [cmulB_assoc, one_smul, neg_smul]
    repeat first
      | rw [cmulB_neg_right]
      | rw [neg_neg]
      | rw [hsw 5 4] | rw [hsw 5 3]
      | rw [hswL 5 3] | rw [hswL 5 2] | rw [hswL 5 1]
      | rw [hswL 4 3] | rw [hswL 4 2] | rw [hswL 4 1]
      | rw [hswL 3 2] | rw [hswL 3 1]
      | rw [hswL 2 1]

private lemma gTriple_mul_rev_clean (o : Fin 10) :
    (cmulB (gTriple ⟨o.val, by omega⟩) (gTriple (⟨o.val, by omega⟩ : Fin 20).rev)).2 =
      tripleMergeSign ⟨o.val, by omega⟩ • weilFormB.2 := by
  rw [gTriple_mul_rev o]; rfl

/-- Relation between `sixfoldStarCoeff δ (19 - o)`, `tripleMergeSign o`, and `sixfoldInvWeight δ`. -/
private lemma coeff_identities (δ : ℚ) (hδ : δ ≠ 0) (o : Fin 10) :
    let j : Fin 20 := ⟨o.val, by omega⟩
    let t1 := triple6 j
    let t2 := triple6 j.rev
    let γ := δ⁻¹ * sixfoldStarCoeff δ j.rev
    (-(sixfoldSympBlockEntry δ o)⁻¹) * 2 *
        (-8 * (sixfoldGSign t1.1 * sixfoldGSign t1.2.1 * sixfoldGSign t1.2.2)) =
      -8 * δ * (sixfoldInvWeight δ t1.1 * sixfoldInvWeight δ t1.2.1 * sixfoldInvWeight δ t1.2.2) ∧
    (-(-(sixfoldSympBlockEntry δ o)⁻¹ * (2 * γ ^ 2))) *
        (-8 * (sixfoldGSign t2.1 * sixfoldGSign t2.2.1 * sixfoldGSign t2.2.2)) =
      -8 * δ * (sixfoldInvWeight δ t2.1 * sixfoldInvWeight δ t2.2.1 * sixfoldInvWeight δ t2.2.2) ∧
    (-(sixfoldSympBlockEntry δ o)⁻¹) * (4 * γ) * tripleMergeSign j = 2 := by
  intro j t1 t2 γ
  let wNum : Fin 6 → ℚ := ![δ, δ, δ, δ, 1, 1]
  have hw : ∀ a : Fin 6, δ * sixfoldInvWeight δ a = wNum a := by
    intro a; fin_cases a <;> simp [sixfoldInvWeight, wNum, hδ]
  have hw3 : ∀ a b c : Fin 6,
      δ ^ 3 * (sixfoldInvWeight δ a * sixfoldInvWeight δ b * sixfoldInvWeight δ c) =
        wNum a * wNum b * wNum c := fun a b c ↦ by
    rw [← hw a, ← hw b, ← hw c]; ring
  have h1_poly :
      δ ^ 3 * (sixfoldGSign t1.1 * sixfoldGSign t1.2.1 * sixfoldGSign t1.2.2) =
        tripleMergeSign j * sixfoldStarCoeff δ j.rev *
          (wNum t1.1 * wNum t1.2.1 * wNum t1.2.2) := by
    fin_cases o <;>
    · dsimp [triple6, tripleMergeSign, sixfoldStarCoeff, sixfoldGSign, wNum, Fin.rev, j, t1]
      ring
  have h2_poly :
      δ ^ 3 * (tripleMergeSign j * sixfoldStarCoeff δ j.rev *
          (sixfoldGSign t2.1 * sixfoldGSign t2.2.1 * sixfoldGSign t2.2.2)) =
        -(δ ^ 2 * (wNum t2.1 * wNum t2.2.1 * wNum t2.2.2)) := by
    fin_cases o <;>
    · dsimp [triple6, tripleMergeSign, sixfoldStarCoeff, sixfoldGSign, wNum, Fin.rev, j, t2]
      ring
  have hs2 : tripleMergeSign j * tripleMergeSign j = 1 := by
    rw [← sq]; exact tripleMergeSign_sq j
  have hne : sixfoldSympBlockEntry δ o ≠ 0 := sixfoldSympBlockEntry_ne_zero hδ o
  have hdef : sixfoldSympBlockEntry δ o = -2 * tripleMergeSign j * γ := rfl
  have hγ : δ * γ = sixfoldStarCoeff δ j.rev := by
    dsimp only [γ]; exact mul_inv_cancel_left₀ hδ _
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hne (pow_ne_zero 3 hδ))
    have hmul : sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    calc sixfoldSympBlockEntry δ o * δ ^ 3 *
          (-(sixfoldSympBlockEntry δ o)⁻¹ * 2 *
            (-8 * (sixfoldGSign t1.1 * sixfoldGSign t1.2.1 * sixfoldGSign t1.2.2)))
        = (sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹) *
            (16 * (δ ^ 3 * (sixfoldGSign t1.1 * sixfoldGSign t1.2.1 * sixfoldGSign t1.2.2))) := by
            ring
      _ = 16 * (tripleMergeSign j * sixfoldStarCoeff δ j.rev *
            (wNum t1.1 * wNum t1.2.1 * wNum t1.2.2)) := by rw [hmul, one_mul, h1_poly]
      _ = 16 * (tripleMergeSign j * (δ * γ) *
            (δ ^ 3 * (sixfoldInvWeight δ t1.1 * sixfoldInvWeight δ t1.2.1 *
              sixfoldInvWeight δ t1.2.2))) := by rw [← hγ, ← hw3]
      _ = (-2 * tripleMergeSign j * γ) * δ ^ 3 *
            (-8 * δ * (sixfoldInvWeight δ t1.1 * sixfoldInvWeight δ t1.2.1 *
              sixfoldInvWeight δ t1.2.2)) := by ring
      _ = sixfoldSympBlockEntry δ o * δ ^ 3 *
            (-8 * δ * (sixfoldInvWeight δ t1.1 * sixfoldInvWeight δ t1.2.1 *
              sixfoldInvWeight δ t1.2.2)) := by rw [← hdef]
  · apply mul_left_cancel₀
      (mul_ne_zero (tripleMergeSign_ne_zero j) (mul_ne_zero hne (pow_ne_zero 4 hδ)))
    have hmul : sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    calc tripleMergeSign j * (sixfoldSympBlockEntry δ o * δ ^ 4) *
          (-(-(sixfoldSympBlockEntry δ o)⁻¹ * (2 * γ ^ 2)) *
            (-8 * (sixfoldGSign t2.1 * sixfoldGSign t2.2.1 * sixfoldGSign t2.2.2)))
        = (sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹) *
            (-16 * γ * (δ ^ 3 * (tripleMergeSign j * (δ * γ) *
              (sixfoldGSign t2.1 * sixfoldGSign t2.2.1 * sixfoldGSign t2.2.2)))) := by ring
      _ = -16 * γ * (-(δ ^ 2 * (wNum t2.1 * wNum t2.2.1 * wNum t2.2.2))) := by
            rw [hmul, one_mul, hγ, h2_poly]
      _ = -16 * γ * (-(δ ^ 2 * (δ ^ 3 * (sixfoldInvWeight δ t2.1 *
            sixfoldInvWeight δ t2.2.1 * sixfoldInvWeight δ t2.2.2)))) := by rw [← hw3]
      _ = (tripleMergeSign j * tripleMergeSign j) * (16 * γ * δ ^ 5 *
            (sixfoldInvWeight δ t2.1 * sixfoldInvWeight δ t2.2.1 *
              sixfoldInvWeight δ t2.2.2)) := by rw [hs2, one_mul]; ring
      _ = tripleMergeSign j * ((-2 * tripleMergeSign j * γ) * δ ^ 4) *
            (-8 * δ * (sixfoldInvWeight δ t2.1 * sixfoldInvWeight δ t2.2.1 *
              sixfoldInvWeight δ t2.2.2)) := by ring
      _ = tripleMergeSign j * (sixfoldSympBlockEntry δ o * δ ^ 4) *
            (-8 * δ * (sixfoldInvWeight δ t2.1 * sixfoldInvWeight δ t2.2.1 *
              sixfoldInvWeight δ t2.2.2)) := by rw [← hdef]
  · apply mul_left_cancel₀ hne
    have hmul : sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    calc sixfoldSympBlockEntry δ o *
          (-(sixfoldSympBlockEntry δ o)⁻¹ * (4 * γ) * tripleMergeSign j)
        = (sixfoldSympBlockEntry δ o * (sixfoldSympBlockEntry δ o)⁻¹) *
            (-4 * tripleMergeSign j * γ) := by ring
      _ = (-2 * tripleMergeSign j * γ) * 2 := by rw [hmul]; ring
      _ = sixfoldSympBlockEntry δ o * 2 := by rw [← hdef]

private lemma kahlerB_eq_sum_omegaPair (δ : ℚ) :
    kahlerB δ = ∑ a : Fin 6, sixfoldInvWeight δ a • omegaPair a := by
  rw [Fin.sum_univ_six]
  dsimp [kahlerB, kahlerA, kahlerE, sixfoldInvWeight, omegaPair]
  simp only [map_add, map_mul, map_smul, pullA_eA, pullE_eE, one_smul]
  have hc0 : Fin.castAdd 4 (0 : Fin 8) = 0 := by decide
  have hc1 : Fin.castAdd 4 (1 : Fin 8) = 1 := by decide
  have hc2 : Fin.castAdd 4 (2 : Fin 8) = 2 := by decide
  have hc3 : Fin.castAdd 4 (3 : Fin 8) = 3 := by decide
  have hc4 : Fin.castAdd 4 (4 : Fin 8) = 4 := by decide
  have hc5 : Fin.castAdd 4 (5 : Fin 8) = 5 := by decide
  have hc6 : Fin.castAdd 4 (6 : Fin 8) = 6 := by decide
  have hc7 : Fin.castAdd 4 (7 : Fin 8) = 7 := by decide
  have hn0 : Fin.natAdd 8 (0 : Fin 4) = 8 := by decide
  have hn1 : Fin.natAdd 8 (1 : Fin 4) = 9 := by decide
  have hn2 : Fin.natAdd 8 (2 : Fin 4) = 10 := by decide
  have hn3 : Fin.natAdd 8 (3 : Fin 4) = 11 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hn0, hn1, hn2, hn3]
  abel

private lemma sum6_cube_of_comm_sq_zero {x : Fin 6 → CohB}
    (hcomm : ∀ a b, x a * x b = x b * x a) (hsq : ∀ a, x a * x a = 0) :
    (∑ a : Fin 6, x a) ^ 3 =
      (6 : ℚ) • ∑ j : Fin 20, x (triple6 j).1 * x (triple6 j).2.1 * x (triple6 j).2.2 := by
  have hsq2 : ∀ y z : CohB, y * z = z * y → y * y = 0 →
      (y + z) ^ 2 = (2 : ℚ) • (y * z) + z ^ 2 := by
    intro y z h1 h2
    calc (y + z) ^ 2 = y * y + y * z + z * y + z * z := by
          rw [sq]; noncomm_ring
      _ = (2 : ℚ) • (y * z) + z ^ 2 := by
          rw [h2, zero_add, ← h1, two_smul, sq, add_assoc]
  have hcb3 : ∀ y z : CohB, y * z = z * y → y * y = 0 →
      (y + z) ^ 3 = (3 : ℚ) • (y * z ^ 2) + z ^ 3 := by
    intro y z h1 h2
    calc (y + z) ^ 3 = (y + z) * (y + z) ^ 2 := by rw [pow_succ']
      _ = (y + z) * ((2 : ℚ) • (y * z) + z ^ 2) := by rw [hsq2 y z h1 h2]
      _ = (2 : ℚ) • ((y * y) * z) + y * z ^ 2 + (2 : ℚ) • ((z * y) * z) + z * z ^ 2 := by
          simp only [add_mul, mul_add, mul_smul_comm, mul_assoc, smul_add]; abel
      _ = y * z ^ 2 + (2 : ℚ) • (y * z ^ 2) + z ^ 3 := by
          rw [h2, zero_mul, smul_zero, zero_add, ← h1, mul_assoc, ← sq, ← pow_succ']
      _ = (3 : ℚ) • (y * z ^ 2) + z ^ 3 := by
          rw [show (3 : ℚ) = 1 + 2 by norm_num, add_smul, one_smul]
  have hcomm_tail : ∀ i j k : Fin 6, x i * (x j + x k) = (x j + x k) * x i := fun i j k ↦ by
    rw [mul_add, add_mul, hcomm i j, hcomm i k]
  have hcomm_tail3 : ∀ i j k l : Fin 6,
      x i * (x j + (x k + x l)) = (x j + (x k + x l)) * x i := fun i j k l ↦ by
    rw [mul_add, add_mul, hcomm i j, hcomm_tail i k l]
  have hcomm_tail4 : ∀ i j k l m : Fin 6,
      x i * (x j + (x k + (x l + x m))) = (x j + (x k + (x l + x m))) * x i := fun i j k l m ↦ by
    rw [mul_add, add_mul, hcomm i j, hcomm_tail3 i k l m]
  have hcomm_tail5 : ∀ i j k l m n : Fin 6,
      x i * (x j + (x k + (x l + (x m + x n)))) =
        (x j + (x k + (x l + (x m + x n)))) * x i := fun i j k l m n ↦ by
    rw [mul_add, add_mul, hcomm i j, hcomm_tail4 i k l m n]
  have h5_sq : (x 5) ^ 2 = 0 := by rw [sq]; exact hsq 5
  have h5_cb : (x 5) ^ 3 = 0 := by rw [pow_succ, h5_sq, zero_mul]
  have h45_sq : (x 4 + x 5) ^ 2 = (2 : ℚ) • (x 4 * x 5) := by
    rw [hsq2 (x 4) (x 5) (hcomm 4 5) (hsq 4), h5_sq, add_zero]
  have h45_cb : (x 4 + x 5) ^ 3 = 0 := by
    rw [hcb3 (x 4) (x 5) (hcomm 4 5) (hsq 4), h5_sq, h5_cb, mul_zero, smul_zero, add_zero]
  have h345_sq : (x 3 + (x 4 + x 5)) ^ 2 =
      (2 : ℚ) • (x 3 * x 4 + x 3 * x 5 + x 4 * x 5) := by
    rw [hsq2 _ _ (hcomm_tail 3 4 5) (hsq 3), h45_sq, mul_add, smul_add, smul_add, smul_add]
  have h345_cb : (x 3 + (x 4 + x 5)) ^ 3 = (6 : ℚ) • (x 3 * x 4 * x 5) := by
    rw [hcb3 _ _ (hcomm_tail 3 4 5) (hsq 3), h45_sq, h45_cb, add_zero, mul_smul_comm, smul_smul,
      ← mul_assoc (x 3) (x 4) (x 5), show (3 : ℚ) * 2 = 6 by norm_num]
  have h2345_sq : (x 2 + (x 3 + (x 4 + x 5))) ^ 2 =
      (2 : ℚ) • (x 2 * x 3 + x 2 * x 4 + x 2 * x 5 + x 3 * x 4 + x 3 * x 5 + x 4 * x 5) := by
    rw [hsq2 _ _ (hcomm_tail3 2 3 4 5) (hsq 2), h345_sq]
    simp only [mul_add, smul_add]; abel
  have h2345_cb : (x 2 + (x 3 + (x 4 + x 5))) ^ 3 =
      (6 : ℚ) • (x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5 + x 3 * x 4 * x 5) := by
    rw [hcb3 _ _ (hcomm_tail3 2 3 4 5) (hsq 2), h345_sq, h345_cb]
    simp only [mul_smul_comm, smul_smul, mul_add, smul_add, mul_assoc]
    norm_num
  have h12345_sq : (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) ^ 2 =
      (2 : ℚ) • (x 1 * x 2 + x 1 * x 3 + x 1 * x 4 + x 1 * x 5 +
        x 2 * x 3 + x 2 * x 4 + x 2 * x 5 + x 3 * x 4 + x 3 * x 5 + x 4 * x 5) := by
    rw [hsq2 _ _ (hcomm_tail4 1 2 3 4 5) (hsq 1), h2345_sq]
    simp only [mul_add, smul_add]; abel
  have h12345_cb : (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) ^ 3 =
      (6 : ℚ) • (x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 2 * x 5 +
        x 1 * x 3 * x 4 + x 1 * x 3 * x 5 + x 1 * x 4 * x 5 +
        x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5 + x 3 * x 4 * x 5) := by
    rw [hcb3 _ _ (hcomm_tail4 1 2 3 4 5) (hsq 1), h2345_sq, h2345_cb]
    simp only [mul_smul_comm, smul_smul, mul_add, smul_add, mul_assoc]
    norm_num; abel
  rw [Fin.sum_univ_six, sum_fin20_expand]
  have hassoc : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 =
      x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) := by abel
  rw [hassoc, hcb3 _ _ (hcomm_tail5 0 1 2 3 4 5) (hsq 0), h12345_sq, h12345_cb]
  dsimp [triple6]
  simp only [mul_smul_comm, smul_smul, mul_add, smul_add, mul_assoc]
  norm_num; abel

private lemma kahlerB_cube_eq (δ : ℚ) :
    (kahlerB δ) ^ 3 =
      (6 : ℚ) • ∑ j : Fin 20,
        (sixfoldInvWeight δ (triple6 j).1 * sixfoldInvWeight δ (triple6 j).2.1 *
          sixfoldInvWeight δ (triple6 j).2.2) •
        (omegaPair (triple6 j).1 * omegaPair (triple6 j).2.1 * omegaPair (triple6 j).2.2) := by
  rw [kahlerB_eq_sum_omegaPair]
  have hcomm : ∀ a b : Fin 6,
      (sixfoldInvWeight δ a • omegaPair a) * (sixfoldInvWeight δ b • omegaPair b) =
      (sixfoldInvWeight δ b • omegaPair b) * (sixfoldInvWeight δ a • omegaPair a) := by
    intro a b
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (sixfoldInvWeight δ a),
      omegaPair_comm a b]
  have hsq : ∀ a : Fin 6,
      (sixfoldInvWeight δ a • omegaPair a) * (sixfoldInvWeight δ a • omegaPair a) = 0 := by
    intro a; simp [omegaPair_sq_zero]
  rw [sum6_cube_of_comm_sq_zero hcomm hsq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1; ring

/-- **UNIVERSAL `Ω₂₀(δ)` DECOMPOSITION IDENTITY (`omega20_exact_decomposition`)**:
**For every `δ ≠ 0`** (in particular non-norm `δ = 3` and `δ = 2`!), the symplectic Casimir `(3,3)`-class
on the 20-dimensional `W₂₀⁺(δ)` satisfies the exact identity
`Ω₂₀(δ) = -(4δ/3) · Ω_{6,inv}(δ)³ + 20 · Im(g₀ ∧ g₁ ∧ g₂ ∧ g₃ ∧ g₄ ∧ g₅)`! -/
theorem omega20_exact_decomposition (δ : ℚ) (hδ : δ ≠ 0) :
    omega20 δ hδ =
      (-(4 * δ / 3)) • (kahlerB δ) ^ 3 + (20 : ℚ) • weilFormB.2 := by
  rw [omega20_eq_sum_pairs δ hδ, kahlerB_cube_eq δ, smul_smul,
    show -(4 * δ / 3) * 6 = -8 * δ by ring, Finset.smul_sum, sum_fin20_eq_pairs]
  have h20 : (20 : ℚ) • weilFormB.2 = ∑ _o : Fin 10, (2 : ℚ) • weilFormB.2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  rw [h20, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  set j : Fin 20 := ⟨o.val, by omega⟩
  set γ : ℚ := δ⁻¹ * sixfoldStarCoeff δ j.rev
  rw [sixfoldEmbed_basisU δ hδ o, sixfoldEmbed_basisV δ hδ o]
  rw [pair_wedge_identity γ (gTriple_mem_deg3 j).1 (gTriple_mem_deg3 j).2
    (gTriple_mem_deg3 j.rev).1 (gTriple_mem_deg3 j.rev).2]
  rw [gTriple_mul_rev_clean o]
  have hc1 := cmulB_triple_conj (triple6 j).1 (triple6 j).2.1 (triple6 j).2.2
  have hc2 := cmulB_triple_conj (triple6 j.rev).1 (triple6 j.rev).2.1 (triple6 j.rev).2.2
  change _ • (_ • (cmulB (gTriple j) (cconjB (gTriple j))).2 -
    _ • (cmulB (gTriple j.rev) (cconjB (gTriple j.rev))).2 + _) = _
  dsimp only [gTriple] at hc1 hc2 ⊢
  rw [hc1, hc2]
  rcases coeff_identities δ hδ o with ⟨hi1, hi2, hi3⟩
  simp only [smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
  have hc_a :
      (-(sixfoldSympBlockEntry δ o)⁻¹ *
        (2 * (-8 * (sixfoldGSign (triple6 j).1 * sixfoldGSign (triple6 j).2.1 *
          sixfoldGSign (triple6 j).2.2)))) =
      -8 * δ * (sixfoldInvWeight δ (triple6 j).1 * sixfoldInvWeight δ (triple6 j).2.1 *
        sixfoldInvWeight δ (triple6 j).2.2) := by
    rw [← hi1]; ring
  have hc_b :
      (-(sixfoldSympBlockEntry δ o)⁻¹ *
        -(2 * γ ^ 2 * (-8 * (sixfoldGSign (triple6 j.rev).1 * sixfoldGSign (triple6 j.rev).2.1 *
          sixfoldGSign (triple6 j.rev).2.2)))) =
      -8 * δ * (sixfoldInvWeight δ (triple6 j.rev).1 * sixfoldInvWeight δ (triple6 j.rev).2.1 *
        sixfoldInvWeight δ (triple6 j.rev).2.2) := by
    rw [← hi2]; ring
  have hc_c : -(sixfoldSympBlockEntry δ o)⁻¹ * (4 * γ * tripleMergeSign j) = 2 := by
    rw [← hi3]; ring
  rw [hc_a, hc_b, hc_c]

/-- Künneth factorization of `weilFormB`:
`g₀∧g₁∧g₂∧g₃∧g₄∧g₅ = +(g₀∧g₁∧g₃∧g₄) ∧ (g₂∧g₅)`. -/
theorem weilFormB_eq_kunneth :
    weilFormB = cmulB (pullA weilReA, pullA weilImA) (pullE reG25E, pullE imG25E) := by
  have hsw : ∀ a b : Fin 6, cmulB (gVec a) (gVec b) = -cmulB (gVec b) (gVec a) := cmulB_gVec_swap
  have hreord : weilFormB =
      cmulB (cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 3)) (gVec 4))
        (cmulB (gVec 2) (gVec 5)) := by
    dsimp only [weilFormB]
    calc cmulB (cmulB (cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 2)) (gVec 3)) (gVec 4)) (gVec 5)
        = cmulB (cmulB (gVec 0) (gVec 1))
            (cmulB (cmulB (gVec 2) (gVec 3)) (cmulB (gVec 4) (gVec 5))) := by
          simp only [cmulB_assoc]
      _ = -cmulB (cmulB (gVec 0) (gVec 1))
            (cmulB (gVec 3) (cmulB (cmulB (gVec 2) (gVec 4)) (gVec 5))) := by
          rw [hsw 2 3]; simp only [cmulB_neg_left, cmulB_neg_right, cmulB_assoc]
      _ = cmulB (cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 3)) (gVec 4))
            (cmulB (gVec 2) (gVec 5)) := by
          rw [hsw 2 4]; simp only [cmulB_neg_left, cmulB_neg_right, neg_neg, cmulB_assoc]
  rw [hreord]
  have hpA : (pullA weilReA, pullA weilImA) =
      cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 3)) (gVec 4) := by
    have hpull_cmul : ∀ x y : CohA × CohA,
        (pullA (cmulA x y).1, pullA (cmulA x y).2) =
          cmulB (pullA x.1, pullA x.2) (pullA y.1, pullA y.2) := by
      intro x y; ext <;> simp [cmulA, cmulB]
    dsimp only [weilReA, weilImA, weilFormA]
    rw [hpull_cmul, hpull_cmul, hpull_cmul]
    simp [pullA_eA, gVec]
  have hpE : (pullE reG25E, pullE imG25E) = cmulB (gVec 2) (gVec 5) := by
    ext <;> dsimp only [reG25E, imG25E, cmulB, gVec] <;>
      simp only [map_add, map_sub, map_mul, pullE_eE, mul_neg, sub_neg_eq_add]
    · rfl
    · rw [sub_eq_add_neg, add_comm]; rfl
  rw [hpA, hpE]

/-- `Im(g₀∧…∧g₅) = π₁* w_re ∧ π₂* Im(g₂∧g₅) + π₁* w_im ∧ π₂* Re(g₂∧g₅)`. -/
theorem weilFormB_im_eq_kunneth :
    weilFormB.2 = pullA weilReA * pullE imG25E + pullA weilImA * pullE reG25E := by
  rw [weilFormB_eq_kunneth]; rfl

end CanonicalOmega20Decomposition

-- === SECTION 4: Full 35-Dimensional su(h₆(δ))-Invariance, Pure Hodge (3,3) and (1,1) ===

section LieDerivationAndHodgeTypes

/-- Unique graded derivation of any linear operator `M : V →ₗ[ℚ] V` on `ExteriorAlgebra ℚ V`
(via `TrivSqZeroExt` lifting): `D_M(ι v) = ι(M v)` and
`D_M(x * y) = x * D_M y + D_M x * y`. -/
def extDerivLin {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V) :
    V →ₗ[ℚ] TrivSqZeroExt (ExteriorAlgebra ℚ V) (ExteriorAlgebra ℚ V) where
  toFun v := TrivSqZeroExt.inl (ExteriorAlgebra.ι ℚ v) +
    TrivSqZeroExt.inr (ExteriorAlgebra.ι ℚ (M v))
  map_add' x y := by simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; abel
  map_smul' c x := by
    apply TrivSqZeroExt.ext
    · change (ExteriorAlgebra.ι ℚ (c • x) + 0) = c • (ExteriorAlgebra.ι ℚ x + 0)
      simp
    · change (0 + ExteriorAlgebra.ι ℚ (M (c • x))) = c • (0 + ExteriorAlgebra.ι ℚ (M x))
      simp

lemma extDerivLin_sq {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V) (v : V) :
    extDerivLin M v * extDerivLin M v = 0 := by
  apply TrivSqZeroExt.ext
  · simp [extDerivLin, TrivSqZeroExt.fst_mul]
  · simp only [extDerivLin, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, add_zero, zero_add]
    exact ExteriorAlgebra.ι_add_mul_swap v (M v)

/-- `TrivSqZeroExt` algebra lifting. -/
def extDerivAlg {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V) :
    ExteriorAlgebra ℚ V →ₐ[ℚ] TrivSqZeroExt (ExteriorAlgebra ℚ V) (ExteriorAlgebra ℚ V) :=
  ExteriorAlgebra.lift ℚ ⟨extDerivLin M, extDerivLin_sq M⟩

/-- **EXTERIOR ALGEBRA DERIVATION `extDeriv M`**: `D_M(ι v) = ι(M v)` and full Leibniz rule. -/
def extDeriv {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V) :
    ExteriorAlgebra ℚ V →ₗ[ℚ] ExteriorAlgebra ℚ V where
  toFun x := (extDerivAlg M x).snd
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

lemma extDerivAlg_fst {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V)
    (x : ExteriorAlgebra ℚ V) : (extDerivAlg M x).fst = x := by
  have hcomp : (TrivSqZeroExt.fstHom ℚ (ExteriorAlgebra ℚ V) (ExteriorAlgebra ℚ V)).comp
      (extDerivAlg M) = AlgHom.id ℚ (ExteriorAlgebra ℚ V) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext; intro v
    change ((extDerivAlg M) (ExteriorAlgebra.ι ℚ v)).fst = ExteriorAlgebra.ι ℚ v
    simp [extDerivAlg, extDerivLin]
  exact AlgHom.congr_fun hcomp x

lemma extDeriv_ι {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V) (v : V) :
    extDeriv M (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℚ (M v) := by
  simp [extDeriv, extDerivAlg, extDerivLin]

lemma extDeriv_mul {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V)
    (x y : ExteriorAlgebra ℚ V) :
    extDeriv M (x * y) = x * extDeriv M y + extDeriv M x * y := by
  dsimp only [extDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, TrivSqZeroExt.snd_mul, extDerivAlg_fst, extDerivAlg_fst]
  rfl

lemma extDeriv_pow_three {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V)
    {x : ExteriorAlgebra ℚ V} (hx : extDeriv M x = 0) :
    extDeriv M (x ^ 3) = 0 := by
  simp [pow_succ, extDeriv_mul, hx]

/-- Map from `V⁺` index to coordinate slot of `B_t = A_t × E²`: `0,1,4,2,3,5`. -/
def slotOfG : Fin 6 → Fin 6 := ![0, 1, 4, 2, 3, 5]

/-- Inverse map: `0,1,3,4,2,5` (`slotOfG (gOfSlot k) = k`). -/
def gOfSlot : Fin 6 → Fin 6 := ![0, 1, 3, 4, 2, 5]

/-- Lie algebra `su(h₆(δ))` membership: `tr X = 0` and `X^* H₆(δ) + H₆(δ) X = 0`. -/
def IsSuH6 (δ : ℚ) (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) : Prop :=
  (∑ a : Fin 6, X a a = (0, 0)) ∧
  ∀ a b : Fin 6,
    qsmul (sixfoldDiag δ a) (X a b) + qsmul (sixfoldDiag δ b) (qconj (X b a)) = (0, 0)

/-- Real linear operator of the matrix `X ∈ su(h₆(δ))` on `H¹(B_t, ℚ) = ℚ¹²`:
`D_X(g_b) = ∑_a X_{a,b} · g_a`. -/
def suH6RealOp (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v j :=
    let a := gOfSlot ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then
      ∑ b : Fin 6,
        ((X a b).1 * v ⟨2 * (slotOfG b).val, by omega⟩ +
         (X a b).2 * sixfoldGSign b * v ⟨2 * (slotOfG b).val + 1, by omega⟩)
    else
      sixfoldGSign a * ∑ b : Fin 6,
        ((-(X a b).2) * v ⟨2 * (slotOfG b).val, by omega⟩ +
         (X a b).1 * sixfoldGSign b * v ⟨2 * (slotOfG b).val + 1, by omega⟩)
  map_add' x y := by
    funext j; simp only [Pi.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

private lemma suH6RealOp_on_gVec (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (b : Fin 6) :
    (extDeriv (suH6RealOp X) (gVec b).1, extDeriv (suH6RealOp X) (gVec b).2) =
      ∑ a : Fin 6,
        ((X a b).1 • (gVec a).1 - (X a b).2 • (gVec a).2,
         (X a b).2 • (gVec a).1 + (X a b).1 • (gVec a).2) := by
  have heB_exp : ∀ w : Fin 12 → ℚ,
      ExteriorAlgebra.ι ℚ w = ∑ j : Fin 12, w j • eB j := by
    intro w
    have hw : w = ∑ j : Fin 12, w j • Pi.single j (1 : ℚ) := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, eB]
  have hsum12 : ∀ f : Fin 12 → CohB,
      ∑ j : Fin 12, f j =
        ∑ a : Fin 6,
          (f ⟨2 * (slotOfG a).val, by omega⟩ + f ⟨2 * (slotOfG a).val + 1, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_six]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    dsimp [slotOfG]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
        (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) =
      (f 0 + f 1) + (f 2 + f 3) + (f 8 + f 9) + (f 4 + f 5) + (f 6 + f 7) + (f 10 + f 11)
    abel
  have hslot_e : ∀ a : Fin 6,
      (gVec a).1 = eB ⟨2 * (slotOfG a).val, by omega⟩ ∧
      (gVec a).2 = sixfoldGSign a • eB ⟨2 * (slotOfG a).val + 1, by omega⟩ := by
    intro a; fin_cases a <;> simp [gVec, slotOfG, sixfoldGSign]
  have hslot_inj : ∀ {b' b : Fin 6}, slotOfG b' = slotOfG b → b' = b := by
    intro b' b hv
    have hg : ∀ c : Fin 6, gOfSlot (slotOfG c) = c := fun c ↦ by fin_cases c <;> rfl
    have hinv := congrArg gOfSlot hv
    rwa [hg, hg] at hinv
  have h1 := (hslot_e b).1
  have h2 := (hslot_e b).2
  set ib0 : Fin 12 := ⟨2 * (slotOfG b).val, by omega⟩
  set ib1 : Fin 12 := ⟨2 * (slotOfG b).val + 1, by omega⟩
  have hne_ev_ev : ∀ {b' : Fin 6}, b' ≠ b →
      (⟨2 * (slotOfG b').val, by omega⟩ : Fin 12) ≠ ib0 := by
    intro b' hb' h; apply hb'
    exact hslot_inj (Fin.ext (by have := congrArg Fin.val h; dsimp [ib0] at this; omega))
  have hne_od_ev : ∀ b' : Fin 6,
      (⟨2 * (slotOfG b').val + 1, by omega⟩ : Fin 12) ≠ ib0 := by
    intro b' h; have := congrArg Fin.val h; dsimp [ib0] at this; omega
  have hne_ev_od : ∀ b' : Fin 6,
      (⟨2 * (slotOfG b').val, by omega⟩ : Fin 12) ≠ ib1 := by
    intro b' h; have := congrArg Fin.val h; dsimp [ib1] at this; omega
  have hne_od_od : ∀ {b' : Fin 6}, b' ≠ b →
      (⟨2 * (slotOfG b').val + 1, by omega⟩ : Fin 12) ≠ ib1 := by
    intro b' hb' h; apply hb'
    exact hslot_inj (Fin.ext (by have := congrArg Fin.val h; dsimp [ib1] at this; omega))
  ext
  · dsimp only
    rw [h1, eB, extDeriv_ι, heB_exp, hsum12, Prod.fst_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(hslot_e a).1, (hslot_e a).2]
    dsimp only [suH6RealOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hm0 : (2 * (slotOfG a).val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * (slotOfG a).val + 1) % 2 = 0 := by omega
    have hg0 : gOfSlot ⟨2 * (slotOfG a).val / 2, by omega⟩ = a := by
      fin_cases a <;> rfl
    have hg1 : gOfSlot ⟨(2 * (slotOfG a).val + 1) / 2, by omega⟩ = a := by
      fin_cases a <;> rfl
    simp only [hm0, hm1, ↓reduceIte, hg0, hg1]
    have hsum_even : ∑ b' : Fin 6,
        ((X a b').1 * (Pi.single ib0 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val, by omega⟩ +
         (X a b').2 * sixfoldGSign b' *
           (Pi.single ib0 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val + 1, by omega⟩) = (X a b).1 := by
      rw [Finset.sum_eq_single b]
      · simp [ib0, Pi.single_eq_same]
      · intro b' _ hb'
        simp [Pi.single_eq_of_ne (hne_ev_ev hb'), Pi.single_eq_of_ne (hne_od_ev b')]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum_odd : ∑ b' : Fin 6,
        (-(X a b').2 * (Pi.single ib0 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val, by omega⟩ +
         (X a b').1 * sixfoldGSign b' *
           (Pi.single ib0 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val + 1, by omega⟩) = -(X a b).2 := by
      rw [Finset.sum_eq_single b]
      · simp [ib0, Pi.single_eq_same]
      · intro b' _ hb'
        simp [Pi.single_eq_of_ne (hne_ev_ev hb'), Pi.single_eq_of_ne (hne_od_ev b')]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsum_even, hsum_odd, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  · dsimp only
    rw [h2, map_smul, eB, extDeriv_ι, heB_exp, hsum12, Finset.smul_sum, Prod.snd_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(hslot_e a).1, (hslot_e a).2]
    dsimp only [suH6RealOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hm0 : (2 * (slotOfG a).val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * (slotOfG a).val + 1) % 2 = 0 := by omega
    have hg0 : gOfSlot ⟨2 * (slotOfG a).val / 2, by omega⟩ = a := by
      fin_cases a <;> rfl
    have hg1 : gOfSlot ⟨(2 * (slotOfG a).val + 1) / 2, by omega⟩ = a := by
      fin_cases a <;> rfl
    simp only [hm0, hm1, ↓reduceIte, hg0, hg1]
    have hsum_even : ∑ b' : Fin 6,
        ((X a b').1 * (Pi.single ib1 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val, by omega⟩ +
         (X a b').2 * sixfoldGSign b' *
           (Pi.single ib1 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val + 1, by omega⟩) = (X a b).2 * sixfoldGSign b := by
      rw [Finset.sum_eq_single b]
      · simp [ib1, Pi.single_eq_same]
      · intro b' _ hb'
        simp [Pi.single_eq_of_ne (hne_ev_od b'), Pi.single_eq_of_ne (hne_od_od hb')]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum_odd : ∑ b' : Fin 6,
        (-(X a b').2 * (Pi.single ib1 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val, by omega⟩ +
         (X a b').1 * sixfoldGSign b' *
           (Pi.single ib1 (1 : ℚ) : Fin 12 → ℚ)
            ⟨2 * (slotOfG b').val + 1, by omega⟩) = (X a b).1 * sixfoldGSign b := by
      rw [Finset.sum_eq_single b]
      · simp [ib1, Pi.single_eq_same]
      · intro b' _ hb'
        simp [Pi.single_eq_of_ne (hne_ev_od b'), Pi.single_eq_of_ne (hne_od_od hb')]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsgb : sixfoldGSign b * sixfoldGSign b = 1 := by fin_cases b <;> norm_num [sixfoldGSign]
    rw [hsum_even, hsum_odd, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; calc sixfoldGSign b * ((X a b).2 * sixfoldGSign b)
          = (X a b).2 * (sixfoldGSign b * sixfoldGSign b) := by ring
        _ = (X a b).2 := by rw [hsgb, mul_one]
    · congr 1; calc sixfoldGSign b * (sixfoldGSign a * ((X a b).1 * sixfoldGSign b))
          = (X a b).1 * sixfoldGSign a * (sixfoldGSign b * sixfoldGSign b) := by ring
        _ = (X a b).1 * sixfoldGSign a := by rw [hsgb, mul_one]

private lemma extDeriv_cmulB (M : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ)) (x y : CohB × CohB) :
    (extDeriv M (cmulB x y).1, extDeriv M (cmulB x y).2) =
      cmulB x (extDeriv M y.1, extDeriv M y.2) + cmulB (extDeriv M x.1, extDeriv M x.2) y := by
  ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;>
    simp only [map_sub, map_add, extDeriv_mul] <;> abel

private lemma suH6_annihilates_kahlerB (δ : ℚ) (hδ : δ ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuH6 δ X) :
    extDeriv (suH6RealOp X) (kahlerB δ) = 0 := by
  have hdiag : ∀ a : Fin 6, sixfoldDiag δ a ≠ 0 := fun a ↦ by
    fin_cases a <;> simp [sixfoldDiag, hδ]
  have hrel : ∀ a : Fin 6,
      sixfoldInvWeight δ a • omegaPair a =
        (-(1 / 2) * (sixfoldDiag δ a)⁻¹) • (cmulB (gVec a) (cconjB (gVec a))).2 := by
    intro a
    rw [cmulB_gVec_self_conj a, smul_smul]
    congr 1
    fin_cases a <;> (dsimp [sixfoldInvWeight, sixfoldDiag, sixfoldGSign]; field_simp [hδ])
  rw [kahlerB_eq_sum_omegaPair]
  simp_rw [hrel]
  rw [map_sum]
  have hterm : ∀ b : Fin 6,
      extDeriv (suH6RealOp X) ((cmulB (gVec b) (cconjB (gVec b))).2) =
        ∑ a : Fin 6,
          (((X a b).1 • (cmulB (gVec a) (cconjB (gVec b))).2 +
            (X a b).2 • (cmulB (gVec a) (cconjB (gVec b))).1) +
           ((X a b).1 • (cmulB (gVec b) (cconjB (gVec a))).2 -
            (X a b).2 • (cmulB (gVec b) (cconjB (gVec a))).1)) := by
    intro b
    have h1 := congrArg Prod.snd (extDeriv_cmulB (suH6RealOp X) (gVec b) (cconjB (gVec b)))
    have hg := suH6RealOp_on_gVec X b
    have hg1 := congrArg Prod.fst hg
    have hg2 := congrArg Prod.snd hg
    dsimp only [cmulB, cconjB, Prod.snd_add] at h1 hg1 hg2 ⊢
    rw [h1]
    simp only [map_neg, hg1, hg2, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, mul_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_neg]
    abel
  simp_rw [map_smul, hterm, Finset.smul_sum, smul_add]
  have hsplit : ∀ f g : Fin 6 → Fin 6 → CohB,
      ∑ b : Fin 6, ∑ a : Fin 6, (f b a + g b a) =
        (∑ b : Fin 6, ∑ a : Fin 6, f b a) + (∑ b : Fin 6, ∑ a : Fin 6, g b a) :=
    fun f g ↦ by simp only [Finset.sum_add_distrib]
  rw [hsplit]
  nth_rw 1 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hskew := hX.2 b a
  have hs1 := congrArg Prod.fst hskew
  have hs2 := congrArg Prod.snd hskew
  dsimp only [qsmul, qconj, Prod.fst_add, Prod.snd_add] at hs1 hs2
  have ha0 := hdiag a; have hb0 := hdiag b
  have hc1 : (-(1 / 2) * (sixfoldDiag δ a)⁻¹) * (X b a).1 +
      (-(1 / 2) * (sixfoldDiag δ b)⁻¹) * (X a b).1 = 0 := by
    have : sixfoldDiag δ b * (X b a).1 + sixfoldDiag δ a * (X a b).1 = 0 := hs1
    field_simp [ha0, hb0]; linarith
  have hc2 : (-(1 / 2) * (sixfoldDiag δ a)⁻¹) * (X b a).2 -
      (-(1 / 2) * (sixfoldDiag δ b)⁻¹) * (X a b).2 = 0 := by
    have : sixfoldDiag δ b * (X b a).2 - sixfoldDiag δ a * (X a b).2 = 0 := by linarith
    field_simp [ha0, hb0]; linarith
  simp only [smul_sub, smul_smul]
  have hgroup :
      ((-(1 / 2) * (sixfoldDiag δ b)⁻¹ * (X a b).1) • (cmulB (gVec a) (cconjB (gVec b))).2 +
       (-(1 / 2) * (sixfoldDiag δ b)⁻¹ * (X a b).2) • (cmulB (gVec a) (cconjB (gVec b))).1) +
      ((-(1 / 2) * (sixfoldDiag δ a)⁻¹ * (X b a).1) • (cmulB (gVec a) (cconjB (gVec b))).2 -
       (-(1 / 2) * (sixfoldDiag δ a)⁻¹ * (X b a).2) • (cmulB (gVec a) (cconjB (gVec b))).1) =
      ((-(1 / 2) * (sixfoldDiag δ a)⁻¹) * (X b a).1 +
        (-(1 / 2) * (sixfoldDiag δ b)⁻¹) * (X a b).1) • (cmulB (gVec a) (cconjB (gVec b))).2 +
      (-((-(1 / 2) * (sixfoldDiag δ a)⁻¹) * (X b a).2 -
        (-(1 / 2) * (sixfoldDiag δ b)⁻¹) * (X a b).2)) • (cmulB (gVec a) (cconjB (gVec b))).1 := by
    simp only [add_smul, sub_smul, neg_smul]; abel
  rw [hgroup, hc1, hc2, neg_zero, zero_smul, zero_smul, add_zero]

private lemma suH6_annihilates_weilFormB (δ : ℚ)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuH6 δ X) :
    extDeriv (suH6RealOp X) weilFormB.2 = 0 := by
  -- For any b, replacing gVec b in weilFormB by D_X(gVec b) gives (X b b) • weilFormB
  have hcmul_sum_r : ∀ (x : CohB × CohB) (f : Fin 6 → CohB × CohB),
      cmulB x (∑ a : Fin 6, f a) = ∑ a : Fin 6, cmulB x (f a) := by
    intro x f; ext <;> simp [cmulB, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcmul_sum_l : ∀ (f : Fin 6 → CohB × CohB) (y : CohB × CohB),
      cmulB (∑ a : Fin 6, f a) y = ∑ a : Fin 6, cmulB (f a) y := by
    intro f y; ext <;> simp [cmulB, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcmul_q : ∀ (z : ℚ × ℚ) (x y : CohB × CohB),
      cmulB (z.1 • x.1 - z.2 • x.2, z.2 • x.1 + z.1 • x.2) y =
        (z.1 • (cmulB x y).1 - z.2 • (cmulB x y).2,
         z.2 • (cmulB x y).1 + z.1 • (cmulB x y).2) := by
    intro z x y; ext <;> dsimp only [cmulB] <;>
      simp only [sub_mul, add_mul, smul_mul_assoc, smul_sub, smul_add] <;> abel
  have hcmul_qr : ∀ (z : ℚ × ℚ) (x y : CohB × CohB),
      cmulB x (z.1 • y.1 - z.2 • y.2, z.2 • y.1 + z.1 • y.2) =
        (z.1 • (cmulB x y).1 - z.2 • (cmulB x y).2,
         z.2 • (cmulB x y).1 + z.1 • (cmulB x y).2) := by
    intro z x y; ext <;> dsimp only [cmulB] <;>
      simp only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_add] <;> abel
  have hdup : ∀ (a : Fin 6) (l r : List (Fin 6)),
      (a ∈ l ∨ a ∈ r) →
      (l ++ a :: r).foldl (fun acc k ↦ cmulB acc (gVec k)) (1, 0) = 0 := by
    have hfold_append : ∀ (p q : List (Fin 6)) (init : CohB × CohB),
        (p ++ q).foldl (fun acc k ↦ cmulB acc (gVec k)) init =
          q.foldl (fun acc k ↦ cmulB acc (gVec k))
            (p.foldl (fun acc k ↦ cmulB acc (gVec k)) init) := fun p q init ↦ List.foldl_append
    have hfold_zero : ∀ (q : List (Fin 6)),
        q.foldl (fun acc k ↦ cmulB acc (gVec k)) (0 : CohB × CohB) = 0 := by
      intro q; induction q with
      | nil => rfl
      | cons k t ih =>
        dsimp only [List.foldl]
        have h0 : cmulB (0 : CohB × CohB) (gVec k) = 0 := by ext <;> simp [cmulB]
        rw [h0, ih]
    have hfold_neg : ∀ (q : List (Fin 6)) (x : CohB × CohB),
        q.foldl (fun acc k ↦ cmulB acc (gVec k)) (-x) =
          -(q.foldl (fun acc k ↦ cmulB acc (gVec k)) x) := by
      intro q; induction q with
      | nil => intro x; rfl
      | cons k t ih => intro x; dsimp only [List.foldl]; rw [cmulB_neg_left, ih]
    have hmul_zero_of_mem : ∀ (a : Fin 6) (p : List (Fin 6)) (init : CohB × CohB),
        a ∈ p →
        cmulB (p.foldl (fun acc k ↦ cmulB acc (gVec k)) init) (gVec a) = 0 := by
      intro a p
      induction p with
      | nil => intro _ h; cases h
      | cons b t ih =>
        intro init hmem
        simp only [List.mem_cons] at hmem
        dsimp only [List.foldl]
        rcases hmem with rfl | ht
        · clear ih
          suffices hbubble : ∀ (t' : List (Fin 6)) (x : CohB × CohB),
              cmulB (t'.foldl (fun acc k ↦ cmulB acc (gVec k)) (cmulB x (gVec a))) (gVec a) = 0 from
            hbubble t init
          intro t'
          induction t' with
          | nil =>
            intro x; dsimp only [List.foldl]; rw [cmulB_assoc, cmulB_gVec_sq_zero]
            ext <;> simp [cmulB]
          | cons c rest ih' =>
            intro x; dsimp only [List.foldl]
            rw [cmulB_assoc, cmulB_gVec_swap a c, cmulB_neg_right, ← cmulB_assoc, hfold_neg,
              cmulB_neg_left, ih' (cmulB x (gVec c)), neg_zero]
        · exact ih (cmulB init (gVec b)) ht
    intro a l r hor
    rcases hor with hl | hr
    · rw [hfold_append]; dsimp only [List.foldl]
      rw [hmul_zero_of_mem a l (1, 0) hl, hfold_zero]
    · rw [List.mem_iff_append] at hr
      rcases hr with ⟨r1, r2, rfl⟩
      have hre : l ++ a :: (r1 ++ a :: r2) = ((l ++ a :: r1) ++ [a]) ++ r2 := by simp
      rw [hre, hfold_append, hfold_append]
      dsimp only [List.foldl]
      have ha_in : a ∈ l ++ a :: r1 := by simp
      rw [hmul_zero_of_mem a (l ++ a :: r1) (1, 0) ha_in, hfold_zero]
  have hslot : ∀ (b : Fin 6) (l r : List (Fin 6)),
      l ++ b :: r = [0, 1, 2, 3, 4, 5] →
      r.foldl (fun acc k ↦ cmulB acc (gVec k))
        (cmulB (l.foldl (fun acc k ↦ cmulB acc (gVec k)) (1, 0))
          (extDeriv (suH6RealOp X) (gVec b).1, extDeriv (suH6RealOp X) (gVec b).2)) =
      ((X b b).1 • weilFormB.1 - (X b b).2 • weilFormB.2,
       (X b b).2 • weilFormB.1 + (X b b).1 • weilFormB.2) := by
    intro b l r hlr
    have hfold_sum : ∀ (q : List (Fin 6)) (f : Fin 6 → CohB × CohB),
        q.foldl (fun acc k ↦ cmulB acc (gVec k)) (∑ a : Fin 6, f a) =
          ∑ a : Fin 6, q.foldl (fun acc k ↦ cmulB acc (gVec k)) (f a) := by
      intro q; induction q with
      | nil => intro f; rfl
      | cons k t ih =>
        intro f; dsimp only [List.foldl]; rw [hcmul_sum_l, ih]
    have hfold_q : ∀ (q : List (Fin 6)) (z : ℚ × ℚ) (x : CohB × CohB),
        q.foldl (fun acc k ↦ cmulB acc (gVec k)) (z.1 • x.1 - z.2 • x.2, z.2 • x.1 + z.1 • x.2) =
          let y := q.foldl (fun acc k ↦ cmulB acc (gVec k)) x
          (z.1 • y.1 - z.2 • y.2, z.2 • y.1 + z.1 • y.2) := by
      intro q; induction q with
      | nil => intro z x; rfl
      | cons k t ih => intro z x; dsimp only [List.foldl]; rw [hcmul_q, ih]
    rw [suH6RealOp_on_gVec X b, hcmul_sum_r, hfold_sum]
    rw [Finset.sum_eq_single b]
    · rw [hcmul_qr, hfold_q]
      have hwb : r.foldl (fun acc k ↦ cmulB acc (gVec k))
          (cmulB (l.foldl (fun acc k ↦ cmulB acc (gVec k)) (1, 0)) (gVec b)) = weilFormB := by
        have h := congrArg (List.foldl (fun acc k ↦ cmulB acc (gVec k)) (1, 0)) hlr
        rw [List.foldl_append] at h
        dsimp only [List.foldl] at h
        rw [h]
        dsimp only [weilFormB]; ext <;> simp [cmulB]
      rw [hwb]
    · intro a _ hab
      rw [hcmul_qr, hfold_q]
      have ha_mem : a ∈ l ∨ a ∈ r := by
        have hmem : a ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases a <;> decide
        rw [← hlr, List.mem_append, List.mem_cons] at hmem
        rcases hmem with hl | rfl | hr
        · exact Or.inl hl
        · exact absurd rfl hab
        · exact Or.inr hr
      have hz := hdup a l r ha_mem
      rw [List.foldl_append] at hz
      dsimp only [List.foldl] at hz
      rw [hz]; simp
    · intro h; exact absurd (Finset.mem_univ b) h
  have hfull : (extDeriv (suH6RealOp X) weilFormB.1, extDeriv (suH6RealOp X) weilFormB.2) =
      ∑ b : Fin 6,
        ((X b b).1 • weilFormB.1 - (X b b).2 • weilFormB.2,
         (X b b).2 • weilFormB.1 + (X b b).1 • weilFormB.2) := by
    have h0 := hslot 0 [] [1, 2, 3, 4, 5] rfl
    have h1 := hslot 1 [0] [2, 3, 4, 5] rfl
    have h2 := hslot 2 [0, 1] [3, 4, 5] rfl
    have h3 := hslot 3 [0, 1, 2] [4, 5] rfl
    have h4 := hslot 4 [0, 1, 2, 3] [5] rfl
    have h5 := hslot 5 [0, 1, 2, 3, 4] [] rfl
    dsimp only [List.foldl] at h0 h1 h2 h3 h4 h5
    have h1l : ∀ x : CohB × CohB, cmulB (1, 0) x = x := fun x ↦ by ext <;> simp [cmulB]
    simp only [h1l] at h0 h1 h2 h3 h4 h5
    conv_lhs => dsimp only [weilFormB]
    rw [extDeriv_cmulB, extDeriv_cmulB, extDeriv_cmulB, extDeriv_cmulB, extDeriv_cmulB]
    have hadd_l : ∀ x y z : CohB × CohB, cmulB (x + y) z = cmulB x z + cmulB y z := fun x y z ↦ by
      ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;> noncomm_ring
    simp only [hadd_l, h0, h1, h2, h3, h4, h5, Fin.sum_univ_six]
    abel
  have htr1 : ∑ b : Fin 6, (X b b).1 = 0 := by
    have := congrArg Prod.fst hX.1; simpa only [Prod.fst_sum] using this
  have htr2 : ∑ b : Fin 6, (X b b).2 = 0 := by
    have := congrArg Prod.snd hX.1; simpa only [Prod.snd_sum] using this
  have hsnd := congrArg Prod.snd hfull
  dsimp only at hsnd
  rw [hsnd, Prod.snd_sum, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    htr2, htr1, zero_smul, zero_smul, add_zero]

/-- **FULL 35-DIMENSIONAL `su(h₆(δ))`-INVARIANCE (`omega20_suH6_invariant`)**:
For every `δ ≠ 0` and every `X ∈ su(h₆(δ))`, `D_X(Ω₂₀(δ)) = 0`! -/
theorem omega20_suH6_invariant (δ : ℚ) (hδ : δ ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuH6 δ X) :
    extDeriv (suH6RealOp X) (omega20 δ hδ) = 0 := by
  rw [omega20_exact_decomposition δ hδ, map_add, map_smul, map_smul,
    extDeriv_pow_three _ (suH6_annihilates_kahlerB δ hδ X hX),
    suH6_annihilates_weilFormB δ X hX, smul_zero, smul_zero, add_zero]

/-- The complex structure `J_B` on `B_t = A_t × E²` (`x_k ↦ -y_k`, `y_k ↦ +x_k`)
is precisely the diagonal operator `diag(i, i, i, -i, -i, -i)` inside `su(h₆(δ))`! -/
def hodgeMatrixB : Matrix (Fin 6) (Fin 6) (ℚ × ℚ) :=
  Matrix.diagonal fun a ↦ (0, sixfoldGSign a)

/-- Complex structure operator on `B_t`, `J_B : H¹(B_t, ℚ) →ₗ[ℚ] H¹(B_t, ℚ)`. -/
def hodgeOpB : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) := suH6RealOp hodgeMatrixB

/-- Complex structure operator on `E²`, `J_E : H¹(E², ℚ) →ₗ[ℚ] H¹(E², ℚ)`
(`e₀ ↦ -e₁, e₁ ↦ e₀, e₂ ↦ -e₃, e₃ ↦ e₂`). -/
def hodgeOpE : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v
    | 0 => v 1
    | 1 => -v 0
    | 2 => v 3
    | 3 => -v 2
  map_add' x y := by
    funext i
    fin_cases i
    · rfl
    · dsimp; ring
    · rfl
    · dsimp; ring
  map_smul' c x := by funext i; fin_cases i <;> simp

/-- **`Ω₂₀(δ)` IS A PURE HODGE `(3,3)`-CLASS (`omega20_is_pure_hodge33`)**:
For every `δ ≠ 0`, `D_{J_B}(Ω₂₀(δ)) = 0`. -/
theorem omega20_is_pure_hodge33 (δ : ℚ) (hδ : δ ≠ 0) :
    extDeriv hodgeOpB (omega20 δ hδ) = 0 := by
  refine omega20_suH6_invariant δ hδ hodgeMatrixB ⟨?_, ?_⟩
  · rw [Fin.sum_univ_six]; ext <;> simp [hodgeMatrixB, sixfoldGSign]
  · intro a b
    by_cases hab : a = b
    · subst hab; ext <;> simp [hodgeMatrixB, qsmul, qconj]
    · ext <;> simp [hodgeMatrixB, hab, Ne.symm hab, qsmul, qconj]

/-- **CONTRACTION CLASSES ON `E²` ARE PURE HODGE `(1,1)`-DIVISOR CLASSES
(`e2_contraction_classes_are_hodge11`)**:
Each of the classes `Re(g₂∧g₅)`, `Im(g₂∧g₅)`, and `Ω_{E,inv}(δ)` satisfies `D_{J_E} = 0`. -/
theorem e2_contraction_classes_are_hodge11 (δ : ℚ) :
    extDeriv hodgeOpE reG25E = 0 ∧
    extDeriv hodgeOpE imG25E = 0 ∧
    extDeriv hodgeOpE (kahlerE δ) = 0 := by
  have he0 : extDeriv hodgeOpE (eE 0) = -eE 1 := by
    dsimp only [eE]; rw [extDeriv_ι, ← map_neg]
    congr 1; funext i; fin_cases i <;> simp [hodgeOpE]
  have he1 : extDeriv hodgeOpE (eE 1) = eE 0 := by
    dsimp only [eE]; rw [extDeriv_ι]
    congr 1; funext i; fin_cases i <;> simp [hodgeOpE]
  have he2 : extDeriv hodgeOpE (eE 2) = -eE 3 := by
    dsimp only [eE]; rw [extDeriv_ι, ← map_neg]
    congr 1; funext i; fin_cases i <;> simp [hodgeOpE]
  have he3 : extDeriv hodgeOpE (eE 3) = eE 2 := by
    dsimp only [eE]; rw [extDeriv_ι]
    congr 1; funext i; fin_cases i <;> simp [hodgeOpE]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [reG25E]
    simp only [map_add, extDeriv_mul, he0, he1, he2, he3, mul_neg, neg_mul]
    abel
  · dsimp only [imG25E]
    simp only [map_sub, extDeriv_mul, he0, he1, he2, he3, mul_neg, neg_mul]
    abel
  · dsimp only [kahlerE]
    simp only [map_add, map_smul, extDeriv_mul, he0, he1, he2, he3, neg_mul,
      eE_sq_zero, neg_zero, add_zero, smul_zero]
end LieDerivationAndHodgeTypes

-- === SECTION 5: Recovery of W_K(A_t) via Pure Künneth Contraction and Algebraicity Equivalence ===

section KunnethRecoveryAndEquivalence

private lemma extMulOp_apply {n : ℕ} (k : Fin n) (F : Finset (Fin n) → ℚ) (s : Finset (Fin n)) :
    extMulOp n k F s =
      if k ∈ s then ((-1 : ℚ) ^ (s.filter (· < k)).card) * F (s.erase k) else 0 := rfl

private lemma extCoord_apply {n : ℕ} (x : ExteriorAlgebra ℚ (Fin n → ℚ)) (s : Finset (Fin n)) :
    extCoord n x s = extRep n x (fun t ↦ if t = ∅ then 1 else 0) s := rfl

private lemma intE2_apply (β : CohE) : intE2 β = extCoord 4 β Finset.univ := rfl

private lemma extCoord_e4_sorted {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    extCoord n (ExteriorAlgebra.ι ℚ (Pi.single a 1) * ExteriorAlgebra.ι ℚ (Pi.single b 1) *
      ExteriorAlgebra.ι ℚ (Pi.single c 1) * ExteriorAlgebra.ι ℚ (Pi.single d 1))
      ({a, b, c, d} : Finset (Fin n)) = 1 := by
  rw [extCoord_apply]
  simp only [map_mul, extRep_ι_single]
  change extMulOp n a (extMulOp n b (extMulOp n c (extMulOp n d
    (fun t ↦ if t = ∅ then 1 else 0)))) ({a, b, c, d} : Finset (Fin n)) = 1
  set s : Finset (Fin n) := {a, b, c, d}
  have hab' : a ≠ b := ne_of_lt hab
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have had' : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
  have hbc' : b ≠ c := ne_of_lt hbc
  have hbd' : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  have hcd' : c ≠ d := ne_of_lt hcd
  have ha_mem : a ∈ s := by simp [s]
  have hs1 : s.erase a = ({b, c, d} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, s]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hxa
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab'.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hac'.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨had'.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hs2 : ({b, c, d} : Finset (Fin n)).erase b = ({c, d} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl⟩
      · exact absurd rfl hxb
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hbc'.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hbd'.symm, Or.inr (Or.inr rfl)⟩
  have hs3 : ({c, d} : Finset (Fin n)).erase c = ({d} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl⟩
      · exact absurd rfl hxc
      · rfl
    · rintro rfl; exact ⟨hcd'.symm, Or.inr rfl⟩
  have hs4 : ({d} : Finset (Fin n)).erase d = ∅ := by simp
  have hf1 : (s.filter (· < a)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt, s,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact le_rfl
    · exact le_of_lt hab
    · exact le_of_lt (lt_trans hab hbc)
    · exact le_of_lt (lt_trans (lt_trans hab hbc) hcd)
  have hf2 : (({b, c, d} : Finset (Fin n)).filter (· < b)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact le_rfl
    · exact le_of_lt hbc
    · exact le_of_lt (lt_trans hbc hcd)
  have hf3 : (({c, d} : Finset (Fin n)).filter (· < c)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact le_rfl
    · exact le_of_lt hcd
  have hf4 : (({d} : Finset (Fin n)).filter (· < d)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and, not_lt]; rintro rfl; exact le_rfl
  simp only [extMulOp_apply, ha_mem, hs1, hs2, hs3, hs4, hf1, hf2, hf3, hf4,
    Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, Finset.card_empty, pow_zero,
    one_mul]

-- Fundamental class integrals on `E²` (Poincaré pairing)
private lemma intE2_e0123 : intE2 (eE 0 * eE 1 * eE 2 * eE 3) = 1 := by
  rw [intE2_apply, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  exact extCoord_e4_sorted (by decide) (by decide) (by decide)

private lemma intE2_eq_zero_of_deg_ne_four (β : CohE)
    (h : β = 1 ∨ (∃ a b : Fin 4, β = eE a * eE b)) : intE2 β = 0 := by
  rcases h with rfl | ⟨a, b, rfl⟩
  · rw [intE2_apply, extCoord_apply, map_one]
    change (if (Finset.univ : Finset (Fin 4)) = ∅ then (1 : ℚ) else 0) = 0
    have hne : (Finset.univ : Finset (Fin 4)) ≠ ∅ := by decide
    simp [hne]
  · rw [intE2_apply, extCoord_apply]
    simp only [map_mul, eE, extRep_ι_single]
    change extMulOp 4 a (extMulOp 4 b (fun s ↦ if s = ∅ then 1 else 0)) Finset.univ = 0
    simp only [extMulOp_apply, Finset.mem_univ, ↓reduceIte]
    have hne : ((Finset.univ : Finset (Fin 4)).erase a).erase b ≠ ∅ := by
      fin_cases a <;> fin_cases b <;> decide
    by_cases hb : b ∈ (Finset.univ : Finset (Fin 4)).erase a <;> simp [hb, hne]

private lemma e2_poincare_pairings (δ : ℚ) :
    intE2 (imG25E * imG25E) = -2 ∧
    intE2 (reG25E * reG25E) = -2 ∧
    intE2 (reG25E * imG25E) = 0 ∧
    intE2 (imG25E * reG25E) = 0 ∧
    intE2 (kahlerE δ * imG25E) = 0 ∧
    intE2 (kahlerE δ * reG25E) = 0 ∧
    intE2 (kahlerE δ * kahlerE δ) = 2 * δ⁻¹ ∧
    intE2 (imG25E * kahlerE δ) = 0 ∧
    intE2 (reG25E * kahlerE δ) = 0 := by
  have h10 : intE2 (eE 1 * eE 2 * eE 0 * eE 3) = 1 := by
    have h : eE 1 * eE 2 * eE 0 * eE 3 = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 1 * eE 2 * eE 0 * eE 3 = eE 1 * (eE 2 * eE 0) * eE 3 := by simp [mul_assoc]
        _ = -(eE 1 * eE 0 * eE 2 * eE 3) := by rw [eE_swap 2 0]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [eE_swap 1 0]; noncomm_ring
    rw [h, intE2_e0123]
  have h03 : intE2 (eE 0 * eE 3 * eE 1 * eE 2) = 1 := by
    have h : eE 0 * eE 3 * eE 1 * eE 2 = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 0 * eE 3 * eE 1 * eE 2 = eE 0 * (eE 3 * eE 1) * eE 2 := by simp [mul_assoc]
        _ = -(eE 0 * eE 1 * (eE 3 * eE 2)) := by rw [eE_swap 3 1]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [eE_swap 3 2]; noncomm_ring
    rw [h, intE2_e0123]
  have h02 : intE2 (eE 0 * eE 2 * eE 1 * eE 3) = -1 := by
    have h : eE 0 * eE 2 * eE 1 * eE 3 = -(eE 0 * eE 1 * eE 2 * eE 3) := by
      calc eE 0 * eE 2 * eE 1 * eE 3 = eE 0 * (eE 2 * eE 1) * eE 3 := by simp [mul_assoc]
        _ = -(eE 0 * eE 1 * eE 2 * eE 3) := by rw [eE_swap 2 1]; noncomm_ring
    rw [h, map_neg, intE2_e0123]
  have h13 : intE2 (eE 1 * eE 3 * eE 0 * eE 2) = -1 := by
    have h : eE 1 * eE 3 * eE 0 * eE 2 = -(eE 0 * eE 1 * eE 2 * eE 3) := by
      calc eE 1 * eE 3 * eE 0 * eE 2 = eE 1 * (eE 3 * eE 0) * eE 2 := by simp [mul_assoc]
        _ = -(eE 1 * eE 0 * (eE 3 * eE 2)) := by rw [eE_swap 3 0]; noncomm_ring
        _ = eE 0 * eE 1 * (eE 3 * eE 2) := by rw [eE_swap 1 0]; noncomm_ring
        _ = -(eE 0 * eE 1 * eE 2 * eE 3) := by rw [eE_swap 3 2]; noncomm_ring
    rw [h, map_neg, intE2_e0123]
  have h23 : intE2 (eE 2 * eE 3 * eE 0 * eE 1) = 1 := by
    have h : eE 2 * eE 3 * eE 0 * eE 1 = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 2 * eE 3 * eE 0 * eE 1 = eE 2 * (eE 3 * eE 0) * eE 1 := by simp [mul_assoc]
        _ = -(eE 2 * eE 0 * (eE 3 * eE 1)) := by rw [eE_swap 3 0]; noncomm_ring
        _ = eE 0 * eE 2 * (eE 3 * eE 1) := by rw [eE_swap 2 0]; noncomm_ring
        _ = -(eE 0 * (eE 2 * eE 1) * eE 3) := by rw [eE_swap 3 1]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [eE_swap 2 1]; noncomm_ring
    rw [h, intE2_e0123]
  have hz : ∀ a b c d : Fin 4, (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) →
      eE a * eE b * eE c * eE d = 0 := by
    intro a b c d h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eE_sq_zero, zero_mul, zero_mul]
    · calc eE a * eE b * eE a * eE d = -(eE a * eE a * eE b * eE d) := by
            rw [mul_assoc (eE a), eE_swap b a]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, zero_mul, neg_zero]
    · calc eE a * eE b * eE c * eE a = eE a * eE b * (eE c * eE a) := by simp [mul_assoc]
        _ = -(eE a * (eE b * eE a) * eE c) := by rw [eE_swap c a]; noncomm_ring
        _ = (eE a * eE a) * eE b * eE c := by rw [eE_swap b a]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, zero_mul]
    · rw [mul_assoc (eE a), eE_sq_zero, mul_zero, zero_mul]
    · calc eE a * eE b * eE c * eE b = eE a * (eE b * (eE c * eE b)) := by simp [mul_assoc]
        _ = -(eE a * ((eE b * eE b) * eE c)) := by rw [eE_swap c b]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, mul_zero, neg_zero]
    · rw [mul_assoc, mul_assoc, eE_sq_zero, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [imG25E]
    simp only [sub_mul, mul_sub, map_sub, ← mul_assoc]
    rw [hz 1 2 1 2 (by simp), hz 0 3 0 3 (by simp), map_zero, h10, h03]; ring
  · dsimp only [reG25E]
    simp only [add_mul, mul_add, map_add, ← mul_assoc]
    rw [hz 0 2 0 2 (by simp), hz 1 3 1 3 (by simp), map_zero, h02, h13]; ring
  · dsimp only [reG25E, imG25E]
    simp only [add_mul, mul_sub, map_add, map_sub, ← mul_assoc]
    rw [hz 0 2 1 2 (by simp), hz 0 2 0 3 (by simp), hz 1 3 1 2 (by simp), hz 1 3 0 3 (by simp),
      map_zero]; ring
  · dsimp only [reG25E, imG25E]
    simp only [sub_mul, mul_add, map_sub, map_add, ← mul_assoc]
    rw [hz 1 2 0 2 (by simp), hz 1 2 1 3 (by simp), hz 0 3 0 2 (by simp), hz 0 3 1 3 (by simp),
      map_zero]; ring
  · dsimp only [kahlerE, imG25E]
    simp only [add_mul, mul_sub, smul_mul_assoc, map_add, map_sub, map_smul, ← mul_assoc]
    rw [hz 0 1 1 2 (by simp), hz 0 1 0 3 (by simp), hz 2 3 1 2 (by simp), hz 2 3 0 3 (by simp),
      map_zero]; ring
  · dsimp only [kahlerE, reG25E]
    simp only [add_mul, mul_add, smul_mul_assoc, map_add, map_smul, ← mul_assoc]
    rw [hz 0 1 0 2 (by simp), hz 0 1 1 3 (by simp), hz 2 3 0 2 (by simp), hz 2 3 1 3 (by simp),
      map_zero]; ring
  · dsimp only [kahlerE]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, ← mul_assoc]
    rw [hz 0 1 0 1 (by simp), hz 2 3 2 3 (by simp), map_zero, intE2_e0123, h23]; ring
  · dsimp only [kahlerE, imG25E]
    simp only [sub_mul, mul_add, mul_smul_comm, map_sub, map_add, map_smul, ← mul_assoc]
    rw [hz 1 2 0 1 (by simp), hz 1 2 2 3 (by simp), hz 0 3 0 1 (by simp), hz 0 3 2 3 (by simp),
      map_zero]; ring
  · dsimp only [kahlerE, reG25E]
    simp only [add_mul, mul_add, mul_smul_comm, map_add, map_smul, ← mul_assoc]
    rw [hz 0 2 0 1 (by simp), hz 0 2 2 3 (by simp), hz 1 3 0 1 (by simp), hz 1 3 2 3 (by simp),
      map_zero]; ring

private lemma kahlerB_cube_kunneth (δ : ℚ) :
    (kahlerB δ) ^ 3 =
      pullA ((kahlerA δ) ^ 3) +
      (3 : ℚ) • (pullA ((kahlerA δ) ^ 2) * pullE (kahlerE δ)) +
      (3 : ℚ) • (pullA (kahlerA δ) * pullE ((kahlerE δ) ^ 2)) := by
  have hcomm : pullA (kahlerA δ) * pullE (kahlerE δ) = pullE (kahlerE δ) * pullA (kahlerA δ) := by
    have h2 : ∀ i j k l : Fin 12,
        (eB i * eB j) * (eB k * eB l) = (eB k * eB l) * (eB i * eB j) := by
      intro i j k l
      calc eB i * eB j * (eB k * eB l)
          = eB i * (eB j * eB k) * eB l := by simp [mul_assoc]
        _ = -(eB i * eB k * eB j * eB l) := by rw [eB_swap j k]; noncomm_ring
        _ = eB k * eB i * (eB j * eB l) := by rw [eB_swap i k]; noncomm_ring
        _ = -(eB k * (eB i * eB l) * eB j) := by rw [eB_swap j l]; noncomm_ring
        _ = eB k * eB l * (eB i * eB j) := by rw [eB_swap i l]; noncomm_ring
    dsimp only [kahlerA, kahlerE]
    simp only [map_add, map_mul, map_smul, pullA_eA, pullE_eE, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_add]
    conv_lhs => simp only [h2]
    abel
  have hE3 : (kahlerE δ) ^ 3 = 0 := by
    have hsq0 : (eE 0 * eE 1) * (eE 0 * eE 1) = 0 := by
      calc eE 0 * eE 1 * (eE 0 * eE 1) = eE 0 * (eE 1 * eE 0) * eE 1 := by simp [mul_assoc]
        _ = -((eE 0 * eE 0) * (eE 1 * eE 1)) := by rw [eE_swap 1 0]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, neg_zero]
    have hsq1 : (eE 2 * eE 3) * (eE 2 * eE 3) = 0 := by
      calc eE 2 * eE 3 * (eE 2 * eE 3) = eE 2 * (eE 3 * eE 2) * eE 3 := by simp [mul_assoc]
        _ = -((eE 2 * eE 2) * (eE 3 * eE 3)) := by rw [eE_swap 3 2]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, neg_zero]
    have hc : (eE 0 * eE 1) * (eE 2 * eE 3) = (eE 2 * eE 3) * (eE 0 * eE 1) := by
      calc eE 0 * eE 1 * (eE 2 * eE 3) = eE 0 * (eE 1 * eE 2) * eE 3 := by simp [mul_assoc]
        _ = -(eE 0 * eE 2 * eE 1 * eE 3) := by rw [eE_swap 1 2]; noncomm_ring
        _ = eE 2 * eE 0 * (eE 1 * eE 3) := by rw [eE_swap 0 2]; noncomm_ring
        _ = -(eE 2 * (eE 0 * eE 3) * eE 1) := by rw [eE_swap 1 3]; noncomm_ring
        _ = eE 2 * eE 3 * (eE 0 * eE 1) := by rw [eE_swap 0 3]; noncomm_ring
    dsimp only [kahlerE]
    set u := eE 0 * eE 1
    set v := δ⁻¹ • (eE 2 * eE 3)
    have huv : u * v = v * u := by simp only [u, v, mul_smul_comm, smul_mul_assoc, hc]
    have hv2 : v * v = 0 := by simp only [v, smul_mul_assoc, mul_smul_comm, hsq1, smul_zero]
    have huv2 : (u + v) * (u + v) = u * v + v * u := by
      rw [mul_add, add_mul, add_mul, hsq0, hv2, zero_add, add_zero, add_comm]
    calc (u + v) ^ 3 = (u + v) * ((u + v) * (u + v)) := by rw [pow_succ', sq]
      _ = (u + v) * (u * v + v * u) := by rw [huv2]
      _ = u * (u * v) + u * (v * u) + v * (u * v) + v * (v * u) := by
          simp only [add_mul, mul_add]; abel
      _ = 0 := by
          rw [← mul_assoc u u v, hsq0, zero_mul, zero_add, ← huv, ← mul_assoc u u v, hsq0,
            zero_mul, zero_add, huv, ← mul_assoc v v u, hv2, zero_mul, zero_add]
  dsimp only [kahlerB]
  set A := pullA (kahlerA δ)
  set E := pullE (kahlerE δ)
  have hE3' : E ^ 3 = 0 := by dsimp only [E]; rw [← map_pow, hE3, map_zero]
  have hA2E : A * E * A = A ^ 2 * E := by
    calc A * E * A = A * (E * A) := mul_assoc _ _ _
      _ = A * (A * E) := by rw [← hcomm]
      _ = A ^ 2 * E := by rw [← mul_assoc, sq]
  have hAE2 : E * A * E = A * E ^ 2 := by rw [← hcomm, mul_assoc, sq]
  have hEA2 : E * A * A = A ^ 2 * E := by
    calc E * A * A = A * E * A := by rw [← hcomm]
      _ = A ^ 2 * E := hA2E
  have hE2A : E * E * A = A * E ^ 2 := by
    calc E * E * A = E * (E * A) := mul_assoc _ _ _
      _ = E * (A * E) := by rw [← hcomm]
      _ = E * A * E := (mul_assoc _ _ _).symm
      _ = A * E ^ 2 := hAE2
  have hexp : (A + E) ^ 3 = A ^ 3 + (3 : ℚ) • (A ^ 2 * E) + (3 : ℚ) • (A * E ^ 2) + E ^ 3 := by
    calc (A + E) ^ 3 = (A + E) * (A + E) * (A + E) := by rw [pow_succ, sq]
      _ = A * A * A + (A * A * E + A * E * A + E * A * A) +
            (A * E * E + E * A * E + E * E * A) + E * E * E := by noncomm_ring
      _ = A ^ 3 + (A ^ 2 * E + A ^ 2 * E + A ^ 2 * E) +
            (A * E ^ 2 + A * E ^ 2 + A * E ^ 2) + E ^ 3 := by
          rw [hA2E, hEA2, hAE2, hE2A, show A * A * A = A ^ 3 by rw [pow_succ, sq],
            show E * E * E = E ^ 3 by rw [pow_succ, sq],
            show A * A * E = A ^ 2 * E by rw [sq],
            show A * E * E = A * E ^ 2 by rw [mul_assoc, sq]]
      _ = A ^ 3 + (3 : ℚ) • (A ^ 2 * E) + (3 : ℚ) • (A * E ^ 2) + E ^ 3 := by
          have h3 : ∀ z : CohB, z + z + z = (3 : ℚ) • z := fun z ↦ by
            rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
          rw [h3, h3]
  rw [hexp, hE3', add_zero]
  simp only [A, E, ← map_pow]

private lemma intE2_deg6_eq_zero (δ : ℚ) (β : CohE) (ν : CohE)
    (hβ : β = (kahlerE δ) ^ 2) (hν : ν = imG25E ∨ ν = reG25E ∨ ν = kahlerE δ) :
    intE2 (β * ν) = 0 := by
  subst hβ
  have h6 : (kahlerE δ) ^ 2 * ν = 0 := by
    have htop_mul : ∀ k : Fin 4, (eE 0 * eE 1 * eE 2 * eE 3) * eE k = 0 := by
      intro k
      fin_cases k
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 0
            = eE 0 * eE 1 * eE 2 * (eE 3 * eE 0) := by simp [mul_assoc]
          _ = -(eE 0 * eE 1 * (eE 2 * eE 0) * eE 3) := by rw [eE_swap 3 0]; noncomm_ring
          _ = eE 0 * (eE 1 * eE 0) * eE 2 * eE 3 := by rw [eE_swap 2 0]; noncomm_ring
          _ = -((eE 0 * eE 0) * eE 1 * eE 2 * eE 3) := by rw [eE_swap 1 0]; noncomm_ring
          _ = 0 := by rw [eE_sq_zero]; noncomm_ring
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 1
            = eE 0 * eE 1 * eE 2 * (eE 3 * eE 1) := by simp [mul_assoc]
          _ = -(eE 0 * eE 1 * (eE 2 * eE 1) * eE 3) := by rw [eE_swap 3 1]; noncomm_ring
          _ = eE 0 * (eE 1 * eE 1) * eE 2 * eE 3 := by rw [eE_swap 2 1]; noncomm_ring
          _ = 0 := by rw [eE_sq_zero]; noncomm_ring
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 2
            = eE 0 * eE 1 * eE 2 * (eE 3 * eE 2) := by simp [mul_assoc]
          _ = -(eE 0 * eE 1 * (eE 2 * eE 2) * eE 3) := by rw [eE_swap 3 2]; noncomm_ring
          _ = 0 := by rw [eE_sq_zero]; noncomm_ring
      · change eE 0 * eE 1 * eE 2 * eE 3 * eE 3 = 0; rw [mul_assoc, eE_sq_zero, mul_zero]
    have hsq0 : (eE 0 * eE 1) * (eE 0 * eE 1) = 0 := by
      calc eE 0 * eE 1 * (eE 0 * eE 1) = eE 0 * (eE 1 * eE 0) * eE 1 := by simp [mul_assoc]
        _ = -((eE 0 * eE 0) * (eE 1 * eE 1)) := by rw [eE_swap 1 0]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, neg_zero]
    have hsq1 : (eE 2 * eE 3) * (eE 2 * eE 3) = 0 := by
      calc eE 2 * eE 3 * (eE 2 * eE 3) = eE 2 * (eE 3 * eE 2) * eE 3 := by simp [mul_assoc]
        _ = -((eE 2 * eE 2) * (eE 3 * eE 3)) := by rw [eE_swap 3 2]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero, zero_mul, neg_zero]
    have hc : (eE 2 * eE 3) * (eE 0 * eE 1) = (eE 0 * eE 1) * (eE 2 * eE 3) := by
      calc eE 2 * eE 3 * (eE 0 * eE 1) = eE 2 * (eE 3 * eE 0) * eE 1 := by simp [mul_assoc]
        _ = -(eE 2 * eE 0 * eE 3 * eE 1) := by rw [eE_swap 3 0]; noncomm_ring
        _ = eE 0 * eE 2 * (eE 3 * eE 1) := by rw [eE_swap 2 0]; noncomm_ring
        _ = -(eE 0 * (eE 2 * eE 1) * eE 3) := by rw [eE_swap 3 1]; noncomm_ring
        _ = eE 0 * eE 1 * (eE 2 * eE 3) := by rw [eE_swap 2 1]; noncomm_ring
    have he2 : (kahlerE δ) ^ 2 = (2 * δ⁻¹) • (eE 0 * eE 1 * eE 2 * eE 3) := by
      dsimp only [kahlerE]
      rw [sq, add_mul, mul_add, mul_add, hsq0, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, hsq1, smul_zero, smul_zero, zero_add, add_zero, hc, ← add_smul,
        show δ⁻¹ + δ⁻¹ = 2 * δ⁻¹ by ring, ← mul_assoc]
    rw [he2, smul_mul_assoc]
    rcases hν with rfl | rfl | rfl
    · dsimp only [imG25E]
      rw [mul_sub, ← mul_assoc, htop_mul 1, zero_mul, ← mul_assoc, htop_mul 0, zero_mul,
        sub_self, smul_zero]
    · dsimp only [reG25E]
      rw [mul_add, ← mul_assoc, htop_mul 0, zero_mul, ← mul_assoc, htop_mul 1, zero_mul,
        add_zero, smul_zero]
    · dsimp only [kahlerE]
      rw [mul_add, mul_smul_comm, ← mul_assoc, htop_mul 0, zero_mul, ← mul_assoc, htop_mul 2,
        zero_mul, smul_zero, add_zero, smul_zero]
  rw [h6, map_zero]

private lemma intE2_one_mul (δ : ℚ) (ν : CohE)
    (hν : ν = imG25E ∨ ν = reG25E ∨ ν = kahlerE δ) : intE2 (1 * ν) = 0 := by
  rw [one_mul]
  rcases hν with rfl | rfl | rfl
  · dsimp only [imG25E]; rw [map_sub, intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨1, 2, rfl⟩),
      intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨0, 3, rfl⟩), sub_self]
  · dsimp only [reG25E]; rw [map_add, intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨0, 2, rfl⟩),
      intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨1, 3, rfl⟩), add_zero]
  · dsimp only [kahlerE]; rw [map_add, map_smul,
      intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨0, 1, rfl⟩),
      intE2_eq_zero_of_deg_ne_four _ (Or.inr ⟨2, 3, rfl⟩), smul_zero, add_zero]

/-- **PURE WEIL RECOVERY VIA EXACT KÜNNETH CONTRACTION (`omega20_exact_kunneth_contractions`)**:
**For every `δ ≠ 0`** (in particular non-norm `δ = 3` and `δ = 2`!), the contractions of the unique canonical `(3,3)`-class
`Ω₂₀(δ) ∈ ⋀² W₂₀⁺(δ) ⊂ H⁶(A_t × E², ℚ)` with `(1,1)`-divisor classes on `E²`
**purely with zero contamination** yield the classes `w_re`, `w_im`, and `Ω_{A,inv}(δ)²`:
1. `⟨Ω₂₀(δ), Im(g₂∧g₅)⟩ = -40 · w_re`,
2. `⟨Ω₂₀(δ), Re(g₂∧g₅)⟩ = -40 · w_im`,
3. `⟨Ω₂₀(δ), Ω_{E,inv}(δ)⟩ = -8 · Ω_{A,inv}(δ)²`. -/
theorem omega20_exact_kunneth_contractions (δ : ℚ) (hδ : δ ≠ 0) :
    contractE2 (omega20 δ hδ) imG25E = (-40 : ℚ) • weilReA ∧
    contractE2 (omega20 δ hδ) reG25E = (-40 : ℚ) • weilImA ∧
    contractE2 (omega20 δ hδ) (kahlerE δ) = (-8 : ℚ) • (kahlerA δ) ^ 2 := by
  have hcontract_expand : ∀ ν : CohE,
      contractE2 (omega20 δ hδ) ν =
        (-(4 * δ / 3)) • (intE2 (1 * ν) • (kahlerA δ) ^ 3 +
          (3 : ℚ) • (intE2 (kahlerE δ * ν) • (kahlerA δ) ^ 2) +
          (3 : ℚ) • (intE2 ((kahlerE δ) ^ 2 * ν) • kahlerA δ)) +
        (20 : ℚ) • (intE2 (imG25E * ν) • weilReA + intE2 (reG25E * ν) • weilImA) := by
    intro ν
    rw [omega20_exact_decomposition δ hδ, kahlerB_cube_kunneth δ, weilFormB_im_eq_kunneth]
    have h1 : pullA ((kahlerA δ) ^ 3) = pullA ((kahlerA δ) ^ 3) * pullE (1 : CohE) := by simp
    have hadd : ∀ x y : CohB, contractE2 (x + y) ν = contractE2 x ν + contractE2 y ν :=
      fun x y ↦ by dsimp only [contractE2]; rw [add_mul, map_add]
    have hsmul : ∀ (c : ℚ) (x : CohB), contractE2 (c • x) ν = c • contractE2 x ν :=
      fun c x ↦ by dsimp only [contractE2]; rw [smul_mul_assoc, map_smul]
    simp only [hadd, hsmul]
    rw [h1]
    simp only [contractE2_pullA_mul_pullE]
  rcases e2_poincare_pairings δ with ⟨hii, hrr, hri, hir, hki, hkr, hkk, hik, hrk⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hcontract_expand imG25E, intE2_one_mul δ imG25E (Or.inl rfl),
      intE2_deg6_eq_zero δ _ _ rfl (Or.inl rfl), hki, hii, hri]
    simp only [zero_smul, smul_zero, add_zero, zero_add, smul_smul]
    module
  · rw [hcontract_expand reG25E, intE2_one_mul δ reG25E (Or.inr (Or.inl rfl)),
      intE2_deg6_eq_zero δ _ _ rfl (Or.inr (Or.inl rfl)), hkr, hir, hrr]
    simp only [zero_smul, smul_zero, add_zero, zero_add, smul_smul]
    module
  · rw [hcontract_expand (kahlerE δ), intE2_one_mul δ (kahlerE δ) (Or.inr (Or.inr rfl)),
      intE2_deg6_eq_zero δ _ _ rfl (Or.inr (Or.inr rfl)), hkk, hik, hrk]
    simp only [zero_smul, smul_zero, add_zero, zero_add, smul_smul]
    congr 1; field_simp [hδ]; ring

-- --- Linear independence of Weil and Kähler classes on A_t ---

private lemma extCoord8_eA4 (a b c d : Fin 8) (s : Finset (Fin 8)) :
    extCoord 8 (eA a * eA b * eA c * eA d) s =
      extMulOp 8 a (extMulOp 8 b (extMulOp 8 c (extMulOp 8 d
        (fun t ↦ if t = ∅ then 1 else 0)))) s := by
  rw [extCoord_apply]
  simp only [map_mul, eA, extRep_ι_single]; rfl

private lemma extCoord8_eA4_zero_of_not_mem (a b c d : Fin 8) (s : Finset (Fin 8))
    (h : a ∉ s ∨ b ∉ s ∨ c ∉ s ∨ d ∉ s) :
    extCoord 8 (eA a * eA b * eA c * eA d) s = 0 := by
  rw [extCoord8_eA4]
  simp only [extMulOp_apply]
  rcases h with ha | hb | hc | hd
  · simp [ha]
  · by_cases ha : a ∈ s <;> simp [ha, Finset.mem_erase, hb]
  · by_cases ha : a ∈ s
    · by_cases hb : b ∈ s.erase a <;> simp [ha, hb, Finset.mem_erase, hc]
    · simp [ha]
  · by_cases ha : a ∈ s
    · by_cases hb : b ∈ s.erase a
      · by_cases hc : c ∈ (s.erase a).erase b <;> simp [ha, hb, hc, Finset.mem_erase, hd]
      · simp [ha, hb]
    · simp [ha]

private lemma extCoord8_eA4_sorted {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    extCoord 8 (eA a * eA b * eA c * eA d) ({a, b, c, d} : Finset (Fin 8)) = 1 :=
  extCoord_e4_sorted hab hbc hcd

/-- **`{Ω_{A,inv}(δ)², w_re, w_im}` IS LINEARLY INDEPENDENT (`suInvariantsA_linearIndependent`)**:
The 3 `su(h_δ)`-invariant classes in `H⁴(A_t, ℚ)` (`Ω_{A,inv}(δ)²`, `w_re`, `w_im`) are linearly independent
for every `δ` (hence `W_K(A_t)` is strictly 2-dimensional!). -/
theorem suInvariantsA_linearIndependent (δ : ℚ) :
    LinearIndependent ℚ ![(kahlerA δ) ^ 2, weilReA, weilImA] := by
  let s0 : Finset (Fin 8) := {0, 1, 2, 3}
  let s1 : Finset (Fin 8) := {0, 2, 4, 6}
  let s2 : Finset (Fin 8) := {0, 2, 4, 7}
  have h2301 : extCoord 8 (eA 2 * eA 3 * eA 0 * eA 1) s0 = 1 := by
    have h : eA 2 * eA 3 * eA 0 * eA 1 = eA 0 * eA 1 * eA 2 * eA 3 := by
      calc eA 2 * eA 3 * eA 0 * eA 1 = eA 2 * (eA 3 * eA 0) * eA 1 := by simp [mul_assoc]
        _ = -(eA 2 * eA 0 * (eA 3 * eA 1)) := by rw [eA_swap 3 0]; noncomm_ring
        _ = eA 0 * eA 2 * (eA 3 * eA 1) := by rw [eA_swap 2 0]; noncomm_ring
        _ = -(eA 0 * (eA 2 * eA 1) * eA 3) := by rw [eA_swap 3 1]; noncomm_ring
        _ = eA 0 * eA 1 * eA 2 * eA 3 := by rw [eA_swap 2 1]; noncomm_ring
    rw [h]; exact extCoord8_eA4_sorted (by decide) (by decide) (by decide)
  have hz_dup : ∀ a b : Fin 8, eA a * eA b * eA a * eA b = 0 := fun a b ↦ by
    calc eA a * eA b * eA a * eA b = eA a * (eA b * eA a) * eA b := by simp [mul_assoc]
      _ = -((eA a * eA a) * (eA b * eA b)) := by rw [eA_swap b a]; noncomm_ring
      _ = 0 := by rw [eA_sq_zero, zero_mul, neg_zero]
  have hK0 : extCoord 8 ((kahlerA δ) ^ 2) s0 = 2 := by
    rw [sq]; dsimp only [kahlerA]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, ← mul_assoc,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz_dup 0 1, hz_dup 2 3, hz_dup 4 5, hz_dup 6 7, map_zero, Pi.zero_apply]
    rw [extCoord8_eA4_sorted (by decide) (by decide) (by decide), h2301]
    simp [extCoord8_eA4_zero_of_not_mem, s0]
    norm_num
  have hK1 : extCoord 8 ((kahlerA δ) ^ 2) s1 = 0 := by
    rw [sq]; dsimp only [kahlerA]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, ← mul_assoc,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [extCoord8_eA4_zero_of_not_mem, s1]
  have hK2 : extCoord 8 ((kahlerA δ) ^ 2) s2 = 0 := by
    rw [sq]; dsimp only [kahlerA]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, ← mul_assoc,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [extCoord8_eA4_zero_of_not_mem, s2]
  have hRe0 : extCoord 8 weilReA s0 = 0 := by
    dsimp only [weilReA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    simp [extCoord8_eA4_zero_of_not_mem, s0]
  have hRe1 : extCoord 8 weilReA s1 = 1 := by
    dsimp only [weilReA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    rw [extCoord8_eA4_sorted (by decide) (by decide) (by decide)]
    simp [extCoord8_eA4_zero_of_not_mem, s1]
  have hRe2 : extCoord 8 weilReA s2 = 0 := by
    dsimp only [weilReA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    simp [extCoord8_eA4_zero_of_not_mem, s2]
  have hIm0 : extCoord 8 weilImA s0 = 0 := by
    dsimp only [weilImA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    simp [extCoord8_eA4_zero_of_not_mem, s0]
  have hIm1 : extCoord 8 weilImA s1 = 0 := by
    dsimp only [weilImA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    simp [extCoord8_eA4_zero_of_not_mem, s1]
  have hIm2 : extCoord 8 weilImA s2 = -1 := by
    dsimp only [weilImA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, neg_mul, mul_neg, map_add, map_sub, map_neg, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
    rw [extCoord8_eA4_sorted (by decide) (by decide) (by decide)]
    simp [extCoord8_eA4_zero_of_not_mem, s2]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have e0 := congrArg (fun x ↦ extCoord 8 x s0) hc
  have e1 := congrArg (fun x ↦ extCoord 8 x s1) hc
  have e2 := congrArg (fun x ↦ extCoord 8 x s2) hc
  simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at e0 e1 e2
  rw [hK0, hRe0, hIm0] at e0
  rw [hK1, hRe1, hIm1] at e1
  rw [hK2, hRe2, hIm2] at e2
  intro i; fin_cases i <;> (dsimp at *; linarith)

/-- The 2-dimensional Weil subspace on `A_t`, `W_K(A_t) = span_ℚ{w_re, w_im} ⊂ H⁴(A_t, ℚ)`. -/
def weilSpaceA : Submodule ℚ CohA := Submodule.span ℚ {weilReA, weilImA}

/-- **`W_K(A_t)` TAM 2-BOYUTLUDUR (`weilSpaceA_finrank_eq_two`)**. -/
theorem weilSpaceA_finrank_eq_two : Module.finrank ℚ weilSpaceA = 2 := by
  have hli3 := suInvariantsA_linearIndependent 1
  have hli2 : LinearIndependent ℚ ![weilReA, weilImA] := by
    let f : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
    have hcomp := hli3.comp f f.injective
    convert hcomp using 1
    funext i; fin_cases i <;> rfl
  have hspan : Submodule.span ℚ (Set.range ![weilReA, weilImA]) = weilSpaceA := by
    dsimp only [weilSpaceA]; congr 1; ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> simp
  rw [← hspan, finrank_span_eq_card hli2, Fintype.card_fin]

/-- Contraction image of `W₂₀⁺(δ) ∧ W₂₀⁺(δ)` with `(1,1)`-divisor classes on `E²`
(in `H⁴(A_t, ℚ)`). -/
def sixfoldHodge11ContractionImage (δ : ℚ) : Submodule ℚ CohA :=
  Submodule.span ℚ
    {y | ∃ α ∈ sixfoldWedgeSpan δ, ∃ ν : CohE, extDeriv hodgeOpE ν = 0 ∧ y = contractE2 α ν}

/-- **UNCONDITIONAL FULL WEIL RECOVERY (`sixfold_omega20_recovers_full_weilSpace`)**:
For every `δ ≠ 0` (in particular non-norm `δ = 3` and `δ = 2`!), the contractions of classes in
`W₂₀⁺(δ) ∧ W₂₀⁺(δ)` with `(1,1)`-divisor classes on `E²` completely span **the entire 2-dimensional Weil space `W_K(A_t)`**
and the polarization square `(Ω_{A,inv}(δ))²`! -/
theorem sixfold_omega20_recovers_full_weilSpace (δ : ℚ) (hδ : δ ≠ 0) :
    weilSpaceA ≤ sixfoldHodge11ContractionImage δ ∧
    (kahlerA δ) ^ 2 ∈ sixfoldHodge11ContractionImage δ := by
  rcases omega20_exact_kunneth_contractions δ hδ with ⟨hre, him, hkah⟩
  rcases e2_contraction_classes_are_hodge11 δ with ⟨h11_re, h11_im, h11_k⟩
  have hmem := omega20_mem_wedgeSpan δ hδ
  have hwre : weilReA ∈ sixfoldHodge11ContractionImage δ := by
    have h1 : (-40 : ℚ) • weilReA ∈ sixfoldHodge11ContractionImage δ :=
      Submodule.subset_span ⟨omega20 δ hδ, hmem, imG25E, h11_im, hre.symm⟩
    have h2 := Submodule.smul_mem _ (-1 / 40 : ℚ) h1
    rw [smul_smul, show (-1 / 40 : ℚ) * -40 = 1 by norm_num, one_smul] at h2
    exact h2
  have hwim : weilImA ∈ sixfoldHodge11ContractionImage δ := by
    have h1 : (-40 : ℚ) • weilImA ∈ sixfoldHodge11ContractionImage δ :=
      Submodule.subset_span ⟨omega20 δ hδ, hmem, reG25E, h11_re, him.symm⟩
    have h2 := Submodule.smul_mem _ (-1 / 40 : ℚ) h1
    rw [smul_smul, show (-1 / 40 : ℚ) * -40 = 1 by norm_num, one_smul] at h2
    exact h2
  have hka : (kahlerA δ) ^ 2 ∈ sixfoldHodge11ContractionImage δ := by
    have h1 : (-8 : ℚ) • (kahlerA δ) ^ 2 ∈ sixfoldHodge11ContractionImage δ :=
      Submodule.subset_span ⟨omega20 δ hδ, hmem, kahlerE δ, h11_k, hkah.symm⟩
    have h2 := Submodule.smul_mem _ (-1 / 8 : ℚ) h1
    rw [smul_smul, show (-1 / 8 : ℚ) * -8 = 1 by norm_num, one_smul] at h2
    exact h2
  refine ⟨?_, hka⟩
  rw [weilSpaceA, Submodule.span_le]
  rintro x (rfl | rfl)
  · exact hwre
  · exact hwim

/-- **ALGEBRAICITY EQUIVALENCE (`sixfold_omega20_algebraicity_equiv`)**:
For algebraic cycle subspaces `AlgB, AlgA` in `H•(B_t, ℚ)` and `H•(A_t, ℚ)`
(closed under `(1,1)`-divisor cup product / fiber pushforward and with `Ω_{6,inv}(δ)³ ∈ AlgB`):
`Ω₂₀(δ) ∈ AlgB  ↔  W_K(A_t) ≤ AlgA`!
(Directly as a subspace equivalence, without using any conditional `structure`!) -/
theorem sixfold_omega20_algebraicity_equiv (δ : ℚ) (hδ : δ ≠ 0)
    (AlgB : Submodule ℚ CohB) (AlgA : Submodule ℚ CohA)
    (hPush : ∀ α ∈ AlgB, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → contractE2 α ν ∈ AlgA)
    (hProd : ∀ β ∈ AlgA, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → pullA β * pullE ν ∈ AlgB)
    (hKah : (kahlerB δ) ^ 3 ∈ AlgB) :
    omega20 δ hδ ∈ AlgB ↔ weilSpaceA ≤ AlgA := by
  rcases omega20_exact_kunneth_contractions δ hδ with ⟨hre, him, _⟩
  rcases e2_contraction_classes_are_hodge11 δ with ⟨h11_re, h11_im, _⟩
  constructor
  · intro hOm
    rw [weilSpaceA, Submodule.span_le]
    rintro x (rfl | rfl)
    · have h1 : (-40 : ℚ) • weilReA ∈ AlgA := hre ▸ hPush _ hOm imG25E h11_im
      have h2 := AlgA.smul_mem (-1 / 40 : ℚ) h1
      rwa [smul_smul, show (-1 / 40 : ℚ) * -40 = 1 by norm_num, one_smul] at h2
    · have h1 : (-40 : ℚ) • weilImA ∈ AlgA := him ▸ hPush _ hOm reG25E h11_re
      have h2 := AlgA.smul_mem (-1 / 40 : ℚ) h1
      rwa [smul_smul, show (-1 / 40 : ℚ) * -40 = 1 by norm_num, one_smul] at h2
  · intro hW
    have hwre : weilReA ∈ AlgA := hW (Submodule.subset_span (by simp))
    have hwim : weilImA ∈ AlgA := hW (Submodule.subset_span (by simp))
    rw [omega20_exact_decomposition δ hδ, weilFormB_im_eq_kunneth]
    exact AlgB.add_mem (AlgB.smul_mem _ hKah)
      (AlgB.smul_mem _ (AlgB.add_mem (hProd _ hwre imG25E h11_im) (hProd _ hwim reG25E h11_re)))

/-- **PHASE 39 FULL UNCONDITIONAL SYNTHESIS (`phase39_sixfold_casimir_weil_recovery_synthesis`)**:
For **every `δ ≠ 0`** including non-norm `δ = 3` (`K = ℚ(i)`), with zero `structure`s:
1. On the 4-fold `A_t` (`δ = 3`), `V₁₂` is irreducible and K3 descent is impossible (Phase 38);
2. On the 6-fold `B_t = A_t × E²`, in the `K`-amplitude on `W₂₀⁺(δ)` (`dim = 20`, CY3 `(1,9,9,1)`),
   `Re B = 0` and `M = Im B` is a full-rank (`rank = 20`, `M * M⁻¹ = 1`) symplectic
   polarization;
3. The canonical Casimir `(3,3)`-class `Ω₂₀(δ) ∈ ⋀² W₂₀⁺(δ)` is fully 35-dimensional `su(h₆(δ))`-invariant
   and a pure Hodge `(3,3)`-class, satisfying the expansion `-(4δ/3) Ω_{6,inv}(δ)³ + 20 Im(g₀∧…∧g₅)`;
4. Künneth contractions of `Ω₂₀(δ)` with `(1,1)`-divisor classes on `E²` yield, with zero contamination,
   `-40 · w_re`, `-40 · w_im`, and `-8 · Ω_{A,inv}(δ)²`, completely recovering the entire 2-dimensional
   Weil space `W_K(A_t)`! -/
theorem phase39_sixfold_casimir_weil_recovery_synthesis (δ : ℚ) (hδ : δ ≠ 0) :
    (∀ U : Submodule ℚ ExtTwoK4, IsSuInvariant 3 U → U = ⊥ ∨ U = ⊤) ∧
    (∀ u v : sixfoldCY3Subspace δ, (sixfoldWedgeAmp u.val v.val).1 = 0) ∧
    (sixfoldSympMatrix δ hδ * sixfoldSympMatrixInv δ = 1 ∧
      sixfoldSympMatrixInv δ * sixfoldSympMatrix δ hδ = 1) ∧
    (∀ X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ), IsSuH6 δ X →
      extDeriv (suH6RealOp X) (omega20 δ hδ) = 0) ∧
    (extDeriv hodgeOpB (omega20 δ hδ) = 0) ∧
    (omega20 δ hδ = (-(4 * δ / 3)) • (kahlerB δ) ^ 3 + (20 : ℚ) • weilFormB.2) ∧
    (contractE2 (omega20 δ hδ) imG25E = (-40 : ℚ) • weilReA ∧
      contractE2 (omega20 δ hδ) reG25E = (-40 : ℚ) • weilImA ∧
      contractE2 (omega20 δ hδ) (kahlerE δ) = (-8 : ℚ) • (kahlerA δ) ^ 2) ∧
    (Module.finrank ℚ weilSpaceA = 2 ∧
      weilSpaceA ≤ sixfoldHodge11ContractionImage δ) :=
  ⟨discThree_V12_irreducible_over_Q,
   sixfoldWedgeAmp_re_eq_zero_on_CY3 δ,
   ⟨(sixfoldSympMatrix_skew_and_inv δ hδ).2.1, (sixfoldSympMatrix_skew_and_inv δ hδ).2.2⟩,
   omega20_suH6_invariant δ hδ,
   omega20_is_pure_hodge33 δ hδ,
   omega20_exact_decomposition δ hδ,
   omega20_exact_kunneth_contractions δ hδ,
   ⟨weilSpaceA_finrank_eq_two, (sixfold_omega20_recovers_full_weilSpace δ hδ).1⟩⟩

end KunnethRecoveryAndEquivalence

end HodgeConjecture.Research
