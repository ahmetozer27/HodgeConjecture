/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.EllipticFourthPowerClayHodge
public import HodgeConjecture.Research.HigherDimHodgeTateAndNonUniruledProducts
public import HodgeConjecture.DefectAlgebra.MoritaEquivalenceAndSpectralDefect
public import Mathlib.GroupTheory.Perm.List

/-!
# Phase 47B: Unconditional Abelian Powers `E^n` in All Dimensions (`n : ℕ`), Isogenous Abelian `n`-Folds &
# Infinite-Dimensional Tower `DefectAlgebra(E^{2m}) = 0`

This module generalizes Phase 46C's 4-fold `E⁴` theorem to **ALL natural number dimensions (`n = 0, 1, 2, 3, 4, 5,
6, 7, 8, ... → ∞`)** (`0` new `structure`, `0 sorry`, `0 admit`, `0` custom `axiom`,
`0 opaque`, `LONG = 0`):

1. **Section 1 — Pure Algebra (`weightOne_dimTwo_tensorEven_hodge_eq_pairings`, All `r : ℕ`)**:
   - Canonical polarized Hodge structure on the coordinate model `((Fin m → Fin 2) → ℚ)` of `V^{⊗ m}`
     for any effective pure `ℚ`-Hodge structure `V` of weight 1 and `dim_ℚ V = 2`.
   - **In the non-CM case (`∀ r ≥ 1`)**: `Hdg^r(Sym^{2r}(V)) = ⊥` (completely elementary weight-0/1/2
     coefficient proof of `(u² + s u v + n v²)^r`!).
   - **Transposition kernel**: `ker(Sym : V^{⊗ 2r} → Sym^{2r}(V)) = ⨆_{i < j} im(ι_{ij})`.
   - **Induction + Polarized Semisimplicity**: For any `V` (**CM or non-CM**) and **EVERY `r : ℕ`**,
     the space `Hdg^r(V^{⊗ 2r})` is spanned by `S_{2r}`-permutations of `Hdg¹(V ⊗ V)^{⊗ r}`!
2. **Section 2 — Inductive `E^n` Scheme, Adjacent Swap Automorphisms & Iterated Künneth**:
   - `ellipticPowScheme toSpecE n` (`E⁰ = Spec ℂ`, `E^{n+1} = E^n × E`), automatic
     `SmoothOfRelativeDimension n` and `IsProjectiveOverSpecC`.
   - Adjacent factor swap involution `prodSwapLastTwo`, `ellipticPowAdjSwap`, and scheme automorphisms
     preserving `Alg^p(E^n)` and `N¹_sm(E^n)` for every `σ ∈ S_n`.
   - Iterated Künneth decomposition and `(p, p)`-Hodge component compatibility for all `n : ℕ` and `k : ℕ`.
3. **Section 3 — Unconditional Clay Hodge for `E^n` in All Dimensions, Isogenous Abelian `n`-Folds &
   `DefectAlgebra(E^{2m}) = 0` Tower**:
   - **`ellipticCurve_pow_clayHodge_unconditional`**: Unconditional full `SatisfiesClayHodgeConjecture n (E^n)`
     for **EVERY `n : ℕ`** and **EVERY elliptic curve `E`** (CM or non-CM!)!
   - **`ellipticCurve_pow_hodgePiece_top_ne_bot`** &
     **`ellipticCurve_pow_not_cohomologicalDiagonalDecomposition`**: For every `n ≥ 1`,
     `H^{n, 0}(E^n) ≠ ⊥` and no diagonal decomposition!
   - **`isogenous_to_ellipticPow_clayHodge_unconditional`**: Unconditional full `SatisfiesClayHodgeConjecture n`
     for **EVERY** smooth projective `n`-fold admitting a dominant morphism `E^n → A^n` (every Abelian
     `n`-fold isogenous to `E^n` and smooth finite quotients!) for every `n : ℕ`!
   - **`ellipticCurve_evenPow_geometric_defectAlgebra_zero`**: Full 2-layer & multi-layer
     `DefectAlgebra(E^{2m}) = 0` on `E^{2m}` for every `m ≥ 1` (`e_Ph = z_Ph = e_br = e_ind = 0`,
     `e_alg = 1`, `Δ₀ = 0`)!
   - **`ellipticCurve_pow_prod_hodgeTate_clayHodge`** &
     **`ellipticCurve_pow_smoothBlowupChain_clayHodge`**: All `E^n × T_HT` and `SmoothBlowupChain`!
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Pure Algebra — Weight-1 `dim_ℚ V = 2` Tensor Power Theorem for All `r : ℕ` ===

section PureAlgebraAllTensorPowers

/-- `m`-fold coordinate tensor space `((Fin m → Fin 2) → ℚ)`. -/
abbrev CoordTensor (m : ℕ) : Type := (Fin m → Fin 2) → ℚ

/-- Permutation linear automorphism of `σ ∈ S_m` on `CoordTensor m`:
`(σ • c) s = c (s ∘ σ)`. -/
def coordPermAct (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    CoordTensor m →ₗ[ℚ] CoordTensor m where
  toFun c s := c (s ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coordPermAct_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (c : CoordTensor m)
    (s : Fin m → Fin 2) : coordPermAct m σ c s = c (s ∘ σ) := rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma card_filter_add_card_filter_not {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma card_filter_not_bool {n : ℕ} (f : Fin n → Bool) :
    (Finset.univ.filter (fun k ↦ (!f k) = true)).card +
    (Finset.univ.filter (fun k ↦ f k = true)).card = n := by
  have hpart := card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin n)) (fun k ↦ f k = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have heq : Finset.univ.filter (fun k : Fin n ↦ (!f k) = true) =
      Finset.univ.filter (fun k : Fin n ↦ ¬(f k = true)) := by
    ext k; cases f k <;> simp
  rw [heq]; omega

lemma coordPermAct_one (m : ℕ) : coordPermAct m 1 = LinearMap.id := by
  apply LinearMap.ext; intro c; ext s; rfl

lemma coordPermAct_mul (m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    coordPermAct m (σ * τ) = (coordPermAct m σ).comp (coordPermAct m τ) := by
  apply LinearMap.ext; intro c; ext s
  simp only [coordPermAct_apply, LinearMap.comp_apply, Function.comp_def, Equiv.Perm.mul_apply]

/-- Symmetrization projector on `CoordTensor m`:
`Sym c s = (m!)⁻¹ * ∑ σ : S_m, c (s ∘ σ)`. -/
def coordSymProj (m : ℕ) : CoordTensor m →ₗ[ℚ] CoordTensor m :=
  ((Nat.factorial m : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), coordPermAct m σ

lemma coordSymProj_apply (m : ℕ) (c : CoordTensor m) (s : Fin m → Fin 2) :
    coordSymProj m c s = ((Nat.factorial m : ℚ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), c (s ∘ σ) := by
  dsimp only [coordSymProj]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, coordPermAct_apply]

lemma coordSymProj_perm_inv (m : ℕ) (c : CoordTensor m) (τ : Equiv.Perm (Fin m)) :
    coordPermAct m τ (coordSymProj m c) = coordSymProj m c := by
  ext s
  rw [coordPermAct_apply, coordSymProj_apply, coordSymProj_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

/-- Antisymmetric `ω`-insertion into `CoordTensor m` with `Fin (m - 2)` coordinates for two distinct
indices `i ≠ j` (or directly inserting an `(i, j)`-pair on `Fin m → Fin 2`):
`coordWedgeInsert m i j` `CoordTensor n →ₗ[ℚ] CoordTensor (n + 2)`! -/
def insertTwoIdx {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) : Fin n → Fin (n + 2) :=
  fun k ↦ i.succAbove ((j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))).succAbove k)

private lemma insertTwoIdx_injective {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) :
    Function.Injective (insertTwoIdx i j hij) :=
  (Fin.succAbove_right_injective).comp Fin.succAbove_right_injective

private lemma insertTwoIdx_ne_left {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) (k : Fin n) :
    insertTwoIdx i j hij k ≠ i :=
  Fin.succAbove_ne i _

private lemma insertTwoIdx_pred_succAbove {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) :
    i.succAbove (j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))) = j := by
  rw [Fin.succAbove_of_le_castSucc]
  · exact Fin.succ_pred j _
  · change i.val ≤ (j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))).val
    have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
    have hpred : (j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))).val = j.val - 1 := by
      simp
    have hij' : i.val < j.val := hij
    omega

private lemma insertTwoIdx_ne_right {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) (k : Fin n) :
    insertTwoIdx i j hij k ≠ j := by
  intro heq
  let j' := j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))
  have hj_eq : i.succAbove j' = j := insertTwoIdx_pred_succAbove i j hij
  have h2 : i.succAbove (j'.succAbove k) = i.succAbove j' := heq.trans hj_eq.symm
  exact Fin.succAbove_ne j' k (Fin.succAbove_right_injective h2)

private lemma insertTwoIdx_surj_compl {n : ℕ} (i j : Fin (n + 2)) (hij : i < j)
    {a : Fin (n + 2)} (hai : a ≠ i) (haj : a ≠ j) :
    ∃ k : Fin n, insertTwoIdx i j hij k = a := by
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hai
  let j' := j.pred (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))
  have hj_eq : i.succAbove j' = j := insertTwoIdx_pred_succAbove i j hij
  have hbj' : b ≠ j' := fun h ↦ haj (by rw [h, hj_eq])
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hbj'
  exact ⟨k, rfl⟩

/-- Canonical decomposition bijection `Fin 2 ⊕ Fin n ≃ Fin (n + 2)` (`inl 0 ↦ i`, `inl 1 ↦ j`,
`inr k ↦ insertTwoIdx i j hij k`). -/
private def insertTwoEquiv {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) :
    Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun u := match u with
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inr k => insertTwoIdx i j hij k
  invFun a :=
    if a = i then Sum.inl 0
    else if a = j then Sum.inl 1
    else if ha : ∃ k : Fin n, insertTwoIdx i j hij k = a then Sum.inr (Classical.choose ha)
    else Sum.inl 0
  left_inv u := by
    rcases u with a | k
    · fin_cases a
      · simp
      · simp [ne_of_gt hij]
    · simp only [insertTwoIdx_ne_left i j hij k, insertTwoIdx_ne_right i j hij k, ↓reduceIte]
      have hex : ∃ k' : Fin n, insertTwoIdx i j hij k' = insertTwoIdx i j hij k := ⟨k, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg Sum.inr (insertTwoIdx_injective i j hij (Classical.choose_spec hex))
  right_inv a := by
    by_cases hai : a = i
    · simp [hai]
    · by_cases haj : a = j
      · simp [haj, ne_of_gt hij]
      · have hex := insertTwoIdx_surj_compl i j hij hai haj
        simp only [hai, haj, ↓reduceIte, hex, ↓reduceDIte]
        exact Classical.choose_spec hex

/-- Linear embedding inserting `ω = e₀ ⊗ e₁ - e₁ ⊗ e₀` into slots `(i, j)`:
`CoordTensor n →ₗ[ℚ] CoordTensor (n + 2)`. -/
def coordWedgeInsert {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) :
    CoordTensor n →ₗ[ℚ] CoordTensor (n + 2) where
  toFun y s :=
    if s i = 0 ∧ s j = 1 then y (s ∘ insertTwoIdx i j hij)
    else if s i = 1 ∧ s j = 0 then -y (s ∘ insertTwoIdx i j hij)
    else 0
  map_add' y₁ y₂ := by
    ext s; dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' q y := by
    ext s; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma coordSwap_sub_mem_range_wedgeInsert {n : ℕ} (i j : Fin (n + 2)) (hij : i < j)
    (d : CoordTensor (n + 2)) :
    d - coordPermAct (n + 2) (Equiv.swap i j) d ∈ LinearMap.range (coordWedgeInsert i j hij) := by
  let extS (t : Fin n → Fin 2) : Fin (n + 2) → Fin 2 := fun a ↦
    match (insertTwoEquiv i j hij).symm a with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr k => t k
  have hext_i : ∀ t, extS t i = 0 := fun t ↦ by
    dsimp only [extS]
    have h0 : (insertTwoEquiv i j hij).symm i = Sum.inl 0 :=
      (insertTwoEquiv i j hij).symm_apply_apply (Sum.inl 0)
    rw [h0]
  have hext_j : ∀ t, extS t j = 1 := fun t ↦ by
    dsimp only [extS]
    have h1 : (insertTwoEquiv i j hij).symm j = Sum.inl 1 :=
      (insertTwoEquiv i j hij).symm_apply_apply (Sum.inl 1)
    rw [h1]
  have hext_k : ∀ t k, extS t (insertTwoIdx i j hij k) = t k := fun t k ↦ by
    dsimp only [extS]
    have hk : (insertTwoEquiv i j hij).symm (insertTwoIdx i j hij k) = Sum.inr k :=
      (insertTwoEquiv i j hij).symm_apply_apply (Sum.inr k)
    rw [hk]
  have hext_eq_01 : ∀ s : Fin (n + 2) → Fin 2, s i = 0 → s j = 1 →
      extS (s ∘ insertTwoIdx i j hij) = s := by
    intro s hsi hsj
    ext a
    by_cases hai : a = i
    · subst hai; rw [hext_i, hsi]
    · by_cases haj : a = j
      · subst haj; rw [hext_j, hsj]
      · obtain ⟨k, rfl⟩ := insertTwoIdx_surj_compl i j hij hai haj
        exact congrArg Fin.val (hext_k (s ∘ insertTwoIdx i j hij) k)
  have hext_eq_10 : ∀ s : Fin (n + 2) → Fin 2, s i = 1 → s j = 0 →
      extS (s ∘ insertTwoIdx i j hij) = s ∘ Equiv.swap i j := by
    intro s hsi hsj
    have h01 : extS ((s ∘ Equiv.swap i j) ∘ insertTwoIdx i j hij) = s ∘ Equiv.swap i j :=
      hext_eq_01 (s ∘ Equiv.swap i j) (by simp [hsj]) (by simp [hsi])
    have hcomp : (s ∘ Equiv.swap i j) ∘ insertTwoIdx i j hij = s ∘ insertTwoIdx i j hij := by
      ext k; simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (insertTwoIdx_ne_left i j hij k)
        (insertTwoIdx_ne_right i j hij k)]
    rwa [hcomp] at h01
  let y : CoordTensor n := fun t ↦ d (extS t) - d (extS t ∘ Equiv.swap i j)
  refine ⟨y, ?_⟩
  ext s
  dsimp only [coordWedgeInsert, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    coordPermAct_apply, y]
  rcases fin2_eq_zero_or_one (s i) with hsi0 | hsi1 <;>
    rcases fin2_eq_zero_or_one (s j) with hsj0 | hsj1
  · have hsw : s ∘ Equiv.swap i j = s := by
      ext a; simp only [Function.comp_apply]
      by_cases hai : a = i
      · subst hai; simp [hsi0, hsj0]
      · by_cases haj : a = j
        · subst haj; simp [hsi0, hsj0]
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    simp [hsi0, hsj0, hsw]
  · simp only [hsi0, hsj1, and_self, ↓reduceIte]
    rw [hext_eq_01 s hsi0 hsj1]
  · simp only [hsi1, hsj0, one_ne_zero, zero_ne_one, ↓reduceIte, and_self]
    rw [hext_eq_10 s hsi1 hsj0]
    have hinv : (s ∘ Equiv.swap i j) ∘ Equiv.swap i j = s := by
      ext a; simp [Function.comp_apply]
    rw [hinv]; ring
  · have hsw : s ∘ Equiv.swap i j = s := by
      ext a; simp only [Function.comp_apply]
      by_cases hai : a = i
      · subst hai; simp [hsi1, hsj1]
      · by_cases haj : a = j
        · subst haj; simp [hsi1, hsj1]
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    simp [hsi1, hsj1, hsw]

/-- **TRANSPOSITION KERNEL THEOREM (`ker_coordSymProj_eq_iSup_wedgeInsert`)**:
For every `n : ℕ`, `ker(coordSymProj (n + 2))` equals precisely the supremum of the images
of `coordWedgeInsert i j` over all pairs `i < j`! -/
theorem ker_coordSymProj_eq_iSup_wedgeInsert (n : ℕ) :
    LinearMap.ker (coordSymProj (n + 2)) =
      ⨆ (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i < j),
        LinearMap.range (coordWedgeInsert i j hij) := by
  let R : Submodule ℚ (CoordTensor (n + 2)) :=
    ⨆ (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i < j),
      LinearMap.range (coordWedgeInsert i j hij)
  have hswap_mem : ∀ (i j : Fin (n + 2)) (d : CoordTensor (n + 2)),
      d - coordPermAct (n + 2) (Equiv.swap i j) d ∈ R := by
    intro i j d
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem hij (coordSwap_sub_mem_range_wedgeInsert i j hij d)))
    · have h1 : Equiv.swap i i = 1 := Equiv.swap_self i
      rw [h1, coordPermAct_one, LinearMap.id_apply, sub_self]
      exact Submodule.zero_mem R
    · rw [Equiv.swap_comm]
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem hji (coordSwap_sub_mem_range_wedgeInsert j i hji d)))
  have hperm_mem : ∀ (σ : Equiv.Perm (Fin (n + 2))) (d : CoordTensor (n + 2)),
      d - coordPermAct (n + 2) σ d ∈ R := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      intro d; rw [coordPermAct_one, LinearMap.id_apply, sub_self]
      exact Submodule.zero_mem R
    | swap_mul σ' a b hab ih =>
      intro d
      have h1 : d - coordPermAct (n + 2) (Equiv.swap a b * σ') d =
          (d - coordPermAct (n + 2) σ' d) +
            (coordPermAct (n + 2) σ' d -
              coordPermAct (n + 2) (Equiv.swap a b) (coordPermAct (n + 2) σ' d)) := by
        rw [coordPermAct_mul, LinearMap.comp_apply]; abel
      rw [h1]
      exact Submodule.add_mem R (ih d) (hswap_mem a b (coordPermAct (n + 2) σ' d))
  apply le_antisymm
  · intro c hc
    have hfac : (Nat.factorial (n + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc_eq : c = ((Nat.factorial (n + 2) : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin (n + 2)), (c - coordPermAct (n + 2) σ c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_sub, ← mul_smul, inv_mul_cancel₀ hfac,
        one_smul]
      have hsym0 : coordSymProj (n + 2) c = 0 := hc
      dsimp only [coordSymProj] at hsym0
      simp only [LinearMap.smul_apply, LinearMap.sum_apply] at hsym0
      rw [hsym0, sub_zero]
    rw [hc_eq]
    exact Submodule.smul_mem R _ (Submodule.sum_mem R fun σ _ ↦ hperm_mem σ c)
  · refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
    rintro _ ⟨y, rfl⟩
    change coordSymProj (n + 2) (coordWedgeInsert i j hij y) = 0
    ext s
    rw [coordSymProj_apply, Pi.zero_apply]
    have hsum0 : ∑ σ : Equiv.Perm (Fin (n + 2)), coordWedgeInsert i j hij y (s ∘ σ) = 0 := by
      let swapIJ : Equiv.Perm (Fin (n + 2)) := Equiv.swap i j
      have hneg : ∀ σ : Equiv.Perm (Fin (n + 2)),
          coordWedgeInsert i j hij y (s ∘ ⇑(σ * swapIJ)) =
            -coordWedgeInsert i j hij y (s ∘ σ) := by
        intro σ
        dsimp only [coordWedgeInsert, LinearMap.coe_mk, AddHom.coe_mk]
        have hcomp : (s ∘ ⇑(σ * swapIJ)) ∘ insertTwoIdx i j hij =
            (s ∘ σ) ∘ insertTwoIdx i j hij := by
          ext k; simp only [Function.comp_apply, Equiv.Perm.mul_apply, swapIJ]
          rw [Equiv.swap_apply_of_ne_of_ne (insertTwoIdx_ne_left i j hij k)
            (insertTwoIdx_ne_right i j hij k)]
        rw [hcomp]
        have hi_val : (s ∘ ⇑(σ * swapIJ)) i = (s ∘ σ) j := by
          simp [Function.comp_apply, swapIJ]
        have hj_val : (s ∘ ⇑(σ * swapIJ)) j = (s ∘ σ) i := by
          simp [Function.comp_apply, swapIJ]
        rw [hi_val, hj_val]
        rcases fin2_eq_zero_or_one (s (σ i)) with hi | hi <;>
          rcases fin2_eq_zero_or_one (s (σ j)) with hj | hj <;>
          simp [Function.comp_apply, hi, hj]
      have hpair : ∑ σ : Equiv.Perm (Fin (n + 2)), coordWedgeInsert i j hij y (s ∘ σ) =
          ∑ σ : Equiv.Perm (Fin (n + 2)), coordWedgeInsert i j hij y (s ∘ ⇑(σ * swapIJ)) :=
        (Fintype.sum_equiv (Equiv.mulRight swapIJ)
          (fun σ ↦ coordWedgeInsert i j hij y (s ∘ ⇑(σ * swapIJ)))
          (fun σ ↦ coordWedgeInsert i j hij y (s ∘ σ)) (fun _ ↦ rfl)).symm
      have hsum_neg : ∑ σ : Equiv.Perm (Fin (n + 2)), coordWedgeInsert i j hij y (s ∘ σ) =
          -∑ σ : Equiv.Perm (Fin (n + 2)), coordWedgeInsert i j hij y (s ∘ σ) := by
        conv_lhs => rw [hpair]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ hneg σ
      linarith
    rw [hsum0, mul_zero]

/-- Complexified coordinate tensor space `((Fin m → Fin 2) → ℂ)`. -/
abbrev CoordTensorC (m : ℕ) : Type := (Fin m → Fin 2) → ℂ

/-- Canonical `ℂ`-linear equivalence `Complexification (CoordTensor m) ≃ₗ[ℂ] CoordTensorC m`. -/
def coordComplexEquiv (m : ℕ) :
    Complexification (CoordTensor m) ≃ₗ[ℂ] CoordTensorC m :=
  let liftQ : Complexification (CoordTensor m) →ₗ[ℚ] CoordTensorC m :=
    TensorProduct.lift
      { toFun := fun z : ℂ ↦
          { toFun := fun (c : CoordTensor m) (s : Fin m → Fin 2) ↦ z * (c s : ℂ)
            map_add' := fun c₁ c₂ ↦ by ext s; simp [mul_add]
            map_smul' := fun q c ↦ by ext s; simp [Rat.smul_def]; ring }
        map_add' := fun z₁ z₂ ↦ by ext c s; simp [add_mul]
        map_smul' := fun q z ↦ by ext c s; simp [Rat.smul_def]; ring }
  let toF : Complexification (CoordTensor m) →ₗ[ℂ] CoordTensorC m :=
    { toFun := liftQ
      map_add' := fun x y ↦ map_add liftQ x y
      map_smul' := fun w x ↦ by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [smul_add, map_add, ha, hb, ← smul_add, map_add]
        | tmul z c =>
          ext s
          change liftQ ((w * z) ⊗ₜ[ℚ] c) s = w * liftQ (z ⊗ₜ[ℚ] c) s
          simp only [liftQ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
  let invF : CoordTensorC m →ₗ[ℂ] Complexification (CoordTensor m) :=
    { toFun := fun g ↦ ∑ s : Fin m → Fin 2, g s ⊗ₜ[ℚ] (Pi.single s (1 : ℚ) : CoordTensor m)
      map_add' := fun g₁ g₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [Pi.add_apply]
        exact TensorProduct.add_tmul (g₁ s) (g₂ s) (Pi.single s (1 : ℚ) : CoordTensor m)
      map_smul' := fun w g ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change (w * g s) ⊗ₜ[ℚ] _ = w • (g s ⊗ₜ[ℚ] _)
        rfl }
  LinearEquiv.ofLinearMap toF invF
    (by
      ext g s
      dsimp only [toF, invF, liftQ, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
      · simp [Pi.single_eq_same]
      · intro t _ hts; simp [Pi.single_eq_of_ne (Ne.symm hts)]
      · intro h; exact absurd (Finset.mem_univ s) h)
    (by
      apply LinearMap.ext; intro x
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul z c =>
        dsimp only [toF, invF, liftQ, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        have hc : c = ∑ s : Fin m → Fin 2, (c s) • Pi.single s (1 : ℚ) := by
          ext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
          · simp [Pi.single_eq_same]
          · intro s _ hst; simp [Pi.single_eq_of_ne (Ne.symm hst)]
          · intro h; exact absurd (Finset.mem_univ t) h
        conv_rhs => rw [hc, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← TensorProduct.smul_tmul]
        congr 1
        simp [Algebra.smul_def, mul_comm])

@[simp]
lemma coordComplexEquiv_tmul (m : ℕ) (z : ℂ) (c : CoordTensor m) (s : Fin m → Fin 2) :
    coordComplexEquiv m (z ⊗ₜ[ℚ] c) s = z * (c s : ℂ) := by
  simp [coordComplexEquiv]

lemma coordComplexEquiv_complexificationMap (m : ℕ) (c : CoordTensor m) (s : Fin m → Fin 2) :
    coordComplexEquiv m (complexificationMap (CoordTensor m) c) s = (c s : ℂ) := by
  change coordComplexEquiv m ((1 : ℂ) ⊗ₜ[ℚ] c) s = (c s : ℂ)
  rw [coordComplexEquiv_tmul, one_mul]

lemma coordComplexEquiv_conj (m : ℕ) (x : Complexification (CoordTensor m)) (s : Fin m → Fin 2) :
    coordComplexEquiv m (complexificationConj (CoordTensor m) x) s =
      starRingEnd ℂ (coordComplexEquiv m x s) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, ha, hb]
  | tmul z c =>
    rw [complexificationConj_tmul, coordComplexEquiv_tmul, coordComplexEquiv_tmul, map_mul]
    simp

lemma coordComplexEquiv_baseChange_perm (m : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Complexification (CoordTensor m)) (s : Fin m → Fin 2) :
    coordComplexEquiv m (LinearMap.baseChange ℂ (coordPermAct m σ) x) s =
      coordComplexEquiv m x (s ∘ σ) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, ha, hb]
  | tmul z c =>
    rw [LinearMap.baseChange_tmul, coordComplexEquiv_tmul, coordComplexEquiv_tmul,
      coordPermAct_apply]

lemma coordComplexEquiv_baseChange_wedgeInsert {n : ℕ} (i j : Fin (n + 2)) (hij : i < j)
    (x : Complexification (CoordTensor n)) (s : Fin (n + 2) → Fin 2) :
    coordComplexEquiv (n + 2) (LinearMap.baseChange ℂ (coordWedgeInsert i j hij) x) s =
      if s i = 0 ∧ s j = 1 then coordComplexEquiv n x (s ∘ insertTwoIdx i j hij)
      else if s i = 1 ∧ s j = 0 then -coordComplexEquiv n x (s ∘ insertTwoIdx i j hij)
      else 0 := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, ha, hb]
    split_ifs <;> ring
  | tmul z c =>
    rw [LinearMap.baseChange_tmul, coordComplexEquiv_tmul, coordComplexEquiv_tmul]
    dsimp only [coordWedgeInsert, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp

/-- Pure `(p, m - p)` coordinate Hodge basis vector (`f : Fin m → Bool`) for `τ ∈ ℂ \ ℝ`. -/
def coordHodgeBasis (τ : ℂ) (m : ℕ) (f : Fin m → Bool) : CoordTensorC m :=
  fun s ↦ ∏ k : Fin m, if s k = 0 then (1 : ℂ) else if f k then τ else starRingEnd ℂ τ

lemma coordHodgeBasis_conj (τ : ℂ) (m : ℕ) (f : Fin m → Bool) :
    (fun s ↦ starRingEnd ℂ (coordHodgeBasis τ m f s)) =
      coordHodgeBasis τ m (fun k ↦ !(f k)) := by
  ext s
  dsimp only [coordHodgeBasis]
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hs : s k = 0
  · simp [hs]
  · by_cases hfk : f k = true
    · simp [hs, hfk]
    · have hff : f k = false := Bool.eq_false_iff.mpr hfk
      simp [hs, hff]

lemma coordHodgeBasis_perm (τ : ℂ) (m : ℕ) (f : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    (fun s ↦ coordHodgeBasis τ m f (s ∘ σ)) = coordHodgeBasis τ m (f ∘ σ.symm) := by
  ext s
  dsimp only [coordHodgeBasis, Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun k ↦ ?_
  simp

/-- `ℂ`-linear independence and spanning property of the family `coordHodgeBasis τ m`
on `CoordTensorC m` (`τ ≠ starRingEnd ℂ τ`). -/
lemma coordHodgeBasis_linearIndependent (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (m : ℕ) :
    LinearIndependent ℂ (coordHodgeBasis τ m) := by
  induction m with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg f
    have h0 := congrFun hg (fun i ↦ Fin.elim0 i)
    rw [Finset.sum_apply, Finset.sum_eq_single f] at h0
    · simpa [coordHodgeBasis] using h0
    · intro f' _ hf'; exact absurd (funext fun i ↦ Fin.elim0 i) hf'
    · intro hf; exact absurd (Finset.mem_univ f) hf
  | succ n ih =>
    rw [Fintype.linearIndependent_iff]
    intro g hg f
    -- Fix `t : Fin n → Fin 2`, evaluate at `Fin.cons 0 t` and `Fin.cons 1 t`:
    let splitF (b : Bool) (f' : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b f'
    have hsum_split : ∀ (a : Fin 2) (t : Fin n → Fin 2),
        (∑ f' : Fin n → Bool, g (splitF true f') * coordHodgeBasis τ n f' t) *
          (if a = 0 then (1 : ℂ) else τ) +
        (∑ f' : Fin n → Bool, g (splitF false f') * coordHodgeBasis τ n f' t) *
          (if a = 0 then (1 : ℂ) else starRingEnd ℂ τ) = 0 := by
      intro a t
      have h0 := congrFun hg (Fin.cons a t)
      rw [Finset.sum_apply, Pi.zero_apply] at h0
      let heqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun h ↦ (h 0, fun i ↦ h i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun h ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p ↦ by ext <;> simp }
      rw [← Fintype.sum_equiv heqv.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
        Fintype.sum_bool] at h0
      rw [Finset.sum_mul, Finset.sum_mul]
      convert h0 using 2
      · refine Finset.sum_congr rfl fun f' _ ↦ ?_
        dsimp only [heqv, Equiv.coe_fn_symm_mk, splitF, Pi.smul_apply, smul_eq_mul,
          coordHodgeBasis]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
        ring
      · refine Finset.sum_congr rfl fun f' _ ↦ ?_
        dsimp only [heqv, Equiv.coe_fn_symm_mk, splitF, Pi.smul_apply, smul_eq_mul,
          coordHodgeBasis]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
        ring
    have hT : (∑ f' : Fin n → Bool, g (splitF true f') • coordHodgeBasis τ n f') = 0 := by
      ext t
      have h0 := hsum_split 0 t
      have h1 := hsum_split 1 t
      simp only [↓reduceIte, mul_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
      have hdiff : (∑ f' : Fin n → Bool, g (splitF true f') * coordHodgeBasis τ n f' t) *
          (τ - starRingEnd ℂ τ) = 0 := by
        linear_combination h1 - starRingEnd ℂ τ * h0
      have hne : τ - starRingEnd ℂ τ ≠ 0 := sub_ne_zero.mpr hτ
      have hval := (mul_eq_zero.mp hdiff).resolve_right hne
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hval
    have hF : (∑ f' : Fin n → Bool, g (splitF false f') • coordHodgeBasis τ n f') = 0 := by
      ext t
      have h0 := hsum_split 0 t
      have hT_t := congrFun hT t
      simp only [↓reduceIte, mul_one] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hT_t ⊢
      rw [hT_t, zero_add] at h0
      exact h0
    have hT0 := Fintype.linearIndependent_iff.mp ih (fun f' ↦ g (splitF true f')) hT
    have hF0 := Fintype.linearIndependent_iff.mp ih (fun f' ↦ g (splitF false f')) hF
    have hf_eq : f = splitF (f 0) (fun i ↦ f i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [splitF]
    rw [hf_eq]
    cases f 0
    · exact hF0 _
    · exact hT0 _

/-- `ℂ`-basis of the family `coordHodgeBasis τ m` on `CoordTensorC m`. -/
def coordHodgeModuleBasis (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (m : ℕ) :
    Module.Basis (Fin m → Bool) ℂ (CoordTensorC m) :=
  basisOfLinearIndependentOfCardEqFinrank (coordHodgeBasis_linearIndependent τ hτ m)
    (by
      rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      simp)

/-- The `p`-th Hodge piece `H^{p, m - p}` of the coordinate tensor model. -/
def coordHodgePiece (τ : ℂ) (m : ℕ) (p : ℤ) :
    Submodule ℂ (Complexification (CoordTensor m)) :=
  (Submodule.span ℂ {z : CoordTensorC m |
    ∃ f : Fin m → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
      z = coordHodgeBasis τ m f}).comap (coordComplexEquiv m).toLinearMap

/-- Pure `ℚ`-Hodge structure (`PureHodgeStructure m`) on the coordinate tensor model. -/
def coordPureHodgeStructure (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (m : ℕ) :
    PureHodgeStructure.{0} m where
  carrier := CoordTensor m
  finiteDimensional := inferInstance
  hodgePiece := coordHodgePiece τ m
  isInternal := by
    let B := (coordHodgeModuleBasis τ hτ m).map (coordComplexEquiv m).symm
    have hB_apply : ∀ f, B f = (coordComplexEquiv m).symm (coordHodgeBasis τ m f) := fun f ↦ by
      simp [B, coordHodgeModuleBasis]
    have hmem_piece : ∀ (p : ℤ) (f : Fin m → Bool),
        ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p →
        B f ∈ coordHodgePiece τ m p := fun p f hf ↦ by
      rw [hB_apply, coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      exact Submodule.subset_span ⟨f, hf, rfl⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro p
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hrepr1 : ∀ f : Fin m → Bool,
          ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) ≠ p → B.repr x f = 0 := by
        have hx1' : coordComplexEquiv m x ∈ Submodule.span ℂ {z : CoordTensorC m |
            ∃ f : Fin m → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
              z = coordHodgeBasis τ m f} := hx1
        have hrepr_eq : ∀ y,
            B.repr y = (coordHodgeModuleBasis τ hτ m).repr (coordComplexEquiv m y) :=
          fun y ↦ by simp [B]
        rw [hrepr_eq]
        refine Submodule.span_induction
          (p := fun w _ ↦ ∀ f : Fin m → Bool,
            ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) ≠ p →
              (coordHodgeModuleBasis τ hτ m).repr w f = 0)
          ?_ (fun f _ ↦ by simp)
          (fun u v _ _ hu hv f hf ↦ by simp [hu f hf, hv f hf])
          (fun c u _ hu f hf ↦ by simp [hu f hf]) hx1'
        rintro _ ⟨f₀, hf₀, rfl⟩ f hf
        have hne : f₀ ≠ f := fun h ↦ hf (h ▸ hf₀)
        have hbf : coordHodgeBasis τ m f₀ = coordHodgeModuleBasis τ hτ m f₀ := by
          simp [coordHodgeModuleBasis]
        rw [hbf, (coordHodgeModuleBasis τ hτ m).repr_self, Finsupp.single_eq_of_ne hne.symm]
      have hrepr2 : ∀ f : Fin m → Bool,
          ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p → B.repr x f = 0 := by
        intro f hf
        have hle : (⨆ (q : ℤ) (_ : q ≠ p), coordHodgePiece τ m q) ≤
            LinearMap.ker (Finsupp.lapply f ∘ₗ B.repr.toLinearMap) := by
          refine iSup_le fun q ↦ iSup_le fun hqp ↦ ?_
          intro y hy
          have hrepr_eq :
              B.repr y = (coordHodgeModuleBasis τ hτ m).repr (coordComplexEquiv m y) := by
            simp [B]
          change B.repr y f = 0
          rw [hrepr_eq]
          refine Submodule.span_induction
            (p := fun w _ ↦ (coordHodgeModuleBasis τ hτ m).repr w f = 0)
            ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu, hv])
            (fun _ _ _ hu ↦ by simp [hu]) hy
          rintro _ ⟨f₀, hf₀, rfl⟩
          have hne : f₀ ≠ f := fun h ↦ hqp (hf₀.symm.trans (h ▸ hf))
          have hbf : coordHodgeBasis τ m f₀ = coordHodgeModuleBasis τ hτ m f₀ := by
            simp [coordHodgeModuleBasis]
          rw [hbf, (coordHodgeModuleBasis τ hτ m).repr_self, Finsupp.single_eq_of_ne hne.symm]
        exact hle hx2
      have hrepr0 : B.repr x = 0 := by
        ext f
        by_cases hf : ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p
        · exact hrepr2 f hf
        · exact hrepr1 f hf
      exact B.repr.injective (hrepr0.trans (map_zero _).symm)
    · rw [eq_top_iff]
      intro x _
      have hx := B.sum_repr x
      rw [← hx]
      refine Submodule.sum_mem _ fun f _ ↦ ?_
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.mem_iSup_of_mem
        ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ)
        (hmem_piece _ f rfl)
  hodgeSymmetry := by
    intro p z hz
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    have hconj : coordComplexEquiv m (complexificationConj (CoordTensor m) z) =
        fun s ↦ starRingEnd ℂ (coordComplexEquiv m z s) := by
      ext s; exact coordComplexEquiv_conj m z s
    rw [hconj]
    have hz' : coordComplexEquiv m z ∈ Submodule.span ℂ {w : CoordTensorC m |
        ∃ f : Fin m → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
          w = coordHodgeBasis τ m f} := hz
    refine Submodule.span_induction (p := fun w _ ↦
        (fun s ↦ starRingEnd ℂ (w s)) ∈ Submodule.span ℂ {v : CoordTensorC m |
          ∃ f : Fin m → Bool,
            ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = (m : ℤ) - p ∧
            v = coordHodgeBasis τ m f})
      ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨f, hf, rfl⟩
      rw [coordHodgeBasis_conj]
      refine Submodule.subset_span ⟨fun k ↦ !(f k), ?_, rfl⟩
      have hcomp : (Finset.univ.filter (fun k : Fin m ↦ (!f k) = true)).card +
          (Finset.univ.filter (fun k : Fin m ↦ f k = true)).card = m :=
        card_filter_not_bool f
      dsimp only
      omega
    · have h0 : (fun s : Fin m → Fin 2 ↦ starRingEnd ℂ ((0 : CoordTensorC m) s)) = 0 := by
        ext s; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      have hadd : (fun s ↦ starRingEnd ℂ ((u + v) s)) =
          (fun s ↦ starRingEnd ℂ (u s)) + (fun s ↦ starRingEnd ℂ (v s)) := by
        ext s; simp
      rw [hadd]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      have hsm : (fun s ↦ starRingEnd ℂ ((c • u) s)) =
          (starRingEnd ℂ c) • (fun s ↦ starRingEnd ℂ (u s)) := by
        ext s; simp
      rw [hsm]; exact Submodule.smul_mem _ _ hu

/-- Helper: value of the Weil operator on basis vectors of `coordPureHodgeStructure τ hτ m`:
`C(e_f) = (∏ k, if f k then I else -I) • e_f`. -/
private lemma coordPureHodgeStructure_weilOperator_basis (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (m : ℕ) (f : Fin m → Bool) :
    (coordPureHodgeStructure τ hτ m).weilOperator
        ((coordComplexEquiv m).symm (coordHodgeBasis τ m f)) =
      (∏ k : Fin m, if f k then Complex.I else -Complex.I) •
        (coordComplexEquiv m).symm (coordHodgeBasis τ m f) := by
  let p : ℕ := (Finset.univ.filter (fun k : Fin m ↦ f k = true)).card
  have hmem : (coordComplexEquiv m).symm (coordHodgeBasis τ m f) ∈
      (coordPureHodgeStructure τ hτ m).hodgePiece (p : ℤ) := by
    change (coordComplexEquiv m).symm (coordHodgeBasis τ m f) ∈ coordHodgePiece τ m (p : ℤ)
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨f, rfl, rfl⟩
  rw [(coordPureHodgeStructure τ hτ m).weilOperator_apply_of_mem hmem]
  congr 1
  have hprod : (∏ k : Fin m, if f k then Complex.I else -Complex.I) =
      Complex.I ^ (2 * (p : ℤ) - (m : ℤ)) := by
    have hsplit : (∏ k : Fin m, if f k then Complex.I else -Complex.I) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ f k = true), Complex.I) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬(f k = true)), (-Complex.I)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ f k = true)]
      congr 1
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp [(Finset.mem_filter.mp hk).2]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hfk : f k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
        simp [hfk]
    rw [hsplit, Finset.prod_const, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun k : Fin m ↦ ¬(f k = true))).card = m - p := by
      have h := card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin m)) (fun k ↦ f k = true)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    have hple : p ≤ m := by
      simpa [p] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin m ↦ f k = true))
    rw [hcard]
    have hnegI : (-Complex.I) = Complex.I⁻¹ := Complex.inv_I.symm
    rw [hnegI, inv_pow, ← zpow_natCast Complex.I p, ← zpow_natCast Complex.I (m - p),
      ← zpow_neg, ← zpow_add₀ Complex.I_ne_zero]
    congr 1; omega
  rw [hprod]

/-- **CANONICAL POLARIZATION OF WEIGHT-1 `dim = 2` TENSOR POWERS
(`coordPolarizedHodgeStructure`)**:
For every `τ ∈ ℂ \ ℝ` and every `m : ℕ`, `CoordTensor m` is canonically a polarized pure `ℚ`-Hodge
structure! -/
def coordPolarizedHodgeStructure (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (m : ℕ) :
    PolarizedHodgeStructure m :=
  let ε : ℚ := if 0 < τ.im then 1 else -1
  let q2 : Fin 2 → Fin 2 → ℚ := fun a b ↦
    if a = 0 ∧ b = 1 then ε else if a = 1 ∧ b = 0 then -ε else 0
  let form : LinearMap.BilinForm ℚ (CoordTensor m) :=
    LinearMap.mk₂ ℚ
      (fun c₁ c₂ ↦ ∑ s₁ : Fin m → Fin 2, ∑ s₂ : Fin m → Fin 2,
        c₁ s₁ * c₂ s₂ * (∏ k : Fin m, q2 (s₁ k) (s₂ k)))
      (fun x₁ x₂ y ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun q x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring)
      (fun x y₁ y₂ ↦ by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun q x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring)
  have hform_C : ∀ u v : Complexification (CoordTensor m),
      complexifyBilinForm form u v =
        ∑ s₁ : Fin m → Fin 2, ∑ s₂ : Fin m → Fin 2,
          coordComplexEquiv m u s₁ * coordComplexEquiv m v s₂ *
            (∏ k : Fin m, (q2 (s₁ k) (s₂ k) : ℂ)) := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, ha, hb, map_add]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    | tmul z₁ c₁ =>
      induction v using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, ha, hb, map_add]
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      | tmul z₂ c₂ =>
        rw [complexifyBilinForm_tmul]
        dsimp only [form, LinearMap.mk₂_apply]
        push_cast
        simp only [Finset.sum_mul, coordComplexEquiv_tmul]
        refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring
  have hform_basis : ∀ f₁ f₂ : Fin m → Bool,
      complexifyBilinForm form
          ((coordComplexEquiv m).symm (coordHodgeBasis τ m f₁))
          ((coordComplexEquiv m).symm (coordHodgeBasis τ m f₂)) =
        ∏ k : Fin m, (ε : ℂ) *
          ((if f₂ k then τ else starRingEnd ℂ τ) - (if f₁ k then τ else starRingEnd ℂ τ)) := by
    intro f₁ f₂
    rw [hform_C]
    simp only [LinearEquiv.apply_symm_apply, coordHodgeBasis]
    have hstep : ∀ s₁ s₂ : Fin m → Fin 2,
        (∏ k : Fin m, if s₁ k = 0 then (1 : ℂ) else if f₁ k then τ else starRingEnd ℂ τ) *
        (∏ k : Fin m, if s₂ k = 0 then (1 : ℂ) else if f₂ k then τ else starRingEnd ℂ τ) *
        (∏ k : Fin m, (q2 (s₁ k) (s₂ k) : ℂ)) =
        ∏ k : Fin m,
          (if s₁ k = 0 then (1 : ℂ) else if f₁ k then τ else starRingEnd ℂ τ) *
          (if s₂ k = 0 then (1 : ℂ) else if f₂ k then τ else starRingEnd ℂ τ) *
          (q2 (s₁ k) (s₂ k) : ℂ) := fun s₁ s₂ ↦ by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hstep]
    rw [← Fintype.sum_prod_type']
    let ePair : ((Fin m → Fin 2) × (Fin m → Fin 2)) ≃ (Fin m → Fin 2 × Fin 2) :=
      { toFun := fun p k ↦ (p.1 k, p.2 k)
        invFun := fun s ↦ (fun k ↦ (s k).1, fun k ↦ (s k).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let F (k : Fin m) (p : Fin 2 × Fin 2) : ℂ :=
      (if p.1 = 0 then (1 : ℂ) else if f₁ k then τ else starRingEnd ℂ τ) *
      (if p.2 = 0 then (1 : ℂ) else if f₂ k then τ else starRingEnd ℂ τ) *
      (q2 p.1 p.2 : ℂ)
    have hreidx : (∑ x : (Fin m → Fin 2) × (Fin m → Fin 2), ∏ k : Fin m, F k (x.1 k, x.2 k)) =
        ∑ s : Fin m → Fin 2 × Fin 2, ∏ k : Fin m, F k (s k) :=
      Fintype.sum_equiv ePair _ _ (fun _ ↦ rfl)
    change (∑ x : (Fin m → Fin 2) × (Fin m → Fin 2), ∏ k : Fin m, F k (x.1 k, x.2 k)) = _
    rw [hreidx, ← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [F]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    cases f₁ k <;> cases f₂ k <;> simp [q2] <;> ring
  { toPureHodgeStructure := coordPureHodgeStructure τ hτ m
    polarization :=
      { form := form
        parity_symm := fun x y ↦ by
          change (∑ s₁, ∑ s₂, x s₁ * y s₂ * ∏ k : Fin m, q2 (s₁ k) (s₂ k)) =
            (-1 : ℚ) ^ (m : ℤ) * (∑ s₁, ∑ s₂, y s₁ * x s₂ * ∏ k : Fin m, q2 (s₁ k) (s₂ k))
          rw [zpow_natCast, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
          have hq : ∀ a b : Fin 2, q2 a b = -q2 b a := fun a b ↦ by
            fin_cases a <;> fin_cases b <;> simp [q2]
          have hprod : (∏ k : Fin m, q2 (s₁ k) (s₂ k)) =
              (-1 : ℚ) ^ m * (∏ k : Fin m, q2 (s₂ k) (s₁ k)) := by
            have h1 : (∏ k : Fin m, q2 (s₁ k) (s₂ k)) =
                ∏ k : Fin m, ((-1 : ℚ) * q2 (s₂ k) (s₁ k)) :=
              Finset.prod_congr rfl fun k _ ↦ by rw [hq (s₁ k) (s₂ k)]; ring
            rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
            rw [← mul_pow]; norm_num
          rw [hprod]
          linear_combination -(x s₂ * y s₁ * ∏ k : Fin m, q2 (s₂ k) (s₁ k)) * hsq
        hodgeRiemann_ortho := fun p r hpr u hu v hv ↦ by
          have hu' : coordComplexEquiv m u ∈ Submodule.span ℂ {w : CoordTensorC m |
              ∃ f : Fin m → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
                w = coordHodgeBasis τ m f} := hu
          have hv' : coordComplexEquiv m v ∈ Submodule.span ℂ {w : CoordTensorC m |
              ∃ f : Fin m → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = r ∧
                w = coordHodgeBasis τ m f} := hv
          have hu_eq : u = (coordComplexEquiv m).symm (coordComplexEquiv m u) :=
            ((coordComplexEquiv m).symm_apply_apply u).symm
          have hv_eq : v = (coordComplexEquiv m).symm (coordComplexEquiv m v) :=
            ((coordComplexEquiv m).symm_apply_apply v).symm
          rw [hu_eq, hv_eq]
          refine Submodule.span_induction
            (p := fun w₁ _ ↦ complexifyBilinForm form ((coordComplexEquiv m).symm w₁)
              ((coordComplexEquiv m).symm (coordComplexEquiv m v)) = 0)
            ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
            (fun _ _ _ h1 ↦ by simp [h1]) hu'
          rintro _ ⟨f₁, hf₁, rfl⟩
          refine Submodule.span_induction
            (p := fun w₂ _ ↦ complexifyBilinForm form
              ((coordComplexEquiv m).symm (coordHodgeBasis τ m f₁))
              ((coordComplexEquiv m).symm w₂) = 0)
            ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
            (fun _ _ _ h1 ↦ by simp [h1]) hv'
          rintro _ ⟨f₂, hf₂, rfl⟩
          rw [hform_basis]
          have hex : ∃ k : Fin m, f₁ k = f₂ k := by
            by_contra hall
            push Not at hall
            have hneg : f₂ = fun k ↦ !(f₁ k) := by
              ext k; specialize hall k
              cases h1 : f₁ k <;> cases h2 : f₂ k
              · exact absurd (h1.trans h2.symm) hall
              · simp
              · simp
              · exact absurd (h1.trans h2.symm) hall
            have hcomp : (Finset.univ.filter (fun k : Fin m ↦ f₂ k = true)).card +
                (Finset.univ.filter (fun k : Fin m ↦ f₁ k = true)).card = m := by
              rw [hneg]
              exact card_filter_not_bool f₁
            omega
          rcases hex with ⟨k₀, hk₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
          rw [hk₀, sub_self, mul_zero]
        hodgeRiemann_pos := fun u hu ↦ by
          let weil : Complexification (CoordTensor m) →ₗ[ℂ] Complexification (CoordTensor m) :=
            (coordPureHodgeStructure τ hτ m).weilOperator
          let u0 : Complexification (CoordTensor m) := u
          have hu0 : u0 ≠ 0 := hu
          let B := (coordHodgeModuleBasis τ hτ m).map (coordComplexEquiv m).symm
          have hB_apply : ∀ f, B f = (coordComplexEquiv m).symm (coordHodgeBasis τ m f) :=
            fun f ↦ by simp [B, coordHodgeModuleBasis]
          let a : (Fin m → Bool) → ℂ := fun f ↦ B.repr u0 f
          have hu_exp : u0 = ∑ f : Fin m → Bool, a f • B f := (B.sum_repr u0).symm
          have hconj_B : ∀ f : Fin m → Bool,
              complexificationConj (CoordTensor m) (B f) =
                (coordComplexEquiv m).symm (coordHodgeBasis τ m (fun k ↦ !(f k))) := fun f ↦ by
            apply (coordComplexEquiv m).injective
            ext s
            rw [coordComplexEquiv_conj, hB_apply, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply]
            exact congrFun (coordHodgeBasis_conj τ m f) s
          have hCu : weil u0 =
              ∑ f : Fin m → Bool,
                (a f * ∏ k : Fin m, if f k then Complex.I else -Complex.I) • B f := by
            conv_lhs => rw [hu_exp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            have hwf : weil (B f) =
                (∏ k : Fin m, if f k then Complex.I else -Complex.I) • B f := by
              rw [hB_apply]
              exact coordPureHodgeStructure_weilOperator_basis τ hτ m f
            rw [map_smul, hwf, smul_smul]
          have hconju : complexificationConj (CoordTensor m) u0 =
              ∑ f : Fin m → Bool,
                (starRingEnd ℂ (a f)) •
                  (coordComplexEquiv m).symm (coordHodgeBasis τ m (fun k ↦ !(f k))) := by
            have hconj_smul : ∀ (c : ℂ) (x : Complexification (CoordTensor m)),
                complexificationConj (CoordTensor m) (c • x) =
                  (starRingEnd ℂ c) • complexificationConj (CoordTensor m) x := fun c x ↦ by
              apply (coordComplexEquiv m).injective
              ext s
              rw [coordComplexEquiv_conj, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
                smul_eq_mul, smul_eq_mul, map_mul, coordComplexEquiv_conj]
            conv_lhs => rw [hu_exp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [hconj_smul, hconj_B]
          have hval : complexifyBilinForm form (weil u0)
              (complexificationConj (CoordTensor m) u0) =
              ∑ f : Fin m → Bool,
                (a f * starRingEnd ℂ (a f)) * ((2 * (ε : ℝ) * τ.im : ℝ) : ℂ) ^ m := by
            rw [hCu, map_sum, LinearMap.sum_apply, hconju]
            refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
            rw [map_sum, Finset.sum_eq_single f₁]
            · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                hB_apply, hform_basis]
              have hprod_eq : (∏ k : Fin m, if f₁ k then Complex.I else -Complex.I) *
                  (∏ k : Fin m, (ε : ℂ) *
                    ((if !(f₁ k) then τ else starRingEnd ℂ τ) -
                      (if f₁ k then τ else starRingEnd ℂ τ))) =
                  ((2 * (ε : ℝ) * τ.im : ℝ) : ℂ) ^ m := by
                rw [← Finset.prod_mul_distrib]
                have hconst : ∀ k : Fin m,
                    (if f₁ k then Complex.I else -Complex.I) *
                      ((ε : ℂ) * ((if !(f₁ k) then τ else starRingEnd ℂ τ) -
                        (if f₁ k then τ else starRingEnd ℂ τ))) =
                    ((2 * (ε : ℝ) * τ.im : ℝ) : ℂ) := fun k ↦ by
                  have hsub : τ - starRingEnd ℂ τ = (2 * τ.im : ℝ) * Complex.I := by
                    apply Complex.ext
                    · simp
                    · simp; ring
                  cases f₁ k
                  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                    rw [hsub]
                    apply Complex.ext
                    · simp; ring
                    · simp
                  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
                    have hsub' : starRingEnd ℂ τ - τ = -(2 * τ.im : ℝ) * Complex.I := by
                      rw [← neg_sub, hsub]; ring
                    rw [hsub']
                    apply Complex.ext
                    · simp; ring
                    · simp
                simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              calc (starRingEnd ℂ (a f₁)) * ((a f₁ * ∏ k, if f₁ k then Complex.I else -Complex.I) *
                    (∏ k, (ε : ℂ) *
                      ((if !(f₁ k) then τ else starRingEnd ℂ τ) -
                        (if f₁ k then τ else starRingEnd ℂ τ))))
                  = (a f₁ * starRingEnd ℂ (a f₁)) *
                    ((∏ k, if f₁ k then Complex.I else -Complex.I) *
                      ∏ k, (ε : ℂ) *
                        ((if !(f₁ k) then τ else starRingEnd ℂ τ) -
                          (if f₁ k then τ else starRingEnd ℂ τ))) := by ring
                _ = (a f₁ * starRingEnd ℂ (a f₁)) * ((2 * (ε : ℝ) * τ.im : ℝ) : ℂ) ^ m := by
                    rw [hprod_eq]
            · intro f₂ _ hf₂
              rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                hB_apply, hform_basis]
              have hex : ∃ k : Fin m, (!(f₂ k)) = f₁ k := by
                by_contra hall
                push Not at hall
                apply hf₂
                ext k; specialize hall k
                cases h1 : f₁ k <;> cases h2 : f₂ k <;> simp_all
              rcases hex with ⟨k₀, hk₀⟩
              have h0 : (∏ k : Fin m, (ε : ℂ) *
                  ((if (!(f₂ k)) = true then τ else starRingEnd ℂ τ) -
                    (if f₁ k = true then τ else starRingEnd ℂ τ))) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀, sub_self, mul_zero])
              rw [h0, mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ f₁) h
          change 0 < (complexifyBilinForm form (weil u0)
            (complexificationConj (CoordTensor m) u0)).re
          rw [hval, Complex.re_sum]
          have him_ne : τ.im ≠ 0 := fun h0 ↦ hτ (by apply Complex.ext <;> simp [h0])
          have hpos_base : 0 < 2 * (ε : ℝ) * τ.im := by
            dsimp only [ε]
            split_ifs with hlt
            · push_cast; linarith
            · push_cast
              have hneg : τ.im < 0 := lt_of_le_of_ne (not_lt.mp hlt) him_ne
              linarith
          have hpos_pow : 0 < (2 * (ε : ℝ) * τ.im) ^ m := pow_pos hpos_base m
          have hre_term : ∀ f : Fin m → Bool,
              ((a f * starRingEnd ℂ (a f)) * ((2 * (ε : ℝ) * τ.im : ℝ) : ℂ) ^ m).re =
                ((a f).re ^ 2 + (a f).im ^ 2) * (2 * (ε : ℝ) * τ.im) ^ m := fun f ↦ by
            rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero]
            congr 1
            simp [Complex.mul_re]; ring
          simp_rw [hre_term]
          have hex_nz : ∃ f : Fin m → Bool, a f ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hu0
            rw [hu_exp]
            exact Finset.sum_eq_zero fun f _ ↦ by rw [hall f, zero_smul]
          rcases hex_nz with ⟨f₀, hf₀⟩
          refine Finset.sum_pos' (fun f _ ↦ mul_nonneg (by positivity) (le_of_lt hpos_pow))
            ⟨f₀, Finset.mem_univ _, mul_pos ?_ hpos_pow⟩
          have hre_or_im : (a f₀).re ≠ 0 ∨ (a f₀).im ≠ 0 := by
            by_contra h
            push Not at h
            exact hf₀ (Complex.ext h.1 h.2)
          rcases hre_or_im with hr | hi
          · positivity
          · positivity } }

/-- Even-weight (`2 * r`) coordinate pure Hodge structure (`PureHodgeStructure (2 * (r : ℤ))`). -/
def coordEvenPureHodgeStructure (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ) :
    PureHodgeStructure (2 * (r : ℤ)) where
  carrier := CoordTensor (2 * r)
  finiteDimensional := inferInstance
  hodgePiece := coordHodgePiece τ (2 * r)
  isInternal := (coordPureHodgeStructure τ hτ (2 * r)).isInternal
  hodgeSymmetry := by
    intro p x hx
    have h := (coordPureHodgeStructure τ hτ (2 * r)).hodgeSymmetry p x hx
    have hidx : ((2 * r : ℕ) : ℤ) - p = 2 * (r : ℤ) - p := by push_cast; ring
    rwa [hidx] at h

/-- Even-weight (`2 * r`) coordinate polarized Hodge structure. -/
def coordEvenPolarizedHodgeStructure (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ) :
    PolarizedHodgeStructure (2 * (r : ℤ)) where
  toPureHodgeStructure := coordEvenPureHodgeStructure τ hτ r
  polarization :=
    { form := (coordPolarizedHodgeStructure τ hτ (2 * r)).polarization.form
      parity_symm := fun x y ↦ by
        have h := (coordPolarizedHodgeStructure τ hτ (2 * r)).polarization.parity_symm x y
        have hpow : (-1 : ℚ) ^ ((2 * r : ℕ) : ℤ) = (-1 : ℚ) ^ (2 * (r : ℤ)) := by
          push_cast; rfl
        rwa [hpow] at h
      hodgeRiemann_ortho := fun p q hpq u hu v hv ↦ by
        have hpq' : p + q ≠ ((2 * r : ℕ) : ℤ) := by push_cast; exact hpq
        exact (coordPolarizedHodgeStructure τ hτ (2 * r)).polarization.hodgeRiemann_ortho
          p q hpq' u hu v hv
      hodgeRiemann_pos := fun u hu ↦ by
        classical
        have h := (coordPolarizedHodgeStructure τ hτ (2 * r)).polarization.hodgeRiemann_pos u hu
        have hweil : (coordEvenPureHodgeStructure τ hτ r).weilOperator u =
            (coordPureHodgeStructure τ hτ (2 * r)).weilOperator u := by
          let weilE := (coordEvenPureHodgeStructure τ hτ r).weilOperator
          let weilP : Complexification (coordEvenPureHodgeStructure τ hτ r).carrier →ₗ[ℂ]
              Complexification (coordEvenPureHodgeStructure τ hτ r).carrier :=
            (coordPureHodgeStructure τ hτ (2 * r)).weilOperator
          let d := DirectSum.decompose (coordEvenPureHodgeStructure τ hτ r).hodgePiece u
          have hsum : u = ∑ p ∈ d.support, (d p).val :=
            (DirectSum.sum_support_decompose
              (coordEvenPureHodgeStructure τ hτ r).hodgePiece u).symm
          change weilE u = weilP u
          conv_lhs => rw [hsum]
          conv_rhs => rw [hsum]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change (coordEvenPureHodgeStructure τ hτ r).weilOperator (d p).val =
            (coordPureHodgeStructure τ hτ (2 * r)).weilOperator (d p).val
          rw [(coordEvenPureHodgeStructure τ hτ r).weilOperator_apply_of_mem (d p).prop,
            (coordPureHodgeStructure τ hτ (2 * r)).weilOperator_apply_of_mem (d p).prop]
          have hidx : 2 * p - 2 * (r : ℤ) = 2 * p - ((2 * r : ℕ) : ℤ) := by push_cast; ring
          rw [hidx]; rfl
        rwa [hweil] }

/-- Helper: `complexifySubmodule` preserves intersections and disjointness (`ℚ`-flatness). -/
private lemma coord_complexifySubmodule_inf {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W₁ W₂ : Submodule ℚ V) :
    complexifySubmodule (W₁ ⊓ W₂) = complexifySubmodule W₁ ⊓ complexifySubmodule W₂ := by
  ext z
  simp only [Submodule.mem_inf, mem_complexifySubmodule_iff_forall_retract, forall_and]

private lemma coord_complexifySubmodule_bot {V : Type u} [AddCommGroup V] [Module ℚ V] :
    complexifySubmodule (⊥ : Submodule ℚ V) = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [(Submodule.mem_bot ℚ).mp hv, map_zero]
  exact Submodule.zero_mem _

private lemma coord_complexifySubmodule_disjoint {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W₁ W₂ : Submodule ℚ V} (h : Disjoint W₁ W₂) :
    Disjoint (complexifySubmodule W₁) (complexifySubmodule W₂) := by
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  have hinf : z ∈ complexifySubmodule (W₁ ⊓ W₂) := by
    rw [coord_complexifySubmodule_inf]; exact ⟨hz1, hz2⟩
  rw [h.eq_bot, coord_complexifySubmodule_bot, Submodule.mem_bot] at hinf
  exact hinf

/-- The intersection of two `HodgeSubstructure`s is again a `HodgeSubstructure`. -/
private def hodgeSubstructureInf {k : ℤ} {V : PureHodgeStructure.{u} k}
    (W₁ W₂ : HodgeSubstructure V) : HodgeSubstructure V where
  toSubmodule := W₁.toSubmodule ⊓ W₂.toSubmodule
  hodge_decomp := fun z hz ↦ by
    rw [coord_complexifySubmodule_inf] at hz
    have h1 := W₁.hodge_decomp z hz.1
    have h2 := W₂.hodge_decomp z hz.2
    rw [coord_complexifySubmodule_inf]
    intro p
    exact ⟨h1 p, h2 p⟩

/-- Decomposition of `(W₁ ⊕ W₂) ∩ Hdg^p` in the direct sum of two `HodgeSubstructure`s. -/
private lemma hodgeClasses_mem_of_disjoint_sup {p : ℕ} {V : PureHodgeStructure.{u} (2 * (p : ℤ))}
    (W₁ W₂ : HodgeSubstructure V) (hdisj : Disjoint W₁.toSubmodule W₂.toSubmodule)
    {x₁ x₂ : V.carrier} (hx₁ : x₁ ∈ W₁.toSubmodule) (hx₂ : x₂ ∈ W₂.toSubmodule)
    (hsum : x₁ + x₂ ∈ V.hodgeClasses) :
    x₁ ∈ V.hodgeClasses ∧ x₂ ∈ V.hodgeClasses := by
  classical
  let c1 := complexificationMap V.carrier x₁
  let c2 := complexificationMap V.carrier x₂
  have hc1W : c1 ∈ complexifySubmodule W₁.toSubmodule :=
    complexificationMap_mem_complexifySubmodule hx₁
  have hc2W : c2 ∈ complexifySubmodule W₂.toSubmodule :=
    complexificationMap_mem_complexifySubmodule hx₂
  have hc1_dec := W₁.hodge_decomp c1 hc1W
  have hc2_dec := W₂.hodge_decomp c2 hc2W
  have hsum_mem : c1 + c2 ∈ V.hodgePiece (p : ℤ) := by
    change complexificationMap V.carrier x₁ + complexificationMap V.carrier x₂ ∈ _
    rw [← map_add]; exact hsum
  let d := DirectSum.decomposeLinearEquiv V.hodgePiece
  have hsum_d : ∀ r : ℤ, r ≠ (p : ℤ) → (d c1 r : Complexification V.carrier) +
      (d c2 r : Complexification V.carrier) = 0 := by
    intro r hr
    have h1 : d (c1 + c2) = DirectSum.of (fun s ↦ V.hodgePiece s) (p : ℤ) ⟨c1 + c2, hsum_mem⟩ :=
      DirectSum.decompose_of_mem V.hodgePiece hsum_mem
    have h2 : (d (c1 + c2) r : Complexification V.carrier) = 0 := by
      rw [h1, DirectSum.of_eq_of_ne _ _ _ hr]; rfl
    rw [map_add] at h2
    exact h2
  have hdisjC := coord_complexifySubmodule_disjoint hdisj
  have h0_both : ∀ r : ℤ, r ≠ (p : ℤ) →
      (d c1 r : Complexification V.carrier) = 0 ∧
      (d c2 r : Complexification V.carrier) = 0 := by
    intro r hr
    have hadd := hsum_d r hr
    have heq : (d c1 r : Complexification V.carrier) = -(d c2 r : Complexification V.carrier) :=
      eq_neg_of_add_eq_zero_left hadd
    have hm1 : (d c1 r : Complexification V.carrier) ∈ complexifySubmodule W₁.toSubmodule :=
      hc1_dec r
    have hm2 : (d c1 r : Complexification V.carrier) ∈ complexifySubmodule W₂.toSubmodule := by
      rw [heq]; exact Submodule.neg_mem _ (hc2_dec r)
    have h10 := (Submodule.disjoint_def.mp hdisjC) _ hm1 hm2
    have h20 : (d c2 r : Complexification V.carrier) = 0 := by
      rw [h10, zero_add] at hadd; exact hadd
    exact ⟨h10, h20⟩
  have hreconst : ∀ c : Complexification V.carrier,
      (∀ r : ℤ, r ≠ (p : ℤ) → (d c r : Complexification V.carrier) = 0) →
      c ∈ V.hodgePiece (p : ℤ) := by
    intro c hc0
    have htot := DirectSum.sum_support_decompose V.hodgePiece c
    rw [← htot]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : r = (p : ℤ)
    · subst hr; exact (DirectSum.decompose V.hodgePiece c (p : ℤ)).prop
    · change (d c r : Complexification V.carrier) ∈ V.hodgePiece (p : ℤ)
      rw [hc0 r hr]; exact Submodule.zero_mem _
  exact ⟨hreconst c1 (fun r hr ↦ (h0_both r hr).1),
         hreconst c2 (fun r hr ↦ (h0_both r hr).2)⟩

/-- **HODGE CLASS DECOMPOSITION IN A FINITE SUM VIA POLARIZED HODGE SEMISIMPLICITY
(`hodgeClasses_mem_sup_of_polarized`)**:
For every polarized pure `ℚ`-Hodge structure `V` (even weight `2p`) and two Hodge substructures `W₁, W₂`:
if `x ∈ Hdg^p(V) ∩ (W₁ ⊔ W₂)`, then `x = x₁ + x₂` (`x₁ ∈ W₁ ∩ Hdg^p`, `x₂ ∈ W₂ ∩ Hdg^p`)! -/
theorem hodgeClasses_mem_sup_of_polarized {p : ℕ} (V : PolarizedHodgeStructure (2 * (p : ℤ)))
    (W₁ W₂ : HodgeSubstructure V.toPureHodgeStructure)
    {x : V.toPureHodgeStructure.carrier}
    (hx_hdg : x ∈ V.toPureHodgeStructure.hodgeClasses)
    (hx_sup : x ∈ W₁.toSubmodule ⊔ W₂.toSubmodule) :
    ∃ x₁ ∈ W₁.toSubmodule, ∃ x₂ ∈ W₂.toSubmodule,
      x₁ ∈ V.toPureHodgeStructure.hodgeClasses ∧
      x₂ ∈ V.toPureHodgeStructure.hodgeClasses ∧
      x = x₁ + x₂ := by
  let Wint := hodgeSubstructureInf W₁ W₂
  let Wperp := V.orthogonalHodgeSubstructure Wint
  let W₂' := hodgeSubstructureInf W₂ Wperp
  have hdisj : Disjoint W₁.toSubmodule W₂'.toSubmodule := by
    rw [Submodule.disjoint_def]
    intro y hy1 hy2'
    have hy_int : y ∈ Wint.toSubmodule := ⟨hy1, hy2'.1⟩
    have hy_perp : y ∈ Wperp.toSubmodule := hy2'.2
    exact (Submodule.disjoint_def.mp (V.disjoint_orthogonal Wint)) y hy_int hy_perp
  rcases Submodule.mem_sup.mp hx_sup with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  have hcompl := V.isCompl_orthogonal Wint
  obtain ⟨a, ha, b, hb, hw2_eq⟩ := Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ trivial :
    w₂ ∈ Wint.toSubmodule ⊔ Wperp.toSubmodule)
  have hbW2 : b ∈ W₂.toSubmodule := by
    have hbeq : b = w₂ - a := by rw [← hw2_eq]; abel
    rw [hbeq]; exact Submodule.sub_mem _ hw₂ ha.2
  have hbW2' : b ∈ W₂'.toSubmodule := ⟨hbW2, hb⟩
  have hw1a : w₁ + a ∈ W₁.toSubmodule := Submodule.add_mem _ hw₁ ha.1
  have hsum_eq : w₁ + w₂ = (w₁ + a) + b := by rw [← hw2_eq]; abel
  rw [hsum_eq] at hx_hdg
  have hsplit := hodgeClasses_mem_of_disjoint_sup W₁ W₂' hdisj hw1a hbW2' hx_hdg
  exact ⟨w₁ + a, hw1a, b, hbW2, hsplit.1, hsplit.2, hsum_eq⟩

/-- The supremum of two `HodgeSubstructure`s is again a `HodgeSubstructure`. -/
private def hodgeSubstructureSup {p : ℕ} (V : PolarizedHodgeStructure (2 * (p : ℤ)))
    (W₁ W₂ : HodgeSubstructure V.toPureHodgeStructure) :
    HodgeSubstructure V.toPureHodgeStructure where
  toSubmodule := W₁.toSubmodule ⊔ W₂.toSubmodule
  hodge_decomp := fun z hz ↦ by
    have hsupC : complexifySubmodule (W₁.toSubmodule ⊔ W₂.toSubmodule) =
        complexifySubmodule W₁.toSubmodule ⊔ complexifySubmodule W₂.toSubmodule := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left
          (complexificationMap_mem_complexifySubmodule ha))
          (Submodule.mem_sup_right (complexificationMap_mem_complexifySubmodule hb))
      · refine sup_le ?_ ?_
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨v, hv, rfl⟩
          exact complexificationMap_mem_complexifySubmodule (Submodule.mem_sup_left hv)
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨v, hv, rfl⟩
          exact complexificationMap_mem_complexifySubmodule (Submodule.mem_sup_right hv)
    rw [hsupC] at hz ⊢
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    intro r
    have hadd : (DirectSum.decompose V.toPureHodgeStructure.hodgePiece (z₁ + z₂) r :
        Complexification V.toPureHodgeStructure.carrier) =
        (DirectSum.decompose V.toPureHodgeStructure.hodgePiece z₁ r :
          Complexification V.toPureHodgeStructure.carrier) +
        (DirectSum.decompose V.toPureHodgeStructure.hodgePiece z₂ r :
          Complexification V.toPureHodgeStructure.carrier) := by
      change (DirectSum.decomposeLinearEquiv V.toPureHodgeStructure.hodgePiece (z₁ + z₂) r :
        Complexification V.toPureHodgeStructure.carrier) = _
      rw [map_add]; rfl
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (W₁.hodge_decomp z₁ hz₁ r))
      (Submodule.mem_sup_right (W₂.hodge_decomp z₂ hz₂ r))

/-- Every Hodge class in the supremum of a family of `HodgeSubstructure`s over a finite index set
is a sum of Hodge classes of the components! -/
private lemma hodgeClasses_mem_finset_sup_of_polarized {p : ℕ} {ι : Type*}
    (V : PolarizedHodgeStructure (2 * (p : ℤ)))
    (W : ι → HodgeSubstructure V.toPureHodgeStructure) (s : Finset ι)
    {x : V.toPureHodgeStructure.carrier}
    (hx_hdg : x ∈ V.toPureHodgeStructure.hodgeClasses)
    (hx_sup : x ∈ ⨆ i ∈ s, (W i).toSubmodule) :
    x ∈ ⨆ i ∈ s, ((W i).toSubmodule ⊓ V.toPureHodgeStructure.hodgeClasses) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx_sup ⊢
    exact hx_sup
  | insert a s ha ih =>
    rw [Finset.iSup_insert] at hx_sup ⊢
    have hex_W : ∃ Ws : HodgeSubstructure V.toPureHodgeStructure,
        Ws.toSubmodule = ⨆ i ∈ s, (W i).toSubmodule := by
      clear hx_sup hx_hdg ih ha a x
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨⟨⊥, fun z hz ↦ ?_⟩, by simp⟩
        rw [coord_complexifySubmodule_bot] at hz ⊢
        rw [(Submodule.mem_bot ℂ).mp hz]
        intro r
        have h0 : DirectSum.decompose V.toPureHodgeStructure.hodgePiece 0 = 0 :=
          map_zero (DirectSum.decomposeLinearEquiv V.toPureHodgeStructure.hodgePiece)
        rw [h0]; exact Submodule.zero_mem _
      | insert b t hb iht =>
        rcases iht with ⟨Wt, hWt⟩
        refine ⟨hodgeSubstructureSup V (W b) Wt, ?_⟩
        change (W b).toSubmodule ⊔ Wt.toSubmodule = _
        rw [hWt, Finset.iSup_insert]
    rcases hex_W with ⟨Ws, hWs⟩
    rw [← hWs] at hx_sup
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁_hdg, hx₂_hdg, rfl⟩ :=
      hodgeClasses_mem_sup_of_polarized V (W a) Ws hx_hdg hx_sup
    rw [hWs] at hx₂
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hx₁, hx₁_hdg⟩)
      (Submodule.mem_sup_right (ih hx₂_hdg hx₂))

/-- Helper: the image of `coordWedgeInsert i j hij` maps the `(n, p)` and `(n + 2, p + 1)`
Hodge pieces in `coordHodgePiece`! -/
private lemma coordWedgeInsert_hodge_shift (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) (p : ℤ)
    (x : Complexification (CoordTensor n))
    (hx : x ∈ coordHodgePiece τ n p) :
    LinearMap.baseChange ℂ (coordWedgeInsert i j hij) x ∈
      coordHodgePiece τ (n + 2) (p + 1) := by
  have hmem_basis : ∀ (f : Fin n → Bool),
      ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p →
      LinearMap.baseChange ℂ (coordWedgeInsert i j hij)
        ((coordComplexEquiv n).symm (coordHodgeBasis τ n f)) ∈
      coordHodgePiece τ (n + 2) (p + 1) := by
    intro f hf
    let eIdx := insertTwoEquiv i j hij
    let mkF (bi bj : Bool) : Fin (n + 2) → Bool := fun a ↦
      match eIdx.symm a with
      | Sum.inl 0 => bi
      | Sum.inl 1 => bj
      | Sum.inr k => f k
    have hmk_i : ∀ bi bj, mkF bi bj i = bi := fun bi bj ↦ by
      dsimp only [mkF]
      have h0 : eIdx.symm i = Sum.inl 0 := eIdx.symm_apply_apply (Sum.inl 0)
      rw [h0]
    have hmk_j : ∀ bi bj, mkF bi bj j = bj := fun bi bj ↦ by
      dsimp only [mkF]
      have h1 : eIdx.symm j = Sum.inl 1 := eIdx.symm_apply_apply (Sum.inl 1)
      rw [h1]
    have hmk_k : ∀ bi bj k, mkF bi bj (insertTwoIdx i j hij k) = f k := fun bi bj k ↦ by
      dsimp only [mkF]
      have hk : eIdx.symm (insertTwoIdx i j hij k) = Sum.inr k := eIdx.symm_apply_apply (Sum.inr k)
      rw [hk]
    have hcard_mk : ∀ (bi bj : Bool), bi ≠ bj →
        ((Finset.univ.filter (fun a : Fin (n + 2) ↦ mkF bi bj a = true)).card : ℤ) = p + 1 := by
      intro bi bj hne
      have hcard_eq : (Finset.univ.filter (fun a : Fin (n + 2) ↦ mkF bi bj a = true)).card =
          (Finset.univ.filter (fun u : Fin 2 ⊕ Fin n ↦ mkF bi bj (eIdx u) = true)).card := by
        refine Finset.card_bij (fun a _ ↦ eIdx.symm a) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rwa [eIdx.apply_symm_apply]
        · intro a₁ _ a₂ _ h; exact eIdx.symm.injective h
        · intro u hu; refine ⟨eIdx u, ?_, eIdx.symm_apply_apply u⟩
          simpa using hu
      rw [hcard_eq]
      have hsum_card :
          (Finset.univ.filter (fun u : Fin 2 ⊕ Fin n ↦ mkF bi bj (eIdx u) = true)).card =
          (Finset.univ.filter (fun t : Fin 2 ↦ mkF bi bj (eIdx (Sum.inl t)) = true)).card +
          (Finset.univ.filter (fun k : Fin n ↦ mkF bi bj (eIdx (Sum.inr k)) = true)).card := by
        let sL : Finset (Fin 2 ⊕ Fin n) := (Finset.univ.filter (fun t : Fin 2 ↦
          mkF bi bj (eIdx (Sum.inl t)) = true)).map
          ⟨(Sum.inl : Fin 2 → Fin 2 ⊕ Fin n), Sum.inl_injective⟩
        let sR : Finset (Fin 2 ⊕ Fin n) := (Finset.univ.filter (fun k : Fin n ↦
          mkF bi bj (eIdx (Sum.inr k)) = true)).map
          ⟨(Sum.inr : Fin n → Fin 2 ⊕ Fin n), Sum.inr_injective⟩
        have hunion : Finset.univ.filter (fun u : Fin 2 ⊕ Fin n ↦
            mkF bi bj (eIdx u) = true) = sL ∪ sR := by
          ext u; rcases u with t | k <;> simp [sL, sR]
        have hdisj : Disjoint sL sR := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          simp only [sL, sR, Finset.mem_map, Function.Embedding.coeFn_mk] at hu1 hu2
          rcases hu1 with ⟨_, _, rfl⟩; rcases hu2 with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      rw [hsum_card]
      have hL : (Finset.univ.filter (fun t : Fin 2 ↦
          mkF bi bj (eIdx (Sum.inl t)) = true)).card = 1 := by
        have h0 : mkF bi bj (eIdx (Sum.inl 0)) = bi := hmk_i bi bj
        have h1 : mkF bi bj (eIdx (Sum.inl 1)) = bj := hmk_j bi bj
        cases bi <;> cases bj
        · exact absurd rfl hne
        · have hset : Finset.univ.filter (fun t : Fin 2 ↦
              mkF false true (eIdx (Sum.inl t)) = true) = {1} := by
            ext t; fin_cases t <;> simp [h0, h1]
          rw [hset, Finset.card_singleton]
        · have hset : Finset.univ.filter (fun t : Fin 2 ↦
              mkF true false (eIdx (Sum.inl t)) = true) = {0} := by
            ext t; fin_cases t <;> simp [h0, h1]
          rw [hset, Finset.card_singleton]
        · exact absurd rfl hne
      have hR : (Finset.univ.filter (fun k : Fin n ↦
          mkF bi bj (eIdx (Sum.inr k)) = true)).card =
          (Finset.univ.filter (fun k : Fin n ↦ f k = true)).card := by
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_eq (congrArg (· = true) (hmk_k bi bj k))
      rw [hL, hR]; omega
    -- `coordComplexEquiv (wedgeInsert (basis f)) = (conj τ - τ)⁻¹ • (e_{f01} - e_{f10})`!
    have hdiff_ne : starRingEnd ℂ τ - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
    have hval : coordComplexEquiv (n + 2)
          (LinearMap.baseChange ℂ (coordWedgeInsert i j hij)
            ((coordComplexEquiv n).symm (coordHodgeBasis τ n f))) =
        (starRingEnd ℂ τ - τ)⁻¹ •
          (coordHodgeBasis τ (n + 2) (mkF true false) -
            coordHodgeBasis τ (n + 2) (mkF false true)) := by
      ext s
      rw [coordComplexEquiv_baseChange_wedgeInsert, LinearEquiv.apply_symm_apply]
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coordHodgeBasis]
      have hfac : ∀ (bi bj : Bool),
          (∏ a : Fin (n + 2),
              if s a = 0 then (1 : ℂ) else if mkF bi bj a then τ else starRingEnd ℂ τ) =
            (if s i = 0 then (1 : ℂ) else if bi then τ else starRingEnd ℂ τ) *
            (if s j = 0 then (1 : ℂ) else if bj then τ else starRingEnd ℂ τ) *
            (∏ k : Fin n,
              if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ) := by
        intro bi bj
        rw [← Fintype.prod_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.prod_sum_type,
          Fin.prod_univ_two]
        have hi0 : eIdx (Sum.inl 0) = i := rfl
        have hj1 : eIdx (Sum.inl 1) = j := rfl
        have hkr : ∀ k : Fin n, eIdx (Sum.inr k) = insertTwoIdx i j hij k := fun _ ↦ rfl
        simp only [hi0, hj1, hkr, hmk_i, hmk_j, hmk_k]
      rw [hfac true false, hfac false true]
      rcases fin2_eq_zero_or_one (s i) with hsi0 | hsi1 <;>
        rcases fin2_eq_zero_or_one (s j) with hsj0 | hsj1
      · simp [hsi0, hsj0]
      · simp only [hsi0, hsj1, and_self, ↓reduceIte, one_mul, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, Bool.false_eq_true, Function.comp_apply]
        have h : (starRingEnd ℂ τ - τ)⁻¹ *
            (starRingEnd ℂ τ * (∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ) -
             τ * (∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ)) =
            ∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ := by
          rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
        exact h.symm
      · simp only [hsi1, hsj0, one_ne_zero, zero_ne_one, ↓reduceIte, and_self,
          mul_one, Bool.false_eq_true, Function.comp_apply]
        have h : (starRingEnd ℂ τ - τ)⁻¹ *
            (τ * (∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ) -
             starRingEnd ℂ τ * (∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ)) =
            -(∏ k : Fin n, if s (insertTwoIdx i j hij k) = 0 then (1 : ℂ)
              else if f k then τ else starRingEnd ℂ τ) := by
          have hneg : τ - starRingEnd ℂ τ = -(starRingEnd ℂ τ - τ) := by ring
          rw [← sub_mul, hneg, neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
        exact h.symm
      · simp only [hsi1, hsj1, one_ne_zero, and_false, false_and, ↓reduceIte,
          Bool.false_eq_true]
        ring
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hval]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.subset_span ⟨mkF true false, hcard_mk true false (by decide), rfl⟩
    · exact Submodule.subset_span ⟨mkF false true, hcard_mk false true (by decide), rfl⟩
  have hx' : coordComplexEquiv n x ∈ Submodule.span ℂ {z : CoordTensorC n |
      ∃ f : Fin n → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
        z = coordHodgeBasis τ n f} := hx
  have hx_eq : x = (coordComplexEquiv n).symm (coordComplexEquiv n x) :=
    ((coordComplexEquiv n).symm_apply_apply x).symm
  rw [hx_eq]
  refine Submodule.span_induction
    (p := fun w _ ↦ LinearMap.baseChange ℂ (coordWedgeInsert i j hij)
        ((coordComplexEquiv n).symm w) ∈ coordHodgePiece τ (n + 2) (p + 1))
    ?_ (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c h1) hx'
  rintro _ ⟨f, hf, rfl⟩
  exact hmem_basis f hf

/-- Helper: evaluation of a finite sum of `DirectSum` at a component. -/
private lemma directSum_finset_sum_apply {ι α : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] (s : Finset α) (f : α → ⨁ i, M i) (i : ι) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

private def coordEvenWedgeInsertHodgeSubstructure (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    {r : ℕ} (i j : Fin (2 * r + 2)) (hij : i < j) :
    HodgeSubstructure (coordEvenPureHodgeStructure τ hτ (r + 1)) where
  toSubmodule := LinearMap.range (coordWedgeInsert (n := 2 * r) i j hij)
  hodge_decomp := fun z hz ↦ by
    classical
    have hmap : complexifySubmodule (LinearMap.range (coordWedgeInsert (n := 2 * r) i j hij)) =
        LinearMap.range (LinearMap.baseChange ℂ (coordWedgeInsert (n := 2 * r) i j hij)) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨complexificationMap _ y, rfl⟩
      · rintro _ ⟨u, rfl⟩
        induction u using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | tmul c y =>
          rw [LinearMap.baseChange_tmul]
          have hcv : c ⊗ₜ[ℚ] (coordWedgeInsert (n := 2 * r) i j hij y) =
              c • complexificationMap (CoordTensor (2 * r + 2))
                (coordWedgeInsert (n := 2 * r) i j hij y) := by
            change c ⊗ₜ[ℚ] _ = c • ((1 : ℂ) ⊗ₜ[ℚ] _)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hcv]
          exact Submodule.smul_mem _ c
            (complexificationMap_mem_complexifySubmodule ⟨y, rfl⟩)
    change z ∈ complexifySubmodule (LinearMap.range (coordWedgeInsert (n := 2 * r) i j hij)) at hz
    rw [hmap] at hz
    rcases hz with ⟨u, rfl⟩
    let d1 := DirectSum.decompose (coordEvenPureHodgeStructure τ hτ r).hodgePiece
    let d2 := DirectSum.decomposeLinearEquiv (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece
    let fC : Complexification (coordEvenPureHodgeStructure τ hτ r).carrier →ₗ[ℂ]
        Complexification (coordEvenPureHodgeStructure τ hτ (r + 1)).carrier :=
      LinearMap.baseChange ℂ (coordWedgeInsert (n := 2 * r) i j hij)
    let u0 : Complexification (coordEvenPureHodgeStructure τ hτ r).carrier := u
    have hshift : ∀ s : ℤ, fC (d1 u0 s).val ∈
        (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece (s + 1) := fun s ↦
      coordWedgeInsert_hodge_shift τ hτ i j hij s (d1 u0 s).val (d1 u0 s).prop
    have htot : ∑ s ∈ (d1 u0).support, fC (d1 u0 s).val = fC u0 := by
      rw [← map_sum, DirectSum.sum_support_decompose]
    let g : ⨁ s : ℤ, (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece s :=
      ∑ s ∈ (d1 u0).support,
        DirectSum.of (fun t ↦ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece t)
          (s + 1) ⟨fC (d1 u0 s).val, hshift s⟩
    have hg_eq : d2 (fC u0) = g := by
      rw [← htot, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact DirectSum.decompose_of_mem (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece
        (hshift s)
    intro p
    change (d2 (fC u0) p).val ∈
      complexifySubmodule (LinearMap.range (coordWedgeInsert (n := 2 * r) i j hij))
    rw [hmap, hg_eq]
    have hmem_rg : (g p).val ∈ LinearMap.range fC := by
      dsimp only [g]
      rw [directSum_finset_sum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      by_cases hs : s + 1 = p
      · subst hs; rw [DirectSum.of_eq_same]
        exact ⟨(d1 u0 s).val, rfl⟩
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hs)]; exact Submodule.zero_mem _
    exact hmem_rg

private lemma coordWedgeInsert_mem_hodgeClasses_iff (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    {r : ℕ} (i j : Fin (2 * r + 2)) (hij : i < j) (y : CoordTensor (2 * r)) :
    coordWedgeInsert (n := 2 * r) i j hij y ∈
        (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgeClasses ↔
      y ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses := by
  classical
  constructor
  · intro hy
    have hfC_inj0 : Function.Injective
        (LinearMap.baseChange ℂ (coordWedgeInsert (n := 2 * r) i j hij)) := by
      intro a b hab
      apply (coordComplexEquiv (2 * r)).injective
      ext t
      let eIdx := insertTwoEquiv (n := 2 * r) i j hij
      let s : Fin (2 * r + 2) → Fin 2 := fun x ↦
        match eIdx.symm x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr k => t k
      have h0 := congrFun (congrArg (coordComplexEquiv (2 * r + 2)) hab) s
      rw [coordComplexEquiv_baseChange_wedgeInsert, coordComplexEquiv_baseChange_wedgeInsert] at h0
      have hsi : s i = 0 := by
        have hi : eIdx.symm i = Sum.inl 0 := eIdx.symm_apply_apply (Sum.inl 0)
        dsimp only [s]; rw [hi]
      have hsj : s j = 1 := by
        have hj : eIdx.symm j = Sum.inl 1 := eIdx.symm_apply_apply (Sum.inl 1)
        dsimp only [s]; rw [hj]
      simp only [hsi, hsj, and_self, ↓reduceIte] at h0
      have hcomp : s ∘ insertTwoIdx (n := 2 * r) i j hij = t := by
        ext k; dsimp only [Function.comp_apply, s]
        have hk : eIdx.symm (insertTwoIdx (n := 2 * r) i j hij k) = Sum.inr k :=
          eIdx.symm_apply_apply (Sum.inr k)
        rw [hk]
      rwa [hcomp] at h0
    let d1 := DirectSum.decompose (coordEvenPureHodgeStructure τ hτ r).hodgePiece
    let fC : Complexification (coordEvenPureHodgeStructure τ hτ r).carrier →ₗ[ℂ]
        Complexification (coordEvenPureHodgeStructure τ hτ (r + 1)).carrier :=
      LinearMap.baseChange ℂ (coordWedgeInsert (n := 2 * r) i j hij)
    let u : Complexification (coordEvenPureHodgeStructure τ hτ r).carrier :=
      complexificationMap (CoordTensor (2 * r)) y
    have hshift : ∀ s : ℤ, fC (d1 u s).val ∈
        (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece (s + 1) := fun s ↦
      coordWedgeInsert_hodge_shift τ hτ i j hij s (d1 u s).val (d1 u s).prop
    have hfu : fC u ∈ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece ((r + 1 : ℕ) : ℤ) := hy
    have htot : ∑ s ∈ (d1 u).support, fC (d1 u s).val = fC u := by
      rw [← map_sum, DirectSum.sum_support_decompose]
    let g : ⨁ s : ℤ, (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece s :=
      ∑ s ∈ (d1 u).support,
        DirectSum.of (fun t ↦ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece t)
          (s + 1) ⟨fC (d1 u s).val, hshift s⟩
    have hg1 : g = DirectSum.of (fun t ↦ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece t)
        ((r + 1 : ℕ) : ℤ) ⟨fC u, hfu⟩ := by
      let d2 := DirectSum.decomposeLinearEquiv (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece
      have h1 : d2 (fC u) = g := by
        rw [← htot, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact DirectSum.decompose_of_mem (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece
          (hshift s)
      have h2 : d2 (fC u) = DirectSum.of
          (fun t ↦ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece t)
          ((r + 1 : ℕ) : ℤ) ⟨fC u, hfu⟩ :=
        DirectSum.decompose_of_mem (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgePiece hfu
      exact h1.symm.trans h2
    have hcomp0 : ∀ s ∈ (d1 u).support, s ≠ (r : ℤ) → (d1 u s).val = 0 := by
      intro s hs hsr
      have hgs := congrArg (fun z ↦ (z (s + 1)).val) hg1
      rw [DirectSum.of_eq_of_ne _ _ _ (by omega : s + 1 ≠ ((r + 1 : ℕ) : ℤ))] at hgs
      dsimp only [g] at hgs
      rw [directSum_finset_sum_apply, Submodule.coe_sum,
        Finset.sum_eq_single s] at hgs
      · rw [DirectSum.of_eq_same] at hgs
        exact hfC_inj0 (hgs.trans (map_zero fC).symm)
      · intro s' _ hs's
        rw [DirectSum.of_eq_of_ne _ _ _ (by omega : s + 1 ≠ s' + 1)]; rfl
      · intro h; exact absurd hs h
    change u ∈ (coordEvenPureHodgeStructure τ hτ r).hodgePiece (r : ℤ)
    rw [← DirectSum.sum_support_decompose (coordEvenPureHodgeStructure τ hτ r).hodgePiece u]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    by_cases hsr : s = (r : ℤ)
    · rw [hsr]; exact (d1 u (r : ℤ)).prop
    · rw [hcomp0 s hs hsr]; exact Submodule.zero_mem _
  · intro hy
    have h := coordWedgeInsert_hodge_shift τ hτ (n := 2 * r) i j hij (r : ℤ) _ hy
    have hidx : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [hidx] at h

/-- **`Hdg^r(Sym^{2r}(V)) = ⊥` IN THE NON-CM CASE (`coordSym_hodge_eq_zero_of_nonCM`)**:
For every `r ≥ 1` and every non-CM `τ ∈ ℂ \ ℝ` (`∀ a b c : ℚ, a τ² + b τ + c = 0 → a = b = c = 0`),
every `S_{2r}`-invariant `(r, r)`-Hodge class is identically zero! -/
theorem coordSym_hodge_eq_zero_of_nonCM (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (hnonCM : ∀ a b c : ℚ, (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (r : ℕ) (hr : 1 ≤ r) (c : CoordTensor (2 * r))
    (hsym : ∀ σ : Equiv.Perm (Fin (2 * r)), coordPermAct (2 * r) σ c = c)
    (hhdg : c ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses) : c = 0 := by
  let B := coordHodgeModuleBasis τ hτ (2 * r)
  let z : CoordTensorC (2 * r) := coordComplexEquiv (2 * r) (complexificationMap _ c)
  have hz_span : z ∈ Submodule.span ℂ {w : CoordTensorC (2 * r) |
      ∃ f : Fin (2 * r) → Bool,
        ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = (r : ℤ) ∧
        w = coordHodgeBasis τ (2 * r) f} := hhdg
  -- `z` is `S_{2r}`-invariant, so all `B.repr z f` for `#{f = true} = r` are equal:
  have hz_perm : ∀ σ : Equiv.Perm (Fin (2 * r)), (fun s ↦ z (s ∘ σ)) = z := fun σ ↦ by
    ext s
    have h1 := congrFun (hsym σ) s
    dsimp only [z]
    rw [coordComplexEquiv_complexificationMap, coordComplexEquiv_complexificationMap]
    exact congrArg (fun q : ℚ ↦ (q : ℂ)) h1
  have hrepr_out : ∀ f : Fin (2 * r) → Bool,
      (Finset.univ.filter (fun k ↦ f k = true)).card ≠ r → B.repr z f = 0 := by
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ f : Fin (2 * r) → Bool,
        (Finset.univ.filter (fun k ↦ f k = true)).card ≠ r → B.repr w f = 0)
      ?_ (fun _ _ ↦ by simp)
      (fun _ _ _ _ h1 h2 f hf ↦ by simp [h1 f hf, h2 f hf])
      (fun _ _ _ h1 f hf ↦ by simp [h1 f hf]) hz_span
    rintro _ ⟨f₀, hf₀, rfl⟩ f hf
    have hne : f₀ ≠ f := fun h ↦ hf (by rw [← h]; omega)
    have hbf : coordHodgeBasis τ (2 * r) f₀ = B f₀ := by simp [B, coordHodgeModuleBasis]
    rw [hbf, B.repr_self, Finsupp.single_eq_of_ne hne.symm]
  have hrepr_perm : ∀ (σ : Equiv.Perm (Fin (2 * r))) (f : Fin (2 * r) → Bool),
      B.repr z (f ∘ σ) = B.repr z f := by
    intro σ f
    have h1 : (∑ g : Fin (2 * r) → Bool, B.repr z g • coordHodgeBasis τ (2 * r) g) = z := by
      simpa [B, coordHodgeModuleBasis] using B.sum_repr z
    have h2 : (∑ g : Fin (2 * r) → Bool, B.repr z g • coordHodgeBasis τ (2 * r) (g ∘ σ.symm)) =
        z := by
      conv_rhs => rw [← hz_perm σ]
      ext s
      have h1s := congrFun h1 (s ∘ σ)
      rw [Finset.sum_apply] at h1s ⊢
      rw [← h1s]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [← coordHodgeBasis_perm]
    have h3 : (∑ g : Fin (2 * r) → Bool, B.repr z (g ∘ σ) • B g) = z := by
      have hBg : ∀ g, B g = coordHodgeBasis τ (2 * r) g := fun g ↦ by
        simp [B, coordHodgeModuleBasis]
      simp_rw [hBg]
      have hreidx := Fintype.sum_equiv
        (Equiv.arrowCongr σ (Equiv.refl Bool))
        (fun g ↦ B.repr z g • coordHodgeBasis τ (2 * r) (g ∘ σ.symm))
        (fun g ↦ B.repr z (g ∘ σ) • coordHodgeBasis τ (2 * r) g)
        (fun g ↦ by
          have hcomp : (g ∘ σ.symm) ∘ σ = g := by ext k; simp
          change B.repr z g • coordHodgeBasis τ (2 * r) (g ∘ σ.symm) =
            B.repr z ((g ∘ σ.symm) ∘ σ) • coordHodgeBasis τ (2 * r) (g ∘ σ.symm)
          rw [hcomp])
      rw [← hreidx]
      exact h2
    have huniq := congrArg (Finsupp.lapply (R := ℂ) f) (congrArg B.repr h3)
    rw [map_sum, map_sum, Finset.sum_eq_single f] at huniq
    · simpa [B.repr_self] using huniq
    · intro g _ hgf; simp [B.repr_self, Finsupp.single_eq_of_ne hgf.symm]
    · intro hf; exact absurd (Finset.mem_univ f) hf
  -- Pick the canonical `f₀` (`k < r ↦ true`, else `false`) and let `λ := B.repr z f₀`:
  let f₀ : Fin (2 * r) → Bool := fun k ↦ decide (k.val < r)
  have hf0_card : (Finset.univ.filter (fun k : Fin (2 * r) ↦ f₀ k = true)).card = r := by
    let fEmb : Fin r → Fin (2 * r) := fun i ↦ ⟨i.val, by omega⟩
    have hfEmb : Function.Injective fEmb := fun a b h ↦
      Fin.ext (by have hv : a.val = b.val := congrArg (Fin.val : Fin (2 * r) → ℕ) h; exact hv)
    let emb : Fin r ↪ Fin (2 * r) := ⟨fEmb, hfEmb⟩
    have hfilt : Finset.univ.filter (fun k : Fin (2 * r) ↦ f₀ k = true) = Finset.univ.map emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f₀, decide_eq_true_eq,
        Finset.mem_map, emb, Function.Embedding.coeFn_mk, fEmb]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hall_eq : ∀ f : Fin (2 * r) → Bool,
      (Finset.univ.filter (fun k ↦ f k = true)).card = r → B.repr z f = B.repr z f₀ := by
    intro f hf
    let sT := Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)
    let sF := Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = false)
    have hcardT : Fintype.card sT = r := by rw [Fintype.card_coe]; exact hf
    have hcardF : Fintype.card sF = r := by
      rw [Fintype.card_coe]
      have hpart := card_filter_not_bool f
      have heq : sF = Finset.univ.filter (fun k : Fin (2 * r) ↦ (!f k) = true) := by
        ext k; cases f k <;> simp [sF]
      rw [heq]; omega
    let eT : sT ≃ Fin r := Fintype.equivFinOfCardEq hcardT
    let eF : sF ≃ Fin r := Fintype.equivFinOfCardEq hcardF
    let toF : Fin (2 * r) → Fin (2 * r) := fun k ↦
      if hk : f k = true then ⟨(eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val,
        by omega⟩
      else ⟨r + (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Bool.eq_false_iff.mpr hk⟩⟩).val, by omega⟩
    let invF : Fin (2 * r) → Fin (2 * r) := fun j ↦
      if hj : j.val < r then (eT.symm ⟨j.val, hj⟩).val
      else (eF.symm ⟨j.val - r, by omega⟩).val
    let σ : Equiv.Perm (Fin (2 * r)) :=
      { toFun := toF
        invFun := invF
        left_inv := fun k ↦ by
          dsimp only [toF, invF]
          by_cases hk : f k = true
          · simp only [hk, ↓reduceDIte]
            have hlt : (eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val < r :=
              (eT _).isLt
            simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          · have hkf : f k = false := Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceDIte]
            have hge : ¬(r + (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf⟩⟩).val < r) := by
              omega
            simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
        right_inv := fun j ↦ by
          dsimp only [toF, invF]
          by_cases hj : j.val < r
          · simp only [hj, ↓reduceDIte]
            have hk : f (eT.symm ⟨j.val, hj⟩).val = true :=
              (Finset.mem_filter.mp (eT.symm ⟨j.val, hj⟩).prop).2
            simp only [hk, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Fin.eta]
          · simp only [hj, ↓reduceDIte]
            have hk : f (eF.symm ⟨j.val - r, by omega⟩).val = false :=
              (Finset.mem_filter.mp (eF.symm ⟨j.val - r, by omega⟩).prop).2
            simp only [hk, Bool.false_eq_true, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
            ext; change r + (j.val - r) = j.val; omega }
    have hf_eq : f = f₀ ∘ σ := by
      ext k; dsimp only [Function.comp_apply, f₀, σ, Equiv.coe_fn_mk, toF]
      by_cases hk : f k = true
      · simp only [hk, ↓reduceDIte]
        have hlt : (eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val < r := (eT _).isLt
        exact (decide_eq_true hlt).symm
      · have hkf : f k = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceDIte]
        have hge : ¬(r + (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf⟩⟩).val < r) := by
          omega
        exact (decide_eq_false hge).symm
    rw [hf_eq]
    exact hrepr_perm σ f₀
  let lam : ℂ := B.repr z f₀
  let S_r : Finset (Fin (2 * r) → Bool) :=
    Finset.univ.filter (fun f ↦ (Finset.univ.filter (fun k ↦ f k = true)).card = r)
  have hz_eq : z = lam • ∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f := by
    have hsum := B.sum_repr z
    rw [← hsum, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S_r)]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hcard := (Finset.mem_filter.mp hf).2
      rw [hall_eq f hcard]
      simp [B, coordHodgeModuleBasis, lam]
    · intro f _ hf
      have hne : (Finset.univ.filter (fun k ↦ f k = true)).card ≠ r := by
        simpa [S_r] using hf
      rw [hrepr_out f hne, zero_smul]
  -- Evaluate at `s0` (all 0), `s1` (slot 0 is 1), and `s2` (slots 0, 1 are 1):
  let s0 : Fin (2 * r) → Fin 2 := fun _ ↦ 0
  let s1 : Fin (2 * r) → Fin 2 := fun k ↦ if k.val = 0 then 1 else 0
  let s2 : Fin (2 * r) → Fin 2 := fun k ↦ if k.val = 0 ∨ k.val = 1 then 1 else 0
  have hS0 : (∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f s0) = (S_r.card : ℂ) := by
    have h1 : ∀ f ∈ S_r, coordHodgeBasis τ (2 * r) f s0 = 1 := fun f _ ↦ by
      simp [coordHodgeBasis, s0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS_ne : S_r.card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_card⟩⟩
  have hlam_zero : lam = 0 := by
    by_contra hlam_ne
    have hc0_eq : (c s0 : ℂ) = lam * (S_r.card : ℂ) := by
      have h := congrFun hz_eq s0
      dsimp only [z, Pi.smul_apply, smul_eq_mul] at h
      rw [coordComplexEquiv_complexificationMap, Finset.sum_apply, hS0] at h
      exact h
    have hc0_ne : c s0 ≠ 0 := fun h0 ↦ by
      rw [h0, Rat.cast_zero] at hc0_eq
      exact hlam_ne ((mul_eq_zero.mp hc0_eq.symm).resolve_right (Nat.cast_ne_zero.mpr hS_ne))
    -- Step 1: Evaluate at `s1` to get `τ + conj τ ∈ ℚ`!
    let k0 : Fin (2 * r) := ⟨0, by omega⟩
    let k1 : Fin (2 * r) := ⟨1, by omega⟩
    have hS1_split : (∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f s1) =
        ((S_r.filter (fun f ↦ f k0 = true)).card : ℂ) * τ +
        ((S_r.filter (fun f ↦ f k0 = false)).card : ℂ) * starRingEnd ℂ τ := by
      have hterm : ∀ f ∈ S_r, coordHodgeBasis τ (2 * r) f s1 =
          if f k0 = true then τ else starRingEnd ℂ τ := fun f _ ↦ by
        dsimp only [coordHodgeBasis]
        rw [Finset.prod_eq_single k0]
        · simp [s1, k0]
        · intro k _ hkk0
          have hk0 : k.val ≠ 0 := fun h ↦ hkk0 (Fin.ext h)
          simp [s1, hk0]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_filter_add_sum_filter_not S_r (fun f ↦ f k0 = true)]
      congr 1
      · have h1 : (∑ f ∈ S_r.filter (fun f ↦ f k0 = true),
            if f k0 = true then τ else starRingEnd ℂ τ) =
            ∑ _f ∈ S_r.filter (fun f ↦ f k0 = true), τ :=
          Finset.sum_congr rfl fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      · have hf_eq : S_r.filter (fun f ↦ ¬(f k0 = true)) = S_r.filter (fun f ↦ f k0 = false) := by
          ext f; simp
        rw [hf_eq]
        have h2 : (∑ f ∈ S_r.filter (fun f ↦ f k0 = false),
            if f k0 = true then τ else starRingEnd ℂ τ) =
            ∑ _f ∈ S_r.filter (fun f ↦ f k0 = false), starRingEnd ℂ τ :=
          Finset.sum_congr rfl fun f hf ↦ by
            have : f k0 = false := (Finset.mem_filter.mp hf).2
            simp [this]
        rw [h2, Finset.sum_const, nsmul_eq_mul]
    have hcard_k0 : (S_r.filter (fun f ↦ f k0 = true)).card =
        (S_r.filter (fun f ↦ f k0 = false)).card := by
      refine Finset.card_bij (fun f _ ↦ fun k ↦ !(f k)) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨?_, by simp [hf.2]⟩
        have hpart := card_filter_not_bool f
        omega
      · intro f₁ _ f₂ _ h; ext k
        have hk := congrFun h k
        cases h1 : f₁ k <;> cases h2 : f₂ k <;>
          simp only [h1, h2, Bool.not_true, Bool.not_false] at hk ⊢
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
      · intro f hf
        simp only [Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨fun k ↦ !(f k), ⟨?_, by simp [hf.2]⟩, by ext k; simp⟩
        have hpart := card_filter_not_bool f
        dsimp only
        omega
    have hcard_half : 2 * (S_r.filter (fun f ↦ f k0 = true)).card = S_r.card := by
      have hpart := card_filter_add_card_filter_not S_r (fun f ↦ f k0 = true)
      have hf_eq : S_r.filter (fun f ↦ ¬(f k0 = true)) = S_r.filter (fun f ↦ f k0 = false) := by
        ext f; simp
      rw [hf_eq, ← hcard_k0] at hpart
      omega
    have hsum_τ : τ + starRingEnd ℂ τ = ((2 * c s1 / c s0 : ℚ) : ℂ) := by
      have hc1_eq : (c s1 : ℂ) = lam * (∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f s1) := by
        have h := congrFun hz_eq s1
        dsimp only [z, Pi.smul_apply, smul_eq_mul] at h
        rw [coordComplexEquiv_complexificationMap, Finset.sum_apply] at h
        exact h
      rw [hS1_split, ← hcard_k0, ← mul_add] at hc1_eq
      have h2c : (2 : ℂ) * ((S_r.filter (fun f ↦ f k0 = true)).card : ℂ) = (S_r.card : ℂ) := by
        exact_mod_cast hcard_half
      have hmul2 : (2 : ℂ) * (c s1 : ℂ) = (c s0 : ℂ) * (τ + starRingEnd ℂ τ) := by
        rw [hc1_eq, hc0_eq, ← h2c]; ring
      have hc0C : (c s0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc0_ne
      push_cast
      rw [eq_div_iff hc0C]
      linear_combination hmul2.symm
    -- Step 2: Evaluate at `s2` (`k0 = 0, k1 = 1`) to get `τ * conj τ ∈ ℚ`!
    let S_TT := S_r.filter (fun f ↦ f k0 = true ∧ f k1 = true)
    let S_FF := S_r.filter (fun f ↦ f k0 = false ∧ f k1 = false)
    let S_TF := S_r.filter (fun f ↦ f k0 = true ∧ f k1 = false)
    let S_FT := S_r.filter (fun f ↦ f k0 = false ∧ f k1 = true)
    have hcard_TT_FF : S_TT.card = S_FF.card := by
      refine Finset.card_bij (fun f _ ↦ fun k ↦ !(f k)) ?_ ?_ ?_
      · intro f hf
        simp only [S_TT, S_FF, Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨?_, by simp [hf.2.1], by simp [hf.2.2]⟩
        have hpart := card_filter_not_bool f
        omega
      · intro f₁ _ f₂ _ h; ext k
        have hk := congrFun h k
        cases h1 : f₁ k <;> cases h2 : f₂ k <;>
          simp only [h1, h2, Bool.not_true, Bool.not_false] at hk ⊢
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
      · intro f hf
        simp only [S_TT, S_FF, Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨fun k ↦ !(f k), ⟨?_, by simp [hf.2.1], by simp [hf.2.2]⟩, by ext k; simp⟩
        have hpart := card_filter_not_bool f
        dsimp only
        omega
    have hcard_TF_FT : S_TF.card = S_FT.card := by
      refine Finset.card_bij (fun f _ ↦ f ∘ Equiv.swap k0 k1) ?_ ?_ ?_
      · intro f hf
        simp only [S_TF, S_FT, Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨?_, by simp [Function.comp_apply, hf.2.2], by simp [Function.comp_apply, hf.2.1]⟩
        have hbij :
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ f (Equiv.swap k0 k1 k) = true)).card =
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card := by
          refine Finset.card_bij (fun k _ ↦ Equiv.swap k0 k1 k)
            (fun k hk ↦ by simpa using hk)
            (fun a _ b _ h ↦ (Equiv.swap k0 k1).injective h)
            (fun k hk ↦ ⟨Equiv.swap k0 k1 k, by simpa using hk, by simp⟩)
        exact hbij.trans hf.1
      · intro f₁ _ f₂ _ h; ext k
        have := congrFun h (Equiv.swap k0 k1 k)
        simpa [Function.comp_apply] using this
      · intro f hf
        simp only [S_TF, S_FT, Finset.mem_filter, S_r, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨f ∘ Equiv.swap k0 k1, ⟨?_, by simp [Function.comp_apply, hf.2.2],
          by simp [Function.comp_apply, hf.2.1]⟩, by ext k; simp [Function.comp_apply]⟩
        have hbij :
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ f (Equiv.swap k0 k1 k) = true)).card =
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card := by
          refine Finset.card_bij (fun k _ ↦ Equiv.swap k0 k1 k)
            (fun k hk ↦ by simpa using hk)
            (fun a _ b _ h ↦ (Equiv.swap k0 k1).injective h)
            (fun k hk ↦ ⟨Equiv.swap k0 k1 k, by simpa using hk, by simp⟩)
        exact hbij.trans hf.1
    -- Strict inequality `S_TT.card < S_TF.card` via double counting:
    -- `r * S_TT.card = (r - 1) * S_TF.card` and `S_TF.card ≥ 1`!
    have hTF_pos : 0 < S_TF.card := by
      refine Finset.card_pos.mpr ⟨fun k ↦ if k = k0 then true else
        if k = k1 then false else decide (k.val < r + 1), ?_⟩
      simp only [S_TF, Finset.mem_filter, S_r, Finset.mem_univ, true_and]
      have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
      refine ⟨?_, by simp, by simp [hk01.symm]⟩
      let g : Fin (2 * r) → Bool := fun k ↦
        if k = k0 then true else if k = k1 then false else decide (k.val < r + 1)
      have hfilt : Finset.univ.filter (fun k : Fin (2 * r) ↦ g k = true) =
          insert k0 (Finset.univ.filter (fun k : Fin (2 * r) ↦ 2 ≤ k.val ∧ k.val < r + 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, g]
        by_cases h0 : k = k0
        · simp [h0]
        · by_cases h1 : k = k1
          · subst h1
            have h1v : k1.val = 1 := rfl
            simp [h0, h1v]
          · have hge2 : 2 ≤ k.val := by
              have h0v : k.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
              have h1v : k.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
              omega
            simp [h0, h1, hge2]
      rw [hfilt, Finset.card_insert_of_notMem (by simp [k0])]
      have hcard2 : (Finset.univ.filter (fun k : Fin (2 * r) ↦ 2 ≤ k.val ∧ k.val < r + 1)).card =
          r - 1 := by
        let fEmb2 : Fin (r - 1) → Fin (2 * r) := fun i ↦ ⟨i.val + 2, by omega⟩
        have hfEmb2 : Function.Injective fEmb2 := fun a b h ↦
          Fin.ext (by have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h; omega)
        let emb2 : Fin (r - 1) ↪ Fin (2 * r) := ⟨fEmb2, hfEmb2⟩
        have hmap : Finset.univ.filter (fun k : Fin (2 * r) ↦ 2 ≤ k.val ∧ k.val < r + 1) =
            Finset.univ.map emb2 := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            emb2, Function.Embedding.coeFn_mk, fEmb2]
          exact ⟨fun ⟨h2, hr1⟩ ↦ ⟨⟨k.val - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨i, hi⟩ ↦ by rw [← hi]; dsimp; omega⟩
        rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard2]; omega
    have hdouble : r * S_TT.card = (r - 1) * S_TF.card := by
      -- Double count `(f, m)` with `f ∈ S_TT`, `f m = false` (`r * |S_TT|`)
      -- vs `(g, m)` with `g ∈ S_TF`, `m ≠ k0`, `g m = true` (`(r - 1) * |S_TF|`):
      let P1 := (S_TT ×ˢ Finset.univ).filter (fun p : (Fin (2 * r) → Bool) × Fin (2 * r) ↦
        p.1 p.2 = false)
      let P2 := (S_TF ×ˢ Finset.univ).filter (fun p : (Fin (2 * r) → Bool) × Fin (2 * r) ↦
        p.2 ≠ k0 ∧ p.1 p.2 = true)
      have hP1 : P1.card = r * S_TT.card := by
        conv_rhs => rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        have hfiber : P1.card = ∑ f ∈ S_TT, (Finset.univ.filter (fun k : Fin (2 * r) ↦
            f k = false)).card := by
          dsimp only [P1]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hfiber]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hfr : (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card = r :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hpart := card_filter_add_card_filter_not
          (Finset.univ : Finset (Fin (2 * r))) (fun k ↦ f k = true)
        rw [Finset.card_univ, Fintype.card_fin, hfr] at hpart
        have heq : Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = false) =
            Finset.univ.filter (fun k : Fin (2 * r) ↦ ¬(f k = true)) := by ext k; simp
        rw [heq]; omega
      have hP2 : P2.card = (r - 1) * S_TF.card := by
        conv_rhs => rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        have hfiber : P2.card = ∑ f ∈ S_TF, (Finset.univ.filter (fun k : Fin (2 * r) ↦
            k ≠ k0 ∧ f k = true)).card := by
          dsimp only [P2]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hfiber]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hfr : (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card = r :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfk0 : f k0 = true := (Finset.mem_filter.mp hf).2.1
        have herase : Finset.univ.filter (fun k : Fin (2 * r) ↦ k ≠ k0 ∧ f k = true) =
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).erase k0 := by
          ext k; simp [and_comm]
        have hmem0 : k0 ∈ Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk0⟩
        rw [herase, Finset.card_erase_of_mem hmem0, hfr]
      have hbijP : P1.card = P2.card := by
        refine Finset.card_bij (fun p _ ↦ (p.1 ∘ Equiv.swap k1 p.2, p.2)) ?_ ?_ ?_
        · rintro ⟨f, m⟩ hp
          simp only [P1, P2, S_TT, S_TF, Finset.mem_filter, Finset.mem_product, S_r,
            Finset.mem_univ, true_and, and_true] at hp ⊢
          have hm0 : m ≠ k0 := fun h ↦ by
            rw [h, hp.1.2.1] at hp; exact (by decide : (true : Bool) ≠ false) hp.2
          have hm1 : m ≠ k1 := fun h ↦ by
            rw [h, hp.1.2.2] at hp; exact (by decide : (true : Bool) ≠ false) hp.2
          have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
          refine ⟨⟨?_, ?_, ?_⟩, hm0, ?_⟩
          · have hbij : (Finset.univ.filter (fun k : Fin (2 * r) ↦
                f (Equiv.swap k1 m k) = true)).card =
                (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card :=
              Finset.card_bij (fun k _ ↦ Equiv.swap k1 m k) (fun _ hk ↦ by simpa using hk)
                (fun _ _ _ _ h ↦ (Equiv.swap k1 m).injective h)
                (fun k hk ↦ ⟨Equiv.swap k1 m k, by simpa using hk, by simp⟩)
            exact hbij.trans hp.1.1
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk01 hm0.symm, hp.1.2.1]
          · simp only [Function.comp_apply, Equiv.swap_apply_left, hp.2]
          · simp only [Function.comp_apply, Equiv.swap_apply_right, hp.1.2.2]
        · rintro ⟨f₁, m₁⟩ _ ⟨f₂, m₂⟩ _ h
          rcases Prod.mk.inj h with ⟨hf, rfl⟩
          congr 1; ext k
          have := congrFun hf (Equiv.swap k1 m₁ k)
          simpa [Function.comp_apply] using this
        · rintro ⟨g, m⟩ hg
          simp only [P1, P2, S_TT, S_TF, Finset.mem_filter, Finset.mem_product, S_r,
            Finset.mem_univ, true_and, and_true] at hg ⊢
          have hm1 : m ≠ k1 := fun h ↦ by rw [h, hg.1.2.2] at hg; exact Bool.false_ne_true hg.2.2
          have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
          refine ⟨(g ∘ Equiv.swap k1 m, m), ⟨⟨?_, ?_, ?_⟩, ?_⟩,
            Prod.ext (by ext k; simp [Function.comp_apply]) rfl⟩
          · have hbij : (Finset.univ.filter (fun k : Fin (2 * r) ↦
                g (Equiv.swap k1 m k) = true)).card =
                (Finset.univ.filter (fun k : Fin (2 * r) ↦ g k = true)).card :=
              Finset.card_bij (fun k _ ↦ Equiv.swap k1 m k) (fun _ hk ↦ by simpa using hk)
                (fun _ _ _ _ h ↦ (Equiv.swap k1 m).injective h)
                (fun k hk ↦ ⟨Equiv.swap k1 m k, by simpa using hk, by simp⟩)
            exact hbij.trans hg.1.1
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk01 hg.2.1.symm, hg.1.2.1]
          · simp only [Function.comp_apply, Equiv.swap_apply_left, hg.2.2]
          · simp only [Function.comp_apply, Equiv.swap_apply_right, hg.1.2.2]
      rw [← hP1, ← hP2, hbijP]
    have hcoeff_ne : ((S_TF.card : ℤ) - (S_TT.card : ℤ)) ≠ 0 := by
      have hlt : S_TT.card < S_TF.card := by
        have h1 : r * S_TT.card < r * S_TF.card := by
          rw [hdouble]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hTF_pos
        exact Nat.lt_of_mul_lt_mul_left h1
      omega
    have hS2_split : (∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f s2) =
        (S_TT.card : ℂ) * (τ + starRingEnd ℂ τ) ^ 2 +
        (2 * ((S_TF.card : ℂ) - (S_TT.card : ℂ))) * (τ * starRingEnd ℂ τ) := by
      have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
      have hterm : ∀ f ∈ S_r, coordHodgeBasis τ (2 * r) f s2 =
          (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ) := fun f _ ↦ by
        dsimp only [coordHodgeBasis]
        rw [← Finset.prod_subset (Finset.subset_univ ({k0, k1} : Finset (Fin (2 * r))))]
        · rw [Finset.prod_pair hk01]
          simp [s2, k0, k1]
        · intro k _ hk
          have hk0 : k.val ≠ 0 := fun h ↦ hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hk1 : k.val ≠ 1 := fun h ↦ hk (by
            rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Fin.ext h))
          simp [s2, hk0, hk1]
      rw [Finset.sum_congr rfl hterm]
      have hpart1 := (Finset.sum_filter_add_sum_filter_not S_r (fun f ↦ f k0 = true)
        (fun f ↦ (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ))).symm
      rw [hpart1]
      have hpartT := (Finset.sum_filter_add_sum_filter_not (S_r.filter (fun f ↦ f k0 = true))
        (fun f ↦ f k1 = true)
        (fun f ↦ (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ))).symm
      have hpartF := (Finset.sum_filter_add_sum_filter_not (S_r.filter (fun f ↦ ¬(f k0 = true)))
        (fun f ↦ f k1 = true)
        (fun f ↦ (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ))).symm
      rw [hpartT, hpartF]
      have hEq1 : (S_r.filter (fun f ↦ f k0 = true)).filter (fun f ↦ f k1 = true) = S_TT := by
        ext f; simp [S_TT, and_assoc]
      have hEq2 : (S_r.filter (fun f ↦ f k0 = true)).filter (fun f ↦ ¬(f k1 = true)) = S_TF := by
        ext f; simp [S_TF, and_assoc]
      have hEq3 : (S_r.filter (fun f ↦ ¬(f k0 = true))).filter (fun f ↦ f k1 = true) = S_FT := by
        ext f; simp [S_FT, and_assoc]
      have hEq4 : (S_r.filter (fun f ↦ ¬(f k0 = true))).filter (fun f ↦ ¬(f k1 = true)) = S_FF := by
        ext f; simp [S_FF, and_assoc]
      rw [hEq1, hEq2, hEq3, hEq4]
      have hsum1 : (∑ f ∈ S_TT, (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ)) = ∑ _f ∈ S_TT, τ * τ :=
        Finset.sum_congr rfl fun f hf ↦ by have h := (Finset.mem_filter.mp hf).2; simp [h.1, h.2]
      have hsum2 : (∑ f ∈ S_TF, (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ)) = ∑ _f ∈ S_TF, τ * starRingEnd ℂ τ :=
        Finset.sum_congr rfl fun f hf ↦ by have h := (Finset.mem_filter.mp hf).2; simp [h.1, h.2]
      have hsum3 : (∑ f ∈ S_FT, (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ)) = ∑ _f ∈ S_FT, starRingEnd ℂ τ * τ :=
        Finset.sum_congr rfl fun f hf ↦ by have h := (Finset.mem_filter.mp hf).2; simp [h.1, h.2]
      have hsum4 : (∑ f ∈ S_FF, (if f k0 = true then τ else starRingEnd ℂ τ) *
          (if f k1 = true then τ else starRingEnd ℂ τ)) =
          ∑ _f ∈ S_FF, starRingEnd ℂ τ * starRingEnd ℂ τ :=
        Finset.sum_congr rfl fun f hf ↦ by have h := (Finset.mem_filter.mp hf).2; simp [h.1, h.2]
      rw [hsum1, hsum2, hsum3, hsum4]
      simp only [Finset.sum_const, nsmul_eq_mul, ← hcard_TT_FF, ← hcard_TF_FT]
      ring
    -- Combine `hS2_split` with `hc2_eq` and `hsum_τ` to get `τ * conj τ ∈ ℚ`!
    have hc2_eq : (c s2 : ℂ) = lam * (∑ f ∈ S_r, coordHodgeBasis τ (2 * r) f s2) := by
      have h := congrFun hz_eq s2
      dsimp only [z, Pi.smul_apply, smul_eq_mul] at h
      rw [coordComplexEquiv_complexificationMap, Finset.sum_apply] at h
      exact h
    let sQ : ℚ := 2 * c s1 / c s0
    have hsum_τ' : τ + starRingEnd ℂ τ = (sQ : ℂ) := hsum_τ
    let dQ : ℚ := 2 * ((S_TF.card : ℚ) - (S_TT.card : ℚ))
    have hdQ_ne : dQ ≠ 0 := by
      dsimp only [dQ]
      have : ((S_TF.card : ℚ) - (S_TT.card : ℚ)) ≠ 0 := by
        exact_mod_cast hcoeff_ne
      exact mul_ne_zero (by norm_num) this
    let nQ : ℚ := ((S_r.card : ℚ) * (c s2 / c s0) - (S_TT.card : ℚ) * sQ ^ 2) / dQ
    have hprod_τ : τ * starRingEnd ℂ τ = (nQ : ℂ) := by
      have hc0C : (c s0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc0_ne
      have hSC : (S_r.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne
      have hdC : (dQ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hdQ_ne
      have hlam_eq : lam = (c s0 : ℂ) / (S_r.card : ℂ) := (eq_div_iff hSC).mpr hc0_eq.symm
      rw [hS2_split, hsum_τ', hlam_eq] at hc2_eq
      have hlin : (S_r.card : ℂ) * ((c s2 : ℂ) / (c s0 : ℂ)) =
          (S_TT.card : ℂ) * (sQ : ℂ) ^ 2 + (dQ : ℂ) * (τ * starRingEnd ℂ τ) := by
        have h1 : (S_r.card : ℂ) * (c s2 : ℂ) =
            (c s0 : ℂ) * ((S_TT.card : ℂ) * (sQ : ℂ) ^ 2 +
              (dQ : ℂ) * (τ * starRingEnd ℂ τ)) := by
          dsimp only [dQ]; push_cast
          have h2 := congrArg (fun w ↦ (S_r.card : ℂ) * w) hc2_eq
          rw [← mul_assoc, mul_div_cancel₀ _ hSC] at h2
          exact h2
        rw [mul_div_assoc', div_eq_iff hc0C]
        linear_combination h1
      dsimp only [nQ]; push_cast
      rw [eq_div_iff hdC]
      linear_combination hlin.symm
    -- Now `τ^2 - sQ * τ + nQ = 0`, contradicting `hnonCM`!
    have hquad : ((1 : ℚ) : ℂ) * τ ^ 2 + ((-sQ : ℚ) : ℂ) * τ + (nQ : ℂ) = 0 := by
      push_cast
      rw [← hsum_τ', ← hprod_τ]; ring
    exact one_ne_zero (hnonCM 1 (-sQ) nQ hquad).1
  rw [hlam_zero, zero_smul] at hz_eq
  ext s
  have h0 := congrFun hz_eq s
  dsimp only [z, Pi.zero_apply] at h0
  rw [coordComplexEquiv_complexificationMap] at h0
  exact Rat.cast_injective (α := ℂ) (by simpa using h0)

/-- `2r`-fold exterior product of `r` 2-fold coordinate tensors. -/
def coordPairProd (r : ℕ) (u : Fin r → CoordTensor 2) : CoordTensor (2 * r) :=
  fun s ↦ ∏ j : Fin r, u j (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩)

/-- `ℚ`-subspace of the `2r`-fold coordinate tensor spanned by all `S_{2r}`-permuted
pairwise `(1, 1)`-Hodge pairings (`coordPairingSpan τ hτ r`). -/
def coordPairingSpan (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ) :
    Submodule ℚ (CoordTensor (2 * r)) :=
  Submodule.span ℚ
    {c : CoordTensor (2 * r) |
      ∃ (σ : Equiv.Perm (Fin (2 * r))) (u : Fin r → CoordTensor 2),
        (∀ j : Fin r, u j ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses) ∧
        c = coordPermAct (2 * r) σ (coordPairProd r u)}

/-- Helper: `coordPairingSpan` is closed under every permutation `σ ∈ S_{2r}`. -/
private lemma coordPairingSpan_perm_mem (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ)
    (σ : Equiv.Perm (Fin (2 * r))) {c : CoordTensor (2 * r)}
    (hc : c ∈ coordPairingSpan τ hτ r) :
    coordPermAct (2 * r) σ c ∈ coordPairingSpan τ hτ r := by
  dsimp only [coordPairingSpan] at hc
  refine Submodule.span_induction
    (p := fun y _ ↦ coordPermAct (2 * r) σ y ∈ coordPairingSpan τ hτ r)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun q _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h1) hc
  rintro _ ⟨σ₀, u, hu, rfl⟩
  rw [← LinearMap.comp_apply, ← coordPermAct_mul]
  exact Submodule.subset_span ⟨σ * σ₀, u, hu, rfl⟩

/-- Helper: the canonical `ω = e₀ ⊗ e₁ - e₁ ⊗ e₀` in `CoordTensor 2` is always
in `(coordEvenPureHodgeStructure τ hτ 1).hodgeClasses`! -/
private def coordOmega2 : CoordTensor 2 :=
  fun s ↦ if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0

private lemma coordOmega2_mem_hodgeClasses (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) :
    coordOmega2 ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses := by
  have h1 : coordOmega2 = coordWedgeInsert (n := 0) (0 : Fin 2) (1 : Fin 2) (by decide)
      (fun _ ↦ 1) := by
    ext s; simp [coordOmega2, coordWedgeInsert]
  rw [h1]
  have h0 : (fun _ : Fin 0 → Fin 2 ↦ (1 : ℚ)) ∈
      (coordEvenPureHodgeStructure τ hτ 0).hodgeClasses := by
    change complexificationMap (CoordTensor 0) _ ∈ coordHodgePiece τ 0 0
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    refine Submodule.subset_span ⟨fun i ↦ Fin.elim0 i, by simp, ?_⟩
    ext s; rw [coordComplexEquiv_complexificationMap]; simp [coordHodgeBasis]
  exact (coordWedgeInsert_mem_hodgeClasses_iff τ hτ (r := 0) 0 1 (by decide) _).mpr h0

/-- In the CM case, `hodgeClasses ≤ coordPairingSpan` for all `r : ℕ`. -/
private lemma coordTensorEven_hodge_le_pairings_CM (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ)
    (hCM : ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) :
    (coordEvenPureHodgeStructure τ hτ r).hodgeClasses ≤ coordPairingSpan τ hτ r := by
  rcases hCM with ⟨a, b, c, hnz, hquad⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, Rat.cast_zero, zero_mul, zero_add] at hquad
    by_cases hb0 : b = 0
    · rw [hb0, Rat.cast_zero, zero_mul, zero_add] at hquad
      have hc0 : c = 0 := Rat.cast_injective (α := ℂ) (by simpa using hquad)
      tauto
    · have hτQ : τ = ((-c / b : ℚ) : ℂ) := by
        push_cast
        have hbC : (b : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hb0
        rw [eq_div_iff hbC]
        linear_combination hquad
      apply hτ
      rw [hτQ]; simp
  have hτ_sum : τ + starRingEnd ℂ τ = ((-b / a : ℚ) : ℂ) := by
    have hq_conj :
        (a : ℂ) * (starRingEnd ℂ τ) ^ 2 + (b : ℂ) * starRingEnd ℂ τ + (c : ℂ) = 0 := by
      have := congrArg (starRingEnd ℂ) hquad
      simpa using this
    have hdiff : ((a : ℂ) * (τ + starRingEnd ℂ τ) + (b : ℂ)) * (τ - starRingEnd ℂ τ) = 0 := by
      linear_combination hquad - hq_conj
    have hlin := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hτ)
    have haC : (a : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ha_ne
    push_cast; rw [eq_div_iff haC]; linear_combination hlin
  have hτ_prod : τ * starRingEnd ℂ τ = ((c / a : ℚ) : ℂ) := by
    have haC : (a : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ha_ne
    have h1 : (a : ℂ) * (τ * starRingEnd ℂ τ) = (c : ℂ) := by
      have h2 : (a : ℂ) * (τ + starRingEnd ℂ τ) = -(b : ℂ) := by
        rw [hτ_sum]; push_cast; rw [mul_div_cancel₀ _ haC]
      linear_combination -hquad + τ * h2
    push_cast; rw [eq_div_iff haC]; linear_combination h1
  push_cast at hτ_sum hτ_prod
  let η : CoordTensor 2 := fun s ↦
    if s 0 = 0 ∧ s 1 = 0 then 2
    else if s 0 = 1 ∧ s 1 = 1 then 2 * (c / a)
    else -b / a
  have hη_mem : η ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses := by
    change complexificationMap (CoordTensor 2) η ∈ coordHodgePiece τ 2 1
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    have heq : coordComplexEquiv 2 (complexificationMap _ η) =
        coordHodgeBasis τ 2 ![true, false] + coordHodgeBasis τ 2 ![false, true] := by
      ext s
      rw [coordComplexEquiv_complexificationMap]
      dsimp only [Pi.add_apply, coordHodgeBasis]
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
        rcases fin2_eq_zero_or_one (s 1) with h1 | h1
      · simp [η, h0, h1]; norm_num
      · have hL : (η s : ℂ) = -(b : ℂ) / (a : ℂ) := by simp [η, h0, h1]
        have hR : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
            starRingEnd ℂ τ) + (if s 0 = 0 then 1 else if ![false, true] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![false, true] 1 = true then τ else
            starRingEnd ℂ τ) = starRingEnd ℂ τ + τ := by simp [h0, h1]
        rw [hL, hR, ← hτ_sum]; ring
      · have hL : (η s : ℂ) = -(b : ℂ) / (a : ℂ) := by simp [η, h0, h1]
        have hR : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
            starRingEnd ℂ τ) + (if s 0 = 0 then 1 else if ![false, true] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![false, true] 1 = true then τ else
            starRingEnd ℂ τ) = τ + starRingEnd ℂ τ := by simp [h0, h1]
        rw [hL, hR, ← hτ_sum]
      · have hL : (η s : ℂ) = 2 * ((c : ℂ) / (a : ℂ)) := by simp [η, h0, h1]
        have hR : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
            starRingEnd ℂ τ) + (if s 0 = 0 then 1 else if ![false, true] 0 = true then τ else
            starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![false, true] 1 = true then τ else
            starRingEnd ℂ τ) = τ * starRingEnd ℂ τ + starRingEnd ℂ τ * τ := by simp [h0, h1]
        rw [hL, hR, ← hτ_prod]; ring
    rw [heq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.subset_span ⟨![true, false], by decide, rfl⟩
    · exact Submodule.subset_span ⟨![false, true], by decide, rfl⟩
  have hef_eq : coordHodgeBasis τ 2 ![true, false] =
      ((2 : ℂ)⁻¹) • coordComplexEquiv 2 (complexificationMap _ η) +
      (((2 : ℂ)⁻¹) * (starRingEnd ℂ τ - τ)) •
        coordComplexEquiv 2 (complexificationMap _ coordOmega2) := by
    ext s
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordComplexEquiv_complexificationMap, coordComplexEquiv_complexificationMap]
    dsimp only [coordHodgeBasis]
    rw [Fin.prod_univ_two]
    rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (s 1) with h1 | h1
    · simp [η, coordOmega2, h0, h1]
    · have hL : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
          starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
          starRingEnd ℂ τ) = starRingEnd ℂ τ := by simp [h0, h1]
      have hR1 : (η s : ℂ) = -(b : ℂ) / (a : ℂ) := by simp [η, h0, h1]
      have hR2 : (coordOmega2 s : ℂ) = 1 := by simp [coordOmega2, h0, h1]
      rw [hL, hR1, hR2, ← hτ_sum]; ring
    · have hL : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
          starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
          starRingEnd ℂ τ) = τ := by simp [h0, h1]
      have hR1 : (η s : ℂ) = -(b : ℂ) / (a : ℂ) := by simp [η, h0, h1]
      have hR2 : (coordOmega2 s : ℂ) = -1 := by simp [coordOmega2, h0, h1]
      rw [hL, hR1, hR2, ← hτ_sum]; ring
    · have hL : (if s 0 = 0 then (1 : ℂ) else if ![true, false] 0 = true then τ else
          starRingEnd ℂ τ) * (if s 1 = 0 then 1 else if ![true, false] 1 = true then τ else
          starRingEnd ℂ τ) = τ * starRingEnd ℂ τ := by simp [h0, h1]
      have hR1 : (η s : ℂ) = 2 * ((c : ℂ) / (a : ℂ)) := by simp [η, h0, h1]
      have hR2 : (coordOmega2 s : ℂ) = 0 := by simp [coordOmega2, h0, h1]
      rw [hL, hR1, hR2, ← hτ_prod]; ring
  have hbasis_mem : ∀ f : Fin (2 * r) → Bool,
      ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = (r : ℤ) →
      (coordComplexEquiv (2 * r)).symm (coordHodgeBasis τ (2 * r) f) ∈
        complexifySubmodule (coordPairingSpan τ hτ r) := by
    intro f hf
    have hfr : (Finset.univ.filter (fun k ↦ f k = true)).card = r := by omega
    let sT := Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)
    let sF := Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = false)
    have hcardT : Fintype.card sT = r := by rw [Fintype.card_coe]; exact hfr
    have hcardF : Fintype.card sF = r := by
      rw [Fintype.card_coe]
      have hpart := card_filter_not_bool f
      have heq : sF = Finset.univ.filter (fun k : Fin (2 * r) ↦ (!f k) = true) := by
        ext k; cases f k <;> simp [sF]
      rw [heq]; omega
    let eT : sT ≃ Fin r := Fintype.equivFinOfCardEq hcardT
    let eF : sF ≃ Fin r := Fintype.equivFinOfCardEq hcardF
    let toF : Fin (2 * r) → Fin (2 * r) := fun k ↦
      if hk : f k = true then
        ⟨2 * (eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val, by omega⟩
      else
        ⟨2 * (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Bool.eq_false_iff.mpr hk⟩⟩).val + 1, by omega⟩
    let invF : Fin (2 * r) → Fin (2 * r) := fun j ↦
      if hj : j.val % 2 = 0 then (eT.symm ⟨j.val / 2, by omega⟩).val
      else (eF.symm ⟨j.val / 2, by omega⟩).val
    let σ : Equiv.Perm (Fin (2 * r)) :=
      { toFun := toF
        invFun := invF
        left_inv := fun k ↦ by
          dsimp only [toF, invF]
          by_cases hk : f k = true
          · simp only [hk, ↓reduceDIte]
            have hev : (2 * (eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val) % 2 = 0 :=
              by omega
            simp only [hev, ↓reduceDIte]
            have hdiv :
                (⟨(2 * (eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).val) / 2,
                  by omega⟩ : Fin r) =
                eT ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ := by
              ext; dsimp; omega
            rw [hdiv, Equiv.symm_apply_apply]
          · have hkf : f k = false := Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceDIte]
            have hodd :
                ¬((2 * (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf⟩⟩).val + 1) % 2 = 0) :=
              by omega
            simp only [hodd, ↓reduceDIte]
            have hdiv :
                (⟨(2 * (eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf⟩⟩).val + 1) / 2,
                  by omega⟩ : Fin r) =
                eF ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf⟩⟩ := by
              ext; dsimp; omega
            rw [hdiv, Equiv.symm_apply_apply]
        right_inv := fun j ↦ by
          dsimp only [toF, invF]
          by_cases hj : j.val % 2 = 0
          · simp only [hj, ↓reduceDIte]
            have hk : f (eT.symm ⟨j.val / 2, by omega⟩).val = true :=
              (Finset.mem_filter.mp (eT.symm ⟨j.val / 2, by omega⟩).prop).2
            simp only [hk, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
            ext; dsimp; omega
          · simp only [hj, ↓reduceDIte]
            have hk : f (eF.symm ⟨j.val / 2, by omega⟩).val = false :=
              (Finset.mem_filter.mp (eF.symm ⟨j.val / 2, by omega⟩).prop).2
            simp only [hk, Bool.false_eq_true, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
            ext; dsimp; omega }
    let fAlt : Fin (2 * r) → Bool := fun j ↦ decide (j.val % 2 = 0)
    have hf_alt : f = fAlt ∘ σ := by
      ext k; dsimp only [Function.comp_apply, fAlt, σ, Equiv.coe_fn_mk, toF]
      by_cases hk : f k = true
      · simp only [hk, ↓reduceDIte]
        exact (decide_eq_true (by omega)).symm
      · have hkf : f k = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceDIte]
        exact (decide_eq_false (by omega)).symm
    let c0 : ℂ := (2 : ℂ)⁻¹
    let c1 : ℂ := (2 : ℂ)⁻¹ * (starRingEnd ℂ τ - τ)
    have hsum_alt : coordHodgeBasis τ (2 * r) fAlt =
        ∑ mask : Fin r → Bool,
          (∏ j : Fin r, if mask j then c0 else c1) •
            coordComplexEquiv (2 * r) (complexificationMap _
              (coordPairProd r (fun j ↦ if mask j then η else coordOmega2))) := by
      ext s
      rw [Finset.sum_apply]
      have hL : coordHodgeBasis τ (2 * r) fAlt s =
          ∏ j : Fin r, coordHodgeBasis τ 2 ![true, false]
            (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩) := by
        dsimp only [coordHodgeBasis]
        let e2r : Fin r × Fin 2 ≃ Fin (2 * r) :=
          { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
            invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
            left_inv := fun ⟨j, t⟩ ↦ by
              ext <;> dsimp
              · omega
              · have ht := t.isLt; omega
            right_inv := fun k ↦ by ext; dsimp; omega }
        rw [← Fintype.prod_equiv e2r _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
        dsimp only [e2r, Equiv.coe_fn_mk, fAlt]
        fin_cases t <;> simp
      rw [hL]
      have hpair_step : ∀ j : Fin r,
          coordHodgeBasis τ 2 ![true, false]
            (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩) =
          ∑ b : Bool, (if b then c0 else c1) *
            ((if b then η else coordOmega2)
              (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩) : ℂ) := fun j ↦ by
        rw [Fintype.sum_bool, hef_eq]
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0, c1]
        rw [coordComplexEquiv_complexificationMap, coordComplexEquiv_complexificationMap]
        simp
      simp_rw [hpair_step]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun mask _ ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [coordComplexEquiv_complexificationMap]
      dsimp only [coordPairProd]
      push_cast
      rw [← Finset.prod_mul_distrib]
    have hperm_eq : (coordComplexEquiv (2 * r)).symm (coordHodgeBasis τ (2 * r) f) =
        ∑ mask : Fin r → Bool,
          (∏ j : Fin r, if mask j then c0 else c1) •
            complexificationMap _ (coordPermAct (2 * r) σ.symm
              (coordPairProd r (fun j ↦ if mask j then η else coordOmega2))) := by
      apply (coordComplexEquiv (2 * r)).injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      ext s
      rw [Finset.sum_apply, hf_alt]
      have h1 : coordHodgeBasis τ (2 * r) (fAlt ∘ σ) s =
          coordHodgeBasis τ (2 * r) fAlt (s ∘ σ.symm) := by
        have := congrFun (coordHodgeBasis_perm τ (2 * r) fAlt σ.symm) s
        simpa using this.symm
      rw [h1, hsum_alt, Finset.sum_apply]
      refine Finset.sum_congr rfl fun mask _ ↦ ?_
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        coordComplexEquiv_complexificationMap, coordComplexEquiv_complexificationMap,
        coordPermAct_apply]
    rw [hperm_eq]
    refine Submodule.sum_mem _ fun mask _ ↦ Submodule.smul_mem _ _ ?_
    refine complexificationMap_mem_complexifySubmodule ?_
    refine Submodule.subset_span ⟨σ.symm, fun j ↦ if mask j then η else coordOmega2,
      fun j ↦ by
        dsimp only
        split_ifs
        · exact hη_mem
        · exact coordOmega2_mem_hodgeClasses τ hτ, rfl⟩
  intro x hx
  have hx_span : coordComplexEquiv (2 * r) (complexificationMap _ x) ∈
      Submodule.span ℂ {z : CoordTensorC (2 * r) |
        ∃ f : Fin (2 * r) → Bool,
          ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = (r : ℤ) ∧
          z = coordHodgeBasis τ (2 * r) f} := hx
  have hmemC : complexificationMap (CoordTensor (2 * r)) x ∈
      complexifySubmodule (coordPairingSpan τ hτ r) := by
    have heq : complexificationMap (CoordTensor (2 * r)) x =
        (coordComplexEquiv (2 * r)).symm
          (coordComplexEquiv (2 * r) (complexificationMap _ x)) :=
      ((coordComplexEquiv (2 * r)).symm_apply_apply _).symm
    rw [heq]
    refine Submodule.span_induction
      (p := fun w _ ↦ (coordComplexEquiv (2 * r)).symm w ∈
        complexifySubmodule (coordPairingSpan τ hτ r))
      ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
      (fun q _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h1) hx_span
    rintro _ ⟨f, hf, rfl⟩
    exact hbasis_mem f hf
  have hinj : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; exact (algebraMap ℚ ℂ).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ) hinj
  have hret := complexificationRetract_mem_of_mem_complexifySubmodule π hmemC
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ (1 : ℚ)
  have hval : complexificationRetract π (complexificationMap (CoordTensor (2 * r)) x) = x := by
    change (π 1) • x = x; rw [hπ1, one_smul]
  rwa [hval] at hret

/-- In the non-CM case, `hodgeClasses ≤ coordPairingSpan` for all `r : ℕ`. -/
private lemma coordTensorEven_hodge_le_pairings_nonCM (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (hnonCM : ∀ a b c : ℚ, (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0) :
    ∀ r : ℕ, (coordEvenPureHodgeStructure τ hτ r).hodgeClasses ≤ coordPairingSpan τ hτ r := by
  intro r
  induction r with
  | zero =>
    intro (c : CoordTensor 0) _
    have hc : c = (c (fun i ↦ Fin.elim0 i)) • coordPermAct 0 1 (coordPairProd 0 Fin.elim0) := by
      ext s
      have hs : s = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      rw [hs]; simp [coordPermAct, coordPairProd]
    rw [hc]
    exact Submodule.smul_mem (coordPairingSpan τ hτ 0) _
      (Submodule.subset_span ⟨1, Fin.elim0, fun j ↦ Fin.elim0 j, rfl⟩)
  | succ r ih =>
    intro (c : CoordTensor (2 * (r + 1))) hc
    have hsym_hdg : coordSymProj (2 * (r + 1)) c ∈
        (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgeClasses := by
      dsimp only [coordSymProj]
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
      change complexificationMap _ (coordPermAct _ σ c) ∈
        coordHodgePiece τ (2 * (r + 1)) ((r + 1 : ℕ) : ℤ)
      rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
      have h1 : coordComplexEquiv (2 * (r + 1))
          (complexificationMap _ (coordPermAct (2 * (r + 1)) σ c)) =
          fun s ↦ coordComplexEquiv (2 * (r + 1)) (complexificationMap _ c) (s ∘ σ) := by
        ext s; simp [coordPermAct_apply]
      rw [h1]
      have hc' : coordComplexEquiv (2 * (r + 1)) (complexificationMap _ c) ∈
          Submodule.span ℂ {w : CoordTensorC (2 * (r + 1)) |
            ∃ f : Fin (2 * (r + 1)) → Bool,
              ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = ((r + 1 : ℕ) : ℤ) ∧
              w = coordHodgeBasis τ (2 * (r + 1)) f} := hc
      refine Submodule.span_induction
        (p := fun w _ ↦ (fun s ↦ w (s ∘ σ)) ∈ Submodule.span ℂ {v : CoordTensorC (2 * (r + 1)) |
          ∃ f : Fin (2 * (r + 1)) → Bool,
            ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = ((r + 1 : ℕ) : ℤ) ∧
            v = coordHodgeBasis τ (2 * (r + 1)) f})
        ?_ (by change (0 : CoordTensorC (2 * (r + 1))) ∈ _; exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv)
        (fun q u _ hu ↦ Submodule.smul_mem _ q hu) hc'
      rintro _ ⟨f, hf, rfl⟩
      rw [coordHodgeBasis_perm]
      refine Submodule.subset_span ⟨f ∘ σ.symm, ?_, rfl⟩
      have hbij : (Finset.univ.filter (fun k : Fin (2 * (r + 1)) ↦ f (σ.symm k) = true)).card =
          (Finset.univ.filter (fun k : Fin (2 * (r + 1)) ↦ f k = true)).card :=
        Finset.card_bij (fun k _ ↦ σ.symm k) (fun _ hk ↦ by simpa using hk)
          (fun _ _ _ _ h ↦ σ.symm.injective h)
          (fun k hk ↦ ⟨σ k, by simpa using hk, by simp⟩)
      simpa [Function.comp_apply, hbij] using hf
    have hsym0 : coordSymProj (2 * (r + 1)) c = 0 :=
      coordSym_hodge_eq_zero_of_nonCM τ hτ hnonCM (r + 1) (by omega) _
        (coordSymProj_perm_inv (2 * (r + 1)) c) hsym_hdg
    have hker : c ∈ LinearMap.ker (coordSymProj (2 * r + 2)) := hsym0
    rw [ker_coordSymProj_eq_iSup_wedgeInsert (2 * r)] at hker
    let idx := {p : Fin (2 * r + 2) × Fin (2 * r + 2) // p.1 < p.2}
    let W : idx → HodgeSubstructure (coordEvenPureHodgeStructure τ hτ (r + 1)) :=
      fun p ↦ coordEvenWedgeInsertHodgeSubstructure τ hτ p.val.1 p.val.2 p.prop
    have hc_sup : c ∈ ⨆ p ∈ (Finset.univ : Finset idx), (W p).toSubmodule := by
      have hle : (⨆ (i : Fin (2 * r + 2)) (j : Fin (2 * r + 2)) (hij : i < j),
          LinearMap.range (coordWedgeInsert i j hij)) ≤
          ⨆ p ∈ (Finset.univ : Finset idx), (W p).toSubmodule :=
        iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦
          le_iSup_of_le ⟨(i, j), hij⟩ (le_iSup_of_le (Finset.mem_univ _) le_rfl)
      exact hle hker
    have hc_split := hodgeClasses_mem_finset_sup_of_polarized
      (coordEvenPolarizedHodgeStructure τ hτ (r + 1)) W Finset.univ hc hc_sup
    have hsub_le : (⨆ p ∈ (Finset.univ : Finset idx),
        ((W p).toSubmodule ⊓ (coordEvenPureHodgeStructure τ hτ (r + 1)).hodgeClasses)) ≤
        coordPairingSpan τ hτ (r + 1) := by
      refine iSup_le fun p ↦ iSup_le fun _ ↦ ?_
      rintro _ ⟨⟨y, rfl⟩, hy_hdg⟩
      have hy_r : y ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses :=
        (coordWedgeInsert_mem_hodgeClasses_iff τ hτ p.val.1 p.val.2 p.prop y).mp hy_hdg
      have hy_pair : y ∈ coordPairingSpan τ hτ r := ih hy_r
      dsimp only [coordPairingSpan] at hy_pair
      refine Submodule.span_induction
        (p := fun w _ ↦ coordWedgeInsert p.val.1 p.val.2 p.prop w ∈
          coordPairingSpan τ hτ (r + 1))
        ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun q _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h1) hy_pair
      rintro _ ⟨σ, u, hu, rfl⟩
      let i := p.val.1
      let j := p.val.2
      have hij : i < j := p.prop
      let eBack : Fin (2 * r + 2) ≃ Fin 2 ⊕ Fin (2 * r) := (insertTwoEquiv i j hij).symm
      let eFront : Fin 2 ⊕ Fin (2 * r) ≃ Fin (2 * r + 2) :=
        { toFun := fun v ↦ match v with
            | Sum.inl a => ⟨a.val, by omega⟩
            | Sum.inr k => ⟨(σ.symm k).val + 2, by omega⟩
          invFun := fun b ↦
            if hb : b.val < 2 then Sum.inl ⟨b.val, hb⟩
            else Sum.inr (σ ⟨b.val - 2, by omega⟩)
          left_inv := fun v ↦ by
            rcases v with a | k
            · have ha := a.isLt; simp [ha]
            · have hge : ¬((σ.symm k).val + 2 < 2) := by omega
              simp only [hge, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
          right_inv := fun b ↦ by
            by_cases hb : b.val < 2
            · simp [hb]
            · simp only [hb, ↓reduceDIte, Equiv.symm_apply_apply]; ext; dsimp; omega }
      let σ' : Equiv.Perm (Fin (2 * (r + 1))) := (eBack.trans eFront).symm
      let u' : Fin (r + 1) → CoordTensor 2 := Fin.cons coordOmega2 u
      have hu' : ∀ k : Fin (r + 1),
          u' k ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses :=
        Fin.cases (coordOmega2_mem_hodgeClasses τ hτ) hu
      have heq : coordWedgeInsert i j hij (coordPermAct (2 * r) σ (coordPairProd r u)) =
          coordPermAct (2 * (r + 1)) σ' (coordPairProd (r + 1) u') := by
        ext s
        dsimp only [coordWedgeInsert, LinearMap.coe_mk, AddHom.coe_mk, coordPermAct_apply,
          coordPairProd, u']
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hσ0 : σ' ⟨0, by omega⟩ = i := by
          change (insertTwoEquiv i j hij) (eFront.symm ⟨0, by omega⟩) = i
          simp [eFront, insertTwoEquiv]
        have hσ1 : σ' ⟨1, by omega⟩ = j := by
          change (insertTwoEquiv i j hij) (eFront.symm ⟨1, by omega⟩) = j
          simp [eFront, insertTwoEquiv]
        have hσk : ∀ (k : Fin r) (t : Fin 2),
            σ' ⟨2 * (k.val + 1) + t.val, by omega⟩ =
              insertTwoIdx i j hij (σ ⟨2 * k.val + t.val, by omega⟩) := by
          intro k t
          change (insertTwoEquiv i j hij)
            (eFront.symm ⟨2 * (k.val + 1) + t.val, by omega⟩) = _
          have hge : ¬(2 * (k.val + 1) + t.val < 2) := by omega
          simp only [eFront, Equiv.coe_fn_symm_mk, hge, ↓reduceDIte]
          have hsub : (⟨2 * (k.val + 1) + t.val - 2, by omega⟩ : Fin (2 * r)) =
              ⟨2 * k.val + t.val, by omega⟩ := by ext; dsimp; omega
          rw [hsub]; rfl
        have hpair_eq : (∏ k : Fin r, u k (fun t : Fin 2 ↦
            (s ∘ σ') ⟨2 * k.succ.val + t.val, by omega⟩)) =
            ∏ k : Fin r, u k (fun t : Fin 2 ↦
              ((s ∘ insertTwoIdx i j hij) ∘ σ) ⟨2 * k.val + t.val, by omega⟩) := by
          refine Finset.prod_congr rfl fun k _ ↦ congrArg (u k) ?_
          ext t; simp only [Function.comp_apply, Fin.val_succ, hσk k t]
        rw [hpair_eq]
        have hhead : coordOmega2 (fun t : Fin 2 ↦
            (s ∘ σ') ⟨2 * (0 : Fin (r + 1)).val + t.val, by omega⟩) =
            if s i = 0 ∧ s j = 1 then 1 else if s i = 1 ∧ s j = 0 then -1 else 0 := by
          dsimp only [coordOmega2, Function.comp_apply]
          simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_one, hσ0, hσ1]
        rw [hhead]
        split_ifs <;> ring
      rw [heq]
      exact Submodule.subset_span ⟨σ', u', hu', rfl⟩
    exact hsub_le hc_split

/-- Reverse inclusion: `coordPairingSpan τ hτ r ≤ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses`. -/
private lemma coordPairingSpan_le_hodge (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ) :
    coordPairingSpan τ hτ r ≤ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨σ, u, hu, rfl⟩
  have hprod_hdg : coordPairProd r u ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses := by
    change complexificationMap _ (coordPairProd r u) ∈ coordHodgePiece τ (2 * r) (r : ℤ)
    rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    have hu_decomp : ∀ j : Fin r, ∃ a b : ℂ,
        coordComplexEquiv 2 (complexificationMap _ (u j)) =
          a • coordHodgeBasis τ 2 ![true, false] + b • coordHodgeBasis τ 2 ![false, true] := by
      intro j
      have huj : coordComplexEquiv 2 (complexificationMap _ (u j)) ∈
          Submodule.span ℂ {w : CoordTensorC 2 |
            ∃ f : Fin 2 → Bool, ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = 1 ∧
              w = coordHodgeBasis τ 2 f} := hu j
      refine Submodule.span_induction
        (p := fun w _ ↦ ∃ a b : ℂ,
          w = a • coordHodgeBasis τ 2 ![true, false] + b • coordHodgeBasis τ 2 ![false, true])
        ?_ ⟨0, 0, by simp⟩
        (fun _ _ _ _ ⟨a₁, b₁, h1⟩ ⟨a₂, b₂, h2⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, by rw [h1, h2, add_smul, add_smul]; abel⟩)
        (fun c _ _ ⟨a, b, h1⟩ ↦ ⟨c * a, c * b, by rw [h1, smul_add, smul_smul, smul_smul]⟩) huj
      rintro _ ⟨f, hf, rfl⟩
      have h01 : f = ![true, false] ∨ f = ![false, true] := by
        cases h0 : f 0 <;> cases h1 : f 1
        · exfalso
          have hc : (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _; fin_cases k <;> simp [h0, h1]
          omega
        · exact Or.inr (by ext k; fin_cases k <;> simp [h0, h1])
        · exact Or.inl (by ext k; fin_cases k <;> simp [h0, h1])
        · exfalso
          have hc : (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card = 2 := by
            have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ f k = true) = Finset.univ := by
              ext k; fin_cases k <;> simp [h0, h1]
            rw [hfilt, Finset.card_univ, Fintype.card_fin]
          omega
      rcases h01 with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    choose a b hab using hu_decomp
    have hsum_eq : coordComplexEquiv (2 * r) (complexificationMap _ (coordPairProd r u)) =
        ∑ mask : Fin r → Bool,
          (∏ j : Fin r, if mask j then a j else b j) •
            coordHodgeBasis τ (2 * r) (fun k ↦
              if k.val % 2 = 0 then mask ⟨k.val / 2, by omega⟩
              else !(mask ⟨k.val / 2, by omega⟩)) := by
      ext s
      rw [coordComplexEquiv_complexificationMap, Finset.sum_apply]
      dsimp only [coordPairProd]
      push_cast
      have hstep : ∀ j : Fin r, (u j (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩) : ℂ) =
          ∑ m : Bool, (if m then a j else b j) *
            coordHodgeBasis τ 2 (if m then ![true, false] else ![false, true])
              (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩) := fun j ↦ by
        rw [Fintype.sum_bool]
        have h := congrFun (hab j) (fun t : Fin 2 ↦ s ⟨2 * j.val + t.val, by omega⟩)
        rw [coordComplexEquiv_complexificationMap] at h
        simpa using h
      simp_rw [hstep]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun mask _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      dsimp only [Pi.smul_apply, smul_eq_mul]
      congr 1
      dsimp only [coordHodgeBasis]
      let e2r : Fin r × Fin 2 ≃ Fin (2 * r) :=
        { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
          left_inv := fun ⟨j, t⟩ ↦ by
            ext <;> dsimp
            · omega
            · have := t.isLt; omega
          right_inv := fun k ↦ by ext; dsimp; omega }
      rw [← Fintype.prod_equiv e2r _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
      dsimp only [e2r, Equiv.coe_fn_mk]
      have hdiv : (⟨(2 * j.val + t.val) / 2, by omega⟩ : Fin r) = j := by
        ext; dsimp; have := t.isLt; omega
      fin_cases t <;> cases hmj : mask j <;> simp [hdiv, hmj]
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun mask _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨fun k ↦ if k.val % 2 = 0 then mask ⟨k.val / 2, by omega⟩
      else !(mask ⟨k.val / 2, by omega⟩), ?_, rfl⟩
    have hcard : (Finset.univ.filter (fun k : Fin (2 * r) ↦
        (if k.val % 2 = 0 then mask ⟨k.val / 2, by omega⟩
         else !(mask ⟨k.val / 2, by omega⟩)) = true)).card = r := by
      let g : Fin r → Fin (2 * r) := fun j ↦
        if mask j then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
      have hg_inj : Function.Injective g := by
        intro j₁ j₂ h
        have hv : (g j₁).val = (g j₂).val := congrArg Fin.val h
        dsimp only [g] at hv
        cases h1 : mask j₁ <;> cases h2 : mask j₂ <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hv <;>
          exact Fin.ext (by omega)
      have hfilt : Finset.univ.filter (fun k : Fin (2 * r) ↦
          (if k.val % 2 = 0 then mask ⟨k.val / 2, by omega⟩
           else !(mask ⟨k.val / 2, by omega⟩)) = true) =
          Finset.univ.map ⟨g, hg_inj⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hk
          refine ⟨⟨k.val / 2, by omega⟩, ?_⟩
          dsimp only [g]
          by_cases hev : k.val % 2 = 0
          · simp only [hev, ↓reduceIte] at hk; rw [hk]; ext; dsimp; omega
          · simp only [hev, ↓reduceIte] at hk
            have hmf : mask ⟨k.val / 2, by omega⟩ = false := by
              cases hm : mask ⟨k.val / 2, by omega⟩ <;> simp_all
            rw [hmf]; ext; dsimp; omega
        · rintro ⟨j, rfl⟩
          dsimp only [g]
          by_cases hmj : mask j = true
          · simp only [hmj, ↓reduceIte]
            have hev : (2 * j.val) % 2 = 0 := by omega
            simp [hev, hmj]
          · have hmf : mask j = false := Bool.eq_false_iff.mpr hmj
            simp only [hmf, Bool.false_eq_true, ↓reduceIte]
            have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin r) = j := by ext; dsimp; omega
            simp [hdiv, hmf]
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  change complexificationMap _ (coordPermAct (2 * r) σ (coordPairProd r u)) ∈
    coordHodgePiece τ (2 * r) (r : ℤ)
  rw [coordHodgePiece, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  have h1 : coordComplexEquiv (2 * r)
      (complexificationMap _ (coordPermAct (2 * r) σ (coordPairProd r u))) =
      fun s ↦ coordComplexEquiv (2 * r) (complexificationMap _ (coordPairProd r u)) (s ∘ σ) := by
    ext s
    rw [coordComplexEquiv_complexificationMap, coordComplexEquiv_complexificationMap,
      coordPermAct_apply]
  rw [h1]
  refine Submodule.span_induction
    (p := fun w _ ↦ (fun s ↦ w (s ∘ σ)) ∈ Submodule.span ℂ {v : CoordTensorC (2 * r) |
      ∃ f : Fin (2 * r) → Bool,
        ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = (r : ℤ) ∧
        v = coordHodgeBasis τ (2 * r) f})
    ?_ (by change (0 : CoordTensorC (2 * r)) ∈ _; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
    (fun q _ _ hu ↦ Submodule.smul_mem _ q hu) hprod_hdg
  rintro _ ⟨f, hf, rfl⟩
  rw [coordHodgeBasis_perm]
  refine Submodule.subset_span ⟨f ∘ σ.symm, ?_, rfl⟩
  have hbij : (Finset.univ.filter (fun k : Fin (2 * r) ↦ f (σ.symm k) = true)).card =
      (Finset.univ.filter (fun k : Fin (2 * r) ↦ f k = true)).card :=
    Finset.card_bij (fun k _ ↦ σ.symm k) (fun _ hk ↦ by simpa using hk)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun k hk ↦ ⟨σ k, by simpa using hk, by simp⟩)
  simpa [Function.comp_apply, hbij] using hf

/-- **COORDINATE TENSOR PAIRING THEOREM FOR ALL `r : ℕ`
(`coordTensorEven_hodge_eq_pairings`)**:
For every **CM OR NON-CM** `τ ∈ ℂ \ ℝ` and **EVERY `r : ℕ`**:
`(coordEvenPureHodgeStructure τ hτ r).hodgeClasses = coordPairingSpan τ hτ r`! -/
theorem coordTensorEven_hodge_eq_pairings (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ) (r : ℕ) :
    (coordEvenPureHodgeStructure τ hτ r).hodgeClasses = coordPairingSpan τ hτ r := by
  apply le_antisymm
  · by_cases hCM : ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
        (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0
    · exact coordTensorEven_hodge_le_pairings_CM τ hτ r hCM
    · push Not at hCM
      exact coordTensorEven_hodge_le_pairings_nonCM τ hτ
        (fun a b c hq ↦ by
          by_contra h
          have hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by tauto
          exact hCM a b c hnz hq) r
  · exact coordPairingSpan_le_hodge τ hτ r

end PureAlgebraAllTensorPowers

-- === SECTION 2: Inductive `E^n` Scheme, Adjacent Swaps & Iterated Künneth ===

section EllipticPowersGeometryAndSwaps

/-- Helper: If an equidimensional `Spec ℂ`-isomorphism `f : X^d ⟶ Y^d`, `g : Y^d ⟶ X^d`
(`f ≫ g = 𝟙 X`, `g ≫ f = 𝟙 Y`) preserves the top-degree trace (`traceTop (f^* β) = traceTop β`),
then `f_* (1) = 1`, `g_* (1) = 1`, and `f^* α = g_* α` all hold; hence `f^*` preserves
both `Alg^p` and the subspaces `N^c_sm` for every `c : ℕ` in all degrees `p : ℕ`! -/
theorem iso_pullback_preserves_alg_and_coniveau {X Y : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (g : Y ⟶ X) (hg : g ≫ toSpecX = toSpecY)
    (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 Y)
    (htr : ∀ β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d),
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecX)
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * d) β) =
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecY) β)
    (p : ℕ) (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p)) :
    (α ∈ canonicalAlgebraicClasses d toSpecY p →
      smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α ∈
        canonicalAlgebraicClasses d toSpecX p) ∧
    (∀ c : ℕ, α ∈ smoothConiveauSubspace c d p toSpecY →
      smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α ∈
        smoothConiveauSubspace c d p toSpecX) := by
  have hpb_fg : ∀ (k : ℕ) (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k),
      smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k
        (smoothProjective_pullback (d₁ := d) (d₂ := d) g hg k x) = x := fun k x ↦ by
    rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d) (d₃ := d) f hf g hg
      (by rw [Category.assoc, hg, hf]),
      smoothProjective_pullback_congr hfg _ (Category.id_comp _) k,
      smoothProjective_pullback_id]
  have hpb_gf : ∀ (k : ℕ) (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k),
      smoothProjective_pullback (d₁ := d) (d₂ := d) g hg k
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k y) = y := fun k y ↦ by
    rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d) (d₃ := d) g hg f hf
      (by rw [Category.assoc, hf, hg]),
      smoothProjective_pullback_congr hgf _ (Category.id_comp _) k,
      smoothProjective_pullback_id]
  have htr_g : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d),
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecY)
        (smoothProjective_pullback (d₁ := d) (d₂ := d) g hg (2 * d) γ) =
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecX) γ := fun γ ↦ by
    have h := htr (smoothProjective_pullback (d₁ := d) (d₂ := d) g hg (2 * d) γ)
    rw [hpb_fg (2 * d) γ] at h
    exact h.symm
  have hg_unit : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) g hg
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) := by
    apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d) (toSpecC := toSpecX)
      (k := 0) (Nat.zero_le _)
    ext γ
    rw [smoothProjective_gysinPushforward_pairing (d₁ := d) (d₂ := d) g hg
      (Nat.zero_le _) (Nat.zero_le _) rfl]
    dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    change smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecY)
        (cohomCast (Nat.zero_add (2 * d))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * d)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
            (smoothProjective_pullback (d₁ := d) (d₂ := d) g hg (2 * d) γ))) =
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecX)
        (cohomCast (Nat.zero_add (2 * d))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 (2 * d)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) γ))
    rw [rationalSingularCupProduct_one_left, rationalSingularCupProduct_one_left]
    exact htr_g γ
  by_cases hp : p ≤ d
  · have hpb_eq_push : smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α =
        smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) g hg
          (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl α := by
      have hproj := smoothProjective_gysinPushforward_projection_evenLeft
        (d₁ := d) (d₂ := d) (m := 2 * p) (k₁ := 0) (k₂ := 0) g hg
        ⟨0, rfl⟩ ⟨0, rfl⟩ (by omega : 2 * p + 0 ≤ 2 * d) (by omega : 2 * p + 0 ≤ 2 * d) rfl
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
      rw [rationalSingularCupProduct_one_right, hg_unit,
        rationalSingularCupProduct_one_right, hpb_gf (2 * p) α] at hproj
      exact hproj.symm
    rw [hpb_eq_push]
    refine ⟨fun hAlg ↦ ?_, fun c hCon ↦ ?_⟩
    · have haux : ∀ {b : ℕ} (hb : b = p) (h1 : 2 * p ≤ 2 * d) (h2 : 2 * b ≤ 2 * d)
          (hd : 2 * d - 2 * p = 2 * d - 2 * b),
          smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) g hg h1 h2 hd α ∈
            canonicalAlgebraicClasses d toSpecX b →
          smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) g hg h1 (by omega) rfl α ∈
            canonicalAlgebraicClasses d toSpecX p := by rintro _ rfl _ _ _ h; exact h
      exact haux (by omega : p + (d - d) = p) (by omega) (by omega) (by omega)
        (smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
          (d_Y := d) (d_X := d) (q := p) g hg le_rfl hp hAlg)
    · exact smoothConiveauSubspace_pushforward_le (c := c) (d := d) (p := p) hp g hg hCon
  · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d) (toSpecC := toSpecX)
      (m := 2 * p) (by omega)
    rw [hsub.elim (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf (2 * p) α) 0]
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩

/-- Associativity isomorphism `(A × B) × C ⟶ A × (B × C)`. -/
def fiberProdAssoc {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecB) toSpecC ⟶
      fiberProdSpecComplex toSpecA (fiberProdToSpecC toSpecB toSpecC) :=
  pullback.lift
    (fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdFst toSpecA toSpecB)
    (pullback.lift
      (fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdSnd toSpecA toSpecB)
      (fiberProdSnd (fiberProdToSpecC toSpecA toSpecB) toSpecC)
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm, fiberProdSnd_comm]))
    (by
      rw [Category.assoc, fiberProdFst_comm,
        show fiberProdToSpecC toSpecB toSpecC = fiberProdFst toSpecB toSpecC ≫ toSpecB from rfl,
        pullback.lift_fst_assoc, Category.assoc, fiberProdSnd_comm])

/-- Inverse associativity isomorphism `A × (B × C) ⟶ (A × B) × C`. -/
def fiberProdAssocInv {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecA (fiberProdToSpecC toSpecB toSpecC) ⟶
      fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecB) toSpecC :=
  pullback.lift
    (pullback.lift
      (fiberProdFst toSpecA (fiberProdToSpecC toSpecB toSpecC))
      (fiberProdSnd toSpecA (fiberProdToSpecC toSpecB toSpecC) ≫ fiberProdFst toSpecB toSpecC)
      (by rw [Category.assoc, fiberProdFst_comm, fiberProdFst_comm, fiberProdSnd_comm]))
    (fiberProdSnd toSpecA (fiberProdToSpecC toSpecB toSpecC) ≫ fiberProdSnd toSpecB toSpecC)
    (by
      rw [show fiberProdToSpecC toSpecA toSpecB = fiberProdFst toSpecA toSpecB ≫ toSpecA from rfl,
        pullback.lift_fst_assoc, fiberProdFst_comm, Category.assoc, fiberProdSnd_comm,
        fiberProdSnd_comm])

private lemma fiberProdAssoc_comm {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdAssoc toSpecA toSpecB toSpecC ≫
        fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC) =
      fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC := by
  dsimp only [fiberProdAssoc, fiberProdToSpecC, fiberProdFst]
  rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition]

private lemma fiberProdAssocInv_comm {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdAssocInv toSpecA toSpecB toSpecC ≫
        fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC =
      fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC) := by
  dsimp only [fiberProdAssocInv, fiberProdToSpecC, fiberProdFst]
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]

private lemma fiberProdAssoc_comp_inv {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdAssoc toSpecA toSpecB toSpecC ≫ fiberProdAssocInv toSpecA toSpecB toSpecC =
      𝟙 (fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecB) toSpecC) := by
  dsimp only [fiberProdAssoc, fiberProdAssocInv, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]

private lemma fiberProdAssocInv_comp {A B C : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u}) :
    fiberProdAssocInv toSpecA toSpecB toSpecC ≫ fiberProdAssoc toSpecA toSpecB toSpecC =
      𝟙 (fiberProdSpecComplex toSpecA (fiberProdToSpecC toSpecB toSpecC)) := by
  dsimp only [fiberProdAssoc, fiberProdAssocInv, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

private lemma fiberProdAssoc_pullback_tripleExt {A B C : Scheme.{u}} {dA dB dC : ℕ}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dA toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension dB toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension dC toSpecC] [IsProjectiveOverSpecC toSpecC]
    [SmoothOfRelativeDimension ((dA + dB) + dC)
      (fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC))]
    (kA kB kC : ℕ)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) kA)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) kB)
    (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) kC) :
    cohomCast (Nat.add_assoc kA kB kC).symm
      (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC)
        (toSpecY := fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC))
        (fiberProdAssoc toSpecA toSpecB toSpecC) (fiberProdAssoc_comm toSpecA toSpecB toSpecC)
        (kA + (kB + kC))
        (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
          (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC) kA (kB + kC)
          u (smoothProjective_externalProd (d₁ := dB) (d₂ := dC)
            (toSpecX := toSpecB) (toSpecY := toSpecC) kB kC v w))) =
      smoothProjective_externalProd (d₁ := dA + dB) (d₂ := dC)
        (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC) (kA + kB) kC
        (smoothProjective_externalProd (d₁ := dA) (d₂ := dB)
          (toSpecX := toSpecA) (toSpecY := toSpecB) kA kB u v) w := by
  let toSpecL := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC
  let toSpecR := fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC)
  let as := fiberProdAssoc toSpecA toSpecB toSpecC
  have has := fiberProdAssoc_comm toSpecA toSpecB toSpecC
  have hcast_pb2 : ∀ {X : Scheme.{u}} {dX a b : ℕ} (hab : a = b)
      {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension dX toSpecX]
      [IsProjectiveOverSpecC toSpecX]
      (h1 : SmoothOfRelativeDimension a toSpecR) (h2 : SmoothOfRelativeDimension b toSpecR)
      (g : fiberProdSpecComplex toSpecA (fiberProdToSpecC toSpecB toSpecC) ⟶ X)
      (hg : g ≫ toSpecX = toSpecR) (k : ℕ)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k),
      (letI := h1; smoothProjective_pullback (d₁ := a) (d₂ := dX) g hg k z) =
      (letI := h2; smoothProjective_pullback (d₁ := b) (d₂ := dX) g hg k z) := by
    rintro _ _ _ _ rfl _ _ _ h1 h2 _ _ _ _; rw [Subsingleton.elim h1 h2]
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_externalProd_apply, smoothProjective_externalProd_apply]
  rw [smoothProjective_pullback_cup (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC) as has kA
    (kB + kC)]
  rw [hcast_pb2 (Nat.add_assoc dA dB dC).symm inferInstance inferInstance _ _ kA u,
    hcast_pb2 (Nat.add_assoc dA dB dC).symm inferInstance inferInstance _ _ (kB + kC) _]
  rw [smoothProjective_pullback_cup (d₁ := (dA + dB) + dC) (d₂ := dB + dC)
    (fiberProdSnd toSpecA (fiberProdToSpecC toSpecB toSpecC))
    (fiberProdSnd_comm toSpecA (fiberProdToSpecC toSpecB toSpecC)) kB kC]
  rw [smoothProjective_pullback_cup (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC) as has kB kC]
  rw [smoothProjective_pullback_cup (d₁ := (dA + dB) + dC) (d₂ := dA + dB)
    (fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC)
    (fiberProdFst_comm (fiberProdToSpecC toSpecA toSpecB) toSpecC) kA kB]
  have h1 : as ≫ fiberProdFst toSpecA (fiberProdToSpecC toSpecB toSpecC) =
      fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdFst toSpecA toSpecB := by
    dsimp only [as, fiberProdAssoc, fiberProdFst]; exact pullback.lift_fst _ _ _
  have h2 : as ≫ fiberProdSnd toSpecA (fiberProdToSpecC toSpecB toSpecC) ≫
      fiberProdFst toSpecB toSpecC =
      fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdSnd toSpecA toSpecB := by
    dsimp only [as, fiberProdAssoc, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have h3 : as ≫ fiberProdSnd toSpecA (fiberProdToSpecC toSpecB toSpecC) ≫
      fiberProdSnd toSpecB toSpecC =
      fiberProdSnd (fiberProdToSpecC toSpecA toSpecB) toSpecC := by
    dsimp only [as, fiberProdAssoc, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC) (d₃ := dA)
      as has _ _ (by rw [Category.assoc, fiberProdFst_comm, has]),
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := dA + dB) (d₃ := dA)
      (fiberProdFst _ _) _ (fiberProdFst _ _) _ (by rw [Category.assoc, fiberProdFst_comm]),
    smoothProjective_pullback_congr h1 (by rw [Category.assoc, fiberProdFst_comm, has])
      (by rw [Category.assoc, fiberProdFst_comm]) kA,
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := dB + dC) (d₃ := dB)
      (fiberProdSnd _ _) _ (fiberProdFst _ _) _
      (by rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]),
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC) (d₃ := dB)
      as has _ _
      (by rw [Category.assoc, Category.assoc, fiberProdFst_comm, fiberProdSnd_comm, has]),
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := dA + dB) (d₃ := dB)
      (fiberProdFst _ _) _ (fiberProdSnd _ _) _
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]),
    smoothProjective_pullback_congr h2
      (by rw [Category.assoc, Category.assoc, fiberProdFst_comm, fiberProdSnd_comm, has])
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]) kB,
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := dB + dC) (d₃ := dC)
      (fiberProdSnd _ _) _ (fiberProdSnd _ _) _
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]),
    ← smoothProjective_pullback_comp (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC) (d₃ := dC)
      as has _ _
      (by rw [Category.assoc, Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm, has]),
    smoothProjective_pullback_congr h3
      (by rw [Category.assoc, Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm, has])
      (fiberProdSnd_comm _ _) kC]
  have hassoc := smoothProjective_cup_assoc (d := (dA + dB) + dC) (toSpecC := toSpecL)
    (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := dA)
      (fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdFst toSpecA toSpecB)
      (by rw [Category.assoc, fiberProdFst_comm]) kA u)
    (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := dB)
      (fiberProdFst (fiberProdToSpecC toSpecA toSpecB) toSpecC ≫ fiberProdSnd toSpecA toSpecB)
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]) kB v)
    (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := dC)
      (fiberProdSnd (fiberProdToSpecC toSpecA toSpecB) toSpecC)
      (fiberProdSnd_comm _ _) kC w)
  have hfin := congrArg (cohomCast (Nat.add_assoc kA kB kC).symm) hassoc.symm
  rw [cohomCast_comp] at hfin
  exact hfin

private lemma fiberProdAssoc_traceTop_pullback {A B C : Scheme.{u}} {dA dB dC : ℕ}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecB : B ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dA toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension dB toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension dC toSpecC] [IsProjectiveOverSpecC toSpecC]
    [SmoothOfRelativeDimension ((dA + dB) + dC)
      (fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC))]
    (β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC))))
      (2 * ((dA + dB) + dC))) :
    smoothProjective_canonicalTraceTop (d := (dA + dB) + dC)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC)
        (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC)
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC)
          (toSpecY := fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC))
          (fiberProdAssoc toSpecA toSpecB toSpecC) (fiberProdAssoc_comm toSpecA toSpecB toSpecC)
          (2 * ((dA + dB) + dC)) β) =
      smoothProjective_canonicalTraceTop (d := (dA + dB) + dC)
        (toSpecC := fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC)) β := by
  let toSpecL := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecB) toSpecC
  let toSpecR := fiberProdToSpecC toSpecA (fiberProdToSpecC toSpecB toSpecC)
  let k := 2 * ((dA + dB) + dC)
  let as := fiberProdAssoc toSpecA toSpecB toSpecC
  have has := fiberProdAssoc_comm toSpecA toSpecB toSpecC
  rw [kunneth_decomp_sum (d₁ := dA) (d₂ := dB + dC) toSpecA (fiberProdToSpecC toSpecB toSpecC) k β,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := dA) (d₂ := dB + dC)
    (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC) k).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul u vw =>
    by_cases ha : a.val = 2 * dA
    · have hvw_sum := kunneth_decomp_sum (d₁ := dB) (d₂ := dC) toSpecB toSpecC (k - a.val) vw
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply, hvw_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := dB) (d₂ := dC)
        (toSpecX := toSpecB) (toSpecY := toSpecC) (k - a.val)).symm vw b = s
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | tmul v w =>
        by_cases hb : b.val = 2 * dB
        · have haux : ∀ {mA mB mC : ℕ} (hA : mA = 2 * dA) (hB : mB = 2 * dB) (hC : mC = 2 * dC)
              (hs1 : mB + mC = k - mA) (hs2 : mA + (k - mA) = k)
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) mA)
              (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) mB)
              (w' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) mC),
              smoothProjective_canonicalTraceTop (d := (dA + dB) + dC) (toSpecC := toSpecL)
                (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC)
                  (toSpecX := toSpecL) (toSpecY := toSpecR) as has k
                  (cohomCast hs2 (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                    (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                    mA (k - mA) u' (cohomCast hs1 (smoothProjective_externalProd (d₁ := dB)
                      (d₂ := dC) (toSpecX := toSpecB) (toSpecY := toSpecC) mB mC v' w'))))) =
              smoothProjective_canonicalTraceTop (d := (dA + dB) + dC) (toSpecC := toSpecR)
                (cohomCast hs2 (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                  (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                  mA (k - mA) u' (cohomCast hs1 (smoothProjective_externalProd (d₁ := dB)
                    (d₂ := dC) (toSpecX := toSpecB) (toSpecY := toSpecC) mB mC v' w')))) := by
            rintro _ _ _ rfl rfl rfl hs1 hs2 u' v' w'
            have hclean : ∀ {s : ℕ} (h1 : 2 * dB + 2 * dC = s) (h2 : 2 * dA + s = k)
                (h3 : 2 * dA + (2 * dB + 2 * dC) = k)
                (z : RationalSingularCohomology
                  (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB toSpecC)))
                  (2 * dB + 2 * dC)),
                cohomCast h2 (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                  (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                  (2 * dA) s u' (cohomCast h1 z)) =
                cohomCast h3 (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                  (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                  (2 * dA) (2 * dB + 2 * dC) u' z) := by
              rintro _ rfl _ _ _; rfl
            rw [hclean hs1 hs2 (by dsimp only [k]; omega)]
            have hpb_cast : ∀ {m1 m2 : ℕ} (hm : m1 = m2)
                (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecR)) m1),
                smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC)
                  (toSpecX := toSpecL) (toSpecY := toSpecR) as has m2 (cohomCast hm z) =
                cohomCast hm (smoothProjective_pullback (d₁ := (dA + dB) + dC)
                  (d₂ := (dA + dB) + dC) (toSpecX := toSpecL) (toSpecY := toSpecR) as has m1 z) :=
              by rintro _ _ rfl _; rfl
            rw [hpb_cast (by dsimp only [k]; omega)]
            have htriple := fiberProdAssoc_pullback_tripleExt (dA := dA) (dB := dB) (dC := dC)
              toSpecA toSpecB toSpecC (2 * dA) (2 * dB) (2 * dC) u' v' w'
            have hpb_eq : cohomCast (by dsimp only [k]; omega : 2 * dA + (2 * dB + 2 * dC) = k)
                (smoothProjective_pullback (d₁ := (dA + dB) + dC) (d₂ := (dA + dB) + dC)
                  (toSpecX := toSpecL) (toSpecY := toSpecR) as has (2 * dA + (2 * dB + 2 * dC))
                  (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                    (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                    (2 * dA) (2 * dB + 2 * dC) u'
                    (smoothProjective_externalProd (d₁ := dB) (d₂ := dC)
                      (toSpecX := toSpecB) (toSpecY := toSpecC) (2 * dB) (2 * dC) v' w'))) =
                cohomCast (by dsimp only [k]; omega : (2 * dA + 2 * dB) + 2 * dC = k)
                  (smoothProjective_externalProd (d₁ := dA + dB) (d₂ := dC)
                    (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC)
                    (2 * dA + 2 * dB) (2 * dC)
                    (smoothProjective_externalProd (d₁ := dA) (d₂ := dB)
                      (toSpecX := toSpecA) (toSpecY := toSpecB) (2 * dA) (2 * dB) u' v') w') := by
              rw [← htriple, cohomCast_comp]
            rw [hpb_eq]
            have htrL : smoothProjective_canonicalTraceTop (d := (dA + dB) + dC)
                (toSpecC := toSpecL)
                (cohomCast (by dsimp only [k]; omega : (2 * dA + 2 * dB) + 2 * dC = k)
                  (smoothProjective_externalProd (d₁ := dA + dB) (d₂ := dC)
                    (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC)
                    (2 * dA + 2 * dB) (2 * dC)
                    (smoothProjective_externalProd (d₁ := dA) (d₂ := dB)
                      (toSpecX := toSpecA) (toSpecY := toSpecB) (2 * dA) (2 * dB) u' v') w')) =
                (smoothProjective_canonicalTraceTop (d := dA) (toSpecC := toSpecA) u' *
                 smoothProjective_canonicalTraceTop (d := dB) (toSpecC := toSpecB) v') *
                 smoothProjective_canonicalTraceTop (d := dC) (toSpecC := toSpecC) w' := by
              have h1 : ∀ {m : ℕ} (hm : 2 * dA + 2 * dB = m) (h2 : m + 2 * dC = k)
                  (z : RationalSingularCohomology
                    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecB)))
                    (2 * dA + 2 * dB)),
                  cohomCast (by dsimp only [k]; omega : (2 * dA + 2 * dB) + 2 * dC = k)
                    (smoothProjective_externalProd (d₁ := dA + dB) (d₂ := dC)
                      (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC)
                      (2 * dA + 2 * dB) (2 * dC) z w') =
                  cohomCast h2 (smoothProjective_externalProd (d₁ := dA + dB) (d₂ := dC)
                    (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC)
                    m (2 * dC) (cohomCast hm z) w') := by rintro _ rfl _ _; rfl
              rw [h1 (by omega : 2 * dA + 2 * dB = 2 * (dA + dB)) (by dsimp only [k]; omega)]
              have htr1 := smoothProjective_traceTop_prod_cup (d₁ := dA + dB) (d₂ := dC)
                (toSpecX := fiberProdToSpecC toSpecA toSpecB) (toSpecY := toSpecC)
                (cohomCast (by omega : 2 * dA + 2 * dB = 2 * (dA + dB))
                  (smoothProjective_externalProd (d₁ := dA) (d₂ := dB)
                    (toSpecX := toSpecA) (toSpecY := toSpecB) (2 * dA) (2 * dB) u' v')) w'
              have htr2 := smoothProjective_traceTop_prod_cup (d₁ := dA) (d₂ := dB)
                (toSpecX := toSpecA) (toSpecY := toSpecB) u' v'
              rw [smoothProjective_externalProd_apply, htr1,
                smoothProjective_externalProd_apply, htr2]
            have htrR : smoothProjective_canonicalTraceTop (d := (dA + dB) + dC)
                (toSpecC := toSpecR)
                (cohomCast (by dsimp only [k]; omega : 2 * dA + (2 * dB + 2 * dC) = k)
                  (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                    (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                    (2 * dA) (2 * dB + 2 * dC) u'
                    (smoothProjective_externalProd (d₁ := dB) (d₂ := dC)
                      (toSpecX := toSpecB) (toSpecY := toSpecC) (2 * dB) (2 * dC) v' w'))) =
                smoothProjective_canonicalTraceTop (d := dA) (toSpecC := toSpecA) u' *
                (smoothProjective_canonicalTraceTop (d := dB) (toSpecC := toSpecB) v' *
                 smoothProjective_canonicalTraceTop (d := dC) (toSpecC := toSpecC) w') := by
              have hcast_tr : ∀ {a b : ℕ} (hab : a = b)
                  (h1 : SmoothOfRelativeDimension a toSpecR)
                  (h2 : SmoothOfRelativeDimension b toSpecR)
                  (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecR)) (2 * a)),
                  @smoothProjective_canonicalTraceTop _ a toSpecR h1 _ z =
                  @smoothProjective_canonicalTraceTop _ b toSpecR h2 _
                    (cohomCast (by omega : 2 * a = 2 * b) z) := by
                rintro _ _ rfl h1 h2 _; rw [Subsingleton.elim h1 h2]; rfl
              rw [hcast_tr (Nat.add_assoc dA dB dC) inferInstance inferInstance, cohomCast_comp]
              have h1 : ∀ {m : ℕ} (hm : 2 * dB + 2 * dC = m)
                  (h2 : 2 * dA + m = 2 * (dA + (dB + dC)))
                  (z : RationalSingularCohomology
                    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB toSpecC)))
                    (2 * dB + 2 * dC)),
                  cohomCast (by omega : 2 * dA + (2 * dB + 2 * dC) = 2 * (dA + (dB + dC)))
                    (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                      (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                      (2 * dA) (2 * dB + 2 * dC) u' z) =
                  cohomCast h2 (smoothProjective_externalProd (d₁ := dA) (d₂ := dB + dC)
                    (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC)
                    (2 * dA) m u' (cohomCast hm z)) := by rintro _ rfl _ _; rfl
              rw [h1 (by omega : 2 * dB + 2 * dC = 2 * (dB + dC)) (by omega)]
              have htr1 := smoothProjective_traceTop_prod_cup (d₁ := dA) (d₂ := dB + dC)
                (toSpecX := toSpecA) (toSpecY := fiberProdToSpecC toSpecB toSpecC) u'
                (cohomCast (by omega : 2 * dB + 2 * dC = 2 * (dB + dC))
                  (smoothProjective_externalProd (d₁ := dB) (d₂ := dC)
                    (toSpecX := toSpecB) (toSpecY := toSpecC) (2 * dB) (2 * dC) v' w'))
              have htr2 := smoothProjective_traceTop_prod_cup (d₁ := dB) (d₂ := dC)
                (toSpecX := toSpecB) (toSpecY := toSpecC) v' w'
              rw [smoothProjective_externalProd_apply, htr1,
                smoothProjective_externalProd_apply, htr2]
            rw [htrL, htrR, mul_assoc]
          dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply]
          exact haux ha hb (by dsimp only [k]; omega) (by omega) (by omega) u v w
        · rcases lt_or_gt_of_ne hb with hlt | hgt
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dC)
              (toSpecC := toSpecC) (m := k - a.val - b.val) (by dsimp only [k]; omega)
            rw [hsub.elim w 0]
            simp only [TensorProduct.tmul_zero, map_zero]
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dB)
              (toSpecC := toSpecB) (m := b.val) hgt
            rw [hsub.elim v 0]
            simp only [TensorProduct.zero_tmul, map_zero]
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dB + dC)
          (toSpecC := fiberProdToSpecC toSpecB toSpecC) (m := k - a.val) (by dsimp only [k]; omega)
        rw [hsub.elim vw 0]
        simp only [TensorProduct.tmul_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dA)
          (toSpecC := toSpecA) (m := a.val) hgt
        rw [hsub.elim u 0]
        simp only [TensorProduct.zero_tmul, map_zero]

/-- Scheme involution swapping the last two factors `prodSwapLastTwo : (A × E) × E ⟶ (A × E) × E`. -/
def prodSwapLastTwo {A E : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecE : E ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecE) toSpecE ⟶
      fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecE) toSpecE :=
  pullback.lift
    (pullback.lift
      (fiberProdFst (fiberProdToSpecC toSpecA toSpecE) toSpecE ≫ fiberProdFst toSpecA toSpecE)
      (fiberProdSnd (fiberProdToSpecC toSpecA toSpecE) toSpecE)
      (by rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]))
    (fiberProdFst (fiberProdToSpecC toSpecA toSpecE) toSpecE ≫ fiberProdSnd toSpecA toSpecE)
    (by
      dsimp only [fiberProdToSpecC, fiberProdFst]
      rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition]
      rfl)

theorem prodSwapLastTwo_comm {A E : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecE : E ⟶ SpecComplex.{u}) :
    prodSwapLastTwo toSpecA toSpecE ≫
        fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE =
      fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE := by
  dsimp only [prodSwapLastTwo, fiberProdToSpecC, fiberProdFst]
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc]

private lemma prodSwapLastTwo_comp_self {A E : Scheme.{u}}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecE : E ⟶ SpecComplex.{u}) :
    prodSwapLastTwo toSpecA toSpecE ≫ prodSwapLastTwo toSpecA toSpecE =
      𝟙 (fiberProdSpecComplex (fiberProdToSpecC toSpecA toSpecE) toSpecE) := by
  dsimp only [prodSwapLastTwo, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]

private lemma prodSwapLastTwo_pullback_tripleExt {A E : Scheme.{u}} {dA : ℕ}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dA toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (kA k₁ k₂ : ℕ)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) kA)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₁)
    (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₂) :
    cohomCast (by omega : (kA + k₁) + k₂ = (kA + k₂) + k₁)
      (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)
        (prodSwapLastTwo toSpecA toSpecE) (prodSwapLastTwo_comm toSpecA toSpecE)
        ((kA + k₁) + k₂)
        (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
          (toSpecX := fiberProdToSpecC toSpecA toSpecE) (toSpecY := toSpecE) (kA + k₁) k₂
          (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
            (toSpecX := toSpecA) (toSpecY := toSpecE) kA k₁ u v) w)) =
      ((-1 : ℚ) ^ (k₁ * k₂)) •
        smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
          (toSpecX := fiberProdToSpecC toSpecA toSpecE) (toSpecY := toSpecE) (kA + k₂) k₁
          (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
            (toSpecX := toSpecA) (toSpecY := toSpecE) kA k₂ u w) v := by
  let toSpecAE := fiberProdToSpecC toSpecA toSpecE
  let toSpecAEE := fiberProdToSpecC toSpecAE toSpecE
  let sw := prodSwapLastTwo toSpecA toSpecE
  have hsw := prodSwapLastTwo_comm toSpecA toSpecE
  let pA := fiberProdFst toSpecAE toSpecE ≫ fiberProdFst toSpecA toSpecE
  let p₁ := fiberProdFst toSpecAE toSpecE ≫ fiberProdSnd toSpecA toSpecE
  let p₂ := fiberProdSnd toSpecAE toSpecE
  have hpA : pA ≫ toSpecA = toSpecAEE := by
    dsimp only [pA, toSpecAE, toSpecAEE]; rw [Category.assoc, fiberProdFst_comm]
  have hp₁ : p₁ ≫ toSpecE = toSpecAEE := by
    dsimp only [p₁, toSpecAE, toSpecAEE]; rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  have hp₂ : p₂ ≫ toSpecE = toSpecAEE := fiberProdSnd_comm toSpecAE toSpecE
  have hswA : sw ≫ pA = pA := by
    dsimp only [sw, prodSwapLastTwo, pA, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hsw1 : sw ≫ p₁ = p₂ := by
    dsimp only [sw, prodSwapLastTwo, p₁, p₂, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hsw2 : sw ≫ p₂ = p₁ := by
    dsimp only [sw, prodSwapLastTwo, p₁, p₂, fiberProdFst, fiberProdSnd]
    exact pullback.lift_snd _ _ _
  have hexp : ∀ (a b c : ℕ)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) a)
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) c),
      smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
        (toSpecX := toSpecAE) (toSpecY := toSpecE) (a + b) c
        (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
          (toSpecX := toSpecA) (toSpecY := toSpecE) a b x y) z =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecAEE)) (a + b) c
        (rationalSingularCupProduct _ a b
          (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := dA) pA hpA a x)
          (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := 1) p₁ hp₁ b y))
        (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := 1) p₂ hp₂ c z) := by
    intro a b c x y z
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
      smoothProjective_pullback_cup (d₁ := (dA + 1) + 1) (d₂ := dA + 1)
        (fiberProdFst toSpecAE toSpecE) (fiberProdFst_comm toSpecAE toSpecE) a b,
      ← smoothProjective_pullback_comp (d₁ := (dA + 1) + 1) (d₂ := dA + 1) (d₃ := dA)
        (fiberProdFst toSpecAE toSpecE) _ (fiberProdFst toSpecA toSpecE) _ hpA,
      ← smoothProjective_pullback_comp (d₁ := (dA + 1) + 1) (d₂ := dA + 1) (d₃ := 1)
        (fiberProdFst toSpecAE toSpecE) _ (fiberProdSnd toSpecA toSpecE) _ hp₁]
  rw [hexp kA k₁ k₂ u v w, hexp kA k₂ k₁ u w v]
  rw [smoothProjective_pullback_cup (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1) sw hsw (kA + k₁) k₂,
    smoothProjective_pullback_cup (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1) sw hsw kA k₁,
    ← smoothProjective_pullback_comp (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1) (d₃ := dA)
      sw hsw pA hpA (by rw [Category.assoc, hpA, hsw]),
    smoothProjective_pullback_congr hswA _ hpA kA,
    ← smoothProjective_pullback_comp (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1) (d₃ := 1)
      sw hsw p₁ hp₁ (by rw [Category.assoc, hp₁, hsw]),
    smoothProjective_pullback_congr hsw1 _ hp₂ k₁,
    ← smoothProjective_pullback_comp (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1) (d₃ := 1)
      sw hsw p₂ hp₂ (by rw [Category.assoc, hp₂, hsw]),
    smoothProjective_pullback_congr hsw2 _ hp₁ k₂]
  let yA := smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := dA) pA hpA kA u
  let y₁ := smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := 1) p₂ hp₂ k₁ v
  let y₂ := smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := 1) p₁ hp₁ k₂ w
  let cup := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecAEE))
  have hA1 := smoothProjective_cup_assoc (d := (dA + 1) + 1) (toSpecC := toSpecAEE) yA y₁ y₂
  have hC := smoothProjective_cup_comm (d := (dA + 1) + 1) (toSpecC := toSpecAEE) (p := k₂)
    (q := k₁) y₂ y₁
  have hA2 := smoothProjective_cup_assoc (d := (dA + 1) + 1) (toSpecC := toSpecAEE) yA y₂ y₁
  have h1 := congrArg (cohomCast (by omega : kA + (k₁ + k₂) = kA + (k₂ + k₁))) hA1
  rw [cohomCast_comp] at h1
  have hstep : cohomCast (by omega : kA + (k₁ + k₂) = kA + (k₂ + k₁))
      (cup kA (k₁ + k₂) yA (cup k₁ k₂ y₁ y₂)) =
      ((-1 : ℚ) ^ (k₁ * k₂)) • cup kA (k₂ + k₁) yA (cup k₂ k₁ y₂ y₁) := by
    have haux : ∀ {m : ℕ} (hm : k₁ + k₂ = m) (h1' : kA + (k₁ + k₂) = kA + m)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecAEE)) (k₁ + k₂)),
        cohomCast h1' (cup kA (k₁ + k₂) yA z) = cup kA m yA (cohomCast hm z) := by
      rintro _ rfl _ _; rfl
    rw [haux (by omega : k₁ + k₂ = k₂ + k₁) _]
    dsimp only [cup]
    rw [hC, mul_comm k₂ k₁, map_smul]
  have h2 := congrArg (cohomCast (by omega : kA + (k₂ + k₁) = (kA + k₂) + k₁)) (h1.trans hstep)
  rw [cohomCast_comp, map_smul] at h2
  refine h2.trans ?_
  congr 1
  have h3 := congrArg (cohomCast (by omega : kA + (k₂ + k₁) = (kA + k₂) + k₁)) hA2.symm
  rw [cohomCast_comp] at h3
  exact h3

private lemma prodSwapLastTwo_traceTop_pullback {A E : Scheme.{u}} {dA : ℕ}
    (toSpecA : A ⟶ SpecComplex.{u}) (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dA toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (β : RationalSingularCohomology
      (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)))
      (2 * ((dA + 1) + 1))) :
    smoothProjective_canonicalTraceTop (d := (dA + 1) + 1)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)
        (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1)
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE)
          (prodSwapLastTwo toSpecA toSpecE) (prodSwapLastTwo_comm toSpecA toSpecE)
          (2 * ((dA + 1) + 1)) β) =
      smoothProjective_canonicalTraceTop (d := (dA + 1) + 1)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecA toSpecE) toSpecE) β := by
  let toSpecAE := fiberProdToSpecC toSpecA toSpecE
  let toSpecAEE := fiberProdToSpecC toSpecAE toSpecE
  let sw := prodSwapLastTwo toSpecA toSpecE
  have hsw := prodSwapLastTwo_comm toSpecA toSpecE
  let k := 2 * ((dA + 1) + 1)
  rw [kunneth_decomp_sum (d₁ := dA + 1) (d₂ := 1) toSpecAE toSpecE k β,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := dA + 1) (d₂ := 1)
    (toSpecX := toSpecAE) (toSpecY := toSpecE) k).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul uv w =>
    by_cases ha : a.val = 2 * (dA + 1)
    · have huv_sum := kunneth_decomp_sum (d₁ := dA) (d₂ := 1) toSpecA toSpecE a.val uv
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply, huv_sum]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := dA) (d₂ := 1)
        (toSpecX := toSpecA) (toSpecY := toSpecE) a.val).symm uv b = s
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
      | tmul u v =>
        by_cases hb : b.val = 2 * dA
        · have haux : ∀ {mA m₁ m₂ : ℕ} (hA : mA = 2 * dA) (h1 : m₁ = 2) (h2 : m₂ = 2)
              (hs1 : mA + m₁ = 2 * (dA + 1)) (hs2 : 2 * (dA + 1) + m₂ = k)
              (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) mA)
              (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₁)
              (w' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₂),
              smoothProjective_canonicalTraceTop (d := (dA + 1) + 1) (toSpecC := toSpecAEE)
                (smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1)
                  (toSpecX := toSpecAEE) (toSpecY := toSpecAEE) sw hsw k
                  (cohomCast hs2 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                    (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * (dA + 1)) m₂
                    (cohomCast hs1 (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
                      (toSpecX := toSpecA) (toSpecY := toSpecE) mA m₁ u' v')) w'))) =
              smoothProjective_canonicalTraceTop (d := (dA + 1) + 1) (toSpecC := toSpecAEE)
                (cohomCast hs2 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                  (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * (dA + 1)) m₂
                  (cohomCast hs1 (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
                    (toSpecX := toSpecA) (toSpecY := toSpecE) mA m₁ u' v')) w')) := by
            rintro _ _ _ rfl rfl rfl hs1 hs2 u' v' w'
            have hclean : ∀ {s : ℕ} (h1 : 2 * dA + 2 = s) (h2 : s + 2 = k)
                (h3 : (2 * dA + 2) + 2 = k)
                (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecAE)) (2 * dA + 2)),
                cohomCast h2 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                  (toSpecX := toSpecAE) (toSpecY := toSpecE) s 2 (cohomCast h1 z) w') =
                cohomCast h3 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                  (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * dA + 2) 2 z w') := by
              rintro _ rfl _ _ _; rfl
            rw [hclean hs1 hs2 (by dsimp only [k]; omega)]
            have hpb_cast : ∀ {m1 m2 : ℕ} (hm : m1 = m2)
                (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecAEE)) m1),
                smoothProjective_pullback (d₁ := (dA + 1) + 1) (d₂ := (dA + 1) + 1)
                  (toSpecX := toSpecAEE) (toSpecY := toSpecAEE) sw hsw m2 (cohomCast hm z) =
                cohomCast hm (smoothProjective_pullback (d₁ := (dA + 1) + 1)
                  (d₂ := (dA + 1) + 1) (toSpecX := toSpecAEE) (toSpecY := toSpecAEE)
                  sw hsw m1 z) := by rintro _ _ rfl _; rfl
            rw [hpb_cast (by dsimp only [k]; omega)]
            have hsw3 := prodSwapLastTwo_pullback_tripleExt (dA := dA) toSpecA toSpecE (2 * dA) 2 2
              u' v' w'
            have hsign : ((-1 : ℚ) ^ (2 * 2)) = 1 := by norm_num
            rw [hsign, one_smul] at hsw3
            have hcast_id : ∀ z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecAEE))
                ((2 * dA + 2) + 2), cohomCast rfl z = z := fun _ ↦ rfl
            rw [hcast_id] at hsw3
            dsimp only [sw, hsw]
            rw [hsw3]
            have htr : ∀ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 2)
                (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 2),
                smoothProjective_canonicalTraceTop (d := (dA + 1) + 1) (toSpecC := toSpecAEE)
                  (cohomCast (by dsimp only [k]; omega : (2 * dA + 2) + 2 = k)
                    (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                      (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * dA + 2) 2
                      (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
                        (toSpecX := toSpecA) (toSpecY := toSpecE) (2 * dA) 2 u' x) y)) =
                smoothProjective_canonicalTraceTop (d := dA) (toSpecC := toSpecA) u' *
                smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) x *
                smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) y := by
              intro x y
              have hclean_y : ∀ {s : ℕ} (h1 : 2 * dA + 2 = s) (h2 : s + 2 = k)
                  (h3 : (2 * dA + 2) + 2 = k)
                  (z : RationalSingularCohomology
                    (TopCat.of (ComplexPoints toSpecAE)) (2 * dA + 2)),
                  cohomCast h2 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                    (toSpecX := toSpecAE) (toSpecY := toSpecE) s 2 (cohomCast h1 z) y) =
                  cohomCast h3 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                    (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * dA + 2) 2 z y) := by
                rintro _ rfl _ _ _; rfl
              rw [← hclean_y hs1 hs2 (by dsimp only [k]; omega)]
              have h1 := smoothProjective_traceTop_prod_cup (d₁ := dA + 1) (d₂ := 1)
                (toSpecX := toSpecAE) (toSpecY := toSpecE)
                (cohomCast hs1 (smoothProjective_externalProd (d₁ := dA) (d₂ := 1)
                  (toSpecX := toSpecA) (toSpecY := toSpecE) (2 * dA) 2 u' x)) y
              have h2 := smoothProjective_traceTop_prod_cup (d₁ := dA) (d₂ := 1)
                (toSpecX := toSpecA) (toSpecY := toSpecE) u' x
              rw [smoothProjective_externalProd_apply, h1, smoothProjective_externalProd_apply, h2]
            rw [htr w' v', htr v' w']; ring
          dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply]
          have hclean_a : ∀ {a' : ℕ} (ha' : a' = 2 * (dA + 1))
              (hs1 : b.val + (a' - b.val) = a') (hs2 : a' + (k - a') = k)
              (hs1' : b.val + (a' - b.val) = 2 * (dA + 1)) (hs2' : 2 * (dA + 1) + (k - a') = k)
              (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecAE))
                (b.val + (a' - b.val)))
              (w' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (k - a')),
              cohomCast hs2 (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                (toSpecX := toSpecAE) (toSpecY := toSpecE) a' (k - a') (cohomCast hs1 z) w') =
              cohomCast hs2' (smoothProjective_externalProd (d₁ := dA + 1) (d₂ := 1)
                (toSpecX := toSpecAE) (toSpecY := toSpecE) (2 * (dA + 1)) (k - a')
                (cohomCast hs1' z) w') := by rintro _ rfl _ _ _ _ _ _; rfl
          rw [hclean_a ha (by omega) (by omega) (by omega) (by omega)]
          exact haux hb (by omega) (by dsimp only [k]; omega) (by omega) (by dsimp only [k]; omega)
            u v w
        · rcases lt_or_gt_of_ne hb with hlt | hgt
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
              (toSpecC := toSpecE) (m := a.val - b.val) (by omega)
            rw [hsub.elim v 0, TensorProduct.tmul_zero, map_zero, map_zero, LinearMap.zero_apply,
              map_zero, map_zero, map_zero]
          · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dA)
              (toSpecC := toSpecA) (m := b.val) hgt
            rw [hsub.elim u 0, TensorProduct.zero_tmul, map_zero, map_zero, LinearMap.zero_apply,
              map_zero, map_zero, map_zero]
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
          (toSpecC := toSpecE) (m := k - a.val) (by dsimp only [k]; omega)
        rw [hsub.elim w 0, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := dA + 1)
          (toSpecC := toSpecAE) (m := a.val) hgt
        rw [hsub.elim uv 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- Helper: Pullback along the left product `f × 𝟙 Y` preserves the exterior product. -/
private lemma pullback_fiberProdMapLeft_externalProd {X Y : Scheme.{u}} {d₁ d₂ a b : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ X) (hf : f ≫ toSpecX = toSpecX)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) :
    let F := fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY)
    let hF := fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY)
    smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF (a + b)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a b u v) =
      smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) a b
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₁) f hf a u) v := by
  intro F hF
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF a b]
  congr 1
  · have hc1 : F ≫ fiberProdFst toSpecX toSpecY = fiberProdFst toSpecX toSpecY ≫ f := by
      dsimp only [F, fiberProdMap, fiberProdFst]; exact pullback.lift_fst _ _ _
    rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₁)
        F hF (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
        (by rw [Category.assoc, fiberProdFst_comm, hF]),
      ← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁) (d₃ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) f hf
        (by rw [Category.assoc, hf, fiberProdFst_comm]),
      smoothProjective_pullback_congr hc1 _ _ a]
  · have hc2 : F ≫ fiberProdSnd toSpecX toSpecY = fiberProdSnd toSpecX toSpecY := by
      dsimp only [F, fiberProdMap, fiberProdSnd]; rw [pullback.lift_snd, Category.comp_id]
    rw [← smoothProjective_pullback_comp (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) (d₃ := d₂)
        F hF (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
        (by rw [Category.assoc, fiberProdSnd_comm, hF]),
      smoothProjective_pullback_congr hc2 _ _ b]

private lemma fiberProdMapLeft_traceTop_pullback {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ X) (hf : f ≫ toSpecX = toSpecX)
    (htr : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁),
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
        (smoothProjective_pullback (d₁ := d₁) (d₂ := d₁) f hf (2 * d₁) γ) =
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) γ)
    (β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * (d₁ + d₂))) :
    let F := fiberProdMap f (𝟙 Y) hf (Category.id_comp toSpecY)
    let hF := fiberProdMap_comm f (𝟙 Y) hf (Category.id_comp toSpecY)
    smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF (2 * (d₁ + d₂)) β) =
      smoothProjective_canonicalTraceTop (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) β := by
  intro F hF
  let k := 2 * (d₁ + d₂)
  rw [kunneth_decomp_sum (d₁ := d₁) (d₂ := d₂) toSpecX toSpecY k β, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul u v =>
    by_cases ha : a.val = 2 * d₁
    · have haux : ∀ {m₁ m₂ : ℕ} (h1 : m₁ = 2 * d₁) (h2 : m₂ = 2 * d₂) (hs : m₁ + m₂ = k)
          (u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
          (v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₂),
          smoothProjective_canonicalTraceTop (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF k
              (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ u' v'))) =
          smoothProjective_canonicalTraceTop (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY)
            (cohomCast hs (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ m₂ u' v')) := by
        rintro _ _ rfl rfl hs u' v'
        have hpb_cast : ∀ {s1 s2 : ℕ} (h : s1 = s2)
            (z : RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) s1),
            smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF s2 (cohomCast h z) =
            cohomCast h (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁ + d₂) F hF s1 z) := by
          rintro _ _ rfl _; rfl
        rw [hpb_cast hs, pullback_fiberProdMapLeft_externalProd,
          smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
          smoothProjective_traceTop_prod_cup (d₁ := d₁) (d₂ := d₂) (toSpecX := toSpecX)
            (toSpecY := toSpecY),
          smoothProjective_traceTop_prod_cup (d₁ := d₁) (d₂ := d₂) (toSpecX := toSpecX)
            (toSpecY := toSpecY),
          htr u']
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply]
      exact haux ha (by dsimp only [k]; omega) (by omega) u v
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₂)
          (toSpecC := toSpecY) (m := k - a.val) (by dsimp only [k]; omega)
        rw [hsub.elim v 0, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := d₁)
          (toSpecC := toSpecX) (m := a.val) hgt
        rw [hsub.elim u 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- Inductive `n`-th power pair `(E^n, E^n → Spec ℂ)` (`0` new `structure`s):
`0 ↦ (Spec ℂ, 𝟙)`, `n + 1 ↦ (E^n × E, fiberProdToSpecC)`. -/
def ellipticPowPair {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) :
    ℕ → Σ X : Scheme.{u}, (X ⟶ SpecComplex.{u})
  | 0 => ⟨SpecComplex.{u}, 𝟙 SpecComplex.{u}⟩
  | n + 1 =>
    let prev := ellipticPowPair toSpecE n
    ⟨fiberProdSpecComplex prev.2 toSpecE, fiberProdToSpecC prev.2 toSpecE⟩

/-- The scheme `E^n` (`0` new `structure`s). -/
abbrev ellipticPowScheme {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) (n : ℕ) :
    Scheme.{u} := (ellipticPowPair toSpecE n).fst

/-- Structure morphism `E^n ⟶ Spec ℂ` (`0` new `structure`s). -/
abbrev ellipticPowToSpecC {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) (n : ℕ) :
    ellipticPowScheme toSpecE n ⟶ SpecComplex.{u} := (ellipticPowPair toSpecE n).snd

instance instSmoothEllipticPow {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] :
    ∀ n : ℕ, SmoothOfRelativeDimension n (ellipticPowToSpecC toSpecE n)
  | 0 => instSmoothZeroIdSpecComplex
  | n + 1 =>
    letI := instSmoothEllipticPow toSpecE n
    instSmoothOfRelativeDimension_fiberProd (d₁ := n) (d₂ := 1)

instance instProjectiveEllipticPow {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecE] :
    ∀ n : ℕ, IsProjectiveOverSpecC (ellipticPowToSpecC toSpecE n)
  | 0 => instIsProjectiveSpecComplex
  | n + 1 =>
    letI := instProjectiveEllipticPow toSpecE n
    inferInstanceAs
      (IsProjectiveOverSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE))

/-- Adjacent involution swapping the `i`-th and `(i + 1)`-th `E` factors on `E^{i + 2 + m}`
together with its `Spec ℂ`-compatibility pair. -/
def ellipticPowAdjSwapPair {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) (i : ℕ) :
    ∀ m : ℕ, { f : ellipticPowScheme toSpecE (i + 2 + m) ⟶
        ellipticPowScheme toSpecE (i + 2 + m) //
      f ≫ ellipticPowToSpecC toSpecE (i + 2 + m) = ellipticPowToSpecC toSpecE (i + 2 + m) }
  | 0 => ⟨prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE,
      prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE⟩
  | m + 1 =>
    let prev := ellipticPowAdjSwapPair toSpecE i m
    ⟨fiberProdMap prev.val (𝟙 E) prev.prop (Category.id_comp toSpecE),
     fiberProdMap_comm prev.val (𝟙 E) prev.prop (Category.id_comp toSpecE)⟩

/-- Adjacent involution `ellipticPowAdjSwap toSpecE i m` swapping the `i`-th and `(i + 1)`-th
`E` factors on `E^{i + 2 + m}`. -/
def ellipticPowAdjSwap {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) (i m : ℕ) :
    ellipticPowScheme toSpecE (i + 2 + m) ⟶ ellipticPowScheme toSpecE (i + 2 + m) :=
  (ellipticPowAdjSwapPair toSpecE i m).val

theorem ellipticPowAdjSwap_comm {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) (i m : ℕ) :
    ellipticPowAdjSwap toSpecE i m ≫ ellipticPowToSpecC toSpecE (i + 2 + m) =
      ellipticPowToSpecC toSpecE (i + 2 + m) :=
  (ellipticPowAdjSwapPair toSpecE i m).prop

private lemma ellipticPowAdjSwap_comp_self {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    (i : ℕ) :
    ∀ m : ℕ, ellipticPowAdjSwap toSpecE i m ≫ ellipticPowAdjSwap toSpecE i m =
      𝟙 (ellipticPowScheme toSpecE (i + 2 + m))
  | 0 => prodSwapLastTwo_comp_self (ellipticPowToSpecC toSpecE i) toSpecE
  | m + 1 => by
    change fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
        (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE) ≫
      fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
        (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE) = 𝟙 _
    dsimp only [fiberProdMap, fiberProdFst, fiberProdSnd]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        ellipticPowAdjSwap_comp_self toSpecE i m, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        Category.id_comp, Category.comp_id, Category.id_comp]

private lemma ellipticPowAdjSwap_traceTop {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] (i : ℕ) :
    ∀ m : ℕ, ∀ β : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * (i + 2 + m)),
      smoothProjective_canonicalTraceTop (d := i + 2 + m)
          (toSpecC := ellipticPowToSpecC toSpecE (i + 2 + m))
          (smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
            (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m)
            (2 * (i + 2 + m)) β) =
        smoothProjective_canonicalTraceTop (d := i + 2 + m)
          (toSpecC := ellipticPowToSpecC toSpecE (i + 2 + m)) β
  | 0, β => prodSwapLastTwo_traceTop_pullback (ellipticPowToSpecC toSpecE i) toSpecE β
  | m + 1, β =>
    fiberProdMapLeft_traceTop_pullback (d₁ := i + 2 + m) (d₂ := 1)
      (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE)
      (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m)
      (ellipticPowAdjSwap_traceTop toSpecE i m) β

theorem ellipticPowAdjSwap_preserves_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] (i m p : ℕ)
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * p)) :
    (α ∈ canonicalAlgebraicClasses (i + 2 + m) (ellipticPowToSpecC toSpecE (i + 2 + m)) p →
      smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) (2 * p) α ∈
        canonicalAlgebraicClasses (i + 2 + m) (ellipticPowToSpecC toSpecE (i + 2 + m)) p) ∧
    (∀ c : ℕ, α ∈ smoothConiveauSubspace c (i + 2 + m) p (ellipticPowToSpecC toSpecE (i + 2 + m)) →
      smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) (2 * p) α ∈
        smoothConiveauSubspace c (i + 2 + m) p (ellipticPowToSpecC toSpecE (i + 2 + m))) :=
  iso_pullback_preserves_alg_and_coniveau (d := i + 2 + m)
    (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m)
    (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m)
    (ellipticPowAdjSwap_comp_self toSpecE i m) (ellipticPowAdjSwap_comp_self toSpecE i m)
    (ellipticPowAdjSwap_traceTop toSpecE i m) p α

/-- Iterated Künneth tensor module (`ModuleCat ℚ`) for degree tuple `deg : Fin n → ℕ`. -/
def EllipticDegTensorMod {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecE] :
    (n : ℕ) → (Fin n → ℕ) → ModuleCat.{u} ℚ
  | 0, _ =>
    ModuleCat.of ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) 0)
  | n + 1, deg =>
    ModuleCat.of ℚ
      (↑(EllipticDegTensorMod toSpecE n (fun i ↦ deg i.castSucc)) ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (deg (Fin.last n)))

/-- Iterated Künneth tensor space for degree tuple `deg : Fin n → ℕ`. -/
abbrev EllipticDegTensor {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecE] (n : ℕ) (deg : Fin n → ℕ) : Type u :=
  ↑(EllipticDegTensorMod toSpecE n deg)

@[elab_as_elim]
private lemma ellipticDegTensor_inductionOn {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecE] {n : ℕ} {deg : Fin (n + 1) → ℕ}
    {motive : EllipticDegTensor toSpecE (n + 1) deg → Prop}
    (t : EllipticDegTensor toSpecE (n + 1) deg)
    (ht : ∀ (u : EllipticDegTensor toSpecE n (fun i ↦ deg i.castSucc))
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (deg (Fin.last n))),
      motive (u ⊗ₜ[ℚ] v))
    (ha : ∀ x y, motive x → motive y → motive (x + y)) : motive t :=
  TensorProduct.inductionOn t ht ha

/-- Iterated exterior product embedding for degree `deg : Fin n → ℕ`:
`ellipticKunnethMap : EllipticDegTensor n deg →ₗ[ℚ] H^{∑ deg}(E^n)`. -/
def ellipticKunnethMap {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n : ℕ) (deg : Fin n → ℕ),
      EllipticDegTensor toSpecE n deg →ₗ[ℚ]
        RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (∑ i, deg i)
  | 0, _ => LinearMap.id
  | n + 1, deg =>
    (cohomCastEquiv (Fin.sum_univ_castSucc deg).symm).toLinearMap.comp
      (TensorProduct.lift
        ((smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          (∑ i : Fin n, deg i.castSucc) (deg (Fin.last n))).comp
          (ellipticKunnethMap toSpecE n (fun i ↦ deg i.castSucc))))

private lemma ellipticKunnethMap_succ_tmul {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n : ℕ) (deg : Fin (n + 1) → ℕ)
    (t : EllipticDegTensor toSpecE n (fun i ↦ deg i.castSucc))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (deg (Fin.last n))) :
    ellipticKunnethMap toSpecE (n + 1) deg (t ⊗ₜ[ℚ] v) =
      cohomCast (Fin.sum_univ_castSucc deg).symm
        (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          (∑ i : Fin n, deg i.castSucc) (deg (Fin.last n))
          (ellipticKunnethMap toSpecE n (fun i ↦ deg i.castSucc) t) v) := by
  dsimp only [ellipticKunnethMap]
  erw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.comp_apply, cohomCastEquiv_apply]
  rfl

/-- Finite index set of `n`-tuples of degrees summing to `k`. -/
abbrev EllipticDegIdx (n k : ℕ) : Type :=
  {deg : Fin n → Fin (k + 1) // ∑ i : Fin n, (deg i).val = k}

/-- Inclusion of the `EllipticDegIdx n k` component into `H^k(E^n)`. -/
def ellipticKunnethIncl {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n k : ℕ) (idx : EllipticDegIdx n k) :
    EllipticDegTensor toSpecE n (fun i ↦ (idx.val i).val) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) k :=
  (cohomCastEquiv idx.prop).toLinearMap.comp
    (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i).val))

private lemma ellipticKunnethIncl_apply {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n k : ℕ) (idx : EllipticDegIdx n k)
    (t : EllipticDegTensor toSpecE n (fun i ↦ (idx.val i).val)) :
    ellipticKunnethIncl toSpecE n k idx t =
      cohomCast idx.prop (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i).val) t) := by
  dsimp only [ellipticKunnethIncl]
  exact cohomCastEquiv_apply idx.prop (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i).val) t)

private lemma ellipticPow_cohomCast_comp {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n : ℕ) {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (z : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE))) a) :
    cohomCast (T := TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) h2
      (cohomCast
        (T := TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE)))
        h1 z) =
    cohomCast
      (T := TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE)))
      (h1.trans h2) z := by
  subst h1 h2; rfl

private lemma ellipticKunnethIncl_succ_tmul {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n k : ℕ) (idx : EllipticDegIdx (n + 1) k)
    (u : EllipticDegTensor toSpecE n (fun i ↦ (idx.val i.castSucc).val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last n)).val) :
    ellipticKunnethIncl toSpecE (n + 1) k idx (u ⊗ₜ[ℚ] v) =
      cohomCast (by have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; exact h)
        (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          (∑ i : Fin n, (idx.val i.castSucc).val) (idx.val (Fin.last n)).val
          (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i.castSucc).val) u) v) := by
  refine (ellipticKunnethIncl_apply toSpecE (n + 1) k idx (u ⊗ₜ[ℚ] v)).trans ?_
  rw [ellipticKunnethMap_succ_tmul, ellipticPow_cohomCast_comp]

/-- Künneth projection from `H^k(E^n)` onto the `EllipticDegIdx n k` component. -/
def ellipticKunnethProj {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n k : ℕ) (idx : EllipticDegIdx n k),
      RationalSingularCohomology (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) k →ₗ[ℚ]
        EllipticDegTensor toSpecE n (fun i ↦ (idx.val i).val)
  | 0, _, idx => (cohomCastEquiv idx.prop.symm).toLinearMap
  | n + 1, k, idx =>
    let aVal : ℕ := ∑ i : Fin n, (idx.val i.castSucc).val
    let a : Fin (k + 1) :=
      ⟨aVal, by
        have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; omega⟩
    let idx' : EllipticDegIdx n a.val :=
      ⟨fun i ↦ ⟨(idx.val i.castSucc).val, by
        have hle : (idx.val i.castSucc).val ≤ aVal :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (idx.val j.castSucc).val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change (idx.val i.castSucc).val < aVal + 1
        omega⟩, rfl⟩
    let hlast : k - a.val = (idx.val (Fin.last n)).val := by
      have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; dsimp only [a, aVal]; omega
    (TensorProduct.map (ellipticKunnethProj toSpecE n a.val idx')
      (cohomCastEquiv hlast).toLinearMap).comp
      ((LinearMap.proj a).comp
        (smoothProjective_kunneth_equiv (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) k).symm.toLinearMap)

private lemma ellipticKunnethProj_comp_incl {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n k : ℕ) (idx₁ idx₂ : EllipticDegIdx n k)
      (t : EllipticDegTensor toSpecE n (fun i ↦ (idx₂.val i).val)),
      ellipticKunnethProj toSpecE n k idx₁ (ellipticKunnethIncl toSpecE n k idx₂ t) =
        if h : idx₂ = idx₁ then h ▸ t else 0
  | 0, k, idx₁, idx₂, t => by
    have heq : idx₂ = idx₁ := Subtype.ext (funext fun i ↦ Fin.elim0 i)
    subst heq
    simp only [↓reduceDIte]
    rw [ellipticKunnethIncl_apply]
    dsimp only [ellipticKunnethProj, ellipticKunnethMap, LinearMap.id_apply]
    refine (cohomCastEquiv_apply idx₂.prop.symm _).trans ?_
    rw [cohomCast_comp]; rfl
  | n + 1, k, idx₁, idx₂, t => by
    induction t using ellipticDegTensor_inductionOn with
    | ht u v =>
      let a₁Val : ℕ := ∑ i : Fin n, (idx₁.val i.castSucc).val
      let a₂Val : ℕ := ∑ i : Fin n, (idx₂.val i.castSucc).val
      let a₁ : Fin (k + 1) :=
        ⟨a₁Val, by
          have h := idx₁.prop; rw [Fin.sum_univ_castSucc] at h; omega⟩
      let a₂ : Fin (k + 1) :=
        ⟨a₂Val, by
          have h := idx₂.prop; rw [Fin.sum_univ_castSucc] at h; omega⟩
      let idx₁' : EllipticDegIdx n a₁.val :=
        ⟨fun i ↦ ⟨(idx₁.val i.castSucc).val, by
          have hle : (idx₁.val i.castSucc).val ≤ a₁Val :=
            Finset.single_le_sum (f := fun j : Fin n ↦ (idx₁.val j.castSucc).val)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          change (idx₁.val i.castSucc).val < a₁Val + 1
          omega⟩, rfl⟩
      let idx₂' : EllipticDegIdx n a₂.val :=
        ⟨fun i ↦ ⟨(idx₂.val i.castSucc).val, by
          have hle : (idx₂.val i.castSucc).val ≤ a₂Val :=
            Finset.single_le_sum (f := fun j : Fin n ↦ (idx₂.val j.castSucc).val)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          change (idx₂.val i.castSucc).val < a₂Val + 1
          omega⟩, rfl⟩
      have hlast₁ : k - a₁.val = (idx₁.val (Fin.last n)).val := by
        have h := idx₁.prop; rw [Fin.sum_univ_castSucc] at h; dsimp only [a₁, a₁Val]; omega
      have hlast₂ : k - a₂.val = (idx₂.val (Fin.last n)).val := by
        have h := idx₂.prop; rw [Fin.sum_univ_castSucc] at h; dsimp only [a₂, a₂Val]; omega
      let K := smoothProjective_kunneth_equiv (d₁ := n) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) k
      have hK_eq : ellipticKunnethIncl toSpecE (n + 1) k idx₂ (u ⊗ₜ[ℚ] v) =
          K (Pi.single a₂ (ellipticKunnethIncl toSpecE n a₂.val idx₂' u ⊗ₜ[ℚ]
            cohomCast hlast₂.symm v)) := by
        rw [ellipticKunnethIncl_succ_tmul]
        change _ = smoothProjective_kunnethMap (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) k _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single a₂]
        · rw [Pi.single_eq_same, TensorProduct.lift.tmul]
          have haux : ∀ {b : ℕ} (hb : b = (idx₂.val (Fin.last n)).val)
              (h1 : a₂.val + (idx₂.val (Fin.last n)).val = k) (h2 : a₂.val + b = k)
              (x : RationalSingularCohomology
                (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a₂.val),
              cohomCast h1 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                a₂.val (idx₂.val (Fin.last n)).val x v) =
              cohomCast h2 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                a₂.val b x (cohomCast hb.symm v)) := by rintro _ rfl _ _ _; rfl
          exact haux hlast₂ _ _ _
        · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ a₂)).elim
      have hproj_step : ellipticKunnethProj toSpecE (n + 1) k idx₁
            (ellipticKunnethIncl toSpecE (n + 1) k idx₂ (u ⊗ₜ[ℚ] v)) =
          TensorProduct.map (ellipticKunnethProj toSpecE n a₁.val idx₁')
            (cohomCastEquiv hlast₁).toLinearMap
            (Pi.single
              (M := fun a : Fin (k + 1) ↦
                RationalSingularCohomology
                  (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val ⊗[ℚ]
                RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (k - a.val))
              a₂ (ellipticKunnethIncl toSpecE n a₂.val idx₂' u ⊗ₜ[ℚ]
                cohomCast hlast₂.symm v) a₁) := by
        rw [hK_eq]
        change TensorProduct.map (ellipticKunnethProj toSpecE n a₁.val idx₁')
            (cohomCastEquiv hlast₁).toLinearMap (K.symm (K _) a₁) = _
        rw [K.symm_apply_apply]
      rw [hproj_step]
      by_cases ha : a₂ = a₁
      · by_cases hidx : idx₂ = idx₁
        · subst hidx
          dsimp only [a₁, a₂, a₁Val, a₂Val, idx₁', idx₂']
          simp only [↓reduceDIte, Pi.single_eq_same, TensorProduct.map_tmul,
            LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply, cohomCast_comp]
          have hih := ellipticKunnethProj_comp_incl toSpecE n
            (∑ i : Fin n, (idx₂.val i.castSucc).val)
            ⟨fun i ↦ ⟨(idx₂.val i.castSucc).val, by
              have hle : (idx₂.val i.castSucc).val ≤ ∑ j : Fin n, (idx₂.val j.castSucc).val :=
                Finset.single_le_sum (f := fun j : Fin n ↦ (idx₂.val j.castSucc).val)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              change (idx₂.val i.castSucc).val < (∑ j : Fin n, (idx₂.val j.castSucc).val) + 1
              omega⟩, rfl⟩
            ⟨fun i ↦ ⟨(idx₂.val i.castSucc).val, by
              have hle : (idx₂.val i.castSucc).val ≤ ∑ j : Fin n, (idx₂.val j.castSucc).val :=
                Finset.single_le_sum (f := fun j : Fin n ↦ (idx₂.val j.castSucc).val)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              change (idx₂.val i.castSucc).val < (∑ j : Fin n, (idx₂.val j.castSucc).val) + 1
              omega⟩, rfl⟩ u
          simp only [↓reduceDIte] at hih
          rw [hih]; rfl
        · simp only [hidx, ↓reduceDIte]
          have hne' : idx₂' ≠ ha ▸ idx₁' := by
            intro h'
            apply hidx
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · have ha_v : a₂.val = a₁.val := congrArg Fin.val ha
              have h1 := idx₁.prop; have h2 := idx₂.prop
              rw [Fin.sum_univ_castSucc] at h1 h2
              dsimp only [a₁, a₂, a₁Val, a₂Val] at ha_v
              omega
            · have hj := congrArg (fun p : EllipticDegIdx n a₂.val ↦ (p.val j).val) h'
              have htr : ∀ {b₁ b₂ : Fin (k + 1)} (hb : b₂ = b₁) (p : EllipticDegIdx n b₁.val),
                  ((hb ▸ p : EllipticDegIdx n b₂.val).val j).val = (p.val j).val := by
                rintro _ _ rfl _; rfl
              rw [htr ha idx₁'] at hj
              exact hj
          have hsingle : ∀ {a₁' a₂' : Fin (k + 1)} (heq : a₂' = a₁')
              (p₁ : EllipticDegIdx n a₁'.val) (p₂ : EllipticDegIdx n a₂'.val)
              (hlast₁' : k - a₁'.val = (idx₁.val (Fin.last n)).val)
              (hlast₂' : k - a₂'.val = (idx₂.val (Fin.last n)).val)
              (u' : EllipticDegTensor toSpecE n (fun i ↦ (p₂.val i).val)),
              p₂ ≠ heq ▸ p₁ →
              TensorProduct.map (ellipticKunnethProj toSpecE n a₁'.val p₁)
                (cohomCastEquiv hlast₁').toLinearMap
                (Pi.single
                  (M := fun a : Fin (k + 1) ↦
                    RationalSingularCohomology
                      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val ⊗[ℚ]
                    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (k - a.val))
                  a₂' (ellipticKunnethIncl toSpecE n a₂'.val p₂ u' ⊗ₜ[ℚ]
                    cohomCast hlast₂'.symm v) a₁') = 0 := by
            rintro _ _ rfl p₁ p₂ hlast₁' hlast₂' u' hne
            rw [Pi.single_eq_same, TensorProduct.map_tmul]
            have hih := ellipticKunnethProj_comp_incl toSpecE n _ p₁ p₂ u'
            simp only [hne, ↓reduceDIte] at hih
            rw [hih, TensorProduct.zero_tmul]
          exact hsingle ha idx₁' idx₂' hlast₁ hlast₂ u hne'
      · have hne : idx₂ ≠ idx₁ := fun h ↦ ha (by subst h; rfl)
        simp only [hne, ↓reduceDIte, Pi.single_eq_of_ne (Ne.symm ha), map_zero]
        rfl
    | ha t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
      split_ifs with h
      · subst h; rfl
      · rw [add_zero]

private lemma ellipticKunneth_decomp_sum {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n k : ℕ)
      (α : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) k),
      α = ∑ idx : EllipticDegIdx n k,
        ellipticKunnethIncl toSpecE n k idx (ellipticKunnethProj toSpecE n k idx α)
  | 0, k, α => by
    by_cases hk : k = 0
    · subst hk
      let idx0 : EllipticDegIdx 0 0 := ⟨Fin.elim0, rfl⟩
      rw [Finset.sum_eq_single idx0]
      · simp only [ellipticKunnethIncl, ellipticKunnethProj, ellipticKunnethMap]
        change α = cohomCast idx0.prop (cohomCast idx0.prop.symm α)
        rw [cohomCast_comp]; rfl
      · intro b _ hb; exact absurd (Subtype.ext (funext fun i ↦ Fin.elim0 i)) hb
      · intro h; exact absurd (Finset.mem_univ idx0) h
    · have hemp : IsEmpty (EllipticDegIdx 0 k) :=
        ⟨fun idx ↦ hk idx.prop.symm⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 0)
        (toSpecC := 𝟙 SpecComplex.{u}) (m := k) (by omega)
      exact hsub.elim α 0
  | n + 1, k, α => by
    suffices hex : ∃ f : (idx : EllipticDegIdx (n + 1) k) →
        EllipticDegTensor toSpecE (n + 1) (fun i ↦ (idx.val i).val),
        α = ∑ idx : EllipticDegIdx (n + 1) k, ellipticKunnethIncl toSpecE (n + 1) k idx (f idx) by
      rcases hex with ⟨f, hf⟩
      have hproj_eq : ∀ idx : EllipticDegIdx (n + 1) k,
          ellipticKunnethProj toSpecE (n + 1) k idx α = f idx := fun idx ↦ by
        rw [hf, map_sum, Finset.sum_eq_single idx]
        · rw [ellipticKunnethProj_comp_incl]; simp only [↓reduceDIte]
        · intro idx' _ hne
          rw [ellipticKunnethProj_comp_incl]; simp only [hne, ↓reduceDIte]
        · intro h; exact absurd (Finset.mem_univ idx) h
      conv_lhs => rw [hf]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [hproj_eq idx]
    have hmem : α ∈ ⨆ idx : EllipticDegIdx (n + 1) k,
        LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) k idx) := by
      rw [kunneth_decomp_sum (d₁ := n) (d₂ := 1) (ellipticPowToSpecC toSpecE n) toSpecE k α]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := n) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) k).symm α a = t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul u v =>
        simp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
          LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply]
        rw [ellipticKunneth_decomp_sum toSpecE n a.val u, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem _ fun idx' _ ↦ ?_
        let idx : EllipticDegIdx (n + 1) k :=
          ⟨Fin.snoc (α := fun _ ↦ Fin (k + 1))
              (fun i ↦ ⟨(idx'.val i).val, by have := (idx'.val i).isLt; omega⟩)
              ⟨k - a.val, by omega⟩, by
            rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
            have h := idx'.prop; omega⟩
        have hf_eq : (fun i : Fin n ↦ (idx'.val i).val) =
            (fun i : Fin n ↦ (idx.val i.castSucc).val) := by
          funext i; dsimp only [idx]; simp only [Fin.snoc_castSucc]
        have hlast : k - a.val = (idx.val (Fin.last n)).val := by
          dsimp only [idx]; simp only [Fin.snoc_last]
        refine Submodule.mem_iSup_of_mem idx
          ⟨(hf_eq ▸ ellipticKunnethProj toSpecE n a.val idx' u) ⊗ₜ[ℚ] cohomCast hlast v, ?_⟩
        rw [ellipticKunnethIncl_succ_tmul]
        have hmap_tr : ∀ (f₁ f₂ : Fin n → ℕ) (hf : f₁ = f₂)
            (x : EllipticDegTensor toSpecE n f₁),
            cohomCast (by rw [hf] : ∑ i, f₂ i = ∑ i, f₁ i)
              (ellipticKunnethMap toSpecE n f₂ (hf ▸ x)) =
            ellipticKunnethMap toSpecE n f₁ x := by rintro _ _ rfl _; rfl
        have haux : ∀ {s₁ s₂ b₁ b₂ : ℕ} (hs : s₂ = s₁) (hb : b₁ = b₂)
            (h1 : s₁ + b₁ = k) (h2 : s₂ + b₂ = k)
            (z : RationalSingularCohomology
              (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) s₂)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
            cohomCast h2 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₂ b₂
              z (cohomCast hb y)) =
            cohomCast h1 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₁ b₁
              (cohomCast hs z) y) := by rintro _ _ _ _ rfl rfl _ _ _ _; rfl
        rw [haux (by rw [← hf_eq, idx'.prop]) hlast (by omega)
          (by rw [← hf_eq, idx'.prop, ← hlast]; omega)]
        have htr2 : cohomCast (by rw [← hf_eq, idx'.prop] :
              (∑ i : Fin n, (idx.val i.castSucc).val) = a.val)
            (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i.castSucc).val)
              (hf_eq ▸ ellipticKunnethProj toSpecE n a.val idx' u)) =
            ellipticKunnethIncl toSpecE n a.val idx'
              (ellipticKunnethProj toSpecE n a.val idx' u) := by
          rw [ellipticKunnethIncl_apply]
          have h1 := congrArg (cohomCast idx'.prop)
            (hmap_tr _ _ hf_eq (ellipticKunnethProj toSpecE n a.val idx' u))
          rwa [cohomCast_comp] at h1
        rw [htr2]
    have hmem_fin : α ∈ (Finset.univ : Finset (EllipticDegIdx (n + 1) k)).sup
        (fun idx ↦ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) k idx)) := by
      rw [Finset.sup_eq_iSup]
      simpa using hmem
    have hex_sum : ∀ {s : Finset (EllipticDegIdx (n + 1) k)}
        {x : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) k},
        x ∈ s.sup (fun idx ↦ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) k idx)) →
        ∃ f : (idx : EllipticDegIdx (n + 1) k) →
          EllipticDegTensor toSpecE (n + 1) (fun i ↦ (idx.val i).val),
          x = ∑ idx ∈ s, ellipticKunnethIncl toSpecE (n + 1) k idx (f idx) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x hx; rw [Finset.sup_empty, Submodule.mem_bot] at hx
        exact ⟨fun _ ↦ 0, by simpa using hx⟩
      | insert a t ha ih =>
        intro x hx; rw [Finset.sup_insert, Submodule.mem_sup] at hx
        rcases hx with ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
        obtain ⟨g, rfl⟩ := ih hz
        classical
        refine ⟨fun idx ↦ if h : idx = a then h ▸ y else g idx, ?_⟩
        rw [Finset.sum_insert ha]; simp only [↓reduceDIte]; congr 1
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        have hne : idx ≠ a := fun h ↦ ha (h ▸ hidx)
        simp only [hne, ↓reduceDIte]
    exact hex_sum hmem_fin

private lemma ellipticPow_hodgePiece_succ_eq {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n k : ℕ) (r : ℤ) :
    (smoothProjective_canonicalPureHodgeStructure (d := n + 1)
      (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) k).hodgePiece r =
    ⨆ (a : Fin (k + 1)) (r₁ : ℤ),
      Submodule.span ℂ
        {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
            (toSpecC := ellipticPowToSpecC toSpecE n) a.val).hodgePiece r₁,
          ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
            (toSpecC := toSpecE) (k - a.val)).hodgePiece (r - r₁),
          z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))
            (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              a.val (k - a.val) x y)} :=
  smoothProjective_kunneth_hodgePiece_eq (d₁ := n) (d₂ := 1)
    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) k r

private lemma ellipticPow_hodgePiece_le_iSup_deg {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n k : ℕ) (r : ℤ),
      (smoothProjective_canonicalPureHodgeStructure (d := n)
        (toSpecC := ellipticPowToSpecC toSpecE n) k).hodgePiece r ≤
      ⨆ idx : EllipticDegIdx n k,
        ((smoothProjective_canonicalPureHodgeStructure (d := n)
          (toSpecC := ellipticPowToSpecC toSpecE n) k).hodgePiece r ⊓
          LinearMap.range (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k idx)))
  | 0, k, r => by
    by_cases hk : k = 0
    · subst hk
      let idx0 : EllipticDegIdx 0 0 := ⟨Fin.elim0, rfl⟩
      refine le_iSup_of_le idx0 (le_inf le_rfl ?_)
      intro z _
      refine ⟨z, ?_⟩
      have h1 : ellipticKunnethIncl toSpecE 0 0 idx0 = LinearMap.id := by
        apply LinearMap.ext; intro v
        dsimp only [ellipticKunnethIncl, ellipticKunnethMap]
        erw [LinearMap.comp_apply, LinearMap.id_apply, cohomCastEquiv_apply]; rfl
      rw [h1]
      erw [LinearMap.baseChange_id]; rfl
    · intro z _
      have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 0)
        (toSpecC := 𝟙 SpecComplex.{u}) (m := k) (by omega)
      have hz0 : ∀ w : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) k),
          w = 0 := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul c v => rw [hsub.elim v 0, TensorProduct.tmul_zero]
      rw [hz0 z]; exact Submodule.zero_mem _
  | n + 1, k, r => by
    conv_lhs => rw [ellipticPow_hodgePiece_succ_eq toSpecE n k r]
    refine iSup_le fun a ↦ iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let L : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val) →ₗ[ℂ]
        Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) k) :=
      (LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))).comp
        ((smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) a.val (k - a.val)).flip y)
    change L x ∈ _
    have hx_sup := ellipticPow_hodgePiece_le_iSup_deg toSpecE n a.val r₁ hx
    have hidx_step : ∀ (idx' : EllipticDegIdx n a.val)
        (u : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val)),
        u ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
          (toSpecC := ellipticPowToSpecC toSpecE n) a.val).hodgePiece r₁ ⊓
          LinearMap.range (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n a.val idx')) →
        L u ∈ ⨆ idx : EllipticDegIdx (n + 1) k,
          ((smoothProjective_canonicalPureHodgeStructure (d := n + 1)
            (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) k).hodgePiece r ⊓
            LinearMap.range
              (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE (n + 1) k idx))) := by
      rintro idx' _ ⟨hu_p, ⟨w, rfl⟩⟩
      let idx : EllipticDegIdx (n + 1) k :=
        ⟨Fin.snoc (fun i ↦ ⟨(idx'.val i).val, by have := (idx'.val i).isLt; omega⟩)
          ⟨k - a.val, by omega⟩, by
          rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
          have h := idx'.prop; omega⟩
      refine (le_iSup (fun idx : EllipticDegIdx (n + 1) k ↦
        (smoothProjective_canonicalPureHodgeStructure (d := n + 1)
          (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) k).hodgePiece r ⊓
        LinearMap.range
          (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE (n + 1) k idx))) idx) ⟨?_, ?_⟩
      · rw [ellipticPow_hodgePiece_succ_eq toSpecE n k r]
        refine (le_iSup (f := fun b : Fin (k + 1) ↦ ⨆ s : ℤ, Submodule.span ℂ
          {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
              (toSpecC := ellipticPowToSpecC toSpecE n) b.val).hodgePiece s,
            ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
              (toSpecC := toSpecE) (k - b.val)).hodgePiece (r - s),
            z = LinearMap.baseChange ℂ (cohomCast (by omega : b.val + (k - b.val) = k))
              (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                b.val (k - b.val) x y)}) a) ?_
        refine (le_iSup (f := fun s : ℤ ↦ Submodule.span ℂ
          {z | ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
              (toSpecC := ellipticPowToSpecC toSpecE n) a.val).hodgePiece s,
            ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
              (toSpecC := toSpecE) (k - a.val)).hodgePiece (r - s),
            z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))
              (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                a.val (k - a.val) x y)}) r₁) ?_
        exact Submodule.subset_span ⟨_, hu_p, y, hy, rfl⟩
      · have hmem_range : ∀ (w0 : Complexification
              (EllipticDegTensor toSpecE n (fun i ↦ (idx'.val i).val)))
            (y0 : Complexification (RationalSingularCohomology
              (TopCat.of (ComplexPoints toSpecE)) (k - a.val))),
            LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))
              (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) a.val (k - a.val)
                (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n a.val idx') w0) y0) ∈
            LinearMap.range
              (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE (n + 1) k idx)) := by
          intro w0 y0
          induction w0 using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ =>
            rw [map_add, map_add, LinearMap.add_apply, map_add]
            exact Submodule.add_mem _ h₁ h₂
          | tmul c₁ t₁ =>
            induction y0 using TensorProduct.inductionOn with
            | add y₁ y₂ h₁ h₂ =>
              rw [map_add, map_add]
              exact Submodule.add_mem _ h₁ h₂
            | tmul c₂ v₂ =>
              have hf : (fun i : Fin n ↦ (idx'.val i).val) =
                  (fun i : Fin n ↦ (idx.val i.castSucc).val) := by funext i; simp [idx]
              have hlast : k - a.val = (idx.val (Fin.last n)).val := by simp [idx]
              let t_new : EllipticDegTensor toSpecE (n + 1) (fun i ↦ (idx.val i).val) :=
                (hf ▸ t₁) ⊗ₜ[ℚ] cohomCast hlast v₂
              refine ⟨(c₁ * c₂) ⊗ₜ[ℚ] t_new, ?_⟩
              rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
              have hce : smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
                  (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) a.val (k - a.val)
                  (c₁ ⊗ₜ[ℚ] ellipticKunnethIncl toSpecE n a.val idx' t₁) (c₂ ⊗ₜ[ℚ] v₂) =
                  (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) a.val (k - a.val)
                    (ellipticKunnethIncl toSpecE n a.val idx' t₁) v₂ := by
                dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
                  LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
                exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
              rw [hce, LinearMap.baseChange_tmul]
              congr 1
              dsimp only [t_new]
              rw [ellipticKunnethIncl_succ_tmul]
              have hmap_tr : ∀ (f₁ f₂ : Fin n → ℕ) (hf : f₁ = f₂)
                  (x' : EllipticDegTensor toSpecE n f₁),
                  cohomCast (by rw [hf] : ∑ i, f₂ i = ∑ i, f₁ i)
                    (ellipticKunnethMap toSpecE n f₂ (hf ▸ x')) =
                  ellipticKunnethMap toSpecE n f₁ x' := by rintro _ _ rfl _; rfl
              have haux : ∀ {s₁ s₂ b₁ b₂ : ℕ} (hs : s₂ = s₁) (hb : b₁ = b₂)
                  (h1 : s₁ + b₁ = k) (h2 : s₂ + b₂ = k)
                  (z : RationalSingularCohomology
                    (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) s₂)
                  (y' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
                  cohomCast h2 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₂ b₂
                    z (cohomCast hb y')) =
                  cohomCast h1 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₁ b₁
                    (cohomCast hs z) y') := by rintro _ _ _ _ rfl rfl _ _ _ _; rfl
              rw [haux (by rw [← hf, idx'.prop]) hlast (by omega)
                (by rw [← hf, idx'.prop, ← hlast]; omega)]
              have htr2 : cohomCast (by rw [← hf, idx'.prop] :
                    (∑ i : Fin n, (idx.val i.castSucc).val) = a.val)
                  (ellipticKunnethMap toSpecE n (fun i ↦ (idx.val i.castSucc).val) (hf ▸ t₁)) =
                  ellipticKunnethIncl toSpecE n a.val idx' t₁ := by
                rw [ellipticKunnethIncl_apply]
                have h1 := congrArg (cohomCast idx'.prop) (hmap_tr _ _ hf t₁)
                rwa [cohomCast_comp] at h1
              rw [htr2]
        exact hmem_range w y
    have hfin : ∀ (s : Finset (EllipticDegIdx n a.val))
        (z : Complexification (smoothProjective_canonicalPureHodgeStructure (d := n)
          (toSpecC := ellipticPowToSpecC toSpecE n) a.val).carrier),
        z ∈ s.sup (fun idx' : EllipticDegIdx n a.val ↦
          (smoothProjective_canonicalPureHodgeStructure (d := n)
            (toSpecC := ellipticPowToSpecC toSpecE n) a.val).hodgePiece r₁ ⊓
          LinearMap.range (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n a.val idx'))) →
        L z ∈ ⨆ idx : EllipticDegIdx (n + 1) k,
          ((smoothProjective_canonicalPureHodgeStructure (d := n + 1)
            (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) k).hodgePiece r ⊓
            LinearMap.range
              (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE (n + 1) k idx))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro z hz; rw [Finset.sup_empty] at hz
        have hz0 : z = 0 := hz
        have hL0 : L 0 = 0 := map_zero L
        rw [hz0]
        exact hL0.symm ▸ Submodule.zero_mem _
      | insert idx' t _ ih =>
        intro z hz; rw [Finset.sup_insert, Submodule.mem_sup] at hz
        rcases hz with ⟨u, hu, w, hw, rfl⟩
        have hLa : L (u + w) = L u + L w := map_add L u w
        exact hLa.symm ▸ Submodule.add_mem _ (hidx_step idx' u hu) (ih w hw)
    refine hfin Finset.univ x ?_
    rw [Finset.sup_univ_eq_iSup]
    exact hx_sup

/-- **HODGE CLASS PRESERVATION FOR ITERATED KÜNNETH COMPONENTS
(`ellipticKunneth_component_mem_hodgeClasses`)**:
For all `n, p : ℕ`, every `α ∈ Hdg^p(E^n)`, and every `idx : EllipticDegIdx n (2 * p)`,
the `idx` Künneth component of `α` lies individually in `Hdg^p(E^n)`! -/
theorem ellipticKunneth_component_mem_hodgeClasses {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    {n p : ℕ}
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) p).hodgeClasses)
    (idx : EllipticDegIdx n (2 * p)) :
    ellipticKunnethIncl toSpecE n (2 * p) idx (ellipticKunnethProj toSpecE n (2 * p) idx α) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := n)
        (toSpecC := ellipticPowToSpecC toSpecE n) p).hodgeClasses := by
  classical
  let k := 2 * p
  let H := smoothProjective_canonicalPureHodgeStructure (d := n)
    (toSpecC := ellipticPowToSpecC toSpecE n) k
  let piece (i : EllipticDegIdx n k) : Submodule ℂ (Complexification H.carrier) :=
    H.hodgePiece (p : ℤ) ⊓
      LinearMap.range (LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i))
  have hmem_fin : complexificationMap H.carrier α ∈
      (Finset.univ : Finset (EllipticDegIdx n k)).sup piece := by
    rw [Finset.sup_eq_iSup]
    have h : complexificationMap H.carrier α ∈ ⨆ idx : EllipticDegIdx n k, piece idx :=
      ellipticPow_hodgePiece_le_iSup_deg toSpecE n k (p : ℤ) hα
    simpa using h
  have hex_sum : ∀ {s : Finset (EllipticDegIdx n k)} {x : Complexification H.carrier},
      x ∈ s.sup piece → ∃ g : EllipticDegIdx n k → Complexification H.carrier,
        (∀ i ∈ s, g i ∈ piece i) ∧ x = ∑ i ∈ s, g i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx; rw [Finset.sup_empty, Submodule.mem_bot] at hx
      exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simpa using hx⟩
    | insert a t ha ih =>
      intro x hx; rw [Finset.sup_insert, Submodule.mem_sup] at hx
      rcases hx with ⟨y, hy, z, hz, rfl⟩
      obtain ⟨g, hg, rfl⟩ := ih hz
      refine ⟨fun i ↦ if i = a then y else g i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · simpa using hy
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
          simpa [hne] using hg i hit
      · rw [Finset.sum_insert ha]; simp only [↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hne]
  obtain ⟨z, hz_mem, hz_sum⟩ := hex_sum hmem_fin
  have hex_w : ∀ i : EllipticDegIdx n k, ∃ w,
      LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i) w = z i :=
    fun i ↦ (hz_mem i (Finset.mem_univ i)).2
  choose w hw using hex_w
  have hsum_eq :
      ∑ i : EllipticDegIdx n k,
        LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i)
          (complexificationMap _ (ellipticKunnethProj toSpecE n k i α)) =
      ∑ i : EllipticDegIdx n k,
        LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i) (w i) := by
    have hL : ∑ i : EllipticDegIdx n k,
        LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i)
          (complexificationMap _ (ellipticKunnethProj toSpecE n k i α)) =
        complexificationMap H.carrier α := by
      have hterm : ∀ i : EllipticDegIdx n k,
          LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k i)
            (complexificationMap _ (ellipticKunnethProj toSpecE n k i α)) =
          complexificationMap H.carrier
            (ellipticKunnethIncl toSpecE n k i (ellipticKunnethProj toSpecE n k i α)) :=
        fun _ ↦ rfl
      simp_rw [hterm]
      erw [← map_sum (complexificationMap H.carrier)]
      exact congrArg (complexificationMap H.carrier) (ellipticKunneth_decomp_sum toSpecE n k α).symm
    rw [hL, hz_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hw i).symm
  have hcomp_same : (ellipticKunnethProj toSpecE n k idx).comp
      (ellipticKunnethIncl toSpecE n k idx) = LinearMap.id := by
    apply LinearMap.ext; intro t
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h := ellipticKunnethProj_comp_incl toSpecE n k idx idx t
    simpa using h
  have hcomp_ne : ∀ i : EllipticDegIdx n k, i ≠ idx →
      (ellipticKunnethProj toSpecE n k idx).comp (ellipticKunnethIncl toSpecE n k i) = 0 := by
    intro i hi; apply LinearMap.ext; intro t
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have h := ellipticKunnethProj_comp_incl toSpecE n k idx i t
    simpa [hi] using h
  have hbc_comp : ∀ (A B C : Type u) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
      [AddCommGroup C] [Module ℚ C] (g : B →ₗ[ℚ] C) (f : A →ₗ[ℚ] B) (x : Complexification A),
      LinearMap.baseChange ℂ g (LinearMap.baseChange ℂ f x) =
        LinearMap.baseChange ℂ (g.comp f) x := fun _ _ _ _ _ _ _ _ _ g f x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul c v => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul]; rfl
  have hw_idx : complexificationMap _ (ellipticKunnethProj toSpecE n k idx α) = w idx := by
    have h1 := congrArg (LinearMap.baseChange ℂ (ellipticKunnethProj toSpecE n k idx)) hsum_eq
    rw [map_sum, map_sum, Finset.sum_eq_single idx, Finset.sum_eq_single idx] at h1
    · rw [hbc_comp, hbc_comp, hcomp_same, LinearMap.baseChange_id, LinearMap.id_apply,
        LinearMap.id_apply] at h1
      exact h1
    · intro i _ hi
      rw [hbc_comp, hcomp_ne i hi, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ idx) h
    · intro i _ hi
      rw [hbc_comp, hcomp_ne i hi, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ idx) h
  change complexificationMap H.carrier
    (ellipticKunnethIncl toSpecE n k idx (ellipticKunnethProj toSpecE n k idx α)) ∈ H.hodgePiece p
  have hbc : complexificationMap H.carrier
      (ellipticKunnethIncl toSpecE n k idx (ellipticKunnethProj toSpecE n k idx α)) =
      LinearMap.baseChange ℂ (ellipticKunnethIncl toSpecE n k idx)
        (complexificationMap _ (ellipticKunnethProj toSpecE n k idx α)) := rfl
  rw [hbc, hw_idx, hw idx]
  exact (hz_mem idx (Finset.mem_univ idx)).1

/-- Helper: `cohomCast` normal form of the triple exterior product under `prodSwapLastTwo` pullback. -/
private lemma ellipticPowAdjSwap_zero_triple_eq {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) {a₁ a₂ k₁ k₂ k₁' k₂' : ℕ}
    (ha : a₁ = a₂) (hk1 : k₁' = k₂) (hk2 : k₂' = k₁)
    (hL : (a₂ + k₁') + k₂' = k) (hR : (a₁ + k₁) + k₂ = k)
    (x0 : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE i))) a₁)
    (v0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₁)
    (w0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₂) :
    cohomCast (T := TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
        toSpecE))) hL
      (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
        (toSpecY := toSpecE) (a₂ + k₁') k₂'
        (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE)
          a₂ k₁' (cohomCast ha x0) (cohomCast hk1.symm w0))
        (((-1 : ℚ) ^ (k₁ * k₂)) • cohomCast hk2.symm v0)) =
    smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
      (toSpecX := fiberProdToSpecC
        (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
      (toSpecY := fiberProdToSpecC
        (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
      (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
      (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) k
      (cohomCast (T := TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) hR
        (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
          (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          (toSpecY := toSpecE) (a₁ + k₁) k₂
          (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE)
            a₁ k₁ x0 v0) w0)) := by
  have hcast_smul : ∀ {s1 s2 : ℕ} (h : s1 = s2) (c : ℚ)
      (z : RationalSingularCohomology
        (TopCat.of (ComplexPoints
          (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE))) s1),
      cohomCast h (c • z) = c • cohomCast h z := by
    rintro _ _ rfl _ _; rfl
  rw [map_smul, hcast_smul]
  subst ha; subst hk1; subst hk2
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology
        (TopCat.of (ComplexPoints
          (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE))) a),
      smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
        (toSpecX := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (toSpecY := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
        (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) b
        (cohomCast hab z) =
      cohomCast hab (smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
        (toSpecX := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (toSpecY := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
        (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) a z) := by
    rintro _ _ rfl _; rfl
  rw [hpb_cast hR]
  have h3 := prodSwapLastTwo_pullback_tripleExt (dA := i)
    (ellipticPowToSpecC toSpecE i) toSpecE a₁ k₂' k₁' x0 v0 w0
  have hfin := congrArg (cohomCast hL) h3
  rw [cohomCast_comp, map_smul] at hfin
  exact hfin.symm

/-- Helper: `cohomCast` + exterior product step reduction on `ellipticPowToSpecC (i + 1)`. -/
private lemma ellipticPow_cohomCast_externalProd_step {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) {s1 s2 b : ℕ} (h1 : s1 = s2) (h2 : s2 + b = k) (h3 : s1 + b = k)
    (z : RationalSingularCohomology
      (TopCat.of (ComplexPoints
        (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE))) s1)
    (w' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b) :
    cohomCast (T := TopCat.of (ComplexPoints
      (fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 1)) toSpecE))) h2
      (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 1)) (toSpecY := toSpecE) s2 b
        (cohomCast (T := TopCat.of (ComplexPoints
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE))) h1 z) w') =
    cohomCast (T := TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
        toSpecE))) h3
      (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
        (toSpecY := toSpecE) s1 b z w') := by
  subst h1; subst h3; rfl

/-- Helper: Expansion of the left-hand side (`ellipticKunnethIncl`) in the base case `ellipticPowAdjSwap i 0`. -/
private lemma ellipticPowAdjSwap_zero_incl_L {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) (idx idx' : EllipticDegIdx (i + 2 + 0) k)
    (hdeg_init : (fun j : Fin i ↦ (idx.val j.castSucc.castSucc).val) =
      (fun j : Fin i ↦ (idx'.val j.castSucc.castSucc).val))
    (hdeg_i : (idx'.val (Fin.last i).castSucc).val = (idx.val (Fin.last (i + 1))).val)
    (hdeg_i1 : (idx'.val (Fin.last (i + 1))).val = (idx.val (Fin.last i).castSucc).val)
    (hL : ((∑ j : Fin i, (idx'.val j.castSucc.castSucc).val) +
      (idx'.val (Fin.last i).castSucc).val) + (idx'.val (Fin.last (i + 1))).val = k)
    (u : EllipticDegTensor toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last i).castSucc).val)
    (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last (i + 1))).val)
    (sgn : ℚ) :
    let z1 : EllipticDegTensor toSpecE (i + 1) (fun j ↦ (idx'.val j.castSucc).val) :=
      (hdeg_init ▸ u) ⊗ₜ[ℚ] cohomCast hdeg_i.symm w
    let z0 : EllipticDegTensor toSpecE (i + 2) (fun j ↦ (idx'.val j).val) :=
      z1 ⊗ₜ[ℚ] (sgn • cohomCast hdeg_i1.symm v)
    let x_i := ellipticKunnethMap toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val) u
    have hsum_i : (∑ j : Fin i, (idx.val j.castSucc.castSucc).val) =
        ∑ j : Fin i, (idx'.val j.castSucc.castSucc).val :=
      congrArg (fun g : Fin i → ℕ ↦ ∑ j : Fin i, g j) hdeg_init
    (ellipticKunnethIncl toSpecE ((i + 1) + 1) k idx' z0 :
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) k) =
      cohomCast (T := TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) hL
        (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
          (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          (toSpecY := toSpecE)
          ((∑ j : Fin i, (idx'.val j.castSucc.castSucc).val) +
            (idx'.val (Fin.last i).castSucc).val)
          (idx'.val (Fin.last (i + 1))).val
          (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE)
            (∑ j : Fin i, (idx'.val j.castSucc.castSucc).val)
            (idx'.val (Fin.last i).castSucc).val
            (cohomCast hsum_i x_i) (cohomCast hdeg_i.symm w))
          (sgn • cohomCast hdeg_i1.symm v)) := by
  intro z1 z0 x_i hsum_i
  have hsum1' : (∑ j : Fin i, (idx'.val j.castSucc.castSucc).val) +
      (idx'.val (Fin.last i).castSucc).val =
      ∑ j : Fin (i + 1), (idx'.val j.castSucc).val :=
    (Fin.sum_univ_castSucc (fun j : Fin (i + 1) ↦ (idx'.val j.castSucc).val)).symm
  have hsum2' : (∑ j : Fin (i + 1), (idx'.val j.castSucc).val) +
      (idx'.val (Fin.last (i + 1))).val = k := by
    have h := idx'.prop; rw [Fin.sum_univ_castSucc] at h; exact h
  have hx_eq : ellipticKunnethMap toSpecE i (fun j ↦ (idx'.val j.castSucc.castSucc).val)
      (hdeg_init ▸ u) = cohomCast hsum_i x_i := by
    have htr : ∀ (f₁ f₂ : Fin i → ℕ) (hf : f₁ = f₂) (u0 : EllipticDegTensor toSpecE i f₁),
        ellipticKunnethMap toSpecE i f₂ (hf ▸ u0) =
          cohomCast (by rw [hf]) (ellipticKunnethMap toSpecE i f₁ u0) := by
      rintro _ _ rfl _; rfl
    exact htr _ _ hdeg_init u
  dsimp only [z0]
  rw [ellipticKunnethIncl_succ_tmul]
  dsimp only [z1]
  rw [ellipticKunnethMap_succ_tmul,
    ellipticPow_cohomCast_externalProd_step toSpecE i k hsum1' hsum2' hL, hx_eq]

/-- Helper: Expansion of the right-hand side (`pullback`) in the base case `ellipticPowAdjSwap i 0`. -/
private lemma ellipticPowAdjSwap_zero_incl_R {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) (idx : EllipticDegIdx (i + 2 + 0) k)
    (hR : ((∑ j : Fin i, (idx.val j.castSucc.castSucc).val) +
      (idx.val (Fin.last i).castSucc).val) + (idx.val (Fin.last (i + 1))).val = k)
    (u : EllipticDegTensor toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last i).castSucc).val)
    (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last (i + 1))).val) :
    let uv : EllipticDegTensor toSpecE (i + 1) (fun j ↦ (idx.val j.castSucc).val) :=
      u ⊗ₜ[ℚ] v
    let x_i := ellipticKunnethMap toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val) u
    (smoothProjective_pullback (d₁ := i + 2) (d₂ := i + 2)
      (ellipticPowAdjSwap toSpecE i 0) (ellipticPowAdjSwap_comm toSpecE i 0) k
      (ellipticKunnethIncl toSpecE ((i + 1) + 1) k idx (uv ⊗ₜ[ℚ] w)) :
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) k) =
      smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
        (toSpecX := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (toSpecY := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
        (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) k
        (cohomCast (T := TopCat.of (ComplexPoints
          (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE))) hR
          (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
            (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            (toSpecY := toSpecE)
            ((∑ j : Fin i, (idx.val j.castSucc.castSucc).val) +
              (idx.val (Fin.last i).castSucc).val)
            (idx.val (Fin.last (i + 1))).val
            (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE)
              (∑ j : Fin i, (idx.val j.castSucc.castSucc).val)
              (idx.val (Fin.last i).castSucc).val x_i v) w)) := by
  intro uv x_i
  have hsum1 : (∑ j : Fin i, (idx.val j.castSucc.castSucc).val) +
      (idx.val (Fin.last i).castSucc).val =
      ∑ j : Fin (i + 1), (idx.val j.castSucc).val :=
    (Fin.sum_univ_castSucc (fun j : Fin (i + 1) ↦ (idx.val j.castSucc).val)).symm
  have hsum2 : (∑ j : Fin (i + 1), (idx.val j.castSucc).val) +
      (idx.val (Fin.last (i + 1))).val = k := by
    have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; exact h
  have hpb_swap : ∀ (z : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2)))) k),
      smoothProjective_pullback (d₁ := i + 2) (d₂ := i + 2)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 2))
        (toSpecY := ellipticPowToSpecC toSpecE (i + 2))
        (ellipticPowAdjSwap toSpecE i 0) (ellipticPowAdjSwap_comm toSpecE i 0) k z =
      smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
        (toSpecX := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (toSpecY := fiberProdToSpecC
          (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE)
        (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
        (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) k z := by
    intro z
    have hcast : ∀ (h₁ h₂ : SmoothOfRelativeDimension ((i + 1) + 1)
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE) toSpecE))
        (p₁ p₂ : IsProjectiveOverSpecC
          (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE)),
        @smoothProjective_pullback _ _ ((i + 1) + 1) ((i + 1) + 1) _ _ h₁ h₁ p₁ p₁
          (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
          (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) k z =
        @smoothProjective_pullback _ _ ((i + 1) + 1) ((i + 1) + 1) _ _ h₂ h₂ p₂ p₂
          (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
          (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) k z :=
      fun h₁ h₂ p₁ p₂ ↦ by rw [Subsingleton.elim h₂ h₁, Subsingleton.elim p₂ p₁]
    exact hcast (instSmoothEllipticPow toSpecE (i + 2)) inferInstance
      (instProjectiveEllipticPow toSpecE (i + 2)) inferInstance
  rw [hpb_swap, ellipticKunnethIncl_succ_tmul]
  dsimp only [uv]
  rw [ellipticKunnethMap_succ_tmul,
    ellipticPow_cohomCast_externalProd_step toSpecE i k hsum1 hsum2 hR]

/-- Helper: Pure tensor (`(u ⊗ v) ⊗ w`) step in the base case `ellipticPowAdjSwap i 0`. -/
private lemma ellipticPowAdjSwap_zero_incl_tmul {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) (idx : EllipticDegIdx (i + 2 + 0) k)
    (u : EllipticDegTensor toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last i).castSucc).val)
    (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE))
      (idx.val (Fin.last (i + 1))).val) :
    let swF : Equiv.Perm (Fin (i + 2 + 0)) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let idx' : EllipticDegIdx (i + 2 + 0) k :=
      ⟨fun j ↦ idx.val (swF j), by
        rw [Equiv.sum_comp swF (fun j ↦ (idx.val j).val)]; exact idx.prop⟩
    smoothProjective_pullback (d₁ := i + 2 + 0) (d₂ := i + 2 + 0)
      (ellipticPowAdjSwap toSpecE i 0) (ellipticPowAdjSwap_comm toSpecE i 0) k
      (ellipticKunnethIncl toSpecE (i + 2 + 0) k idx ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w)) ∈
      LinearMap.range (ellipticKunnethIncl toSpecE (i + 2 + 0) k idx') := by
  intro swF idx'
  have hdeg_init : (fun j : Fin i ↦ (idx.val j.castSucc.castSucc).val) =
      (fun j : Fin i ↦ (idx'.val j.castSucc.castSucc).val) := by
    funext j
    dsimp only [idx', swF]
    have h1 : j.castSucc.castSucc ≠ (⟨i, by omega⟩ : Fin (i + 2)) := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : j.castSucc.castSucc ≠ (⟨i + 1, by omega⟩ : Fin (i + 2)) := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hdeg_i : (idx'.val (Fin.last i).castSucc).val = (idx.val (Fin.last (i + 1))).val := by
    dsimp only [idx', swF]
    have h : (Fin.last i).castSucc = (⟨i, by omega⟩ : Fin (i + 2)) := rfl
    rw [h, Equiv.swap_apply_left]; rfl
  have hdeg_i1 : (idx'.val (Fin.last (i + 1))).val = (idx.val (Fin.last i).castSucc).val := by
    dsimp only [idx', swF]
    have h : Fin.last (i + 1) = (⟨i + 1, by omega⟩ : Fin (i + 2)) := rfl
    rw [h, Equiv.swap_apply_right]; rfl
  have hsum_i : (∑ j : Fin i, (idx.val j.castSucc.castSucc).val) =
      ∑ j : Fin i, (idx'.val j.castSucc.castSucc).val :=
    congrArg (fun g : Fin i → ℕ ↦ ∑ j : Fin i, g j) hdeg_init
  have hR : ((∑ j : Fin i, (idx.val j.castSucc.castSucc).val) +
      (idx.val (Fin.last i).castSucc).val) + (idx.val (Fin.last (i + 1))).val = k := by
    have h := idx.prop
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h; exact h
  have hL : ((∑ j : Fin i, (idx'.val j.castSucc.castSucc).val) +
      (idx'.val (Fin.last i).castSucc).val) + (idx'.val (Fin.last (i + 1))).val = k := by
    have h := idx'.prop
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h; exact h
  let sgn : ℚ :=
    (-1 : ℚ) ^ ((idx.val (Fin.last i).castSucc).val * (idx.val (Fin.last (i + 1))).val)
  let z1 : EllipticDegTensor toSpecE (i + 1) (fun j ↦ (idx'.val j.castSucc).val) :=
    (hdeg_init ▸ u) ⊗ₜ[ℚ] cohomCast hdeg_i.symm w
  let z0 : EllipticDegTensor toSpecE (i + 2) (fun j ↦ (idx'.val j).val) :=
    z1 ⊗ₜ[ℚ] (sgn • cohomCast hdeg_i1.symm v)
  refine ⟨z0, ?_⟩
  have hL_eq := ellipticPowAdjSwap_zero_incl_L toSpecE i k idx idx' hdeg_init hdeg_i hdeg_i1 hL
    u v w sgn
  have hR_eq := ellipticPowAdjSwap_zero_incl_R toSpecE i k idx hR u v w
  have hmid := ellipticPowAdjSwap_zero_triple_eq toSpecE i k hsum_i hdeg_i hdeg_i1 hL hR
    (ellipticKunnethMap toSpecE i (fun j ↦ (idx.val j.castSucc.castSucc).val) u) v w
  have hfin : (ellipticKunnethIncl toSpecE ((i + 1) + 1) k idx' z0 :
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) k) =
      (smoothProjective_pullback (d₁ := i + 2) (d₂ := i + 2)
        (ellipticPowAdjSwap toSpecE i 0) (ellipticPowAdjSwap_comm toSpecE i 0) k
        (ellipticKunnethIncl toSpecE ((i + 1) + 1) k idx ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w)) :
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE))) k) :=
    hL_eq.trans (hmid.trans hR_eq.symm)
  exact hfin

/-- Helper: Preservation of the Künneth image for the base case `ellipticPowAdjSwap i 0`. -/
private lemma ellipticPowAdjSwap_pullback_mem_range_zero {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i k : ℕ) (idx : EllipticDegIdx (i + 2 + 0) k)
    (t : EllipticDegTensor toSpecE (i + 2 + 0) (fun j ↦ (idx.val j).val)) :
    let swF : Equiv.Perm (Fin (i + 2 + 0)) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let idx' : EllipticDegIdx (i + 2 + 0) k :=
      ⟨fun j ↦ idx.val (swF j), by
        rw [Equiv.sum_comp swF (fun j ↦ (idx.val j).val)]; exact idx.prop⟩
    smoothProjective_pullback (d₁ := i + 2 + 0) (d₂ := i + 2 + 0)
      (ellipticPowAdjSwap toSpecE i 0) (ellipticPowAdjSwap_comm toSpecE i 0) k
      (ellipticKunnethIncl toSpecE (i + 2 + 0) k idx t) ∈
      LinearMap.range (ellipticKunnethIncl toSpecE (i + 2 + 0) k idx') := by
  intro swF idx'
  induction t using ellipticDegTensor_inductionOn with
  | ht uv w =>
    induction uv using ellipticDegTensor_inductionOn with
    | ht u v => exact ellipticPowAdjSwap_zero_incl_tmul toSpecE i k idx u v w
    | ha s₁ s₂ h₁ h₂ =>
      have htm : (s₁ + s₂) ⊗ₜ[ℚ] w =
          (s₁ ⊗ₜ[ℚ] w + s₂ ⊗ₜ[ℚ] w :
            EllipticDegTensor toSpecE (i + 2 + 0) (fun j ↦ (idx.val j).val)) :=
        TensorProduct.add_tmul s₁ s₂ w
      have hadd : ellipticKunnethIncl toSpecE (i + 2 + 0) k idx ((s₁ + s₂) ⊗ₜ[ℚ] w) =
          ellipticKunnethIncl toSpecE (i + 2 + 0) k idx (s₁ ⊗ₜ[ℚ] w) +
          ellipticKunnethIncl toSpecE (i + 2 + 0) k idx (s₂ ⊗ₜ[ℚ] w) := by
        rw [htm]; exact map_add (ellipticKunnethIncl toSpecE (i + 2 + 0) k idx) _ _
      rw [hadd, map_add]; exact Submodule.add_mem _ h₁ h₂
  | ha t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂

/-- Helper: Pullback along `ellipticPowAdjSwap i m` maps the image of `ellipticKunnethIncl`
into the image with the two adjacent degrees swapped! -/
private lemma ellipticPowAdjSwap_pullback_mem_range {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i : ℕ) :
    ∀ (m k : ℕ) (idx : EllipticDegIdx (i + 2 + m) k)
      (t : EllipticDegTensor toSpecE (i + 2 + m) (fun j ↦ (idx.val j).val)),
      let swF : Equiv.Perm (Fin (i + 2 + m)) :=
        Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      let idx' : EllipticDegIdx (i + 2 + m) k :=
        ⟨fun j ↦ idx.val (swF j), by
          rw [Equiv.sum_comp swF (fun j ↦ (idx.val j).val)]; exact idx.prop⟩
      smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) k
        (ellipticKunnethIncl toSpecE (i + 2 + m) k idx t) ∈
        LinearMap.range (ellipticKunnethIncl toSpecE (i + 2 + m) k idx')
  | 0, k, idx, t => ellipticPowAdjSwap_pullback_mem_range_zero toSpecE i k idx t
  | m + 1, k, idx, t => by
    intro swF idx'
    induction t using ellipticDegTensor_inductionOn with
    | ht u v =>
      let a : ℕ := ∑ j : Fin (i + 2 + m), (idx.val j.castSucc).val
      let idx0 : EllipticDegIdx (i + 2 + m) a :=
        ⟨fun j ↦ ⟨(idx.val j.castSucc).val, by
          have hle : (idx.val j.castSucc).val ≤ a :=
            Finset.single_le_sum (f := fun l : Fin (i + 2 + m) ↦ (idx.val l.castSucc).val)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega⟩, rfl⟩
      have hih := ellipticPowAdjSwap_pullback_mem_range toSpecE i m a idx0 u
      rcases hih with ⟨u', hu'⟩
      have hf_eq : (fun j : Fin (i + 2 + m) ↦ ((idx0.val (Equiv.swap ⟨i, by omega⟩
            ⟨i + 1, by omega⟩ j)).val)) =
          (fun j : Fin (i + 2 + m) ↦ (idx'.val j.castSucc).val) := by
        funext j
        dsimp only [idx0, idx', swF]
        have hsw_cs : swF j.castSucc = (Equiv.swap (⟨i, by omega⟩ : Fin (i + 2 + m))
            ⟨i + 1, by omega⟩ j).castSucc := by
          by_cases h1 : j = ⟨i, by omega⟩
          · subst h1
            have : (⟨i, by omega⟩ : Fin (i + 2 + m)).castSucc = ⟨i, by omega⟩ := rfl
            rw [this, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
          · by_cases h2 : j = ⟨i + 1, by omega⟩
            · subst h2
              have : (⟨i + 1, by omega⟩ : Fin (i + 2 + m)).castSucc = ⟨i + 1, by omega⟩ := rfl
              rw [this, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
            · have h1' : j.castSucc ≠ (⟨i, by omega⟩ : Fin (i + 2 + m + 1)) :=
                fun h ↦ h1 (Fin.ext (by have := congrArg Fin.val h; simpa using this))
              have h2' : j.castSucc ≠ (⟨i + 1, by omega⟩ : Fin (i + 2 + m + 1)) :=
                fun h ↦ h2 (Fin.ext (by have := congrArg Fin.val h; simpa using this))
              rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hsw_cs]
      have hlast : (idx.val (Fin.last (i + 2 + m))).val =
          (idx'.val (Fin.last (i + 2 + m))).val := by
        dsimp only [idx', swF]
        have h1 : Fin.last (i + 2 + m) ≠ (⟨i, by omega⟩ : Fin (i + 2 + m + 1)) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : Fin.last (i + 2 + m) ≠ (⟨i + 1, by omega⟩ : Fin (i + 2 + m + 1)) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      refine ⟨(hf_eq ▸ u') ⊗ₜ[ℚ] cohomCast hlast v, ?_⟩
      change ellipticKunnethIncl toSpecE ((i + 2 + m) + 1) k idx' _ =
        smoothProjective_pullback (d₁ := (i + 2 + m) + 1) (d₂ := (i + 2 + m) + 1)
          (ellipticPowAdjSwap toSpecE i (m + 1)) (ellipticPowAdjSwap_comm toSpecE i (m + 1)) k
          (ellipticKunnethIncl toSpecE ((i + 2 + m) + 1) k idx _)
      rw [ellipticKunnethIncl_succ_tmul, ellipticKunnethIncl_succ_tmul]
      have hpb_cast : ∀ {s1 s2 : ℕ} (h : s1 = s2)
          (z : RationalSingularCohomology
            (TopCat.of (ComplexPoints
              (fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE))) s1),
          smoothProjective_pullback (d₁ := (i + 2 + m) + 1) (d₂ := (i + 2 + m) + 1)
            (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
            (toSpecY := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
            (fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
              (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE))
            (fiberProdMap_comm (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
              (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE)) s2
            (cohomCast h z) =
          cohomCast h (smoothProjective_pullback (d₁ := (i + 2 + m) + 1) (d₂ := (i + 2 + m) + 1)
            (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
            (toSpecY := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
            (fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
              (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE))
            (fiberProdMap_comm (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
              (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE)) s1 z) := by
        rintro _ _ rfl _; rfl
      change _ = smoothProjective_pullback (d₁ := (i + 2 + m) + 1) (d₂ := (i + 2 + m) + 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
        (toSpecY := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
        (fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
          (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE))
        (fiberProdMap_comm (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
          (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE)) k _
      rw [hpb_cast, pullback_fiberProdMapLeft_externalProd (d₁ := i + 2 + m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m)]
      have hmap_tr : ∀ (f₁ f₂ : Fin (i + 2 + m) → ℕ) (hf : f₁ = f₂)
          (w' : EllipticDegTensor toSpecE (i + 2 + m) f₁),
          cohomCast (by rw [hf] : ∑ j, f₂ j = ∑ j, f₁ j)
            (ellipticKunnethMap toSpecE (i + 2 + m) f₂ (hf ▸ w')) =
          ellipticKunnethMap toSpecE (i + 2 + m) f₁ w' := by rintro _ _ rfl _; rfl
      have haux : ∀ {s₁ s₂ b₁ b₂ : ℕ} (hs : s₂ = s₁) (hb : b₁ = b₂)
          (h1 : s₁ + b₁ = k) (h2 : s₂ + b₂ = k)
          (z : RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) s₂)
          (y' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
          cohomCast h2 (smoothProjective_externalProd (d₁ := i + 2 + m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE) s₂ b₂
            z (cohomCast hb y')) =
          cohomCast h1 (smoothProjective_externalProd (d₁ := i + 2 + m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE) s₁ b₁
            (cohomCast hs z) y') := by rintro _ _ _ _ rfl rfl _ _ _ _; rfl
      have hs_eq : (∑ j : Fin (i + 2 + m), (idx'.val j.castSucc).val) = a := by
        rw [← hf_eq, Equiv.sum_comp (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
          (fun j ↦ (idx0.val j).val)]
      rw [haux hs_eq hlast
        (by
          have h : ∑ j : Fin ((i + 2 + m) + 1), (idx.val j).val = k := idx.prop
          rw [Fin.sum_univ_castSucc] at h; exact h)
        (by
          have h : ∑ j : Fin ((i + 2 + m) + 1), (idx'.val j).val = k := idx'.prop
          rw [Fin.sum_univ_castSucc] at h; exact h)]
      have hu'_eq : cohomCast hs_eq
          (ellipticKunnethMap toSpecE (i + 2 + m) (fun j ↦ (idx'.val j.castSucc).val)
            (hf_eq ▸ u')) =
          smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
            (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) a
            (ellipticKunnethMap toSpecE (i + 2 + m) (fun j ↦ (idx.val j.castSucc).val) u) := by
        have hsum0 : (∑ j : Fin (i + 2 + m),
            (idx0.val (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ j)).val) = a := by
          rw [Equiv.sum_comp (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
            (fun j ↦ (idx0.val j).val)]
        have h1 := congrArg (cohomCast hsum0) (hmap_tr _ _ hf_eq u')
        rw [cohomCast_comp] at h1
        rw [h1]
        exact (ellipticKunnethIncl_apply toSpecE (i + 2 + m) a _ u').symm.trans
          (hu'.trans (congrArg _ (ellipticKunnethIncl_apply toSpecE (i + 2 + m) a idx0 u)))
      rw [hu'_eq]
    | ha t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂

/-- All-ones Künneth embedding `CoordTensor m →ₗ[ℚ] H^m(E^m)` with respect to the basis `B : Fin 2 ≃_ℚ H¹(E)`. -/
def ellipticAllOnesMap {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) :
    ∀ m : ℕ, CoordTensor m →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE m))) m
  | 0 =>
    { toFun := fun c ↦ c Fin.elim0 • rationalSingularCupUnit _
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  | m + 1 =>
    let ext := smoothProjective_externalProd (d₁ := m) (d₂ := 1)
      (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
    let prev := ellipticAllOnesMap toSpecE B m
    { toFun := fun c ↦
        ext (prev (fun s ↦ c (Fin.snoc s 0))) (B 0) +
        ext (prev (fun s ↦ c (Fin.snoc s 1))) (B 1)
      map_add' := fun c₁ c₂ ↦ by
        have h0 : (fun s ↦ (c₁ + c₂) (Fin.snoc s 0)) =
            (fun s ↦ c₁ (Fin.snoc s 0)) + (fun s ↦ c₂ (Fin.snoc s 0)) := rfl
        have h1 : (fun s ↦ (c₁ + c₂) (Fin.snoc s 1)) =
            (fun s ↦ c₁ (Fin.snoc s 1)) + (fun s ↦ c₂ (Fin.snoc s 1)) := rfl
        rw [h0, h1, map_add, map_add, map_add, map_add, LinearMap.add_apply,
          LinearMap.add_apply]; abel
      map_smul' := fun q c ↦ by
        have h0 : (fun s ↦ (q • c) (Fin.snoc s 0)) = q • (fun s ↦ c (Fin.snoc s 0)) := rfl
        have h1 : (fun s ↦ (q • c) (Fin.snoc s 1)) = q • (fun s ↦ c (Fin.snoc s 1)) := rfl
        rw [h0, h1, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply, RingHom.id_apply, ← smul_add]
        rfl }

private lemma ellipticAllOnesMap_succ_apply {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (m : ℕ) (c : CoordTensor (m + 1)) :
    ellipticAllOnesMap toSpecE B (m + 1) c =
      smoothProjective_externalProd (d₁ := m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
        (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 0))) (B 0) +
      smoothProjective_externalProd (d₁ := m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
        (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 1))) (B 1) := rfl

private lemma ellipticAllOnesMap_succ_succ_apply {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (m : ℕ) (c : CoordTensor ((m + 1) + 1)) :
    ellipticAllOnesMap toSpecE B ((m + 1) + 1) c =
      smoothProjective_externalProd (d₁ := m + 1) (d₂ := 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE m) toSpecE) (toSpecY := toSpecE)
        (m + 1) 1
        (smoothProjective_externalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc (Fin.snoc s 0) 0))) (B 0) +
         smoothProjective_externalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc (Fin.snoc s 1) 0))) (B 1)) (B 0) +
      smoothProjective_externalProd (d₁ := m + 1) (d₂ := 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE m) toSpecE) (toSpecY := toSpecE)
        (m + 1) 1
        (smoothProjective_externalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc (Fin.snoc s 0) 1))) (B 0) +
         smoothProjective_externalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc (Fin.snoc s 1) 1))) (B 1)) (B 1) :=
  rfl

/-- Helper: On `H⁰(Spec ℂ)`, `rationalSingularCupUnit ≠ 0` and every element is of the form `q • 1`. -/
private lemma specComplex_H0_eq_smul_cupUnit :
    rationalSingularCupUnit (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) ≠ 0 ∧
    ∀ x : RationalSingularCohomology (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) 0,
      ∃ q : ℚ, x =
        q • rationalSingularCupUnit (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) := by
  let e0 := pointCohom0LinearEquiv.{u}
  have h1_ne : e0.symm 1 ≠ 0 := fun h ↦ by
    have := congrArg e0 h; rw [e0.apply_symm_apply, map_zero] at this; exact one_ne_zero this
  have hunit_ne : rationalSingularCupUnit (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) ≠ 0 := by
    intro h0
    have hcup := rationalSingularCupProduct_one_left
      (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) 0 (e0.symm 1)
    rw [h0, map_zero, LinearMap.zero_apply] at hcup
    exact h1_ne hcup.symm
  refine ⟨hunit_ne, fun x ↦ ?_⟩
  let u := rationalSingularCupUnit (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u})))
  have hu_ne : e0 u ≠ 0 := fun h ↦ hunit_ne (e0.injective (h.trans (map_zero e0).symm))
  refine ⟨e0 x / e0 u, e0.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu_ne]

private lemma ellipticAllOnesMap_injective {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) :
    ∀ m : ℕ, Function.Injective (ellipticAllOnesMap toSpecE B m)
  | 0 => by
    intro c₁ c₂ h
    have hne := specComplex_H0_eq_smul_cupUnit.{u}.1
    ext s
    have hs : s = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [hs]
    have hsub : (c₁ Fin.elim0 - c₂ Fin.elim0) •
        rationalSingularCupUnit (TopCat.of (ComplexPoints (𝟙 SpecComplex.{u}))) = 0 := by
      dsimp only [ellipticAllOnesMap, LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [sub_smul, sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  | m + 1 => by
    intro c₁ c₂ h
    let K := smoothProjective_kunneth_equiv (d₁ := m) (d₂ := 1)
      (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) (m + 1)
    let am : Fin (m + 2) := ⟨m, by omega⟩
    have hsub1 : m + 1 - am.val = 1 := by dsimp only [am]; omega
    have hK_val : ∀ c : CoordTensor (m + 1),
        ellipticAllOnesMap toSpecE B (m + 1) c =
          K (Pi.single am
            (ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 0)) ⊗ₜ[ℚ]
                cohomCast hsub1.symm (B 0) +
             ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 1)) ⊗ₜ[ℚ]
                cohomCast hsub1.symm (B 1))) := fun c ↦ by
      change _ = smoothProjective_kunnethMap (d₁ := m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) (m + 1) _
      rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single am]
      · rw [Pi.single_eq_same, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, map_add]
        have haux : ∀ {b : ℕ} (hb : b = 1) (hs : m + b = m + 1)
            (u : RationalSingularCohomology
              (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE m))) m)
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1),
            cohomCast hs (smoothProjective_externalProd (d₁ := m) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m b u
              (cohomCast hb.symm v)) =
            smoothProjective_externalProd (d₁ := m) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1 u v := by
          rintro _ rfl _ _ _; rfl
        rw [haux hsub1, haux hsub1]; rfl
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero, map_zero]
      · intro hm; exact absurd (Finset.mem_univ am) hm
    rw [hK_val c₁, hK_val c₂] at h
    have ht := congrFun (K.injective h) am
    rw [Pi.single_eq_same, Pi.single_eq_same] at ht
    have hcoord : ∀ j : Fin 2,
        ellipticAllOnesMap toSpecE B m (fun s ↦ c₁ (Fin.snoc s j)) =
          ellipticAllOnesMap toSpecE B m (fun s ↦ c₂ (Fin.snoc s j)) := fun j ↦ by
      let φj := (B.coord j).comp (cohomCastEquiv hsub1).toLinearMap
      have h1 := congrArg (fun z ↦ TensorProduct.rid ℚ _
        (TensorProduct.map LinearMap.id φj z)) ht
      have hφ : ∀ k : Fin 2, φj (cohomCast hsub1.symm (B k)) = if k = j then 1 else 0 := fun k ↦ by
        dsimp only [φj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [cohomCastEquiv_apply, cohomCast_comp]
        have hcast_id : cohomCast rfl (B k) = B k := rfl
        rw [hcast_id, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
        hφ] at h1
      fin_cases j
      · simpa using h1
      · simpa using h1
    have h0 := ellipticAllOnesMap_injective toSpecE B m (hcoord 0)
    have h1 := ellipticAllOnesMap_injective toSpecE B m (hcoord 1)
    ext s
    have hs : s = Fin.snoc (fun i : Fin m ↦ s i.castSucc) (s (Fin.last m)) :=
      (Fin.snoc_init_self s).symm
    rw [hs]
    rcases fin2_eq_zero_or_one (s (Fin.last m)) with hlast | hlast
    · rw [hlast]; exact congrFun h0 _
    · rw [hlast]; exact congrFun h1 _

private lemma ellipticAllOnesMap_range_eq_kunnethAllOnes {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) :
    ∀ m : ℕ,
      LinearMap.range (ellipticAllOnesMap toSpecE B m) =
        LinearMap.range ((cohomCastEquiv (by simp : ∑ _ : Fin m, (1 : ℕ) = m)).toLinearMap.comp
          (ellipticKunnethMap toSpecE m (fun _ ↦ 1)))
  | 0 => by
    ext x; constructor
    · rintro ⟨c, rfl⟩; exact ⟨c Fin.elim0 • rationalSingularCupUnit _, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨q, hq⟩ := specComplex_H0_eq_smul_cupUnit.{u}.2 y
      refine ⟨fun _ ↦ q, ?_⟩
      change q • rationalSingularCupUnit _ = y
      exact hq.symm
  | m + 1 => by
    have ih := ellipticAllOnesMap_range_eq_kunnethAllOnes toSpecE B m
    ext x; constructor
    · rintro ⟨c, rfl⟩
      have h0 : ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 0)) ∈
          LinearMap.range ((cohomCastEquiv (by simp : ∑ _ : Fin m, (1 : ℕ) = m)).toLinearMap.comp
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1))) := by
        rw [← ih]; exact ⟨_, rfl⟩
      have h1 : ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 1)) ∈
          LinearMap.range ((cohomCastEquiv (by simp : ∑ _ : Fin m, (1 : ℕ) = m)).toLinearMap.comp
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1))) := by
        rw [← ih]; exact ⟨_, rfl⟩
      rcases h0 with ⟨t₀, ht₀⟩
      rcases h1 with ⟨t₁, ht₁⟩
      have hmap_all : ∀ z : EllipticDegTensor toSpecE (m + 1) (fun _ ↦ 1),
          ((cohomCastEquiv (by simp : ∑ _ : Fin (m + 1), (1 : ℕ) = m + 1)).toLinearMap.comp
            (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1))) z =
          cohomCast (by simp : ∑ _ : Fin (m + 1), (1 : ℕ) = m + 1)
            (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) z) := fun z ↦
        cohomCastEquiv_apply _ (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) z)
      have hmap_prev : ∀ z : EllipticDegTensor toSpecE m (fun _ ↦ 1),
          ((cohomCastEquiv (by simp : ∑ _ : Fin m, (1 : ℕ) = m)).toLinearMap.comp
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1))) z =
          cohomCast (by simp : ∑ _ : Fin m, (1 : ℕ) = m)
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1) z) := fun z ↦
        cohomCastEquiv_apply _ (ellipticKunnethMap toSpecE m (fun _ ↦ 1) z)
      refine ⟨t₀ ⊗ₜ[ℚ] B 0 + t₁ ⊗ₜ[ℚ] B 1, ?_⟩
      refine (hmap_all _).trans ?_
      have hadd_map : ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) (t₀ ⊗ₜ[ℚ] B 0 + t₁ ⊗ₜ[ℚ] B 1) =
          ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) (t₀ ⊗ₜ[ℚ] B 0) +
          ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) (t₁ ⊗ₜ[ℚ] B 1) :=
        map_add (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1)) _ _
      rw [hadd_map, map_add, ellipticKunnethMap_succ_tmul, ellipticKunnethMap_succ_tmul,
        ellipticPow_cohomCast_comp, ellipticPow_cohomCast_comp]
      have haux : ∀ {s : ℕ} (hs : s = m) (h1 : s + 1 = m + 1)
          (z : RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE m))) s)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1),
          cohomCast h1 (smoothProjective_externalProd (d₁ := m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) s 1 z v) =
          smoothProjective_externalProd (d₁ := m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
            (cohomCast hs z) v := by rintro _ rfl _ _ _; rfl
      rw [haux (by simp) (by simp), haux (by simp) (by simp)]
      have ht0' : cohomCast (by simp : ∑ _ : Fin m, (1 : ℕ) = m)
          (ellipticKunnethMap toSpecE m (fun _ ↦ 1) t₀) =
          ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 0)) := (hmap_prev t₀).symm.trans ht₀
      have ht1' : cohomCast (by simp : ∑ _ : Fin m, (1 : ℕ) = m)
          (ellipticKunnethMap toSpecE m (fun _ ↦ 1) t₁) =
          ellipticAllOnesMap toSpecE B m (fun s ↦ c (Fin.snoc s 1)) := (hmap_prev t₁).symm.trans ht₁
      rw [ht0', ht1', ellipticAllOnesMap_succ_apply]; rfl
    · rintro ⟨t, rfl⟩
      have hmap_all : ∀ z : EllipticDegTensor toSpecE (m + 1) (fun _ ↦ 1),
          ((cohomCastEquiv (by simp : ∑ _ : Fin (m + 1), (1 : ℕ) = m + 1)).toLinearMap.comp
            (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1))) z =
          cohomCast (by simp : ∑ _ : Fin (m + 1), (1 : ℕ) = m + 1)
            (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) z) := fun z ↦
        cohomCastEquiv_apply _ (ellipticKunnethMap toSpecE (m + 1) (fun _ ↦ 1) z)
      have hmap_prev : ∀ z : EllipticDegTensor toSpecE m (fun _ ↦ 1),
          ((cohomCastEquiv (by simp : ∑ _ : Fin m, (1 : ℕ) = m)).toLinearMap.comp
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1))) z =
          cohomCast (by simp : ∑ _ : Fin m, (1 : ℕ) = m)
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1) z) := fun z ↦
        cohomCastEquiv_apply _ (ellipticKunnethMap toSpecE m (fun _ ↦ 1) z)
      induction t using ellipticDegTensor_inductionOn with
      | ht u v =>
        have hu : cohomCast (by simp : ∑ _ : Fin m, (1 : ℕ) = m)
            (ellipticKunnethMap toSpecE m (fun _ ↦ 1) u) ∈
            LinearMap.range (ellipticAllOnesMap toSpecE B m) := by
          rw [ih]; exact ⟨u, hmap_prev u⟩
        rcases hu with ⟨c₀, hc₀⟩
        have hv : v = B.repr v 0 • B 0 + B.repr v 1 • B 1 := by
          have h := (B.sum_repr v).symm; rwa [Fin.sum_univ_two] at h
        refine ⟨fun s ↦ B.repr v (s (Fin.last m)) * c₀ (fun i ↦ s i.castSucc), ?_⟩
        refine (ellipticAllOnesMap_succ_apply toSpecE B m _).trans ((hmap_all _).trans ?_).symm
        rw [ellipticKunnethMap_succ_tmul, ellipticPow_cohomCast_comp]
        have haux : ∀ {s : ℕ} (hs : s = m) (h1 : s + 1 = m + 1)
            (z : RationalSingularCohomology
              (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE m))) s)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1),
            cohomCast h1 (smoothProjective_externalProd (d₁ := m) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) s 1 z y) =
            smoothProjective_externalProd (d₁ := m) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
              (cohomCast hs z) y := by rintro _ rfl _ _ _; rfl
        rw [haux (by simp) (by simp), ← hc₀]
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
        have hf0 : (fun s : Fin m → Fin 2 ↦
            B.repr v (Fin.snoc (α := fun _ ↦ Fin 2) s 0 (Fin.last m)) *
            c₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin 2) s 0 i.castSucc)) = B.repr v 0 • c₀ := by
          funext s; simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        have hf1 : (fun s : Fin m → Fin 2 ↦
            B.repr v (Fin.snoc (α := fun _ ↦ Fin 2) s 1 (Fin.last m)) *
            c₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin 2) s 1 i.castSucc)) = B.repr v 1 • c₀ := by
          funext s; simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        rw [hf0, hf1, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply]
      | ha t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

private lemma ellipticAllOnesMap_baseChange_hodgeBasis {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (τ : ℂ)
    (h1 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 1 =
      Submodule.span ℂ {complexificationMap _ (B 0) + τ • complexificationMap _ (B 1)})
    (h0 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 0 =
      Submodule.span ℂ
        {complexificationMap _ (B 0) + (starRingEnd ℂ τ) • complexificationMap _ (B 1)}) :
    ∀ (m : ℕ) (f : Fin m → Bool),
      LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B m)
          ((coordComplexEquiv m).symm (coordHodgeBasis τ m f)) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := m)
          (toSpecC := ellipticPowToSpecC toSpecE m) m).hodgePiece
          ((Finset.univ.filter (fun k : Fin m ↦ f k = true)).card : ℤ)
  | 0, f => by
    let H0 := smoothProjective_canonicalPureHodgeStructure (d := 0)
      (toSpecC := 𝟙 SpecComplex.{u}) 0
    have htop : H0.hodgePiece 0 = ⊤ := by
      have h := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        H0.isInternal).2
      rw [eq_top_iff, ← h]
      refine iSup_le fun r ↦ ?_
      by_cases hr : r = 0
      · subst hr; exact le_rfl
      · have hneg : ∀ s : ℤ, s < 0 → H0.hodgePiece s = ⊥ := fun s hs ↦ by
          dsimp only [H0, smoothProjective_canonicalPureHodgeStructure,
            canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
          simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]; rfl
        by_cases hlt : r < 0
        · rw [hneg r hlt]; exact bot_le
        · have hbot : H0.hodgePiece r = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro z hz
            have hzc := H0.hodgeSymmetry r z hz
            rw [hneg ((0 : ℕ) - r) (by omega), Submodule.mem_bot] at hzc
            have h1' := congrArg (complexificationConj H0.carrier) hzc
            rwa [complexificationConj_involutive, map_zero] at h1'
          rw [hbot]; exact bot_le
    change _ ∈ H0.hodgePiece 0
    rw [htop]; trivial
  | m + 1, f => by
    let f' : Fin m → Bool := fun i ↦ f i.castSucc
    let wlast : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) :=
      complexificationMap _ (B 0) +
        (if f (Fin.last m) then τ else starRingEnd ℂ τ) • complexificationMap _ (B 1)
    let inj (j : Fin 2) : CoordTensor m →ₗ[ℚ] CoordTensor (m + 1) :=
      { toFun := fun c s ↦ if s (Fin.last m) = j then c (fun i ↦ s i.castSucc) else 0
        map_add' := fun _ _ ↦ by
          ext s; by_cases h : s (Fin.last m) = j <;> simp [h]
        map_smul' := fun _ _ ↦ by
          ext s; by_cases h : s (Fin.last m) = j <;> simp [h] }
    have hsplit : LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B (m + 1))
        ((coordComplexEquiv (m + 1)).symm (coordHodgeBasis τ (m + 1) f)) =
        smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B m)
            ((coordComplexEquiv m).symm (coordHodgeBasis τ m f'))) wlast := by
      have hdecomp : (coordComplexEquiv (m + 1)).symm (coordHodgeBasis τ (m + 1) f) =
          LinearMap.baseChange ℂ (inj 0) ((coordComplexEquiv m).symm (coordHodgeBasis τ m f')) +
          (if f (Fin.last m) then τ else starRingEnd ℂ τ) •
          LinearMap.baseChange ℂ (inj 1)
            ((coordComplexEquiv m).symm (coordHodgeBasis τ m f')) := by
        apply (coordComplexEquiv (m + 1)).injective
        have hbc : ∀ (j : Fin 2) (u : Complexification (CoordTensor m)),
            coordComplexEquiv (m + 1) (LinearMap.baseChange ℂ (inj j) u) =
              fun s ↦ if s (Fin.last m) = j then coordComplexEquiv m u (fun i ↦ s i.castSucc)
                else 0 := fun j u ↦ by
          induction u using TensorProduct.inductionOn with
          | add a b ha hb =>
            rw [map_add, map_add, map_add, ha, hb]
            ext s; by_cases h : s (Fin.last m) = j <;> simp [h]
          | tmul z c =>
            rw [LinearMap.baseChange_tmul]
            ext s; simp only [coordComplexEquiv_tmul, inj, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases h : s (Fin.last m) = j <;> simp [h]
        rw [LinearEquiv.apply_symm_apply, map_add, map_smul, hbc 0, hbc 1,
          LinearEquiv.apply_symm_apply]
        ext s
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordHodgeBasis, f']
        rw [Fin.prod_univ_castSucc]
        rcases fin2_eq_zero_or_one (s (Fin.last m)) with hlast | hlast
        · simp [hlast]
        · simp [hlast, mul_comm]
      rw [hdecomp, map_add, map_smul]
      dsimp only [wlast]
      rw [map_add, map_smul]
      have hterm : ∀ (j : Fin 2) (u : Complexification (CoordTensor m)),
          LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B (m + 1))
            (LinearMap.baseChange ℂ (inj j) u) =
          smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
            (LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B m) u)
            (complexificationMap _ (B j)) := fun j u ↦ by
        induction u using TensorProduct.inductionOn with
        | add a b ha hb =>
          simp only [map_add, LinearMap.add_apply, ha, hb]; rfl
        | tmul z c =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          have hce : smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
              (z ⊗ₜ[ℚ] ellipticAllOnesMap toSpecE B m c) ((1 : ℂ) ⊗ₜ[ℚ] B j) =
              (z * 1) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := m) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
                (ellipticAllOnesMap toSpecE B m c) (B j) := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          change _ = smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
            (z ⊗ₜ[ℚ] ellipticAllOnesMap toSpecE B m c) ((1 : ℂ) ⊗ₜ[ℚ] B j)
          rw [hce, mul_one]
          congr 1
          rw [ellipticAllOnesMap_succ_apply]
          rcases fin2_eq_zero_or_one j with rfl | rfl
          · have hs0 : (fun s : Fin m → Fin 2 ↦ inj 0 c (Fin.snoc s 0)) = c := by
              funext s; simp [inj]
            have hs1 : (fun s : Fin m → Fin 2 ↦ inj 0 c (Fin.snoc s 1)) = 0 := by
              funext s; simp [inj]
            rw [hs0, hs1, LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply, add_zero]
          · have hs0 : (fun s : Fin m → Fin 2 ↦ inj 1 c (Fin.snoc s 0)) = 0 := by
              funext s; simp [inj]
            have hs1 : (fun s : Fin m → Fin 2 ↦ inj 1 c (Fin.snoc s 1)) = c := by
              funext s; simp [inj]
            rw [hs0, hs1, LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply, zero_add]
      rw [hterm 0, hterm 1]; rfl
    rw [hsplit]
    let p' : ℕ := (Finset.univ.filter (fun k : Fin m ↦ f' k = true)).card
    let rlast : ℤ := if f (Fin.last m) then 1 else 0
    have hcard : ((Finset.univ.filter (fun k : Fin (m + 1) ↦ f k = true)).card : ℤ) =
        (p' : ℤ) + rlast := by
      have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ f k = true) =
          (if f (Fin.last m) then insert (Fin.last m) else id)
            ((Finset.univ.filter (fun k : Fin m ↦ f' k = true)).map Fin.castSuccEmb) := by
        ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · cases hfl : f (Fin.last m) <;> simp [hfl]
        · cases hfl : f (Fin.last m) <;> simp [f']
      rw [hfilt]
      cases hfl : f (Fin.last m)
      · simp only [rlast, hfl, Bool.false_eq_true, ↓reduceIte, id_eq, Finset.card_map, add_zero, p']
      · simp only [rlast, hfl, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
        push_cast; ring
    rw [hcard, ellipticPow_hodgePiece_succ_eq toSpecE m (m + 1) ((p' : ℤ) + rlast)]
    refine Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (m + 1)))) (m + 1))) ⟨m, by omega⟩
      (Submodule.mem_iSup_of_mem
        (M := Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (m + 1)))) (m + 1))) (p' : ℤ) ?_)
    have hih := ellipticAllOnesMap_baseChange_hodgeBasis toSpecE B τ h1 h0 m f'
    have hstep : ∀ (k2 : ℕ) (hk2 : k2 = 1) (hsum : m + k2 = m + 1),
        smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m 1
          (LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B m)
            ((coordComplexEquiv m).symm (coordHodgeBasis τ m f'))) wlast ∈
        Submodule.span ℂ {z : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (m + 1)))) (m + 1)) |
          ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := m)
              (toSpecC := ellipticPowToSpecC toSpecE m) m).hodgePiece (p' : ℤ),
            ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                (toSpecC := toSpecE) k2).hodgePiece (((p' : ℤ) + rlast) - (p' : ℤ)),
              z = LinearMap.baseChange ℂ (cohomCast hsum)
                (smoothProjective_complexExternalProd (d₁ := m) (d₂ := 1)
                  (toSpecX := ellipticPowToSpecC toSpecE m) (toSpecY := toSpecE) m k2 x y)} := by
      rintro _ rfl hsum
      have hw_mem : wlast ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
          (toSpecC := toSpecE) 1).hodgePiece (((p' : ℤ) + rlast) - (p' : ℤ)) := by
        have hidx : ((p' : ℤ) + rlast) - (p' : ℤ) = rlast := by ring
        rw [hidx]
        cases hfl : f (Fin.last m)
        · dsimp only [wlast, rlast]; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
          rw [h0]
          exact Submodule.subset_span (M := Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
        · dsimp only [wlast, rlast]; simp only [hfl, ↓reduceIte]
          rw [h1]
          exact Submodule.subset_span (M := Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
      refine Submodule.subset_span ⟨_, hih, wlast, hw_mem, ?_⟩
      change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ)
        (M := RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE m) toSpecE)))
          (m + 1))) _
      rw [LinearMap.baseChange_id, LinearMap.id_apply]
    exact hstep ((m + 1) - m) (by omega) (by omega)

private lemma ellipticAllOnesMap_mem_hodgeClasses_iff {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 1 =
      Submodule.span ℂ {complexificationMap _ (B 0) + τ • complexificationMap _ (B 1)})
    (h0 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 0 =
      Submodule.span ℂ
        {complexificationMap _ (B 0) + (starRingEnd ℂ τ) • complexificationMap _ (B 1)})
    (r : ℕ) (c : CoordTensor (2 * r)) :
    ellipticAllOnesMap toSpecE B (2 * r) c ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * r)
          (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) r).hodgeClasses ↔
      c ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses := by
  classical
  let φ := ellipticAllOnesMap toSpecE B (2 * r)
  let φC := LinearMap.baseChange ℂ φ
  have hφC_inj : Function.Injective φC := by
    obtain ⟨g, hg⟩ := φ.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (ellipticAllOnesMap_injective toSpecE B (2 * r)))
    intro x y hxy
    have h := congrArg (LinearMap.baseChange ℂ g) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
      LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
      LinearMap.baseChange_id, LinearMap.id_apply] at h
    exact h
  have hmap_piece : ∀ (p : ℤ) (u : Complexification (CoordTensor (2 * r))),
      u ∈ (coordEvenPureHodgeStructure τ hτ r).hodgePiece p →
      φC u ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * r)
        (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) (2 * r)).hodgePiece p := by
    intro p u hu
    have hu_eq : u = (coordComplexEquiv (2 * r)).symm (coordComplexEquiv (2 * r) u) :=
      ((coordComplexEquiv (2 * r)).symm_apply_apply u).symm
    have hu' : coordComplexEquiv (2 * r) u ∈ Submodule.span ℂ {w : CoordTensorC (2 * r) |
        ∃ f : Fin (2 * r) → Bool,
          ((Finset.univ.filter (fun k ↦ f k = true)).card : ℤ) = p ∧
          w = coordHodgeBasis τ (2 * r) f} := hu
    rw [hu_eq]
    refine Submodule.span_induction
      (p := fun w _ ↦ φC ((coordComplexEquiv (2 * r)).symm w) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * r)
          (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) (2 * r)).hodgePiece p)
      ?_ (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ a b ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ a b)
      (fun q _ _ a ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ q a) hu'
    rintro _ ⟨f, hf, rfl⟩
    rw [← hf]
    exact ellipticAllOnesMap_baseChange_hodgeBasis toSpecE B τ h1 h0 (2 * r) f
  constructor
  · intro hc
    let V := coordEvenPureHodgeStructure τ hτ r
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2 * r)
      (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) (2 * r)
    let φC' : Complexification V.carrier →ₗ[ℂ] Complexification H.carrier := φC
    let d1 := DirectSum.decompose V.hodgePiece
    let d2 := DirectSum.decomposeLinearEquiv H.hodgePiece
    let u : Complexification V.carrier := complexificationMap (CoordTensor (2 * r)) c
    have hfu : φC' u ∈ H.hodgePiece (r : ℤ) := hc
    have hshift : ∀ s : ℤ, φC' (d1 u s).val ∈ H.hodgePiece s :=
      fun s ↦ hmap_piece s (d1 u s).val (d1 u s).prop
    have htot : ∑ s ∈ (d1 u).support, φC' (d1 u s).val = φC' u := by
      have hsum : ∑ s ∈ (d1 u).support, (d1 u s).val = u :=
        DirectSum.sum_support_decompose V.hodgePiece u
      conv_rhs => rw [← hsum, map_sum]
    let g : ⨁ s : ℤ, H.hodgePiece s :=
      ∑ s ∈ (d1 u).support, DirectSum.of (fun t ↦ H.hodgePiece t) s ⟨φC' (d1 u s).val, hshift s⟩
    have hg1 : g = DirectSum.of (fun t ↦ H.hodgePiece t) (r : ℤ) ⟨φC' u, hfu⟩ := by
      have h1' : d2 (φC' u) = g := by
        rw [← htot, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact DirectSum.decompose_of_mem H.hodgePiece (hshift s)
      have h2' : d2 (φC' u) = DirectSum.of (fun t ↦ H.hodgePiece t) (r : ℤ) ⟨φC' u, hfu⟩ :=
        DirectSum.decompose_of_mem H.hodgePiece hfu
      exact h1'.symm.trans h2'
    have hcomp0 : ∀ s ∈ (d1 u).support, s ≠ (r : ℤ) → (d1 u s).val = 0 := by
      intro s hs hsr
      have hgs := congrArg (fun z ↦ (z s).val) hg1
      rw [DirectSum.of_eq_of_ne _ _ _ hsr] at hgs
      dsimp only [g] at hgs
      rw [directSum_finset_sum_apply, Submodule.coe_sum, Finset.sum_eq_single s] at hgs
      · rw [DirectSum.of_eq_same] at hgs
        exact hφC_inj (hgs.trans (map_zero φC').symm)
      · intro s' _ hs's
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hs's)]; rfl
      · intro h; exact absurd hs h
    change u ∈ V.hodgePiece (r : ℤ)
    rw [← DirectSum.sum_support_decompose V.hodgePiece u]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    by_cases hsr : s = (r : ℤ)
    · rw [hsr]; exact (d1 u (r : ℤ)).prop
    · rw [hcomp0 s hs hsr]; exact Submodule.zero_mem _
  · intro hc
    exact hmap_piece (r : ℤ) (complexificationMap _ c) hc

private lemma ellipticPowAdjSwap_pullback_allOnes {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) (i : ℕ) :
    ∀ (m : ℕ) (c : CoordTensor (i + 2 + m)),
      smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) (i + 2 + m)
        (ellipticAllOnesMap toSpecE B (i + 2 + m) c) =
      -(ellipticAllOnesMap toSpecE B (i + 2 + m)
        (coordPermAct (i + 2 + m) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c))
  | 0, c => by
    change smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE)
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          toSpecE)
        (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
        (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) ((i + 1) + 1)
        (ellipticAllOnesMap toSpecE B ((i + 1) + 1) c) =
      -(ellipticAllOnesMap toSpecE B ((i + 1) + 1)
        (coordPermAct ((i + 1) + 1) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c))
    rw [ellipticAllOnesMap_succ_succ_apply, ellipticAllOnesMap_succ_succ_apply]
    have hsw : ∀ (a b : Fin 2),
        smoothProjective_pullback (d₁ := (i + 1) + 1) (d₂ := (i + 1) + 1)
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE)
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            toSpecE)
          (prodSwapLastTwo (ellipticPowToSpecC toSpecE i) toSpecE)
          (prodSwapLastTwo_comm (ellipticPowToSpecC toSpecE i) toSpecE) ((i + 1) + 1)
          (smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
            (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
            (toSpecY := toSpecE) (i + 1) 1
            (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE) i 1
              (ellipticAllOnesMap toSpecE B i
                (fun s ↦ c (Fin.snoc (Fin.snoc s a) b))) (B a)) (B b)) =
        -(smoothProjective_externalProd (d₁ := i + 1) (d₂ := 1)
          (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE i) toSpecE)
          (toSpecY := toSpecE) (i + 1) 1
          (smoothProjective_externalProd (d₁ := i) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE i) (toSpecY := toSpecE) i 1
            (ellipticAllOnesMap toSpecE B i
              (fun s ↦ c (Fin.snoc (Fin.snoc s a) b))) (B b)) (B a)) := fun a b ↦ by
      have h := prodSwapLastTwo_pullback_tripleExt (dA := i)
        (ellipticPowToSpecC toSpecE i) toSpecE i 1 1
        (ellipticAllOnesMap toSpecE B i (fun s ↦ c (Fin.snoc (Fin.snoc s a) b))) (B a) (B b)
      have hsign : ((-1 : ℚ) ^ (1 * 1)) = -1 := by norm_num
      rw [hsign, neg_one_smul] at h
      exact h
    simp only [map_add, LinearMap.add_apply]
    rw [hsw 0 0, hsw 1 0, hsw 0 1, hsw 1 1]
    have hswap_snoc : ∀ (a b : Fin 2) (s : Fin i → Fin 2),
        coordPermAct (i + 2) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
          (Fin.snoc (Fin.snoc s b) a) = c (Fin.snoc (Fin.snoc s a) b) := fun a b s ↦ by
      rw [coordPermAct_apply]
      congr 1; funext k
      simp only [Function.comp_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have h : Fin.last (i + 1) = (⟨i + 1, by omega⟩ : Fin (i + 2)) := rfl
        have h' : (⟨i, by omega⟩ : Fin (i + 2)) = (Fin.last i).castSucc := rfl
        rw [h, Equiv.swap_apply_right, ← h, Fin.snoc_last, h', Fin.snoc_castSucc, Fin.snoc_last]
      · refine Fin.lastCases ?_ (fun l ↦ ?_) j
        · have h : (Fin.last i).castSucc = (⟨i, by omega⟩ : Fin (i + 2)) := rfl
          have h' : (⟨i + 1, by omega⟩ : Fin (i + 2)) = Fin.last (i + 1) := rfl
          rw [h, Equiv.swap_apply_left, h', Fin.snoc_last, ← h, Fin.snoc_castSucc, Fin.snoc_last]
        · have h1 : l.castSucc.castSucc ≠ (⟨i, by omega⟩ : Fin (i + 2)) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : l.castSucc.castSucc ≠ (⟨i + 1, by omega⟩ : Fin (i + 2)) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
    have h00 : (fun s ↦ coordPermAct (i + 2) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
        (Fin.snoc (Fin.snoc s 0) 0)) = fun s ↦ c (Fin.snoc (Fin.snoc s 0) 0) :=
      funext (hswap_snoc 0 0)
    have h01 : (fun s ↦ coordPermAct (i + 2) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
        (Fin.snoc (Fin.snoc s 0) 1)) = fun s ↦ c (Fin.snoc (Fin.snoc s 1) 0) :=
      funext (hswap_snoc 1 0)
    have h10 : (fun s ↦ coordPermAct (i + 2) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
        (Fin.snoc (Fin.snoc s 1) 0)) = fun s ↦ c (Fin.snoc (Fin.snoc s 0) 1) :=
      funext (hswap_snoc 0 1)
    have h11 : (fun s ↦ coordPermAct (i + 2) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
        (Fin.snoc (Fin.snoc s 1) 1)) = fun s ↦ c (Fin.snoc (Fin.snoc s 1) 1) :=
      funext (hswap_snoc 1 1)
    rw [h00, h01, h10, h11]; abel
  | m + 1, c => by
    change smoothProjective_pullback (d₁ := (i + 2 + m) + 1) (d₂ := (i + 2 + m) + 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
        (toSpecY := fiberProdToSpecC (ellipticPowToSpecC toSpecE (i + 2 + m)) toSpecE)
        (fiberProdMap (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
          (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE))
        (fiberProdMap_comm (ellipticPowAdjSwap toSpecE i m) (𝟙 E)
          (ellipticPowAdjSwap_comm toSpecE i m) (Category.id_comp toSpecE))
        ((i + 2 + m) + 1) (ellipticAllOnesMap toSpecE B ((i + 2 + m) + 1) c) =
      -(ellipticAllOnesMap toSpecE B ((i + 2 + m) + 1)
        (coordPermAct ((i + 2 + m) + 1) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c))
    rw [ellipticAllOnesMap_succ_apply, ellipticAllOnesMap_succ_apply]
    rw [map_add, pullback_fiberProdMapLeft_externalProd (d₁ := i + 2 + m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m),
      pullback_fiberProdMapLeft_externalProd (d₁ := i + 2 + m) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (toSpecY := toSpecE)
        (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m),
      ellipticPowAdjSwap_pullback_allOnes toSpecE B i m,
      ellipticPowAdjSwap_pullback_allOnes toSpecE B i m,
      map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply]
    have hsn : ∀ (a : Fin 2),
        coordPermAct (i + 2 + m) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
          (fun s ↦ c (Fin.snoc s a)) =
        fun s ↦ coordPermAct (i + 2 + m + 1) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) c
          (Fin.snoc s a) := fun a ↦ by
      funext s; simp only [coordPermAct_apply]
      congr 1; funext k
      simp only [Function.comp_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have h1 : Fin.last (i + 2 + m) ≠ (⟨i, by omega⟩ : Fin (i + 2 + m + 1)) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : Fin.last (i + 2 + m) ≠ (⟨i + 1, by omega⟩ : Fin (i + 2 + m + 1)) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Fin.snoc_last, show (Fin.last ((i + 2).add m) : Fin (i + 2 + m + 1)) =
            Fin.last (i + 2 + m) from rfl, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.snoc_last]
      · rw [Fin.snoc_castSucc, Function.comp_apply]
        have hadd : (i + 2).add m = i + 2 + m := rfl
        by_cases h1 : j = ⟨i, by rw [hadd]; omega⟩
        · subst h1
          have h' : (⟨i, by omega⟩ : Fin (i + 2 + m)).castSucc = ⟨i, by omega⟩ := rfl
          rw [h', Equiv.swap_apply_left, Equiv.swap_apply_left]
          exact (Fin.snoc_castSucc (α := fun _ ↦ Fin 2) a s ⟨i + 1, by omega⟩).symm
        · by_cases h2 : j = ⟨i + 1, by rw [hadd]; omega⟩
          · subst h2
            have h' : (⟨i + 1, by omega⟩ : Fin (i + 2 + m)).castSucc = ⟨i + 1, by omega⟩ := rfl
            rw [h', Equiv.swap_apply_right, Equiv.swap_apply_right]
            exact (Fin.snoc_castSucc (α := fun _ ↦ Fin 2) a s ⟨i, by omega⟩).symm
          · have h1' : j.castSucc ≠ (⟨i, by omega⟩ : Fin (i + 2 + m + 1)) :=
              fun h ↦ h1 (Fin.ext (by have := congrArg Fin.val h; simpa using this))
            have h2' : j.castSucc ≠ (⟨i + 1, by omega⟩ : Fin (i + 2 + m + 1)) :=
              fun h ↦ h2 (Fin.ext (by have := congrArg Fin.val h; simpa using this))
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
              Fin.snoc_castSucc]
    rw [hsn 0, hsn 1]; abel

/-- Helper: Any transposition `(a, b)` (`a < b`), expressed as a composition of adjacent transpositions,
transfers preservation of `Alg` and `N^c_sm` on `CoordTensor m`. -/
private lemma ellipticAllOnes_perm_preserves_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (r : ℕ) (σ : Equiv.Perm (Fin (2 * r))) (c : CoordTensor (2 * r)) :
    (ellipticAllOnesMap toSpecE B (2 * r) c ∈
        canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r →
      ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) σ c) ∈
        canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r) ∧
    (∀ ch : ℕ, ellipticAllOnesMap toSpecE B (2 * r) c ∈
        smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)) →
      ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) σ c) ∈
        smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r))) := by
  have hadj : ∀ (i : ℕ) (hi : i + 1 < 2 * r) (x : CoordTensor (2 * r)),
      (ellipticAllOnesMap toSpecE B (2 * r) x ∈
          canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r →
        ellipticAllOnesMap toSpecE B (2 * r)
          (coordPermAct (2 * r) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) x) ∈
          canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r) ∧
      (∀ ch : ℕ, ellipticAllOnesMap toSpecE B (2 * r) x ∈
          smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)) →
        ellipticAllOnesMap toSpecE B (2 * r)
          (coordPermAct (2 * r) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) x) ∈
          smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r))) := by
    intro i hi x
    let m : ℕ := 2 * r - (i + 2)
    have hm : i + 2 + m = 2 * r := by omega
    have haux : ∀ (n : ℕ) (hn : i + 2 + m = n) (h2r : n = 2 * r) (y : CoordTensor n),
        (cohomCast h2r (ellipticAllOnesMap toSpecE B n y) ∈
            canonicalAlgebraicClasses n (ellipticPowToSpecC toSpecE n) r →
          cohomCast h2r (ellipticAllOnesMap toSpecE B n
            (coordPermAct n (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) y)) ∈
            canonicalAlgebraicClasses n (ellipticPowToSpecC toSpecE n) r) ∧
        (∀ ch : ℕ, cohomCast h2r (ellipticAllOnesMap toSpecE B n y) ∈
            smoothConiveauSubspace ch n r (ellipticPowToSpecC toSpecE n) →
          cohomCast h2r (ellipticAllOnesMap toSpecE B n
            (coordPermAct n (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) y)) ∈
            smoothConiveauSubspace ch n r (ellipticPowToSpecC toSpecE n)) := by
      rintro _ rfl h2r y
      have hsw := ellipticPowAdjSwap_pullback_allOnes toSpecE B i m y
      have hneg : ∀ {W : Submodule ℚ (RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * r))}
          {z : RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * r)},
          -z ∈ W → z ∈ W := fun hz ↦ by simpa using Submodule.neg_mem _ hz
      have hpb_eq : smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
          (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) (2 * r)
          (cohomCast h2r (ellipticAllOnesMap toSpecE B (i + 2 + m) y)) =
          -(cohomCast h2r (ellipticAllOnesMap toSpecE B (i + 2 + m)
            (coordPermAct (i + 2 + m) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) y))) := by
        have hpb_c : ∀ {k1 k2 : ℕ} (hk : k1 = k2)
            (z : RationalSingularCohomology
              (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) k1),
            smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
              (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) k2
              (cohomCast hk z) =
            cohomCast hk (smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m)
              (ellipticPowAdjSwap toSpecE i m) (ellipticPowAdjSwap_comm toSpecE i m) k1 z) := by
          rintro _ _ rfl _; rfl
        rw [hpb_c h2r, hsw, map_neg]
      have hpres := ellipticPowAdjSwap_preserves_alg_and_coniveau toSpecE i m r
        (cohomCast h2r (ellipticAllOnesMap toSpecE B (i + 2 + m) y))
      rw [hpb_eq] at hpres
      exact ⟨fun hAlg ↦ hneg (hpres.1 hAlg), fun ch hCon ↦ hneg (hpres.2 ch hCon)⟩
    exact haux (2 * r) hm rfl x
  have hswap_lt : ∀ (d : ℕ) (a b : Fin (2 * r)), a.val + d = b.val →
      ∀ x : CoordTensor (2 * r),
        (ellipticAllOnesMap toSpecE B (2 * r) x ∈
            canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r →
          ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) (Equiv.swap a b) x) ∈
            canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r) ∧
        (∀ ch : ℕ, ellipticAllOnesMap toSpecE B (2 * r) x ∈
            smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)) →
          ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) (Equiv.swap a b) x) ∈
            smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r))) := by
    intro d
    induction d with
    | zero =>
      intro a b hab x
      have h : a = b := Fin.ext (by omega)
      subst h
      have h1 : Equiv.swap a a = 1 := Equiv.swap_self a
      rw [h1, coordPermAct_one, LinearMap.id_apply]
      exact ⟨id, fun _ ↦ id⟩
    | succ d ih =>
      intro a b hab x
      by_cases hd0 : d = 0
      · subst hd0
        have hb_lt : a.val + 1 < 2 * r := by have := b.isLt; omega
        have hsw : Equiv.swap a b = Equiv.swap ⟨a.val, a.isLt⟩ ⟨a.val + 1, hb_lt⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hsw]
        exact hadj a.val hb_lt x
      · let mid : Fin (2 * r) := ⟨a.val + 1, by have := b.isLt; omega⟩
        have hdecomp : Equiv.swap a b =
            Equiv.swap a mid * Equiv.swap mid b * Equiv.swap a mid := by
          ext k
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have hne_ab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
          have hne_am : a ≠ mid := fun h ↦ by have := congrArg Fin.val h; dsimp [mid] at this; omega
          have hne_mb : mid ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [mid] at this; omega
          by_cases hka : k = a
          · subst hka; rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_mb.symm]
          · by_cases hkm : k = mid
            · subst hkm; rw [Equiv.swap_apply_of_ne_of_ne hne_am.symm hne_mb,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_am hne_ab,
                Equiv.swap_apply_left]
            · by_cases hkb : k = b
              · subst hkb; rw [Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_mb.symm, Equiv.swap_apply_right,
                  Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
                  Equiv.swap_apply_of_ne_of_ne hka hkm,
                  Equiv.swap_apply_of_ne_of_ne hkm hkb,
                  Equiv.swap_apply_of_ne_of_ne hka hkm]
        rw [hdecomp, coordPermAct_mul, coordPermAct_mul, LinearMap.comp_apply, LinearMap.comp_apply]
        have h1 := hadj a.val (by omega) x
        have h2 := ih mid b (show (a.val + 1) + d = b.val by omega)
          (coordPermAct (2 * r) (Equiv.swap a mid) x)
        have h3 := hadj a.val (by omega)
          (coordPermAct (2 * r) (Equiv.swap mid b) (coordPermAct (2 * r) (Equiv.swap a mid) x))
        exact ⟨fun hA ↦ h3.1 (h2.1 (h1.1 hA)), fun ch hC ↦ h3.2 ch (h2.2 ch (h1.2 ch hC))⟩
  have hswap : ∀ (a b : Fin (2 * r)) (x : CoordTensor (2 * r)),
      (ellipticAllOnesMap toSpecE B (2 * r) x ∈
          canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r →
        ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) (Equiv.swap a b) x) ∈
          canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r) ∧
      (∀ ch : ℕ, ellipticAllOnesMap toSpecE B (2 * r) x ∈
          smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)) →
        ellipticAllOnesMap toSpecE B (2 * r) (coordPermAct (2 * r) (Equiv.swap a b) x) ∈
          smoothConiveauSubspace ch (2 * r) r (ellipticPowToSpecC toSpecE (2 * r))) := by
    intro a b x
    by_cases hle : a.val ≤ b.val
    · exact hswap_lt (b.val - a.val) a b (by omega) x
    · rw [Equiv.swap_comm]
      exact hswap_lt (a.val - b.val) b a (by omega) x
  induction σ using Equiv.Perm.swap_induction_on generalizing c with
  | one => rw [coordPermAct_one, LinearMap.id_apply]; exact ⟨id, fun _ ↦ id⟩
  | swap_mul f a b _ ih =>
    rw [coordPermAct_mul, LinearMap.comp_apply]
    have h1 := ih c
    have h2 := hswap a b (coordPermAct (2 * r) f c)
    exact ⟨fun hA ↦ h2.1 (h1.1 hA), fun ch hC ↦ h2.2 ch (h1.2 ch hC)⟩

/-- Helper: The exterior product on `E × E` of a Hodge class in `CoordTensor 2` lies in `Hdg¹(E × E)`
and `Alg¹(E × E)`. -/
private lemma ellipticAllOnes_pairEE_hodge_and_alg {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 1 =
      Submodule.span ℂ {complexificationMap _ (B 0) + τ • complexificationMap _ (B 1)})
    (h0 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 0 =
      Submodule.span ℂ
        {complexificationMap _ (B 0) + (starRingEnd ℂ τ) • complexificationMap _ (B 1)})
    (v : CoordTensor 2)
    (hv : v ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses) :
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let pairEE : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2 :=
      v ![0, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 0) +
      v ![0, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 1) +
      v ![1, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 0) +
      v ![1, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 1)
    pairEE ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
      (toSpecC := toSpecEE) 1).hodgeClasses ∧
    pairEE ∈ canonicalAlgebraicClasses (1 + 1) toSpecEE 1 := by
  intro toSpecEE pairEE
  have hpair_hdg : pairEE ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
      (toSpecC := toSpecEE) 1).hodgeClasses := by
    let φ : ((Fin 2 → Fin 2) → ℂ) →ₗ[ℂ]
        Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2) :=
      { toFun := fun g ↦
          g ![0, 0] • smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
            (complexificationMap _ (B 0)) (complexificationMap _ (B 0)) +
          g ![0, 1] • smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
            (complexificationMap _ (B 0)) (complexificationMap _ (B 1)) +
          g ![1, 0] • smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
            (complexificationMap _ (B 1)) (complexificationMap _ (B 0)) +
          g ![1, 1] • smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
            (complexificationMap _ (B 1)) (complexificationMap _ (B 1))
        map_add' := fun g₁ g₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun c g ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
    have hce : ∀ a b : Fin 2,
        complexificationMap (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B a) (B b)) =
        smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
          (complexificationMap _ (B a)) (complexificationMap _ (B b)) := fun a b ↦ by
      change (1 : ℂ) ⊗ₜ[ℚ] _ = _
      have h1' : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1
          ((1 : ℂ) ⊗ₜ[ℚ] B a) ((1 : ℂ) ⊗ₜ[ℚ] B b) =
          ((1 : ℂ) * 1) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B a) (B b) := by
        dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
          LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
        exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
      rw [one_mul] at h1'; exact h1'.symm
    have hφ_v : φ (coordComplexEquiv 2 (complexificationMap (CoordTensor 2) v)) =
        complexificationMap _ pairEE := by
      have hcc : ∀ s : Fin 2 → Fin 2,
          coordComplexEquiv 2 (complexificationMap (CoordTensor 2) v) s = (v s : ℂ) := by
        intro s; change coordComplexEquiv 2 ((1 : ℂ) ⊗ₜ[ℚ] v) s = (v s : ℂ)
        rw [coordComplexEquiv_tmul, one_mul]
      have hrat : ∀ (q : ℚ) (x : RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecEE)) 2),
          complexificationMap _ (q • x) = (q : ℂ) • complexificationMap _ x := fun q x ↦ by
        change (1 : ℂ) ⊗ₜ[ℚ] (q • x) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] x)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, pairEE]
      simp only [hcc, map_add, hrat, hce]
    change complexificationMap _ pairEE ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
        (toSpecC := toSpecEE) 2).hodgePiece 1
    rw [← hφ_v]
    have hv_span : coordComplexEquiv 2 (complexificationMap (CoordTensor 2) v) ∈
        Submodule.span ℂ {w : (Fin 2 → Fin 2) → ℂ | ∃ f : Fin 2 → Bool,
          ((Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card : ℤ) = 1 ∧
          w = coordHodgeBasis τ 2 f} := hv
    refine Submodule.span_induction
      (p := fun g _ ↦ φ g ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
        (toSpecC := toSpecEE) 2).hodgePiece 1)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv_span
    rintro _ ⟨f, hf_card, rfl⟩
    let τ0 : ℂ := if f 0 then τ else starRingEnd ℂ τ
    let τ1 : ℂ := if f 1 then τ else starRingEnd ℂ τ
    let w0 := complexificationMap _ (B 0) + τ0 • complexificationMap _ (B 1)
    let w1 := complexificationMap _ (B 0) + τ1 • complexificationMap _ (B 1)
    have hφ_f : φ (coordHodgeBasis τ 2 f) =
        smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 w0 w1 := by
      have hb : ∀ a b : Fin 2, coordHodgeBasis τ 2 f ![a, b] =
          (if a = 0 then 1 else τ0) * (if b = 0 then 1 else τ1) := fun a b ↦ by
        dsimp only [coordHodgeBasis, τ0, τ1]
        rw [Fin.prod_univ_two]; rfl
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, w0, w1]
      simp only [hb, ↓reduceIte, one_ne_zero, one_mul, mul_one, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      module
    rw [hφ_f]
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) (k := 2) (r := 1)]
    let r0 : ℤ := if f 0 then 1 else 0
    let r1 : ℤ := if f 1 then 1 else 0
    have hr_sum : r0 + r1 = 1 := by
      have hfc : (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card = 1 := by omega
      have h2 : (Finset.univ.filter (fun k : Fin 2 ↦ f k = true)).card =
          (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_two]
      dsimp only [r0, r1]; cases hf0 : f 0 <;> cases hf1 : f 1 <;> simp_all
    have hw0 : w0 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece r0 := by
      cases hf0 : f 0 <;> dsimp only [w0, τ0, r0] <;>
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      · rw [h0]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
      · rw [h1]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
    have hw1 : w1 ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece (1 - r0) := by
      have heq : 1 - r0 = r1 := by omega
      rw [heq]
      cases hf1 : f 1 <;> dsimp only [w1, τ1, r1] <;>
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
      · rw [h0]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
      · rw [h1]; exact Submodule.subset_span (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) rfl
    refine Submodule.mem_iSup_of_mem
      (M := Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2))
      ⟨1, by omega⟩
      (Submodule.mem_iSup_of_mem
        (M := Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2)) r0
        (Submodule.subset_span ⟨w0, hw0, w1, hw1, ?_⟩))
    change _ = LinearMap.baseChange ℂ (LinearMap.id (R := ℚ)
      (M := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2)) _
    rw [LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  exact ⟨hpair_hdg, clay_lefschetz_one_one_unconditional (1 + 1) toSpecEE pairEE hpair_hdg⟩

/-- Helper: Pullback along `fiberProdAssoc` transforms the exterior product `ellipticAllOnesMap (2*r) ⊠ pairEE`
into an `ellipticAllOnesMap (2*(r+1))` class. -/
private lemma ellipticAllOnes_pairProd_assoc_pullback_eq {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (r : ℕ) (u : Fin (r + 1) → CoordTensor 2)
    [SmoothOfRelativeDimension ((2 * r + 1) + 1)
      (fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) (fiberProdToSpecC toSpecE toSpecE))] :
    let u_init : Fin r → CoordTensor 2 := fun j ↦ u j.castSucc
    let v : CoordTensor 2 := u (Fin.last r)
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let toSpecR := fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecEE
    let toSpecL := fiberProdToSpecC
      (fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecE) toSpecE
    let pairEE : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2 :=
      v ![0, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 0) +
      v ![0, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 1) +
      v ![1, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 0) +
      v ![1, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 1)
    smoothProjective_pullback (d₁ := (2 * r + 1) + 1) (d₂ := (2 * r + 1) + 1)
      (toSpecX := toSpecL) (toSpecY := toSpecR)
      (fiberProdAssoc (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (fiberProdAssoc_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE) (2 * (r + 1))
      (cohomCast (by omega : 2 * r + 2 = 2 * (r + 1))
        (smoothProjective_externalProd (d₁ := 2 * r) (d₂ := 1 + 1)
          (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecEE) (2 * r) 2
          (ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u_init)) pairEE)) =
      ellipticAllOnesMap toSpecE B ((2 * r + 1) + 1) (coordPairProd (r + 1) u) := by
  intro u_init v toSpecEE toSpecR toSpecL pairEE
  let x₀ := ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u_init)
  dsimp only [pairEE]
  simp only [map_add, map_smul]
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecR)) a),
      smoothProjective_pullback (d₁ := (2 * r + 1) + 1) (d₂ := (2 * r + 1) + 1)
        (toSpecX := toSpecL) (toSpecY := toSpecR)
        (fiberProdAssoc (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
        (fiberProdAssoc_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE) b
        (cohomCast hab z) =
      cohomCast hab (smoothProjective_pullback (d₁ := (2 * r + 1) + 1) (d₂ := (2 * r + 1) + 1)
        (toSpecX := toSpecL) (toSpecY := toSpecR)
        (fiberProdAssoc (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
        (fiberProdAssoc_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE) a z) := by
    rintro _ _ rfl _; rfl
  have hterm : ∀ (a b : Fin 2),
      smoothProjective_pullback (d₁ := (2 * r + 1) + 1) (d₂ := (2 * r + 1) + 1)
        (toSpecX := toSpecL) (toSpecY := toSpecR)
        (fiberProdAssoc (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
        (fiberProdAssoc_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
        (2 * (r + 1))
        (cohomCast (by omega : 2 * r + 2 = 2 * (r + 1))
          (smoothProjective_externalProd (d₁ := 2 * r) (d₂ := 1 + 1)
            (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecEE) (2 * r) 2
            x₀ (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B a) (B b)))) =
      smoothProjective_externalProd (d₁ := 2 * r + 1) (d₂ := 1)
        (toSpecX := fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecE)
        (toSpecY := toSpecE) (2 * r + 1) 1
        (smoothProjective_externalProd (d₁ := 2 * r) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecE) (2 * r) 1
          x₀ (B a)) (B b) := fun a b ↦ by
    rw [hpb_cast (by omega : 2 * r + 2 = 2 * (r + 1))]
    exact fiberProdAssoc_pullback_tripleExt (dA := 2 * r) (dB := 1) (dC := 1)
      (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE (2 * r) 1 1 x₀ (B a) (B b)
  rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  have hsucc2 := ellipticAllOnesMap_succ_succ_apply toSpecE B (2 * r) (coordPairProd (r + 1) u)
  have hfactor : ∀ (a b : Fin 2),
      (fun s : Fin (2 * r) → Fin 2 ↦
        coordPairProd (r + 1) u (Fin.snoc (Fin.snoc s a) b)) =
      v ![a, b] • coordPairProd r u_init := fun a b ↦ by
    funext s
    dsimp only [coordPairProd, Pi.smul_apply, smul_eq_mul, u_init, v]
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · congr 1; funext t; rcases fin2_eq_zero_or_one t with rfl | rfl
      · rw [show (⟨2 * (Fin.last r).val + (0 : Fin 2).val, by omega⟩ :
            Fin (2 * (r + 1))) = (Fin.last (2 * r)).castSucc from by ext; dsimp,
          Fin.snoc_castSucc]
        exact Fin.snoc_last (α := fun _ ↦ Fin 2) a s
      · rw [show (⟨2 * (Fin.last r).val + (1 : Fin 2).val, by omega⟩ :
            Fin (2 * (r + 1))) = Fin.last (2 * r + 1) from by ext; dsimp]
        exact Fin.snoc_last (α := fun _ ↦ Fin 2) b (Fin.snoc s a)
    · refine Finset.prod_congr rfl fun j _ ↦ congrArg (u j.castSucc) ?_
      funext t
      have hidx : (⟨2 * j.castSucc.val + t.val, by omega⟩ : Fin (2 * (r + 1))) =
          (⟨2 * j.val + t.val, by omega⟩ : Fin (2 * r)).castSucc.castSucc := by
        ext; dsimp
      rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [hfactor 0 0, hfactor 1 0, hfactor 0 1, hfactor 1 1] at hsucc2
  simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply] at hsucc2
  rw [hsucc2]; dsimp only [x₀]; abel

/-- Helper: The image of `coordPairProd r u` (`∀ j, u j ∈ Hdg¹`) under `ellipticAllOnesMap`
lies in `Alg^r(E^{2r})` for all `r : ℕ`; moreover, if `r ≥ 1` and `Hdg¹(E × E) ≤ N¹_sm`,
it lies in `N¹_sm H^{2r}(E^{2r})`! -/
private lemma ellipticAllOnes_pairProd_mem_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (B : Module.Basis (Fin 2) ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 1 =
      Submodule.span ℂ {complexificationMap _ (B 0) + τ • complexificationMap _ (B 1)})
    (h0 : (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      1).hodgePiece 0 =
      Submodule.span ℂ
        {complexificationMap _ (B 0) + (starRingEnd ℂ τ) • complexificationMap _ (B 1)}) :
    ∀ (r : ℕ) (u : Fin r → CoordTensor 2)
      (_ : ∀ j : Fin r, u j ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses),
      ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u) ∈
        canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r ∧
      (1 ≤ r →
        (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
          smoothConiveauSubspace 1 (1 + 1) 1 (fiberProdToSpecC toSpecE toSpecE) →
        ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u) ∈
          smoothConiveauSubspace 1 (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)))
  | 0, u, _ => by
    refine ⟨?_, fun hr ↦ by omega⟩
    have h0' := clayHodgeConjecture_of_dim_le_three_unconditional 0 (𝟙 SpecComplex.{u}) (by omega)
      0 (ellipticAllOnesMap toSpecE B 0 (coordPairProd 0 u))
    have hc0 : coordPairProd 0 u ∈ coordPairingSpan τ hτ 0 :=
      Submodule.subset_span ⟨1, Fin.elim0, fun j ↦ Fin.elim0 j, by
        ext s; simp [coordPermAct, coordPairProd]⟩
    rw [← coordTensorEven_hodge_eq_pairings τ hτ 0] at hc0
    exact h0' ((ellipticAllOnesMap_mem_hodgeClasses_iff toSpecE B τ hτ h1 h0 0 _).mpr hc0)
  | r + 1, u, hu => by
    let u_init : Fin r → CoordTensor 2 := fun j ↦ u j.castSucc
    have hu_init : ∀ j : Fin r, u_init j ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses :=
      fun j ↦ hu j.castSucc
    have ih := ellipticAllOnes_pairProd_mem_alg_and_coniveau toSpecE B τ hτ h1 h0 r u_init hu_init
    let v : CoordTensor 2 := u (Fin.last r)
    have hv : v ∈ (coordEvenPureHodgeStructure τ hτ 1).hodgeClasses := hu (Fin.last r)
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let pairEE : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecEE)) 2 :=
      v ![0, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 0) +
      v ![0, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 0) (B 1) +
      v ![1, 0] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 0) +
      v ![1, 1] • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (B 1) (B 1)
    have hpair := ellipticAllOnes_pairEE_hodge_and_alg toSpecE B τ hτ h1 h0 v hv
    let toSpecR := fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecEE
    let toSpecL := fiberProdToSpecC
      (fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecE) toSpecE
    have hsmR : SmoothOfRelativeDimension ((2 * r + 1) + 1) toSpecR :=
      (Nat.add_assoc (2 * r) 1 1).symm ▸
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2 * r) (d₂ := 1 + 1)
    have hprod_eq := ellipticAllOnes_pairProd_assoc_pullback_eq toSpecE B r u
    have hpres := iso_pullback_preserves_alg_and_coniveau (d := (2 * r + 1) + 1)
      (toSpecX := toSpecL) (toSpecY := toSpecR)
      (fiberProdAssoc (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (fiberProdAssoc_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (fiberProdAssocInv (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (fiberProdAssocInv_comm (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (fiberProdAssoc_comp_inv _ _ _) (fiberProdAssocInv_comp _ _ _)
      (fiberProdAssoc_traceTop_pullback (dA := 2 * r) (dB := 1) (dC := 1)
        (ellipticPowToSpecC toSpecE (2 * r)) toSpecE toSpecE)
      (r + 1)
      (cohomCast (by omega : 2 * r + 2 = 2 * (r + 1))
        (smoothProjective_externalProd (d₁ := 2 * r) (d₂ := 1 + 1)
          (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecEE) (2 * r) 2
          (ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u_init)) pairEE))
    rw [hprod_eq] at hpres
    have hcastR : ∀ {a b : ℕ} (hab : a = b)
        (h₁ : SmoothOfRelativeDimension a toSpecR) (h₂ : SmoothOfRelativeDimension b toSpecR)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecR)) (2 * (r + 1))),
        (z ∈ @canonicalAlgebraicClasses _ a toSpecR h₁ _ (r + 1) →
         z ∈ @canonicalAlgebraicClasses _ b toSpecR h₂ _ (r + 1)) ∧
        (z ∈ @smoothConiveauSubspace _ 1 a (r + 1) toSpecR h₁ _ →
         z ∈ @smoothConiveauSubspace _ 1 b (r + 1) toSpecR h₂ _) := by
      rintro _ _ rfl h₁ h₂ _; rw [Subsingleton.elim h₂ h₁]; exact ⟨id, id⟩
    have hcastL : ∀ {a b : ℕ} (hab : a = b)
        (X₁ X₂ : Scheme.{u}) (f₁ : X₁ ⟶ SpecComplex.{u}) (f₂ : X₂ ⟶ SpecComplex.{u})
        (hX : X₁ = X₂) (hf : HEq f₁ f₂)
        (h₁ : SmoothOfRelativeDimension a f₁) (h₂ : SmoothOfRelativeDimension b f₂)
        (p₁ : IsProjectiveOverSpecC f₁) (p₂ : IsProjectiveOverSpecC f₂)
        (z₁ : RationalSingularCohomology (TopCat.of (ComplexPoints f₁)) (2 * (r + 1)))
        (z₂ : RationalSingularCohomology (TopCat.of (ComplexPoints f₂)) (2 * (r + 1)))
        (hz : HEq z₁ z₂),
        (z₁ ∈ @canonicalAlgebraicClasses _ a f₁ h₁ p₁ (r + 1) →
         z₂ ∈ @canonicalAlgebraicClasses _ b f₂ h₂ p₂ (r + 1)) ∧
        (z₁ ∈ @smoothConiveauSubspace _ 1 a (r + 1) f₁ h₁ p₁ →
         z₂ ∈ @smoothConiveauSubspace _ 1 b (r + 1) f₂ h₂ p₂) := by
      rintro _ _ rfl _ _ _ _ rfl hf h₁ h₂ p₁ p₂ z₁ z₂ hz
      cases eq_of_heq hf
      cases eq_of_heq hz
      rw [Subsingleton.elim h₂ h₁, Subsingleton.elim p₂ p₁]; exact ⟨id, id⟩
    have htr_z : HEq
        (ellipticAllOnesMap toSpecE B ((2 * r + 1) + 1) (coordPairProd (r + 1) u))
        (ellipticAllOnesMap toSpecE B (2 * (r + 1)) (coordPairProd (r + 1) u)) := by
      have haux : ∀ {a b : ℕ} (hab : a = b) (c₁ : CoordTensor a) (c₂ : CoordTensor b),
          HEq c₁ c₂ → HEq (ellipticAllOnesMap toSpecE B a c₁) (ellipticAllOnesMap toSpecE B b c₂) :=
        by rintro _ _ rfl _ _ hc; cases eq_of_heq hc; exact HEq.rfl
      exact haux (by omega : (2 * r + 1) + 1 = 2 * (r + 1)) _ _ HEq.rfl
    have htr_X : fiberProdSpecComplex
        (fiberProdToSpecC (ellipticPowToSpecC toSpecE (2 * r)) toSpecE) toSpecE =
        ellipticPowScheme toSpecE (2 * (r + 1)) := by
      change ellipticPowScheme toSpecE ((2 * r + 1) + 1) = ellipticPowScheme toSpecE (2 * (r + 1))
      exact congrArg (ellipticPowScheme toSpecE) (by omega)
    have htr_f : HEq toSpecL (ellipticPowToSpecC toSpecE (2 * (r + 1))) := by
      change HEq (ellipticPowToSpecC toSpecE ((2 * r + 1) + 1))
        (ellipticPowToSpecC toSpecE (2 * (r + 1)))
      have haux : ∀ {a b : ℕ} (hab : a = b),
          HEq (ellipticPowToSpecC toSpecE a) (ellipticPowToSpecC toSpecE b) := by
        rintro _ _ rfl; exact HEq.rfl
      exact haux (by omega)
    refine ⟨?_, fun _ hCon1 ↦ ?_⟩
    · have hex := externalProd_mem_canonicalAlgebraicClasses (d₁ := 2 * r) (d₂ := 1 + 1)
        (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecEE) (p := r) (q := 1)
        ih.1 hpair.2
      have hex' := (hcastR (by omega : 2 * r + (1 + 1) = (2 * r + 1) + 1)
        inferInstance hsmR _).1 hex
      exact (hcastL (by omega : (2 * r + 1) + 1 = 2 * (r + 1)) _ _ _ _ htr_X htr_f
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 2 * r + 1) (d₂ := 1))
        (instSmoothEllipticPow toSpecE (2 * (r + 1)))
        inferInstance (instProjectiveEllipticPow toSpecE (2 * (r + 1))) _ _ htr_z).1
        (hpres.1 hex')
    · have hpair_con : pairEE ∈ smoothConiveauSubspace 1 (1 + 1) 1 toSpecEE := hCon1 hpair.1
      have hex := externalProd_mem_smoothConiveau_right (c := 1) (d₁ := 2 * r) (d₂ := 1 + 1)
        (toSpecX := ellipticPowToSpecC toSpecE (2 * r)) (toSpecY := toSpecEE) (p := r) (q := 1)
        (by omega) (ellipticAllOnesMap toSpecE B (2 * r) (coordPairProd r u_init)) hpair_con
      have hex' := (hcastR (by omega : 2 * r + (1 + 1) = (2 * r + 1) + 1)
        inferInstance hsmR _).2 hex
      exact (hcastL (by omega : (2 * r + 1) + 1 = 2 * (r + 1)) _ _ _ _ htr_X htr_f
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 2 * r + 1) (d₂ := 1))
        (instSmoothEllipticPow toSpecE (2 * (r + 1)))
        inferInstance (instProjectiveEllipticPow toSpecE (2 * (r + 1))) _ _ htr_z).2
        (hpres.2 1 hex')

/-- In an effective pure Hodge structure of weight 1 with `dim_ℚ V = 2`, for every `ℚ`-basis `B`
there exists `τ ∈ ℂ \ ℝ` satisfying `V^{1,0} = ℂ · (B 0 + τ B 1)` and `V^{0,1} = ℂ · (B 0 + τ̄ B 1)`. -/
theorem weightOne_dimTwo_exists_tau_public (V : PureHodgeStructure.{u} 1)
    (heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥)
    (B : Module.Basis (Fin 2) ℚ V.carrier) :
    ∃ τ : ℂ, τ ≠ starRingEnd ℂ τ ∧
      V.hodgePiece 1 = Submodule.span ℂ
        {complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)} ∧
      V.hodgePiece 0 = Submodule.span ℂ
        {complexificationMap V.carrier (B 0) +
          (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)} := by
  let e0 := complexificationMap V.carrier (B 0)
  let e1 := complexificationMap V.carrier (B 1)
  have hcoord : ∀ z : Complexification V.carrier, ∃ α β : ℂ, z = α • e0 + β • e1 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      rcases ha with ⟨α₁, β₁, rfl⟩; rcases hb with ⟨α₂, β₂, rfl⟩
      refine ⟨α₁ + α₂, β₁ + β₂, ?_⟩; rw [add_smul, add_smul]; abel
    | tmul c v =>
      have hv := B.sum_repr v; rw [Fin.sum_univ_two] at hv
      refine ⟨c * (B.repr v 0 : ℂ), c * (B.repr v 1 : ℂ), ?_⟩
      calc c ⊗ₜ[ℚ] v = c ⊗ₜ[ℚ] (B.repr v 0 • B 0 + B.repr v 1 • B 1) := by rw [hv]
        _ = c ⊗ₜ[ℚ] (B.repr v 0 • B 0) + c ⊗ₜ[ℚ] (B.repr v 1 • B 1) := TensorProduct.tmul_add ..
        _ = (c * (B.repr v 0 : ℂ)) • e0 + (c * (B.repr v 1 : ℂ)) • e1 := by
            congr 1
            · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def]
              change ((B.repr v 0 : ℂ) * c) ⊗ₜ[ℚ] B 0 =
                (c * (B.repr v 0 : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] B 0)
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]
            · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def]
              change ((B.repr v 1 : ℂ) * c) ⊗ₜ[ℚ] B 1 =
                (c * (B.repr v 1 : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] B 1)
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]
  have hlin : ∀ α β : ℂ, α • e0 + β • e1 = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have hproj : ∀ j : Fin 2,
        (TensorProduct.rid ℚ ℂ) (LinearMap.baseChange ℂ (B.coord j) (α • e0 + β • e1)) = 0 :=
      fun j ↦ by rw [h, map_zero, map_zero]
    have h0 := hproj 0; have h1 := hproj 1
    simp only [e0, e1, map_add, map_smul, complexificationMap_apply, LinearMap.baseChange_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      TensorProduct.tmul_zero, smul_zero, add_zero, zero_add] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  have hdisj : Disjoint (V.hodgePiece 1) (V.hodgePiece 0) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V.isInternal).1.pairwiseDisjoint (by decide : (1 : ℤ) ≠ 0)
  have hsup : V.hodgePiece 1 ⊔ V.hodgePiece 0 = ⊤ := by
    rw [eq_top_iff, ← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V.isInternal).2]
    refine iSup_le fun r ↦ ?_
    by_cases h1 : r = 1
    · subst h1; exact le_sup_left
    by_cases h0 : r = 0
    · subst h0; exact le_sup_right
    · rw [heff r (by omega)]; exact bot_le
  have he1_not_h1 : e1 ∉ V.hodgePiece 1 := by
    intro hmem
    have hmem0 : e1 ∈ V.hodgePiece 0 := by
      have h := V.hodgeSymmetry 1 e1 hmem; rwa [complexificationConj_complexificationMap] at h
    have he10 : e1 = 0 := Submodule.disjoint_def.mp hdisj e1 hmem hmem0
    exact one_ne_zero (hlin 0 1 (by rw [zero_smul, zero_add, one_smul]; exact he10)).2
  have hne1 : V.hodgePiece 1 ≠ ⊥ := by
    intro hbot1
    have hbot0 : V.hodgePiece 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hx1 : complexificationConj V.carrier x ∈ V.hodgePiece 1 := V.hodgeSymmetry 0 x hx
      rw [hbot1, Submodule.mem_bot] at hx1
      have h := congrArg (complexificationConj V.carrier) hx1
      rwa [complexificationConj_involutive, map_zero] at h
    rw [hbot1, hbot0, bot_sup_eq] at hsup
    have he10 : e1 = 0 := (Submodule.mem_bot ℂ).mp (hsup.symm ▸ Submodule.mem_top)
    exact one_ne_zero (hlin 0 1 (by rw [zero_smul, zero_add, one_smul]; exact he10)).2
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  rcases hcoord v₁ with ⟨α, β, rfl⟩
  have hα_ne : α ≠ 0 := by
    intro hα0; subst hα0; rw [zero_smul, zero_add] at hv₁_mem hv₁_ne
    have hβ_ne : β ≠ 0 := fun hβ0 ↦ hv₁_ne (by rw [hβ0, zero_smul])
    have he1_mem : e1 ∈ V.hodgePiece 1 := by
      have h := Submodule.smul_mem (V.hodgePiece 1) β⁻¹ hv₁_mem
      rwa [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul] at h
    exact he1_not_h1 he1_mem
  let τ : ℂ := α⁻¹ * β
  let w₁ : Complexification V.carrier := e0 + τ • e1
  have hw₁_mem : w₁ ∈ V.hodgePiece 1 := by
    have h := Submodule.smul_mem (V.hodgePiece 1) α⁻¹ hv₁_mem
    have heq : α⁻¹ • (α • e0 + β • e1) = w₁ := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
    rwa [heq] at h
  have hconj_w : complexificationConj V.carrier w₁ = e0 + (starRingEnd ℂ τ) • e1 := by
    change complexificationConj V.carrier ((1 : ℂ) ⊗ₜ[ℚ] B 0 + τ • ((1 : ℂ) ⊗ₜ[ℚ] B 1)) =
      (1 : ℂ) ⊗ₜ[ℚ] B 0 + (starRingEnd ℂ τ) • ((1 : ℂ) ⊗ₜ[ℚ] B 1)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_add, complexificationConj_tmul,
      complexificationConj_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hτ_ne : τ ≠ starRingEnd ℂ τ := by
    intro heq
    have hw₁_0 : w₁ ∈ V.hodgePiece 0 := by
      have h := V.hodgeSymmetry 1 w₁ hw₁_mem; rwa [hconj_w, ← heq] at h
    have hw₁_zero : w₁ = 0 := Submodule.disjoint_def.mp hdisj w₁ hw₁_mem hw₁_0
    exact one_ne_zero (hlin 1 τ (by rw [one_smul]; exact hw₁_zero)).1
  have hspan1 : V.hodgePiece 1 = Submodule.span ℂ {w₁} := by
    apply le_antisymm
    · intro u hu; rcases hcoord u with ⟨γ, δ, rfl⟩
      have hdiff : (δ - γ * τ) • e1 ∈ V.hodgePiece 1 := by
        have h := Submodule.sub_mem (V.hodgePiece 1) hu (Submodule.smul_mem _ γ hw₁_mem)
        have heq : (γ • e0 + δ • e1) - γ • (e0 + τ • e1) = (δ - γ * τ) • e1 := by
          rw [smul_add, smul_smul, sub_smul]; abel
        rwa [heq] at h
      have hδ : δ - γ * τ = 0 := by
        by_contra hne
        have he1_m : e1 ∈ V.hodgePiece 1 := by
          have h := Submodule.smul_mem (V.hodgePiece 1) (δ - γ * τ)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact he1_not_h1 he1_m
      rw [Submodule.mem_span_singleton]; refine ⟨γ, ?_⟩
      dsimp only [w₁]; rw [smul_add, smul_smul, ← sub_eq_zero.mp hδ]
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem)
  have hspan0 : V.hodgePiece 0 = Submodule.span ℂ {e0 + (starRingEnd ℂ τ) • e1} := by
    apply le_antisymm
    · intro u hu
      have hu1 : complexificationConj V.carrier u ∈ V.hodgePiece 1 := V.hodgeSymmetry 0 u hu
      rw [hspan1, Submodule.mem_span_singleton] at hu1
      rcases hu1 with ⟨c, hc⟩
      rw [Submodule.mem_span_singleton]; refine ⟨starRingEnd ℂ c, ?_⟩
      have h1 := congrArg (complexificationConj V.carrier) hc
      rw [complexificationConj_involutive] at h1
      have hsm : ∀ y : Complexification V.carrier,
          complexificationConj V.carrier (c • y) =
            (starRingEnd ℂ c) • complexificationConj V.carrier y := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
        | tmul z v =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, complexificationConj_tmul, map_mul,
            complexificationConj_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      rw [hsm w₁, hconj_w] at h1; exact h1
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have h := V.hodgeSymmetry 1 w₁ hw₁_mem; rwa [hconj_w] at h
  exact ⟨τ, hτ_ne, hspan1, hspan0⟩

/-- **ALL-ONES KÜNNETH COMPONENT THEOREM (`ellipticAllOnes_hodge_mem_alg_and_coniveau`)**:
For every `r : ℕ`, **EVERY** Hodge class `α ∈ Hdg^r(E^{2r})` in the `(1, 1, …, 1)` Künneth component
on `E^{2r}` lies unconditionally in `Alg^r(E^{2r})`; moreover, if `r ≥ 1` and
`Hdg¹(E × E) ≤ N¹_sm H²(E × E)`, it lies in `N¹_sm H^{2r}(E^{2r})`! -/
theorem ellipticAllOnes_hodge_mem_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (r : ℕ)
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (2 * r)))) (2 * r)}
    (hRange : α ∈ LinearMap.range
      ((cohomCastEquiv (by simp : ∑ _ : Fin (2 * r), (1 : ℕ) = 2 * r)).toLinearMap.comp
        (ellipticKunnethMap toSpecE (2 * r) (fun _ ↦ 1))))
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * r)
      (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) r).hodgeClasses) :
    α ∈ canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r ∧
    (1 ≤ r →
      (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
       (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
         (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
         smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
      α ∈ smoothConiveauSubspace 1 (2 * r) r (ellipticPowToSpecC toSpecE (2 * r))) := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  have heff : ∀ s : ℤ, s < 0 ∨ 1 < s → V.hodgePiece s = ⊥ := fun s hs ↦ by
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
  let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
  obtain ⟨τ, hτ, h1, h0⟩ := weightOne_dimTwo_exists_tau_public V heff B
  rw [← ellipticAllOnesMap_range_eq_kunnethAllOnes toSpecE B (2 * r)] at hRange
  rcases hRange with ⟨c, rfl⟩
  have hc_hdg : c ∈ (coordEvenPureHodgeStructure τ hτ r).hodgeClasses :=
    (ellipticAllOnesMap_mem_hodgeClasses_iff toSpecE B τ hτ h1 h0 r c).mp hα
  rw [coordTensorEven_hodge_eq_pairings τ hτ r] at hc_hdg
  dsimp only [coordPairingSpan] at hc_hdg
  refine ⟨?_, fun hr hCon1 ↦ ?_⟩
  · refine Submodule.span_induction
      (p := fun w _ ↦ ellipticAllOnesMap toSpecE B (2 * r) w ∈
        canonicalAlgebraicClasses (2 * r) (ellipticPowToSpecC toSpecE (2 * r)) r)
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ a b ↦ by rw [map_add]; exact Submodule.add_mem _ a b)
      (fun q _ _ a ↦ by rw [map_smul]; exact Submodule.smul_mem _ q a) hc_hdg
    rintro _ ⟨σ, u, hu, rfl⟩
    exact (ellipticAllOnes_perm_preserves_alg_and_coniveau toSpecE B r σ _).1
      (ellipticAllOnes_pairProd_mem_alg_and_coniveau toSpecE B τ hτ h1 h0 r u hu).1
  · have hCon1' :
        (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
          smoothConiveauSubspace 1 (1 + 1) 1 (fiberProdToSpecC toSpecE toSpecE) := by
      have hcast2 : ∀ {a b : ℕ} (hab : a = b)
          (h₁ : SmoothOfRelativeDimension a (fiberProdToSpecC toSpecE toSpecE))
          (h₂ : SmoothOfRelativeDimension b (fiberProdToSpecC toSpecE toSpecE)),
          (@smoothProjective_canonicalPureHodgeStructureEven _ a
            (fiberProdToSpecC toSpecE toSpecE) h₁ _ 1).hodgeClasses ≤
            @smoothConiveauSubspace _ 1 a 1 (fiberProdToSpecC toSpecE toSpecE) h₁ _ →
          (@smoothProjective_canonicalPureHodgeStructureEven _ b
            (fiberProdToSpecC toSpecE toSpecE) h₂ _ 1).hodgeClasses ≤
            @smoothConiveauSubspace _ 1 b 1 (fiberProdToSpecC toSpecE toSpecE) h₂ _ := by
        rintro _ _ rfl h₁ h₂ h; rw [Subsingleton.elim h₂ h₁]; exact h
      exact hcast2 (a := 2) (b := 1 + 1) rfl
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1))
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hCon1
    refine Submodule.span_induction
      (p := fun w _ ↦ ellipticAllOnesMap toSpecE B (2 * r) w ∈
        smoothConiveauSubspace 1 (2 * r) r (ellipticPowToSpecC toSpecE (2 * r)))
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ a b ↦ by rw [map_add]; exact Submodule.add_mem _ a b)
      (fun q _ _ a ↦ by rw [map_smul]; exact Submodule.smul_mem _ q a) hc_hdg
    rintro _ ⟨σ, u, hu, rfl⟩
    exact (ellipticAllOnes_perm_preserves_alg_and_coniveau toSpecE B r σ _).2 1
      ((ellipticAllOnes_pairProd_mem_alg_and_coniveau toSpecE B τ hτ h1 h0 r u hu).2 hr hCon1')

end EllipticPowersGeometryAndSwaps

-- === SECTION 3: Unconditional `E^n` Clay Hodge in All Dimensions, Isogenous `A^n` & `DefectAlgebra = 0` ===

section EllipticAllPowersClayHodgeAndDefectZero

/-- Helper: Any `EllipticDegTensor` subtensor having some degree `> 2` is a `Subsingleton`
(since `E` is 1-dimensional, `H^m(E) = 0` for `m > 2`). -/
private lemma ellipticDegTensor_subsingleton_of_exists_gt_two {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∃ i : Fin n, 2 < f i) →
      Subsingleton (EllipticDegTensor toSpecE n f)
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, ⟨i, hi⟩ => by
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi
      have hsub : Subsingleton
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (f (Fin.last n))) :=
        smoothProjective_cohomology_subsingleton_of_gt (d := 1) (toSpecC := toSpecE)
          (m := f (Fin.last n)) (by omega)
      refine ⟨fun x y ↦ ?_⟩
      have hzero : ∀ z : EllipticDegTensor toSpecE (n + 1) f, z = 0 := fun z ↦ by
        induction z using ellipticDegTensor_inductionOn with
        | ht u v =>
          have hv : v = 0 := hsub.elim v 0
          rw [hv, TensorProduct.tmul_zero]
          rfl
        | ha z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [hzero x, hzero y]
    · intro j hi
      have hsub : Subsingleton (EllipticDegTensor toSpecE n (fun l ↦ f l.castSucc)) :=
        ellipticDegTensor_subsingleton_of_exists_gt_two toSpecE n (fun l ↦ f l.castSucc) ⟨j, hi⟩
      refine ⟨fun x y ↦ ?_⟩
      have hzero : ∀ z : EllipticDegTensor toSpecE (n + 1) f, z = 0 := fun z ↦ by
        induction z using ellipticDegTensor_inductionOn with
        | ht u v =>
          have hu : u = 0 := hsub.elim u 0
          rw [hu, TensorProduct.zero_tmul]
          rfl
        | ha z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [hzero x, hzero y]

/-- Helper: On the curve `E` (`d = 1`), `H^{2q}(E)` (`q ≤ 1`) has a pure `(q, q)`-Hodge structure
(`hodgePiece s = ⊥` for `s ≠ q`). -/
private lemma ellipticCurve_evenCohom_hodgePiece_eq_bot_of_ne {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    {q : ℕ} (hq : q ≤ 1) {s : ℤ} (hs : s ≠ (q : ℤ)) :
    (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
      (2 * q)).hodgePiece s = ⊥ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) (2 * q)
  have hneg : ∀ r : ℤ, r < 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]; rfl
  have hgt1 : ∀ r : ℤ, (1 : ℤ) < r → V.hodgePiece r = ⊥ := fun r hr ↦ by
    have hnat : 1 < r.toNat := by omega
    have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 1) (k := 2 * q)
      (r := r.toNat) (toSpecZ := toSpecE) (Or.inl hnat)
    have heq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rwa [heq] at hbot
  have hsym_kill : ∀ r : ℤ, V.hodgePiece ((2 * q : ℕ) - r) = ⊥ → V.hodgePiece r = ⊥ := by
    intro r hbot
    rw [Submodule.eq_bot_iff]; intro z hz
    have hzc := V.hodgeSymmetry r z hz
    rw [hbot, Submodule.mem_bot] at hzc
    have h1 := congrArg (complexificationConj V.carrier) hzc
    rwa [complexificationConj_involutive, map_zero] at h1
  have hq_cases : q = 0 ∨ q = 1 := by omega
  rcases hq_cases with rfl | rfl
  · by_cases hlt : s < 0
    · exact hneg s hlt
    · exact hsym_kill s (hneg _ (by omega))
  · by_cases hlt : s < 0
    · exact hneg s hlt
    by_cases hgt : (1 : ℤ) < s
    · exact hgt1 s hgt
    · exact hsym_kill s (hgt1 _ (by omega))

/-- Helper: On the curve `E` (`d = 1`), every class in `H^{2q}(E)` (`q ≤ 1`)
lies in `Alg^q(E)`; moreover, if `q = 1`, it lies in `N¹_sm H²(E)`! -/
private lemma ellipticCurve_evenCohom_mem_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    {q : ℕ} (hq : q ≤ 1)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q)) :
    v ∈ canonicalAlgebraicClasses 1 toSpecE q ∧
    (∀ hq1 : q = 1, cohomCast (by omega : 2 * q = 2 * 1) v ∈
      smoothConiveauSubspace 1 1 1 toSpecE) := by
  have hhdg : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
      (toSpecC := toSpecE) q).hodgeClasses := by
    let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) (2 * q)
    have htop : V.hodgePiece (q : ℤ) = ⊤ := by
      have hi := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        V.isInternal).2
      rw [eq_top_iff, ← hi]
      refine iSup_le fun s ↦ ?_
      by_cases hs : s = (q : ℤ)
      · subst hs; exact le_rfl
      · rw [ellipticCurve_evenCohom_hodgePiece_eq_bot_of_ne toSpecE hq hs]; exact bot_le
    change complexificationMap V.carrier v ∈ V.hodgePiece (q : ℤ)
    rw [htop]; trivial
  refine ⟨clayHodgeConjecture_of_dim_le_three_unconditional 1 toSpecE (by omega) q v hhdg, ?_⟩
  rintro rfl
  rw [topCohom_eq_smoothConiveauOne_unconditional (d := 1) (by omega) toSpecE]; trivial

/-- Helper: A single adjacent swap step (`i ↔ i + 1`) in dimension `i + 2 + m`. -/
private lemma ellipticPow_adjSwap_step {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (i m p : ℕ) (idx : EllipticDegIdx (i + 2 + m) (2 * p))
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * p))
    (hR : α ∈ LinearMap.range (ellipticKunnethIncl toSpecE (i + 2 + m) (2 * p) idx))
    (hH : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := i + 2 + m)
      (toSpecC := ellipticPowToSpecC toSpecE (i + 2 + m)) p).hodgeClasses) :
    let swF : Equiv.Perm (Fin (i + 2 + m)) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let idx' : EllipticDegIdx (i + 2 + m) (2 * p) :=
      ⟨fun j ↦ idx.val (swF j), by
        rw [Equiv.sum_comp swF (fun j ↦ (idx.val j).val)]; exact idx.prop⟩
    ∃ β : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (i + 2 + m)))) (2 * p),
      β ∈ LinearMap.range (ellipticKunnethIncl toSpecE (i + 2 + m) (2 * p) idx') ∧
      β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := i + 2 + m)
        (toSpecC := ellipticPowToSpecC toSpecE (i + 2 + m)) p).hodgeClasses ∧
      (β ∈ canonicalAlgebraicClasses (i + 2 + m) (ellipticPowToSpecC toSpecE (i + 2 + m)) p →
        α ∈ canonicalAlgebraicClasses (i + 2 + m) (ellipticPowToSpecC toSpecE (i + 2 + m)) p) ∧
      (β ∈ smoothConiveauSubspace 1 (i + 2 + m) p (ellipticPowToSpecC toSpecE (i + 2 + m)) →
        α ∈ smoothConiveauSubspace 1 (i + 2 + m) p (ellipticPowToSpecC toSpecE (i + 2 + m))) := by
  intro swF idx'
  let sw := ellipticPowAdjSwap toSpecE i m
  have hsw := ellipticPowAdjSwap_comm toSpecE i m
  let β := smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m) sw hsw (2 * p) α
  have hback : smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m) sw hsw (2 * p) β =
      α := by
    dsimp only [β]
    rw [← smoothProjective_pullback_comp (d₁ := i + 2 + m) (d₂ := i + 2 + m) (d₃ := i + 2 + m)
      sw hsw sw hsw (by rw [Category.assoc, hsw, hsw])]
    have hcongr : ∀ (g : ellipticPowScheme toSpecE (i + 2 + m) ⟶
          ellipticPowScheme toSpecE (i + 2 + m))
        (hg : g ≫ ellipticPowToSpecC toSpecE (i + 2 + m) =
          ellipticPowToSpecC toSpecE (i + 2 + m)),
        g = 𝟙 _ →
        smoothProjective_pullback (d₁ := i + 2 + m) (d₂ := i + 2 + m) g hg (2 * p) α = α := by
      rintro _ _ rfl
      exact smoothProjective_pullback_id (d := i + 2 + m)
        (toSpecX := ellipticPowToSpecC toSpecE (i + 2 + m)) (2 * p) α
    exact hcongr (sw ≫ sw) _ (ellipticPowAdjSwap_comp_self toSpecE i m)
  rcases hR with ⟨t, rfl⟩
  have hβ_R := ellipticPowAdjSwap_pullback_mem_range toSpecE i m (2 * p) idx t
  have hβ_H : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := i + 2 + m)
      (toSpecC := ellipticPowToSpecC toSpecE (i + 2 + m)) p).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := i + 2 + m) (d₂ := i + 2 + m) sw hsw p hH
  have hpres := ellipticPowAdjSwap_preserves_alg_and_coniveau toSpecE i m p β
  rw [hback] at hpres
  exact ⟨β, hβ_R, hβ_H, hpres.1, hpres.2 1⟩

/-- Helper: A single adjacent swap step for `i + 1 < d` in arbitrary dimension `d = n + 1`. -/
private lemma ellipticPow_adjSwap_step_dim {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    {d : ℕ} (i p : ℕ) (hi : i + 1 < d)
    (idx : EllipticDegIdx d (2 * p))
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE d))) (2 * p))
    (hR : α ∈ LinearMap.range (ellipticKunnethIncl toSpecE d (2 * p) idx))
    (hH : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := ellipticPowToSpecC toSpecE d) p).hodgeClasses) :
    ∃ (idx' : EllipticDegIdx d (2 * p))
      (β : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE d))) (2 * p)),
      (idx'.val ⟨i + 1, hi⟩).val = (idx.val ⟨i, by omega⟩).val ∧
      β ∈ LinearMap.range (ellipticKunnethIncl toSpecE d (2 * p) idx') ∧
      β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := ellipticPowToSpecC toSpecE d) p).hodgeClasses ∧
      (β ∈ canonicalAlgebraicClasses d (ellipticPowToSpecC toSpecE d) p →
        α ∈ canonicalAlgebraicClasses d (ellipticPowToSpecC toSpecE d) p) ∧
      (β ∈ smoothConiveauSubspace 1 d p (ellipticPowToSpecC toSpecE d) →
        α ∈ smoothConiveauSubspace 1 d p (ellipticPowToSpecC toSpecE d)) := by
  have hgen : ∀ (d' : ℕ), i + 2 + (d - (i + 2)) = d' →
      ∀ (hi' : i + 1 < d') (idx' : EllipticDegIdx d' (2 * p))
        (α' : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE d'))) (2 * p)),
        α' ∈ LinearMap.range (ellipticKunnethIncl toSpecE d' (2 * p) idx') →
        α' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d')
          (toSpecC := ellipticPowToSpecC toSpecE d') p).hodgeClasses →
        ∃ (idx'' : EllipticDegIdx d' (2 * p))
          (β : RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE d'))) (2 * p)),
          (idx''.val ⟨i + 1, hi'⟩).val = (idx'.val ⟨i, by omega⟩).val ∧
          β ∈ LinearMap.range (ellipticKunnethIncl toSpecE d' (2 * p) idx'') ∧
          β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d')
            (toSpecC := ellipticPowToSpecC toSpecE d') p).hodgeClasses ∧
          (β ∈ canonicalAlgebraicClasses d' (ellipticPowToSpecC toSpecE d') p →
            α' ∈ canonicalAlgebraicClasses d' (ellipticPowToSpecC toSpecE d') p) ∧
          (β ∈ smoothConiveauSubspace 1 d' p (ellipticPowToSpecC toSpecE d') →
            α' ∈ smoothConiveauSubspace 1 d' p (ellipticPowToSpecC toSpecE d')) := by
    rintro _ rfl hi' idx' α' hR' hH'
    obtain ⟨β, hβR, hβH, hAlg, hCon⟩ :=
      ellipticPow_adjSwap_step toSpecE i (d - (i + 2)) p idx' α' hR' hH'
    refine ⟨_, β, ?_, hβR, hβH, hAlg, hCon⟩
    dsimp only
    rw [Equiv.swap_apply_right]
  exact hgen d (by omega) hi idx α hR hH

/-- Helper: Moves any chosen coordinate `i₀` to the last coordinate (`Fin.last n`) via
bubble-sorting with adjacent swaps. -/
private lemma ellipticPow_bubble_to_last {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    ∀ (gap n p : ℕ) (i₀ : Fin (n + 1)) (_ : n - i₀.val = gap)
      (idx : EllipticDegIdx (n + 1) (2 * p))
      (α : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * p)),
      α ∈ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx) →
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n + 1)
        (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) p).hodgeClasses →
      ∃ (idx' : EllipticDegIdx (n + 1) (2 * p))
        (β : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * p)),
        (idx'.val (Fin.last n)).val = (idx.val i₀).val ∧
        β ∈ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx') ∧
        β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n + 1)
          (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) p).hodgeClasses ∧
        (β ∈ canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) p →
          α ∈ canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) p) ∧
        (β ∈ smoothConiveauSubspace 1 (n + 1) p (ellipticPowToSpecC toSpecE (n + 1)) →
          α ∈ smoothConiveauSubspace 1 (n + 1) p (ellipticPowToSpecC toSpecE (n + 1)))
  | 0, n, p, i₀, hgap, idx, α, hR, hH => by
    have hlast : i₀ = Fin.last n := Fin.ext (by have := i₀.isLt; dsimp; omega)
    subst hlast
    exact ⟨idx, α, rfl, hR, hH, id, id⟩
  | gap + 1, n, p, i₀, hgap, idx, α, hR, hH => by
    have hi1 : i₀.val + 1 < n + 1 := by omega
    obtain ⟨idx₁, α₁, hval₁, hR₁, hH₁, hAlg₁, hCon₁⟩ :=
      ellipticPow_adjSwap_step_dim toSpecE i₀.val p hi1 idx α hR hH
    obtain ⟨idx', β, hval₂, hR₂, hH₂, hAlg₂, hCon₂⟩ :=
      ellipticPow_bubble_to_last toSpecE gap n p ⟨i₀.val + 1, hi1⟩
        (show n - (⟨i₀.val + 1, hi1⟩ : Fin (n + 1)).val = gap by dsimp; omega) idx₁ α₁ hR₁ hH₁
    have hi0_eq : (⟨i₀.val, by omega⟩ : Fin (n + 1)) = i₀ := Fin.ext rfl
    rw [hi0_eq] at hval₁
    exact ⟨idx', β, hval₂.trans hval₁, hR₂, hH₂, fun h ↦ hAlg₁ (hAlg₂ h), fun h ↦ hCon₁ (hCon₂ h)⟩

/-- Helper: Künneth peeling map from the cohomology of `E^{n+1}` onto `E^n` via a linear
functional on `E`. -/
private def ellipticPowPeelMap {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n p q : ℕ) (hqp : q ≤ p)
    (φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q) →ₗ[ℚ] ℚ) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE)))
      (2 * p) →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * (p - q)) :=
  let K := smoothProjective_kunneth_equiv (d₁ := n) (d₂ := 1)
    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (2 * p)
  let aIdx : Fin (2 * p + 1) := ⟨2 * (p - q), by omega⟩
  let projA := (TensorProduct.congr (LinearEquiv.refl ℚ _)
    (cohomCastEquiv (by omega : 2 * p - 2 * (p - q) = 2 * q))).toLinearMap.comp
      ((LinearMap.proj aIdx).comp K.symm.toLinearMap)
  (TensorProduct.rid ℚ _).toLinearMap.comp ((LinearMap.lTensor _ φ).comp projA)

/-- Helper: Value of `ellipticPowPeelMap` on an exterior product. -/
private lemma ellipticPowPeelMap_ext {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n p q : ℕ) (hqp : q ≤ p)
    (φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q) →ₗ[ℚ] ℚ)
    (a : Fin (2 * p + 1))
    (u : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * p - a.val)) :
    ellipticPowPeelMap toSpecE n p q hqp φ
      (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p)
        (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          a.val (2 * p - a.val) u v)) =
    if h : a = ⟨2 * (p - q), by omega⟩ then
      (φ (cohomCast (by subst h; dsimp; omega) v)) • cohomCast (by subst h; rfl) u
    else 0 := by
  let K := smoothProjective_kunneth_equiv (d₁ := n) (d₂ := 1)
    (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (2 * p)
  let aIdx : Fin (2 * p + 1) := ⟨2 * (p - q), by omega⟩
  have hK_ext : K.symm (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p)
        (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          a.val (2 * p - a.val) u v)) =
      Pi.single (M := fun a' : Fin (2 * p + 1) ↦
        RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a'.val ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * p - a'.val))
        a (u ⊗ₜ[ℚ] v) := by
    apply K.injective; rw [K.apply_symm_apply]
    change _ = smoothProjective_kunnethMap (d₁ := n) (d₂ := 1)
      (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (2 * p) (Pi.single a (u ⊗ₜ v))
    rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, TensorProduct.lift.tmul]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  change TensorProduct.rid ℚ _ (LinearMap.lTensor _ φ
    ((TensorProduct.congr (LinearEquiv.refl ℚ _)
      (cohomCastEquiv (by omega : 2 * p - 2 * (p - q) = 2 * q)))
        (K.symm (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p)
          (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
            a.val (2 * p - a.val) u v)) aIdx))) = _
  rw [hK_ext]
  by_cases ha : a = aIdx
  · subst ha
    dsimp only [aIdx]
    simp only [↓reduceDIte, Pi.single_eq_same, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      cohomCastEquiv_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  · dsimp only [aIdx] at ha ⊢
    rw [dite_eq_right_of_eq_false (eq_false ha), Pi.single_eq_of_ne (Ne.symm ha),
      LinearEquiv.map_zero, map_zero, LinearEquiv.map_zero]

/-- Helper: `ellipticPowPeelMap` maps every Hodge class into `Hdg^{p - q}(E^n)`! -/
private lemma ellipticPowPeelMap_mem_hodgeClasses {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n p q : ℕ) (hq : q ≤ 1) (hqp : q ≤ p)
    (φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q) →ₗ[ℚ] ℚ)
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * p))
    (hH : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n + 1)
      (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) p).hodgeClasses) :
    ellipticPowPeelMap toSpecE n p q hqp φ α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := n)
        (toSpecC := ellipticPowToSpecC toSpecE n) (p - q)).hodgeClasses := by
  let aIdx : Fin (2 * p + 1) := ⟨2 * (p - q), by omega⟩
  let ψ := ellipticPowPeelMap toSpecE n p q hqp φ
  have hαC : complexificationMap _ α ∈
      (smoothProjective_canonicalPureHodgeStructure (d := n + 1)
        (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) (2 * p)).hodgePiece (p : ℤ) := hH
  rw [ellipticPow_hodgePiece_succ_eq toSpecE n (2 * p) (p : ℤ)] at hαC
  let target : Submodule ℂ (Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * (p - q)))) :=
    (smoothProjective_canonicalPureHodgeStructure (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) (2 * (p - q))).hodgePiece ((p - q : ℕ) : ℤ)
  have hle : (⨆ a : Fin (2 * p + 1), ⨆ r₁ : ℤ, Submodule.span ℂ
      {w : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints
            (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE))) (2 * p)) |
        ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
          (toSpecC := ellipticPowToSpecC toSpecE n) a.val).hodgePiece r₁,
        ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
          (toSpecC := toSpecE) (2 * p - a.val)).hodgePiece ((p : ℤ) - r₁),
        w = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p))
          (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
            a.val (2 * p - a.val) x y)}) ≤
    Submodule.comap (LinearMap.baseChange ℂ ψ) target := by
    refine iSup_le fun a ↦ iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    have hbc_ext : ∀ (x0 : Complexification (RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val))
        (y0 : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * p - a.val))),
        LinearMap.baseChange ℂ ψ
          (LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p))
            (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              a.val (2 * p - a.val) x0 y0)) =
        if h : a = aIdx then
          (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ
            (φ.comp (cohomCast (by subst h; dsimp [aIdx]; omega))) y0)) •
            LinearMap.baseChange ℂ (cohomCast (by subst h; rfl)) x0
        else 0 := by
      intro x0 y0
      induction x0 using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂]
        split_ifs with ha <;> simp [map_add, smul_add]
      | tmul c₁ u₁ =>
        induction y0 using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]
          split_ifs with ha <;> simp [map_add, add_smul]
        | tmul c₂ v₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              a.val (2 * p - a.val) (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] v₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                a.val (2 * p - a.val) u₁ v₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          rw [hce, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change (c₁ * c₂) ⊗ₜ[ℚ] ellipticPowPeelMap toSpecE n p q hqp φ _ = _
          rw [ellipticPowPeelMap_ext toSpecE n p q hqp φ a u₁ v₂]
          split_ifs with ha
          · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearMap.baseChange_tmul,
              LinearMap.baseChange_tmul, LinearMap.comp_apply, TensorProduct.rid_tmul,
              TensorProduct.smul_tmul', Rat.smul_def, Rat.smul_def, smul_eq_mul]
            congr 1; ring
          · rw [TensorProduct.tmul_zero]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let x' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) a.val) := x
    let y' : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecE)) (2 * p - a.val)) := y
    change LinearMap.baseChange ℂ ψ
        (LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * p - a.val) = 2 * p))
          (smoothProjective_complexExternalProd (d₁ := n) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
            a.val (2 * p - a.val) x' y')) ∈ target
    rw [hbc_ext x' y']
    split_ifs with ha
    · subst ha
      have hy_eq : 2 * p - aIdx.val = 2 * q := by dsimp [aIdx]; omega
      by_cases hr₁ : r₁ = ((p - q : ℕ) : ℤ)
      · subst hr₁
        have hid : LinearMap.baseChange ℂ
            (cohomCast (T := TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n)))
              (rfl : aIdx.val = 2 * (p - q))) x' = x' := by
          change LinearMap.baseChange ℂ LinearMap.id x' = x'
          rw [LinearMap.baseChange_id]; rfl
        rw [hid]
        exact Submodule.smul_mem _ _ hx
      · have hy0 : y' = 0 := by
          have hcast_hp : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (s : ℤ)
              (z : Complexification
                (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₁)),
              z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                (toSpecC := toSpecE) k₁).hodgePiece s →
              (smoothProjective_canonicalPureHodgeStructure (d := 1)
                (toSpecC := toSpecE) k₂).hodgePiece s = ⊥ → z = 0 := by
            rintro _ _ rfl _ z hz hbot; exact (Submodule.mem_bot ℂ).mp (hbot ▸ hz)
          exact hcast_hp hy_eq ((p : ℤ) - r₁) y' hy
            (ellipticCurve_evenCohom_hodgePiece_eq_bot_of_ne toSpecE hq (by omega))
        rw [hy0, map_zero, map_zero, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have hmem : LinearMap.baseChange ℂ ψ (complexificationMap _ α) ∈ target := hle hαC
  have hmap : LinearMap.baseChange ℂ ψ (complexificationMap _ α) =
      complexificationMap _ (ψ α) := by
    change LinearMap.baseChange ℂ ψ ((1 : ℂ) ⊗ₜ[ℚ] α) = (1 : ℂ) ⊗ₜ[ℚ] ψ α
    exact LinearMap.baseChange_tmul ψ 1 α
  rw [hmap] at hmem
  exact hmem

/-- Helper: Reduces a Künneth-component Hodge class `α ∈ Hdg^p(E^{n+1})` whose last coordinate
degree is even (`2 * q`, `q ≤ 1`) onto `E^n` by peeling off the `E` factor. -/
private lemma ellipticPow_peel_last_even {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (n p q : ℕ) (hq : q ≤ 1)
    (idx : EllipticDegIdx (n + 1) (2 * p))
    (hlast : (idx.val (Fin.last n)).val = 2 * q)
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * p))
    (hR : α ∈ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx))
    (hH : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n + 1)
      (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) p).hodgeClasses)
    (ih : ∀ (x : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * (p - q))),
      x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n)
        (toSpecC := ellipticPowToSpecC toSpecE n) (p - q)).hodgeClasses →
      x ∈ canonicalAlgebraicClasses n (ellipticPowToSpecC toSpecE n) (p - q) ∧
      (1 ≤ p - q →
        (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
         (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
           (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
           smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
        x ∈ smoothConiveauSubspace 1 n (p - q) (ellipticPowToSpecC toSpecE n))) :
    α ∈ canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) p ∧
    (1 ≤ p →
      (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
       (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
         (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
         smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
      α ∈ smoothConiveauSubspace 1 (n + 1) p (ellipticPowToSpecC toSpecE (n + 1))) := by
  have hqp : q ≤ p := by
    have hsum := idx.prop; rw [Fin.sum_univ_castSucc, hlast] at hsum; omega
  have hsum_init : (∑ j : Fin n, (idx.val j.castSucc).val) = 2 * (p - q) := by
    have hsum := idx.prop; rw [Fin.sum_univ_castSucc, hlast] at hsum; omega
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) (2 * q)
  let b := Module.finBasis ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q))
  let ψ := fun l ↦ ellipticPowPeelMap toSpecE n p q hqp (b.coord l)
  let aIdx : Fin (2 * p + 1) := ⟨2 * (p - q), by omega⟩
  -- 1. Reconstruction: `α = ∑ l, cohomCast (ψ l α ⊠ b l)`
  have hrecon : (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE)))
      (2 * p)) =
      ∑ l, cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
        (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
          (2 * (p - q)) (2 * q) (ψ l α) (b l)) := by
    rcases hR with ⟨t, rfl⟩
    clear hH
    let incl : EllipticDegTensor toSpecE (n + 1) (fun i ↦ (idx.val i).val) →ₗ[ℚ]
        RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecE)))
          (2 * p) :=
      ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx
    change incl t = ∑ l, cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
      (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
        (2 * (p - q)) (2 * q) (ψ l (incl t)) (b l))
    induction t using ellipticDegTensor_inductionOn with
    | ha t₁ t₂ h₁ h₂ =>
      have hL := (map_add incl t₁ t₂).trans (congrArg₂ (· + ·) h₁ h₂)
      refine hL.trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_add incl, map_add (ψ l), map_add, LinearMap.add_apply, map_add]
    | ht u v =>
      have hincl_tmul : incl (u ⊗ₜ[ℚ] v) =
          cohomCast (by have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; exact h)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) _ _
              (ellipticKunnethMap toSpecE n (fun j ↦ (idx.val j.castSucc).val) u) v) :=
        ellipticKunnethIncl_succ_tmul toSpecE n (2 * p) idx u v
      rw [hincl_tmul]
      let u' : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * (p - q)) :=
        cohomCast hsum_init (ellipticKunnethMap toSpecE n (fun j ↦ (idx.val j.castSucc).val) u)
      let v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * q) :=
        cohomCast hlast v
      have hcast_ext : ∀ {s₁ s₂ b₁ b₂ : ℕ} (hs : s₁ = s₂) (hb : b₁ = b₂)
          (h1 : s₁ + b₁ = 2 * p) (h2 : s₂ + b₂ = 2 * p)
          (x0 : RationalSingularCohomology
            (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) s₁)
          (y0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
          cohomCast h1 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₁ b₁ x0 y0) =
          cohomCast h2 (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
            (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) s₂ b₂
            (cohomCast hs x0) (cohomCast hb y0)) := by
        rintro _ _ _ _ rfl rfl _ _ _ _; rfl
      have hα_eq : cohomCast (by have h := idx.prop; rw [Fin.sum_univ_castSucc] at h; exact h)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) _ _
              (ellipticKunnethMap toSpecE n (fun j ↦ (idx.val j.castSucc).val) u) v) =
          cohomCast (by omega : aIdx.val + (2 * p - aIdx.val) = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              aIdx.val (2 * p - aIdx.val) u'
              (cohomCast (by dsimp [aIdx]; omega : 2 * q = 2 * p - aIdx.val) v')) := by
        dsimp only [u', v']
        rw [cohomCast_comp]
        exact hcast_ext hsum_init (hlast.trans (by dsimp [aIdx]; omega)) _ _ _ _
      rw [hα_eq]
      have hψ_val : ∀ l, ψ l (cohomCast (by omega : aIdx.val + (2 * p - aIdx.val) = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              aIdx.val (2 * p - aIdx.val) u'
              (cohomCast (by dsimp [aIdx]; omega : 2 * q = 2 * p - aIdx.val) v'))) =
          (b.coord l v') • u' := fun l ↦ by
        dsimp only [ψ]
        rw [ellipticPowPeelMap_ext toSpecE n p q hqp (b.coord l) aIdx]
        dsimp only [aIdx]
        simp only [↓reduceDIte]
        rw [cohomCast_comp]
        rfl
      have hsum_rhs : (∑ l, cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              (2 * (p - q)) (2 * q)
              (ψ l (cohomCast (by omega : aIdx.val + (2 * p - aIdx.val) = 2 * p)
                (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                  (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                  aIdx.val (2 * p - aIdx.val) u'
                  (cohomCast (by dsimp [aIdx]; omega : 2 * q = 2 * p - aIdx.val) v')))) (b l))) =
          cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              (2 * (p - q)) (2 * q) u' v') := by
        have h1 : (∑ l, cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              (2 * (p - q)) (2 * q)
              (ψ l (cohomCast (by omega : aIdx.val + (2 * p - aIdx.val) = 2 * p)
                (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
                  (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
                  aIdx.val (2 * p - aIdx.val) u'
                  (cohomCast (by dsimp [aIdx]; omega : 2 * q = 2 * p - aIdx.val) v')))) (b l))) =
          ∑ l, cohomCast (by omega : 2 * (p - q) + 2 * q = 2 * p)
            (smoothProjective_externalProd (d₁ := n) (d₂ := 1)
              (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE)
              (2 * (p - q)) (2 * q) u' ((b.coord l v') • b l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hψ_val l, map_smul, LinearMap.smul_apply, ← map_smul]
        have hsum_v : ∑ l, (b.coord l v') • b l = v' := b.sum_repr v'
        rw [h1, ← map_sum, ← map_sum, hsum_v]
      rw [hsum_rhs]
      exact (hcast_ext rfl (by dsimp [aIdx]; omega : 2 * q = 2 * p - aIdx.val) _ _ u' v').symm
  -- 2. Hodge preservation: `∀ l, ψ l α ∈ Hdg^{p - q}(E^n)`
  have hψ_hdg : ∀ l, ψ l α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) (p - q)).hodgeClasses :=
    fun l ↦ ellipticPowPeelMap_mem_hodgeClasses toSpecE n p q hq hqp (b.coord l) α hH
  -- 3. Combine algebraicity and coniveau-1 over the sum:
  refine ⟨?_, fun hp hCon1 ↦ ?_⟩
  · rw [hrecon]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hx_alg := (ih (ψ l α) (hψ_hdg l)).1
    have hb_alg := (ellipticCurve_evenCohom_mem_alg_and_coniveau toSpecE hq (b l)).1
    have hex := externalProd_mem_canonicalAlgebraicClasses (d₁ := n) (d₂ := 1)
      (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (p := p - q) (q := q)
      hx_alg hb_alg
    have hcast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * a)),
        z ∈ canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) a →
        cohomCast (by omega : 2 * a = 2 * b) z ∈
          canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) b := by
      rintro _ _ rfl _ hz; exact hz
    have hres := hcast (by omega : (p - q) + q = p) _ hex
    rw [ellipticPow_cohomCast_comp] at hres
    exact hres
  · rw [hrecon]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hcast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE (n + 1)))) (2 * a)),
        z ∈ smoothConiveauSubspace 1 (n + 1) a (ellipticPowToSpecC toSpecE (n + 1)) →
        cohomCast (by omega : 2 * a = 2 * b) z ∈
          smoothConiveauSubspace 1 (n + 1) b (ellipticPowToSpecC toSpecE (n + 1)) := by
      rintro _ _ rfl _ hz; exact hz
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · have hx_con := (ih (ψ l α) (hψ_hdg l)).2 (by omega) hCon1
      have hex := externalProd_mem_smoothConiveau_left (c := 1) (d₁ := n) (d₂ := 1)
        (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (p := p - 0) (q := 0)
        (by omega) hx_con (b l)
      have hres := hcast (by omega : (p - 0) + 0 = p) _ hex
      rw [ellipticPow_cohomCast_comp] at hres; exact hres
    · by_cases hpn : p - 1 ≤ n
      · have hb_con := (ellipticCurve_evenCohom_mem_alg_and_coniveau toSpecE hq (b l)).2 rfl
        have hex := externalProd_mem_smoothConiveau_right (c := 1) (d₁ := n) (d₂ := 1)
          (toSpecX := ellipticPowToSpecC toSpecE n) (toSpecY := toSpecE) (p := p - 1) (q := 1)
          hpn (ψ l α) hb_con
        have hres := hcast (by omega : (p - 1) + 1 = p) _ hex
        rw [ellipticPow_cohomCast_comp] at hres; exact hres
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := n)
          (toSpecC := ellipticPowToSpecC toSpecE n) (m := 2 * (p - 1)) (by omega)
        have h0 : ψ l α = 0 := hsub.elim _ 0
        rw [h0, map_zero, LinearMap.zero_apply, map_zero]
        exact Submodule.zero_mem _

/-- Helper: Transfer of `Alg^p` and `N¹_sm` for `E^n` under the dimension equality `n = m`. -/
private lemma ellipticPow_allOnes_cast_dim {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    {n p : ℕ} (hnp : n = 2 * p)
    (idx : EllipticDegIdx n (2 * p)) (hall : ∀ i : Fin n, (idx.val i).val = 1)
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * p))
    (hR : α ∈ LinearMap.range (ellipticKunnethIncl toSpecE n (2 * p) idx))
    (hH : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) p).hodgeClasses) :
    α ∈ canonicalAlgebraicClasses n (ellipticPowToSpecC toSpecE n) p ∧
    (1 ≤ p →
      (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
       (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
         (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
         smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
      α ∈ smoothConiveauSubspace 1 n p (ellipticPowToSpecC toSpecE n)) := by
  subst hnp
  have hf_eq : (fun i : Fin (2 * p) ↦ (idx.val i).val) = fun _ ↦ 1 := funext hall
  have hRange : α ∈ LinearMap.range
      ((cohomCastEquiv (by simp : ∑ _ : Fin (2 * p), (1 : ℕ) = 2 * p)).toLinearMap.comp
        (ellipticKunnethMap toSpecE (2 * p) (fun _ ↦ 1))) := by
    rcases hR with ⟨t, rfl⟩
    refine ⟨hf_eq ▸ t, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply,
      ellipticKunnethIncl_apply]
    have htr : ∀ (f₁ f₂ : Fin (2 * p) → ℕ) (hf : f₁ = f₂) (h1 : ∑ i, f₁ i = 2 * p)
        (h2 : ∑ i, f₂ i = 2 * p) (x : EllipticDegTensor toSpecE (2 * p) f₁),
        cohomCast h2 (ellipticKunnethMap toSpecE (2 * p) f₂ (hf ▸ x)) =
        cohomCast h1 (ellipticKunnethMap toSpecE (2 * p) f₁ x) := by
      rintro _ _ rfl _ _ _; rfl
    exact htr _ _ hf_eq idx.prop _ t
  exact ellipticAllOnes_hodge_mem_alg_and_coniveau toSpecE hdim p hRange hH

/-- **MAIN INDUCTION: FOR EVERY DIMENSION `n : ℕ` AND EVERY CODIMENSION `p : ℕ` ON `E^n`,
`Hdg^p(E^n) ≤ Alg^p(E^n)` AND `Hdg^p(E^n) ≤ N¹_sm H^{2p}(E^n)` (`1 ≤ p`)**! -/
private lemma ellipticCurve_pow_hodge_mem_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2) :
    ∀ (n p : ℕ)
      (α : RationalSingularCohomology
        (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n))) (2 * p)),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n)
        (toSpecC := ellipticPowToSpecC toSpecE n) p).hodgeClasses →
      α ∈ canonicalAlgebraicClasses n (ellipticPowToSpecC toSpecE n) p ∧
      (1 ≤ p →
        (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
         (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
           (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
           smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
        α ∈ smoothConiveauSubspace 1 n p (ellipticPowToSpecC toSpecE n))
  | 0, p, α, hα => by
    by_cases hp0 : p = 0
    · subst hp0
      exact ⟨clayHodgeConjecture_of_dim_le_three_unconditional 0 (𝟙 SpecComplex.{u}) (by omega)
        0 α hα, fun h ↦ by omega⟩
    · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 0)
        (toSpecC := 𝟙 SpecComplex.{u}) (m := 2 * p) (by omega)
      have hα0 : α = 0 := hsub.elim α 0
      rw [hα0]
      exact ⟨Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩
  | n + 1, p, α, hα => by
    have hcomp : ∀ idx : EllipticDegIdx (n + 1) (2 * p),
        let αi := ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx
          (ellipticKunnethProj toSpecE (n + 1) (2 * p) idx α)
        αi ∈ canonicalAlgebraicClasses (n + 1) (ellipticPowToSpecC toSpecE (n + 1)) p ∧
        (1 ≤ p →
          (letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
            instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
           (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
             (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
             smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) →
          αi ∈ smoothConiveauSubspace 1 (n + 1) p (ellipticPowToSpecC toSpecE (n + 1))) := by
      intro idx αi
      have hαi_R : αi ∈ LinearMap.range (ellipticKunnethIncl toSpecE (n + 1) (2 * p) idx) :=
        ⟨_, rfl⟩
      have hαi_H : αi ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := n + 1)
          (toSpecC := ellipticPowToSpecC toSpecE (n + 1)) p).hodgeClasses :=
        ellipticKunneth_component_mem_hodgeClasses toSpecE hα idx
      by_cases hgt : ∃ i : Fin (n + 1), 2 < (idx.val i).val
      · have hsub := ellipticDegTensor_subsingleton_of_exists_gt_two toSpecE (n + 1)
          (fun j ↦ (idx.val j).val) hgt
        have h0 : αi = 0 := by
          dsimp only [αi]
          rw [hsub.elim (ellipticKunnethProj toSpecE (n + 1) (2 * p) idx α) 0, map_zero]
        rw [h0]
        exact ⟨Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩
      · push Not at hgt
        by_cases hall : ∀ i : Fin (n + 1), (idx.val i).val = 1
        · have hnp : n + 1 = 2 * p := by
            have hs := idx.prop
            have h1 : (∑ i : Fin (n + 1), (idx.val i).val) = n + 1 := by
              simp [hall]
            omega
          exact ellipticPow_allOnes_cast_dim toSpecE hdim hnp idx hall αi hαi_R hαi_H
        · push Not at hall
          rcases hall with ⟨i₀, hi₀⟩
          have hle2 : (idx.val i₀).val ≤ 2 := hgt i₀
          obtain ⟨q, hq, hval⟩ : ∃ q : ℕ, q ≤ 1 ∧ (idx.val i₀).val = 2 * q := by
            have hc : (idx.val i₀).val = 0 ∨ (idx.val i₀).val = 2 := by omega
            rcases hc with h0 | h2
            · exact ⟨0, by omega, h0⟩
            · exact ⟨1, by omega, h2⟩
          obtain ⟨idx', β, hlast', hβR, hβH, hAlg, hCon⟩ :=
            ellipticPow_bubble_to_last toSpecE (n - i₀.val) n p i₀ rfl idx αi hαi_R hαi_H
          have hpeel := ellipticPow_peel_last_even toSpecE n p q hq idx' (hlast'.trans hval)
            β hβR hβH (fun x hx ↦ ellipticCurve_pow_hodge_mem_alg_and_coniveau toSpecE hdim n
              (p - q) x hx)
          exact ⟨hAlg hpeel.1, fun hp hCon1 ↦ hCon (hpeel.2 hp hCon1)⟩
    have hdecomp := ellipticKunneth_decomp_sum toSpecE (n + 1) (2 * p) α
    refine ⟨?_, fun hp hCon1 ↦ ?_⟩
    · rw [hdecomp]; exact Submodule.sum_mem _ fun idx _ ↦ (hcomp idx).1
    · rw [hdecomp]; exact Submodule.sum_mem _ fun idx _ ↦ (hcomp idx).2 hp hCon1

/-- **UNCONDITIONAL ABELIAN POWER `E^n` CLAY HODGE THEOREM IN ALL DIMENSIONS (`n ∈ ℕ`)
(`ellipticCurve_pow_clayHodge_unconditional`)**:
For **EVERY natural number `n : ℕ` (`n = 0, 1, 2, 3, 4, 5, 6, … → ∞`)** and **EVERY elliptic curve `E / Spec ℂ`**
(`finrank ℚ H¹(E) = 2`, CM or non-CM, zero `[IrreducibleSpace]` hypotheses!),
the `n`-dimensional Abelian power `E^n` **UNCONDITIONALLY** satisfies the formal zero-free-field
`SatisfiesClayHodgeConjecture n (ellipticPowToSpecC toSpecE n)` condition! -/
theorem ellipticCurve_pow_clayHodge_unconditional {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n : ℕ) :
    SatisfiesClayHodgeConjecture n (ellipticPowToSpecC toSpecE n) :=
  fun p α hα ↦ (ellipticCurve_pow_hodge_mem_alg_and_coniveau toSpecE hdim n p α hα).1

/-- **CONIVEAU THEOREM `Hdg^p(E^n) ≤ N¹_sm H^{2p}(E^n)` IN ALL DIMENSIONS
(`ellipticCurve_pow_hodge_le_coniveauOne`)**:
For every elliptic curve `E` satisfying `Hdg¹(E × E) ≤ N¹_sm H²(E × E)` (all non-CM elliptic curves and
CM curves with non-scalar endomorphisms!) and every `n : ℕ`, `1 ≤ p`,
`Hdg^p(E^n) ≤ smoothConiveauSubspace 1 n p (ellipticPowToSpecC toSpecE n)`. -/
theorem ellipticCurve_pow_hodge_le_coniveauOne {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (n p : ℕ) (hp : 1 ≤ p) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) p).hodgeClasses ≤
      smoothConiveauSubspace 1 n p (ellipticPowToSpecC toSpecE n) :=
  fun α hα ↦ (ellipticCurve_pow_hodge_mem_alg_and_coniveau toSpecE hdim n p α hα).2 hp hCon1

/-- **PROOF OF NON-UNIRULEDNESS `H^{n, 0}(E^n) ≠ ⊥` IN EVERY DIMENSION
(`ellipticCurve_pow_hodgePiece_top_ne_bot`)**:
For every elliptic curve `E` (`finrank ℚ H¹(E) = 2`) and every `n : ℕ`, the top holomorphic form piece
`H^{n, 0}(E^n)` is strictly non-zero (`≠ ⊥`)! -/
theorem ellipticCurve_pow_hodgePiece_top_ne_bot {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n : ℕ) :
    (smoothProjective_canonicalPureHodgeStructure (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) n).hodgePiece (n : ℤ) ≠ ⊥ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  have heff : ∀ s : ℤ, s < 0 ∨ 1 < s → V.hodgePiece s = ⊥ := fun s hs ↦ by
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
  let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
  obtain ⟨τ, hτ, h1, h0⟩ := weightOne_dimTwo_exists_tau_public V heff B
  let z0 : Complexification (CoordTensor n) :=
    (coordComplexEquiv n).symm (coordHodgeBasis τ n (fun _ ↦ true))
  let z := LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B n) z0
  have hz_mem : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := n)
      (toSpecC := ellipticPowToSpecC toSpecE n) n).hodgePiece (n : ℤ) := by
    have hmem := ellipticAllOnesMap_baseChange_hodgeBasis toSpecE B τ h1 h0 n (fun _ ↦ true)
    have hcard : (Finset.univ.filter (fun _ : Fin n ↦ true = true)).card = n := by simp
    rwa [hcard] at hmem
  have hz0_ne : z0 ≠ 0 := by
    intro h0z
    have h1z := congrArg (coordComplexEquiv n) h0z
    rw [(coordComplexEquiv n).apply_symm_apply, map_zero] at h1z
    have hval := congrFun h1z (fun _ : Fin n ↦ (0 : Fin 2))
    simp only [coordHodgeBasis, Pi.zero_apply, Finset.prod_const_one, ↓reduceIte] at hval
    exact one_ne_zero hval
  have hbc_inj : Function.Injective (LinearMap.baseChange ℂ (ellipticAllOnesMap toSpecE B n)) := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (ellipticAllOnesMap toSpecE B n)
      (LinearMap.ker_eq_bot.mpr (ellipticAllOnesMap_injective toSpecE B n))
    intro x y hxy
    have h := congrArg (LinearMap.baseChange ℂ g) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
      LinearMap.baseChange_id] at h
    exact h
  have hz_ne : z ≠ 0 := fun h0z ↦ hz0_ne (hbc_inj (h0z.trans (map_zero _).symm))
  intro hbot
  exact hz_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hz_mem))

/-- **REFUTATION OF DIAGONAL DECOMPOSITION OF `E^n` IN ALL DIMENSIONS (`n ≥ 1`)
(`ellipticCurve_pow_not_cohomologicalDiagonalDecomposition`)**:
For every elliptic curve `E` and every `n ≥ 1`, `HasCohomologicalDiagonalDecomposition` on `E^n`
is **PROVABLY FALSE** (because `H^{n, 0}(E^n) ≠ ⊥`)! -/
theorem ellipticCurve_pow_not_cohomologicalDiagonalDecomposition {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n : ℕ) (_ : 1 ≤ n) :
    ¬ HasCohomologicalDiagonalDecomposition (d := n) (ellipticPowToSpecC toSpecE n) :=
  not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := n)
    (ellipticPowToSpecC toSpecE n) (ellipticCurve_pow_hodgePiece_top_ne_bot toSpecE hdim n)

/-- **UNCONDITIONAL FULL CLAY HODGE FOR EVERY ABELIAN `n`-FOLD ISOGENOUS TO / DOMINATED BY `E^n`
(`isogenous_to_ellipticPow_clayHodge_unconditional`)**:
For every `n : ℕ` and **EVERY** smooth projective `n`-fold `A^n` admitting a dominant morphism
`E^n → A^n` (`f_*(1) = deg • 1`, `deg ≠ 0`) (in particular, every Abelian `n`-fold isogenous to `E^n`
and its smooth finite quotients!), unconditional full `SatisfiesClayHodgeConjecture n toSpecA` holds! -/
theorem isogenous_to_ellipticPow_clayHodge_unconditional {E A : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n : ℕ) {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension n toSpecA] [IsProjectiveOverSpecC toSpecA]
    (f : ellipticPowScheme toSpecE n ⟶ A) (hf : f ≫ toSpecA = ellipticPowToSpecC toSpecE n)
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := n) (d₂ := n) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (ellipticPowToSpecC toSpecE n)))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecA))) :
    SatisfiesClayHodgeConjecture n toSpecA :=
  satisfiesClayHodgeConjecture_of_dominated f hf deg hdeg hdom
    (ellipticCurve_pow_clayHodge_unconditional toSpecE hdim n)

/-- **INFINITE-DIMENSIONAL (`d = 2m`, `m = 1, 2, 3, … → ∞`) NON-UNIRULED `DefectAlgebra(E^{2m}) = 0`
TOWER (`ellipticCurve_evenPow_geometric_defectAlgebra_zero`)**:
For every elliptic curve `E` satisfying `Hdg¹(E × E) ≤ N¹_sm H²(E × E)`, **EVERY `m ≥ 1`**, and **EVERY**
projective embedding `e : ProjectiveEmbedding (E^{2m})`, all `DefectAlgebra` phantom invariants on `E^{2m}`
(`H^{2m, 0} ≠ ⊥`, `¬ HasCohomologicalDiagonalDecomposition`!) and level 0 of the `m`-layered spectral tower
collapse completely:
`e_Ph = 0, z_Ph = 0, e_br = 0, P = ⊥, tr(e_Ph) = 0, R = ⊤, e_ind = 0, e_alg = 1, Δ₀ = 0`! -/
theorem ellipticCurve_evenPow_geometric_defectAlgebra_zero {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (m : ℕ) (hm : 1 ≤ m)
    (e : ProjectiveEmbedding (ellipticPowToSpecC toSpecE (2 * m))) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let I_alg := primConiveauAlgRightIdeal (m := m) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := m) e)
    let eInd := A.coniveauIdempotent - eAlg
    let I_t : Fin (m + 1) → Submodule ℚ A.hdgSub :=
      fun j ↦ geomConiveauLevelRightIdeal (m := m) e j.val
    let hR_t : ∀ j : Fin (m + 1), ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I_t j → r * a ∈ I_t j :=
      fun j {_} a hr ↦ geomConiveauLevelRightIdeal_mul_right (m := m) e j.val a hr
    let p_t : Fin (m + 1) → A.hdgSub := fun j ↦ A.rightIdealProj (I_t j) (hR_t j)
    let Δ : Fin m → A.hdgSub := fun j ↦ p_t j.castSucc - p_t j.succ
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ ∧
    eInd = 0 ∧
    eAlg = 1 ∧
    Δ ⟨0, by omega⟩ = 0 := by
  intro A I_alg eAlg eInd I_t hR_t p_t Δ
  have hCon := ellipticCurve_pow_hodge_le_coniveauOne toSpecE hdim hCon1 (2 * m) m hm
  have h0 := geometric_defectAlgebra_zero_of_hodge_le_coniveauOne (m := m) e hCon
  have hClay := ellipticCurve_pow_clayHodge_unconditional toSpecE hdim (2 * m) m
  have hsplit := A.algebraic_coniveau_phantom_threeWay_split I_alg
    (primConiveauAlgRightIdeal_mul_right (m := m) e)
    (primConiveauAlgRightIdeal_le_rightIdeal (m := m) e)
  have hEq : I_alg = A.rightIdeal := by
    apply le_antisymm (primConiveauAlgRightIdeal_le_rightIdeal (m := m) e)
    intro f hf
    exact ⟨hf, fun v ↦ hClay (geomEndOf (m := m) e f v).val (geomEndOf (m := m) e f v).prop.2⟩
  have hInd0 : eInd = 0 := hsplit.2.2.2.2.2.2.2.mp hEq
  have heAlg1 : eAlg = 1 := hsplit.2.2.2.2.2.2.1.mpr ⟨hInd0, h0.1⟩
  have hΔ := geometric_multiLayer_coniveau_spectral_decomp (m := m) hm e
  have hΔ0 : Δ ⟨0, by omega⟩ = 0 := hΔ.2.2.1.trans h0.1
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, hInd0, heAlg1, hΔ0⟩

/-- **UNCONDITIONAL FULL CLAY HODGE FOR `E^n × T_HT` AND `T_HT × E^n` IN ALL DIMENSIONS
(`ellipticCurve_pow_prod_hodgeTate_clayHodge`)**:
For every elliptic curve `E`, every `n : ℕ`, and every `T_HT^{d_T}` in the Hodge–Tate monoid (`ℙ^r`,
Enriques / Del Pezzo / Godeaux / rational surfaces, their products and blowups!), both `E^n × T_HT` and
`T_HT × E^n` satisfy unconditional full Clay Hodge! -/
theorem ellipticCurve_pow_prod_hodgeTate_clayHodge {E T : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n d_T : ℕ) (toSpecT : T ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT]
    (hHT : IsHodgeTateVariety T d_T toSpecT) :
    SatisfiesClayHodgeConjecture (n + d_T)
      (fiberProdToSpecC (ellipticPowToSpecC toSpecE n) toSpecT) ∧
    SatisfiesClayHodgeConjecture (d_T + n)
      (fiberProdToSpecC toSpecT (ellipticPowToSpecC toSpecE n)) :=
  ⟨hodgeTate_prod_clayHodge_of_base hHT.1 hHT.2.1
      (ellipticCurve_pow_clayHodge_unconditional toSpecE hdim n) hHT.2.2,
   hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2
      (ellipticCurve_pow_clayHodge_unconditional toSpecE hdim n)⟩

/-- **BLOWUP CHAIN AND `ClayHodgeCenter` CLOSURE OF `E^n` IN ALL DIMENSIONS
(`ellipticCurve_pow_smoothBlowupChain_clayHodge`)**:
For every elliptic curve `E` and every `n : ℕ`:
1. **EVERY** `n`-fold `X^n` connected to `E^n` by a finite `SmoothBlowupChainGeneral n` satisfies
   full Clay Hodge,
2. `E^n` unconditionally belongs to the class `ClayHodgeCenter` (a valid center in every
   higher-dimensional blowup!). -/
theorem ellipticCurve_pow_smoothBlowupChain_clayHodge {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (n : ℕ) :
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension n toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChainGeneral n X toSpecX (ellipticPowScheme toSpecE n)
        (ellipticPowToSpecC toSpecE n) →
      SatisfiesClayHodgeConjecture n toSpecX) ∧
    ClayHodgeCenter (ellipticPowScheme toSpecE n) n (ellipticPowToSpecC toSpecE n) :=
  ⟨fun _ _ _ _ hChain ↦
      allDim_smoothBlowupChain_clayHodge hChain
        (ellipticCurve_pow_clayHodge_unconditional toSpecE hdim n),
   ellipticCurve_pow_clayHodge_unconditional toSpecE hdim n⟩

end EllipticAllPowersClayHodgeAndDefectZero

end HodgeConjecture.Research
