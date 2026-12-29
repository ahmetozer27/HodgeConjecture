/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.WeilSixfoldCurvedExt2AndSemiHomogeneousLift
public import HodgeConjecture.Research.K3DimFiveBiquaternionAndAllTwentyRanksComplete

/-!
# Phase 56A: 18th Universal NO-GO (Split Semihomogeneous Sums), Non-Abelian `[M, D_v M] ≠ 0`
# Escape & `Spin(2, 4) ≅ SU(2, 2)` 6-Dimensional Clifford–Weil Unification

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom
`axiom`, `0 opaque`, `0 native_decide`), this module closes the 1st-order obstruction wall of split
semihomogeneous sums on the Weil 6-fold `B₀ = A₀ × E²` in full universality (`∀ k r F`) and
directly connects the `ρ = 16` (`dim T = 6`, signature `(2, 4)`) K3 Clifford algebra via `M₄(ℂ)` to the `SU(2, 2)` Weil
family:

1. **Section 1 — Exact `5D` Kernel (`31/36`) of the 4 Weil KS Derivatives on `H^{1,1}(B₀, ℝ)` (`36D`)**:
   - `realH11Form12`, `realH11EvenBasis`, `realH11SubspaceB`: Explicit `36`-element basis for real `(1,1)`-forms on
     `B₀ = A₀ × E²` (`LinearIndependent ℚ realH11EvenBasis`, `finrank = 36`).
   - `weilSixfold_realH11_weilKS_kernel_eq_su22Hor`: The exact kernel under the 4 Weil KS derivatives `(0,2), (1,2), (0,3), (1,3)`
     is **identically** `su22HorH11Subspace 1` (`dim = 5`, `rank = 31/36`)!
2. **Section 2 — 18th Universal NO-GO Theorem (`∀ k r F`)**:
   - `symKSDeriv2Pair_sum_weighted_pow`: Full Kodaira–Spencer Leibniz law of weighted power sums for all
     `k, r, F, q`.
   - `symKSDeriv2Pair_eq_zero_of_mem_su22FullHorizontalAlgebra`: Every element of `su22FullHorizontalAlgebra 1`
     is annihilated by all 4 Weil KS derivatives.
   - `weilSixfold_eighteenth_nogo_split_semihomogeneous_obstructed`: For every `k ≥ 1`, weights `r`, and
     real `(1,1)` curvature family `F_i ∈ realH11SubspaceB`: if `∑ r_i F_i^m ∈ SU(2,2)-horizontal`
     (`m = 1..6`), then the blockwise Weil KS obstruction vector `ω_t(i) = D_t F_i` always lies in `ker(σ_q)` (`q = 0..5`);
     if all `ω_t = 0`, then `∀ i, F_i ∈ su22HorH11Subspace 1`, so the system is **blind to all Weil
     classes** (`horizontal_curvature_blind_to_weil`)! Contrapositive: for **EVERY** `100% SU(2,2)` split semihomogeneous sum that
     detects a Weil class, `∃ t, ω_t ≠ 0 ∈ ker(σ_full)`!
3. **Section 3 — Concrete `18`-Block `WIT-3` Collision (`dim ≥ 2`) vs. Non-Abelian `M_54A_int`**:
   - `weilSixfold_wit3_18block_weilKS_hits_ker_dim_ge_two`: For `rot18BlockForm` (`18`-block `WIT-3`),
     `ω_{(0,2)}, ω_{(1,2)} ∈ ker(rot18DiagSemiregMap)` and are linearly independent (`dim ≥ 2`,
     `¬ Function.Injective`).
   - `weilSixfold_nonabelian_m54a_breaks_diagonal_commutator_wall`: Whereas `[M, D_t M] = 0` identically on diagonal split sums,
     on non-Abelian `M_54A_int` in each of the `4` Weil KS directions,
     **`16/16`** entries (`64/64` pairs!) satisfy `[M, D_t M]_{i,j} ≠ (0, 0)`!
4. **Section 4 — `Spin(2, 4) ≅ SU(2, 2)` 6-Dimensional Clifford–Weil Unification (`ρ = 16` K3)**:
   - `dimSix_volume_central_and_sq`: Over any field `F`, `ω₆ = e₀e₁e₂e₃e₄e₅ ∈ Cl⁺_F(diag(a₀..a₅))`
     is central and `ω₆² = -(a₀a₁a₂a₃a₄a₅)`.
   - `dimSix_signature_24_evenClifford_equiv_mat4_complex`: Over signature `(2, 4)` (`a₀, a₁ > 0`,
     `a₂..a₅ < 0`), explicit isomorphism **`Cl⁺_ℝ(2, 4) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ`**
     (`dim_ℝ = 32`, `dim_ℂ = 16`), and full unification with `(2, 3) → M₄(ℝ)` (`56C`)!
   - `weilSixfold_phase56_eighteenth_nogo_and_spin24_master_synthesis`: Phase 56A master synthesis.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace HodgeConjecture.Research

-- === AUXILIARY COORDINATE & EXTERIOR-ALGEBRA BRIDGES ===

section Phase56AHelpers

private lemma extCoord12_eB_mul_56A (k : Fin 12) (x : CohB) (S : Finset (Fin 12)) :
    extCoord 12 (eB k * x) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 12 x (S.erase k) else 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul]
  change extRep 12 (eB k) (extRep 12 x (fun s ↦ if s = ∅ then 1 else 0)) S = _
  have hι : extRep 12 (eB k) = extMulOp 12 k := by
    dsimp only [eB, extRep]
    rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hι]; rfl

private lemma extCoord12_prodBitsB_56A (is : List (Fin 12)) (hsorted : is.Pairwise (· < ·))
    (m : Nat) (S : Finset (Fin 12)) (hsub : ∀ j ∈ S, j ∈ is) :
    extCoord 12 (prodBitsB is m) S =
      if (∀ idx : Fin is.length,
        is[idx] ∈ S ↔ (m / 2 ^ idx.val) % 2 = 1) then 1 else 0 := by
  induction is generalizing m S with
  | nil =>
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := hsub j hj; simp at this
    subst hSe
    have h1 : extCoord 12 (1 : CohB) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one]; rfl
    simpa [prodBitsB] using h1
  | cons a js ih =>
    rw [List.pairwise_cons] at hsorted
    dsimp only [prodBitsB]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · simp only [hm0, beq_iff_eq, zero_ne_one, ite_false, one_mul]
      by_cases ha : a ∈ S
      · have hzero : ∀ (ks : List (Fin 12)) (n : Nat) (T : Finset (Fin 12)),
            a ∉ ks → a ∈ T → extCoord 12 (prodBitsB ks n) T = 0 := by
          intro ks
          induction ks with
          | nil =>
            intro n T _ haT
            have hne : T ≠ ∅ := fun h ↦ by subst h; simp at haT
            dsimp only [prodBitsB, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_one]; simp [hne]
          | cons b bs ihb =>
            intro n T hna haT
            dsimp only [prodBitsB]
            have hab : a ≠ b := fun h ↦ hna (by simp [h])
            have hnbs : a ∉ bs := fun h ↦ hna (by simp [h])
            rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
            · simp only [hn0, beq_iff_eq, zero_ne_one, ite_false, one_mul]
              exact ihb (n / 2) T hnbs haT
            · simp only [hn1, beq_iff_eq, ite_true]
              rw [extCoord12_eB_mul_56A]
              split_ifs with hbT
              · rw [ihb (n / 2) (T.erase b) hnbs (Finset.mem_erase.mpr ⟨hab, haT⟩), mul_zero]
              · rfl
        have hna : a ∉ js := fun h ↦ lt_irrefl a (hsorted.1 a h)
        rw [hzero js (m / 2) S hna ha]
        split_ifs with hall
        · exfalso; have h0 := (hall ⟨0, by simp⟩).mp ha; simp [hm0] at h0
        · rfl
      · have hsub' : ∀ j ∈ S, j ∈ js := fun j hj ↦ by
          rcases List.mem_cons.mp (hsub j hj) with rfl | hmem
          · exact absurd hj ha
          · exact hmem
        rw [ih hsorted.2 (m / 2) S hsub']
        congr 1; apply propext; constructor
        · intro h idx
          cases idx with
          | mk k hk =>
            cases k with
            | zero => simp [ha, hm0]
            | succ k' =>
              have hpow : (m / 2 ^ (k' + 1)) % 2 = ((m / 2) / 2 ^ k') % 2 := by
                rw [pow_succ', Nat.div_div_eq_div_mul]
              simpa [hpow] using h ⟨k', by simp at hk; omega⟩
        · intro h idx
          have hpow : (m / 2 ^ (idx.val + 1)) % 2 = ((m / 2) / 2 ^ idx.val) % 2 := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          simpa [hpow] using h ⟨idx.val + 1, by simp⟩
    · simp only [hm1, beq_iff_eq, ite_true]
      rw [extCoord12_eB_mul_56A]
      by_cases ha : a ∈ S
      · simp only [ha, ite_true]
        have hflt : S.filter (· < a) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro hj
          rcases List.mem_cons.mp (hsub j hj) with rfl | hmem
          · exact le_rfl
          · exact le_of_lt (hsorted.1 j hmem)
        rw [hflt, Finset.card_empty, pow_zero, one_mul]
        have hsub' : ∀ j ∈ S.erase a, j ∈ js := fun j hj ↦ by
          rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
          exact (List.mem_cons.mp (hsub j hjS)).resolve_left hne
        rw [ih hsorted.2 (m / 2) (S.erase a) hsub']
        congr 1; apply propext; constructor
        · intro h idx
          cases idx with
          | mk k hk =>
            cases k with
            | zero => simp [ha, hm1]
            | succ k' =>
              have hne : js[k']'(by simp at hk; omega) ≠ a :=
                ne_of_gt (hsorted.1 _ (List.getElem_mem _))
              have hpow : (m / 2 ^ (k' + 1)) % 2 = ((m / 2) / 2 ^ k') % 2 := by
                rw [pow_succ', Nat.div_div_eq_div_mul]
              have hmem := h ⟨k', by simp at hk; omega⟩
              simpa [Finset.mem_erase, hne, hpow] using hmem
        · intro h idx
          have hne : js[idx.val] ≠ a := ne_of_gt (hsorted.1 _ (List.getElem_mem _))
          have hpow : (m / 2 ^ (idx.val + 1)) % 2 = ((m / 2) / 2 ^ idx.val) % 2 := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hmem := h ⟨idx.val + 1, by simp⟩
          simpa [Finset.mem_erase, hne, hpow] using hmem
      · simp only [ha, ite_false]
        split_ifs with hall
        · exfalso; exact ha ((hall ⟨0, by simp⟩).mpr (by simp [hm1]))
        · rfl

private lemma extCoord12_basisB_56A (m : Nat) (hm : m < 4096) (k : Nat) (hk : k < 4096) :
    extCoord 12 (basisB m) (maskToFinset12 k) = if m = k then 1 else 0 := by
  have hlist : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).Pairwise (· < ·) := by
    decide
  have hsub : ∀ j ∈ maskToFinset12 k,
      j ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) :=
    fun j _ ↦ by fin_cases j <;> decide
  rw [basisB, extCoord12_prodBitsB_56A _ hlist m (maskToFinset12 k) hsub]
  congr 1; apply propext
  have hbit : (∀ idx : Fin 12,
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[idx] ∈ maskToFinset12 k ↔
        (m / 2 ^ idx.val) % 2 = 1)) ↔
      (∀ i : Nat, i < 12 → (k / 2 ^ i) % 2 = (m / 2 ^ i) % 2) := by
    constructor
    · intro h i hi
      have h' := h ⟨i, hi⟩
      have heq : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[(⟨i, hi⟩ : Fin 12)] =
          ⟨i, hi⟩ := by
        interval_cases i <;> rfl
      rw [heq] at h'
      simp only [maskToFinset12, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h2 | h2 <;> simp_all
    · intro h idx
      have heq : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[idx] = idx := by
        fin_cases idx <;> rfl
      rw [heq]
      simp only [maskToFinset12, Finset.mem_filter, Finset.mem_univ, true_and, h idx.val idx.isLt]
  change (∀ idx : Fin 12,
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[idx] ∈ maskToFinset12 k ↔
        (m / 2 ^ idx.val) % 2 = 1)) ↔ m = k
  rw [hbit]
  constructor
  · intro hb
    have hrec : ∀ n a b : Nat, a < 2 ^ n → b < 2 ^ n →
        (∀ i < n, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
      intro n
      induction n with
      | zero => intro a b ha hb _; omega
      | succ n ih =>
        intro a b ha hb h
        have h0 := h 0 (by omega); simp at h0
        have hd := ih (a / 2) (b / 2) (by rw [pow_succ] at ha; omega)
          (by rw [pow_succ] at hb; omega) (fun i hi ↦ by
            have := h (i + 1) (by omega)
            rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
        omega
    exact (hrec 12 k m hk hm hb).symm
  · rintro rfl _ _; rfl

private lemma extCoord12_evalB_56A (f : Form12Z) (hf : formValid12 f) (k : Nat) (hk : k < 4096) :
    extCoord 12 (evalB f) (maskToFinset12 k) = (coeff12Z k f : ℚ) := by
  induction f with
  | nil => simp [evalB, coeff12Z]
  | cons p t ih =>
    rcases p with ⟨m, v⟩
    have hm : m < 4096 := hf (m, v) (by simp)
    have ht : formValid12 t := fun q hq ↦ hf q (by simp [hq])
    change extCoord 12 ((v : ℚ) • basisB m + evalB t) (maskToFinset12 k) = _
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      extCoord12_basisB_56A m hm k hk, ih ht]
    dsimp only [coeff12Z]
    by_cases hmk : m = k
    · subst hmk; simp [Int.cast_add]
    · have hbf : (m == k) = false := beq_eq_false_iff_ne.mpr hmk
      simp [hmk, hbf]

private lemma evalB_scale12Z_56A (c : ℤ) (l : Form12Z) :
    evalB (scale12Z c l) = (c : ℚ) • evalB l := by
  induction l with
  | nil => simp [evalB, scale12Z]
  | cons p t ih =>
    rcases p with ⟨m, v⟩
    dsimp only [scale12Z, evalB, List.foldr]
    by_cases h0 : c * v == 0
    · have hcv : c * v = 0 := beq_iff_eq.mp h0
      simp only [h0, ite_true]
      change evalB (scale12Z c t) = (c : ℚ) • ((v : ℚ) • basisB m + evalB t)
      rw [ih, smul_add, smul_smul, ← Int.cast_mul, hcv, Int.cast_zero, zero_smul, zero_add]
    · simp only [h0]
      change ((c * v : ℤ) : ℚ) • basisB m + evalB (scale12Z c t) =
        (c : ℚ) • ((v : ℚ) • basisB m + evalB t)
      rw [ih, smul_add, smul_smul, Int.cast_mul]

private lemma evalB_mergeAdd12Z_56A (xs ys : Form12Z) :
    evalB (mergeAdd12Z xs ys) = evalB xs + evalB ys := by
  induction xs generalizing ys with
  | nil => simp [evalB, mergeAdd12Z]
  | cons p xs ihx =>
    rcases p with ⟨i, x⟩
    induction ys with
    | nil => simp [evalB, mergeAdd12Z, mergeIns12]
    | cons q ys ihy =>
      rcases q with ⟨j, y⟩
      change evalB (if i < j then (i, x) :: mergeAdd12Z xs ((j, y) :: ys)
        else if j < i then (j, y) :: mergeIns12 i x xs (mergeAdd12Z xs) ys
        else if x + y == 0 then mergeAdd12Z xs ys else (i, x + y) :: mergeAdd12Z xs ys) = _
      split_ifs with h1 h2 h3
      · change (x : ℚ) • basisB i + evalB (mergeAdd12Z xs ((j, y) :: ys)) =
          ((x : ℚ) • basisB i + evalB xs) + evalB ((j, y) :: ys)
        rw [ihx]; abel
      · change (y : ℚ) • basisB j + evalB (mergeAdd12Z ((i, x) :: xs) ys) =
          evalB ((i, x) :: xs) + ((y : ℚ) • basisB j + evalB ys)
        rw [ihy]; abel
      · have hij : i = j := by omega
        have hxy : x + y = 0 := beq_iff_eq.mp h3
        subst hij; rw [ihx]
        change evalB xs + evalB ys =
          ((x : ℚ) • basisB i + evalB xs) + ((y : ℚ) • basisB i + evalB ys)
        have h0 : (x : ℚ) • basisB i + (y : ℚ) • basisB i = 0 := by
          rw [← add_smul, ← Int.cast_add, hxy, Int.cast_zero, zero_smul]
        calc evalB xs + evalB ys = 0 + evalB xs + evalB ys := by abel
          _ = ((x : ℚ) • basisB i + (y : ℚ) • basisB i) + evalB xs + evalB ys := by rw [h0]
          _ = ((x : ℚ) • basisB i + evalB xs) + ((y : ℚ) • basisB i + evalB ys) := by abel
      · have hij : i = j := by omega
        subst hij
        change ((x + y : ℤ) : ℚ) • basisB i + evalB (mergeAdd12Z xs ys) =
          ((x : ℚ) • basisB i + evalB xs) + ((y : ℚ) • basisB i + evalB ys)
        rw [ihx, Int.cast_add, add_smul]; abel

private lemma coeff12Z_mergeAdd12Z_56A (xs ys : Form12Z) (k : Nat) :
    coeff12Z k (mergeAdd12Z xs ys) = coeff12Z k xs + coeff12Z k ys := by
  induction xs generalizing ys with
  | nil => simp [mergeAdd12Z, coeff12Z]
  | cons p xs ihx =>
    rcases p with ⟨i, x⟩
    induction ys with
    | nil => simp [mergeAdd12Z, mergeIns12, coeff12Z]
    | cons q ys ihy =>
      rcases q with ⟨j, y⟩
      change coeff12Z k (if i < j then (i, x) :: mergeAdd12Z xs ((j, y) :: ys)
        else if j < i then (j, y) :: mergeIns12 i x xs (mergeAdd12Z xs) ys
        else if x + y == 0 then mergeAdd12Z xs ys else (i, x + y) :: mergeAdd12Z xs ys) = _
      split_ifs with h1 h2 h3
      · dsimp only [coeff12Z]; rw [ihx]; dsimp only [coeff12Z]
        by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> omega
      · dsimp only [coeff12Z]; change (if j == k then y + coeff12Z k (mergeAdd12Z ((i, x) :: xs) ys)
            else coeff12Z k (mergeAdd12Z ((i, x) :: xs) ys)) = _
        rw [ihy]; dsimp only [coeff12Z]
        by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> omega
      · have hij : i = j := by omega
        have hxy : x + y = 0 := beq_iff_eq.mp h3
        subst hij; rw [ihx]; dsimp only [coeff12Z]
        by_cases hi : i = k
        · simp [hi]; omega
        · simp [hi]
      · have hij : i = j := by omega
        subst hij; dsimp only [coeff12Z]; rw [ihx]
        by_cases hi : i = k <;> simp [hi]; omega

private lemma basisB_pair_56A (a b : Fin 12) (hab : a < b) :
    basisB (2 ^ a.val + 2 ^ b.val) = eB a * eB b := by
  have h1 : ∀ (is : List (Fin 12)) (m : Nat),
      (∀ i ∈ is, (m / 2 ^ i.val) % 2 = 0) →
      prodBitsB is (m / 2 ^ (12 - is.length)) = 1 → True := fun _ _ _ _ ↦ trivial
  fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] at hab <;>
    (try omega) <;>
    simp [basisB, prodBitsB]

private lemma extDeriv_opToLin12_eB (cols : Fin 12 → List (Nat × ℤ)) (k : Fin 12) :
    extDeriv (opToLin12 cols) (eB k) =
      (cols k).foldr (fun p acc ↦ (p.2 : ℚ) •
        (if h : p.1 < 12 then eB ⟨p.1, h⟩ else 0) + acc) 0 := by
  dsimp only [eB]
  rw [extDeriv_ι]
  let colVal (l : List (Nat × ℤ)) (a : Fin 12) : ℤ :=
    List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0 l
  have hcol : opToLin12 cols (Pi.single k 1) = fun a : Fin 12 ↦ (colVal (cols k) a : ℚ) := by
    ext a
    simp only [opToLin12, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      colVal]
  rw [hcol]
  suffices h : ∀ l : List (Nat × ℤ),
      ExteriorAlgebra.ι ℚ (fun a : Fin 12 ↦ (colVal l a : ℚ)) =
      l.foldr (fun p acc ↦ (p.2 : ℚ) • (if h : p.1 < 12 then eB ⟨p.1, h⟩ else 0) + acc) 0 from
    h (cols k)
  intro l
  induction l with
  | nil =>
    change ExteriorAlgebra.ι ℚ (0 : Fin 12 → ℚ) = 0
    exact map_zero _
  | cons p t ih =>
    have hfun : (fun a : Fin 12 ↦ (colVal (p :: t) a : ℚ)) =
        (p.2 : ℚ) • (if h : p.1 < 12 then Pi.single ⟨p.1, h⟩ (1 : ℚ) else 0) +
        (fun a : Fin 12 ↦ (colVal t a : ℚ)) := by
      ext a
      dsimp only [colVal, List.foldr_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : p.1 = a.val
      · have hlt : p.1 < 12 := h1 ▸ a.isLt
        have heq : a = ⟨p.1, hlt⟩ := Fin.ext h1.symm
        rw [heq]
        simp only [beq_self_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Pi.single_eq_same, mul_one,
          Int.cast_add]
      · have hbeq : (p.1 == a.val) = false := beq_eq_false_iff_ne.mpr h1
        rw [hbeq]
        by_cases h2 : p.1 < 12
        · have hneF : a ≠ ⟨p.1, h2⟩ := fun h ↦ h1 (congrArg Fin.val h).symm
          simp [h2, Pi.single_eq_of_ne hneF]
        · simp [h2]
    rw [hfun, map_add, map_smul, ih]
    dsimp only [List.foldr_cons]
    split_ifs with h
    · rfl
    · simp

private lemma evenCohB_sum_val {ι : Type*} (s : Finset ι) (f : ι → EvenCohB) :
    (letI : CommRing EvenCohB := evenSubalgebraCommRing 12; (∑ i ∈ s, f i).val) =
    ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val + ·) ih

private lemma evenCohB_sum_val_std {ι : Type*} (s : Finset ι) (f : ι → EvenCohB) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val + ·) ih

private lemma evenCohB_smul_val (q : ℚ) (x : EvenCohB) : (q • x).val = q • x.val := rfl

private lemma evenCohB_add_val (x y : EvenCohB) : (x + y).val = x.val + y.val := rfl

private lemma extDeriv_mul_56A (L : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ)) (x y : CohB) :
    extDeriv L (x * y) = extDeriv L x * y + x * extDeriv L y := by
  rw [extDeriv_mul, add_comm]

private lemma formValid12_of_bool_56A {l : Form12Z} (h : l.all (fun p ↦ p.1 < 4096) = true) :
    formValid12 l := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

end Phase56AHelpers

-- === SECTION 1: H^{1,1}(B₀, ℝ) (36D) & Exact 5D Kernel of the 4 Weil KS Derivatives (31/36) ===

section RealH11WeilKSKernel

/-- `B₀ = A₀ × E²` üzerinde 4 simetrik Weil Kodaira–Spencer yönü: `(0,2), (1,2), (0,3), (1,3)`. -/
def weilKSPairs : Fin 4 → Fin 6 × Fin 6 := ![(0, 2), (1, 2), (0, 3), (1, 3)]

/-- 15 index pairs for `0 ≤ p < q ≤ 5`. -/
def orderedPairs6 : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5),
    (4, 5)]

/-- Full `36`-element integer basis (`Form12Z`) of `H^{1,1}(B₀, ℝ)`:
- `0..5`: `ω_p = e_{2p} ∧ e_{2p+1}`,
- `6..20`: `Re(dz_p ∧ d̄z_q) = e_{2p} ∧ e_{2q} + e_{2p+1} ∧ e_{2q+1}`,
- `21..35`: `Im(dz_p ∧ d̄z_q) = e_{2p+1} ∧ e_{2q} - e_{2p} ∧ e_{2q+1}`. -/
def realH11Form12 (j : Fin 36) : Form12Z :=
  if h0 : j.val < 6 then
    [(2 ^ (2 * j.val) + 2 ^ (2 * j.val + 1), 1)]
  else if h1 : j.val < 21 then
    let pq := orderedPairs6 ⟨j.val - 6, by omega⟩
    let p := pq.1.val
    let q := pq.2.val
    [(2 ^ (2 * p) + 2 ^ (2 * q), 1), (2 ^ (2 * p + 1) + 2 ^ (2 * q + 1), 1)]
  else
    let pq := orderedPairs6 ⟨j.val - 21, by omega⟩
    let p := pq.1.val
    let q := pq.2.val
    [(2 ^ (2 * p + 1) + 2 ^ (2 * q), 1), (2 ^ (2 * p) + 2 ^ (2 * q + 1), -1)]

lemma realH11Form12_even : ∀ j : Fin 36, formEven12 (realH11Form12 j) := by
  have h : ∀ j : Fin 36, isEven12Bool (realH11Form12 j) = true := by decide +kernel
  exact fun j ↦ formEven12_of_bool (h j)

/-- Explicit `36`-element basis of `H^{1,1}(B₀, ℝ)` inside `EvenCohB`. -/
noncomputable def realH11EvenBasis (j : Fin 36) : EvenCohB :=
  evalEvenB (realH11Form12 j) (realH11Form12_even j)

/-- The `36`-dimensional real `(1,1)`-Hodge subspace `H^{1,1}(B₀, ℚ)` on `B₀ = A₀ × E²`. -/
noncomputable def realH11SubspaceB : Submodule ℚ EvenCohB :=
  Submodule.span ℚ (Set.range realH11EvenBasis)

/-- Index correspondence between `su22OpCols 7..14` and the 4 symmetric Weil KS derivatives. -/
def weilKSToSU22Pair : Fin 4 → Fin 15 × Fin 15 :=
  ![(7, 8), (11, 12), (9, 10), (13, 14)]

lemma symKSDeriv2Pair_real_eq_su22GenOp (t : Fin 4) (x : CohB) :
    symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 (x, 0) =
      (extDeriv (su22GenOp (weilKSToSU22Pair t).1) x,
       -extDeriv (su22GenOp (weilKSToSU22Pair t).2) x) := by
  have hre_mat : ∀ (t0 : Fin 4) (a b : Fin 12),
      List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (ksRe2Cols (weilKSPairs t0).1 (weilKSPairs t0).2 b) +
      List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (ksRe2Cols (weilKSPairs t0).2 (weilKSPairs t0).1 b) =
      List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (su22OpCols (weilKSToSU22Pair t0).1 b) := by decide +kernel
  have him_mat : ∀ (t0 : Fin 4) (a b : Fin 12),
      List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (ksIm2Cols (weilKSPairs t0).1 (weilKSPairs t0).2 b) +
      List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (ksIm2Cols (weilKSPairs t0).2 (weilKSPairs t0).1 b) =
      -(List.foldr (fun p (acc : ℤ) ↦ if p.1 == a.val then p.2 + acc else acc) 0
          (su22OpCols (weilKSToSU22Pair t0).2 b)) := by decide +kernel
  have hre : opToLin12 (ksRe2Cols (weilKSPairs t).1 (weilKSPairs t).2) +
      opToLin12 (ksRe2Cols (weilKSPairs t).2 (weilKSPairs t).1) =
      su22GenOp (weilKSToSU22Pair t).1 := by
    apply LinearMap.ext; intro v; funext a
    simp only [LinearMap.add_apply, Pi.add_apply, su22GenOp, opToLin12, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Int.cast_add, hre_mat t a b]
  have him : opToLin12 (ksIm2Cols (weilKSPairs t).1 (weilKSPairs t).2) +
      opToLin12 (ksIm2Cols (weilKSPairs t).2 (weilKSPairs t).1) =
      -su22GenOp (weilKSToSU22Pair t).2 := by
    apply LinearMap.ext; intro v; funext a
    simp only [LinearMap.add_apply, LinearMap.neg_apply, Pi.add_apply, Pi.neg_apply, su22GenOp,
      opToLin12, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_neg_distrib, ← neg_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Int.cast_add, him_mat t a b, Int.cast_neg]
  have hext_one : ∀ L : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ), extDeriv L 1 = 0 := fun L ↦ by
    have h := extDeriv_mul_56A L 1 1
    rw [one_mul, mul_one, one_mul] at h
    have h2 := congrArg (· - extDeriv L 1) h
    simp only [sub_self, add_sub_cancel_right] at h2
    exact h2.symm
  have hext_add : ∀ (L₁ L₂ : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ)) (z : CohB),
      extDeriv (L₁ + L₂) z = extDeriv L₁ z + extDeriv L₂ z := by
    intro L₁ L₂ z
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      have h0 : ∀ L : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ),
          extDeriv L (algebraMap ℚ CohB r) = 0 := fun L ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hext_one, smul_zero]
      rw [h0, h0, h0, add_zero]
    | ι v => simp [extDeriv_ι, map_add]
    | mul a b ha hb =>
      rw [extDeriv_mul_56A, extDeriv_mul_56A, extDeriv_mul_56A, ha, hb]; noncomm_ring
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
  have hext_neg : ∀ (L : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ)) (z : CohB),
      extDeriv (-L) z = -extDeriv L z := by
    intro L z
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      have h0 : ∀ L' : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ),
          extDeriv L' (algebraMap ℚ CohB r) = 0 := fun L' ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hext_one, smul_zero]
      rw [h0, h0, neg_zero]
    | ι v => simp [extDeriv_ι]
    | mul a b ha hb =>
      rw [extDeriv_mul_56A, extDeriv_mul_56A, ha, hb]; noncomm_ring
    | add a b ha hb => rw [map_add, map_add, ha, hb]; abel
  dsimp only [symKSDeriv2Pair, ksDeriv2Pair]
  simp only [map_zero, sub_zero, zero_add]
  ext
  · change extDeriv (opToLin12 (ksRe2Cols (weilKSPairs t).1 (weilKSPairs t).2)) x +
        extDeriv (opToLin12 (ksRe2Cols (weilKSPairs t).2 (weilKSPairs t).1)) x = _
    rw [← hext_add, hre]
  · change extDeriv (opToLin12 (ksIm2Cols (weilKSPairs t).1 (weilKSPairs t).2)) x +
        extDeriv (opToLin12 (ksIm2Cols (weilKSPairs t).2 (weilKSPairs t).1)) x = _
    rw [← hext_add, him, hext_neg]

/-- **THE 4 WEIL KS DERIVATIVES COMPLETELY ANNIHILATE `su22FullHorizontalAlgebra 1`
(`symKSDeriv2Pair_eq_zero_of_mem_su22FullHorizontalAlgebra`)**:
For **EVERY** element `x` in `su22FullHorizontalAlgebra 1` and every Weil KS direction `t : Fin 4`,
`symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 (x.val, 0) = (0, 0)`! -/
theorem symKSDeriv2Pair_eq_zero_of_mem_su22FullHorizontalAlgebra (t : Fin 4) (x : EvenCohB)
    (hx : x ∈ su22FullHorizontalAlgebra 1) :
    symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 (x.val, 0) = (0, 0) := by
  rw [symKSDeriv2Pair_real_eq_su22GenOp,
    su22FullHorizontalAlgebra_annihilated_by_su22 (weilKSToSU22Pair t).1 x hx,
    su22FullHorizontalAlgebra_annihilated_by_su22 (weilKSToSU22Pair t).2 x hx, neg_zero]

private lemma extCoord12_extDeriv_su22_pair (g : Fin 15) (a b : Fin 12) (hab : a < b)
    (m : Nat) (hm : m < 4096) :
    extCoord 12 (extDeriv (su22GenOp g) (basisB (2 ^ a.val + 2 ^ b.val))) (maskToFinset12 m) =
      (coeff12Z m (deriv12Z (su22OpCols g) [(2 ^ a.val + 2 ^ b.val, 1)]) : ℚ) := by
  have hlen : ∀ (g0 : Fin 15) (c0 : Fin 12), (su22OpCols g0 c0).length ≤ 1 := by decide +kernel
  have hpair_eval : ∀ (u v : Fin 12),
      eB u * eB v =
        if u < v then basisB (2 ^ u.val + 2 ^ v.val)
        else if v < u then -basisB (2 ^ v.val + 2 ^ u.val)
        else 0 := fun u v ↦ by
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte]; exact (basisB_pair_56A u v huv).symm
    · by_cases hvu : v < u
      · simp only [huv, hvu, ↓reduceIte]
        have hanti : eB u * eB v + eB v * eB u = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
        rw [basisB_pair_56A v u hvu]; exact eq_neg_of_add_eq_zero_left hanti
      · have heq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
        subst heq; simp only [lt_irrefl, ↓reduceIte]; exact ExteriorAlgebra.ι_sq_zero _
  have hterm : ∀ (c d : Fin 12) (isLeft : Bool),
      (if isLeft then extDeriv (su22GenOp g) (eB c) * eB d
       else eB d * extDeriv (su22GenOp g) (eB c)) =
      match su22OpCols g c with
      | [] => 0
      | (k, s) :: _ =>
        if hk : k < 12 then
          let u : Fin 12 := if isLeft then ⟨k, hk⟩ else d
          let v : Fin 12 := if isLeft then d else ⟨k, hk⟩
          (s : ℚ) • (if u < v then basisB (2 ^ u.val + 2 ^ v.val)
            else if v < u then -basisB (2 ^ v.val + 2 ^ u.val) else 0)
        else 0 := by
    intro c d isLeft
    have hl := hlen g c
    dsimp only [su22GenOp]
    rw [extDeriv_opToLin12_eB]
    cases hcol : su22OpCols g c with
    | nil => cases isLeft <;> simp
    | cons p t =>
      rcases p with ⟨k, s⟩
      have ht : t = [] := by rw [hcol] at hl; cases t <;> simp_all
      subst ht
      simp only [List.foldr_cons, List.foldr_nil, add_zero]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k < 12
        · simp only [hk, ↓reduceDIte, Algebra.mul_smul_comm]
          rw [hpair_eval d ⟨k, hk⟩]
        · simp [hk]
      · simp only [↓reduceIte]
        by_cases hk : k < 12
        · simp only [hk, ↓reduceDIte, Algebra.smul_mul_assoc]
          rw [hpair_eval ⟨k, hk⟩ d]
        · simp [hk]
  rw [basisB_pair_56A a b hab, extDeriv_mul_56A]
  have hl := hterm a b true
  have hr := hterm b a false
  simp only [↓reduceIte, Bool.false_eq_true] at hl hr
  rw [hl, hr, map_add, Pi.add_apply]
  have hgen_lt : ∀ x y : Fin 12, x < y → 2 ^ x.val + 2 ^ y.val < 4096 := by decide
  have heval_pair : ∀ (s : ℤ) (u v : Fin 12),
      extCoord 12 ((s : ℚ) • (if u < v then basisB (2 ^ u.val + 2 ^ v.val)
        else if v < u then -basisB (2 ^ v.val + 2 ^ u.val) else 0)) (maskToFinset12 m) =
      ((if u < v then if 2 ^ u.val + 2 ^ v.val == m then s else 0
        else if v < u then if 2 ^ v.val + 2 ^ u.val == m then -s else 0
        else 0 : ℤ) : ℚ) := by
    intro s u v
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul,
        extCoord12_basisB_56A _ (hgen_lt u v huv) m hm]
      by_cases heq : 2 ^ u.val + 2 ^ v.val = m <;> simp [heq]
    · by_cases hvu : v < u
      · simp only [huv, hvu, ↓reduceIte, map_smul, map_neg, Pi.smul_apply, Pi.neg_apply,
          smul_eq_mul, extCoord12_basisB_56A _ (hgen_lt v u hvu) m hm]
        by_cases heq : 2 ^ v.val + 2 ^ u.val = m <;> simp [heq]
      · simp [huv, hvu]
  let termCoeffL (c d : Fin 12) : ℤ :=
    match su22OpCols g c with
    | [] => 0
    | (k, s) :: _ =>
      if hk : k < 12 then
        if (⟨k, hk⟩ : Fin 12) < d then if 2 ^ k + 2 ^ d.val == m then s else 0
        else if d < (⟨k, hk⟩ : Fin 12) then if 2 ^ d.val + 2 ^ k == m then -s else 0
        else 0
      else 0
  let termCoeffR (c d : Fin 12) : ℤ :=
    match su22OpCols g c with
    | [] => 0
    | (k, s) :: _ =>
      if hk : k < 12 then
        if d < (⟨k, hk⟩ : Fin 12) then if 2 ^ d.val + 2 ^ k == m then s else 0
        else if (⟨k, hk⟩ : Fin 12) < d then if 2 ^ k + 2 ^ d.val == m then -s else 0
        else 0
      else 0
  have heval_l : extCoord 12 (match su22OpCols g a with
      | [] => 0
      | (k, s) :: _ =>
        if hk : k < 12 then
          (s : ℚ) • (if (⟨k, hk⟩ : Fin 12) < b then basisB (2 ^ k + 2 ^ b.val)
            else if b < (⟨k, hk⟩ : Fin 12) then -basisB (2 ^ b.val + 2 ^ k) else 0)
        else 0) (maskToFinset12 m) = (termCoeffL a b : ℚ) := by
    dsimp only [termCoeffL]
    cases su22OpCols g a with
    | nil => simp
    | cons p t =>
      rcases p with ⟨k, s⟩
      dsimp only
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte]
        exact heval_pair s ⟨k, hk⟩ b
      · simp [hk]
  have heval_r : extCoord 12 (match su22OpCols g b with
      | [] => 0
      | (k, s) :: _ =>
        if hk : k < 12 then
          (s : ℚ) • (if a < (⟨k, hk⟩ : Fin 12) then basisB (2 ^ a.val + 2 ^ k)
            else if (⟨k, hk⟩ : Fin 12) < a then -basisB (2 ^ k + 2 ^ a.val) else 0)
        else 0) (maskToFinset12 m) = (termCoeffR b a : ℚ) := by
    dsimp only [termCoeffR]
    cases su22OpCols g b with
    | nil => simp
    | cons p t =>
      rcases p with ⟨k, s⟩
      dsimp only
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte]
        exact heval_pair s a ⟨k, hk⟩
      · simp [hk]
  rw [heval_l, heval_r, ← Int.cast_add]
  congr 1
  have hchk : ∀ (g0 : Fin 15) (a0 b0 : Fin 12), a0 < b0 →
      let t1 : Form12Z :=
        match su22OpCols g0 a0 with
        | [] => []
        | (k, s) :: _ =>
          if k < 12 then
            if k < b0.val then [(2 ^ k + 2 ^ b0.val, s)]
            else if b0.val < k then [(2 ^ b0.val + 2 ^ k, -s)]
            else []
          else []
      let t2 : Form12Z :=
        match su22OpCols g0 b0 with
        | [] => []
        | (k, s) :: _ =>
          if k < 12 then
            if a0.val < k then [(2 ^ a0.val + 2 ^ k, s)]
            else if k < a0.val then [(2 ^ k + 2 ^ a0.val, -s)]
            else []
          else []
      mergeAdd12Z t1 t2 = deriv12Z (su22OpCols g0) [(2 ^ a0.val + 2 ^ b0.val, 1)] := by
    decide +kernel
  rw [← hchk g a b hab, coeff12Z_mergeAdd12Z_56A]
  congr 1
  · dsimp only [termCoeffL]
    cases su22OpCols g a with
    | nil => rfl
    | cons p _ =>
      rcases p with ⟨k, s⟩
      dsimp only
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        by_cases h1 : k < b.val
        · have h1f : (⟨k, hk⟩ : Fin 12) < b := Fin.mk_lt_mk.mpr h1
          simp only [h1, h1f, ↓reduceIte, coeff12Z, add_zero]
        · by_cases h2 : b.val < k
          · have h1nf : ¬ (⟨k, hk⟩ : Fin 12) < b := fun h ↦ h1 h
            have h2f : b < (⟨k, hk⟩ : Fin 12) := Fin.mk_lt_mk.mpr h2
            simp only [h1, h2, h1nf, h2f, ↓reduceIte, coeff12Z, add_zero]
          · have h1nf : ¬ (⟨k, hk⟩ : Fin 12) < b := fun h ↦ h1 h
            have h2nf : ¬ b < (⟨k, hk⟩ : Fin 12) := fun h ↦ h2 h
            simp only [h1, h2, h1nf, h2nf, ↓reduceIte, coeff12Z]
      · simp [hk, coeff12Z]
  · dsimp only [termCoeffR]
    cases su22OpCols g b with
    | nil => rfl
    | cons p _ =>
      rcases p with ⟨k, s⟩
      dsimp only
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        by_cases h1 : a.val < k
        · have h1f : a < (⟨k, hk⟩ : Fin 12) := Fin.mk_lt_mk.mpr h1
          simp only [h1, h1f, ↓reduceIte, coeff12Z, add_zero]
        · by_cases h2 : k < a.val
          · have h1nf : ¬ a < (⟨k, hk⟩ : Fin 12) := fun h ↦ h1 h
            have h2f : (⟨k, hk⟩ : Fin 12) < a := Fin.mk_lt_mk.mpr h2
            simp only [h1, h2, h1nf, h2f, ↓reduceIte, coeff12Z, add_zero]
          · have h1nf : ¬ a < (⟨k, hk⟩ : Fin 12) := fun h ↦ h1 h
            have h2nf : ¬ (⟨k, hk⟩ : Fin 12) < a := fun h ↦ h2 h
            simp only [h1, h2, h1nf, h2nf, ↓reduceIte, coeff12Z]
      · simp [hk, coeff12Z]

private lemma extCoord12_extDeriv_su22_realH11 (g : Fin 15) (j : Fin 36) (m : Nat) (hm : m < 4096) :
    extCoord 12 (extDeriv (su22GenOp g) (realH11EvenBasis j).val) (maskToFinset12 m) =
      (coeff12Z m (deriv12Z (su22OpCols g) (realH11Form12 j)) : ℚ) := by
  have hvalid : ∀ (g0 : Fin 15) (j0 : Fin 36),
      (deriv12Z (su22OpCols g0) (realH11Form12 j0)).all (fun p ↦ p.1 < 4096) = true := by
    decide +kernel
  have hpair_eq : ∀ (g0 : Fin 15) (m1 m2 : Nat) (s2 : ℤ),
      coeff12Z m (deriv12Z (su22OpCols g0) [(m1, 1), (m2, s2)]) =
        coeff12Z m (deriv12Z (su22OpCols g0) [(m1, 1)]) +
        s2 * coeff12Z m (deriv12Z (su22OpCols g0) [(m2, 1)]) := by
    intro g0 m1 m2 s2
    have hsc : ∀ (c : ℤ) (l : Form12Z), coeff12Z m (scale12Z c l) = c * coeff12Z m l := by
      intro c l
      induction l with
      | nil => simp [scale12Z, coeff12Z]
      | cons p t ih =>
        rcases p with ⟨k, v⟩
        dsimp only [scale12Z]
        by_cases h0 : c * v == 0
        · have hcv : c * v = 0 := beq_iff_eq.mp h0
          simp only [h0, ↓reduceIte, ih]; dsimp only [coeff12Z]
          by_cases hkm : k = m <;> simp [hkm, mul_add, hcv]
        · rw [ite_eq_right h0]; dsimp only [coeff12Z]; rw [ih]
          by_cases hkm : k = m <;> simp [hkm, mul_add]
    dsimp only [deriv12Z]
    rw [coeff12Z_mergeAdd12Z_56A, coeff12Z_mergeAdd12Z_56A, coeff12Z_mergeAdd12Z_56A,
      coeff12Z_mergeAdd12Z_56A, hsc, hsc, hsc]
    simp [coeff12Z]
  dsimp only [realH11EvenBasis, evalEvenB, realH11Form12]
  split_ifs with h0 h1
  · simp only [evalB, List.foldr_cons, List.foldr_nil, Int.cast_one, one_smul, add_zero]
    have hlt : (⟨2 * j.val, by omega⟩ : Fin 12) < ⟨2 * j.val + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    exact extCoord12_extDeriv_su22_pair g ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ hlt m hm
  · let pq := orderedPairs6 ⟨j.val - 6, by omega⟩
    have hpq : pq.1.val < pq.2.val := by
      have hord : ∀ i : Fin 15, (orderedPairs6 i).1.val < (orderedPairs6 i).2.val := by decide
      exact hord ⟨j.val - 6, by omega⟩
    simp only [evalB, List.foldr_cons, List.foldr_nil, Int.cast_one, one_smul, add_zero, map_add,
      Pi.add_apply]
    have ha : (⟨2 * pq.1.val, by omega⟩ : Fin 12) < ⟨2 * pq.2.val, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hb : (⟨2 * pq.1.val + 1, by omega⟩ : Fin 12) < ⟨2 * pq.2.val + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    rw [extCoord12_extDeriv_su22_pair g ⟨2 * pq.1.val, by omega⟩ ⟨2 * pq.2.val, by omega⟩ ha m hm,
      extCoord12_extDeriv_su22_pair g ⟨2 * pq.1.val + 1, by omega⟩ ⟨2 * pq.2.val + 1, by omega⟩
        hb m hm, hpair_eq]
    push_cast; ring
  · let pq := orderedPairs6 ⟨j.val - 21, by omega⟩
    have hpq : pq.1.val < pq.2.val := by
      have hord : ∀ i : Fin 15, (orderedPairs6 i).1.val < (orderedPairs6 i).2.val := by decide
      exact hord ⟨j.val - 21, by omega⟩
    simp only [evalB, List.foldr_cons, List.foldr_nil, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul, add_zero, map_add, map_neg, Pi.add_apply, Pi.neg_apply]
    have ha : (⟨2 * pq.1.val + 1, by omega⟩ : Fin 12) < ⟨2 * pq.2.val, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hb : (⟨2 * pq.1.val, by omega⟩ : Fin 12) < ⟨2 * pq.2.val + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    rw [extCoord12_extDeriv_su22_pair g ⟨2 * pq.1.val + 1, by omega⟩ ⟨2 * pq.2.val, by omega⟩
        ha m hm,
      extCoord12_extDeriv_su22_pair g ⟨2 * pq.1.val, by omega⟩ ⟨2 * pq.2.val + 1, by omega⟩
        hb m hm, hpair_eq]
    push_cast; ring

private lemma realH11_su22Hor_gens :
    (realH11EvenBasis 0 + realH11EvenBasis 1 + realH11EvenBasis 2 + realH11EvenBasis 3) =
      ⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩ ∧
    realH11EvenBasis 4 = eW4B ∧
    realH11EvenBasis 5 = eW5B ∧
    realH11EvenBasis 20 = eReB ∧
    realH11EvenBasis 35 = eImB := by
  have hp := basisB_pair_56A
  have hf0 : realH11Form12 0 = [(2 ^ (0 : Fin 12).val + 2 ^ (1 : Fin 12).val, 1)] := by decide
  have hf1 : realH11Form12 1 = [(2 ^ (2 : Fin 12).val + 2 ^ (3 : Fin 12).val, 1)] := by decide
  have hf2 : realH11Form12 2 = [(2 ^ (4 : Fin 12).val + 2 ^ (5 : Fin 12).val, 1)] := by decide
  have hf3 : realH11Form12 3 = [(2 ^ (6 : Fin 12).val + 2 ^ (7 : Fin 12).val, 1)] := by decide
  have hf4 : realH11Form12 4 = [(2 ^ (8 : Fin 12).val + 2 ^ (9 : Fin 12).val, 1)] := by decide
  have hf5 : realH11Form12 5 = [(2 ^ (10 : Fin 12).val + 2 ^ (11 : Fin 12).val, 1)] := by decide
  have hf20 : realH11Form12 20 =
      [(2 ^ (8 : Fin 12).val + 2 ^ (10 : Fin 12).val, 1),
       (2 ^ (9 : Fin 12).val + 2 ^ (11 : Fin 12).val, 1)] := by decide
  have hf35 : realH11Form12 35 =
      [(2 ^ (9 : Fin 12).val + 2 ^ (10 : Fin 12).val, 1),
       (2 ^ (8 : Fin 12).val + 2 ^ (11 : Fin 12).val, -1)] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change evalB (realH11Form12 0) + evalB (realH11Form12 1) + evalB (realH11Form12 2) +
        evalB (realH11Form12 3) = pullA (kahlerA 1)
    rw [hf0, hf1, hf2, hf3]
    dsimp only [evalB, List.foldr_cons, List.foldr_nil, kahlerA]
    simp only [Int.cast_one, one_smul, add_zero, inv_one, map_add, map_mul, pullA_eA]
    rw [hp 0 1 (by decide), hp 2 3 (by decide), hp 4 5 (by decide), hp 6 7 (by decide)]
    rfl
  · apply Subtype.ext
    change evalB (realH11Form12 4) = pullE (eE 0 * eE 1)
    rw [hf4]
    dsimp only [evalB, List.foldr_cons, List.foldr_nil]
    simp only [Int.cast_one, one_smul, add_zero, map_mul, pullE_eE]
    exact hp 8 9 (by decide)
  · apply Subtype.ext
    change evalB (realH11Form12 5) = pullE (eE 2 * eE 3)
    rw [hf5]
    dsimp only [evalB, List.foldr_cons, List.foldr_nil]
    simp only [Int.cast_one, one_smul, add_zero, map_mul, pullE_eE]
    exact hp 10 11 (by decide)
  · apply Subtype.ext
    change evalB (realH11Form12 20) = pullE reG25E
    rw [hf20]
    dsimp only [evalB, List.foldr_cons, List.foldr_nil, reG25E]
    simp only [Int.cast_one, one_smul, add_zero, map_add, map_mul, pullE_eE]
    rw [hp 8 10 (by decide), hp 9 11 (by decide)]
    rfl
  · apply Subtype.ext
    change evalB (realH11Form12 35) = pullE imG25E
    rw [hf35]
    dsimp only [evalB, List.foldr_cons, List.foldr_nil, imG25E]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, map_sub, map_mul, pullE_eE]
    rw [hp 9 10 (by decide), hp 8 11 (by decide)]
    exact (sub_eq_add_neg _ _).symm

private def realH11PivotMask (j : Fin 36) : Nat :=
  match realH11Form12 j with
  | (m, _) :: _ => m
  | [] => 0

private def realH11NonHorPivot (j : Fin 36) : Fin 4 × Nat :=
  match j.val with
  | 6 => (0, 20) | 7 => (1, 5) | 8 => (0, 80) | 9 => (0, 272) | 10 => (0, 1040)
  | 11 => (0, 5) | 12 => (1, 80) | 13 => (1, 272) | 14 => (1, 1040) | 15 => (0, 65)
  | 16 => (0, 257) | 17 => (0, 1025) | 18 => (2, 257) | 19 => (2, 1025)
  | 21 => (0, 24) | 22 => (1, 6) | 23 => (0, 96) | 24 => (0, 288) | 25 => (0, 1056)
  | 26 => (0, 6) | 27 => (1, 96) | 28 => (1, 288) | 29 => (1, 1056) | 30 => (0, 66)
  | 31 => (0, 258) | 32 => (0, 1026) | 33 => (2, 258) | 34 => (2, 1026)
  | _ => (0, 0)

private def isNonHorIdx (j : Fin 36) : Bool :=
  (6 ≤ j.val && j.val ≤ 19) || (21 ≤ j.val && j.val ≤ 34)

/-- **EXACT `5D` KERNEL (`31/36`) OF THE 4 WEIL KS DERIVATIVES ON `H^{1,1}(B₀, ℝ)` (`36D`)
(`weilSixfold_realH11_weilKS_kernel_eq_su22Hor`)**:
1. `LinearIndependent ℚ realH11EvenBasis` and `Module.finrank ℚ realH11SubspaceB = 36`,
2. `su22HorH11Subspace 1 ≤ realH11SubspaceB` and `Module.finrank ℚ (su22HorH11Subspace 1) = 5`,
3. **Exact `5D` Kernel Theorem (`rank = 31/36`)**: For every `F ∈ realH11SubspaceB`:
   `(∀ t : Fin 4, symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 (F.val, 0) = (0, 0)) ↔
     F ∈ su22HorH11Subspace 1`! -/
theorem weilSixfold_realH11_weilKS_kernel_eq_su22Hor :
    LinearIndependent ℚ realH11EvenBasis ∧
    Module.finrank ℚ realH11SubspaceB = 36 ∧
    su22HorH11Subspace 1 ≤ realH11SubspaceB ∧
    Module.finrank ℚ (su22HorH11Subspace 1) = 5 ∧
    (∀ F ∈ realH11SubspaceB,
      (∀ t : Fin 4, symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 (F.val, 0) = (0, 0)) ↔
        F ∈ su22HorH11Subspace 1) := by
  have hvalid36 : ∀ j : Fin 36, formValid12 (realH11Form12 j) := by
    have h : ∀ j : Fin 36, (realH11Form12 j).all (fun p ↦ p.1 < 4096) = true := by decide +kernel
    exact fun j ↦ formValid12_of_bool_56A (h j)
  have hpiv_lt : ∀ j : Fin 36, realH11PivotMask j < 4096 := by decide +kernel
  have hpiv_diag : ∀ i j : Fin 36,
      coeff12Z (realH11PivotMask i) (realH11Form12 j) = if j = i then 1 else 0 := by decide +kernel
  -- 1. Linear independence of the 36 basis forms
  have hLI : LinearIndependent ℚ realH11EvenBasis := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x : EvenCohB ↦
      extCoord 12 ((evenSubalgebra 12).val x) (maskToFinset12 (realH11PivotMask i))) hc
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h0
    have hcoord : ∀ j : Fin 36,
        extCoord 12 ((evenSubalgebra 12).val (realH11EvenBasis j))
          (maskToFinset12 (realH11PivotMask i)) =
          if j = i then 1 else 0 := fun j ↦ by
      change extCoord 12 (evalB (realH11Form12 j)) (maskToFinset12 (realH11PivotMask i)) = _
      rw [extCoord12_evalB_56A _ (hvalid36 j) _ (hpiv_lt i), hpiv_diag i j]
      by_cases hji : j = i <;> simp [hji]
    simp_rw [hcoord] at h0
    simpa using h0
  have hfin36 : Module.finrank ℚ realH11SubspaceB = 36 := by
    change Module.finrank ℚ (Submodule.span ℚ (Set.range realH11EvenBasis)) = 36
    exact (finrank_span_eq_card hLI).trans (Fintype.card_fin 36)
  -- 2. `su22HorH11Subspace 1 ≤ realH11SubspaceB` & `finrank = 5`
  rcases realH11_su22Hor_gens with ⟨hwA, he4, he5, heR, heI⟩
  have hmem36 : ∀ j : Fin 36, realH11EvenBasis j ∈ realH11SubspaceB := fun j ↦
    Submodule.subset_span ⟨j, rfl⟩
  have hsub_le : su22HorH11Subspace 1 ≤ realH11SubspaceB := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · rw [← hwA]
      exact add_mem (add_mem (add_mem (hmem36 0) (hmem36 1)) (hmem36 2)) (hmem36 3)
    · exact show eW4B ∈ realH11SubspaceB from he4 ▸ hmem36 4
    · exact show eW5B ∈ realH11SubspaceB from he5 ▸ hmem36 5
    · exact show eReB ∈ realH11SubspaceB from heR ▸ hmem36 20
    · exact show eImB ∈ realH11SubspaceB from heI ▸ hmem36 35
  let hor5 : Fin 5 → EvenCohB :=
    ![⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩, eW4B, eW5B, eReB, eImB]
  have hhor5_span : su22HorH11Subspace 1 = Submodule.span ℚ (Set.range hor5) := by
    dsimp only [su22HorH11Subspace]
    congr 1; ext x
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [hor5, eW4B, eW5B, eReB, eImB]
  have hhor5_LI : LinearIndependent ℚ hor5 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • realH11EvenBasis 0 + c 0 • realH11EvenBasis 1 + c 0 • realH11EvenBasis 2 +
        c 0 • realH11EvenBasis 3 + c 1 • realH11EvenBasis 4 + c 2 • realH11EvenBasis 5 +
        c 3 • realH11EvenBasis 20 + c 4 • realH11EvenBasis 35 = 0 := by
      rw [Fin.sum_univ_five] at hc
      dsimp only [hor5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      rw [← hwA, ← he4, ← he5, ← heR, ← heI] at hc
      simpa only [smul_add, add_assoc] using hc
    let c36 : Fin 36 → ℚ := fun j ↦
      if j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 then c 0
      else if j = 4 then c 1
      else if j = 5 then c 2
      else if j = 20 then c 3
      else if j = 35 then c 4
      else 0
    have h36 : ∑ j : Fin 36, c36 j • realH11EvenBasis j = 0 := by
      have hS : ({0, 1, 2, 3, 4, 5, 20, 35} : Finset (Fin 36)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hS (fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        dsimp only [c36]
        simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1,
          hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2])]
      have h0n : (0 : Fin 36) ∉ ({1, 2, 3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h1n : (1 : Fin 36) ∉ ({2, 3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h2n : (2 : Fin 36) ∉ ({3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h3n : (3 : Fin 36) ∉ ({4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h4n : (4 : Fin 36) ∉ ({5, 20, 35} : Finset (Fin 36)) := by decide
      have h5n : (5 : Fin 36) ∉ ({20, 35} : Finset (Fin 36)) := by decide
      have h20n : (20 : Fin 36) ∉ ({35} : Finset (Fin 36)) := by decide
      rw [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
        Finset.sum_insert h3n, Finset.sum_insert h4n, Finset.sum_insert h5n,
        Finset.sum_insert h20n, Finset.sum_singleton]
      have hval : c36 0 = c 0 ∧ c36 1 = c 0 ∧ c36 2 = c 0 ∧ c36 3 = c 0 ∧
          c36 4 = c 1 ∧ c36 5 = c 2 ∧ c36 20 = c 3 ∧ c36 35 = c 4 := by
        refine ⟨by simp [c36], by simp [c36], by simp [c36], by simp [c36],
          by simp [c36], by simp [c36], by simp [c36], by simp [c36]⟩
      rw [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2.1,
        hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2]
      rw [← hsum]; abel
    have hall0 := Fintype.linearIndependent_iff.mp hLI c36 h36
    intro i; fin_cases i
    · simpa [c36] using hall0 0
    · simpa [c36] using hall0 4
    · simpa [c36] using hall0 5
    · simpa [c36] using hall0 20
    · simpa [c36] using hall0 35
  have hfin5 : Module.finrank ℚ (su22HorH11Subspace 1) = 5 := by
    rw [hhor5_span, finrank_span_eq_card hhor5_LI, Fintype.card_fin]
  -- 3. Exact 5D kernel theorem
  have hnonhor_piv_lt : ∀ j : Fin 36, (realH11NonHorPivot j).2 < 4096 := by decide +kernel
  have hnonhor_piv_chk : ∀ j : Fin 36, isNonHorIdx j = true →
      (coeff12Z (realH11NonHorPivot j).2
        (deriv12Z (su22OpCols (weilKSToSU22Pair (realH11NonHorPivot j).1).1)
          (realH11Form12 j)) ≠ 0 ∧
      ∀ k : Fin 36, k ≠ j →
        coeff12Z (realH11NonHorPivot j).2
          (deriv12Z (su22OpCols (weilKSToSU22Pair (realH11NonHorPivot j).1).1)
            (realH11Form12 k)) = 0) := by
    decide +kernel
  have hpair02 : ∀ k : Fin 36,
      coeff12Z 18 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 k)) =
        if k = 0 then -1 else if k = 2 then 1 else 0 := by decide +kernel
  have hpair03 : ∀ k : Fin 36,
      coeff12Z 66 (deriv12Z (su22OpCols (weilKSToSU22Pair 2).1) (realH11Form12 k)) =
        if k = 0 then -1 else if k = 3 then 1 else 0 := by decide +kernel
  have hpair12 : ∀ k : Fin 36,
      coeff12Z 24 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 k)) =
        if k = 1 then -1 else if k = 2 then 1 else 0 := by decide +kernel
  refine ⟨hLI, hfin36, hsub_le, hfin5, fun F hF ↦ ⟨fun hker ↦ ?_, fun hhor t ↦ ?_⟩⟩
  · have hcoeff : ∃ c : Fin 36 → ℚ, ∑ j : Fin 36, c j • realH11EvenBasis j = F := by
      have hF' : F ∈ Submodule.span ℚ (Set.range realH11EvenBasis) := hF
      rw [Submodule.mem_span_range_iff_exists_fun] at hF'
      exact hF'
    rcases hcoeff with ⟨c, rfl⟩
    have hrow : ∀ (t : Fin 4) (m : Nat) (hm : m < 4096),
        ∑ j : Fin 36, c j * (coeff12Z m
          (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 j)) : ℚ) = 0 := by
      intro t m hm
      have ht := hker t
      rw [symKSDeriv2Pair_real_eq_su22GenOp] at ht
      have hfst0 := congrArg Prod.fst ht
      have hval : (∑ j : Fin 36, c j • realH11EvenBasis j).val =
          ∑ j : Fin 36, c j • (realH11EvenBasis j).val := by
        simpa only [evenCohB_smul_val] using
          evenCohB_sum_val_std Finset.univ (fun j : Fin 36 ↦ c j • realH11EvenBasis j)
      rw [hval] at hfst0
      have h0 := congrArg (fun x : CohB ↦ extCoord 12 x (maskToFinset12 m)) hfst0
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h0
      have hterm : ∀ j : Fin 36,
          extCoord 12 (extDeriv (su22GenOp (weilKSToSU22Pair t).1) (realH11EvenBasis j).val)
            (maskToFinset12 m) =
          (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 j)) : ℚ) :=
        fun j ↦ extCoord12_extDeriv_su22_realH11 _ j m hm
      simp_rw [hterm] at h0
      exact h0
    have hc_nh : ∀ j : Fin 36, isNonHorIdx j = true → c j = 0 := by
      intro j hj
      rcases hnonhor_piv_chk j hj with ⟨hne, hzero⟩
      have hr := hrow (realH11NonHorPivot j).1 (realH11NonHorPivot j).2 (hnonhor_piv_lt j)
      rw [Finset.sum_eq_single j] at hr
      · have hneQ : ((coeff12Z (realH11NonHorPivot j).2
            (deriv12Z (su22OpCols (weilKSToSU22Pair (realH11NonHorPivot j).1).1)
              (realH11Form12 j)) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
        exact (mul_eq_zero.mp hr).resolve_right hneQ
      · intro k _ hkj; rw [hzero k hkj]; simp
      · intro h; exact absurd (Finset.mem_univ j) h
    have hc02 : c 2 = c 0 := by
      have hr := hrow 0 18 (by omega)
      simp_rw [hpair02] at hr
      have hsum : ∑ j : Fin 36,
          c j * ((if j = 0 then (-1 : ℤ) else if j = 2 then (1 : ℤ) else 0 : ℤ) : ℚ) =
          -c 0 + c 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({0, 2} : Finset (Fin 36))) (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2])]
        simp [Finset.sum_insert (by decide : (0 : Fin 36) ∉ ({2} : Finset (Fin 36)))]
      rw [hsum] at hr; linarith
    have hc03 : c 3 = c 0 := by
      have hr := hrow 2 66 (by omega)
      simp_rw [hpair03] at hr
      have hsum : ∑ j : Fin 36,
          c j * ((if j = 0 then (-1 : ℤ) else if j = 3 then (1 : ℤ) else 0 : ℤ) : ℚ) =
          -c 0 + c 3 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({0, 3} : Finset (Fin 36))) (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2])]
        simp [Finset.sum_insert (by decide : (0 : Fin 36) ∉ ({3} : Finset (Fin 36)))]
      rw [hsum] at hr; linarith
    have hc12 : c 1 = c 0 := by
      have hr := hrow 1 24 (by omega)
      simp_rw [hpair12] at hr
      have hsum : ∑ j : Fin 36,
          c j * ((if j = 1 then (-1 : ℤ) else if j = 2 then (1 : ℤ) else 0 : ℤ) : ℚ) =
          -c 1 + c 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({1, 2} : Finset (Fin 36))) (fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2])]
        simp [Finset.sum_insert (by decide : (1 : Fin 36) ∉ ({2} : Finset (Fin 36)))]
      rw [hsum] at hr; linarith
    have hcoll : ∑ j : Fin 36, c j • realH11EvenBasis j =
        c 0 • ⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩ +
        c 4 • eW4B + c 5 • eW5B + c 20 • eReB + c 35 • eImB := by
      have hS : ({0, 1, 2, 3, 4, 5, 20, 35} : Finset (Fin 36)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hS (fun j _ hj ↦ by
        have hnh : isNonHorIdx j = true := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          dsimp only [isNonHorIdx]
          have hlt := j.isLt
          have h0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
          have h1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
          have h2 : j.val ≠ 2 := fun h ↦ hj.2.2.1 (Fin.ext h)
          have h3 : j.val ≠ 3 := fun h ↦ hj.2.2.2.1 (Fin.ext h)
          have h4 : j.val ≠ 4 := fun h ↦ hj.2.2.2.2.1 (Fin.ext h)
          have h5 : j.val ≠ 5 := fun h ↦ hj.2.2.2.2.2.1 (Fin.ext h)
          have h20 : j.val ≠ 20 := fun h ↦ hj.2.2.2.2.2.2.1 (Fin.ext h)
          have h35 : j.val ≠ 35 := fun h ↦ hj.2.2.2.2.2.2.2 (Fin.ext h)
          by_cases ha : 6 ≤ j.val ∧ j.val ≤ 19
          · simp [ha.1, ha.2]
          · have hb : 21 ≤ j.val ∧ j.val ≤ 34 := by omega
            simp [hb.1, hb.2]
        rw [hc_nh j hnh, zero_smul])]
      have h0n : (0 : Fin 36) ∉ ({1, 2, 3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h1n : (1 : Fin 36) ∉ ({2, 3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h2n : (2 : Fin 36) ∉ ({3, 4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h3n : (3 : Fin 36) ∉ ({4, 5, 20, 35} : Finset (Fin 36)) := by decide
      have h4n : (4 : Fin 36) ∉ ({5, 20, 35} : Finset (Fin 36)) := by decide
      have h5n : (5 : Fin 36) ∉ ({20, 35} : Finset (Fin 36)) := by decide
      have h20n : (20 : Fin 36) ∉ ({35} : Finset (Fin 36)) := by decide
      rw [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
        Finset.sum_insert h3n, Finset.sum_insert h4n, Finset.sum_insert h5n,
        Finset.sum_insert h20n, Finset.sum_singleton]
      rw [hc12, hc02, hc03, ← hwA, ← he4, ← he5, ← heR, ← heI]
      simp only [smul_add]; abel
    rw [hcoll]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [eW4B]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [eW5B]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [eReB]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [eImB]))
  · exact symKSDeriv2Pair_eq_zero_of_mem_su22FullHorizontalAlgebra t F
      (Algebra.subset_adjoin (Set.mem_union_left _ hhor))

end RealH11WeilKSKernel

-- === SECTION 2: 18th Universal NO-GO Theorem (Split Semihomogeneous Sums) ===

section EighteenthUniversalNoGo

/-- **GENERAL `k`-BLOCK WEIGHTED POWER SUM KODAIRA–SPENCER LEIBNIZ LAW
(`symKSDeriv2Pair_sum_weighted_pow`)**:
For every `k : ℕ`, weights `r : Fin k → ℚ`, even-degree curvature family `F : Fin k → EvenCohB`, `q : ℕ`,
and KS direction `(a, b)`:
`D_{a,b}(∑_i r_i F_i^{q+1}) = (q + 1) · ∑_i r_i · (D_{a,b} F_i) ∧ F_i^q`! -/
theorem symKSDeriv2Pair_sum_weighted_pow {k : ℕ} (a b : Fin 6)
    (r : Fin k → ℚ) (F : Fin k → EvenCohB) (q : ℕ) :
    letI : CommRing EvenCohB := evenSubalgebraCommRing 12
    let ω : Fin k → CohB × CohB := fun i ↦ symKSDeriv2Pair a b ((F i).val, 0)
    symKSDeriv2Pair a b ((∑ i : Fin k, r i • (F i ^ (q + 1))).val, 0) =
      (((q + 1 : ℕ) : ℚ) • ∑ i : Fin k, r i • (cmulB (ω i) ((F i ^ q).val, 0)).1,
       ((q + 1 : ℕ) : ℚ) • ∑ i : Fin k, r i • (cmulB (ω i) ((F i ^ q).val, 0)).2) := by
  let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
  have hadd : ∀ u1 u2 v1 v2 : CohB, symKSDeriv2Pair a b (u1 + v1, u2 + v2) =
      ((symKSDeriv2Pair a b (u1, u2)).1 + (symKSDeriv2Pair a b (v1, v2)).1,
       (symKSDeriv2Pair a b (u1, u2)).2 + (symKSDeriv2Pair a b (v1, v2)).2) := fun u1 u2 v1 v2 ↦ by
    ext <;> simp only [symKSDeriv2Pair, ksDeriv2Pair, map_add] <;> abel
  have hsmul : ∀ (c : ℚ) (u1 u2 : CohB), symKSDeriv2Pair a b (c • u1, c • u2) =
      (c • (symKSDeriv2Pair a b (u1, u2)).1, c • (symKSDeriv2Pair a b (u1, u2)).2) :=
    fun c u1 u2 ↦ by
      ext <;> simp only [symKSDeriv2Pair, ksDeriv2Pair, map_smul, smul_sub, smul_add]
  have hcent : ∀ (e : EvenCohB) (z : CohB), e.val * z = z * e.val :=
    fun e z ↦ evenSubalgebra_central 12 e.prop z
  have hpow : ∀ (e : EvenCohB) (n : ℕ),
      symKSDeriv2Pair a b ((e ^ (n + 1)).val, 0) =
        (((n + 1 : ℕ) : ℚ) • (cmulB (symKSDeriv2Pair a b (e.val, 0)) ((e ^ n).val, 0)).1,
         ((n + 1 : ℕ) : ℚ) • (cmulB (symKSDeriv2Pair a b (e.val, 0)) ((e ^ n).val, 0)).2) := by
    intro e n
    induction n with
    | zero =>
      ext <;> simp [cmulB]
    | succ m ih =>
      have hmul_val1 : (e ^ (m + 1)).val = (e ^ m).val * e.val := by rw [pow_succ]; rfl
      have hmul_val2 : (e ^ (m + 2)).val = (e ^ (m + 1)).val * e.val := by rw [pow_succ]; rfl
      have heq : ((e ^ (m + 2)).val, (0 : CohB)) = cmulB ((e ^ (m + 1)).val, 0) (e.val, 0) := by
        ext
        · dsimp only [cmulB]; rw [mul_zero, sub_zero, hmul_val2]
        · simp [cmulB]
      rw [heq, symKSDeriv2Pair_cmulB, ih]
      ext
      · dsimp only [cmulB]
        simp only [mul_zero, sub_zero, zero_mul, zero_add, add_mul, Algebra.smul_mul_assoc,
          mul_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [← hmul_val1, hcent (e ^ (m + 1)) (symKSDeriv2Pair a b (e.val, 0)).1]
      · dsimp only [cmulB]
        simp only [mul_zero, sub_zero, zero_mul, zero_add, add_zero, add_mul,
          Algebra.smul_mul_assoc, mul_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [← hmul_val1, hcent (e ^ (m + 1)) (symKSDeriv2Pair a b (e.val, 0)).2]
  have hsum : ∀ (s : Finset (Fin k)) (g : Fin k → CohB),
      symKSDeriv2Pair a b (∑ i ∈ s, g i, 0) =
        (∑ i ∈ s, (symKSDeriv2Pair a b (g i, 0)).1,
         ∑ i ∈ s, (symKSDeriv2Pair a b (g i, 0)).2) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp [symKSDeriv2Pair, ksDeriv2Pair]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      have h0 : (0 : CohB) = 0 + 0 := (add_zero 0).symm
      have hlhs : symKSDeriv2Pair a b (g i + ∑ j ∈ s, g j, 0) =
          symKSDeriv2Pair a b (g i + ∑ j ∈ s, g j, 0 + 0) := by simp
      rw [hlhs, hadd, ih]
  rw [evenCohB_sum_val, hsum]
  simp only [evenCohB_smul_val]
  have hterm : ∀ i : Fin k, symKSDeriv2Pair a b (r i • (F i ^ (q + 1)).val, 0) =
      (((q + 1 : ℕ) : ℚ) • (r i • (cmulB (symKSDeriv2Pair a b ((F i).val, 0))
          ((F i ^ q).val, 0)).1),
       ((q + 1 : ℕ) : ℚ) • (r i • (cmulB (symKSDeriv2Pair a b ((F i).val, 0))
          ((F i ^ q).val, 0)).2)) := by
    intro i
    have hlhs : symKSDeriv2Pair a b (r i • (F i ^ (q + 1)).val, 0) =
        symKSDeriv2Pair a b (r i • (F i ^ (q + 1)).val, r i • (0 : CohB)) := by simp
    rw [hlhs, hsmul, hpow (F i) q]
    ext <;> exact smul_comm (r i) ((q + 1 : ℕ) : ℚ) _
  ext
  · simp_rw [hterm, Finset.smul_sum]
  · simp_rw [hterm, Finset.smul_sum]

/-- Weighted blockwise semiregularity map `σ_full(r, F) : (Fin k → CohB × CohB) →ₗ[ℚ]
(Fin 6 → CohB × CohB)` (`v ↦ ∑_i r_i · v_i ∧ F_i^q` for `q = 0..5`). -/
noncomputable def splitWeightedSemiregMap {k : ℕ} (r : Fin k → ℚ) (F : Fin k → EvenCohB) :
    (Fin k → CohB × CohB) →ₗ[ℚ] (Fin 6 → CohB × CohB) where
  toFun v := fun q ↦
    letI : CommRing EvenCohB := evenSubalgebraCommRing 12
    (∑ i : Fin k, r i • (cmulB (v i) ((F i ^ q.val).val, 0)).1,
     ∑ i : Fin k, r i • (cmulB (v i) ((F i ^ q.val).val, 0)).2)
  map_add' u w := by
    let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
    funext q; ext <;>
      (dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, cmulB]
       simp only [add_mul, mul_zero, sub_zero, zero_add, smul_add, Finset.sum_add_distrib])
  map_smul' c v := by
    let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
    funext q; ext <;>
      (dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, cmulB]
       simp only [Algebra.smul_mul_assoc, mul_zero, sub_zero, zero_add, Finset.smul_sum]
       exact Finset.sum_congr rfl fun i _ ↦ smul_comm (r i) c _)

/-- Helper: since `pullE γ` uses only indices `{8, 9, 10, 11}`, for every
`T : Finset (Fin 12)` containing `i < 8`, `extCoord 12 (pullE γ) T = 0`. -/
private lemma extCoord12_pullE_eq_zero_of_lt8 (γ : CohE) :
    ∀ T : Finset (Fin 12), (∃ i ∈ T, i.val < 8) → extCoord 12 (pullE γ) T = 0 := by
  induction γ using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro T ⟨i, hi, _⟩
    have hne : T ≠ ∅ := fun h ↦ by subst h; simp at hi
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply]
    have h1 : extCoord 12 (1 : CohB) T = 0 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one]; simp [hne]
    rw [h1, smul_zero]
  | ι v =>
    intro T ⟨i, hi, hi8⟩
    have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, Pi.smul_apply]
    have hje : pullE (ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) = eB (Fin.natAdd 8 j) :=
      pullE_eE j
    rw [hje, ← mul_one (eB (Fin.natAdd 8 j)), extCoord12_eB_mul_56A]
    split_ifs with hmem
    · have hne : T.erase (Fin.natAdd 8 j) ≠ ∅ := by
        intro hemp
        have hi_ne : i ≠ Fin.natAdd 8 j := fun h ↦ by
          have := congrArg Fin.val h; rw [Fin.val_natAdd] at this; omega
        have : i ∈ T.erase (Fin.natAdd 8 j) := Finset.mem_erase.mpr ⟨hi_ne, hi⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      have h1 : extCoord 12 (1 : CohB) (T.erase (Fin.natAdd 8 j)) = 0 := by
        dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_one]; simp [hne]
      rw [h1, mul_zero, smul_zero]
    · rw [smul_zero]
  | mul a b ha hb =>
    clear ha
    induction a using ExteriorAlgebra.induction generalizing b with
    | algebraMap r =>
      intro T hT
      rw [map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
        one_mul, map_smul, Pi.smul_apply, hb T hT, smul_zero]
    | ι v =>
      intro T ⟨i, hi, hi8⟩
      have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, map_mul, map_sum, Finset.sum_mul, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, map_smul, Algebra.smul_mul_assoc, map_smul, Pi.smul_apply]
      have hje : pullE (ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) = eB (Fin.natAdd 8 j) :=
        pullE_eE j
      rw [hje, extCoord12_eB_mul_56A]
      split_ifs with hmem
      · have hi_ne : i ≠ Fin.natAdd 8 j := fun h ↦ by
          have := congrArg Fin.val h; rw [Fin.val_natAdd] at this; omega
        have hiE : i ∈ T.erase (Fin.natAdd 8 j) := Finset.mem_erase.mpr ⟨hi_ne, hi⟩
        rw [hb _ ⟨i, hiE, hi8⟩, mul_zero, smul_zero]
      · rw [smul_zero]
    | mul x y hx hy =>
      intro T hT
      rw [mul_assoc]
      exact hx (y * b) (fun U hU ↦ hy b hb U hU) T hT
    | add x y hx hy =>
      intro T hT
      rw [add_mul, map_add, map_add, Pi.add_apply, hx b hb T hT, hy b hb T hT, add_zero]
  | add a b ha hb =>
    intro T hT
    rw [map_add, map_add, Pi.add_apply, ha T hT, hb T hT, add_zero]

private lemma intB_pullA_weilReA_mul_pullE (γ : CohE) :
    intB (pullA weilReA * pullE γ) = 0 := by
  have h4 : ∀ a b c d : Fin 8,
      extCoord 12 (pullA (eA a * eA b * eA c * eA d) * pullE γ) Finset.univ = 0 := by
    intro a b c d
    simp only [map_mul, pullA_eA, mul_assoc]
    rw [extCoord12_eB_mul_56A]; split_ifs with h1
    · rw [extCoord12_eB_mul_56A]; split_ifs with h2
      · rw [extCoord12_eB_mul_56A]; split_ifs with h3
        · rw [extCoord12_eB_mul_56A]; split_ifs with h4'
          · let T : Finset (Fin 12) :=
              ((((Finset.univ : Finset (Fin 12)).erase (Fin.castAdd 4 a)).erase
                (Fin.castAdd 4 b)).erase (Fin.castAdd 4 c)).erase (Fin.castAdd 4 d)
            have hex : ∃ i ∈ T, i.val < 8 := by
              have hcard8 : (T.filter (·.val < 8)).card > 0 := by
                have hsub : ((Finset.univ : Finset (Fin 12)).filter (·.val < 8)) \
                    ({Fin.castAdd 4 a, Fin.castAdd 4 b, Fin.castAdd 4 c,
                      Fin.castAdd 4 d} : Finset (Fin 12)) ⊆ T.filter (·.val < 8) := by
                  intro x hx
                  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                  simp only [Finset.mem_filter, T, Finset.mem_erase, Finset.mem_univ, and_true]
                  exact ⟨⟨hx.2.2.2.2, hx.2.2.2.1, hx.2.2.1, hx.2.1⟩, hx.1⟩
                have h8 : ((Finset.univ : Finset (Fin 12)).filter (·.val < 8)).card = 8 := by decide
                have h4le : ({Fin.castAdd 4 a, Fin.castAdd 4 b,
                    Fin.castAdd 4 c, Fin.castAdd 4 d} : Finset (Fin 12)).card ≤ 4 :=
                  (Finset.card_insert_le _ _).trans (by
                    have := Finset.card_insert_le (Fin.castAdd 4 b)
                      ({Fin.castAdd 4 c, Fin.castAdd 4 d} : Finset (Fin 12))
                    have := Finset.card_insert_le (Fin.castAdd 4 c)
                      ({Fin.castAdd 4 d} : Finset (Fin 12))
                    simp at this ⊢; omega)
                have hsdiff := Finset.le_card_sdiff
                  ({Fin.castAdd 4 a, Fin.castAdd 4 b,
                    Fin.castAdd 4 c, Fin.castAdd 4 d} : Finset (Fin 12))
                  ((Finset.univ : Finset (Fin 12)).filter (·.val < 8))
                have hle := Finset.card_le_card hsub
                omega
              rcases Finset.card_pos.mp hcard8 with ⟨i, hi⟩
              exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
            rw [extCoord12_pullE_eq_zero_of_lt8 γ T hex]; ring
          · ring
        · ring
      · ring
    · rfl
  have hwRe : weilReA = (cmulA (cmulA (eA 0, (1 : ℚ) • eA 1) (eA 2, (1 : ℚ) • eA 3))
      (cmulA (eA 4, (-1 : ℚ) • eA 5) (eA 6, (-1 : ℚ) • eA 7))).1 := by
    dsimp only [weilReA, weilFormA, cmulA]; simp only [one_smul, neg_smul]; noncomm_ring
  change extCoord 12 (pullA weilReA * pullE γ) Finset.univ = 0
  rw [hwRe]
  dsimp only [cmulA]
  simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
    map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc, h4,
    sub_self, add_zero, neg_zero]

/-- **18TH UNIVERSAL NO-GO THEOREM (`weilSixfold_eighteenth_nogo_split_semihomogeneous_obstructed`)**:
For **ARBITRARY** block count `k : ℕ`, **ARBITRARY** rational weights `r : Fin k → ℚ`, and **ARBITRARY** real
`(1,1)` curvature family `F : Fin k → EvenCohB` (`∀ i, F i ∈ realH11SubspaceB`):
If `∑_i r_i F_i^m ∈ su22FullHorizontalAlgebra 1` (`m = 1..6`), then:
1. **(Universal `ker(σ_full)` Membership)**: For each of the 4 Weil KS directions `t : Fin 4`, the blockwise obstruction vector
   `ω_t(i) := symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 ((F i).val, 0)` directly satisfies
   **`ω_t ∈ LinearMap.ker (splitWeightedSemiregMap r F)`** (`q = 0` traceless, `q = 1..5`
   all semiregularity components zero)!
2. **(Blindness Dichotomy)**: If all `ω_t = 0`, then `∀ i, F i ∈ su22HorH11Subspace 1`; consequently,
   for every `m : ℕ`, the weighted sum `P_m := ∑_i r_i F_i^m` is **BLIND TO ALL WEIL CLASSES**:
   - `∀ ν, contractE2 P_m.val ν ∈ lefschetzAlgA 1` (no nonzero `c•weilReA + d•weilImA` can be hit),
   - `intB (P_m.val * weilFormB.1) = 0 ∧ intB (P_m.val * weilFormB.2) = 0`,
   - `intB (P_m.val * (pullA weilReA * pullE volE)) = 0 ∧ intB (P_m.val * pullA weilReA) = 0`!
3. **(Contrapositive NO-GO Wall)**: If any Weil pairing at any power `m : ℕ` is
   nonzero, then:
   **`∃ t : Fin 4, ω_t ≠ 0 ∧ ω_t ∈ LinearMap.ker (splitWeightedSemiregMap r F)`**,
   **`LinearMap.ker (splitWeightedSemiregMap r F) ≠ ⊥`**, and
   **`¬ Function.Injective (splitWeightedSemiregMap r F)`**!! -/
theorem weilSixfold_eighteenth_nogo_split_semihomogeneous_obstructed {k : ℕ}
    (r : Fin k → ℚ) (F : Fin k → EvenCohB) (hF : ∀ i : Fin k, F i ∈ realH11SubspaceB)
    (hSU22 : ∀ m : Fin 6,
      letI : CommRing EvenCohB := evenSubalgebraCommRing 12
      (∑ i : Fin k, r i • (F i ^ (m.val + 1))) ∈ su22FullHorizontalAlgebra 1) :
    letI : CommRing EvenCohB := evenSubalgebraCommRing 12
    let ω : Fin 4 → Fin k → CohB × CohB := fun t i ↦
      symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 ((F i).val, 0)
    (∀ t : Fin 4, ω t ∈ LinearMap.ker (splitWeightedSemiregMap r F)) ∧
    ((∀ t : Fin 4, ω t = 0) →
      (∀ i : Fin k, F i ∈ su22HorH11Subspace 1) ∧
      (∀ m : ℕ,
        let Pm := (∑ i : Fin k, r i • (F i ^ m)).val
        (∀ ν : CohE, contractE2 Pm ν ∈ lefschetzAlgA 1) ∧
        (∀ (ν : CohE) (c d : ℚ), contractE2 Pm ν = c • weilReA + d • weilImA → c = 0 ∧ d = 0) ∧
        intB (Pm * weilFormB.1) = 0 ∧ intB (Pm * weilFormB.2) = 0 ∧
        intB (Pm * (pullA weilReA * pullE volE)) = 0 ∧ intB (Pm * pullA weilReA) = 0)) ∧
    ((∃ m : ℕ,
        let Pm := (∑ i : Fin k, r i • (F i ^ m)).val
        intB (Pm * weilFormB.1) ≠ 0 ∨ intB (Pm * weilFormB.2) ≠ 0 ∨
        intB (Pm * (pullA weilReA * pullE volE)) ≠ 0 ∨ intB (Pm * pullA weilReA) ≠ 0 ∨
        (∃ (ν : CohE) (c d : ℚ), (c ≠ 0 ∨ d ≠ 0) ∧ contractE2 Pm ν = c • weilReA + d • weilImA)) →
      (∃ t : Fin 4, ω t ≠ 0 ∧ ω t ∈ LinearMap.ker (splitWeightedSemiregMap r F)) ∧
      LinearMap.ker (splitWeightedSemiregMap r F) ≠ ⊥ ∧
      ¬ Function.Injective (splitWeightedSemiregMap r F)) := by
  let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
  let ω : Fin 4 → Fin k → CohB × CohB := fun t i ↦
    symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 ((F i).val, 0)
  -- Part 1: Every `ω t` lies in `ker(splitWeightedSemiregMap r F)`
  have hker : ∀ t : Fin 4, ω t ∈ LinearMap.ker (splitWeightedSemiregMap r F) := by
    intro t
    rw [LinearMap.mem_ker]
    funext q
    have h0 := symKSDeriv2Pair_eq_zero_of_mem_su22FullHorizontalAlgebra t _ (hSU22 q)
    rw [symKSDeriv2Pair_sum_weighted_pow] at h0
    have hqne : ((q.val + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    ext
    · exact (smul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hqne
    · exact (smul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hqne
  -- Helper: `intB (x.val * (pullA weilReA * pullE ν)) = 0` for all `x ∈ su22HorH11Algebra 1`!
  have hblind_weilRe : ∀ (x : EvenCohB), x ∈ su22HorH11Algebra 1 →
      intB (x.val * (pullA weilReA * pullE volE)) = 0 ∧ intB (x.val * pullA weilReA) = 0 := by
    intro x hx
    have hkw : kahlerA 1 * weilReA = 0 := ((su22_weilFourfold_exact_identities).1 1).1
    have hmult : ∀ β ∈ lefschetzAlgA 1, ∃ c : ℚ, β * weilReA = c • weilReA := by
      intro β hβ
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hβ
      · rintro y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨0, by rw [hkw, zero_smul]⟩
      · intro c; exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]⟩
      · rintro u v _ _ ⟨cu, hu⟩ ⟨cv, hv⟩
        exact ⟨cu + cv, by rw [add_mul, hu, hv, add_smul]⟩
      · rintro u v _ _ ⟨cu, hu⟩ ⟨cv, hv⟩
        exact ⟨cu * cv, by rw [mul_assoc, hv, Algebra.mul_smul_comm, hu, smul_smul, mul_comm]⟩
    have hkunn : x.val ∈ Submodule.span ℚ
        {w : CohB | ∃ α ∈ lefschetzAlgA 1, ∃ β : CohE, w = pullA α * pullE β} := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · intro v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact Submodule.subset_span ⟨kahlerA 1, Algebra.subset_adjoin rfl, 1, by simp⟩
          · exact Submodule.subset_span ⟨1, one_mem _, eE 0 * eE 1, by simp⟩
          · exact Submodule.subset_span ⟨1, one_mem _, eE 2 * eE 3, by simp⟩
          · exact Submodule.subset_span ⟨1, one_mem _, reG25E, by simp⟩
          · exact Submodule.subset_span ⟨1, one_mem _, imG25E, by simp⟩
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      · intro q
        exact Submodule.subset_span ⟨algebraMap ℚ CohA q, algebraMap_mem _ q, 1, by
          simp [AlgHom.commutes]⟩
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro a b _ _ ha hb
        change a.val * b.val ∈ _
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro u ⟨α₁, hα₁, β₁, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
          · rintro v ⟨α₂, hα₂, β₂, rfl⟩
            have hα₂_even : ∀ γ ∈ lefschetzAlgA 1, ∀ w : CohB, pullA γ * w = w * pullA γ := by
              intro γ hγ
              refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hγ
              · rintro y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
                exact evenSubalgebra_central 12 (pullA_kahlerA_mem_even 1)
              · intro c w; rw [AlgHom.commutes]; exact Algebra.commutes c w
              · intro u' v' _ _ hu' hv' w; rw [map_add, add_mul, mul_add, hu' w, hv' w]
              · intro u' v' _ _ hu' hv' w
                rw [map_mul, mul_assoc, hv' w, ← mul_assoc, hu' w, mul_assoc]
            have hmul_eq : pullA α₁ * pullE β₁ * (pullA α₂ * pullE β₂) =
                pullA (α₁ * α₂) * pullE (β₁ * β₂) := by
              calc pullA α₁ * pullE β₁ * (pullA α₂ * pullE β₂)
                  = pullA α₁ * (pullE β₁ * pullA α₂) * pullE β₂ := by simp only [mul_assoc]
                _ = pullA α₁ * (pullA α₂ * pullE β₁) * pullE β₂ := by
                      rw [← hα₂_even α₂ hα₂ (pullE β₁)]
                _ = pullA (α₁ * α₂) * pullE (β₁ * β₂) := by simp only [map_mul, mul_assoc]
            rw [hmul_eq]
            exact Submodule.subset_span ⟨α₁ * α₂, mul_mem hα₁ hα₂, β₁ * β₂, rfl⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro u' v' _ _ hu' hv'; rw [mul_add]; exact Submodule.add_mem _ hu' hv'
          · intro c u' _ hu'; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hu'
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro u' v' _ _ hu' hv'; rw [add_mul]; exact Submodule.add_mem _ hu' hv'
        · intro c u' _ hu'; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c hu'
    have hν : ∀ ν : CohE, intB (x.val * (pullA weilReA * pullE ν)) = 0 := by
      intro ν
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hkunn
      · rintro u ⟨α, hα, β, rfl⟩
        rcases hmult α hα with ⟨c, hc⟩
        have hcomm : pullE β * pullA weilReA = pullA weilReA * pullE β :=
          (evenSubalgebra_central 12 pullA_weilFormA_mem_even.1 (pullE β)).symm
        calc intB (pullA α * pullE β * (pullA weilReA * pullE ν))
            = intB (pullA α * (pullE β * pullA weilReA) * pullE ν) := by simp only [mul_assoc]
          _ = intB (pullA (α * weilReA) * pullE (β * ν)) := by
                rw [hcomm]; simp only [map_mul, mul_assoc]
          _ = c * intB (pullA weilReA * pullE (β * ν)) := by
                rw [hc, map_smul, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
          _ = 0 := by rw [intB_pullA_weilReA_mul_pullE, mul_zero]
      · simp
      · intro u v _ _ hu hv; rw [add_mul, map_add, hu, hv, add_zero]
      · intro c u _ hu; rw [Algebra.smul_mul_assoc, map_smul, hu, smul_zero]
    exact ⟨hν volE, by simpa only [map_one, mul_one] using hν 1⟩
  -- Part 2: Blindness dichotomy when `∀ t, ω t = 0`
  have hblind : (∀ t : Fin 4, ω t = 0) →
      (∀ i : Fin k, F i ∈ su22HorH11Subspace 1) ∧
      (∀ m : ℕ,
        let Pm := (∑ i : Fin k, r i • (F i ^ m)).val
        (∀ ν : CohE, contractE2 Pm ν ∈ lefschetzAlgA 1) ∧
        (∀ (ν : CohE) (c d : ℚ), contractE2 Pm ν = c • weilReA + d • weilImA → c = 0 ∧ d = 0) ∧
        intB (Pm * weilFormB.1) = 0 ∧ intB (Pm * weilFormB.2) = 0 ∧
        intB (Pm * (pullA weilReA * pullE volE)) = 0 ∧ intB (Pm * pullA weilReA) = 0) := by
    intro h0
    have hFhor : ∀ i : Fin k, F i ∈ su22HorH11Subspace 1 := fun i ↦
      (weilSixfold_realH11_weilKS_kernel_eq_su22Hor.2.2.2.2 (F i) (hF i)).mp
        (fun t ↦ congrFun (h0 t) i)
    refine ⟨hFhor, fun m ↦ ?_⟩
    have hPm_alg : (∑ i : Fin k, r i • (F i ^ m)) ∈ su22HorH11Algebra 1 :=
      sum_mem fun i _ ↦ Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (hFhor i)) m) _
    have hdiag_blind : ∀ i : Fin k,
        (∀ ν : CohE, contractE2 (F i ^ m).val ν ∈ lefschetzAlgA 1) ∧
        intB ((F i ^ m).val * weilFormB.1) = 0 ∧ intB ((F i ^ m).val * weilFormB.2) = 0 := by
      intro i
      let Δ : Matrix (Fin 1) (Fin 1) EvenCohB := Matrix.of fun _ _ ↦ F i
      have hΔ : ∀ a b : Fin 1, Δ a b ∈ su22HorH11Subspace 1 := fun _ _ ↦ hFhor i
      have htr : Matrix.trace (Δ ^ m) = F i ^ m := by
        have hpow : ∀ n : ℕ, (Δ ^ n) 0 0 = F i ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
            dsimp only [Δ, Matrix.of_apply]; rw [← pow_succ]
        have ht : Matrix.trace (Δ ^ m) = (Δ ^ m) 0 0 := by simp [Matrix.trace]
        rw [ht, hpow m]
      have hb := horizontal_curvature_blind_to_weil 1 Δ hΔ m
      rw [htr] at hb
      exact ⟨hb.1, hb.2.2.1, hb.2.2.2⟩
    have hcont : ∀ ν : CohE,
        contractE2 (∑ i : Fin k, r i • (F i ^ m)).val ν ∈ lefschetzAlgA 1 := by
      intro ν
      dsimp only [contractE2]
      rw [evenCohB_sum_val, Finset.sum_mul, map_sum]
      exact sum_mem fun i _ ↦ by
        rw [evenCohB_smul_val, Algebra.smul_mul_assoc, map_smul]
        exact Subalgebra.smul_mem _ ((hdiag_blind i).1 ν) (r i)
    have hW1 : intB ((∑ i : Fin k, r i • (F i ^ m)).val * weilFormB.1) = 0 := by
      rw [evenCohB_sum_val, Finset.sum_mul, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [evenCohB_smul_val, Algebra.smul_mul_assoc, map_smul,
          (hdiag_blind i).2.1, smul_zero]
    have hW2 : intB ((∑ i : Fin k, r i • (F i ^ m)).val * weilFormB.2) = 0 := by
      rw [evenCohB_sum_val, Finset.sum_mul, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [evenCohB_smul_val, Algebra.smul_mul_assoc, map_smul,
          (hdiag_blind i).2.2, smul_zero]
    have hWre := hblind_weilRe _ hPm_alg
    refine ⟨hcont, fun ν c d heq ↦ weilSpaceA_disjoint_lefschetzAlgA 1 c d (heq ▸ hcont ν),
      hW1, hW2, hWre.1, hWre.2⟩
  -- Part 3: Contrapositive NO-GO
  refine ⟨hker, hblind, fun hdet ↦ ?_⟩
  have hex : ∃ t : Fin 4, ω t ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hdet with ⟨m, hm⟩
    have hb := (hblind hall).2 m
    rcases hm with h1 | h2 | h3 | h4 | ⟨ν, c, d, hne, heq⟩
    · exact h1 hb.2.2.1
    · exact h2 hb.2.2.2.1
    · exact h3 hb.2.2.2.2.1
    · exact h4 hb.2.2.2.2.2
    · have hcd := hb.2.1 ν c d heq
      rcases hne with hc | hd
      · exact hc hcd.1
      · exact hd hcd.2
  rcases hex with ⟨t₀, ht₀⟩
  have hker_ne : LinearMap.ker (splitWeightedSemiregMap r F) ≠ ⊥ := fun hbot ↦ by
    have hm := hker t₀; rw [hbot, Submodule.mem_bot] at hm; exact ht₀ hm
  have hnot_inj : ¬ Function.Injective (splitWeightedSemiregMap r F) := fun hinj ↦
    hker_ne (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨⟨t₀, ht₀, hker t₀⟩, hker_ne, hnot_inj⟩

end EighteenthUniversalNoGo

-- === SECTION 3: 18-Block WIT-3 Collision (dim ≥ 2) vs. Non-Abelian M_54A_int Escape ===

section ConcreteWIT3AndNonAbelianEscape

/-- Unweighted (`r_i = 1`) 18-block semiregularity map on `rot18BlockForm`. -/
noncomputable def rot18DiagSemiregMap :
    (Fin 18 → CohB × CohB) →ₗ[ℚ] (Fin 6 → CohB × CohB) :=
  splitWeightedSemiregMap (fun _ : Fin 18 ↦ (1 : ℚ)) rot18BlockForm

/-- **CONCRETE `18`-BLOCK `WIT-3` WEIL KS COLLISION (`dim ker ≥ 2`)
(`weilSixfold_wit3_18block_weilKS_hits_ker_dim_ge_two`)**:
On Phase 55's `100% SU(2,2)` `18`-block `WIT-3` family (`rot18BlockForm`):
1. For every `i : Fin 18`, `rot18BlockForm i ∈ realH11SubspaceB`,
2. All `4` Weil KS obstruction vectors `ω_t` lie directly in `ker(rot18DiagSemiregMap)`,
3. The vectors `ω_0` (`(0,2)`) and `ω_1` (`(1,2)`) are **`ℚ`-linearly independent** (`2 × 2` minor
   `det = 12 ≠ 0` ⇒ `¬ Function.Injective rot18DiagSemiregMap`)! -/
theorem weilSixfold_wit3_18block_weilKS_hits_ker_dim_ge_two :
    let ω : Fin 4 → Fin 18 → CohB × CohB := fun t i ↦
      symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2 ((rot18BlockForm i).val, 0)
    (∀ i : Fin 18, rot18BlockForm i ∈ realH11SubspaceB) ∧
    (∀ t : Fin 4, ω t ∈ LinearMap.ker rot18DiagSemiregMap) ∧
    LinearIndependent ℚ ![ω 0, ω 1] ∧
    ¬ Function.Injective rot18DiagSemiregMap := by
  have hlin : ∀ (terms : List (ℤ × Form12Z)),
      evalB (linComb12 terms) =
        terms.foldr (fun p acc ↦ (p.1 : ℚ) • evalB p.2 + acc) 0 := by
    intro terms
    induction terms with
    | nil => rfl
    | cons p t ih =>
      change evalB (mergeAdd12Z (scale12Z p.1 p.2) (linComb12 t)) =
        (p.1 : ℚ) • evalB p.2 + t.foldr (fun q acc ↦ (q.1 : ℚ) • evalB q.2 + acc) 0
      rw [evalB_mergeAdd12Z_56A, evalB_scale12Z_56A, ih]
  have hrot_mem : ∀ i : Fin 18, rot18BlockForm i ∈ realH11SubspaceB := by
    have hcoeff : ∀ (i : Fin 18),
        let ax := rotAxisVec ⟨i.val / 6, by omega⟩
        let ab := rot18AB ⟨i.val % 6, by omega⟩
        rot18Form12 i =
          linComb12
            [(ab.1 * ax.2.2, realH11Form12 6), (ab.1 * ax.1, realH11Form12 7),
             (ab.1 * ax.2.1, realH11Form12 8), (-ab.1 * ax.2.1, realH11Form12 11),
             (ab.1 * ax.1, realH11Form12 12), (ab.1 * ax.2.2, realH11Form12 15),
             (ab.2 * ax.2.2, realH11Form12 4), (-ab.2 * ax.2.2, realH11Form12 5),
             (ab.2 * ax.1, realH11Form12 20), (ab.2 * ax.2.1, realH11Form12 35)] := by
      decide +kernel
    intro i
    let ax := rotAxisVec ⟨i.val / 6, by omega⟩
    let ab := rot18AB ⟨i.val % 6, by omega⟩
    have heq : rot18BlockForm i =
        ((ab.1 * ax.2.2 : ℤ) : ℚ) • realH11EvenBasis 6 +
        ((ab.1 * ax.1 : ℤ) : ℚ) • realH11EvenBasis 7 +
        ((ab.1 * ax.2.1 : ℤ) : ℚ) • realH11EvenBasis 8 +
        ((-ab.1 * ax.2.1 : ℤ) : ℚ) • realH11EvenBasis 11 +
        ((ab.1 * ax.1 : ℤ) : ℚ) • realH11EvenBasis 12 +
        ((ab.1 * ax.2.2 : ℤ) : ℚ) • realH11EvenBasis 15 +
        ((ab.2 * ax.2.2 : ℤ) : ℚ) • realH11EvenBasis 4 +
        ((-ab.2 * ax.2.2 : ℤ) : ℚ) • realH11EvenBasis 5 +
        ((ab.2 * ax.1 : ℤ) : ℚ) • realH11EvenBasis 20 +
        ((ab.2 * ax.2.1 : ℤ) : ℚ) • realH11EvenBasis 35 := by
      apply Subtype.ext
      change evalB (rot18Form12 i) = _
      rw [hcoeff i, hlin]
      simp only [List.foldr_cons, List.foldr_nil, add_zero, evenCohB_add_val, evenCohB_smul_val]
      change _ = ((ab.1 * ax.2.2 : ℤ) : ℚ) • evalB (realH11Form12 6) +
        ((ab.1 * ax.1 : ℤ) : ℚ) • evalB (realH11Form12 7) +
        ((ab.1 * ax.2.1 : ℤ) : ℚ) • evalB (realH11Form12 8) +
        ((-ab.1 * ax.2.1 : ℤ) : ℚ) • evalB (realH11Form12 11) +
        ((ab.1 * ax.1 : ℤ) : ℚ) • evalB (realH11Form12 12) +
        ((ab.1 * ax.2.2 : ℤ) : ℚ) • evalB (realH11Form12 15) +
        ((ab.2 * ax.2.2 : ℤ) : ℚ) • evalB (realH11Form12 4) +
        ((-ab.2 * ax.2.2 : ℤ) : ℚ) • evalB (realH11Form12 5) +
        ((ab.2 * ax.1 : ℤ) : ℚ) • evalB (realH11Form12 20) +
        ((ab.2 * ax.2.1 : ℤ) : ℚ) • evalB (realH11Form12 35)
      abel
    rw [heq]
    have hm : ∀ j : Fin 36, realH11EvenBasis j ∈ realH11SubspaceB := fun j ↦
      Submodule.subset_span ⟨j, rfl⟩
    refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> exact Submodule.smul_mem _ _ (hm _)
  have hw := weilSixfold_mukai_wit3_rotated_6block_kerZero_and_18block_su22
  have hSU22 : ∀ m : Fin 6,
      letI : CommRing EvenCohB := evenSubalgebraCommRing 12
      (∑ i : Fin 18, (1 : ℚ) • (rot18BlockForm i ^ (m.val + 1))) ∈
        su22FullHorizontalAlgebra 1 := by
    intro m
    let _ : CommRing EvenCohB := evenSubalgebraCommRing 12
    simp only [one_smul]
    fin_cases m
    · simpa only [Fin.val_zero, zero_add, pow_one, hw.2.2.2.2.2.1] using
        zero_mem (su22FullHorizontalAlgebra 1)
    · exact hw.2.2.2.2.2.2.2.2.1
    · simpa only [hw.2.2.2.2.2.2.1] using zero_mem (su22FullHorizontalAlgebra 1)
    · exact hw.2.2.2.2.2.2.2.2.2.1
    · simpa only [hw.2.2.2.2.2.2.2.1] using zero_mem (su22FullHorizontalAlgebra 1)
    · exact hw.2.2.2.2.2.2.2.2.2.2.1
  have hnogo := weilSixfold_eighteenth_nogo_split_semihomogeneous_obstructed
    (fun _ : Fin 18 ↦ (1 : ℚ)) rot18BlockForm hrot_mem hSU22
  have hrot0_eq : rot18BlockForm 0 =
      (4 : ℚ) • realH11EvenBasis 6 + (3 : ℚ) • realH11EvenBasis 7 +
      (3 : ℚ) • realH11EvenBasis 12 + (4 : ℚ) • realH11EvenBasis 15 +
      (20 : ℚ) • realH11EvenBasis 4 + (-20 : ℚ) • realH11EvenBasis 5 +
      (15 : ℚ) • realH11EvenBasis 20 := by
    have h0 : rot18Form12 0 =
        linComb12 [(4, realH11Form12 6), (3, realH11Form12 7), (3, realH11Form12 12),
          (4, realH11Form12 15), (20, realH11Form12 4), (-20, realH11Form12 5),
          (15, realH11Form12 20)] := by decide +kernel
    apply Subtype.ext
    change evalB (rot18Form12 0) = _
    rw [h0, hlin]
    simp only [List.foldr_cons, List.foldr_nil, add_zero, evenCohB_add_val, evenCohB_smul_val,
      Int.cast_ofNat, Int.cast_neg]
    change _ = (4 : ℚ) • evalB (realH11Form12 6) + (3 : ℚ) • evalB (realH11Form12 7) +
      (3 : ℚ) • evalB (realH11Form12 12) + (4 : ℚ) • evalB (realH11Form12 15) +
      (20 : ℚ) • evalB (realH11Form12 4) + (-20 : ℚ) • evalB (realH11Form12 5) +
      (15 : ℚ) • evalB (realH11Form12 20)
    abel
  have hminor :
      extCoord 12 (symKSDeriv2Pair (weilKSPairs 0).1 (weilKSPairs 0).2
        ((rot18BlockForm 0).val, 0)).1 (maskToFinset12 5) = 0 ∧
      extCoord 12 (symKSDeriv2Pair (weilKSPairs 1).1 (weilKSPairs 1).2
        ((rot18BlockForm 0).val, 0)).1 (maskToFinset12 5) = 3 ∧
      extCoord 12 (symKSDeriv2Pair (weilKSPairs 0).1 (weilKSPairs 0).2
        ((rot18BlockForm 0).val, 0)).1 (maskToFinset12 20) = -4 ∧
      extCoord 12 (symKSDeriv2Pair (weilKSPairs 1).1 (weilKSPairs 1).2
        ((rot18BlockForm 0).val, 0)).1 (maskToFinset12 20) = 0 := by
    have hev : ∀ (t : Fin 4) (m : Nat) (hm : m < 4096),
        extCoord 12 (symKSDeriv2Pair (weilKSPairs t).1 (weilKSPairs t).2
          ((rot18BlockForm 0).val, 0)).1 (maskToFinset12 m) =
        4 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 6)) : ℚ) +
        3 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 7)) : ℚ) +
        3 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 12)) : ℚ) +
        4 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 15)) : ℚ) +
        20 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 4)) : ℚ) +
        (-20) * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1) (realH11Form12 5)) : ℚ) +
        15 * (coeff12Z m (deriv12Z (su22OpCols (weilKSToSU22Pair t).1)
          (realH11Form12 20)) : ℚ) := by
      intro t m hm
      rw [symKSDeriv2Pair_real_eq_su22GenOp, hrot0_eq]
      dsimp only
      simp only [evenCohB_add_val, evenCohB_smul_val, map_add, map_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [extCoord12_extDeriv_su22_realH11 _ 6 m hm, extCoord12_extDeriv_su22_realH11 _ 7 m hm,
        extCoord12_extDeriv_su22_realH11 _ 12 m hm, extCoord12_extDeriv_su22_realH11 _ 15 m hm,
        extCoord12_extDeriv_su22_realH11 _ 4 m hm, extCoord12_extDeriv_su22_realH11 _ 5 m hm,
        extCoord12_extDeriv_su22_realH11 _ 20 m hm]
    have hchk :
        (4 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 6)) +
         3 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 7)) +
         3 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 12)) +
         4 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 15)) +
         20 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 4)) +
         (-20) * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 5)) +
         15 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 20)) = 0) ∧
        (4 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 6)) +
         3 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 7)) +
         3 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 12)) +
         4 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 15)) +
         20 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 4)) +
         (-20) * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 5)) +
         15 * coeff12Z 5 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 20)) = 3) ∧
        (4 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 6)) +
         3 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 7)) +
         3 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 12)) +
         4 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 15)) +
         20 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 4)) +
         (-20) * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 5)) +
         15 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 0).1) (realH11Form12 20)) = -4) ∧
        (4 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 6)) +
         3 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 7)) +
         3 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 12)) +
         4 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 15)) +
         20 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 4)) +
         (-20) * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1) (realH11Form12 5)) +
         15 * coeff12Z 20 (deriv12Z (su22OpCols (weilKSToSU22Pair 1).1)
           (realH11Form12 20)) = 0) := by
      decide +kernel
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev 0 5 (by omega)]; exact_mod_cast hchk.1
    · rw [hev 1 5 (by omega)]; exact_mod_cast hchk.2.1
    · rw [hev 0 20 (by omega)]; exact_mod_cast hchk.2.2.1
    · rw [hev 1 20 (by omega)]; exact_mod_cast hchk.2.2.2
  have hLI2 : LinearIndependent ℚ
      ![fun i : Fin 18 ↦ symKSDeriv2Pair (weilKSPairs 0).1 (weilKSPairs 0).2
            ((rot18BlockForm i).val, 0),
        fun i : Fin 18 ↦ symKSDeriv2Pair (weilKSPairs 1).1 (weilKSPairs 1).2
            ((rot18BlockForm i).val, 0)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0
    have h5 := congrArg (fun p : CohB × CohB ↦ extCoord 12 p.1 (maskToFinset12 5)) h0
    have h20 := congrArg (fun p : CohB × CohB ↦ extCoord 12 p.1 (maskToFinset12 20)) h0
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
      smul_eq_mul, Pi.zero_apply, Prod.fst_zero, map_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h5 h20
    rw [hminor.1, hminor.2.1] at h5
    rw [hminor.2.2.1, hminor.2.2.2] at h20
    intro i; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  have hnot_inj : ¬ Function.Injective rot18DiagSemiregMap :=
    (hnogo.2.2 ⟨2, Or.inr (Or.inr (Or.inl (by
      have h2 := hw.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [one_smul] using show intB ((∑ i : Fin 18, rot18BlockForm i ^ 2).val *
        (pullA weilReA * pullE volE)) ≠ 0 by rw [h2]; norm_num)))⟩).2.2
  exact ⟨hrot_mem, hnogo.1, hLI2, hnot_inj⟩

/-- `4 × 4` complex exterior-form matrix commutator `[A, B]_{i,j} = (AB - BA)_{i,j}` (`CForm12Z`). -/
def matCommC12 (A B : Fin 4 → Fin 4 → CForm12Z) (i j : Fin 4) : CForm12Z :=
  csub12Z (matMulC12 A B i j) (matMulC12 B A i j)

private def dM54A_dir (t : Fin 4) (u v : Fin 4) : CForm12Z :=
  symKSDeriv2C12 (weilKSPairs t).1 (weilKSPairs t).2 (m54A_12 u v)

private def commNonzeroOk (C : CForm12Z) : Bool :=
  C.1.all (fun p ↦ p.1 < 4096) && C.2.all (fun p ↦ p.1 < 4096) &&
  match C.1 with
  | (m, _) :: _ => !(coeff12Z m C.1 == 0) && decide (m < 4096)
  | [] => match C.2 with
    | (m, _) :: _ => !(coeff12Z m C.2 == 0) && decide (m < 4096)
    | [] => false

private lemma comm_m54a_t0 :
    ∀ i j : Fin 4, commNonzeroOk (matCommC12 m54A_12 (dM54A_dir 0) i j) = true := by
  decide +kernel

private lemma comm_m54a_t1 :
    ∀ i j : Fin 4, commNonzeroOk (matCommC12 m54A_12 (dM54A_dir 1) i j) = true := by
  decide +kernel

private lemma comm_m54a_t2 :
    ∀ i j : Fin 4, commNonzeroOk (matCommC12 m54A_12 (dM54A_dir 2) i j) = true := by
  decide +kernel

private lemma comm_m54a_t3 :
    ∀ i j : Fin 4, commNonzeroOk (matCommC12 m54A_12 (dM54A_dir 3) i j) = true := by
  decide +kernel

/-- **NON-ABELIAN `M_54A_int` MATRIX BREAKS THE DIAGONAL `[M, D_t M] = 0` WALL `64/64`
(`weilSixfold_nonabelian_m54a_breaks_diagonal_commutator_wall`)**:
1. **Diagonal Vanishing**: For every diagonal matrix `M = diag(F_i)` (`F_i : EvenCohB`) and every Weil KS
   direction `(a, b)`, the matrix commutator `[M, D_{a,b} M]` is identically zero (`[M, D M]_{i,j} = 0`),
2. **Non-Abelian `M_54A_int` Escape (`64/64` Nonzero!)**:
   On `M_54A_int` (`m54A_12`), for all `4` Weil KS directions `t : Fin 4` and every `(i, j) : Fin 4 × Fin 4`
   (**`16/16`** entries, **`64/64`** total!):
   **`evalBC (matCommC12 m54A_12 (fun u v ↦ symKSDeriv2C12 a b (m54A_12 u v)) i j) ≠ (0, 0)`**! -/
theorem weilSixfold_nonabelian_m54a_breaks_diagonal_commutator_wall :
    (∀ {k : ℕ} (F : Fin k → EvenCohB) (a b : Fin 6) (i j : Fin k),
      let M : Fin k → Fin k → CohB × CohB := fun u v ↦ if u = v then ((F u).val, 0) else (0, 0)
      let DM : Fin k → Fin k → CohB × CohB := fun u v ↦ symKSDeriv2Pair a b (M u v)
      (∑ r : Fin k, (cmulB (M i r) (DM r j)).1 - ∑ r : Fin k, (cmulB (DM i r) (M r j)).1,
       ∑ r : Fin k, (cmulB (M i r) (DM r j)).2 - ∑ r : Fin k, (cmulB (DM i r) (M r j)).2) =
        (0, 0)) ∧
    (∀ (t : Fin 4) (i j : Fin 4),
      let D : Fin 4 → Fin 4 → CForm12Z :=
        fun u v ↦ symKSDeriv2C12 (weilKSPairs t).1 (weilKSPairs t).2 (m54A_12 u v)
      evalBC (matCommC12 m54A_12 D i j) ≠ (0, 0)) := by
  constructor
  · intro k F a b i j M DM
    have h0 : symKSDeriv2Pair a b (0, 0) = (0, 0) := by
      ext <;> simp [symKSDeriv2Pair, ksDeriv2Pair]
    have hDM : ∀ u v : Fin k,
        DM u v = if u = v then symKSDeriv2Pair a b ((F u).val, 0) else (0, 0) := fun u v ↦ by
      dsimp only [DM, M]; split_ifs <;> simp [h0]
    have hcent : ∀ (e : EvenCohB) (z : CohB), e.val * z = z * e.val :=
      fun e z ↦ evenSubalgebra_central 12 e.prop z
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ r : Fin k, (cmulB (M i r) (DM r i)).1 =
          if r = i then (F i).val * (symKSDeriv2Pair a b ((F i).val, 0)).1 else 0 := fun r ↦ by
        rw [hDM]; dsimp only [M, cmulB]
        by_cases hri : r = i
        · subst hri; simp
        · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
      have h2 : ∀ r : Fin k, (cmulB (DM i r) (M r i)).1 =
          if r = i then (symKSDeriv2Pair a b ((F i).val, 0)).1 * (F i).val else 0 := fun r ↦ by
        rw [hDM]; dsimp only [M, cmulB]
        by_cases hri : r = i
        · subst hri; simp
        · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
      have h3 : ∀ r : Fin k, (cmulB (M i r) (DM r i)).2 =
          if r = i then (F i).val * (symKSDeriv2Pair a b ((F i).val, 0)).2 else 0 := fun r ↦ by
        rw [hDM]; dsimp only [M, cmulB]
        by_cases hri : r = i
        · subst hri; simp
        · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
      have h4 : ∀ r : Fin k, (cmulB (DM i r) (M r i)).2 =
          if r = i then (symKSDeriv2Pair a b ((F i).val, 0)).2 * (F i).val else 0 := fun r ↦ by
        rw [hDM]; dsimp only [M, cmulB]
        by_cases hri : r = i
        · subst hri; simp
        · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
      ext
      · simp_rw [h1, h2]; simp [hcent]
      · simp_rw [h3, h4]; simp [hcent]
    · have hzero : ∀ r : Fin k,
          cmulB (M i r) (DM r j) = (0, 0) ∧ cmulB (DM i r) (M r j) = (0, 0) := fun r ↦ by
        rw [hDM, hDM]; dsimp only [M]
        by_cases hir : i = r
        · subst hir; simp [hij, cmulB]
        · simp [hir, cmulB]
      ext <;> simp [hzero]
  · intro t i j D hzero
    have hok : commNonzeroOk (matCommC12 m54A_12 (dM54A_dir t) i j) = true := by
      fin_cases t
      · exact comm_m54a_t0 i j
      · exact comm_m54a_t1 i j
      · exact comm_m54a_t2 i j
      · exact comm_m54a_t3 i j
    let C := matCommC12 m54A_12 D i j
    have hok' : commNonzeroOk C = true := hok
    dsimp only [commNonzeroOk] at hok'
    simp only [Bool.and_eq_true] at hok'
    have hv1 : formValid12 C.1 := formValid12_of_bool_56A hok'.1.1
    have hv2 : formValid12 C.2 := formValid12_of_bool_56A hok'.1.2
    have hm := hok'.2
    cases hC1 : C.1 with
    | cons p _ =>
      rcases p with ⟨m, _⟩
      rw [hC1] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hm
      have hfst : evalB C.1 = 0 := congrArg Prod.fst hzero
      have hc0 := congrArg (fun x : CohB ↦ extCoord 12 x (maskToFinset12 m)) hfst
      rw [extCoord12_evalB_56A _ hv1 m hm.2, map_zero, Pi.zero_apply] at hc0
      have hcz : coeff12Z m C.1 = 0 := by exact_mod_cast hc0
      rw [hC1] at hcz
      exact hm.1 hcz
    | nil =>
      rw [hC1] at hm
      cases hC2 : C.2 with
      | nil => rw [hC2] at hm; simp at hm
      | cons p _ =>
        rcases p with ⟨m, _⟩
        rw [hC2] at hm
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
          decide_eq_true_eq] at hm
        have hsnd : evalB C.2 = 0 := congrArg Prod.snd hzero
        have hc0 := congrArg (fun x : CohB ↦ extCoord 12 x (maskToFinset12 m)) hsnd
        rw [extCoord12_evalB_56A _ hv2 m hm.2, map_zero, Pi.zero_apply] at hc0
        have hcz : coeff12Z m C.2 = 0 := by exact_mod_cast hc0
        rw [hC2] at hcz
        exact hm.1 hcz

end ConcreteWIT3AndNonAbelianEscape

-- === SECTION 4: Spin(2, 4) ≅ SU(2, 2) 6-Dimensional Clifford–Weil Unification (ρ = 16 K3) ===

section Spin24SixDimCliffordBridge

/-- 6-dimensional diagonal quadratic form `Q₆(x) = ∑_{i=0}^5 a_i x_i²`. -/
def diagQuadForm6 {F : Type u} [Field F] (a₀ a₁ a₂ a₃ a₄ a₅ : F) :
    QuadraticForm F (Fin 6 → F) :=
  QuadraticMap.weightedSumSquares F ![a₀, a₁, a₂, a₃, a₄, a₅]

@[simp] lemma diagQuadForm6_apply {F : Type u} [Field F] (a₀ a₁ a₂ a₃ a₄ a₅ : F)
    (x : Fin 6 → F) :
    diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅ x =
      a₀ * (x 0 * x 0) + a₁ * (x 1 * x 1) + a₂ * (x 2 * x 2) +
      a₃ * (x 3 * x 3) + a₄ * (x 4 * x 4) + a₅ * (x 5 * x 5) := by
  dsimp only [diagQuadForm6]
  rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]

/-- Anticommutativity of `diagQuadForm6` generators: `i ≠ j → e_i e_j = -(e_j e_i)`. -/
lemma diagQuadForm6_iota_anticomm {F : Type u} [Field F] (a₀ a₁ a₂ a₃ a₄ a₅ : F)
    (i j : Fin 6) (hij : i ≠ j) :
    CliffordAlgebra.ι (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) (Pi.single i 1) *
      CliffordAlgebra.ι (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) (Pi.single j 1) =
    -(CliffordAlgebra.ι (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) (Pi.single j 1) *
      CliffordAlgebra.ι (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) (Pi.single i 1)) := by
  have hpol : QuadraticMap.polar (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    rw [QuadraticMap.polar, diagQuadForm6_apply, diagQuadForm6_apply, diagQuadForm6_apply]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Pi.single i (1 : F)) (Pi.single j 1)
    (Q := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅)
  rw [hpol, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Volume element `ω₆ := (e₀e₁)(e₂e₃)(e₄e₅)` of `Cl⁺_F(diagQuadForm6)`. -/
def dimSixEvenCliffordVolume {F : Type u} [Field F] (a₀ a₁ a₂ a₃ a₄ a₅ : F) :
    CliffordAlgebra.even (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) :=
  let Q := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅
  (CliffordAlgebra.even.ι Q).bilin (Pi.single 0 1) (Pi.single 1 1) *
  (CliffordAlgebra.even.ι Q).bilin (Pi.single 2 1) (Pi.single 3 1) *
  (CliffordAlgebra.even.ι Q).bilin (Pi.single 4 1) (Pi.single 5 1)

/-- **`dim_F T = 6` VOLUME ELEMENT CENTRALITY & SQUARE (`dimSix_volume_central_and_sq`)**:
For every field `F` and `a₀, …, a₅ : F`, `ω₆ := e₀e₁e₂e₃e₄e₅ ∈ Cl⁺_F(diag(a₀..a₅))` satisfies:
1. **`ω₆ * ω₆ = algebraMap F _ (-(a₀ * a₁ * a₂ * a₃ * a₄ * a₅))`**,
2. **`∀ z : Cl⁺_F, ω₆ * z = z * ω₆`** (always central!),
3. For every `v : Fin 6 → F`, `ι(v) * ω₆ = -(ω₆ * ι(v))`! -/
theorem dimSix_volume_central_and_sq {F : Type u} [Field F] (a₀ a₁ a₂ a₃ a₄ a₅ : F) :
    let Q := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅
    let ω := dimSixEvenCliffordVolume a₀ a₁ a₂ a₃ a₄ a₅
    ω * ω = algebraMap F _ (-(a₀ * a₁ * a₂ * a₃ * a₄ * a₅)) ∧
    (∀ z : CliffordAlgebra.even Q, ω * z = z * ω) ∧
    (∀ v : Fin 6 → F, CliffordAlgebra.ι Q v * ω.val = -(ω.val * CliffordAlgebra.ι Q v)) := by
  intro Q ω
  let e : Fin 6 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i 1)
  have hsq : ∀ i : Fin 6, e i * e i = algebraMap F _ (![a₀, a₁, a₂, a₃, a₄, a₅] i) := fun i ↦ by
    fin_cases i <;> simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hanti : ∀ i j : Fin 6, i ≠ j → e i * e j = -(e j * e i) :=
    diagQuadForm6_iota_anticomm a₀ a₁ a₂ a₃ a₄ a₅
  have hanti_step : ∀ (i u v : Fin 6), i ≠ u → i ≠ v →
      e i * (e u * e v) = (e u * e v) * e i := fun i u v hiu hiv ↦ by
    calc e i * (e u * e v) = (e i * e u) * e v := by simp only [mul_assoc]
      _ = -(e u * (e i * e v)) := by rw [hanti i u hiu]; simp only [neg_mul, mul_assoc]
      _ = (e u * e v) * e i := by rw [hanti i v hiv]; simp only [mul_neg, neg_neg, mul_assoc]
  have hanti_pair : ∀ (i u v : Fin 6), (i = u ∨ i = v) → u ≠ v →
      e i * (e u * e v) = -((e u * e v) * e i) := by
    intro i u v hi huv
    rcases hi with rfl | rfl
    · calc e i * (e i * e v) = e i * (-(e v * e i)) := by rw [hanti i v huv]
        _ = -(e i * (e v * e i)) := by rw [mul_neg]
        _ = -((-(e v * e i)) * e i) := by
              rw [← mul_assoc, hanti i v huv, neg_mul, mul_assoc]
        _ = (e v * e i) * e i := by rw [neg_mul, neg_neg]
        _ = -((e i * e v) * e i) := by rw [hanti i v huv, neg_mul, neg_neg]
    · calc e i * (e u * e i) = (e i * e u) * e i := by simp only [mul_assoc]
        _ = -((e u * e i) * e i) := by rw [hanti i u huv.symm, neg_mul]
  have he_om : ∀ i : Fin 6, e i * ω.val = -(ω.val * e i) := by
    intro i
    change e i * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) =
      -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e i)
    fin_cases i
    · calc e 0 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 0 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = -((e 0 * e 1) * (e 0 * (e 2 * e 3)) * (e 4 * e 5)) := by
              rw [hanti_pair 0 0 1 (Or.inl rfl) (by decide)]; simp only [neg_mul, mul_assoc]
        _ = -((e 0 * e 1) * (e 2 * e 3) * (e 0 * (e 4 * e 5))) := by
              rw [hanti_step 0 2 3 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 0) := by
              rw [hanti_step 0 4 5 (by decide) (by decide)]; simp only [mul_assoc]
    · calc e 1 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 1 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = -((e 0 * e 1) * (e 1 * (e 2 * e 3)) * (e 4 * e 5)) := by
              rw [hanti_pair 1 0 1 (Or.inr rfl) (by decide)]; simp only [neg_mul, mul_assoc]
        _ = -((e 0 * e 1) * (e 2 * e 3) * (e 1 * (e 4 * e 5))) := by
              rw [hanti_step 1 2 3 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 1) := by
              rw [hanti_step 1 4 5 (by decide) (by decide)]; simp only [mul_assoc]
    · calc e 2 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 2 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 2 * (e 2 * e 3)) * (e 4 * e 5) := by
              rw [hanti_step 2 0 1 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1) * (e 2 * e 3) * (e 2 * (e 4 * e 5))) := by
              rw [hanti_pair 2 2 3 (Or.inl rfl) (by decide)]
              simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 2) := by
              rw [hanti_step 2 4 5 (by decide) (by decide)]; simp only [mul_assoc]
    · calc e 3 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 3 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 3 * (e 2 * e 3)) * (e 4 * e 5) := by
              rw [hanti_step 3 0 1 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1) * (e 2 * e 3) * (e 3 * (e 4 * e 5))) := by
              rw [hanti_pair 3 2 3 (Or.inr rfl) (by decide)]
              simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 3) := by
              rw [hanti_step 3 4 5 (by decide) (by decide)]; simp only [mul_assoc]
    · calc e 4 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 4 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 4 * (e 2 * e 3)) * (e 4 * e 5) := by
              rw [hanti_step 4 0 1 (by decide) (by decide)]; simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 2 * e 3) * (e 4 * (e 4 * e 5)) := by
              rw [hanti_step 4 2 3 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 4) := by
              rw [hanti_pair 4 4 5 (Or.inl rfl) (by decide)]; simp only [mul_neg, mul_assoc]
    · calc e 5 * (e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5))
          = (e 5 * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 5 * (e 2 * e 3)) * (e 4 * e 5) := by
              rw [hanti_step 5 0 1 (by decide) (by decide)]; simp only [mul_assoc]
        _ = (e 0 * e 1) * (e 2 * e 3) * (e 5 * (e 4 * e 5)) := by
              rw [hanti_step 5 2 3 (by decide) (by decide)]; simp only [mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3) * (e 4 * e 5)) * e 5) := by
              rw [hanti_pair 5 4 5 (Or.inr rfl) (by decide)]; simp only [mul_neg, mul_assoc]
  have hv_om : ∀ v : Fin 6 → F,
      CliffordAlgebra.ι Q v * ω.val = -(ω.val * CliffordAlgebra.ι Q v) := by
    intro v
    have hv : v = ∑ i : Fin 6, v i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ← Finset.sum_neg_distrib, ← smul_neg]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) (he_om i)
  have hsq_om : ω * ω = algebraMap F _ (-(a₀ * a₁ * a₂ * a₃ * a₄ * a₅)) := by
    have hpair_sq : ∀ (u v : Fin 6), u ≠ v →
        (e u * e v) * (e u * e v) =
          algebraMap F _ (-(![a₀, a₁, a₂, a₃, a₄, a₅] u * ![a₀, a₁, a₂, a₃, a₄, a₅] v)) := by
      intro u v huv
      calc (e u * e v) * (e u * e v) = e u * (e v * e u) * e v := by simp only [mul_assoc]
        _ = -((e u * e u) * (e v * e v)) := by
              rw [hanti v u huv.symm]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = algebraMap F _ (-(![a₀, a₁, a₂, a₃, a₄, a₅] u * ![a₀, a₁, a₂, a₃, a₄, a₅] v)) := by
              rw [hsq u, hsq v, ← map_mul, ← map_neg]
    have hcomm_p : ∀ (a b c d : Fin 6), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        (e a * e b) * (e c * e d) = (e c * e d) * (e a * e b) := by
      intro a b c d hac had hbc hbd
      calc (e a * e b) * (e c * e d) = e a * (e b * (e c * e d)) := by simp only [mul_assoc]
        _ = (e a * (e c * e d)) * e b := by rw [hanti_step b c d hbc hbd]; simp only [mul_assoc]
        _ = (e c * e d) * (e a * e b) := by rw [hanti_step a c d hac had]; simp only [mul_assoc]
    apply Subtype.ext
    change ((e 0 * e 1) * (e 2 * e 3) * (e 4 * e 5)) *
        ((e 0 * e 1) * (e 2 * e 3) * (e 4 * e 5)) = _
    calc ((e 0 * e 1) * (e 2 * e 3) * (e 4 * e 5)) * ((e 0 * e 1) * (e 2 * e 3) * (e 4 * e 5))
        = (e 0 * e 1) * (e 2 * e 3) * ((e 4 * e 5) * (e 0 * e 1)) * (e 2 * e 3) * (e 4 * e 5) := by
            simp only [mul_assoc]
      _ = (e 0 * e 1) * ((e 2 * e 3) * (e 0 * e 1)) *
            ((e 4 * e 5) * (e 2 * e 3)) * (e 4 * e 5) := by
            rw [hcomm_p 4 5 0 1 (by decide) (by decide) (by decide) (by decide)]
            simp only [mul_assoc]
      _ = ((e 0 * e 1) * (e 0 * e 1)) * ((e 2 * e 3) * (e 2 * e 3)) *
            ((e 4 * e 5) * (e 4 * e 5)) := by
            rw [hcomm_p 2 3 0 1 (by decide) (by decide) (by decide) (by decide),
              hcomm_p 4 5 2 3 (by decide) (by decide) (by decide) (by decide)]
            simp only [mul_assoc]
      _ = algebraMap F _ (-(a₀ * a₁ * a₂ * a₃ * a₄ * a₅)) := by
            rw [hpair_sq 0 1 (by decide), hpair_sq 2 3 (by decide), hpair_sq 4 5 (by decide),
              ← map_mul, ← map_mul]
            congr 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hcent : ∀ z : CliffordAlgebra.even Q, ω * z = z * ω := by
    let C : Subalgebra F (CliffordAlgebra.even Q) :=
      Subalgebra.centralizer F ({ω} : Set (CliffordAlgebra.even Q))
    have hmem_bilin : ∀ x y : Fin 6 → F, (CliffordAlgebra.even.ι Q).bilin x y ∈ C := by
      intro x y u hu
      simp only [Set.mem_singleton_iff] at hu; subst hu
      apply Subtype.ext
      change ω.val * (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) =
        (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) * ω.val
      calc ω.val * (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y)
          = (ω.val * CliffordAlgebra.ι Q x) * CliffordAlgebra.ι Q y := by simp only [mul_assoc]
        _ = -(CliffordAlgebra.ι Q x * (ω.val * CliffordAlgebra.ι Q y)) := by
              rw [← neg_eq_iff_eq_neg.mpr (hv_om x)]; simp only [neg_mul, mul_assoc]
        _ = (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) * ω.val := by
              rw [← neg_eq_iff_eq_neg.mpr (hv_om y)]; simp only [mul_neg, neg_neg, mul_assoc]
    let eHomC : CliffordAlgebra.EvenHom Q C :=
      { bilin := LinearMap.mk₂ F (fun x y ↦ ⟨(CliffordAlgebra.even.ι Q).bilin x y, hmem_bilin x y⟩)
          (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
          (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
        contract := fun x ↦ Subtype.ext ((CliffordAlgebra.even.ι Q).contract x)
        contract_mid := fun x y z ↦ Subtype.ext ((CliffordAlgebra.even.ι Q).contract_mid x y z) }
    let liftC : CliffordAlgebra.even Q →ₐ[F] C := CliffordAlgebra.even.lift Q eHomC
    have hcomp : C.val.comp liftC = AlgHom.id F (CliffordAlgebra.even Q) := by
      apply CliffordAlgebra.even.algHom_ext Q
      apply CliffordAlgebra.EvenHom.ext; apply LinearMap.ext₂; intro x y
      change (liftC ((CliffordAlgebra.even.ι Q).bilin x y)).val = _
      dsimp only [liftC]; rw [CliffordAlgebra.even.lift_ι]; rfl
    intro z
    have hzC : z ∈ C := by
      have h := AlgHom.congr_fun hcomp z
      change (liftC z).val = z at h
      exact h ▸ (liftC z).prop
    exact hzC ω (Set.mem_singleton ω)
  exact ⟨hsq_om, hcent, hv_om⟩

/-- **`Matrix (Fin 4) (Fin 4) ℝ ⊗_ℝ ℂ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ`** helper. -/
private noncomputable def mat4RealTensorComplexEquiv :
    (Matrix (Fin 4) (Fin 4) ℝ ⊗[ℝ] ℂ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ := by
  let f₁ : Matrix (Fin 4) (Fin 4) ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun M ↦ M.map (algebraMap ℝ ℂ)
      map_one' := by
        apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun M N ↦ by
        apply Matrix.ext; intro i j
        simp [Matrix.mul_apply]
      map_zero' := by apply Matrix.ext; intro i j; simp
      map_add' := fun M N ↦ by apply Matrix.ext; intro i j; simp
      commutes' := fun r ↦ by
        apply Matrix.ext; intro i j
        by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h] }
  let f₂ : ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun z ↦ Matrix.diagonal fun _ ↦ z
      map_one' := by
        apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun z w ↦ by
        apply Matrix.ext; intro i j
        simp [Matrix.mul_apply, Matrix.diagonal]
      map_zero' := by apply Matrix.ext; intro i j; simp
      map_add' := fun z w ↦ by
        apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [h]
      commutes' := fun r ↦ by
        apply Matrix.ext; intro i j
        by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h] }
  have hcomm : ∀ M z, Commute (f₁ M) (f₂ z) := fun M z ↦ by
    apply Matrix.ext; intro i j
    simp [f₁, f₂, Matrix.mul_apply, Matrix.diagonal, mul_comm]
  let φ := Algebra.TensorProduct.lift f₁ f₂ hcomm
  let ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] (Matrix (Fin 4) (Fin 4) ℝ ⊗[ℝ] ℂ) :=
    { toFun := fun M ↦ (M.map Complex.re) ⊗ₜ[ℝ] (1 : ℂ) + (M.map Complex.im) ⊗ₜ[ℝ] Complex.I
      map_add' := fun M N ↦ by
        have hre : (M + N).map Complex.re = M.map Complex.re + N.map Complex.re := by
          apply Matrix.ext; intro i j; simp
        have him : (M + N).map Complex.im = M.map Complex.im + N.map Complex.im := by
          apply Matrix.ext; intro i j; simp
        rw [hre, him, TensorProduct.add_tmul, TensorProduct.add_tmul]; abel
      map_smul' := fun r M ↦ by
        have hre : (r • M).map Complex.re = r • (M.map Complex.re) := by
          apply Matrix.ext; intro i j; simp
        have him : (r • M).map Complex.im = r • (M.map Complex.im) := by
          apply Matrix.ext; intro i j; simp
        rw [RingHom.id_apply, hre, him, smul_add, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul'] }
  have hφ_tmul : ∀ M z, φ (M ⊗ₜ[ℝ] z) = Matrix.of fun i j ↦ (M i j : ℂ) * z := fun M z ↦ by
    change Algebra.TensorProduct.lift f₁ f₂ hcomm (M ⊗ₜ[ℝ] z) = _
    rw [Algebra.TensorProduct.lift_tmul]
    apply Matrix.ext; intro i j; simp [f₁, f₂, Matrix.mul_apply, Matrix.diagonal]
  have hleft : ∀ u : Matrix (Fin 4) (Fin 4) ℝ ⊗[ℝ] ℂ, ψ (φ u) = u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul M z =>
      rw [hφ_tmul]
      have h1 : (Matrix.of fun i j ↦ (M i j : ℂ) * z).map Complex.re = z.re • M := by
        apply Matrix.ext; intro i j; simp [mul_comm]
      have h2 : (Matrix.of fun i j ↦ (M i j : ℂ) * z).map Complex.im = z.im • M := by
        apply Matrix.ext; intro i j; simp [mul_comm]
      change _ ⊗ₜ[ℝ] (1 : ℂ) + _ ⊗ₜ[ℝ] Complex.I = M ⊗ₜ[ℝ] z
      rw [h1, h2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      congr 1; apply Complex.ext <;> simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, φ (ψ M) = M := by
    intro M
    change φ ((M.map Complex.re) ⊗ₜ[ℝ] (1 : ℂ) + (M.map Complex.im) ⊗ₜ[ℝ] Complex.I) = M
    rw [map_add, hφ_tmul, hφ_tmul]
    apply Matrix.ext; intro i j
    simp [Complex.re_add_im]
  exact AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

private noncomputable def dimFiveVol5 (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    CliffordAlgebra (diagQuadForm5 a₀ a₁ a₂ a₃ a₄) :=
  let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
  let e5 : Fin 5 → CliffordAlgebra Q₅ := fun i ↦ CliffordAlgebra.ι Q₅ (Pi.single i 1)
  e5 0 * e5 1 * e5 2 * e5 3 * e5 4

private noncomputable def dimFiveHodgeStar (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (Fin 5 → ℝ) →ₗ[ℝ] CliffordAlgebra.even (diagQuadForm5 a₀ a₁ a₂ a₃ a₄) :=
  let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
  let b5 : Fin 5 → Fin 5 → CliffordAlgebra.even Q₅ :=
    fun i j ↦ (CliffordAlgebra.even.ι Q₅).bilin (Pi.single i 1) (Pi.single j 1)
  { toFun := fun x ↦
      (x 0 * a₀) • (b5 1 2 * b5 3 4) - (x 1 * a₁) • (b5 0 2 * b5 3 4) +
      (x 2 * a₂) • (b5 0 1 * b5 3 4) - (x 3 * a₃) • (b5 0 1 * b5 2 4) +
      (x 4 * a₄) • (b5 0 1 * b5 2 3)
    map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, add_smul]; abel
    map_smul' := fun r x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub, smul_smul,
        mul_assoc] }

private lemma dimFiveHodgeStar_props (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
    let w₅ := dimFiveVol5 a₀ a₁ a₂ a₃ a₄
    let hodg5 := dimFiveHodgeStar a₀ a₁ a₂ a₃ a₄
    (∀ x : Fin 5 → ℝ, (hodg5 x).val = CliffordAlgebra.ι Q₅ x * w₅) ∧
    (∀ x : Fin 5 → ℝ, CliffordAlgebra.ι Q₅ x * w₅ = w₅ * CliffordAlgebra.ι Q₅ x) ∧
    w₅ * w₅ = algebraMap ℝ _ (a₀ * a₁ * a₂ * a₃ * a₄) := by
  intro Q₅ w₅ hodg5
  let e5 : Fin 5 → CliffordAlgebra Q₅ := fun i ↦ CliffordAlgebra.ι Q₅ (Pi.single i 1)
  have hsq5 : ∀ i : Fin 5, e5 i * e5 i = algebraMap ℝ _ (![a₀, a₁, a₂, a₃, a₄] i) := fun i ↦ by
    fin_cases i <;> simp [e5, CliffordAlgebra.ι_sq_scalar, Q₅]
  have hanti5 : ∀ i j : Fin 5, i ≠ j → e5 i * e5 j = -(e5 j * e5 i) :=
    diagQuadForm5_iota_anticomm a₀ a₁ a₂ a₃ a₄
  have hhodg5_val : ∀ x : Fin 5 → ℝ, (hodg5 x).val = CliffordAlgebra.ι Q₅ x * w₅ := by
    have hbas : ∀ i : Fin 5, (hodg5 (Pi.single i 1)).val = e5 i * w₅ := by
      intro i
      have h01 := hanti5 1 0 (by decide)
      have h02 := hanti5 2 0 (by decide)
      have h12 := hanti5 2 1 (by decide)
      have h03 := hanti5 3 0 (by decide)
      have h13 := hanti5 3 1 (by decide)
      have h23 := hanti5 3 2 (by decide)
      have h04 := hanti5 4 0 (by decide)
      have h14 := hanti5 4 1 (by decide)
      have h24 := hanti5 4 2 (by decide)
      have h34 := hanti5 4 3 (by decide)
      fin_cases i
      · change (hodg5 (Pi.single 0 1)).val = e5 0 * w₅
        have hval : (hodg5 (Pi.single 0 1)).val = a₀ • ((e5 1 * e5 2) * (e5 3 * e5 4)) := by
          simp only [hodg5, dimFiveHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 0),
            Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 0),
            Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 0),
            Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0),
            one_mul, zero_mul, zero_smul, sub_zero, add_zero]
          rfl
        rw [hval]
        change a₀ • ((e5 1 * e5 2) * (e5 3 * e5 4)) = e5 0 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
        rw [← mul_assoc (e5 0), ← mul_assoc (e5 0), ← mul_assoc (e5 0), ← mul_assoc (e5 0),
          hsq5 0, Algebra.algebraMap_eq_smul_one]
        simp [Algebra.smul_mul_assoc, mul_assoc]
      · change (hodg5 (Pi.single 1 1)).val = e5 1 * w₅
        have hval : (hodg5 (Pi.single 1 1)).val = -(a₁ • ((e5 0 * e5 2) * (e5 3 * e5 4))) := by
          simp only [hodg5, dimFiveHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 1),
            Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 1),
            Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 1),
            Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 1),
            one_mul, zero_mul, zero_smul, zero_sub, add_zero, sub_zero]
          rfl
        rw [hval]
        change -(a₁ • ((e5 0 * e5 2) * (e5 3 * e5 4))) =
            e5 1 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
        calc -(a₁ • ((e5 0 * e5 2) * (e5 3 * e5 4)))
            = -(e5 0 * ((e5 1 * e5 1) * (e5 2 * e5 3 * e5 4))) := by
                rw [hsq5 1, Algebra.algebraMap_eq_smul_one]
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
          _ = e5 1 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                calc -(e5 0 * ((e5 1 * e5 1) * (e5 2 * e5 3 * e5 4)))
                    = (-(e5 0 * e5 1)) * (e5 1 * e5 2 * e5 3 * e5 4) := by
                        simp only [neg_mul, mul_assoc]
                  _ = e5 1 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                        rw [← h01]; simp only [mul_assoc]
      · change (hodg5 (Pi.single 2 1)).val = e5 2 * w₅
        have hval : (hodg5 (Pi.single 2 1)).val = a₂ • ((e5 0 * e5 1) * (e5 3 * e5 4)) := by
          simp only [hodg5, dimFiveHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 2),
            Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 2),
            Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 2),
            Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 2),
            one_mul, zero_mul, zero_smul, sub_zero, zero_add, add_zero]
          rfl
        rw [hval]
        change a₂ • ((e5 0 * e5 1) * (e5 3 * e5 4)) =
            e5 2 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
        calc a₂ • ((e5 0 * e5 1) * (e5 3 * e5 4))
            = e5 0 * e5 1 * ((e5 2 * e5 2) * (e5 3 * e5 4)) := by
                rw [hsq5 2, Algebra.algebraMap_eq_smul_one]
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
          _ = -(e5 0 * (e5 2 * e5 1) * (e5 2 * e5 3 * e5 4)) := by
                rw [h12]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = e5 2 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                calc -(e5 0 * (e5 2 * e5 1) * (e5 2 * e5 3 * e5 4))
                    = (-(e5 0 * e5 2)) * (e5 1 * e5 2 * e5 3 * e5 4) := by
                        simp only [neg_mul, mul_assoc]
                  _ = e5 2 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                        rw [← h02]; simp only [mul_assoc]
      · change (hodg5 (Pi.single 3 1)).val = e5 3 * w₅
        have hval : (hodg5 (Pi.single 3 1)).val = -(a₃ • ((e5 0 * e5 1) * (e5 2 * e5 4))) := by
          simp only [hodg5, dimFiveHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 3),
            Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 3),
            Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 3),
            Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 3),
            one_mul, zero_mul, zero_smul, sub_zero, zero_sub, add_zero]
          rfl
        rw [hval]
        change -(a₃ • ((e5 0 * e5 1) * (e5 2 * e5 4))) =
            e5 3 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
        calc -(a₃ • ((e5 0 * e5 1) * (e5 2 * e5 4)))
            = -(e5 0 * e5 1 * e5 2 * ((e5 3 * e5 3) * e5 4)) := by
                rw [hsq5 3, Algebra.algebraMap_eq_smul_one]
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
          _ = e5 0 * e5 1 * (e5 3 * e5 2) * (e5 3 * e5 4) := by
                rw [h23]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -(e5 0 * (e5 3 * e5 1) * e5 2 * (e5 3 * e5 4)) := by
                rw [h13]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = e5 3 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                calc -(e5 0 * (e5 3 * e5 1) * e5 2 * (e5 3 * e5 4))
                    = (-(e5 0 * e5 3)) * (e5 1 * e5 2 * e5 3 * e5 4) := by
                        simp only [neg_mul, mul_assoc]
                  _ = e5 3 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                        rw [← h03]; simp only [mul_assoc]
      · change (hodg5 (Pi.single 4 1)).val = e5 4 * w₅
        have hval : (hodg5 (Pi.single 4 1)).val = a₄ • ((e5 0 * e5 1) * (e5 2 * e5 3)) := by
          simp only [hodg5, dimFiveHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 4),
            Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 4),
            Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 4),
            Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 4),
            one_mul, zero_mul, zero_smul, sub_zero, zero_add, add_zero]
          rfl
        rw [hval]
        change a₄ • ((e5 0 * e5 1) * (e5 2 * e5 3)) =
            e5 4 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
        calc a₄ • ((e5 0 * e5 1) * (e5 2 * e5 3))
            = e5 0 * e5 1 * e5 2 * e5 3 * (e5 4 * e5 4) := by
                rw [hsq5 4, Algebra.algebraMap_eq_smul_one]
                simp [Algebra.mul_smul_comm, mul_assoc]
          _ = -(e5 0 * e5 1 * e5 2 * (e5 4 * e5 3) * e5 4) := by
                rw [h34]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = e5 0 * e5 1 * (e5 4 * e5 2) * e5 3 * e5 4 := by
                rw [h24]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -(e5 0 * (e5 4 * e5 1) * e5 2 * e5 3 * e5 4) := by
                rw [h14]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = e5 4 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                calc -(e5 0 * (e5 4 * e5 1) * e5 2 * e5 3 * e5 4)
                    = (-(e5 0 * e5 4)) * (e5 1 * e5 2 * e5 3 * e5 4) := by
                        simp only [neg_mul, mul_assoc]
                  _ = e5 4 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) := by
                        rw [← h04]; simp only [mul_assoc]
    intro x
    have hx : x = ∑ i : Fin 5, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change (CliffordAlgebra.even Q₅).val (hodg5 x) = CliffordAlgebra.ι Q₅ x * w₅
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_mul, Algebra.smul_mul_assoc]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (hbas i)
  have hw5_comm : ∀ x : Fin 5 → ℝ, CliffordAlgebra.ι Q₅ x * w₅ = w₅ * CliffordAlgebra.ι Q₅ x := by
    have hs : ∀ (i u v : Fin 5), i ≠ u → i ≠ v →
        e5 i * (e5 u * e5 v) = (e5 u * e5 v) * e5 i :=
      fun i u v hiu hiv ↦ by
        calc e5 i * (e5 u * e5 v) = (e5 i * e5 u) * e5 v := by simp only [mul_assoc]
          _ = -(e5 u * (e5 i * e5 v)) := by rw [hanti5 i u hiu]; simp only [neg_mul, mul_assoc]
          _ = (e5 u * e5 v) * e5 i := by
                rw [hanti5 i v hiv]; simp only [mul_neg, neg_neg, mul_assoc]
    have hbas : ∀ i : Fin 5, e5 i * w₅ = w₅ * e5 i := by
      intro i
      fin_cases i
      · calc e5 0 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
            = e5 0 * (e5 0 * (e5 1 * e5 2) * (e5 3 * e5 4)) := by simp only [mul_assoc]
          _ = e5 0 * ((e5 1 * e5 2) * (e5 0 * (e5 3 * e5 4))) := by
                rw [hs 0 1 2 (by decide) (by decide)]; simp only [mul_assoc]
          _ = (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) * e5 0 := by
                rw [hs 0 3 4 (by decide) (by decide)]; simp only [mul_assoc]
      · calc e5 1 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
            = -(e5 0 * e5 1 * (e5 1 * e5 2) * (e5 3 * e5 4)) := by
                rw [← mul_assoc (e5 1), ← mul_assoc (e5 1), ← mul_assoc (e5 1),
                  ← mul_assoc (e5 1), hanti5 1 0 (by decide)]; simp only [neg_mul, mul_assoc]
          _ = (e5 0 * e5 1 * e5 2) * (e5 1 * (e5 3 * e5 4)) := by
                rw [hanti5 1 2 (by decide)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) * e5 1 := by
                rw [hs 1 3 4 (by decide) (by decide)]; simp only [mul_assoc]
      · calc e5 2 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
            = (e5 2 * (e5 0 * e5 1)) * e5 2 * (e5 3 * e5 4) := by simp only [mul_assoc]
          _ = (e5 0 * e5 1 * e5 2) * (e5 2 * (e5 3 * e5 4)) := by
                rw [hs 2 0 1 (by decide) (by decide)]; simp only [mul_assoc]
          _ = (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) * e5 2 := by
                rw [hs 2 3 4 (by decide) (by decide)]; simp only [mul_assoc]
      · calc e5 3 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
            = (e5 3 * (e5 0 * e5 1)) * e5 2 * e5 3 * e5 4 := by simp only [mul_assoc]
          _ = (e5 0 * e5 1) * (e5 3 * e5 2) * e5 3 * e5 4 := by
                rw [hs 3 0 1 (by decide) (by decide)]; simp only [mul_assoc]
          _ = -(e5 0 * e5 1 * e5 2 * e5 3 * (e5 3 * e5 4)) := by
                rw [hanti5 3 2 (by decide)]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) * e5 3 := by
                rw [hanti5 3 4 (by decide)]; simp only [mul_neg, neg_neg, mul_assoc]
      · calc e5 4 * (e5 0 * e5 1 * e5 2 * e5 3 * e5 4)
            = (e5 4 * (e5 0 * e5 1)) * (e5 2 * e5 3) * e5 4 := by simp only [mul_assoc]
          _ = (e5 0 * e5 1) * (e5 4 * (e5 2 * e5 3)) * e5 4 := by
                rw [hs 4 0 1 (by decide) (by decide)]; simp only [mul_assoc]
          _ = (e5 0 * e5 1 * e5 2 * e5 3 * e5 4) * e5 4 := by
                rw [hs 4 2 3 (by decide) (by decide)]; simp only [mul_assoc]
    intro x
    have hx : x = ∑ i : Fin 5, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) (hbas i)
  have hw5_sq : w₅ * w₅ = algebraMap ℝ _ (a₀ * a₁ * a₂ * a₃ * a₄) := by
    have hp_sq : ∀ u v : Fin 5, u ≠ v →
        (e5 u * e5 v) * (e5 u * e5 v) =
          algebraMap ℝ _ (-(![a₀, a₁, a₂, a₃, a₄] u * ![a₀, a₁, a₂, a₃, a₄] v)) := by
      intro u v huv
      calc (e5 u * e5 v) * (e5 u * e5 v) = e5 u * (e5 v * e5 u) * e5 v := by simp only [mul_assoc]
        _ = -((e5 u * e5 u) * (e5 v * e5 v)) := by
              rw [hanti5 v u huv.symm]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = _ := by rw [hsq5 u, hsq5 v, ← map_mul, ← map_neg]
    have h4comm : ∀ u v : Fin 5, u ≠ 4 → v ≠ 4 → e5 4 * (e5 u * e5 v) = (e5 u * e5 v) * e5 4 :=
      fun u v hu hv ↦ by
        calc e5 4 * (e5 u * e5 v) = (e5 4 * e5 u) * e5 v := by simp only [mul_assoc]
          _ = -(e5 u * (e5 4 * e5 v)) := by rw [hanti5 4 u hu.symm]; simp only [neg_mul, mul_assoc]
          _ = (e5 u * e5 v) * e5 4 := by
                rw [hanti5 4 v hv.symm]; simp only [mul_neg, neg_neg, mul_assoc]
    have h23_01 : (e5 2 * e5 3) * (e5 0 * e5 1) = (e5 0 * e5 1) * (e5 2 * e5 3) := by
      have hs : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → e5 i * (e5 0 * e5 1) = (e5 0 * e5 1) * e5 i :=
        fun i h0' h1' ↦ by
          calc e5 i * (e5 0 * e5 1) = (e5 i * e5 0) * e5 1 := by simp only [mul_assoc]
            _ = -(e5 0 * (e5 i * e5 1)) := by rw [hanti5 i 0 h0']; simp only [neg_mul, mul_assoc]
            _ = (e5 0 * e5 1) * e5 i := by
                  rw [hanti5 i 1 h1']; simp only [mul_neg, neg_neg, mul_assoc]
      calc (e5 2 * e5 3) * (e5 0 * e5 1) = e5 2 * (e5 3 * (e5 0 * e5 1)) := by simp only [mul_assoc]
        _ = (e5 2 * (e5 0 * e5 1)) * e5 3 := by
              rw [hs 3 (by decide) (by decide)]; simp only [mul_assoc]
        _ = (e5 0 * e5 1) * (e5 2 * e5 3) := by
              rw [hs 2 (by decide) (by decide)]; simp only [mul_assoc]
    calc w₅ * w₅
        = (e5 0 * e5 1) * (e5 2 * e5 3) * (e5 4 * (e5 0 * e5 1)) * (e5 2 * e5 3) * e5 4 := by
            dsimp only [w₅, dimFiveVol5, e5, Q₅]; simp only [mul_assoc]
      _ = (e5 0 * e5 1) * ((e5 2 * e5 3) * (e5 0 * e5 1)) * (e5 4 * (e5 2 * e5 3)) * e5 4 := by
            rw [h4comm 0 1 (by decide) (by decide)]; simp only [mul_assoc]
      _ = ((e5 0 * e5 1) * (e5 0 * e5 1)) * ((e5 2 * e5 3) * (e5 2 * e5 3)) * (e5 4 * e5 4) := by
            rw [h23_01, h4comm 2 3 (by decide) (by decide)]; simp only [mul_assoc]
      _ = algebraMap ℝ _ (a₀ * a₁ * a₂ * a₃ * a₄) := by
            rw [hp_sq 0 1 (by decide), hp_sq 2 3 (by decide), hsq5 4, ← map_mul, ← map_mul]
            congr 1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  exact ⟨hhodg5_val, hw5_comm, hw5_sq⟩

set_option maxHeartbeats 400000 in
-- 6D Clifford EvenHom contract_mid algebra over Cl⁺(2,3) ⊗ ℂ
private noncomputable def dimSixToTensor5C (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ)
    (h0 : 0 < a₀) (h1 : 0 < a₁) (h2 : a₂ < 0) (h3 : a₃ < 0) (h4 : a₄ < 0) (h5 : a₅ < 0) :
    CliffordAlgebra.even (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) →ₐ[ℝ]
      (CliffordAlgebra.even (diagQuadForm5 a₀ a₁ a₂ a₃ a₄) ⊗[ℝ] ℂ) := by
  let Q₆ := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅
  let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
  let Δ₅ : ℝ := a₀ * a₁ * a₂ * a₃ * a₄
  let Δ₆ : ℝ := a₀ * a₁ * a₂ * a₃ * a₄ * a₅
  have hΔ₅_neg : Δ₅ < 0 := by
    have h01 : 0 < a₀ * a₁ := mul_pos h0 h1
    have h23 : 0 < a₂ * a₃ := mul_pos_of_neg_of_neg h2 h3
    have h0123 : 0 < (a₀ * a₁) * (a₂ * a₃) := mul_pos h01 h23
    have heq : Δ₅ = ((a₀ * a₁) * (a₂ * a₃)) * a₄ := by dsimp only [Δ₅]; ring
    rw [heq]; exact mul_neg_of_pos_of_neg h0123 h4
  have hΔ₅_ne : Δ₅ ≠ 0 := ne_of_lt hΔ₅_neg
  have hΔ₆_pos : 0 < Δ₆ := by
    have heq : Δ₆ = Δ₅ * a₅ := rfl
    rw [heq]; exact mul_pos_of_neg_of_neg hΔ₅_neg h5
  let s : ℝ := Real.sqrt Δ₆
  have hs_sq : s * s = Δ₆ := Real.mul_self_sqrt (le_of_lt hΔ₆_pos)
  let w₅ : CliffordAlgebra Q₅ := dimFiveVol5 a₀ a₁ a₂ a₃ a₄
  let hodg5 : (Fin 5 → ℝ) →ₗ[ℝ] CliffordAlgebra.even Q₅ := dimFiveHodgeStar a₀ a₁ a₂ a₃ a₄
  have h5p := dimFiveHodgeStar_props a₀ a₁ a₂ a₃ a₄
  have hhodg5_val : ∀ x : Fin 5 → ℝ, (hodg5 x).val = CliffordAlgebra.ι Q₅ x * w₅ := h5p.1
  have hw5_comm : ∀ x : Fin 5 → ℝ, CliffordAlgebra.ι Q₅ x * w₅ = w₅ * CliffordAlgebra.ι Q₅ x :=
    h5p.2.1
  have hw5_sq : w₅ * w₅ = algebraMap ℝ _ Δ₅ := h5p.2.2
  let init5 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun x i ↦ x i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hQ6_split : ∀ x : Fin 6 → ℝ, Q₆ x = Q₅ (init5 x) + a₅ * (x 5 * x 5) := fun x ↦ by
    change diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅ x = diagQuadForm5 a₀ a₁ a₂ a₃ a₄ (init5 x) + _
    rw [diagQuadForm6_apply, diagQuadForm5_apply]; rfl
  let c₆ : ℝ := Δ₅⁻¹ * s
  have hc₆_sq : c₆ * c₆ * Δ₅ = a₅ := by
    dsimp only [c₆]
    have : s * s = Δ₆ := hs_sq
    have : Δ₆ = Δ₅ * a₅ := rfl
    field_simp [hΔ₅_ne]; nlinarith
  let bilin6 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) →ₗ[ℝ] (CliffordAlgebra.even Q₅ ⊗[ℝ] ℂ) :=
    LinearMap.mk₂ ℝ (fun x y ↦
      ((CliffordAlgebra.even.ι Q₅).bilin (init5 x) (init5 y) +
        (a₅ * x 5 * y 5) • (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
      (c₆ • (y 5 • hodg5 (init5 x) - x 5 • hodg5 (init5 y))) ⊗ₜ[ℝ] Complex.I)
      (fun x₁ x₂ y ↦ by
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, mul_add, add_smul,
          smul_add, smul_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul]; abel)
      (fun r x y ↦ by
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_add, smul_sub, TensorProduct.smul_tmul', smul_smul]
        have h1 : a₅ * (r * x 5) * y 5 = r * (a₅ * x 5 * y 5) := by ring
        have h2 : c₆ * (y 5 * r) = r * (c₆ * y 5) := by ring
        have h3 : c₆ * (r * x 5) = r * (c₆ * x 5) := by ring
        rw [h1, h2, h3])
      (fun x y₁ y₂ ↦ by
        simp only [map_add, Pi.add_apply, mul_add, add_smul, smul_add, smul_sub,
          TensorProduct.add_tmul, TensorProduct.sub_tmul]; abel)
      (fun r x y ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_sub,
          TensorProduct.smul_tmul', smul_smul]
        have h1 : a₅ * x 5 * (r * y 5) = r * (a₅ * x 5 * y 5) := by ring
        have h2 : c₆ * (r * y 5) = r * (c₆ * y 5) := by ring
        have h3 : c₆ * (x 5 * r) = r * (c₆ * x 5) := by ring
        rw [h1, h2, h3])
  refine CliffordAlgebra.even.lift Q₆
    { bilin := bilin6
      contract := fun x ↦ by
        dsimp only [bilin6, LinearMap.mk₂_apply]
        rw [(CliffordAlgebra.even.ι Q₅).contract, sub_self, smul_zero, TensorProduct.zero_tmul,
          add_zero, Algebra.algebraMap_eq_smul_one, ← add_smul, hQ6_split x,
          Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
        congr 1; ring_nf
      contract_mid := fun x y z ↦ by
        dsimp only [bilin6, LinearMap.mk₂_apply]
        let A₁ : CliffordAlgebra.even Q₅ :=
          (CliffordAlgebra.even.ι Q₅).bilin (init5 x) (init5 y) + (a₅ * x 5 * y 5) • 1
        let B₁ : CliffordAlgebra.even Q₅ := c₆ • (y 5 • hodg5 (init5 x) - x 5 • hodg5 (init5 y))
        let A₂ : CliffordAlgebra.even Q₅ :=
          (CliffordAlgebra.even.ι Q₅).bilin (init5 y) (init5 z) + (a₅ * y 5 * z 5) • 1
        let B₂ : CliffordAlgebra.even Q₅ := c₆ • (z 5 • hodg5 (init5 y) - y 5 • hodg5 (init5 z))
        let A₃ : CliffordAlgebra.even Q₅ :=
          (CliffordAlgebra.even.ι Q₅).bilin (init5 x) (init5 z) + (a₅ * x 5 * z 5) • 1
        let B₃ : CliffordAlgebra.even Q₅ := c₆ • (z 5 • hodg5 (init5 x) - x 5 • hodg5 (init5 z))
        change (A₁ ⊗ₜ[ℝ] (1 : ℂ) + B₁ ⊗ₜ[ℝ] Complex.I) *
            (A₂ ⊗ₜ[ℝ] (1 : ℂ) + B₂ ⊗ₜ[ℝ] Complex.I) =
          Q₆ y • (A₃ ⊗ₜ[ℝ] (1 : ℂ) + B₃ ⊗ₜ[ℝ] Complex.I)
        have hmulC : (A₁ ⊗ₜ[ℝ] (1 : ℂ) + B₁ ⊗ₜ[ℝ] Complex.I) *
            (A₂ ⊗ₜ[ℝ] (1 : ℂ) + B₂ ⊗ₜ[ℝ] Complex.I) =
            (A₁ * A₂ - B₁ * B₂) ⊗ₜ[ℝ] (1 : ℂ) + (A₁ * B₂ + B₁ * A₂) ⊗ₜ[ℝ] Complex.I := by
          simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
            Complex.I_mul_I, TensorProduct.tmul_neg, TensorProduct.sub_tmul, TensorProduct.add_tmul]
          abel
        rw [hmulC, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        have hcoe_smul : ∀ (r : ℝ) (u : CliffordAlgebra.even Q₅), (r • u).val = r • u.val :=
          fun _ _ ↦ rfl
        have hA_val : ∀ u v : Fin 5 → ℝ, ∀ t : ℝ,
            ((CliffordAlgebra.even.ι Q₅).bilin u v + t • (1 : CliffordAlgebra.even Q₅)).val =
            CliffordAlgebra.ι Q₅ u * CliffordAlgebra.ι Q₅ v + t • (1 : CliffordAlgebra Q₅) :=
          fun _ _ _ ↦ rfl
        have hB_raw : ∀ (u v : Fin 5 → ℝ) (p q : ℝ),
            (c₆ • (q • hodg5 u - p • hodg5 v)).val =
            c₆ • (q • (CliffordAlgebra.ι Q₅ u * w₅) - p • (CliffordAlgebra.ι Q₅ v * w₅)) := by
          intro u v p q
          change c₆ • (q • (hodg5 u).val - p • (hodg5 v).val) = _
          rw [hhodg5_val, hhodg5_val]
        have hRe : A₁ * A₂ - B₁ * B₂ = Q₆ y • A₃ := by
          apply Subtype.ext
          have hB12 : (B₁ * B₂).val =
              a₅ • ((y 5 • CliffordAlgebra.ι Q₅ (init5 x) - x 5 • CliffordAlgebra.ι Q₅ (init5 y)) *
                (z 5 • CliffordAlgebra.ι Q₅ (init5 y) - y 5 • CliffordAlgebra.ι Q₅ (init5 z))) := by
            have hB1 : B₁.val = c₆ • ((y 5 • CliffordAlgebra.ι Q₅ (init5 x) -
                x 5 • CliffordAlgebra.ι Q₅ (init5 y)) * w₅) := by
              rw [hB_raw, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            have hB2 : B₂.val = c₆ • ((z 5 • CliffordAlgebra.ι Q₅ (init5 y) -
                y 5 • CliffordAlgebra.ι Q₅ (init5 z)) * w₅) := by
              rw [hB_raw, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            rw [Subalgebra.coe_mul, hB1, hB2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_smul]
            have hcomm_sub : w₅ * (z 5 • CliffordAlgebra.ι Q₅ (init5 y) -
                  y 5 • CliffordAlgebra.ι Q₅ (init5 z)) =
                (z 5 • CliffordAlgebra.ι Q₅ (init5 y) -
                  y 5 • CliffordAlgebra.ι Q₅ (init5 z)) * w₅ := by
              have h := (hw5_comm (z 5 • init5 y - y 5 • init5 z)).symm
              rw [map_sub, map_smul, map_smul] at h
              exact h
            rw [mul_assoc _ w₅ _, ← mul_assoc w₅ _ w₅, hcomm_sub, mul_assoc _ w₅ w₅,
              ← mul_assoc _ _ (w₅ * w₅), hw5_sq, Algebra.algebraMap_eq_smul_one,
              Algebra.mul_smul_comm, mul_one, smul_smul, hc₆_sq]
          rw [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe_smul, hB12]
          dsimp only [A₁, A₂, A₃]
          rw [hA_val, hA_val, hA_val, hQ6_split y]
          have hιy : CliffordAlgebra.ι Q₅ (init5 y) * CliffordAlgebra.ι Q₅ (init5 y) =
              Q₅ (init5 y) • (1 : CliffordAlgebra Q₅) := by
            rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
          generalize hix : CliffordAlgebra.ι Q₅ (init5 x) = ix
          generalize hiy : CliffordAlgebra.ι Q₅ (init5 y) = iy
          generalize hiz : CliffordAlgebra.ι Q₅ (init5 z) = iz
          generalize hqy : Q₅ (init5 y) = qy
          rw [hiy, hqy] at hιy
          have hmain : ∀ (u v w : CliffordAlgebra Q₅) (q x5 y5 z5 : ℝ),
              v * v = q • (1 : CliffordAlgebra Q₅) →
              ((u * v + (a₅ * x5 * y5) • 1) * (v * w + (a₅ * y5 * z5) • 1)) -
                a₅ • ((y5 • u - x5 • v) * (z5 • v - y5 • w)) =
              (q + a₅ * (y5 * y5)) • (u * w + (a₅ * x5 * z5) • 1) := by
            intro u v w q x5 y5 z5 hvv
            have h1 : (u * v) * (v * w) = q • (u * w) := by
              rw [mul_assoc, ← mul_assoc v v w, hvv, Algebra.smul_mul_assoc, one_mul,
                Algebra.mul_smul_comm]
            have h2 : (u * v) * ((a₅ * y5 * z5) • (1 : CliffordAlgebra Q₅)) =
                (a₅ * y5 * z5) • (u * v) := by
              rw [Algebra.mul_smul_comm, mul_one]
            have h3 : ((a₅ * x5 * y5) • (1 : CliffordAlgebra Q₅)) * (v * w) =
                (a₅ * x5 * y5) • (v * w) := by
              rw [Algebra.smul_mul_assoc, one_mul]
            have h4 : ((a₅ * x5 * y5) • (1 : CliffordAlgebra Q₅)) *
                ((a₅ * y5 * z5) • (1 : CliffordAlgebra Q₅)) =
                (a₅ * a₅ * x5 * y5 * y5 * z5) • (1 : CliffordAlgebra Q₅) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]; congr 1; ring
            have h5 : (y5 • u - x5 • v) * (z5 • v - y5 • w) =
                (y5 * z5) • (u * v) - (y5 * y5) • (u * w) - (x5 * z5 * q) • 1 +
                  (x5 * y5) • (v * w) := by
              simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hvv,
                smul_sub, smul_smul]
              have hc1 : z5 * y5 = y5 * z5 := by ring
              have hc2 : z5 * (x5 * q) = x5 * z5 * q := by ring
              have hc3 : y5 * x5 = x5 * y5 := by ring
              rw [hc1, hc2, hc3]; abel
            rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, h5]
            module
          exact hmain ix iy iz qy (x 5) (y 5) (z 5) hιy
        have hIm : A₁ * B₂ + B₁ * A₂ = Q₆ y • B₃ := by
          apply Subtype.ext
          rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hcoe_smul (Q₆ y)]
          dsimp only [A₁, A₂, B₁, B₂, B₃]
          rw [hA_val, hA_val, hB_raw, hB_raw, hB_raw, hQ6_split y]
          have hcomm_y : CliffordAlgebra.ι Q₅ (init5 y) * w₅ =
              w₅ * CliffordAlgebra.ι Q₅ (init5 y) := hw5_comm (init5 y)
          have hcomm_z : CliffordAlgebra.ι Q₅ (init5 z) * w₅ =
              w₅ * CliffordAlgebra.ι Q₅ (init5 z) := hw5_comm (init5 z)
          have hιy : CliffordAlgebra.ι Q₅ (init5 y) * CliffordAlgebra.ι Q₅ (init5 y) =
              Q₅ (init5 y) • (1 : CliffordAlgebra Q₅) := by
            rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
          generalize hix : CliffordAlgebra.ι Q₅ (init5 x) = ix
          generalize hiy : CliffordAlgebra.ι Q₅ (init5 y) = iy
          generalize hiz : CliffordAlgebra.ι Q₅ (init5 z) = iz
          generalize hqy : Q₅ (init5 y) = qy
          rw [hiy, hqy] at hιy
          rw [hiy] at hcomm_y
          rw [hiz] at hcomm_z
          have hmain : ∀ (u v w : CliffordAlgebra Q₅) (q x5 y5 z5 : ℝ),
              v * v = q • (1 : CliffordAlgebra Q₅) →
              v * w₅ = w₅ * v → w * w₅ = w₅ * w →
              ((u * v + (a₅ * x5 * y5) • 1) * (c₆ • (z5 • (v * w₅) - y5 • (w * w₅)))) +
                ((c₆ • (y5 • (u * w₅) - x5 • (v * w₅))) * (v * w + (a₅ * y5 * z5) • 1)) =
              (q + a₅ * (y5 * y5)) • (c₆ • (z5 • (u * w₅) - x5 • (w * w₅))) := by
            intro u v w q x5 y5 z5 hvv hvw hww
            have hc1 : (u * v) * (v * w₅) = q • (u * w₅) := by
              rw [mul_assoc, ← mul_assoc v v w₅, hvv, Algebra.smul_mul_assoc, one_mul,
                Algebra.mul_smul_comm]
            have hc2 : (u * w₅) * (v * w) = (u * v) * (w * w₅) := by
              rw [mul_assoc u w₅ (v * w), ← mul_assoc w₅ v w, ← hvw, mul_assoc v w₅ w, ← hww,
                ← mul_assoc u v (w * w₅)]
            have hc3 : (v * w₅) * (v * w) = q • (w * w₅) := by
              rw [mul_assoc v w₅ (v * w), ← mul_assoc w₅ v w, ← hvw, mul_assoc v w₅ w,
                ← mul_assoc v v (w₅ * w), hvv, Algebra.smul_mul_assoc, one_mul, hww]
            simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, one_mul, mul_one, hc1, hc2, hc3]
            module
          exact hmain ix iy iz qy (x 5) (y 5) (z 5) hιy hcomm_y hcomm_z
        rw [hRe, hIm] }

private lemma dimSixToTensor5C_bilin (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ)
    (h0 : 0 < a₀) (h1 : 0 < a₁) (h2 : a₂ < 0) (h3 : a₃ < 0) (h4 : a₄ < 0) (h5 : a₅ < 0)
    (x y : Fin 6 → ℝ) :
    let Q₆ := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅
    let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
    let Δ₅ : ℝ := a₀ * a₁ * a₂ * a₃ * a₄
    let c₆ : ℝ := Δ₅⁻¹ * Real.sqrt (a₀ * a₁ * a₂ * a₃ * a₄ * a₅)
    let ix : Fin 5 → ℝ := fun i ↦ x i.castSucc
    let iy : Fin 5 → ℝ := fun i ↦ y i.castSucc
    dimSixToTensor5C a₀ a₁ a₂ a₃ a₄ a₅ h0 h1 h2 h3 h4 h5 ((CliffordAlgebra.even.ι Q₆).bilin x y) =
      ((CliffordAlgebra.even.ι Q₅).bilin ix iy +
        (a₅ * x 5 * y 5) • (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
      (c₆ • (y 5 • dimFiveHodgeStar a₀ a₁ a₂ a₃ a₄ ix -
        x 5 • dimFiveHodgeStar a₀ a₁ a₂ a₃ a₄ iy)) ⊗ₜ[ℝ] Complex.I := by
  dsimp only [dimSixToTensor5C]
  rw [CliffordAlgebra.even.lift_ι]
  rfl

set_option maxHeartbeats 600000 in
-- 6D Clifford even algebra equivalence Cl⁺_ℝ(2,4) ≃ Cl⁺_ℝ(2,3) ⊗ ℂ ≃ M₄(ℂ)
/-- **`Spin(2, 4) ≅ SU(2, 2)` 6-DIMENSIONAL CLIFFORD–WEIL ISOMORPHISM
(`dimSix_signature_24_evenClifford_equiv_mat4_complex`)**:
Over signature `(2, 4)` (`6D` transcendental lattice `T_ℝ` of a `ρ = 16` K3 surface: `a₀, a₁ > 0` and
`a₂, a₃, a₄, a₅ < 0`):
1. Explicit `ℝ`-algebra isomorphism:
   **`Cl⁺_ℝ(diag(a₀..a₅)) ≃ₐ[ℝ] Cl⁺_ℝ(diag(a₀..a₄)) ⊗_ℝ ℂ`** and
   **`Cl⁺_ℝ(diag(a₀..a₅)) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ`**!
2. Real dimension `Module.finrank ℝ (Cl⁺_ℝ(2, 4)) = 32` (`2^(6-1) = 16 × 2 = dim_ℝ M₄(ℂ)`),
3. The central volume element `J₆ = (√(a₀⋯a₅))⁻¹ • ω₆` directly satisfies `J₆² = -1`! -/
theorem dimSix_signature_24_evenClifford_equiv_mat4_complex (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ)
    (h0 : 0 < a₀) (h1 : 0 < a₁) (h2 : a₂ < 0) (h3 : a₃ < 0) (h4 : a₄ < 0) (h5 : a₅ < 0) :
    let Q₆ := diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅
    let Δ₆ := a₀ * a₁ * a₂ * a₃ * a₄ * a₅
    let J₆ : CliffordAlgebra.even Q₆ :=
      (Real.sqrt Δ₆)⁻¹ • dimSixEvenCliffordVolume a₀ a₁ a₂ a₃ a₄ a₅
    Nonempty (CliffordAlgebra.even Q₆ ≃ₐ[ℝ]
      (CliffordAlgebra.even (diagQuadForm5 a₀ a₁ a₂ a₃ a₄) ⊗[ℝ] ℂ)) ∧
    Nonempty (CliffordAlgebra.even Q₆ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) ∧
    Module.finrank ℝ (CliffordAlgebra.even Q₆) = 32 ∧
    J₆ * J₆ = -1 ∧
    (∀ z : CliffordAlgebra.even Q₆, J₆ * z = z * J₆) := by
  intro Q₆ Δ₆ J₆
  let Q₅ := diagQuadForm5 a₀ a₁ a₂ a₃ a₄
  let Δ₅ : ℝ := a₀ * a₁ * a₂ * a₃ * a₄
  have hΔ₅_neg : Δ₅ < 0 := by
    have h01 : 0 < a₀ * a₁ := mul_pos h0 h1
    have h23 : 0 < a₂ * a₃ := mul_pos_of_neg_of_neg h2 h3
    have h0123 : 0 < (a₀ * a₁) * (a₂ * a₃) := mul_pos h01 h23
    have heq : Δ₅ = ((a₀ * a₁) * (a₂ * a₃)) * a₄ := by dsimp only [Δ₅]; ring
    rw [heq]; exact mul_neg_of_pos_of_neg h0123 h4
  have hΔ₅_ne : Δ₅ ≠ 0 := ne_of_lt hΔ₅_neg
  have hΔ₆_pos : 0 < Δ₆ := by
    have heq : Δ₆ = Δ₅ * a₅ := rfl
    rw [heq]; exact mul_pos_of_neg_of_neg hΔ₅_neg h5
  let s : ℝ := Real.sqrt Δ₆
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ₆_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s * s = Δ₆ := Real.mul_self_sqrt (le_of_lt hΔ₆_pos)
  have hω := dimSix_volume_central_and_sq a₀ a₁ a₂ a₃ a₄ a₅
  have hJ_sq : J₆ * J₆ = -1 := by
    dsimp only [J₆]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hω.1,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    have hcoef : s⁻¹ * s⁻¹ * -Δ₆ = -1 := by
      have : s * s = Δ₆ := hs_sq
      field_simp [hs_ne]; linarith
    change (s⁻¹ * s⁻¹ * -Δ₆) • (1 : CliffordAlgebra.even Q₆) = -1
    rw [hcoef, neg_one_smul]
  have hJ_cent : ∀ z : CliffordAlgebra.even Q₆, J₆ * z = z * J₆ := fun z ↦ by
    dsimp only [J₆]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hω.2.1 z]
  let snoc0 : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun x ↦ Fin.snoc x 0
      map_add' := fun x y ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
      map_smul' := fun r x ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc] }
  have hQ_snoc : ∀ x : Fin 5 → ℝ, Q₆ (snoc0 x) = Q₅ x := fun x ↦ by
    change diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅ (Fin.snoc (α := fun _ ↦ ℝ) x 0) =
      diagQuadForm5 a₀ a₁ a₂ a₃ a₄ x
    rw [diagQuadForm6_apply, diagQuadForm5_apply]
    have hs : ∀ i : Fin 5, Fin.snoc (α := fun _ ↦ ℝ) x 0 i.castSucc = x i := fun i ↦ by
      simp [Fin.snoc]
    have hs5 : Fin.snoc (α := fun _ ↦ ℝ) x 0 (Fin.last 5) = 0 := by simp [Fin.snoc]
    have h0' : Fin.snoc (α := fun _ ↦ ℝ) x 0 0 = x 0 := hs 0
    have h1' : Fin.snoc (α := fun _ ↦ ℝ) x 0 1 = x 1 := hs 1
    have h2' : Fin.snoc (α := fun _ ↦ ℝ) x 0 2 = x 2 := hs 2
    have h3' : Fin.snoc (α := fun _ ↦ ℝ) x 0 3 = x 3 := hs 3
    have h4' : Fin.snoc (α := fun _ ↦ ℝ) x 0 4 = x 4 := hs 4
    have h5' : Fin.snoc (α := fun _ ↦ ℝ) x 0 5 = 0 := hs5
    rw [h0', h1', h2', h3', h4', h5']; ring
  let f₁ : CliffordAlgebra.even Q₅ →ₐ[ℝ] CliffordAlgebra.even Q₆ :=
    CliffordAlgebra.even.lift Q₅
      { bilin := LinearMap.mk₂ ℝ (fun x y ↦ (CliffordAlgebra.even.ι Q₆).bilin (snoc0 x) (snoc0 y))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        contract := fun x ↦ by
          dsimp only [LinearMap.mk₂_apply]
          rw [(CliffordAlgebra.even.ι Q₆).contract (snoc0 x), hQ_snoc]
        contract_mid := fun x y z ↦ by
          dsimp only [LinearMap.mk₂_apply]
          rw [(CliffordAlgebra.even.ι Q₆).contract_mid (snoc0 x) (snoc0 y) (snoc0 z), hQ_snoc] }
  let f₂ : ℂ →ₐ[ℝ] CliffordAlgebra.even Q₆ :=
    { toFun := fun z ↦ z.re • (1 : CliffordAlgebra.even Q₆) + z.im • J₆
      map_one' := by simp
      map_mul' := fun z w ↦ by
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
          mul_one, hJ_sq, smul_neg, Complex.mul_re, Complex.mul_im, sub_smul, add_smul]
        module
      map_zero' := by simp
      map_add' := fun z w ↦ by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  have hcomm : ∀ u z, Commute (f₁ u) (f₂ z) := fun u z ↦ by
    dsimp only [Commute, SemiconjBy, f₂, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
      hJ_cent]
  let ψ₆ : (CliffordAlgebra.even Q₅ ⊗[ℝ] ℂ) →ₐ[ℝ] CliffordAlgebra.even Q₆ :=
    Algebra.TensorProduct.lift f₁ f₂ hcomm
  let e5 : Fin 5 → CliffordAlgebra Q₅ := fun i ↦ CliffordAlgebra.ι Q₅ (Pi.single i 1)
  let b5 : Fin 5 → Fin 5 → CliffordAlgebra.even Q₅ :=
    fun i j ↦ (CliffordAlgebra.even.ι Q₅).bilin (Pi.single i 1) (Pi.single j 1)
  let w₅ : CliffordAlgebra Q₅ := dimFiveVol5 a₀ a₁ a₂ a₃ a₄
  let hodg5 : (Fin 5 → ℝ) →ₗ[ℝ] CliffordAlgebra.even Q₅ := dimFiveHodgeStar a₀ a₁ a₂ a₃ a₄
  have h5p := dimFiveHodgeStar_props a₀ a₁ a₂ a₃ a₄
  have hhodg5_val : ∀ x : Fin 5 → ℝ, (hodg5 x).val = CliffordAlgebra.ι Q₅ x * w₅ := h5p.1
  have hw5_comm : ∀ x : Fin 5 → ℝ, CliffordAlgebra.ι Q₅ x * w₅ = w₅ * CliffordAlgebra.ι Q₅ x :=
    h5p.2.1
  have hw5_sq : w₅ * w₅ = algebraMap ℝ _ Δ₅ := h5p.2.2
  let init5 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun x i ↦ x i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let c₆ : ℝ := Δ₅⁻¹ * s
  let φ₆ : CliffordAlgebra.even Q₆ →ₐ[ℝ] (CliffordAlgebra.even Q₅ ⊗[ℝ] ℂ) :=
    dimSixToTensor5C a₀ a₁ a₂ a₃ a₄ a₅ h0 h1 h2 h3 h4 h5
  have hφ_bilin : ∀ x y : Fin 6 → ℝ,
      φ₆ ((CliffordAlgebra.even.ι Q₆).bilin x y) =
        ((CliffordAlgebra.even.ι Q₅).bilin (init5 x) (init5 y) +
          (a₅ * x 5 * y 5) • (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
        (c₆ • (y 5 • hodg5 (init5 x) - x 5 • hodg5 (init5 y))) ⊗ₜ[ℝ] Complex.I :=
    dimSixToTensor5C_bilin a₀ a₁ a₂ a₃ a₄ a₅ h0 h1 h2 h3 h4 h5
  have hφψ : φ₆.comp ψ₆ = AlgHom.id ℝ (CliffordAlgebra.even Q₅ ⊗[ℝ] ℂ) := by
    apply Algebra.TensorProduct.ext
    · apply CliffordAlgebra.even.algHom_ext Q₅
      apply CliffordAlgebra.EvenHom.ext; apply LinearMap.ext₂; intro x y
      change φ₆ (ψ₆ ((CliffordAlgebra.even.ι Q₅).bilin x y ⊗ₜ[ℝ] (1 : ℂ))) = _
      dsimp only [ψ₆]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      dsimp only [f₁]; rw [CliffordAlgebra.even.lift_ι]
      dsimp only [LinearMap.mk₂_apply]
      rw [hφ_bilin]
      dsimp only [init5, snoc0, LinearMap.coe_mk, AddHom.coe_mk]
      have hinit : ∀ u : Fin 5 → ℝ,
          (fun i : Fin 5 ↦ Fin.snoc (α := fun _ ↦ ℝ) u (0 : ℝ) i.castSucc) = u :=
        fun u ↦ by ext i; simp [Fin.snoc]
      have hlast : ∀ u : Fin 5 → ℝ, Fin.snoc (α := fun _ ↦ ℝ) u (0 : ℝ) 5 = 0 := fun u ↦ by
        change Fin.snoc (α := fun _ ↦ ℝ) u (0 : ℝ) (Fin.last 5) = 0; simp [Fin.snoc]
      rw [hinit x, hinit y, hlast x, hlast y]; simp
    · apply AlgHom.ext; intro z
      have hφ_J : φ₆ J₆ = (1 : CliffordAlgebra.even Q₅) ⊗ₜ[ℝ] Complex.I := by
        dsimp only [J₆, dimSixEvenCliffordVolume]
        rw [map_smul, map_mul, map_mul, hφ_bilin, hφ_bilin, hφ_bilin]
        have h01 : ((CliffordAlgebra.even.ι Q₅).bilin (init5 (Pi.single 0 1))
              (init5 (Pi.single 1 1)) +
              (a₅ * (Pi.single 0 1 : Fin 6 → ℝ) 5 * (Pi.single 1 1 : Fin 6 → ℝ) 5) •
                (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
            (c₆ • ((Pi.single 1 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 0 1)) -
              (Pi.single 0 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 1 1)))) ⊗ₜ[ℝ] Complex.I =
            b5 0 1 ⊗ₜ[ℝ] (1 : ℂ) := by
          dsimp only [init5, LinearMap.coe_mk, AddHom.coe_mk]
          have hp0 : (fun i : Fin 5 ↦ (Pi.single 0 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) =
              Pi.single 0 1 := by ext i; fin_cases i <;> simp
          have hp1 : (fun i : Fin 5 ↦ (Pi.single 1 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) =
              Pi.single 1 1 := by ext i; fin_cases i <;> simp
          rw [hp0, hp1]; simp [b5]
        have h23 : ((CliffordAlgebra.even.ι Q₅).bilin (init5 (Pi.single 2 1))
              (init5 (Pi.single 3 1)) +
              (a₅ * (Pi.single 2 1 : Fin 6 → ℝ) 5 * (Pi.single 3 1 : Fin 6 → ℝ) 5) •
                (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
            (c₆ • ((Pi.single 3 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 2 1)) -
              (Pi.single 2 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 3 1)))) ⊗ₜ[ℝ] Complex.I =
            b5 2 3 ⊗ₜ[ℝ] (1 : ℂ) := by
          dsimp only [init5, LinearMap.coe_mk, AddHom.coe_mk]
          have hp2 : (fun i : Fin 5 ↦ (Pi.single 2 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) =
              Pi.single 2 1 := by ext i; fin_cases i <;> simp
          have hp3 : (fun i : Fin 5 ↦ (Pi.single 3 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) =
              Pi.single 3 1 := by ext i; fin_cases i <;> simp
          rw [hp2, hp3]; simp [b5]
        have h45 : ((CliffordAlgebra.even.ι Q₅).bilin (init5 (Pi.single 4 1))
              (init5 (Pi.single 5 1)) +
              (a₅ * (Pi.single 4 1 : Fin 6 → ℝ) 5 * (Pi.single 5 1 : Fin 6 → ℝ) 5) •
                (1 : CliffordAlgebra.even Q₅)) ⊗ₜ[ℝ] (1 : ℂ) +
            (c₆ • ((Pi.single 5 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 4 1)) -
              (Pi.single 4 1 : Fin 6 → ℝ) 5 • hodg5 (init5 (Pi.single 5 1)))) ⊗ₜ[ℝ] Complex.I =
            (c₆ • hodg5 (Pi.single 4 1)) ⊗ₜ[ℝ] Complex.I := by
          dsimp only [init5, LinearMap.coe_mk, AddHom.coe_mk]
          have hp4 : (fun i : Fin 5 ↦ (Pi.single 4 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) =
              Pi.single 4 1 := by ext i; fin_cases i <;> simp
          have hp5 : (fun i : Fin 5 ↦ (Pi.single 5 (1 : ℝ) : Fin 6 → ℝ) i.castSucc) = 0 := by
            ext i; fin_cases i <;> simp
          rw [hp4, hp5]; simp
        rw [h01, h23, h45, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, TensorProduct.smul_tmul']
        have hprod : s⁻¹ • (b5 0 1 * b5 2 3 * (c₆ • hodg5 (Pi.single 4 1))) =
            (1 : CliffordAlgebra.even Q₅) := by
          apply Subtype.ext
          have hcoe5 : ∀ (r : ℝ) (u : CliffordAlgebra.even Q₅), (r • u).val = r • u.val :=
            fun _ _ ↦ rfl
          rw [Algebra.mul_smul_comm, smul_smul, hcoe5, Subalgebra.coe_mul,
            Subalgebra.coe_mul, hhodg5_val]
          change (s⁻¹ * c₆) • ((e5 0 * e5 1) * (e5 2 * e5 3) * (e5 4 * w₅)) = 1
          have hmw : (e5 0 * e5 1) * (e5 2 * e5 3) * (e5 4 * w₅) = w₅ * w₅ := by
            dsimp only [w₅, dimFiveVol5, e5, Q₅]; simp only [mul_assoc]
          rw [hmw, hw5_sq, Algebra.algebraMap_eq_smul_one, smul_smul]
          have h1 : s⁻¹ * c₆ * Δ₅ = 1 := by
            dsimp only [c₆]; field_simp [hs_ne, hΔ₅_ne]
          rw [h1, one_smul]
        rw [hprod]
      change φ₆ (ψ₆ ((1 : CliffordAlgebra.even Q₅) ⊗ₜ[ℝ] z)) = (1 : CliffordAlgebra.even Q₅) ⊗ₜ[ℝ] z
      have hψz : ψ₆ ((1 : CliffordAlgebra.even Q₅) ⊗ₜ[ℝ] z) =
          z.re • (1 : CliffordAlgebra.even Q₆) + z.im • J₆ := by
        dsimp only [ψ₆]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
      rw [hψz, map_add, map_smul, map_smul, map_one, hφ_J, Algebra.TensorProduct.one_def,
        ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
      congr 1; apply Complex.ext <;> simp
  have hψφ : ψ₆.comp φ₆ = AlgHom.id ℝ (CliffordAlgebra.even Q₆) := by
    apply CliffordAlgebra.even.algHom_ext Q₆
    apply CliffordAlgebra.EvenHom.ext; apply LinearMap.ext₂; intro x y
    change ψ₆ (φ₆ ((CliffordAlgebra.even.ι Q₆).bilin x y)) = (CliffordAlgebra.even.ι Q₆).bilin x y
    rw [hφ_bilin]
    dsimp only [ψ₆]
    rw [map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      map_add, map_smul, map_one, map_smul, map_sub, map_smul, map_smul]
    have hf1_bilin : ∀ u v : Fin 5 → ℝ,
        f₁ ((CliffordAlgebra.even.ι Q₅).bilin u v) =
          (CliffordAlgebra.even.ι Q₆).bilin (snoc0 u) (snoc0 v) := fun u v ↦ by
      dsimp only [f₁]; rw [CliffordAlgebra.even.lift_ι]; rfl
    have hf2_I : f₂ Complex.I = J₆ := by simp [f₂]
    have hf1_hodg : ∀ u : Fin 5 → ℝ,
        c₆ • (f₁ (hodg5 u) * J₆) =
          (CliffordAlgebra.even.ι Q₆).bilin (snoc0 u) (Pi.single 5 1) := by
      let emb56 : CliffordAlgebra Q₅ →ₐ[ℝ] CliffordAlgebra Q₆ :=
        CliffordAlgebra.lift Q₅ ⟨(CliffordAlgebra.ι Q₆).comp snoc0, fun u ↦ by
          simp only [LinearMap.comp_apply, CliffordAlgebra.ι_sq_scalar, hQ_snoc]⟩
      have hemb_even : ∀ z : CliffordAlgebra.even Q₅, (f₁ z).val = emb56 z.val := by
        have hcomp : (CliffordAlgebra.even Q₆).val.comp f₁ =
            emb56.comp (CliffordAlgebra.even Q₅).val := by
          apply CliffordAlgebra.even.algHom_ext Q₅
          apply CliffordAlgebra.EvenHom.ext; apply LinearMap.ext₂; intro u v
          change (f₁ ((CliffordAlgebra.even.ι Q₅).bilin u v)).val =
            emb56 (CliffordAlgebra.ι Q₅ u * CliffordAlgebra.ι Q₅ v)
          rw [hf1_bilin, map_mul]
          change CliffordAlgebra.ι Q₆ (snoc0 u) * CliffordAlgebra.ι Q₆ (snoc0 v) = _
          dsimp only [emb56]
          rw [CliffordAlgebra.lift_ι_apply, CliffordAlgebra.lift_ι_apply]; rfl
        exact fun z ↦ AlgHom.congr_fun hcomp z
      have hemb_ι : ∀ v : Fin 5 → ℝ, emb56 (CliffordAlgebra.ι Q₅ v) =
          CliffordAlgebra.ι Q₆ (snoc0 v) := fun v ↦ by
        dsimp only [emb56]; rw [CliffordAlgebra.lift_ι_apply]; rfl
      have hsnoc_single : ∀ j : Fin 5, snoc0 (Pi.single j 1) = Pi.single j.castSucc 1 := fun j ↦ by
        ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · change Fin.snoc (α := fun _ ↦ ℝ) (Pi.single j 1) 0 (Fin.last 5) =
            (Pi.single j.castSucc (1 : ℝ) : Fin 6 → ℝ) (Fin.last 5)
          rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm]
          simp [Fin.snoc]
        · change Fin.snoc (α := fun _ ↦ ℝ) (Pi.single j 1) 0 k.castSucc =
            (Pi.single j.castSucc (1 : ℝ) : Fin 6 → ℝ) k.castSucc
          simp [Fin.snoc, Pi.single_apply]
      have hemb_w5 : emb56 w₅ =
          CliffordAlgebra.ι Q₆ (Pi.single 0 1) * CliffordAlgebra.ι Q₆ (Pi.single 1 1) *
          CliffordAlgebra.ι Q₆ (Pi.single 2 1) * CliffordAlgebra.ι Q₆ (Pi.single 3 1) *
          CliffordAlgebra.ι Q₆ (Pi.single 4 1) := by
        dsimp only [w₅, dimFiveVol5]
        simp only [map_mul]
        change emb56 (CliffordAlgebra.ι Q₅ (Pi.single 0 1)) *
            emb56 (CliffordAlgebra.ι Q₅ (Pi.single 1 1)) *
            emb56 (CliffordAlgebra.ι Q₅ (Pi.single 2 1)) *
            emb56 (CliffordAlgebra.ι Q₅ (Pi.single 3 1)) *
            emb56 (CliffordAlgebra.ι Q₅ (Pi.single 4 1)) = _
        rw [hemb_ι, hemb_ι, hemb_ι, hemb_ι, hemb_ι, hsnoc_single 0, hsnoc_single 1,
          hsnoc_single 2, hsnoc_single 3, hsnoc_single 4]
        rfl
      intro u
      apply Subtype.ext
      have hcoe6 : ∀ (r : ℝ) (z : CliffordAlgebra.even Q₆), (r • z).val = r • z.val :=
        fun _ _ ↦ rfl
      rw [hcoe6, Subalgebra.coe_mul, hemb_even, hhodg5_val, map_mul]
      dsimp only [J₆, dimSixEvenCliffordVolume]
      rw [hcoe6, Algebra.mul_smul_comm, smul_smul]
      change (c₆ * s⁻¹) • ((emb56 (CliffordAlgebra.ι Q₅ u) * emb56 w₅) *
          ((CliffordAlgebra.ι Q₆ (Pi.single 0 1) * CliffordAlgebra.ι Q₆ (Pi.single 1 1)) *
           (CliffordAlgebra.ι Q₆ (Pi.single 2 1) * CliffordAlgebra.ι Q₆ (Pi.single 3 1)) *
           (CliffordAlgebra.ι Q₆ (Pi.single 4 1) * CliffordAlgebra.ι Q₆ (Pi.single 5 1)))) =
        CliffordAlgebra.ι Q₆ (snoc0 u) * CliffordAlgebra.ι Q₆ (Pi.single 5 1)
      have hfactor : (CliffordAlgebra.ι Q₆ (Pi.single 0 1) * CliffordAlgebra.ι Q₆ (Pi.single 1 1)) *
           (CliffordAlgebra.ι Q₆ (Pi.single 2 1) * CliffordAlgebra.ι Q₆ (Pi.single 3 1)) *
           (CliffordAlgebra.ι Q₆ (Pi.single 4 1) * CliffordAlgebra.ι Q₆ (Pi.single 5 1)) =
          emb56 w₅ * CliffordAlgebra.ι Q₆ (Pi.single 5 1) := by
        rw [hemb_w5]; simp only [mul_assoc]
      have hemb_u : emb56 (CliffordAlgebra.ι Q₅ u) = CliffordAlgebra.ι Q₆ (snoc0 u) := by
        dsimp only [emb56]; rw [CliffordAlgebra.lift_ι_apply]; rfl
      rw [hfactor, hemb_u, ← mul_assoc, mul_assoc (CliffordAlgebra.ι Q₆ (snoc0 u)),
        ← map_mul emb56, hw5_sq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, smul_smul]
      have h1 : c₆ * s⁻¹ * Δ₅ = 1 := by dsimp only [c₆]; field_simp [hs_ne, hΔ₅_ne]
      rw [h1, one_smul]
    rw [hf1_bilin, hf2_I, Algebra.smul_mul_assoc, sub_mul, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, smul_sub, ← smul_comm (y 5) c₆, ← smul_comm (x 5) c₆,
      hf1_hodg (init5 x), hf1_hodg (init5 y)]
    have hdec : ∀ w : Fin 6 → ℝ, w = snoc0 (init5 w) + w 5 • Pi.single 5 1 := fun w ↦ by
      ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · change w (Fin.last 5) = Fin.snoc (α := fun _ ↦ ℝ) (init5 w) 0 (Fin.last 5) +
          w 5 * (Pi.single 5 (1 : ℝ) : Fin 6 → ℝ) (Fin.last 5)
        simp [Fin.snoc, Fin.last]
      · change w k.castSucc = Fin.snoc (α := fun _ ↦ ℝ) (init5 w) 0 k.castSucc +
          w 5 * (Pi.single 5 (1 : ℝ) : Fin 6 → ℝ) k.castSucc
        have hne : k.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last k
        simp [Fin.snoc, init5, Pi.single_eq_of_ne hne]
    have hanti5u : ∀ u : Fin 5 → ℝ,
        (CliffordAlgebra.even.ι Q₆).bilin (Pi.single 5 1) (snoc0 u) =
        -((CliffordAlgebra.even.ι Q₆).bilin (snoc0 u) (Pi.single 5 1)) := fun u ↦ by
      apply Subtype.ext
      change CliffordAlgebra.ι Q₆ (Pi.single 5 1) * CliffordAlgebra.ι Q₆ (snoc0 u) =
        -(CliffordAlgebra.ι Q₆ (snoc0 u) * CliffordAlgebra.ι Q₆ (Pi.single 5 1))
      have hpol : QuadraticMap.polar Q₆ (Pi.single 5 1) (snoc0 u) = 0 := by
        rw [QuadraticMap.polar]; dsimp only [Q₆]
        rw [diagQuadForm6_apply, diagQuadForm6_apply, diagQuadForm6_apply]
        simp [snoc0, Fin.snoc]
      have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Pi.single 5 (1 : ℝ)) (snoc0 u) (Q := Q₆)
      rw [hpol, map_zero] at hsum; exact eq_neg_of_add_eq_zero_left hsum
    have h55 : (CliffordAlgebra.even.ι Q₆).bilin (Pi.single 5 1) (Pi.single 5 1) =
        a₅ • (1 : CliffordAlgebra.even Q₆) := by
      rw [(CliffordAlgebra.even.ι Q₆).contract, Algebra.algebraMap_eq_smul_one]
      congr 1; simp [Q₆]
    conv_rhs => rw [hdec x, hdec y]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hanti5u, h55]
    module
  let eTensor : CliffordAlgebra.even Q₆ ≃ₐ[ℝ] (CliffordAlgebra.even Q₅ ⊗[ℝ] ℂ) :=
    AlgEquiv.ofAlgHom φ₆ ψ₆ hφψ hψφ
  obtain ⟨e5M4⟩ :=
    (dimFive_biquaternion_signature_23_mat4_and_05_mat2Quat a₀ a₁ a₂ a₃ a₄).1 ⟨h0, h1, h2, h3, h4⟩
  let eMat4C : CliffordAlgebra.even Q₆ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    (eTensor.trans (Algebra.TensorProduct.congr e5M4 AlgEquiv.refl)).trans
      mat4RealTensorComplexEquiv
  have hfin32 : Module.finrank ℝ (CliffordAlgebra.even Q₆) = 32 := by
    rw [eMat4C.toLinearEquiv.finrank_eq]
    have h1 : Module.finrank ℝ (Matrix (Fin 4) (Fin 4) ℂ) =
        Module.finrank ℝ ℂ * Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
      (Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin 4) (Fin 4) ℂ)).symm
    rw [h1, Complex.finrank_real_complex, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self]
  exact ⟨⟨eTensor⟩, ⟨eMat4C⟩, hfin32, hJ_sq, hJ_cent⟩

/-- **PHASE 56A MASTER SYNTHESIS (`weilSixfold_phase56_eighteenth_nogo_and_spin24_master_synthesis`)**:
1. Full kernel `su22HorH11Subspace 1` of the 4 Weil KS derivatives on `H^{1,1}(B₀, ℝ)` (`36D`)
   (`dim = 5`, `rank = 31/36`),
2. 18th Universal NO-GO: Every `%100 SU(2,2)` discrete semi-homogeneous sum (`∀ k r F`) that detects Weil
   necessarily produces `ω_t ≠ 0 ∈ ker(σ_full)` (`¬ Function.Injective`),
3. Concrete `18`-block `WIT-3` (`dim ker ≥ 2`) versus non-commutative `M_54A_int` (`64/64`
   nonzero `[M, D_t M] ≠ 0`),
4. `Spin(2, 4) ≅ SU(2, 2)` 6D Clifford–Weil unification: on signature `(2, 4)`,
   `Cl⁺_ℝ(2, 4) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ` (`dim_ℝ = 32`, `J₆² = -1` central)! -/
theorem weilSixfold_phase56_eighteenth_nogo_and_spin24_master_synthesis :
    (Module.finrank ℚ realH11SubspaceB = 36 ∧ Module.finrank ℚ (su22HorH11Subspace 1) = 5) ∧
    (¬ Function.Injective rot18DiagSemiregMap) ∧
    (∀ (t : Fin 4) (i j : Fin 4),
      let D : Fin 4 → Fin 4 → CForm12Z :=
        fun u v ↦ symKSDeriv2C12 (weilKSPairs t).1 (weilKSPairs t).2 (m54A_12 u v)
      evalBC (matCommC12 m54A_12 D i j) ≠ (0, 0)) ∧
    (∀ a₀ a₁ a₂ a₃ a₄ a₅ : ℝ, 0 < a₀ → 0 < a₁ → a₂ < 0 → a₃ < 0 → a₄ < 0 → a₅ < 0 →
      Nonempty (CliffordAlgebra.even (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅) ≃ₐ[ℝ]
        Matrix (Fin 4) (Fin 4) ℂ) ∧
      Module.finrank ℝ (CliffordAlgebra.even (diagQuadForm6 a₀ a₁ a₂ a₃ a₄ a₅)) = 32) := by
  refine ⟨⟨weilSixfold_realH11_weilKS_kernel_eq_su22Hor.2.1,
      weilSixfold_realH11_weilKS_kernel_eq_su22Hor.2.2.2.1⟩,
    weilSixfold_wit3_18block_weilKS_hits_ker_dim_ge_two.2.2.2,
    weilSixfold_nonabelian_m54a_breaks_diagonal_commutator_wall.2,
    fun a₀ a₁ a₂ a₃ a₄ a₅ h0 h1 h2 h3 h4 h5 ↦ ?_⟩
  have h6 := dimSix_signature_24_evenClifford_equiv_mat4_complex a₀ a₁ a₂ a₃ a₄ a₅
    h0 h1 h2 h3 h4 h5
  exact ⟨h6.2.1, h6.2.2.1⟩

end Spin24SixDimCliffordBridge

end HodgeConjecture.Research
