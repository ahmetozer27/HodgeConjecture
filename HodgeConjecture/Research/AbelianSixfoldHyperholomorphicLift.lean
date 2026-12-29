/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AbelianFourfoldSemiregularityWall

/-!
# Phase 50A: Weil 4D/6D Quaternionic–Lorentzian Lift, 12D `K`-Charge-0 & `r=2` `χ>0` Walls

This independent research module proves from first principles—**without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`)—both two new exact NO-GO walls and the first `100%` `SU(2,2)`-invariant
rank-3 curvature lift with negative Euler characteristic (`χ = -1036/5 < 0`) in the 6-fold Weil window `r ∈ {3, 4, 5}`
narrowed down by Phase 49A:

1. **Section 1 — 12-Dimensional `K`-Charge-0 Blindness Wall**:
   - `kChargeZeroH11Subspace`: `H^{1,1}(A_t)^K ⊕ H^{1,1}(E²)` (8D + 4D = **12 dimensions**, strictly contains
     the 5D `su22HorH11Subspace` of Phase 49A!).
   - `kChargeZero_h11_strictly_larger_than_su22Hor`: strict enlargement of the 5D horizontal space.
   - `kChargeZero_curvature_blind_to_weil`: via the `ℚ`-derivation `D_K` (`D_K(g_a) = i·g_a`, `D_K|_{E²} = 0`)
     and the commutator identity `intB (D_K y) = 0`, for **EVERY** rank-`r` curvature `Δ` with entries in
     the 12D `K`-charge-0 space, the `intB` pairing of all traces `tr(Δ^k)` with `weilFormB.1, weilFormB.2`
     is **0** and no nonzero Weil class can be reached upon `E²`-contraction!

2. **Section 2 — Universal Rank-2 Abelian 4-Fold Bogomolov–Mukai Positivity Wall**:
   - `abelianFourfold_sl2_ch4_eq_twelfth_ch2_sq`: `ch₄ = (1/12) ch₂²` for every `Δ ∈ sl₂(EvenCohA)`.
   - `abelianFourfold_sl2_euler_positivity_wall`: for `ch₂ = a·Ω_A² + b·w_re + c·w_im` (`(a,b,c) ≠ 0`),
     `χ(Δ) = 4·intA(ch₄) + intA(ch₂²) = (4/3)(24a² + 8b² + 8c²) > 0` — no rank-2 traceless
     curvature on an Abelian 4-fold can achieve `χ ≤ 0`!

3. **Section 3 — Fully `SU(2,2)`-Invariant Quaternionic `su(2)` Curvature Family (`weilReA`/`weilImA`)**:
   - `weilFourfold_hyperholomorphic_real_weilRe_exact`: for `X₁, Y₁, Z₁ ∈ H^{1,1}(A₀, ℚ)`,
     `X₁² + Y₁² + Z₁² = -Ω_A² - 2·weilReA` (zero leakage!), `S₁² = (7/3) Ω_A⁴`, `intA(S₁²) = 56`.
   - `weilFourfold_hyperholomorphic_real_weilIm_exact`: for `X₂, Y₂, Z₂ ∈ H^{1,1}(A₀, ℚ)`,
     `X₂² + Y₂² + Z₂² = -Ω_A² - 2·weilImA` (zero leakage!), `S₂² = (7/3) Ω_A⁴`, `intA(S₂²) = 56`.
   - `weilFourfold_hyperholomorphic_spans_full_weilSpace`: the two families span the entire 2D Weil space!

4. **Section 4 — Rank-3 6-Fold Lift `Ω₃` with Lorentzian `(1, 3)` Signature & Negative `χ = -1036/5`**:
   - `e2_lorentzian_orthogonal_triple`: on `H^{1,1}(E²)`, `e₁² = e₂² = e₃² = -2·vol_E`,
     `e_j·e_k = 0`, `ω_E² = 2·vol_E`, `ω_E·e_j = 0`.
   - `weilSixfold_rank3_lorentzian_lift_exact_traces` &
     `weilSixfold_rank3_lorentzian_lift_su22_invariant_and_neg_euler`:
     For the rank-3 Hermitian traceless `Ω₃` (in the `r ∈ {3,4,5}` window!), `tr(Ω₃¹..Ω₃⁶)` are completely real,
     `100%` `SU(2,2)`-invariant (`su22FullHorizontalAlgebra 1`), `ch₂, ch₃, ch₄` have nonzero Weil
     projections, and **`χ(Ω₃) = -1036/5 < 0`** (integer `-3237500 < 0` at scale `5•Ω₃`)!

5. **Section 5 — Split-Curvature `EE`-Saturation Semiregularity Wall & Synthesis**:
   - `splitCurvature_ee_sector_kills_E_part` & `splitCurvature_blockDiag_forces_semireg_kernel`:
     For any `Ω₃` with no mixed `(A_t, E²)` terms and carrying a `2+1` block `Ω_A`, a kernel
     `dim ker σ ≥ 4` in the `EE`-sector is forced.
   - `abelianSixfold_hyperholomorphic_master_synthesis`: Phase 50A master synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === SECTION 1: 12-Dimensional K-Charge-0 Blindness Wall (D_K Derivation & Commutator Trace) ===

section KChargeZeroBlindnessWall

/-- Fundamental class integral `∫_{A_t} : H•(A_t, ℚ) →ₗ[ℚ] ℚ` on `A_t`. -/
def intA : CohA →ₗ[ℚ] ℚ where
  toFun α := extCoord 8 α Finset.univ
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The 4 basic `(1,1)`-pairs on `A_t`: `wA50 k = e_{2k} ∧ e_{2k+1}`. -/
def wA50 (k : Fin 4) : CohA := eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩

private lemma wA50_sq_zero (k : Fin 4) : wA50 k * wA50 k = 0 := by
  dsimp only [wA50]
  have hsw := ι_anticomm (Pi.single ⟨2 * k.val + 1, by omega⟩ (1 : ℚ) : Fin 8 → ℚ)
    (Pi.single ⟨2 * k.val, by omega⟩ (1 : ℚ))
  have hsq : eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val, by omega⟩ = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  change eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩ =
    -(eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩) at hsw
  calc eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩ *
        (eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩)
      = eA ⟨2 * k.val, by omega⟩ *
          (eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩) *
          eA ⟨2 * k.val + 1, by omega⟩ := by simp only [mul_assoc]
    _ = -((eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val, by omega⟩) *
          (eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩)) := by
          rw [hsw]; noncomm_ring
    _ = 0 := by rw [hsq, zero_mul, neg_zero]

private lemma wA50_comm (i j : Fin 4) : wA50 i * wA50 j = wA50 j * wA50 i :=
  evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨_, _, rfl⟩) _

private lemma kahlerA_eq_wA50 (δ : ℚ) :
    kahlerA δ = wA50 0 + wA50 1 + wA50 2 + δ⁻¹ • wA50 3 := rfl

private lemma extRep_eA_single (k : Fin 8) : extRep 8 (eA k) = extMulOp 8 k := by
  dsimp only [extRep, eA]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma extRep_eB_single (k : Fin 12) : extRep 12 (eB k) = extMulOp 12 k := by
  dsimp only [extRep, eB]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma intA_volA : intA (wA50 0 * wA50 1 * wA50 2 * wA50 3) = 1 := by
  let tail : ℕ → Finset (Fin 8) := fun k ↦ Finset.univ.filter (fun i : Fin 8 ↦ k ≤ i.val)
  have hstep : ∀ (k : Fin 8) (F : Finset (Fin 8) → ℚ),
      extMulOp 8 k F (tail k.val) = F (tail (k.val + 1)) := fun k F ↦ by
    dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hmem : k ∈ tail k.val := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    have hflt : (tail k.val).filter (· < k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx; simp only [tail, Finset.mem_filter] at hx; exact not_lt.mpr hx.2
    have herase : (tail k.val).erase k = tail (k.val + 1) := by
      ext x; simp only [tail, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩; have : x.val ≠ k.val := fun h ↦ hne (Fin.ext h); omega
      · intro hge; exact ⟨fun h ↦ by subst h; omega, by omega⟩
    simp only [hmem, ↓reduceIte, hflt, Finset.card_empty, pow_zero, one_mul, herase]
  have hstep' : ∀ (n : ℕ) (hn : n < 8) (F : Finset (Fin 8) → ℚ),
      extMulOp 8 ⟨n, hn⟩ F (tail n) = F (tail (n + 1)) := fun n hn F ↦ hstep ⟨n, hn⟩ F
  have ht0 : tail 0 = Finset.univ := by ext x; simp [tail]
  have ht8 : tail 8 = ∅ := by
    ext x; simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; exact not_le.mpr x.isLt
  change extRep 8 (wA50 0 * wA50 1 * wA50 2 * wA50 3) (fun s ↦ if s = ∅ then 1 else 0)
    Finset.univ = 1
  dsimp only [wA50]
  simp only [map_mul, extRep_eA_single]
  change extMulOp 8 ⟨0, by decide⟩ (extMulOp 8 ⟨1, by decide⟩ (extMulOp 8 ⟨2, by decide⟩
    (extMulOp 8 ⟨3, by decide⟩ (extMulOp 8 ⟨4, by decide⟩ (extMulOp 8 ⟨5, by decide⟩
    (extMulOp 8 ⟨6, by decide⟩ (extMulOp 8 ⟨7, by decide⟩
      (fun s ↦ if s = ∅ then 1 else 0)))))))) Finset.univ = 1
  rw [← ht0, hstep' 0 (by decide), hstep' 1 (by decide), hstep' 2 (by decide),
    hstep' 3 (by decide), hstep' 4 (by decide), hstep' 5 (by decide), hstep' 6 (by decide),
    hstep' 7 (by decide), ht8]
  simp

private lemma intA_kahlerA1_pow_four : intA ((kahlerA 1) ^ 4) = 24 := by
  have hK4 : (kahlerA 1) ^ 4 = (24 : ℚ) • (wA50 0 * wA50 1 * wA50 2 * wA50 3) := by
    let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
    let x : Fin 4 → evenSubalgebra 8 := fun k ↦ ⟨wA50 k, Algebra.subset_adjoin ⟨_, _, rfl⟩⟩
    have hx2 : ∀ k : Fin 4, x k ^ 2 = 0 := fun k ↦ Subtype.ext (by rw [sq]; exact wA50_sq_zero k)
    have hev : (x 0 + x 1 + x 2 + x 3) ^ 4 = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by
      have hsq : (x 0 + x 1 + x 2 + x 3) ^ 2 =
          2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) := by
        linear_combination hx2 0 + hx2 1 + hx2 2 + hx2 3
      calc (x 0 + x 1 + x 2 + x 3) ^ 4
          = ((x 0 + x 1 + x 2 + x 3) ^ 2) ^ 2 := by ring
        _ = (2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
              x 1 * x 2 + x 1 * x 3 + x 2 * x 3)) ^ 2 := by rw [hsq]
        _ = 24 * (x 0 * x 1 * x 2 * x 3) := by
            linear_combination
              4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 1 * x 2 + 2 * x 1 * x 3 +
                2 * x 2 * x 3) * hx2 0 +
              4 * (x 2 ^ 2 + x 3 ^ 2 + 2 * x 2 * x 3 + 2 * x 0 * x 2 + 2 * x 0 * x 3) * hx2 1 +
              4 * (x 3 ^ 2 + 2 * x 0 * x 3 + 2 * x 1 * x 3 + 2 * x 0 * x 1) * hx2 2 +
              4 * (2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2) * hx2 3
        _ = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by rw [Algebra.smul_def, map_ofNat]
    have hv := congrArg Subtype.val hev
    rw [kahlerA_eq_wA50 1, inv_one, one_smul]; exact hv
  rw [hK4, map_smul, intA_volA, smul_eq_mul, mul_one]

/-- The 4 `K`-charge-0 cross `(1,1)`-forms on the special fiber `A_t`: `Re/Im(g₀∧ḡ₁)` and `Re/Im(g₃∧ḡ₄)`. -/
def kChargeZeroA_eRe : CohA := (cmulA (eA 0, eA 1) (eA 2, -eA 3)).1
def kChargeZeroA_eIm : CohA := (cmulA (eA 0, eA 1) (eA 2, -eA 3)).2
def kChargeZeroA_fRe : CohA := (cmulA (eA 4, -eA 5) (eA 6, eA 7)).1
def kChargeZeroA_fIm : CohA := (cmulA (eA 4, -eA 5) (eA 6, eA 7)).2

lemma pullA_kChargeZero_mem_even :
    pullA kChargeZeroA_eRe ∈ evenSubalgebra 12 ∧
    pullA kChargeZeroA_eIm ∈ evenSubalgebra 12 ∧
    pullA kChargeZeroA_fRe ∈ evenSubalgebra 12 ∧
    pullA kChargeZeroA_fIm ∈ evenSubalgebra 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [kChargeZeroA_eRe, cmulA]; simp only [mul_neg, sub_neg_eq_add, map_add]
    exact add_mem (pullA_eA_mul_mem_even 0 2) (pullA_eA_mul_mem_even 1 3)
  · dsimp only [kChargeZeroA_eIm, cmulA]; simp only [mul_neg, map_add, map_neg]
    exact add_mem (neg_mem (pullA_eA_mul_mem_even 0 3)) (pullA_eA_mul_mem_even 1 2)
  · dsimp only [kChargeZeroA_fRe, cmulA]; simp only [neg_mul, sub_neg_eq_add, map_add]
    exact add_mem (pullA_eA_mul_mem_even 4 6) (pullA_eA_mul_mem_even 5 7)
  · dsimp only [kChargeZeroA_fIm, cmulA]; simp only [neg_mul, map_add, map_neg]
    exact add_mem (pullA_eA_mul_mem_even 4 7) (neg_mem (pullA_eA_mul_mem_even 5 6))

/-- **THE 12-DIMENSIONAL `K`-CHARGE-0 `(1,1)`-SUBSPACE ON `B_t = A_t × E²`
(`kChargeZeroH11Subspace`)**:
`H^{1,1}(A_t)^K ⊕ H^{1,1}(E²)` (8D `A_t`-generators + 4D `E²`-generators = 12 generators),
strictly containing the 5-dimensional `su22HorH11Subspace` of Phase 49A. -/
def kChargeZeroH11Subspace : Submodule ℚ EvenCohB :=
  Submodule.span ℚ
    { (⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ : EvenCohB),
      ⟨pullA (wA50 1), pullA_eA_mul_mem_even 2 3⟩,
      ⟨pullA (wA50 2), pullA_eA_mul_mem_even 4 5⟩,
      ⟨pullA (wA50 3), pullA_eA_mul_mem_even 6 7⟩,
      ⟨pullA kChargeZeroA_eRe, pullA_kChargeZero_mem_even.1⟩,
      ⟨pullA kChargeZeroA_eIm, pullA_kChargeZero_mem_even.2.1⟩,
      ⟨pullA kChargeZeroA_fRe, pullA_kChargeZero_mem_even.2.2.1⟩,
      ⟨pullA kChargeZeroA_fIm, pullA_kChargeZero_mem_even.2.2.2⟩,
      ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩,
      ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩,
      ⟨pullE reG25E, pullE_reG25E_mem_even⟩,
      ⟨pullE imG25E, pullE_imG25E_mem_even⟩ }

/-- Subalgebra generated in `EvenCohB` by the 12-dimensional `K`-charge-0 subspace. -/
def kChargeZeroH11Algebra : Subalgebra ℚ EvenCohB :=
  Algebra.adjoin ℚ (kChargeZeroH11Subspace : Set EvenCohB)

/-- **`K`-CHARGE-0 `U(1)_K` DERIVATION (`kChargeDerivLinB` & `kChargeDerivB`)**:
Linear map acting as multiplication by `+i` on `g₀, g₁, g₃, g₄` (`e₀ ↦ -e₁, e₁ ↦ e₀`, `e₂ ↦ -e₃, e₃ ↦ e₂`,
`e₄ ↦ e₅, e₅ ↦ -e₄`, `e₆ ↦ e₇, e₇ ↦ -e₆`) and as `0` on `E²` (`8..11`). -/
def kChargeDerivLinB : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v := ![v 1, -v 0, v 3, -v 2, -v 5, v 4, -v 7, v 6, 0, 0, 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp

def kChargeDerivLiftMapB : (Fin 12 → ℚ) →ₗ[ℚ] TrivSqZeroExt CohB CohB where
  toFun v := TrivSqZeroExt.inl (ExteriorAlgebra.ι ℚ v) +
    TrivSqZeroExt.inr (ExteriorAlgebra.ι ℚ (kChargeDerivLinB v))
  map_add' x y := by simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; abel
  map_smul' c x := by
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]

lemma kChargeDerivLiftMapB_sq (v : Fin 12 → ℚ) :
    kChargeDerivLiftMapB v * kChargeDerivLiftMapB v = 0 := by
  apply TrivSqZeroExt.ext
  · simp [kChargeDerivLiftMapB, TrivSqZeroExt.fst_mul]
  · simp only [kChargeDerivLiftMapB, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, add_zero, zero_add]
    exact ExteriorAlgebra.ι_add_mul_swap v (kChargeDerivLinB v)

def kChargeDerivAlgB : CohB →ₐ[ℚ] TrivSqZeroExt CohB CohB :=
  ExteriorAlgebra.lift ℚ ⟨kChargeDerivLiftMapB, kChargeDerivLiftMapB_sq⟩

/-- Infinitesimal `U(1)_K` derivation `D_K : CohB →ₗ[ℚ] CohB` on `CohB`
(`D_K(x * y) = D_K x * y + x * D_K y`). -/
def kChargeDerivB : CohB →ₗ[ℚ] CohB where
  toFun x := TrivSqZeroExt.snd (kChargeDerivAlgB x)
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' c x := by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl

private lemma kChargeDerivB_mul (x y : CohB) :
    kChargeDerivB (x * y) = kChargeDerivB x * y + x * kChargeDerivB y := by
  have hfst : ∀ z : CohB, TrivSqZeroExt.fst (kChargeDerivAlgB z) = z := by
    have hcomp : (TrivSqZeroExt.fstHom ℚ CohB CohB).comp kChargeDerivAlgB = AlgHom.id ℚ CohB := by
      apply ExteriorAlgebra.hom_ext; ext v; simp [kChargeDerivAlgB, kChargeDerivLiftMapB]
    intro z; exact AlgHom.congr_fun hcomp z
  change TrivSqZeroExt.snd (kChargeDerivAlgB (x * y)) = _
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y]
  change x * kChargeDerivB y + kChargeDerivB x * y = _
  rw [add_comm]

private lemma kChargeDerivB_one : kChargeDerivB 1 = 0 := by
  change TrivSqZeroExt.snd (kChargeDerivAlgB 1) = 0
  rw [map_one]; rfl

private lemma kChargeDerivB_eB (k : Fin 12) :
    kChargeDerivB (eB k) = ExteriorAlgebra.ι ℚ (kChargeDerivLinB (Pi.single k 1)) := by
  change TrivSqZeroExt.snd (kChargeDerivAlgB (ExteriorAlgebra.ι ℚ (Pi.single k 1))) = _
  dsimp only [kChargeDerivAlgB]; rw [ExteriorAlgebra.lift_ι_apply]
  simp [kChargeDerivLiftMapB]

private lemma kChargeDerivB_eB_explicit :
    kChargeDerivB (eB 0) = -eB 1 ∧ kChargeDerivB (eB 1) = eB 0 ∧
    kChargeDerivB (eB 2) = -eB 3 ∧ kChargeDerivB (eB 3) = eB 2 ∧
    kChargeDerivB (eB 4) = eB 5 ∧ kChargeDerivB (eB 5) = -eB 4 ∧
    kChargeDerivB (eB 6) = eB 7 ∧ kChargeDerivB (eB 7) = -eB 6 ∧
    (∀ r : Fin 4, kChargeDerivB (eB (Fin.natAdd 8 r)) = 0) := by
  have hvec : ∀ (k : Fin 12) (v : Fin 12 → ℚ),
      kChargeDerivLinB (Pi.single k 1) = v → kChargeDerivB (eB k) = ExteriorAlgebra.ι ℚ v := by
    intro k v hv; rw [kChargeDerivB_eB, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvec 0 (-Pi.single 1 1) (by funext i; fin_cases i <;> decide), map_neg]; rfl
  · rw [hvec 1 (Pi.single 0 1) (by funext i; fin_cases i <;> decide)]; rfl
  · rw [hvec 2 (-Pi.single 3 1) (by funext i; fin_cases i <;> decide), map_neg]; rfl
  · rw [hvec 3 (Pi.single 2 1) (by funext i; fin_cases i <;> decide)]; rfl
  · rw [hvec 4 (Pi.single 5 1) (by funext i; fin_cases i <;> decide)]; rfl
  · rw [hvec 5 (-Pi.single 4 1) (by funext i; fin_cases i <;> decide), map_neg]; rfl
  · rw [hvec 6 (Pi.single 7 1) (by funext i; fin_cases i <;> decide)]; rfl
  · rw [hvec 7 (-Pi.single 6 1) (by funext i; fin_cases i <;> decide), map_neg]; rfl
  · intro r
    rw [hvec (Fin.natAdd 8 r) 0 (by fin_cases r <;> funext i <;> fin_cases i <;> decide), map_zero]

private lemma kChargeDerivB_pullE (β : CohE) : kChargeDerivB (pullE β) = 0 := by
  induction β using ExteriorAlgebra.induction with
  | algebraMap q =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, kChargeDerivB_one, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy => rw [map_mul, kChargeDerivB_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | ι v =>
    have hv : v = ∑ r : Fin 4, v r • Pi.single r (1 : ℚ) := by funext j; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    change v r • kChargeDerivB (pullE (eE r)) = 0
    rw [pullE_eE, kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.2 r, smul_zero]

/-- Coordinate operator on an adjacent pair `(a, b)` (`b = a + 1`) generating the `extMulOp` commutator `[T_{a,b}, M_a] = M_b`,
`[T_{a,b}, M_b] = -M_a`. -/
private def adjSwapOp (a b : Fin 12) : Module.End ℚ (Finset (Fin 12) → ℚ) where
  toFun F s :=
    if a ∈ s ∧ b ∉ s then -F (insert b (s.erase a))
    else if b ∈ s ∧ a ∉ s then F (insert a (s.erase b))
    else 0
  map_add' F G := by
    funext s
    change (if a ∈ s ∧ b ∉ s then -(F (insert b (s.erase a)) + G (insert b (s.erase a)))
      else if b ∈ s ∧ a ∉ s then F (insert a (s.erase b)) + G (insert a (s.erase b)) else 0) =
      (if a ∈ s ∧ b ∉ s then -F (insert b (s.erase a))
        else if b ∈ s ∧ a ∉ s then F (insert a (s.erase b)) else 0) +
      (if a ∈ s ∧ b ∉ s then -G (insert b (s.erase a))
        else if b ∈ s ∧ a ∉ s then G (insert a (s.erase b)) else 0)
    split_ifs <;> ring
  map_smul' c F := by
    funext s
    change (if a ∈ s ∧ b ∉ s then -(c * F (insert b (s.erase a)))
      else if b ∈ s ∧ a ∉ s then c * F (insert a (s.erase b)) else 0) =
      c * (if a ∈ s ∧ b ∉ s then -F (insert b (s.erase a))
        else if b ∈ s ∧ a ∉ s then F (insert a (s.erase b)) else 0)
    split_ifs <;> ring

private lemma adjSwapOp_comm_other {a b k : Fin 12} (hab : b.val = a.val + 1)
    (hka : k ≠ a) (hkb : k ≠ b) :
    adjSwapOp a b * extMulOp 12 k - extMulOp 12 k * adjSwapOp a b = 0 := by
  have hlt_iff : ∀ x : Fin 12, x = a ∨ x = b → (x < k ↔ a < k) := by
    rintro x (hx | hx)
    · rw [hx]
    · rw [hx]; change b.val < k.val ↔ a.val < k.val
      have hk1 : k.val ≠ a.val := fun h ↦ hka (Fin.ext h)
      have hk2 : k.val ≠ b.val := fun h ↦ hkb (Fin.ext h)
      omega
  have hcard_swap : ∀ (s : Finset (Fin 12)) (u v : Fin 12),
      u ∈ s → v ∉ s → (u = a ∧ v = b ∨ u = b ∧ v = a) →
      ((insert v (s.erase u)).filter (· < k)).card = (s.filter (· < k)).card := by
    intro s u v hu hv huv
    have hvu : v ∉ s.erase u := fun h ↦ hv (Finset.mem_erase.mp h).2
    have hiff : v < k ↔ u < k := by
      rcases huv with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · rw [hu', hv']; exact (hlt_iff b (Or.inr rfl)).trans (hlt_iff a (Or.inl rfl)).symm
      · rw [hu', hv']; exact (hlt_iff a (Or.inl rfl)).trans (hlt_iff b (Or.inr rfl)).symm
    have hfe : (s.erase u).filter (· < k) = (s.filter (· < k)).erase u := by
      ext x; simp [and_assoc]
    have hfi : (insert v (s.erase u)).filter (· < k) =
        if v < k then insert v ((s.erase u).filter (· < k)) else (s.erase u).filter (· < k) := by
      split_ifs with hvk
      · ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxk⟩
        · rintro (rfl | ⟨hx, hxk⟩)
          · exact ⟨Or.inl rfl, hvk⟩
          · exact ⟨Or.inr hx, hxk⟩
      · ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxk⟩
          · exact absurd hxk hvk
          · exact ⟨hx, hxk⟩
        · rintro ⟨hx, hxk⟩; exact ⟨Or.inr hx, hxk⟩
    rw [hfi]
    by_cases huk : u < k
    · have hvk : v < k := hiff.mpr huk
      have hvn : v ∉ (s.erase u).filter (· < k) := fun h ↦ hvu (Finset.mem_filter.mp h).1
      have hum : u ∈ s.filter (· < k) := Finset.mem_filter.mpr ⟨hu, huk⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hvk), Finset.card_insert_of_notMem hvn, hfe,
        Finset.card_erase_add_one hum]
    · have hvk : ¬ v < k := fun h ↦ huk (hiff.mp h)
      have hun : u ∉ s.filter (· < k) := fun h ↦ huk (Finset.mem_filter.mp h).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hvk), hfe, Finset.erase_eq_of_notMem hun]
  apply LinearMap.ext; intro F; funext s
  change adjSwapOp a b (extMulOp 12 k F) s - extMulOp 12 k (adjSwapOp a b F) s = 0
  dsimp only [adjSwapOp, extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hk : k ∈ s
  · by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have ha' : a ∈ s.erase k := Finset.mem_erase.mpr ⟨hka.symm, ha⟩
      have hb' : b ∈ s.erase k := Finset.mem_erase.mpr ⟨hkb.symm, hb⟩
      simp [hk, ha, hb, ha', hb']
    · have ha' : a ∈ s.erase k := Finset.mem_erase.mpr ⟨hka.symm, ha⟩
      have hb' : b ∉ s.erase k := fun h ↦ hb (Finset.mem_erase.mp h).2
      have hk' : k ∈ insert b (s.erase a) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hka, hk⟩)
      have hset : (insert b (s.erase a)).erase k = insert b ((s.erase k).erase a) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxk, rfl | ⟨hxa, hxs⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxa, hxk, hxs⟩
        · rintro (rfl | ⟨hxa, hxk, hxs⟩)
          · exact ⟨hkb.symm, Or.inl rfl⟩
          · exact ⟨hxk, Or.inr ⟨hxa, hxs⟩⟩
      have hc := hcard_swap s a b ha hb (Or.inl ⟨rfl, rfl⟩)
      simp only [hk, ha, hb, ha', hb', hk', not_false_eq_true, and_self, ↓reduceIte, hset, hc]
      ring
    · have ha' : a ∉ s.erase k := fun h ↦ ha (Finset.mem_erase.mp h).2
      have hb' : b ∈ s.erase k := Finset.mem_erase.mpr ⟨hkb.symm, hb⟩
      have hk' : k ∈ insert a (s.erase b) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkb, hk⟩)
      have hset : (insert a (s.erase b)).erase k = insert a ((s.erase k).erase b) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxk, rfl | ⟨hxb, hxs⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxb, hxk, hxs⟩
        · rintro (rfl | ⟨hxb, hxk, hxs⟩)
          · exact ⟨hka.symm, Or.inl rfl⟩
          · exact ⟨hxk, Or.inr ⟨hxb, hxs⟩⟩
      have hc := hcard_swap s b a hb ha (Or.inr ⟨rfl, rfl⟩)
      simp only [hk, ha, hb, ha', hb', hk', not_false_eq_true, and_self, false_and, ↓reduceIte,
        hset, hc]
      ring
    · have ha' : a ∉ s.erase k := fun h ↦ ha (Finset.mem_erase.mp h).2
      have hb' : b ∉ s.erase k := fun h ↦ hb (Finset.mem_erase.mp h).2
      simp [hk, ha, hb, ha', hb']
  · have hk1 : k ∉ insert b (s.erase a) := by simp [hkb, hk]
    have hk2 : k ∉ insert a (s.erase b) := by simp [hka, hk]
    simp [hk, hk1, hk2]

private lemma adjSwapOp_comm_ab {a b : Fin 12} (hab : b.val = a.val + 1) :
    adjSwapOp a b * extMulOp 12 a - extMulOp 12 a * adjSwapOp a b = extMulOp 12 b ∧
    adjSwapOp a b * extMulOp 12 b - extMulOp 12 b * adjSwapOp a b = -extMulOp 12 a := by
  have hne : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
  have hflt_a_eq : ∀ s : Finset (Fin 12), a ∉ s →
      ((insert a (s.erase b)).filter (· < a)).card = (s.filter (· < b)).card := by
    intro s ha
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hxs⟩, hxa⟩
      · exact absurd hxa (lt_irrefl _)
      · exact ⟨hxs, by change x.val < b.val; change x.val < a.val at hxa; omega⟩
    · rintro ⟨hxs, hxb⟩
      have hne_a : x ≠ a := fun h ↦ ha (h ▸ hxs)
      have hne_b : x ≠ b := ne_of_lt hxb
      refine ⟨Or.inr ⟨hne_b, hxs⟩, ?_⟩
      change x.val < a.val
      have h1 : x.val ≠ a.val := fun h ↦ hne_a (Fin.ext h)
      change x.val < b.val at hxb; omega
  have hflt_b_eq : ∀ s : Finset (Fin 12), b ∉ s →
      ((insert b (s.erase a)).filter (· < b)).card = (s.filter (· < a)).card := by
    intro s hb
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hxa, hxs⟩, hxb⟩
      · exact absurd hxb (lt_irrefl _)
      · refine ⟨hxs, ?_⟩
        change x.val < a.val
        have h1 : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
        change x.val < b.val at hxb; omega
    · rintro ⟨hxs, hxa⟩
      refine ⟨Or.inr ⟨ne_of_lt hxa, hxs⟩, ?_⟩
      change x.val < b.val; change x.val < a.val at hxa; omega
  have hflt_both : ∀ s : Finset (Fin 12), a ∈ s →
      (s.filter (· < b)).card = (s.filter (· < a)).card + 1 := by
    intro s ha
    have heq : s.filter (· < b) = insert a (s.filter (· < a)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxs, hxb⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · refine Or.inr ⟨hxs, ?_⟩
          change x.val < a.val
          have h1 : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
          change x.val < b.val at hxb; omega
      · rintro (hx | ⟨hxs, hxa⟩)
        · rw [hx]; exact ⟨ha, by change a.val < b.val; omega⟩
        · exact ⟨hxs, by change x.val < b.val; change x.val < a.val at hxa; omega⟩
    rw [heq, Finset.card_insert_of_notMem (by simp)]
  constructor
  · apply LinearMap.ext; intro F; funext s
    change adjSwapOp a b (extMulOp 12 a F) s - extMulOp 12 a (adjSwapOp a b F) s =
      extMulOp 12 b F s
    dsimp only [adjSwapOp, extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
      have ha' : a ∉ s.erase a := Finset.notMem_erase a s
      have hset : insert a ((s.erase a).erase b) = s.erase b := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxb, _, hxs⟩)
          · exact ⟨hne, ha⟩
          · exact ⟨hxb, hxs⟩
        · rintro ⟨hxb, hxs⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxb, hxa, hxs⟩
      simp only [ha, hb, ha', hb', not_true_eq_false, not_false_eq_true, and_false, and_self,
        ↓reduceIte, hset, hflt_both s ha, pow_succ]
      ring
    · have hb' : b ∉ s.erase a := fun h ↦ hb (Finset.mem_erase.mp h).2
      have ha' : a ∉ s.erase a := Finset.notMem_erase a s
      have ha1 : a ∉ insert b (s.erase a) := by simp [hne]
      simp [ha, hb, ha', hb', ha1]
    · have ha1 : a ∈ insert a (s.erase b) := Finset.mem_insert_self a _
      have hset : (insert a (s.erase b)).erase a = s.erase b := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxa, rfl | hx⟩
          · exact absurd rfl hxa
          · exact hx
        · rintro ⟨hxb, hxs⟩; exact ⟨fun h ↦ ha (h ▸ hxs), Or.inr ⟨hxb, hxs⟩⟩
      simp only [ha, hb, ha1, not_false_eq_true, and_self, false_and, ↓reduceIte, hset,
        hflt_a_eq s ha, sub_zero]
    · simp [ha, hb]
  · apply LinearMap.ext; intro F; funext s
    change adjSwapOp a b (extMulOp 12 b F) s - extMulOp 12 b (adjSwapOp a b F) s =
      -(extMulOp 12 a F s)
    dsimp only [adjSwapOp, extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
      have hb' : b ∉ s.erase b := Finset.notMem_erase b s
      have hset : insert b ((s.erase b).erase a) = s.erase a := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxa, _, hxs⟩)
          · exact ⟨hne.symm, hb⟩
          · exact ⟨hxa, hxs⟩
        · rintro ⟨hxa, hxs⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hxa, hxb, hxs⟩
      simp only [ha, hb, ha', hb', not_true_eq_false, not_false_eq_true, and_false, and_self,
        ↓reduceIte, hset, hflt_both s ha, pow_succ]
      ring
    · have hb1 : b ∈ insert b (s.erase a) := Finset.mem_insert_self b _
      have hset : (insert b (s.erase a)).erase b = s.erase a := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxb, rfl | hx⟩
          · exact absurd rfl hxb
          · exact hx
        · rintro ⟨hxa, hxs⟩; exact ⟨fun h ↦ hb (h ▸ hxs), Or.inr ⟨hxa, hxs⟩⟩
      simp only [ha, hb, hb1, not_false_eq_true, and_self, ↓reduceIte, hset, hflt_b_eq s hb,
        sub_zero]
    · have ha' : a ∉ s.erase b := fun h ↦ ha (Finset.mem_erase.mp h).2
      have hb' : b ∉ s.erase b := Finset.notMem_erase b s
      have hb1 : b ∉ insert a (s.erase b) := by simp [hne.symm]
      simp [ha, hb, ha', hb', hb1]
    · simp [ha, hb]

/-- **UNIVERSAL INTEGRAL VANISHING `intB (kChargeDerivB y) = 0`**:
The commutator of `T_K = -T_{0,1} - T_{2,3} + T_{4,5} + T_{6,7}` with `extRep 12 y` equals
`extRep 12 (kChargeDerivB y)` identically, and vanishes both on the vacuum and on `Finset.univ`! -/
private lemma intB_kChargeDerivB_eq_zero (y : CohB) : intB (kChargeDerivB y) = 0 := by
  let TK : Module.End ℚ (Finset (Fin 12) → ℚ) :=
    -adjSwapOp 0 1 - adjSwapOp 2 3 + adjSwapOp 4 5 + adjSwapOp 6 7
  have hcomm_eB : ∀ k : Fin 12,
      extRep 12 (kChargeDerivB (eB k)) = TK * extRep 12 (eB k) - extRep 12 (eB k) * TK := by
    have h01 := adjSwapOp_comm_ab (a := 0) (b := 1) (by decide)
    have h23 := adjSwapOp_comm_ab (a := 2) (b := 3) (by decide)
    have h45 := adjSwapOp_comm_ab (a := 4) (b := 5) (by decide)
    have h67 := adjSwapOp_comm_ab (a := 6) (b := 7) (by decide)
    have hco : ∀ (a b k : Fin 12), b.val = a.val + 1 → k ≠ a → k ≠ b →
        adjSwapOp a b * extMulOp 12 k - extMulOp 12 k * adjSwapOp a b = 0 :=
      fun a b k hab hka hkb ↦ adjSwapOp_comm_other hab hka hkb
    have hlin : ∀ M : Module.End ℚ (Finset (Fin 12) → ℚ),
        TK * M - M * TK =
          -(adjSwapOp 0 1 * M - M * adjSwapOp 0 1) -
          (adjSwapOp 2 3 * M - M * adjSwapOp 2 3) +
          (adjSwapOp 4 5 * M - M * adjSwapOp 4 5) +
          (adjSwapOp 6 7 * M - M * adjSwapOp 6 7) := fun M ↦ by dsimp only [TK]; noncomm_ring
    intro k
    rcases k with ⟨n, hn⟩
    interval_cases n
    · rw [show (⟨0, hn⟩ : Fin 12) = 0 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.1, map_neg, extRep_eB_single, h01.1,
        hco 2 3 0 (by decide) (by decide) (by decide),
        hco 4 5 0 (by decide) (by decide) (by decide),
        hco 6 7 0 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨1, hn⟩ : Fin 12) = 1 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.1, extRep_eB_single, h01.2,
        hco 2 3 1 (by decide) (by decide) (by decide),
        hco 4 5 1 (by decide) (by decide) (by decide),
        hco 6 7 1 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨2, hn⟩ : Fin 12) = 2 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.1, map_neg, extRep_eB_single, h23.1,
        hco 0 1 2 (by decide) (by decide) (by decide),
        hco 4 5 2 (by decide) (by decide) (by decide),
        hco 6 7 2 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨3, hn⟩ : Fin 12) = 3 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.1, extRep_eB_single, h23.2,
        hco 0 1 3 (by decide) (by decide) (by decide),
        hco 4 5 3 (by decide) (by decide) (by decide),
        hco 6 7 3 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨4, hn⟩ : Fin 12) = 4 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.1, extRep_eB_single, h45.1,
        hco 0 1 4 (by decide) (by decide) (by decide),
        hco 2 3 4 (by decide) (by decide) (by decide),
        hco 6 7 4 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨5, hn⟩ : Fin 12) = 5 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.1, map_neg, extRep_eB_single, h45.2,
        hco 0 1 5 (by decide) (by decide) (by decide),
        hco 2 3 5 (by decide) (by decide) (by decide),
        hco 6 7 5 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨6, hn⟩ : Fin 12) = 6 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.1, extRep_eB_single, h67.1,
        hco 0 1 6 (by decide) (by decide) (by decide),
        hco 2 3 6 (by decide) (by decide) (by decide),
        hco 4 5 6 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨7, hn⟩ : Fin 12) = 7 from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.1, map_neg, extRep_eB_single, h67.2,
        hco 0 1 7 (by decide) (by decide) (by decide),
        hco 2 3 7 (by decide) (by decide) (by decide),
        hco 4 5 7 (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨8, hn⟩ : Fin 12) = Fin.natAdd 8 (0 : Fin 4) from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.2 0, map_zero,
        hco 0 1 (Fin.natAdd 8 (0 : Fin 4)) (by decide) (by decide) (by decide),
        hco 2 3 (Fin.natAdd 8 (0 : Fin 4)) (by decide) (by decide) (by decide),
        hco 4 5 (Fin.natAdd 8 (0 : Fin 4)) (by decide) (by decide) (by decide),
        hco 6 7 (Fin.natAdd 8 (0 : Fin 4)) (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨9, hn⟩ : Fin 12) = Fin.natAdd 8 (1 : Fin 4) from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.2 1, map_zero,
        hco 0 1 (Fin.natAdd 8 (1 : Fin 4)) (by decide) (by decide) (by decide),
        hco 2 3 (Fin.natAdd 8 (1 : Fin 4)) (by decide) (by decide) (by decide),
        hco 4 5 (Fin.natAdd 8 (1 : Fin 4)) (by decide) (by decide) (by decide),
        hco 6 7 (Fin.natAdd 8 (1 : Fin 4)) (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨10, hn⟩ : Fin 12) = Fin.natAdd 8 (2 : Fin 4) from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.2 2, map_zero,
        hco 0 1 (Fin.natAdd 8 (2 : Fin 4)) (by decide) (by decide) (by decide),
        hco 2 3 (Fin.natAdd 8 (2 : Fin 4)) (by decide) (by decide) (by decide),
        hco 4 5 (Fin.natAdd 8 (2 : Fin 4)) (by decide) (by decide) (by decide),
        hco 6 7 (Fin.natAdd 8 (2 : Fin 4)) (by decide) (by decide) (by decide)]; abel
    · rw [show (⟨11, hn⟩ : Fin 12) = Fin.natAdd 8 (3 : Fin 4) from rfl, extRep_eB_single, hlin,
        kChargeDerivB_eB_explicit.2.2.2.2.2.2.2.2 3, map_zero,
        hco 0 1 (Fin.natAdd 8 (3 : Fin 4)) (by decide) (by decide) (by decide),
        hco 2 3 (Fin.natAdd 8 (3 : Fin 4)) (by decide) (by decide) (by decide),
        hco 4 5 (Fin.natAdd 8 (3 : Fin 4)) (by decide) (by decide) (by decide),
        hco 6 7 (Fin.natAdd 8 (3 : Fin 4)) (by decide) (by decide) (by decide)]; abel
  have hcomm : ∀ z : CohB, extRep 12 (kChargeDerivB z) = TK * extRep 12 z - extRep 12 z * TK := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap q =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, kChargeDerivB_one, smul_zero, map_zero,
        map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv]; noncomm_ring
    | mul u v hu hv =>
      rw [kChargeDerivB_mul, map_add, map_mul, map_mul, map_mul, hu, hv]; noncomm_ring
    | ι v =>
      have hv : v = ∑ k : Fin 12, v k • Pi.single k (1 : ℚ) := by funext j; simp [Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1; exact hcomm_eB k
  have hvac : TK (fun s : Finset (Fin 12) ↦ if s = ∅ then (1 : ℚ) else 0) = 0 := by
    have h1 : ∀ a b : Fin 12,
        adjSwapOp a b (fun s : Finset (Fin 12) ↦ if s = ∅ then (1 : ℚ) else 0) = 0 := by
      intro a b; funext s; dsimp only [adjSwapOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : a ∈ s ∧ b ∉ s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false (Finset.insert_nonempty b _).ne_empty), neg_zero]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h2 : b ∈ s ∧ a ∉ s
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_right_of_eq_false _ _ (eq_false (Finset.insert_nonempty a _).ne_empty)]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; rfl
    change (-adjSwapOp 0 1 - adjSwapOp 2 3 + adjSwapOp 4 5 + adjSwapOp 6 7) _ = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, h1, neg_zero,
      sub_zero, add_zero]
  have huniv : ∀ F : Finset (Fin 12) → ℚ, TK F Finset.univ = 0 := by
    intro F
    have h1 : ∀ a b : Fin 12, adjSwapOp a b F Finset.univ = 0 := by
      intro a b; dsimp only [adjSwapOp, LinearMap.coe_mk, AddHom.coe_mk]
      simp [Finset.mem_univ]
    change ((-adjSwapOp 0 1 - adjSwapOp 2 3 + adjSwapOp 4 5 + adjSwapOp 6 7) F) Finset.univ = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, h1, neg_zero, sub_zero, add_zero]
  change extRep 12 (kChargeDerivB y) (fun s ↦ if s = ∅ then 1 else 0) Finset.univ = 0
  rw [hcomm y]
  change (TK (extRep 12 y (fun s ↦ if s = ∅ then 1 else 0))) Finset.univ -
    (extRep 12 y (TK (fun s ↦ if s = ∅ then 1 else 0))) Finset.univ = 0
  rw [huniv, hvac, map_zero, Pi.zero_apply, sub_zero]

private lemma kChargeDerivB_weilFormB :
    kChargeDerivB weilFormB.1 = (-4 : ℚ) • weilFormB.2 ∧
    kChargeDerivB weilFormB.2 = (4 : ℚ) • weilFormB.1 := by
  have hcm : ∀ x y : CohB × CohB,
      (kChargeDerivB (cmulB x y).1, kChargeDerivB (cmulB x y).2) =
        cmulB (kChargeDerivB x.1, kChargeDerivB x.2) y +
        cmulB x (kChargeDerivB y.1, kChargeDerivB y.2) := by
    intro x y; ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;>
      simp only [map_sub, map_add, kChargeDerivB_mul] <;> abel
  have hd := kChargeDerivB_eB_explicit
  have hstep : ∀ (x y : CohB × CohB) (n m : ℚ),
      (kChargeDerivB x.1, kChargeDerivB x.2) = (-(n • x.2), n • x.1) →
      (kChargeDerivB y.1, kChargeDerivB y.2) = (-(m • y.2), m • y.1) →
      (kChargeDerivB (cmulB x y).1, kChargeDerivB (cmulB x y).2) =
        (-((n + m) • (cmulB x y).2), (n + m) • (cmulB x y).1) := by
    intro x y n m hx hy
    rw [hcm, hx, hy]
    ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;>
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_smul, neg_add,
        smul_add, smul_sub] <;> abel
  have hg0 : (kChargeDerivB (gVec 0).1, kChargeDerivB (gVec 0).2) =
      (-((1 : ℚ) • (gVec 0).2), (1 : ℚ) • (gVec 0).1) := by
    ext <;> dsimp only [gVec] <;> simp [hd.1, hd.2.1]
  have hg1 : (kChargeDerivB (gVec 1).1, kChargeDerivB (gVec 1).2) =
      (-((1 : ℚ) • (gVec 1).2), (1 : ℚ) • (gVec 1).1) := by
    ext <;> dsimp only [gVec] <;> simp [hd.2.2.1, hd.2.2.2.1]
  have hg2 : (kChargeDerivB (gVec 2).1, kChargeDerivB (gVec 2).2) =
      (-((0 : ℚ) • (gVec 2).2), (0 : ℚ) • (gVec 2).1) := by
    ext <;> dsimp only [gVec]
    · simp only [zero_smul, neg_zero]; exact hd.2.2.2.2.2.2.2.2 0
    · simp only [zero_smul]; exact hd.2.2.2.2.2.2.2.2 1
  have hg3 : (kChargeDerivB (gVec 3).1, kChargeDerivB (gVec 3).2) =
      (-((1 : ℚ) • (gVec 3).2), (1 : ℚ) • (gVec 3).1) := by
    ext <;> dsimp only [gVec]
    · simp only [one_smul, neg_neg]; exact hd.2.2.2.2.1
    · simp only [one_smul, map_neg]; rw [hd.2.2.2.2.2.1, neg_neg]
  have hg4 : (kChargeDerivB (gVec 4).1, kChargeDerivB (gVec 4).2) =
      (-((1 : ℚ) • (gVec 4).2), (1 : ℚ) • (gVec 4).1) := by
    ext <;> dsimp only [gVec]
    · simp only [one_smul, neg_neg]; exact hd.2.2.2.2.2.2.1
    · simp only [one_smul, map_neg]; rw [hd.2.2.2.2.2.2.2.1, neg_neg]
  have hg5 : (kChargeDerivB (gVec 5).1, kChargeDerivB (gVec 5).2) =
      (-((0 : ℚ) • (gVec 5).2), (0 : ℚ) • (gVec 5).1) := by
    ext <;> dsimp only [gVec]
    · simp only [zero_smul, neg_zero]; exact hd.2.2.2.2.2.2.2.2 2
    · simp only [zero_smul, map_neg]
      change -(kChargeDerivB (eB (Fin.natAdd 8 (3 : Fin 4)))) = 0
      rw [hd.2.2.2.2.2.2.2.2 3, neg_zero]
  have hall := hstep _ _ (1 + 1 + 0 + 1 + 1) 0
    (hstep _ _ (1 + 1 + 0 + 1) 1
      (hstep _ _ (1 + 1 + 0) 1 (hstep _ _ (1 + 1) 0 (hstep _ _ 1 1 hg0 hg1) hg2) hg3) hg4) hg5
  have h1 := congrArg Prod.fst hall
  have h2 := congrArg Prod.snd hall
  dsimp only [weilFormB]
  rw [show ((1 : ℚ) + 1 + 0 + 1 + 1 + 0) = 4 by norm_num, ← neg_smul] at h1
  rw [show ((1 : ℚ) + 1 + 0 + 1 + 1 + 0) = 4 by norm_num] at h2
  exact ⟨h1, h2⟩

private lemma kChargeDerivB_eq_zero_of_mem_kChargeZeroAlg {x : EvenCohB}
    (hx : x ∈ kChargeZeroH11Algebra) : kChargeDerivB x.val = 0 := by
  have heSq : ∀ i : Fin 12, eB i * eB i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hgen : ∀ y ∈ kChargeZeroH11Subspace, kChargeDerivB y.val = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ ↦ kChargeDerivB z.val = 0) ?_
      (by exact map_zero _) (fun u v _ _ hu hv ↦ by
        change kChargeDerivB (u.val + v.val) = 0; rw [map_add, hu, hv, add_zero])
      (fun q u _ hu ↦ by change kChargeDerivB (q • u.val) = 0; rw [map_smul, hu, smul_zero]) hy
    have hd := kChargeDerivB_eB_explicit
    have hca : ∀ (k : Fin 8), pullA (eA k) = eB ⟨k.val, by omega⟩ := fun k ↦ pullA_eA k
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · change kChargeDerivB (pullA (wA50 0)) = 0
      rw [show wA50 0 = eA 0 * eA 1 from rfl, map_mul, hca 0, hca 1]
      change kChargeDerivB (eB 0 * eB 1) = 0
      rw [kChargeDerivB_mul, hd.1, hd.2.1]; simp [heSq]
    · change kChargeDerivB (pullA (wA50 1)) = 0
      rw [show wA50 1 = eA 2 * eA 3 from rfl, map_mul, hca 2, hca 3]
      change kChargeDerivB (eB 2 * eB 3) = 0
      rw [kChargeDerivB_mul, hd.2.2.1, hd.2.2.2.1]; simp [heSq]
    · change kChargeDerivB (pullA (wA50 2)) = 0
      rw [show wA50 2 = eA 4 * eA 5 from rfl, map_mul, hca 4, hca 5]
      change kChargeDerivB (eB 4 * eB 5) = 0
      rw [kChargeDerivB_mul, hd.2.2.2.2.1, hd.2.2.2.2.2.1]; simp [heSq]
    · change kChargeDerivB (pullA (wA50 3)) = 0
      rw [show wA50 3 = eA 6 * eA 7 from rfl, map_mul, hca 6, hca 7]
      change kChargeDerivB (eB 6 * eB 7) = 0
      rw [kChargeDerivB_mul, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]; simp [heSq]
    · change kChargeDerivB (pullA kChargeZeroA_eRe) = 0
      dsimp only [kChargeZeroA_eRe, cmulA]
      simp only [mul_neg, sub_neg_eq_add, map_add, map_mul, hca]
      change kChargeDerivB (eB 0 * eB 2) + kChargeDerivB (eB 1 * eB 3) = 0
      rw [kChargeDerivB_mul, kChargeDerivB_mul, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1]
      simp only [neg_mul, mul_neg]; abel
    · change kChargeDerivB (pullA kChargeZeroA_eIm) = 0
      dsimp only [kChargeZeroA_eIm, cmulA]
      simp only [mul_neg, map_add, map_neg, map_mul, hca]
      change -(kChargeDerivB (eB 0 * eB 3)) + kChargeDerivB (eB 1 * eB 2) = 0
      rw [kChargeDerivB_mul, kChargeDerivB_mul, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1]
      simp only [neg_mul, mul_neg]; abel
    · change kChargeDerivB (pullA kChargeZeroA_fRe) = 0
      dsimp only [kChargeZeroA_fRe, cmulA]
      simp only [neg_mul, sub_neg_eq_add, map_add, map_mul, hca]
      change kChargeDerivB (eB 4 * eB 6) + kChargeDerivB (eB 5 * eB 7) = 0
      rw [kChargeDerivB_mul, kChargeDerivB_mul, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
        hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
      simp only [neg_mul, mul_neg]; abel
    · change kChargeDerivB (pullA kChargeZeroA_fIm) = 0
      dsimp only [kChargeZeroA_fIm, cmulA]
      simp only [neg_mul, map_add, map_neg, map_mul, hca]
      change kChargeDerivB (eB 4 * eB 7) + -(kChargeDerivB (eB 5 * eB 6)) = 0
      rw [kChargeDerivB_mul, kChargeDerivB_mul, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
        hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
      simp only [neg_mul, mul_neg]; abel
    · exact kChargeDerivB_pullE _
    · exact kChargeDerivB_pullE _
    · exact kChargeDerivB_pullE _
    · exact kChargeDerivB_pullE _
  refine Algebra.adjoin_induction hgen (fun q ↦ ?_) (fun u v _ _ hu hv ↦ ?_)
    (fun u v _ _ hu hv ↦ ?_) hx
  · rw [Algebra.algebraMap_eq_smul_one]
    change kChargeDerivB (q • (1 : CohB)) = 0
    rw [map_smul, kChargeDerivB_one, smul_zero]
  · change kChargeDerivB (u.val + v.val) = 0; rw [map_add, hu, hv, add_zero]
  · change kChargeDerivB (u.val * v.val) = 0
    rw [kChargeDerivB_mul, hu, hv, zero_mul, mul_zero, add_zero]

/-- **THE 12-DIMENSIONAL `K`-CHARGE-0 SUBSPACE STRICTLY CONTAINS THE 5D HORIZONTAL SPACE OF PHASE 49A
(`kChargeZero_h11_strictly_larger_than_su22Hor`)**:
For every `δ ∈ ℚ`, `su22HorH11Subspace δ < kChargeZeroH11Subspace`! In particular, `pullA (wA50 0)`
lies in the 12-dimensional `K`-charge-0 space but not in the 5D `su22HorH11Subspace δ`! -/
theorem kChargeZero_h11_strictly_larger_than_su22Hor (δ : ℚ) :
    su22HorH11Subspace δ ≤ kChargeZeroH11Subspace ∧
    (⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ : EvenCohB) ∈ kChargeZeroH11Subspace ∧
    (⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ : EvenCohB) ∉ su22HorH11Subspace δ ∧
    su22HorH11Subspace δ < kChargeZeroH11Subspace := by
  have hw0 : (⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ : EvenCohB) ∈ kChargeZeroH11Subspace :=
    Submodule.subset_span (by simp)
  have hle : su22HorH11Subspace δ ≤ kChargeZeroH11Subspace := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · have hk : (⟨pullA (kahlerA δ), pullA_kahlerA_mem_even δ⟩ : EvenCohB) =
          ⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ +
          ⟨pullA (wA50 1), pullA_eA_mul_mem_even 2 3⟩ +
          ⟨pullA (wA50 2), pullA_eA_mul_mem_even 4 5⟩ +
          δ⁻¹ • ⟨pullA (wA50 3), pullA_eA_mul_mem_even 6 7⟩ := by
        apply Subtype.ext
        change pullA (kahlerA δ) = pullA (wA50 0) + pullA (wA50 1) + pullA (wA50 2) +
          δ⁻¹ • pullA (wA50 3)
        rw [kahlerA_eq_wA50]; simp [map_add, map_smul]
      rw [hk]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
        (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hnot : (⟨pullA (wA50 0), pullA_eA_mul_mem_even 0 1⟩ : EvenCohB) ∉
      su22HorH11Subspace δ := by
    intro hmem
    have he2 : ∀ z : EvenCohB, z ∈ su22HorH11Subspace δ →
        extCoord 12 z.val {0, 1} = extCoord 12 z.val {2, 3} := by
      intro z hz
      refine Submodule.span_induction
        (p := fun u _ ↦ extCoord 12 u.val {0, 1} = extCoord 12 u.val {2, 3}) ?_
        (by change extCoord 12 0 {0, 1} = extCoord 12 0 {2, 3}; simp)
        (fun u v _ _ hu hv ↦ by
          change extCoord 12 (u.val + v.val) _ = extCoord 12 (u.val + v.val) _
          simp only [map_add, Pi.add_apply, hu, hv])
        (fun q u _ hu ↦ by
          change extCoord 12 (q • u.val) _ = extCoord 12 (q • u.val) _
          simp only [map_smul, Pi.smul_apply, hu]) hz
      have hpair : ∀ (i j : Fin 12) (s : Finset (Fin 12)),
          extCoord 12 (eB i * eB j) s =
            if i ∈ s then
              ((-1 : ℚ) ^ (s.filter (· < i)).card) *
                (if j ∈ s.erase i then
                  ((-1 : ℚ) ^ ((s.erase i).filter (· < j)).card) *
                    (if (s.erase i).erase j = ∅ then 1 else 0)
                 else 0)
            else 0 := by
        intro i j s
        change extRep 12 (eB i * eB j) (fun t ↦ if t = ∅ then 1 else 0) s = _
        rw [map_mul, extRep_eB_single, extRep_eB_single]; rfl
      have h01_1 : extCoord 12 (eB 0 * eB 1) {0, 1} = 1 := by
        rw [hpair]
        simp only [show (0 : Fin 12) ∈ ({0, 1} : Finset (Fin 12)) by decide, ↓reduceIte,
          show (1 : Fin 12) ∈ ({0, 1} : Finset (Fin 12)).erase 0 by decide,
          show (({0, 1} : Finset (Fin 12)).filter (· < 0)).card = 0 by decide,
          show ((({0, 1} : Finset (Fin 12)).erase 0).filter (· < 1)).card = 0 by decide,
          show (({0, 1} : Finset (Fin 12)).erase 0).erase 1 = ∅ by decide]; norm_num
      have h23_2 : extCoord 12 (eB 2 * eB 3) {2, 3} = 1 := by
        rw [hpair]
        simp only [show (2 : Fin 12) ∈ ({2, 3} : Finset (Fin 12)) by decide, ↓reduceIte,
          show (3 : Fin 12) ∈ ({2, 3} : Finset (Fin 12)).erase 2 by decide,
          show (({2, 3} : Finset (Fin 12)).filter (· < 2)).card = 0 by decide,
          show ((({2, 3} : Finset (Fin 12)).erase 2).filter (· < 3)).card = 0 by decide,
          show (({2, 3} : Finset (Fin 12)).erase 2).erase 3 = ∅ by decide]; norm_num
      have h01 : extCoord 12 (eB 0 * eB 1) {0, 1} = 1 ∧ extCoord 12 (eB 0 * eB 1) {2, 3} = 0 :=
        ⟨h01_1, by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]⟩
      have h23 : extCoord 12 (eB 2 * eB 3) {0, 1} = 0 ∧ extCoord 12 (eB 2 * eB 3) {2, 3} = 1 :=
        ⟨by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))], h23_2⟩
      have h45 : extCoord 12 (eB 4 * eB 5) {0, 1} = 0 ∧ extCoord 12 (eB 4 * eB 5) {2, 3} = 0 :=
        ⟨by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))],
         by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]⟩
      have h67 : extCoord 12 (eB 6 * eB 7) {0, 1} = 0 ∧ extCoord 12 (eB 6 * eB 7) {2, 3} = 0 :=
        ⟨by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))],
         by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]⟩
      have hE : ∀ a b : Fin 4,
          extCoord 12 (eB (Fin.natAdd 8 a) * eB (Fin.natAdd 8 b)) {0, 1} = 0 ∧
          extCoord 12 (eB (Fin.natAdd 8 a) * eB (Fin.natAdd 8 b)) {2, 3} = 0 := by
        intro a b
        have hnot1 : Fin.natAdd 8 a ∉ ({0, 1} : Finset (Fin 12)) := by
          fin_cases a <;> decide
        have hnot2 : Fin.natAdd 8 a ∉ ({2, 3} : Finset (Fin 12)) := by
          fin_cases a <;> decide
        exact ⟨by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false hnot1)],
          by rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false hnot2)]⟩
      rintro u (rfl | rfl | rfl | rfl | rfl)
      · change extCoord 12 (pullA (kahlerA δ)) _ = extCoord 12 (pullA (kahlerA δ)) _
        rw [kahlerA_eq_wA50, show wA50 0 = eA 0 * eA 1 from rfl,
          show wA50 1 = eA 2 * eA 3 from rfl, show wA50 2 = eA 4 * eA 5 from rfl,
          show wA50 3 = eA 6 * eA 7 from rfl]
        simp only [map_add, map_smul, map_mul, pullA_eA, Pi.add_apply, Pi.smul_apply]
        change extCoord 12 (eB 0 * eB 1) {0, 1} + extCoord 12 (eB 2 * eB 3) {0, 1} +
            extCoord 12 (eB 4 * eB 5) {0, 1} + δ⁻¹ • extCoord 12 (eB 6 * eB 7) {0, 1} =
          extCoord 12 (eB 0 * eB 1) {2, 3} + extCoord 12 (eB 2 * eB 3) {2, 3} +
            extCoord 12 (eB 4 * eB 5) {2, 3} + δ⁻¹ • extCoord 12 (eB 6 * eB 7) {2, 3}
        rw [h01.1, h01.2, h23.1, h23.2, h45.1, h45.2, h67.1, h67.2]; simp
      · change extCoord 12 (pullE (eE 0 * eE 1)) _ = extCoord 12 (pullE (eE 0 * eE 1)) _
        simp only [map_mul, pullE_eE, (hE 0 1).1, (hE 0 1).2]
      · change extCoord 12 (pullE (eE 2 * eE 3)) _ = extCoord 12 (pullE (eE 2 * eE 3)) _
        simp only [map_mul, pullE_eE, (hE 2 3).1, (hE 2 3).2]
      · change extCoord 12 (pullE reG25E) _ = extCoord 12 (pullE reG25E) _
        dsimp only [reG25E]
        simp only [map_add, map_mul, pullE_eE, Pi.add_apply, (hE 0 2).1, (hE 0 2).2,
          (hE 1 3).1, (hE 1 3).2]
      · change extCoord 12 (pullE imG25E) _ = extCoord 12 (pullE imG25E) _
        dsimp only [imG25E]
        simp only [map_sub, map_mul, pullE_eE, Pi.sub_apply, (hE 1 2).1, (hE 1 2).2,
          (hE 0 3).1, (hE 0 3).2]
    have hEq := he2 _ hmem
    have hpair : ∀ (i j : Fin 12) (s : Finset (Fin 12)),
        extCoord 12 (eB i * eB j) s =
          if i ∈ s then
            ((-1 : ℚ) ^ (s.filter (· < i)).card) *
              (if j ∈ s.erase i then
                ((-1 : ℚ) ^ ((s.erase i).filter (· < j)).card) *
                  (if (s.erase i).erase j = ∅ then 1 else 0)
               else 0)
          else 0 := by
      intro i j s
      change extRep 12 (eB i * eB j) (fun t ↦ if t = ∅ then 1 else 0) s = _
      rw [map_mul, extRep_eB_single, extRep_eB_single]; rfl
    change extCoord 12 (pullA (wA50 0)) {0, 1} = extCoord 12 (pullA (wA50 0)) {2, 3} at hEq
    rw [show wA50 0 = eA 0 * eA 1 from rfl, map_mul, pullA_eA, pullA_eA] at hEq
    change extCoord 12 (eB 0 * eB 1) {0, 1} = extCoord 12 (eB 0 * eB 1) {2, 3} at hEq
    have h1 : extCoord 12 (eB 0 * eB 1) {0, 1} = 1 := by
      rw [hpair]
      simp only [show (0 : Fin 12) ∈ ({0, 1} : Finset (Fin 12)) by decide, ↓reduceIte,
        show (1 : Fin 12) ∈ ({0, 1} : Finset (Fin 12)).erase 0 by decide,
        show (({0, 1} : Finset (Fin 12)).filter (· < 0)).card = 0 by decide,
        show ((({0, 1} : Finset (Fin 12)).erase 0).filter (· < 1)).card = 0 by decide,
        show (({0, 1} : Finset (Fin 12)).erase 0).erase 1 = ∅ by decide]; norm_num
    have h0 : extCoord 12 (eB 0 * eB 1) {2, 3} = 0 := by
      rw [hpair, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    rw [h1, h0] at hEq; norm_num at hEq
  exact ⟨hle, hw0, hnot, lt_of_le_of_ne hle fun h ↦ hnot (h ▸ hw0)⟩

/-- **12-DIMENSIONAL `K`-CHARGE-0 CURVATURE BLINDNESS WALL (`kChargeZero_curvature_blind_to_weil`)**:
For **ANY** rank-`r` curvature matrix `Δ : Matrix (Fin r) (Fin r) EvenCohB` whose entries lie in
the 12-dimensional `K`-charge-0 subspace `kChargeZeroH11Subspace = H^{1,1}(A_t)^K ⊕ H^{1,1}(E²)`,
and **EVERY `k : ℕ`**:
1. `tr(Δ^k) ∈ kChargeZeroH11Algebra` and `kChargeDerivB (tr(Δ^k)) = 0`,
2. `intB (tr(Δ^k) * weilFormB.1) = 0` and `intB (tr(Δ^k) * weilFormB.2) = 0`!
3. In particular, `intB (tr(Δ^k) * (pullA weilReA * pullE ν)) = 0` and
   `intB (tr(Δ^k) * (pullA weilImA * pullE ν)) = 0` — for every `ν ∈ CohE`!
Hence, to reach the Weil class, the curvature matrix `Δ` **MUST** pierce the 12D `K`-charge-0 wall
and use `W ⊗ W` / `W* ⊗ W*` (charge `±2`) components! -/
theorem kChargeZero_curvature_blind_to_weil {r : ℕ}
    (Δ : Matrix (Fin r) (Fin r) EvenCohB) (hΔ : ∀ i j, Δ i j ∈ kChargeZeroH11Subspace) (k : ℕ) :
    Matrix.trace (Δ ^ k) ∈ kChargeZeroH11Algebra ∧
    kChargeDerivB (Matrix.trace (Δ ^ k)).val = 0 ∧
    intB ((Matrix.trace (Δ ^ k)).val * weilFormB.1) = 0 ∧
    intB ((Matrix.trace (Δ ^ k)).val * weilFormB.2) = 0 ∧
    (∀ ν : CohE, intB ((Matrix.trace (Δ ^ k)).val * (pullA weilReA * pullE ν)) = 0 ∧
      intB ((Matrix.trace (Δ ^ k)).val * (pullA weilImA * pullE ν)) = 0) := by
  have htr : Matrix.trace (Δ ^ k) ∈ kChargeZeroH11Algebra := by
    have hentry : ∀ n : ℕ, ∀ i j : Fin r, (Δ ^ n) i j ∈ kChargeZeroH11Algebra := by
      intro n; induction n with
      | zero =>
        intro i j; by_cases h : i = j
        · subst h; simp only [pow_zero, Matrix.one_apply_eq]; exact one_mem _
        · simp only [pow_zero, Matrix.one_apply_ne h]; exact zero_mem _
      | succ m ih =>
        intro i j; rw [pow_succ, Matrix.mul_apply]
        exact sum_mem fun t _ ↦ mul_mem (ih i t) (Algebra.subset_adjoin (hΔ t j))
    exact sum_mem fun i _ ↦ hentry k i i
  have hDx : kChargeDerivB (Matrix.trace (Δ ^ k)).val = 0 :=
    kChargeDerivB_eq_zero_of_mem_kChargeZeroAlg htr
  have hdW := kChargeDerivB_weilFormB
  have hi2 : intB ((Matrix.trace (Δ ^ k)).val * weilFormB.2) = 0 := by
    have h0 := intB_kChargeDerivB_eq_zero ((Matrix.trace (Δ ^ k)).val * weilFormB.1)
    rw [kChargeDerivB_mul, hDx, zero_mul, zero_add, hdW.1, mul_smul_comm, map_smul,
      smul_eq_mul] at h0
    linarith
  have hi1 : intB ((Matrix.trace (Δ ^ k)).val * weilFormB.1) = 0 := by
    have h0 := intB_kChargeDerivB_eq_zero ((Matrix.trace (Δ ^ k)).val * weilFormB.2)
    rw [kChargeDerivB_mul, hDx, zero_mul, zero_add, hdW.2, mul_smul_comm, map_smul,
      smul_eq_mul] at h0
    linarith
  have hdWA : kChargeDerivB (pullA weilReA) = (-4 : ℚ) • pullA weilImA ∧
      kChargeDerivB (pullA weilImA) = (4 : ℚ) • pullA weilReA := by
    have hcm : ∀ x y : CohB × CohB,
        (kChargeDerivB (cmulB x y).1, kChargeDerivB (cmulB x y).2) =
          cmulB (kChargeDerivB x.1, kChargeDerivB x.2) y +
          cmulB x (kChargeDerivB y.1, kChargeDerivB y.2) := by
      intro x y; ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;>
        simp only [map_sub, map_add, kChargeDerivB_mul] <;> abel
    have hstep : ∀ (x y : CohB × CohB) (n m : ℚ),
        (kChargeDerivB x.1, kChargeDerivB x.2) = (-(n • x.2), n • x.1) →
        (kChargeDerivB y.1, kChargeDerivB y.2) = (-(m • y.2), m • y.1) →
        (kChargeDerivB (cmulB x y).1, kChargeDerivB (cmulB x y).2) =
          (-((n + m) • (cmulB x y).2), (n + m) • (cmulB x y).1) := by
      intro x y n m hx hy; rw [hcm, hx, hy]
      ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;>
        simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_smul, neg_add,
          smul_add, smul_sub] <;> abel
    have hd := kChargeDerivB_eB_explicit
    have hg0 : (kChargeDerivB (eB 0, eB 1).1, kChargeDerivB (eB 0, eB 1).2) =
        (-((1 : ℚ) • (eB 0, eB 1).2), (1 : ℚ) • (eB 0, eB 1).1) := by
      ext <;> simp [hd.1, hd.2.1]
    have hg1 : (kChargeDerivB (eB 2, eB 3).1, kChargeDerivB (eB 2, eB 3).2) =
        (-((1 : ℚ) • (eB 2, eB 3).2), (1 : ℚ) • (eB 2, eB 3).1) := by
      ext <;> simp [hd.2.2.1, hd.2.2.2.1]
    have hg3 : (kChargeDerivB (eB 4, -eB 5).1, kChargeDerivB (eB 4, -eB 5).2) =
        (-((1 : ℚ) • (eB 4, -eB 5).2), (1 : ℚ) • (eB 4, -eB 5).1) := by
      ext <;> simp [hd.2.2.2.2.1, hd.2.2.2.2.2.1]
    have hg4 : (kChargeDerivB (eB 6, -eB 7).1, kChargeDerivB (eB 6, -eB 7).2) =
        (-((1 : ℚ) • (eB 6, -eB 7).2), (1 : ℚ) • (eB 6, -eB 7).1) := by
      ext <;> simp [hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
    have hall := hstep _ _ (1 + 1 + 1) 1 (hstep _ _ (1 + 1) 1 (hstep _ _ 1 1 hg0 hg1) hg3) hg4
    have hpullW : (pullA weilReA, pullA weilImA) =
        cmulB (cmulB (cmulB (eB 0, eB 1) (eB 2, eB 3)) (eB 4, -eB 5)) (eB 6, -eB 7) := by
      dsimp only [weilReA, weilImA, weilFormA]
      ext <;> dsimp only [cmulA, cmulB] <;>
        simp only [map_sub, map_add, map_mul, map_neg, pullA_eA] <;> rfl
    have h1 := congrArg Prod.fst hall
    have h2 := congrArg Prod.snd hall
    rw [← congrArg Prod.fst hpullW, ← congrArg Prod.snd hpullW] at h1 h2
    rw [show ((1 : ℚ) + 1 + 1 + 1) = 4 by norm_num, ← neg_smul] at h1
    rw [show ((1 : ℚ) + 1 + 1 + 1) = 4 by norm_num] at h2
    exact ⟨h1, h2⟩
  refine ⟨htr, hDx, hi1, hi2, fun ν ↦ ?_⟩
  have hiν2 : intB ((Matrix.trace (Δ ^ k)).val * (pullA weilImA * pullE ν)) = 0 := by
    have h0 := intB_kChargeDerivB_eq_zero ((Matrix.trace (Δ ^ k)).val * (pullA weilReA * pullE ν))
    rw [kChargeDerivB_mul, hDx, zero_mul, zero_add, kChargeDerivB_mul, hdWA.1,
      kChargeDerivB_pullE ν, mul_zero, add_zero, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul] at h0
    linarith
  have hiν1 : intB ((Matrix.trace (Δ ^ k)).val * (pullA weilReA * pullE ν)) = 0 := by
    have h0 := intB_kChargeDerivB_eq_zero ((Matrix.trace (Δ ^ k)).val * (pullA weilImA * pullE ν))
    rw [kChargeDerivB_mul, hDx, zero_mul, zero_add, kChargeDerivB_mul, hdWA.2,
      kChargeDerivB_pullE ν, mul_zero, add_zero, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul] at h0
    linarith
  exact ⟨hiν1, hiν2⟩

end KChargeZeroBlindnessWall

-- === SECTION 2: Universal Rank-2 Abelian 4-Fold Bogomolov–Mukai Positivity Wall ===

section AbelianFourfoldRank2EulerWall

/-- **UNIVERSAL `sl₂` ABELIAN 4-FOLD `ch₄ = (1/12) ch₂²` LAW
(`abelianFourfold_sl2_ch4_eq_twelfth_ch2_sq`)**:
For **EVERY** traceless rank-2 curvature matrix `Δ ∈ sl₂(evenSubalgebra 8)` (`tr Δ = 0`) over
the commutative even-degree cohomology ring `evenSubalgebra 8`,
`tr(Δ⁴) = (1/2) (tr(Δ²))²` and therefore `ch₄ := (1/24) tr(Δ⁴) = (1/12) ch₂²`! -/
theorem abelianFourfold_sl2_ch4_eq_twelfth_ch2_sq
    (Δ : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8)) (hΔ : Matrix.trace Δ = 0) :
    let ch2 : evenSubalgebra 8 := (1 / 2 : ℚ) • Matrix.trace (Δ ^ 2)
    let ch4 : evenSubalgebra 8 := (1 / 24 : ℚ) • Matrix.trace (Δ ^ 4)
    Matrix.trace (Δ ^ 4) = (1 / 2 : ℚ) • (Matrix.trace (Δ ^ 2) ^ 2) ∧
    ch4 = (1 / 12 : ℚ) • (ch2 ^ 2) := by
  let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
  intro ch2 ch4
  have hsq : Δ ^ 2 = ch2 • (1 : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8)) :=
    sl2_sq_eq_half_trace_smul_one Δ hΔ
  have h4 : Δ ^ 4 = (ch2 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8)) := by
    calc Δ ^ 4 = Δ ^ 2 * Δ ^ 2 := by rw [← pow_add]
      _ = (ch2 • (1 : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8))) *
            (ch2 • (1 : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8))) := by rw [hsq]
      _ = (ch2 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8)) := by
            rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, sq]
  have htr4 : Matrix.trace (Δ ^ 4) = (2 : ℚ) • (ch2 ^ 2) := by
    rw [h4, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    change ch2 ^ 2 * (2 : evenSubalgebra 8) = (2 : ℚ) • (ch2 ^ 2)
    rw [two_smul]; ring
  have hch4 : ch4 = (1 / 12 : ℚ) • (ch2 ^ 2) := by
    dsimp only [ch4]; rw [htr4, smul_smul]; norm_num
  have htr4' : Matrix.trace (Δ ^ 4) = (1 / 2 : ℚ) • (Matrix.trace (Δ ^ 2) ^ 2) := by
    rw [htr4]; dsimp only [ch2]; rw [smul_pow, smul_smul]; norm_num
  exact ⟨htr4', hch4⟩

/-- **ABELIAN 4-FOLD RANK-2 BOGOMOLOV–MUKAI POSITIVITY WALL
(`abelianFourfold_sl2_euler_positivity_wall`)**:
For **EVERY** rank-2 traceless curvature `Δ ∈ sl₂(evenSubalgebra 8)` on the Abelian 4-fold `A_t`
with `ch₂(Δ) = a · (kahlerA 1)² + b · weilReA + c · weilImA` (`SU(2,2)`-invariant!):
1. The HRR self-Euler characteristic is exactly
   `χ(Δ) := 4 · intA(ch₄) + intA(ch₂²) = (4 / 3) · (24 a² + 8 b² + 8 c²)`,
2. If `(a, b, c) ≠ (0, 0, 0)`, then **`0 < χ(Δ)`** — i.e., no nonzero rank-2 traceless
   `SU(2,2)`-invariant curvature on an Abelian 4-fold can achieve `χ ≤ 0`! -/
theorem abelianFourfold_sl2_euler_positivity_wall
    (Δ : Matrix (Fin 2) (Fin 2) (evenSubalgebra 8)) (hΔ : Matrix.trace Δ = 0)
    (a b c : ℚ)
    (hch2 : ((1 / 2 : ℚ) • Matrix.trace (Δ ^ 2)).val =
      a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA) :
    let ch2 : CohA := ((1 / 2 : ℚ) • Matrix.trace (Δ ^ 2)).val
    let ch4 : CohA := ((1 / 24 : ℚ) • Matrix.trace (Δ ^ 4)).val
    4 * intA ch4 + intA (ch2 ^ 2) = (4 / 3 : ℚ) * (24 * a ^ 2 + 8 * b ^ 2 + 8 * c ^ 2) ∧
    ((a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → 0 < 4 * intA ch4 + intA (ch2 ^ 2)) := by
  intro ch2 ch4
  have hrel := congrArg Subtype.val (abelianFourfold_sl2_ch4_eq_twelfth_ch2_sq Δ hΔ).2
  change ch4 = (1 / 12 : ℚ) • (ch2 ^ 2) at hrel
  have hid := su22_weilFourfold_exact_identities
  have hkw : kahlerA 1 * weilReA = 0 ∧ kahlerA 1 * weilImA = 0 := hid.1 1
  have hwre_comm : weilReA * (kahlerA 1) ^ 2 = (kahlerA 1) ^ 2 * weilReA :=
    evenSubalgebra_central 8 (by
      have h3 := hid.2.2.1.1
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      rw [← h3]; dsimp only [cmulA]; simp only [mul_neg, sub_neg_eq_add]
      exact sub_mem (mul_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4))
          (add_mem (neg_mem (he2 2 7)) (he2 3 6)))
        (mul_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7)))) _
  have hwim_comm : weilImA * (kahlerA 1) ^ 2 = (kahlerA 1) ^ 2 * weilImA :=
    evenSubalgebra_central 8 (by
      have h3 := hid.2.2.1.2
      have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
        Algebra.subset_adjoin ⟨i, j, rfl⟩
      rw [← h3]; dsimp only [cmulA]; simp only [mul_neg, sub_neg_eq_add]
      exact neg_mem (add_mem
        (mul_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (neg_mem (he2 2 7)) (he2 3 6)))
        (mul_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4)) (add_mem (he2 2 6) (he2 3 7))))) _
  have hwim_re : weilImA * weilReA = 0 := by
    have hcomm : weilImA * weilReA = weilReA * weilImA :=
      evenSubalgebra_central 8 (by
        have h3 := hid.2.2.1.2
        have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
          Algebra.subset_adjoin ⟨i, j, rfl⟩
        rw [← h3]; dsimp only [cmulA]; simp only [mul_neg, sub_neg_eq_add]
        exact neg_mem (add_mem
          (mul_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (neg_mem (he2 2 7)) (he2 3 6)))
          (mul_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4)) (add_mem (he2 2 6) (he2 3 7))))) _
    rw [hcomm, hid.2.1.1]
  have hk2w1 : (kahlerA 1) ^ 2 * weilReA = 0 := by rw [sq, mul_assoc, hkw.1, mul_zero]
  have hk2w2 : (kahlerA 1) ^ 2 * weilImA = 0 := by rw [sq, mul_assoc, hkw.2, mul_zero]
  have hsq_ch2 : ch2 ^ 2 =
      (a ^ 2) • (kahlerA 1) ^ 4 + (b ^ 2) • (weilReA * weilReA) +
      (c ^ 2) • (weilImA * weilImA) := by
    have hch2' : ch2 = a • (kahlerA 1) ^ 2 + b • weilReA + c • weilImA := hch2
    rw [hch2', sq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hk2w1, hk2w2, hwre_comm, hwim_comm, hid.2.1.1, hwim_re, smul_zero, add_zero, zero_add]
    rw [← pow_add, show 2 + 2 = 4 by rfl, sq, sq, sq]
  have hint_w : intA (weilReA * weilReA) = 8 ∧ intA (weilImA * weilImA) = 8 := by
    have h1 : intA (weilReA * weilReA) = 8 := by
      rw [hid.2.1.2.2, map_smul, intA_kahlerA1_pow_four, smul_eq_mul]; norm_num
    exact ⟨h1, by rw [← hid.2.1.2.1, h1]⟩
  have hint_ch2 : intA (ch2 ^ 2) = 24 * a ^ 2 + 8 * b ^ 2 + 8 * c ^ 2 := by
    rw [hsq_ch2, map_add, map_add, map_smul, map_smul, map_smul, intA_kahlerA1_pow_four,
      hint_w.1, hint_w.2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hchi : 4 * intA ch4 + intA (ch2 ^ 2) =
      (4 / 3 : ℚ) * (24 * a ^ 2 + 8 * b ^ 2 + 8 * c ^ 2) := by
    rw [hrel, map_smul, smul_eq_mul, hint_ch2]; ring
  refine ⟨hchi, fun hne ↦ ?_⟩
  rw [hchi]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  rcases hne with ha | hb | hc
  · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; nlinarith
  · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb; nlinarith
  · have : 0 < c ^ 2 := sq_pos_of_ne_zero hc; nlinarith

end AbelianFourfoldRank2EulerWall

-- === SECTION 3: Fully SU(2,2)-Invariant Quaternionic su(2) Curvature Family (weilReA & weilImA) ===

section QuaternionicHyperholomorphicFamily

/-- Quaternionic `(1,1)`-triples on the special fiber `A₀` (`weilReA` and `weilImA` family). -/
def quatX1A : CohA := (cmulA (eA 0, eA 1) (eA 4, -eA 5)).1 + (cmulA (eA 2, eA 3) (eA 6, -eA 7)).1
def quatY1A : CohA := (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1 - (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1
def quatZ1A : CohA := kChargeZeroA_eRe + kChargeZeroA_fRe

def quatX2A : CohA := (cmulA (eA 0, eA 1) (eA 4, -eA 5)).2 + (cmulA (eA 2, eA 3) (eA 6, -eA 7)).1
def quatY2A : CohA := (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1 - (cmulA (eA 2, eA 3) (eA 4, -eA 5)).2
def quatZ2A : CohA := kChargeZeroA_eRe + kChargeZeroA_fIm

private lemma quat_even_mem_A :
    quatX1A ∈ evenSubalgebra 8 ∧ quatY1A ∈ evenSubalgebra 8 ∧ quatZ1A ∈ evenSubalgebra 8 ∧
    quatX2A ∈ evenSubalgebra 8 ∧ quatY2A ∈ evenSubalgebra 8 ∧ quatZ2A ∈ evenSubalgebra 8 := by
  have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
    Algebra.subset_adjoin ⟨i, j, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7))
  · dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (he2 2 4) (he2 3 5))
  · dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 6) (he2 5 7))
  · dsimp only [quatX2A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (neg_mem (he2 0 5)) (he2 1 4)) (add_mem (he2 2 6) (he2 3 7))
  · dsimp only [quatY2A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (neg_mem (he2 2 5)) (he2 3 4))
  · dsimp only [quatZ2A, kChargeZeroA_eRe, kChargeZeroA_fIm, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 7) (neg_mem (he2 5 6)))

private lemma eA_four_sort (i j k l : Fin 8) :
    eA i * eA k * (eA j * eA l) = -(eA i * eA j * eA k * eA l) := by
  have hsw := ι_anticomm (Pi.single k (1 : ℚ) : Fin 8 → ℚ) (Pi.single j (1 : ℚ))
  change eA k * eA j = -(eA j * eA k) at hsw
  calc eA i * eA k * (eA j * eA l)
      = eA i * (eA k * eA j) * eA l := by simp only [mul_assoc]
    _ = -(eA i * eA j * eA k * eA l) := by rw [hsw]; noncomm_ring

private lemma eA_four_flip34 (i j k l : Fin 8) :
    eA i * eA l * (eA j * eA k) = eA i * eA j * eA k * eA l := by
  have h1 := ι_anticomm (Pi.single l (1 : ℚ) : Fin 8 → ℚ) (Pi.single j (1 : ℚ))
  have h2 := ι_anticomm (Pi.single l (1 : ℚ) : Fin 8 → ℚ) (Pi.single k (1 : ℚ))
  change eA l * eA j = -(eA j * eA l) at h1
  change eA l * eA k = -(eA k * eA l) at h2
  calc eA i * eA l * (eA j * eA k)
      = eA i * (eA l * eA j) * eA k := by simp only [mul_assoc]
    _ = -(eA i * eA j * (eA l * eA k)) := by rw [h1]; noncomm_ring
    _ = eA i * eA j * eA k * eA l := by rw [h2]; noncomm_ring

private lemma eA_pair_comm (i j k l : Fin 8) :
    (eA i * eA j) * (eA k * eA l) = (eA k * eA l) * (eA i * eA j) :=
  evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _

private lemma eA_pair_sq_neg (i j k l : Fin 8) :
    (eA j * eA k - eA i * eA l) ^ 2 = (-2 : ℚ) • ((eA i * eA j) * (eA k * eA l)) := by
  have hsq : ∀ m : Fin 8, eA m * eA m = 0 := fun m ↦ ExteriorAlgebra.ι_sq_zero _
  have hsw : ∀ m n : Fin 8, eA m * eA n = -(eA n * eA m) := fun m n ↦ ι_anticomm _ _
  have h1 : (eA j * eA k) * (eA j * eA k) = 0 := by
    calc eA j * eA k * (eA j * eA k) = eA j * (eA k * eA j) * eA k := by simp only [mul_assoc]
      _ = -((eA j * eA j) * (eA k * eA k)) := by rw [hsw k j]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h2 : (eA i * eA l) * (eA i * eA l) = 0 := by
    calc eA i * eA l * (eA i * eA l) = eA i * (eA l * eA i) * eA l := by simp only [mul_assoc]
      _ = -((eA i * eA i) * (eA l * eA l)) := by rw [hsw l i]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have h3 : (eA j * eA k) * (eA i * eA l) = (eA i * eA j) * (eA k * eA l) := by
    calc eA j * eA k * (eA i * eA l) = eA j * (eA k * eA i) * eA l := by simp only [mul_assoc]
      _ = -(eA j * eA i * (eA k * eA l)) := by rw [hsw k i]; noncomm_ring
      _ = (eA i * eA j) * (eA k * eA l) := by rw [hsw j i]; noncomm_ring
  have h4 : (eA i * eA l) * (eA j * eA k) = (eA i * eA j) * (eA k * eA l) := by
    rw [eA_pair_comm i l j k, h3]
  rw [sq, sub_mul, mul_sub, mul_sub, h1, h2, h3, h4, zero_sub, sub_zero, neg_smul, two_smul]
  abel

private lemma eA_pair_sq_neg' (i j k l : Fin 8) :
    (eA i * eA l - eA j * eA k) ^ 2 = (-2 : ℚ) • ((eA i * eA j) * (eA k * eA l)) := by
  have heq : eA i * eA l - eA j * eA k = -(eA j * eA k - eA i * eA l) := by abel
  rw [heq, neg_sq]; exact eA_pair_sq_neg i j k l

/-- **EXACT `SU(2,2)`-INVARIANT QUATERNIONIC `weilReA` IDENTITY
(`weilFourfold_hyperholomorphic_real_weilRe_exact`)**:
For the special fiber `(1,1)`-triple `(X₁, Y₁, Z₁) = (quatX1A, quatY1A, quatZ1A)`:
1. **`X₁² + Y₁² + Z₁² = -((kahlerA 1)²) - 2 • weilReA`** (`100%` `SU(2,2)`-invariant!),
2. **`(X₁² + Y₁² + Z₁²)² = (7 / 3) • (kahlerA 1)⁴`** and **`intA ((X₁² + Y₁² + Z₁²)²) = 56`**! -/
theorem weilFourfold_hyperholomorphic_real_weilRe_exact :
    let S₁ : CohA := quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2
    S₁ = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilReA ∧
    S₁ ^ 2 = (7 / 3 : ℚ) • (kahlerA 1) ^ 4 ∧
    intA (S₁ ^ 2) = 56 := by
  intro S₁
  have hid := su22_weilFourfold_exact_identities
  let a := (cmulA (eA 0, eA 1) (eA 4, -eA 5)).1
  let b := (cmulA (eA 2, eA 3) (eA 6, -eA 7)).1
  let c := (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1
  let d := (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1
  let e := kChargeZeroA_eRe
  let f := kChargeZeroA_fRe
  have hcomm : b * a = a * b ∧ d * c = c * d ∧ f * e = e * f := by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    refine ⟨evenSubalgebra_central 8 (by
        dsimp only [b, cmulA]; simp only [mul_neg, sub_neg_eq_add]
        exact add_mem (he2 2 6) (he2 3 7)) a,
      evenSubalgebra_central 8 (by
        dsimp only [d, cmulA]; simp only [mul_neg, sub_neg_eq_add]
        exact add_mem (he2 2 4) (he2 3 5)) c,
      evenSubalgebra_central 8 (by
        dsimp only [f, kChargeZeroA_fRe, cmulA]; simp only [neg_mul, sub_neg_eq_add]
        exact add_mem (he2 4 6) (he2 5 7)) e⟩
  have hcross : a * b - c * d + e * f = -weilReA := by
    have hab : a * b = -(eA 0 * eA 2 * eA 4 * eA 6) - eA 0 * eA 3 * eA 4 * eA 7 -
        eA 1 * eA 2 * eA 5 * eA 6 - eA 1 * eA 3 * eA 5 * eA 7 := by
      dsimp only [a, b, cmulA]; simp only [mul_neg, sub_neg_eq_add, add_mul, mul_add]
      rw [eA_four_sort 0 2 4 6, eA_four_sort 0 3 4 7, eA_four_sort 1 2 5 6, eA_four_sort 1 3 5 7]
      abel
    have hcd : c * d = eA 0 * eA 2 * eA 4 * eA 6 + eA 0 * eA 3 * eA 5 * eA 6 +
        eA 1 * eA 2 * eA 4 * eA 7 + eA 1 * eA 3 * eA 5 * eA 7 := by
      dsimp only [c, d, cmulA]; simp only [mul_neg, sub_neg_eq_add, add_mul, mul_add]
      rw [eA_four_flip34 0 2 4 6, eA_four_flip34 0 3 5 6, eA_four_flip34 1 2 4 7,
        eA_four_flip34 1 3 5 7]; abel
    have hef : e * f = eA 0 * eA 2 * eA 4 * eA 6 + eA 0 * eA 2 * eA 5 * eA 7 +
        eA 1 * eA 3 * eA 4 * eA 6 + eA 1 * eA 3 * eA 5 * eA 7 := by
      dsimp only [e, f, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
      simp only [mul_neg, neg_mul, sub_neg_eq_add, add_mul, mul_add, mul_assoc]; abel
    have hw : weilReA = eA 0 * eA 2 * eA 4 * eA 6 - eA 0 * eA 2 * eA 5 * eA 7 -
        eA 1 * eA 3 * eA 4 * eA 6 + eA 1 * eA 3 * eA 5 * eA 7 +
        eA 0 * eA 3 * eA 4 * eA 7 + eA 0 * eA 3 * eA 5 * eA 6 +
        eA 1 * eA 2 * eA 4 * eA 7 + eA 1 * eA 2 * eA 5 * eA 6 := by
      dsimp only [weilReA, weilFormA, cmulA]
      simp only [mul_neg, neg_mul, add_mul, sub_mul, mul_assoc]
      abel
    rw [hab, hcd, hef, hw]; abel
  have hS1 : S₁ = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilReA := by
    have hexp : S₁ = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        (2 : ℚ) • (a * b - c * d + e * f) := by
      change (a + b) ^ 2 + (c - d) ^ 2 + (e + f) ^ 2 = _
      simp only [sq, add_mul, mul_add, sub_mul, mul_sub, hcomm.1, hcomm.2.1, hcomm.2.2, two_smul]
      abel
    have h6 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = -((kahlerA 1) ^ 2) := hid.2.2.2
    rw [hexp, h6, hcross, smul_neg, sub_eq_add_neg]
  have hS1_sq : S₁ ^ 2 = (7 / 3 : ℚ) • (kahlerA 1) ^ 4 := by
    rw [hS1, sq]
    have hkw : (kahlerA 1) ^ 2 * weilReA = 0 := by rw [sq, mul_assoc, (hid.1 1).1, mul_zero]
    have hwk : weilReA * (kahlerA 1) ^ 2 = 0 := by
      have hc : (kahlerA 1) ^ 2 * weilReA = weilReA * (kahlerA 1) ^ 2 :=
        evenSubalgebra_central 8 (by
          have hk : kahlerA 1 ∈ evenSubalgebra 8 := by
            have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
              Algebra.subset_adjoin ⟨i, j, rfl⟩
            rw [kahlerA_eq_wA50, show wA50 0 = eA 0 * eA 1 from rfl,
              show wA50 1 = eA 2 * eA 3 from rfl, show wA50 2 = eA 4 * eA 5 from rfl,
              show wA50 3 = eA 6 * eA 7 from rfl]
            exact add_mem (add_mem (add_mem (he2 0 1) (he2 2 3)) (he2 4 5))
              (Subalgebra.smul_mem _ (he2 6 7) _)
          exact pow_mem hk 2) _
      rw [← hc, hkw]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm,
      smul_smul, hkw, hwk, smul_zero, sub_zero, zero_sub, neg_zero, smul_neg, sub_neg_eq_add,
      ← pow_add, show 2 + 2 = 4 by rfl, hid.2.1.2.2]
    module
  have hint : intA (S₁ ^ 2) = 56 := by
    rw [hS1_sq, map_smul, intA_kahlerA1_pow_four, smul_eq_mul]; norm_num
  exact ⟨hS1, hS1_sq, hint⟩

/-- **EXACT `SU(2,2)`-INVARIANT QUATERNIONIC `weilImA` IDENTITY
(`weilFourfold_hyperholomorphic_real_weilIm_exact`)**:
For the second special fiber `(1,1)`-triple `(X₂, Y₂, Z₂) = (quatX2A, quatY2A, quatZ2A)`:
1. **`X₂² + Y₂² + Z₂² = -((kahlerA 1)²) - 2 • weilImA`** (`100%` `SU(2,2)`-invariant!),
2. **`(X₂² + Y₂² + Z₂²)² = (7 / 3) • (kahlerA 1)⁴`** and **`intA ((X₂² + Y₂² + Z₂²)²) = 56`**! -/
theorem weilFourfold_hyperholomorphic_real_weilIm_exact :
    let S₂ : CohA := quatX2A ^ 2 + quatY2A ^ 2 + quatZ2A ^ 2
    S₂ = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilImA ∧
    S₂ ^ 2 = (7 / 3 : ℚ) • (kahlerA 1) ^ 4 ∧
    intA (S₂ ^ 2) = 56 := by
  intro S₂
  have hid := su22_weilFourfold_exact_identities
  have heSq : ∀ m : Fin 8, eA m * eA m = 0 := fun m ↦ ExteriorAlgebra.ι_sq_zero _
  let a2 := (cmulA (eA 0, eA 1) (eA 4, -eA 5)).2
  let b1 := (cmulA (eA 2, eA 3) (eA 6, -eA 7)).1
  let c1 := (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1
  let d2 := (cmulA (eA 2, eA 3) (eA 4, -eA 5)).2
  let e1 := kChargeZeroA_eRe
  let f2 := kChargeZeroA_fIm
  have hsq_eq : a2 ^ 2 + b1 ^ 2 + c1 ^ 2 + d2 ^ 2 + e1 ^ 2 + f2 ^ 2 = -((kahlerA 1) ^ 2) := by
    have hsqp : ∀ i j k l : Fin 8,
        (eA i * eA k + eA j * eA l) ^ 2 = (-2 : ℚ) • ((eA i * eA j) * (eA k * eA l)) := by
      intro i j k l
      have hsw : ∀ m n : Fin 8, eA m * eA n = -(eA n * eA m) := fun m n ↦ ι_anticomm _ _
      have h1 : (eA i * eA k) * (eA i * eA k) = 0 := by
        calc eA i * eA k * (eA i * eA k) = eA i * (eA k * eA i) * eA k := by simp only [mul_assoc]
          _ = -((eA i * eA i) * (eA k * eA k)) := by rw [hsw k i]; noncomm_ring
          _ = 0 := by rw [heSq, zero_mul, neg_zero]
      have h2 : (eA j * eA l) * (eA j * eA l) = 0 := by
        calc eA j * eA l * (eA j * eA l) = eA j * (eA l * eA j) * eA l := by simp only [mul_assoc]
          _ = -((eA j * eA j) * (eA l * eA l)) := by rw [hsw l j]; noncomm_ring
          _ = 0 := by rw [heSq, zero_mul, neg_zero]
      have h3 : (eA i * eA k) * (eA j * eA l) = -((eA i * eA j) * (eA k * eA l)) := by
        rw [eA_four_sort i j k l, mul_assoc, mul_assoc]
      have h4 : (eA j * eA l) * (eA i * eA k) = -((eA i * eA j) * (eA k * eA l)) := by
        rw [eA_pair_comm j l i k, h3]
      rw [sq, add_mul, mul_add, mul_add, h1, h2, h3, h4, zero_add, add_zero, neg_smul, two_smul]
      abel
    have ha2 : a2 ^ 2 = (cmulA (eA 0, eA 1) (eA 4, -eA 5)).1 ^ 2 := by
      have hL : a2 = eA 1 * eA 4 - eA 0 * eA 5 := by dsimp only [a2, cmulA]; noncomm_ring
      have hR : (cmulA (eA 0, eA 1) (eA 4, -eA 5)).1 = eA 0 * eA 4 + eA 1 * eA 5 := by
        dsimp only [cmulA]; noncomm_ring
      rw [hL, eA_pair_sq_neg 0 1 4 5, hR, hsqp 0 1 4 5]
    have hd2 : d2 ^ 2 = (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1 ^ 2 := by
      have hL : d2 = eA 3 * eA 4 - eA 2 * eA 5 := by dsimp only [d2, cmulA]; noncomm_ring
      have hR : (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1 = eA 2 * eA 4 + eA 3 * eA 5 := by
        dsimp only [cmulA]; noncomm_ring
      rw [hL, eA_pair_sq_neg 2 3 4 5, hR, hsqp 2 3 4 5]
    have hf2 : f2 ^ 2 = kChargeZeroA_fRe ^ 2 := by
      have hL : f2 = eA 4 * eA 7 - eA 5 * eA 6 := by
        dsimp only [f2, kChargeZeroA_fIm, cmulA]; noncomm_ring
      have hR : kChargeZeroA_fRe = eA 4 * eA 6 + eA 5 * eA 7 := by
        dsimp only [kChargeZeroA_fRe, cmulA]; noncomm_ring
      rw [hL, eA_pair_sq_neg' 4 5 6 7, hR, hsqp 4 5 6 7]
    rw [ha2, hd2, hf2]; exact hid.2.2.2
  have hcomm : b1 * a2 = a2 * b1 ∧ d2 * c1 = c1 * d2 ∧ f2 * e1 = e1 * f2 := by
    have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
      Algebra.subset_adjoin ⟨i, j, rfl⟩
    refine ⟨evenSubalgebra_central 8 (by
        dsimp only [b1, cmulA]; simp only [mul_neg, sub_neg_eq_add]
        exact add_mem (he2 2 6) (he2 3 7)) a2,
      evenSubalgebra_central 8 (by
        dsimp only [d2, cmulA]; simp only [mul_neg]
        exact add_mem (neg_mem (he2 2 5)) (he2 3 4)) c1,
      evenSubalgebra_central 8 (by
        dsimp only [f2, kChargeZeroA_fIm, cmulA]; simp only [neg_mul]
        exact add_mem (he2 4 7) (neg_mem (he2 5 6))) e1⟩
  have hcross : a2 * b1 - c1 * d2 + e1 * f2 = -weilImA := by
    have hab : a2 * b1 = -(eA 1 * eA 2 * eA 4 * eA 6) - eA 1 * eA 3 * eA 4 * eA 7 +
        eA 0 * eA 2 * eA 5 * eA 6 + eA 0 * eA 3 * eA 5 * eA 7 := by
      have haL : a2 = eA 1 * eA 4 - eA 0 * eA 5 := by dsimp only [a2, cmulA]; noncomm_ring
      have hbL : b1 = eA 2 * eA 6 + eA 3 * eA 7 := by dsimp only [b1, cmulA]; noncomm_ring
      rw [haL, hbL, sub_mul, mul_add, mul_add, eA_four_sort 1 2 4 6, eA_four_sort 1 3 4 7,
        eA_four_sort 0 2 5 6, eA_four_sort 0 3 5 7]; abel
    have hcd : c1 * d2 = eA 0 * eA 3 * eA 4 * eA 6 - eA 0 * eA 2 * eA 5 * eA 6 +
        eA 1 * eA 3 * eA 4 * eA 7 - eA 1 * eA 2 * eA 5 * eA 7 := by
      have hcL : c1 = eA 0 * eA 6 + eA 1 * eA 7 := by dsimp only [c1, cmulA]; noncomm_ring
      have hdL : d2 = eA 3 * eA 4 - eA 2 * eA 5 := by dsimp only [d2, cmulA]; noncomm_ring
      rw [hcL, hdL, add_mul, mul_sub, mul_sub, eA_four_flip34 0 3 4 6, eA_four_flip34 0 2 5 6,
        eA_four_flip34 1 3 4 7, eA_four_flip34 1 2 5 7]; abel
    have hef : e1 * f2 = eA 0 * eA 2 * eA 4 * eA 7 - eA 0 * eA 2 * eA 5 * eA 6 +
        eA 1 * eA 3 * eA 4 * eA 7 - eA 1 * eA 3 * eA 5 * eA 6 := by
      have heL : e1 = eA 0 * eA 2 + eA 1 * eA 3 := by
        dsimp only [e1, kChargeZeroA_eRe, cmulA]; noncomm_ring
      have hfL : f2 = eA 4 * eA 7 - eA 5 * eA 6 := by
        dsimp only [f2, kChargeZeroA_fIm, cmulA]; noncomm_ring
      rw [heL, hfL, add_mul, mul_sub, mul_sub]; simp only [mul_assoc]; abel
    have hw : weilImA = -(eA 0 * eA 2 * eA 4 * eA 7) - eA 0 * eA 2 * eA 5 * eA 6 +
        eA 1 * eA 3 * eA 4 * eA 7 + eA 1 * eA 3 * eA 5 * eA 6 +
        eA 0 * eA 3 * eA 4 * eA 6 - eA 0 * eA 3 * eA 5 * eA 7 +
        eA 1 * eA 2 * eA 4 * eA 6 - eA 1 * eA 2 * eA 5 * eA 7 := by
      dsimp only [weilImA, weilFormA, cmulA]
      simp only [mul_neg, neg_mul, add_mul, sub_mul, mul_assoc]
      abel
    rw [hab, hcd, hef, hw]; abel
  have hS2 : S₂ = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilImA := by
    have hexp : S₂ = (a2 ^ 2 + b1 ^ 2 + c1 ^ 2 + d2 ^ 2 + e1 ^ 2 + f2 ^ 2) +
        (2 : ℚ) • (a2 * b1 - c1 * d2 + e1 * f2) := by
      change (a2 + b1) ^ 2 + (c1 - d2) ^ 2 + (e1 + f2) ^ 2 = _
      simp only [sq, add_mul, mul_add, sub_mul, mul_sub, hcomm.1, hcomm.2.1, hcomm.2.2, two_smul]
      abel
    rw [hexp, hsq_eq, hcross, smul_neg, sub_eq_add_neg]
  have hS2_sq : S₂ ^ 2 = (7 / 3 : ℚ) • (kahlerA 1) ^ 4 := by
    rw [hS2, sq]
    have hkw : (kahlerA 1) ^ 2 * weilImA = 0 := by rw [sq, mul_assoc, (hid.1 1).2, mul_zero]
    have hwk : weilImA * (kahlerA 1) ^ 2 = 0 := by
      have hc : (kahlerA 1) ^ 2 * weilImA = weilImA * (kahlerA 1) ^ 2 :=
        evenSubalgebra_central 8 (by
          have hk : kahlerA 1 ∈ evenSubalgebra 8 := by
            have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
              Algebra.subset_adjoin ⟨i, j, rfl⟩
            rw [kahlerA_eq_wA50, show wA50 0 = eA 0 * eA 1 from rfl,
              show wA50 1 = eA 2 * eA 3 from rfl, show wA50 2 = eA 4 * eA 5 from rfl,
              show wA50 3 = eA 6 * eA 7 from rfl]
            exact add_mem (add_mem (add_mem (he2 0 1) (he2 2 3)) (he2 4 5))
              (Subalgebra.smul_mem _ (he2 6 7) _)
          exact pow_mem hk 2) _
      rw [← hc, hkw]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm,
      smul_smul, hkw, hwk, smul_zero, sub_zero, zero_sub, neg_zero, smul_neg, sub_neg_eq_add,
      ← pow_add, show 2 + 2 = 4 by rfl, ← hid.2.1.2.1, hid.2.1.2.2]
    module
  have hint : intA (S₂ ^ 2) = 56 := by
    rw [hS2_sq, map_smul, intA_kahlerA1_pow_four, smul_eq_mul]; norm_num
  exact ⟨hS2, hS2_sq, hint⟩

/-- **THE TWO QUATERNIONIC FAMILIES SPAN THE FULL 2-DIMENSIONAL WEIL SPACE (`weilSpaceA`)
(`weilFourfold_hyperholomorphic_spans_full_weilSpace`)**:
Together with `(kahlerA 1)²`, the sums `S₁ = X₁² + Y₁² + Z₁²` and `S₂ = X₂² + Y₂² + Z₂²`
generate the full 2-dimensional Weil space `weilSpaceA = Span{weilReA, weilImA}`! -/
theorem weilFourfold_hyperholomorphic_spans_full_weilSpace :
    weilSpaceA ≤ Submodule.span ℚ
      {(kahlerA 1) ^ 2,
       quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2,
       quatX2A ^ 2 + quatY2A ^ 2 + quatZ2A ^ 2} := by
  have h1 := weilFourfold_hyperholomorphic_real_weilRe_exact.1
  have h2 := weilFourfold_hyperholomorphic_real_weilIm_exact.1
  refine Submodule.span_le.mpr ?_
  rintro x (rfl | rfl)
  · have heq : weilReA = (-1 / 2 : ℚ) • ((kahlerA 1) ^ 2 +
        (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2)) := by
      rw [h1]
      have hsub : (kahlerA 1) ^ 2 + (-((kahlerA 1) ^ 2) - (2 : ℚ) • weilReA) =
          (-2 : ℚ) • weilReA := by rw [neg_smul]; abel
      rw [hsub, smul_smul]; norm_num
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
  · have heq : weilImA = (-1 / 2 : ℚ) • ((kahlerA 1) ^ 2 +
        (quatX2A ^ 2 + quatY2A ^ 2 + quatZ2A ^ 2)) := by
      rw [h2]
      have hsub : (kahlerA 1) ^ 2 + (-((kahlerA 1) ^ 2) - (2 : ℚ) • weilImA) =
          (-2 : ℚ) • weilImA := by rw [neg_smul]; abel
      rw [hsub, smul_smul]; norm_num
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))

end QuaternionicHyperholomorphicFamily

-- === SECTION 4: Rank-3 6-Fold Lift Ω₃ with Lorentzian (1, 3) Signature & Negative χ = -1036/5 ===

section LorentzianRank3SixfoldLift

/-- `E²` volume form `volE = e₀∧e₁∧e₂∧e₃`, Kähler form `ω_E`, and Lorentzian orthogonal triple `e₁, e₂, e₃`. -/
def volE : CohE := eE 0 * eE 1 * eE 2 * eE 3
def omE : CohE := eE 0 * eE 1 + eE 2 * eE 3
def lorE1 : CohE := eE 0 * eE 1 - eE 2 * eE 3
def lorE2 : CohE := reG25E
def lorE3 : CohE := imG25E

/-- **`E²` LORENTZIAN `(1, 3)` ORTHOGONAL BASIS IDENTITIES (`e2_lorentzian_orthogonal_triple`)**:
On `H^{1,1}(E²)`, `{omE, lorE1, lorE2, lorE3}` is a mutually orthogonal Lorentzian `(+, -, -, -)`
basis: `omE² = 2·volE`, `lorE_k² = -2·volE`, cross products `0`, and `intE2 volE = 1`! -/
theorem e2_lorentzian_orthogonal_triple :
    omE ^ 2 = (2 : ℚ) • volE ∧
    lorE1 ^ 2 = (-2 : ℚ) • volE ∧
    lorE2 ^ 2 = (-2 : ℚ) • volE ∧
    lorE3 ^ 2 = (-2 : ℚ) • volE ∧
    omE * lorE1 = 0 ∧ omE * lorE2 = 0 ∧ omE * lorE3 = 0 ∧
    lorE1 * lorE2 = 0 ∧ lorE1 * lorE3 = 0 ∧ lorE2 * lorE3 = 0 ∧
    intE2 volE = 1 := by
  have heSq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have heSw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  have heComm : ∀ i j k l : Fin 4, (eE i * eE j) * (eE k * eE l) = (eE k * eE l) * (eE i * eE j) :=
    fun i j k l ↦ evenSubalgebra_central 4 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _
  have hpairSq : ∀ i j : Fin 4, (eE i * eE j) * (eE i * eE j) = 0 := fun i j ↦ by
    calc eE i * eE j * (eE i * eE j) = eE i * (eE j * eE i) * eE j := by simp only [mul_assoc]
      _ = -((eE i * eE i) * (eE j * eE j)) := by rw [heSw j i]; noncomm_ring
      _ = 0 := by rw [heSq, zero_mul, neg_zero]
  have hrep : ∀ i j k : Fin 4, (eE i * eE j) * (eE i * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE i * eE k) = eE i * (eE j * eE i) * eE k := by simp only [mul_assoc]
      _ = -((eE i * eE i) * (eE j * eE k)) := by rw [heSw j i]; noncomm_ring
      _ = 0 := by rw [heSq, zero_mul, neg_zero]
  have hrep2 : ∀ i j k : Fin 4, (eE i * eE j) * (eE k * eE j) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE k * eE j) = eE i * (eE j * eE k) * eE j := by simp only [mul_assoc]
      _ = -(eE i * eE k * (eE j * eE j)) := by rw [heSw j k]; noncomm_ring
      _ = 0 := by rw [heSq, mul_zero, neg_zero]
  have hrep3 : ∀ i j k : Fin 4, (eE i * eE j) * (eE j * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE j * eE k) = eE i * (eE j * eE j) * eE k := by simp only [mul_assoc]
      _ = 0 := by rw [heSq, mul_zero, zero_mul]
  have h0123 : (eE 0 * eE 1) * (eE 2 * eE 3) = volE := by dsimp only [volE]; simp only [mul_assoc]
  have h0213 : (eE 0 * eE 2) * (eE 1 * eE 3) = -volE := by
    dsimp only [volE]
    calc eE 0 * eE 2 * (eE 1 * eE 3) = eE 0 * (eE 2 * eE 1) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 0 * eE 1 * eE 2 * eE 3) := by rw [heSw 2 1]; noncomm_ring
  have h1203 : (eE 1 * eE 2) * (eE 0 * eE 3) = volE := by
    dsimp only [volE]
    calc eE 1 * eE 2 * (eE 0 * eE 3) = eE 1 * (eE 2 * eE 0) * eE 3 := by simp only [mul_assoc]
      _ = -(eE 1 * eE 0 * eE 2 * eE 3) := by rw [heSw 2 0]; noncomm_ring
      _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [heSw 1 0]; noncomm_ring
  have hvol1 : intE2 volE = 1 := by
    have heE_mul : ∀ (k : Fin 4) (y : CohE) (S : Finset (Fin 4)),
        extCoord 4 (eE k * y) S =
          if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 4 y (S.erase k) else 0 := by
      intro k y S
      have hr : extRep 4 (eE k) = extMulOp 4 k := by
        dsimp only [extRep, eE]; rw [ExteriorAlgebra.lift_ι_apply]
        dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single k]; · simp
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, mul_apply_eq_comp, hr]; rfl
    change extCoord 4 (eE 0 * eE 1 * eE 2 * eE 3) Finset.univ = 1
    rw [mul_assoc (eE 0), mul_assoc (eE 0), mul_assoc (eE 1), heE_mul]
    simp only [show (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) by decide, ↓reduceIte, heE_mul,
      show (1 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 0 by decide,
      show (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 by decide]
    have hc0 : ((Finset.univ : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
    have hc1 : (((Finset.univ : Finset (Fin 4)).erase 0).filter (· < 1)).card = 0 := by decide
    have hc2 : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).filter (· < 2)).card = 0 := by
      decide
    have hc3 : (((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).filter
        (· < 3)).card = 0 := by decide
    have he : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).erase 3 = ∅ := by decide
    have h1 : extCoord 4 (1 : CohE) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    have hlast : extCoord 4 (eE 3) ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2) =
        1 := by
      rw [← mul_one (eE 3), heE_mul]
      simp only [show (3 : Fin 4) ∈ (((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2 by
        decide, ↓reduceIte, hc3, he, h1]; norm_num
    rw [hc0, hc1, hc2, hlast]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvol1⟩
  · dsimp only [omE]; rw [sq, add_mul, mul_add, mul_add, hpairSq, hpairSq, heComm 2 3 0 1, h0123]
    rw [two_smul]; abel
  · dsimp only [lorE1]; rw [sq, sub_mul, mul_sub, mul_sub, hpairSq, hpairSq, heComm 2 3 0 1, h0123]
    rw [neg_smul, two_smul]; abel
  · dsimp only [lorE2, reG25E]
    rw [sq, add_mul, mul_add, mul_add, hpairSq, hpairSq, heComm 1 3 0 2, h0213, neg_smul, two_smul]
    abel
  · dsimp only [lorE3, imG25E]
    rw [sq, sub_mul, mul_sub, mul_sub, hpairSq, hpairSq, heComm 0 3 1 2, h1203, neg_smul, two_smul]
    abel
  · dsimp only [omE, lorE1]
    rw [add_mul, mul_sub, mul_sub, hpairSq, hpairSq, heComm 2 3 0 1]; abel
  · dsimp only [omE, lorE2, reG25E]
    have h1 : (eE 0 * eE 1) * (eE 0 * eE 2) = 0 := hrep 0 1 2
    have h2 : (eE 0 * eE 1) * (eE 1 * eE 3) = 0 := hrep3 0 1 3
    have h3 : (eE 2 * eE 3) * (eE 0 * eE 2) = 0 := by rw [heComm 2 3 0 2, hrep3 0 2 3]
    have h4 : (eE 2 * eE 3) * (eE 1 * eE 3) = 0 := hrep2 2 3 1
    rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]; abel
  · dsimp only [omE, lorE3, imG25E]
    have h1 : (eE 0 * eE 1) * (eE 1 * eE 2) = 0 := hrep3 0 1 2
    have h2 : (eE 0 * eE 1) * (eE 0 * eE 3) = 0 := hrep 0 1 3
    have h3 : (eE 2 * eE 3) * (eE 1 * eE 2) = 0 := by rw [heComm 2 3 1 2, hrep3 1 2 3]
    have h4 : (eE 2 * eE 3) * (eE 0 * eE 3) = 0 := hrep2 2 3 0
    rw [add_mul, mul_sub, mul_sub, h1, h2, h3, h4]; abel
  · dsimp only [lorE1, lorE2, reG25E]
    have h1 : (eE 0 * eE 1) * (eE 0 * eE 2) = 0 := hrep 0 1 2
    have h2 : (eE 0 * eE 1) * (eE 1 * eE 3) = 0 := hrep3 0 1 3
    have h3 : (eE 2 * eE 3) * (eE 0 * eE 2) = 0 := by rw [heComm 2 3 0 2, hrep3 0 2 3]
    have h4 : (eE 2 * eE 3) * (eE 1 * eE 3) = 0 := hrep2 2 3 1
    rw [sub_mul, mul_add, mul_add, h1, h2, h3, h4]; abel
  · dsimp only [lorE1, lorE3, imG25E]
    have h1 : (eE 0 * eE 1) * (eE 1 * eE 2) = 0 := hrep3 0 1 2
    have h2 : (eE 0 * eE 1) * (eE 0 * eE 3) = 0 := hrep 0 1 3
    have h3 : (eE 2 * eE 3) * (eE 1 * eE 2) = 0 := by rw [heComm 2 3 1 2, hrep3 1 2 3]
    have h4 : (eE 2 * eE 3) * (eE 0 * eE 3) = 0 := hrep2 2 3 0
    rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]; abel
  · dsimp only [lorE2, lorE3, reG25E, imG25E]
    have h1 : (eE 0 * eE 2) * (eE 1 * eE 2) = 0 := hrep2 0 2 1
    have h2 : (eE 0 * eE 2) * (eE 0 * eE 3) = 0 := hrep 0 2 3
    have h3 : (eE 1 * eE 3) * (eE 1 * eE 2) = 0 := hrep 1 3 2
    have h4 : (eE 1 * eE 3) * (eE 0 * eE 3) = 0 := hrep2 1 3 0
    rw [add_mul, mul_sub, mul_sub, h1, h2, h3, h4]; abel

/-- Complexified `3 × 3` matrix multiplication (`M₁, M₂ : Matrix (Fin 3) (Fin 3) (R × R)`). -/
def cMat3Mul {R : Type*} [CommRing R] (M N : Matrix (Fin 3) (Fin 3) (R × R)) :
    Matrix (Fin 3) (Fin 3) (R × R) :=
  fun i j ↦
    (∑ k : Fin 3, ((M i k).1 * (N k j).1 - (M i k).2 * (N k j).2),
     ∑ k : Fin 3, ((M i k).1 * (N k j).2 + (M i k).2 * (N k j).1))

/-- `n`-th power of a complexified `3 × 3` matrix (`cMat3Pow M n`). -/
def cMat3Pow {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (R × R)) :
    ℕ → Matrix (Fin 3) (Fin 3) (R × R)
  | 0 => fun i j ↦ if i = j then (1, 0) else (0, 0)
  | n + 1 => cMat3Mul (cMat3Pow M n) M

/-- Trace of a complexified `3 × 3` matrix (`(Re tr, Im tr)`). -/
def cMat3Trace {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (R × R)) : R × R :=
  (∑ i : Fin 3, (M i i).1, ∑ i : Fin 3, (M i i).2)

/-- Rank-3 quaternionic–Lorentzian Hermitian matrix over an abstract commutative ring `R`. -/
def rank3LorentzMatrix {R : Type*} [CommRing R] (x y z e1 e2 e3 : R) :
    Matrix (Fin 3) (Fin 3) (R × R) :=
  !![(z + e1, 0),  (x, -y),       (e2, 0);
     (x, y),       (-z + e1, 0),  (e3, 0);
     (e2, 0),      (e3, 0),       (-2 * e1, 0)]

/-- **POLYMORPHIC RANK-3 LORENTZIAN POWER-TRACE THEOREM (`rank3LorentzMatrix_exact_traces`)**:
Over any commutative `ℚ`-algebra `R`, for any `(x, y, z, e₁, e₂, e₃)` satisfying the Lorentzian
relations (`e₁² = e₂² = e₃² = -2v`, `e_j e_k = 0`, `e_j v = 0`, `v² = 0`) and `x² + y² + z² = s`,
**ALL 6 POWER TRACES** of `M = rank3LorentzMatrix x y z e₁ e₂ e₃` are real (`Im = 0`)
and satisfy the exact closed-form formulas:
`tr(M¹) = 0`, `tr(M²) = 2s - 20v`, `tr(M³) = 6 s e₁`, `tr(M⁴) = 2 s² - 40 s v`,
`tr(M⁵) = 10 s² e₁`, `tr(M⁶) = 2 s³ - 84 s² v`! -/
private lemma rank3LorentzMatrix_exact_traces {R : Type*} [CommRing R]
    (x y z e1 e2 e3 v s : R)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = s)
    (he1 : e1 ^ 2 = -2 * v) (he2 : e2 ^ 2 = -2 * v) (he3 : e3 ^ 2 = -2 * v)
    (h12 : e1 * e2 = 0) (h13 : e1 * e3 = 0) (h23 : e2 * e3 = 0)
    (hv1 : v * e1 = 0) (hv2 : v * e2 = 0) (hv3 : v * e3 = 0) (hv2' : v ^ 2 = 0) :
    let M := rank3LorentzMatrix x y z e1 e2 e3
    cMat3Trace (cMat3Pow M 1) = (0, 0) ∧
    cMat3Trace (cMat3Pow M 2) = (2 * s - 20 * v, 0) ∧
    cMat3Trace (cMat3Pow M 3) = (6 * s * e1, 0) ∧
    cMat3Trace (cMat3Pow M 4) = (2 * s ^ 2 - 40 * s * v, 0) ∧
    cMat3Trace (cMat3Pow M 5) = (10 * s ^ 2 * e1, 0) ∧
    cMat3Trace (cMat3Pow M 6) = (2 * s ^ 3 - 84 * s ^ 2 * v, 0) := by
  intro M
  have hfin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ i, P i := by
    intro P h0 h1 h2 i; fin_cases i; exacts [h0, h1, h2]
  have hM1 : cMat3Pow M 1 = M := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [cMat3Pow, cMat3Mul, M, rank3LorentzMatrix, Fin.sum_univ_three]
  -- Exact simplified matrix `M²`:
  let M2 : Matrix (Fin 3) (Fin 3) (R × R) :=
    !![(s - 4 * v + 2 * z * e1, 0),   (2 * x * e1, -2 * y * e1),   (z * e2 + x * e3, -y * e3);
       (2 * x * e1, 2 * y * e1),      (s - 4 * v - 2 * z * e1, 0), (x * e2 - z * e3, y * e2);
       (z * e2 + x * e3, y * e3),     (x * e2 - z * e3, -y * e2),  (-12 * v, 0)]
  have hM2 : cMat3Pow M 2 = M2 := by
    change cMat3Mul (cMat3Pow M 1) M = M2
    rw [hM1]
    apply Matrix.ext; intro i j
    refine hfin3 (fun a ↦ cMat3Mul M M a j = M2 a j) ?_ ?_ ?_ i <;>
      refine hfin3 (fun b ↦ cMat3Mul M M _ b = M2 _ b) ?_ ?_ ?_ j <;>
      ext <;> dsimp only [cMat3Mul, M, M2, rank3LorentzMatrix] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.vecHead]
    · linear_combination hs + he1 + he2
    · ring
    · linear_combination h23
    · ring
    · linear_combination -h12
    · ring
    · linear_combination h23
    · ring
    · linear_combination hs + he1 + he3
    · ring
    · linear_combination -h13
    · ring
    · linear_combination -h12
    · ring
    · linear_combination -h13
    · ring
    · linear_combination 4 * he1 + he2 + he3
    · ring
  -- Exact simplified matrix `M³`:
  let M3 : Matrix (Fin 3) (Fin 3) (R × R) :=
    !![(z * (s - 10 * v) + 3 * s * e1, 0),  (x * (s - 10 * v), -y * (s - 10 * v)), (s * e2, 0);
       (x * (s - 10 * v), y * (s - 10 * v)), (-z * (s - 10 * v) + 3 * s * e1, 0),  (s * e3, 0);
       (s * e2, 0),                         (s * e3, 0),                           (0, 0)]
  have hM3 : cMat3Pow M 3 = M3 := by
    change cMat3Mul (cMat3Pow M 2) M = M3
    rw [hM2]
    apply Matrix.ext; intro i j
    refine hfin3 (fun a ↦ cMat3Mul M2 M a j = M3 a j) ?_ ?_ ?_ i <;>
      refine hfin3 (fun b ↦ cMat3Mul M2 M _ b = M3 _ b) ?_ ?_ ?_ j <;>
      ext <;> dsimp only [cMat3Mul, M, M2, M3, rank3LorentzMatrix] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.vecHead]
    · linear_combination 2 * e1 * hs + 2 * z * he1 + z * he2 + x * h23 - 4 * hv1
    · linear_combination -y * h23
    · linear_combination 2 * x * he1 + x * he3 + z * h23
    · linear_combination -2 * y * he1 - y * he3
    · linear_combination -4 * hv2
    · ring
    · linear_combination 2 * x * he1 + x * he2 - z * h23
    · linear_combination 2 * y * he1 + y * he2
    · linear_combination 2 * e1 * hs - 2 * z * he1 - z * he3 + x * h23 - 4 * hv1
    · linear_combination y * h23
    · linear_combination -4 * hv3
    · ring
    · linear_combination e2 * hs - 12 * hv2 + z * h12 + x * h13
    · linear_combination y * h13
    · linear_combination e3 * hs - 12 * hv3 + x * h12 - z * h13
    · linear_combination -y * h12
    · linear_combination z * he2 - z * he3 + 2 * x * h23 + 24 * hv1
    · ring
  -- Exact simplified matrix `M⁴`:
  let M4 : Matrix (Fin 3) (Fin 3) (R × R) :=
    !![(s ^ 2 - 18 * s * v + 4 * s * z * e1, 0),
       (4 * s * x * e1, -4 * s * y * e1),
       (s * (z * e2 + x * e3), -s * y * e3);
       (4 * s * x * e1, 4 * s * y * e1),
       (s ^ 2 - 18 * s * v - 4 * s * z * e1, 0),
       (s * (x * e2 - z * e3), s * y * e2);
       (s * (z * e2 + x * e3), s * y * e3),
       (s * (x * e2 - z * e3), -s * y * e2),
       (-4 * s * v, 0)]
  have hM4 : cMat3Pow M 4 = M4 := by
    change cMat3Mul (cMat3Pow M 3) M = M4
    rw [hM3]
    apply Matrix.ext; intro i j
    refine hfin3 (fun a ↦ cMat3Mul M3 M a j = M4 a j) ?_ ?_ ?_ i <;>
      refine hfin3 (fun b ↦ cMat3Mul M3 M _ b = M4 _ b) ?_ ?_ ?_ j <;>
      ext <;> dsimp only [cMat3Mul, M, M3, M4, rank3LorentzMatrix] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.vecHead]
    · linear_combination (s - 10 * v) * hs + 3 * s * he1 + s * he2 - 10 * z * hv1
    · ring
    · linear_combination s * h23 - 10 * x * hv1
    · linear_combination 10 * y * hv1
    · linear_combination -10 * z * hv2 - 10 * x * hv3 + s * h12
    · linear_combination 10 * y * hv3
    · linear_combination s * h23 - 10 * x * hv1
    · linear_combination -10 * y * hv1
    · linear_combination (s - 10 * v) * hs + 3 * s * he1 + s * he3 + 10 * z * hv1
    · ring
    · linear_combination -10 * x * hv2 + 10 * z * hv3 + s * h13
    · linear_combination -10 * y * hv2
    · linear_combination s * h12
    · ring
    · linear_combination s * h13
    · ring
    · linear_combination s * he2 + s * he3
    · ring
  -- Exact simplified matrix `M⁵` (for the trace, directly `cMat3Mul M4 M`):
  have htr1 : cMat3Trace (cMat3Pow M 1) = (0, 0) := by
    rw [hM1]; ext <;> simp [cMat3Trace, M, rank3LorentzMatrix, Fin.sum_univ_three]; ring
  have htr2 : cMat3Trace (cMat3Pow M 2) = (2 * s - 20 * v, 0) := by
    rw [hM2]; ext <;> simp [cMat3Trace, M2, Fin.sum_univ_three]; ring
  have htr3 : cMat3Trace (cMat3Pow M 3) = (6 * s * e1, 0) := by
    rw [hM3]; ext <;> simp [cMat3Trace, M3, Fin.sum_univ_three]; ring
  have htr4 : cMat3Trace (cMat3Pow M 4) = (2 * s ^ 2 - 40 * s * v, 0) := by
    rw [hM4]; ext <;> simp [cMat3Trace, M4, Fin.sum_univ_three]; ring
  have htr5 : cMat3Trace (cMat3Pow M 5) = (10 * s ^ 2 * e1, 0) := by
    change cMat3Trace (cMat3Mul (cMat3Pow M 4) M) = (10 * s ^ 2 * e1, 0)
    rw [hM4]
    ext <;> dsimp only [cMat3Trace, cMat3Mul, M4, M, rank3LorentzMatrix] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.vecHead]
    · linear_combination 8 * e1 * s * hs + 2 * z * s * he2 - 2 * z * s * he3 +
        4 * x * s * h23 - 28 * s * hv1
    · ring
  have hM5_eq_M4M : cMat3Pow M 6 = cMat3Mul M4 M2 := by
    have hassoc : ∀ A B C : Matrix (Fin 3) (Fin 3) (R × R),
        cMat3Mul (cMat3Mul A B) C = cMat3Mul A (cMat3Mul B C) := by
      intro A B C
      ext i j <;> dsimp only [cMat3Mul] <;> simp only [Fin.sum_univ_three] <;> ring
    have hMM : cMat3Mul M M = M2 := by
      calc cMat3Mul M M = cMat3Mul (cMat3Pow M 1) M := by rw [hM1]
        _ = M2 := hM2
    change cMat3Mul (cMat3Mul (cMat3Pow M 4) M) M = cMat3Mul M4 M2
    rw [hassoc, hM4, hMM]
  have htr6 : cMat3Trace (cMat3Pow M 6) = (2 * s ^ 3 - 84 * s ^ 2 * v, 0) := by
    rw [hM5_eq_M4M]
    ext <;> dsimp only [cMat3Trace, cMat3Mul, M4, M2] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.vecHead]
    · linear_combination 16 * s * (x ^ 2 + y ^ 2 + z ^ 2) * he1 +
        2 * s * (x ^ 2 + y ^ 2 + z ^ 2) * (he2 + he3) - 40 * s * v * hs + 192 * s * hv2'
    · ring
  exact ⟨htr1, htr2, htr3, htr4, htr5, htr6⟩

lemma pullA_quat1_mem_even :
    pullA quatX1A ∈ evenSubalgebra 12 ∧ pullA quatY1A ∈ evenSubalgebra 12 ∧
    pullA quatZ1A ∈ evenSubalgebra 12 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add, map_add]
    exact add_mem (add_mem (pullA_eA_mul_mem_even 0 4) (pullA_eA_mul_mem_even 1 5))
      (add_mem (pullA_eA_mul_mem_even 2 6) (pullA_eA_mul_mem_even 3 7))
  · dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add, map_sub, map_add]
    exact sub_mem (add_mem (pullA_eA_mul_mem_even 0 6) (pullA_eA_mul_mem_even 1 7))
      (add_mem (pullA_eA_mul_mem_even 2 4) (pullA_eA_mul_mem_even 3 5))
  · dsimp only [quatZ1A]; rw [map_add]
    exact add_mem pullA_kChargeZero_mem_even.1 pullA_kChargeZero_mem_even.2.2.1

lemma pullE_lor_mem_even :
    pullE lorE1 ∈ evenSubalgebra 12 ∧ pullE lorE2 ∈ evenSubalgebra 12 ∧
    pullE lorE3 ∈ evenSubalgebra 12 ∧ pullE volE ∈ evenSubalgebra 12 := by
  refine ⟨?_, pullE_reG25E_mem_even, pullE_imG25E_mem_even, ?_⟩
  · dsimp only [lorE1]; rw [map_sub]
    exact sub_mem (pullE_eE_mul_mem_even 0 1) (pullE_eE_mul_mem_even 2 3)
  · dsimp only [volE]; rw [mul_assoc (eE 0 * eE 1) (eE 2) (eE 3), map_mul]
    exact mul_mem (pullE_eE_mul_mem_even 0 1) (pullE_eE_mul_mem_even 2 3)

/-- **PHASE 50A RANK-3 LORENTZIAN 6-FOLD CURVATURE LIFT `Ω₃` (`weilSixfoldRank3Omega`)**:
Explicit Hermitian traceless `3 × 3` curvature matrix on `B_t = A_t × E²` (`r = 3 ∈ {3, 4, 5}`)! -/
def weilSixfoldRank3Omega : Matrix (Fin 3) (Fin 3) (EvenCohB × EvenCohB) :=
  let : CommRing EvenCohB := evenSubalgebraCommRing 12
  rank3LorentzMatrix
    ⟨pullA quatX1A, pullA_quat1_mem_even.1⟩
    ⟨pullA quatY1A, pullA_quat1_mem_even.2.1⟩
    ⟨pullA quatZ1A, pullA_quat1_mem_even.2.2⟩
    ⟨pullE lorE1, pullE_lor_mem_even.1⟩
    ⟨pullE lorE2, pullE_lor_mem_even.2.1⟩
    ⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩

private lemma volA_mul_volE_eq_volB :
    pullA (wA50 0 * wA50 1 * wA50 2 * wA50 3) * pullE volE = volB := by
  dsimp only [wA50, volE, volB, wB]
  simp only [map_mul, pullA_eA, pullE_eE, mul_assoc]
  rfl

private lemma kahlerA1_pow_four_eq_24_volA :
    (kahlerA 1) ^ 4 = (24 : ℚ) • (wA50 0 * wA50 1 * wA50 2 * wA50 3) := by
  let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
  let x : Fin 4 → evenSubalgebra 8 := fun k ↦ ⟨wA50 k, Algebra.subset_adjoin ⟨_, _, rfl⟩⟩
  have hx2 : ∀ k : Fin 4, x k ^ 2 = 0 := fun k ↦ Subtype.ext (by rw [sq]; exact wA50_sq_zero k)
  have hev : (x 0 + x 1 + x 2 + x 3) ^ 4 = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by
    have hsq : (x 0 + x 1 + x 2 + x 3) ^ 2 =
        2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) := by
      linear_combination hx2 0 + hx2 1 + hx2 2 + hx2 3
    calc (x 0 + x 1 + x 2 + x 3) ^ 4
        = ((x 0 + x 1 + x 2 + x 3) ^ 2) ^ 2 := by ring
      _ = (2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
            x 1 * x 2 + x 1 * x 3 + x 2 * x 3)) ^ 2 := by rw [hsq]
      _ = 24 * (x 0 * x 1 * x 2 * x 3) := by
          linear_combination
            4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 1 * x 2 + 2 * x 1 * x 3 +
              2 * x 2 * x 3) * hx2 0 +
            4 * (x 2 ^ 2 + x 3 ^ 2 + 2 * x 2 * x 3 + 2 * x 0 * x 2 + 2 * x 0 * x 3) * hx2 1 +
            4 * (x 3 ^ 2 + 2 * x 0 * x 3 + 2 * x 1 * x 3 + 2 * x 0 * x 1) * hx2 2 +
            4 * (2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2) * hx2 3
      _ = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by rw [Algebra.smul_def, map_ofNat]
  have hv := congrArg Subtype.val hev
  rw [kahlerA_eq_wA50 1, inv_one, one_smul]; exact hv

private lemma volE_mul_eE_eq_zero (k : Fin 4) : volE * eE k = 0 := by
  have heSq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have heSw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  dsimp only [volE]
  rcases k with ⟨n, hn⟩
  interval_cases n
  · rw [show (⟨0, hn⟩ : Fin 4) = 0 from rfl]
    have h20 := heSw 2 0
    have h10 := heSw 1 0
    calc eE 0 * eE 1 * eE 2 * eE 3 * eE 0
        = -(eE 0 * eE 1 * eE 2 * (eE 0 * eE 3)) := by rw [mul_assoc, heSw 3 0]; noncomm_ring
      _ = -(eE 0 * eE 1 * (eE 2 * eE 0) * eE 3) := by simp only [mul_assoc]
      _ = eE 0 * eE 1 * (eE 0 * eE 2) * eE 3 := by rw [h20]; noncomm_ring
      _ = eE 0 * (eE 1 * eE 0) * eE 2 * eE 3 := by simp only [mul_assoc]
      _ = -(eE 0 * (eE 0 * eE 1) * eE 2 * eE 3) := by rw [h10]; noncomm_ring
      _ = 0 := by simp only [← mul_assoc, heSq 0, zero_mul, neg_zero]
  · rw [show (⟨1, hn⟩ : Fin 4) = 1 from rfl]
    calc eE 0 * eE 1 * eE 2 * eE 3 * eE 1
        = -(eE 0 * eE 1 * (eE 2 * eE 1) * eE 3) := by rw [mul_assoc, heSw 3 1]; noncomm_ring
      _ = eE 0 * (eE 1 * eE 1) * eE 2 * eE 3 := by rw [heSw 2 1]; noncomm_ring
      _ = 0 := by rw [heSq 1, mul_zero, zero_mul, zero_mul]
  · rw [show (⟨2, hn⟩ : Fin 4) = 2 from rfl]
    calc eE 0 * eE 1 * eE 2 * eE 3 * eE 2
        = -(eE 0 * eE 1 * (eE 2 * eE 2) * eE 3) := by rw [mul_assoc, heSw 3 2]; noncomm_ring
      _ = 0 := by rw [heSq 2, mul_zero, zero_mul, neg_zero]
  · rw [show (⟨3, hn⟩ : Fin 4) = 3 from rfl, mul_assoc, heSq 3, mul_zero]

private lemma volE_mul_eE_pair (i j : Fin 4) : volE * (eE i * eE j) = 0 := by
  rw [← mul_assoc, volE_mul_eE_eq_zero i, zero_mul]

private lemma volE_mul_volE : volE * volE = 0 := by
  have h : volE * volE = (volE * eE 0) * (eE 1 * eE 2 * eE 3) := by
    dsimp only [volE]; simp only [mul_assoc]
  rw [h, volE_mul_eE_eq_zero 0, zero_mul]

private lemma intB_volB50 : intB volB = 1 := by
  have heB_mul : ∀ (k : Fin 12) (y : CohB) (S : Finset (Fin 12)),
      extCoord 12 (eB k * y) S =
        if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 12 y (S.erase k) else 0 := by
    intro k y S
    dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, mul_apply_eq_comp, extRep_eB_single]; rfl
  have hstep : ∀ (k : Fin 12) (y : CohB) (S : Finset (Fin 12)),
      k ∈ S → (S.filter (· < k)).card = 0 →
      extCoord 12 (eB k * y) S = extCoord 12 y (S.erase k) := by
    intro k y S hk hc; rw [heB_mul, ite_eq_left_of_eq_true _ _ (eq_true hk), hc, pow_zero, one_mul]
  dsimp only [volB, wB]
  change extCoord 12 (((((eB 0 * eB 1) * (eB 2 * eB 3)) * (eB 4 * eB 5)) * (eB 6 * eB 7)) *
    (eB 8 * eB 9) * (eB 10 * eB 11)) Finset.univ = 1
  simp only [mul_assoc]
  rw [hstep 0 _ _ (by decide) (by decide), hstep 1 _ _ (by decide) (by decide),
    hstep 2 _ _ (by decide) (by decide), hstep 3 _ _ (by decide) (by decide),
    hstep 4 _ _ (by decide) (by decide), hstep 5 _ _ (by decide) (by decide),
    hstep 6 _ _ (by decide) (by decide), hstep 7 _ _ (by decide) (by decide),
    hstep 8 _ _ (by decide) (by decide), hstep 9 _ _ (by decide) (by decide),
    hstep 10 _ _ (by decide) (by decide), ← mul_one (eB 11),
    hstep 11 _ _ (by decide) (by decide)]
  rw [show ((((((((((((Finset.univ : Finset (Fin 12)).erase 0).erase 1).erase 2).erase 3).erase
    4).erase 5).erase 6).erase 7).erase 8).erase 9).erase 10).erase 11 = ∅ by decide]
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_one, one_apply_eq_self]; simp

private lemma kahlerA1_pow_five_eq_zero : (kahlerA 1) ^ 5 = 0 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, kahlerA1_pow_four_eq_24_volA, smul_mul_assoc]
  have hw0 : ∀ k : Fin 4, (wA50 0 * wA50 1 * wA50 2 * wA50 3) * wA50 k = 0 := fun k ↦ by
    rcases k with ⟨n, hn⟩
    interval_cases n
    · rw [show (⟨0, hn⟩ : Fin 4) = 0 from rfl]
      calc wA50 0 * wA50 1 * wA50 2 * wA50 3 * wA50 0
          = wA50 0 * wA50 1 * wA50 2 * (wA50 0 * wA50 3) := by rw [mul_assoc, wA50_comm 3 0]
        _ = wA50 0 * wA50 1 * (wA50 0 * wA50 2) * wA50 3 := by
            simp only [mul_assoc]; rw [← mul_assoc (wA50 2), wA50_comm 2 0, mul_assoc]
        _ = wA50 0 * (wA50 0 * wA50 1) * wA50 2 * wA50 3 := by
            simp only [mul_assoc]; rw [← mul_assoc (wA50 1), wA50_comm 1 0, mul_assoc]
        _ = 0 := by simp only [← mul_assoc, wA50_sq_zero 0, zero_mul]
    · rw [show (⟨1, hn⟩ : Fin 4) = 1 from rfl]
      calc wA50 0 * wA50 1 * wA50 2 * wA50 3 * wA50 1
          = wA50 0 * wA50 1 * wA50 2 * (wA50 1 * wA50 3) := by rw [mul_assoc, wA50_comm 3 1]
        _ = wA50 0 * (wA50 1 * wA50 1) * wA50 2 * wA50 3 := by
            simp only [mul_assoc]; rw [← mul_assoc (wA50 2), wA50_comm 2 1]; simp only [mul_assoc]
        _ = 0 := by rw [wA50_sq_zero 1, mul_zero, zero_mul, zero_mul]
    · rw [show (⟨2, hn⟩ : Fin 4) = 2 from rfl]
      calc wA50 0 * wA50 1 * wA50 2 * wA50 3 * wA50 2
          = wA50 0 * wA50 1 * (wA50 2 * wA50 2) * wA50 3 := by
              rw [mul_assoc, wA50_comm 3 2, ← mul_assoc, mul_assoc (wA50 0 * wA50 1)]
        _ = 0 := by rw [wA50_sq_zero 2, mul_zero, zero_mul]
    · rw [show (⟨3, hn⟩ : Fin 4) = 3 from rfl, mul_assoc, wA50_sq_zero 3, mul_zero]
  rw [kahlerA_eq_wA50 1]
  simp only [mul_add, mul_smul_comm, hw0, smul_zero, add_zero]

/-- **EXACT POWER TRACES OF THE RANK-3 LORENTZIAN 6-FOLD `Ω₃`
(`weilSixfold_rank3_lorentzian_lift_exact_traces`)**:
For `Ω₃ = weilSixfoldRank3Omega` (`r = 3 ∈ {3, 4, 5}`) on `B_t = A_t × E²`, the imaginary parts
of the 6 power traces are **0**, and their real parts satisfy the exact closed-form formulas
with `S₁ = -Ω_A² - 2·weilReA`:
- `tr(Ω₃¹) = 0`,
- `tr(Ω₃²) = 2·pullA(S₁) - 20·pullE(volE)`,
- `tr(Ω₃³) = 6·pullA(S₁)·pullE(lorE1)`,
- `tr(Ω₃⁴) = 2·pullA(S₁²) - 40·pullA(S₁)·pullE(volE)`,
- `tr(Ω₃⁵) = 10·pullA(S₁²)·pullE(lorE1)`,
- `tr(Ω₃⁶) = -84·pullA(S₁²)·pullE(volE)`! -/
theorem weilSixfold_rank3_lorentzian_lift_exact_traces :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let s1 : EvenCohB := ⟨pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2), by
      simp only [map_add, map_pow]
      exact add_mem
        (add_mem (pow_mem pullA_quat1_mem_even.1 2) (pow_mem pullA_quat1_mem_even.2.1 2))
        (pow_mem pullA_quat1_mem_even.2.2 2)⟩
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_mem_even.2.2.2⟩
    let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_mem_even.1⟩
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 1) = (0, 0) ∧
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 2) = (2 * s1 - 20 * vE, 0) ∧
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 3) = (6 * s1 * e1, 0) ∧
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 4) = (2 * s1 ^ 2 - 40 * s1 * vE, 0) ∧
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 5) = (10 * s1 ^ 2 * e1, 0) ∧
    cMat3Trace (cMat3Pow weilSixfoldRank3Omega 6) = (-84 * s1 ^ 2 * vE, 0) := by
  intro _ s1 vE e1
  have hL := e2_lorentzian_orthogonal_triple
  have hS := weilFourfold_hyperholomorphic_real_weilRe_exact
  have hs_eq : (⟨pullA quatX1A, pullA_quat1_mem_even.1⟩ : EvenCohB) ^ 2 +
      ⟨pullA quatY1A, pullA_quat1_mem_even.2.1⟩ ^ 2 +
      ⟨pullA quatZ1A, pullA_quat1_mem_even.2.2⟩ ^ 2 = s1 := by
    apply Subtype.ext; simp [s1]
  have he1 : e1 ^ 2 = -2 * vE := by
    apply Subtype.ext
    change pullE lorE1 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  have he2 : (⟨pullE lorE2, pullE_lor_mem_even.2.1⟩ : EvenCohB) ^ 2 = -2 * vE := by
    apply Subtype.ext
    change pullE lorE2 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  have he3 : (⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩ : EvenCohB) ^ 2 = -2 * vE := by
    apply Subtype.ext
    change pullE lorE3 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.2.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  have h12 : e1 * ⟨pullE lorE2, pullE_lor_mem_even.2.1⟩ = 0 := by
    apply Subtype.ext; change pullE lorE1 * pullE lorE2 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.1, map_zero]
  have h13 : e1 * ⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩ = 0 := by
    apply Subtype.ext; change pullE lorE1 * pullE lorE3 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.2.1, map_zero]
  have h23 : (⟨pullE lorE2, pullE_lor_mem_even.2.1⟩ : EvenCohB) *
      ⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩ = 0 := by
    apply Subtype.ext; change pullE lorE2 * pullE lorE3 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.2.2.1, map_zero]
  have hv1 : vE * e1 = 0 := by
    apply Subtype.ext; change pullE volE * pullE lorE1 = 0
    rw [← map_mul]; dsimp only [lorE1]
    rw [mul_sub, volE_mul_eE_pair 0 1, volE_mul_eE_pair 2 3, sub_self, map_zero]
  have hv2 : vE * ⟨pullE lorE2, pullE_lor_mem_even.2.1⟩ = 0 := by
    apply Subtype.ext; change pullE volE * pullE lorE2 = 0
    rw [← map_mul]; dsimp only [lorE2, reG25E]
    rw [mul_add, volE_mul_eE_pair 0 2, volE_mul_eE_pair 1 3, add_zero, map_zero]
  have hv3 : vE * ⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩ = 0 := by
    apply Subtype.ext; change pullE volE * pullE lorE3 = 0
    rw [← map_mul]; dsimp only [lorE3, imG25E]
    rw [mul_sub, volE_mul_eE_pair 1 2, volE_mul_eE_pair 0 3, sub_self, map_zero]
  have hv2' : vE ^ 2 = 0 := by
    apply Subtype.ext; change pullE volE ^ 2 = 0
    rw [sq, ← map_mul, volE_mul_volE, map_zero]
  have hmain := rank3LorentzMatrix_exact_traces (R := EvenCohB)
    ⟨pullA quatX1A, pullA_quat1_mem_even.1⟩
    ⟨pullA quatY1A, pullA_quat1_mem_even.2.1⟩
    ⟨pullA quatZ1A, pullA_quat1_mem_even.2.2⟩
    e1 ⟨pullE lorE2, pullE_lor_mem_even.2.1⟩ ⟨pullE lorE3, pullE_lor_mem_even.2.2.1⟩
    vE s1 hs_eq he1 he2 he3 h12 h13 h23 hv1 hv2 hv3 hv2'
  have hs3 : s1 ^ 3 = 0 := by
    apply Subtype.ext
    change (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2)) ^ 3 = 0
    rw [← map_pow, pow_succ, hS.2.1, hS.1, smul_mul_assoc, mul_sub, mul_neg, mul_smul_comm]
    have hk6 : (kahlerA 1) ^ 4 * (kahlerA 1) ^ 2 = 0 := by
      rw [sq, ← mul_assoc, ← pow_succ, kahlerA1_pow_five_eq_zero, zero_mul]
    have hkw : (kahlerA 1) ^ 4 * weilReA = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, mul_assoc,
        (su22_weilFourfold_exact_identities.1 1).1, mul_zero]
    rw [hk6, hkw, neg_zero, smul_zero, sub_self, smul_zero, map_zero]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, ?_⟩
  dsimp only [weilSixfoldRank3Omega]
  rw [hmain.2.2.2.2.2, hs3, mul_zero, zero_sub]
  congr 1; ring

/-- **`Ω₃` IS `100%` `SU(2,2)`-INVARIANT, WEIL-ACTIVE, AND HAS NEGATIVE EULER CHARACTERISTIC
(`weilSixfold_rank3_lorentzian_lift_su22_invariant_and_neg_euler`)**:
For the rank-3 Lorentzian 6-fold curvature lift `Ω₃` with `r = 3` (in the open window `r ∈ {3, 4, 5}`!):
1. The real parts of all 6 power traces lie in **`su22FullHorizontalAlgebra 1`** (`100%` `SU(2,2)`-invariant!)
   and their imaginary parts are `0`,
2. `ch₂` (`-2•weilReA`), `ch₃` (`-2•weilReA * lorE1`), and `ch₄` (`(10/3)•weilReA * volE`)
   carry nonzero Weil components (pure `S₁` via `contractE2`, and `intB(ch₂ · pullA(w_re)·volE) = -16`),
3. The HRR Euler characteristic is **`χ(Ω₃) = 6·intB(ch₆) + 2·intB(ch₂·ch₄) - intB(ch₃²) = -1036 / 5 < 0`**
   (and integer `-3237500 < 0` at scale `5 • Ω₃`) — breaking Phase 50A's rank-2 Abelian 4-fold `χ > 0`
   wall via `r = 3` and Lorentzian `(1, 3)` signature! -/
theorem weilSixfold_rank3_lorentzian_lift_su22_invariant_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 6)).1
    let χ : ℚ := 6 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    (contractE2 ch2.val volE = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilReA) ∧
    (intB (ch2.val * (pullA weilReA * pullE volE)) = -16) ∧
    (χ = -1036 / 5 ∧ χ < 0 ∧ (5 : ℚ) ^ 6 * χ = -3237500) := by
  intro _ ch2 ch3 ch4 ch5 ch6 χ
  have htr := weilSixfold_rank3_lorentzian_lift_exact_traces
  have hS := weilFourfold_hyperholomorphic_real_weilRe_exact
  have hL := e2_lorentzian_orthogonal_triple
  let s1 : EvenCohB := ⟨pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2), by
    simp only [map_add, map_pow]
    exact add_mem (add_mem (pow_mem pullA_quat1_mem_even.1 2) (pow_mem pullA_quat1_mem_even.2.1 2))
      (pow_mem pullA_quat1_mem_even.2.2 2)⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_mem_even.2.2.2⟩
  let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_mem_even.1⟩
  have htr2 : (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 2)).1 = 2 * s1 - 20 * vE :=
    congrArg Prod.fst htr.2.1
  have htr3 : (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 3)).1 = 6 * s1 * e1 :=
    congrArg Prod.fst htr.2.2.1
  have htr4 : (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 4)).1 = 2 * s1 ^ 2 - 40 * s1 * vE :=
    congrArg Prod.fst htr.2.2.2.1
  have htr5 : (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 5)).1 = 10 * s1 ^ 2 * e1 :=
    congrArg Prod.fst htr.2.2.2.2.1
  have htr6 : (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 6)).1 = -84 * s1 ^ 2 * vE :=
    congrArg Prod.fst htr.2.2.2.2.2
  -- 1) `100%` `SU(2,2)`-invariance: `s1, e1, vE ∈ su22FullHorizontalAlgebra 1`!
  have hs1_mem : s1 ∈ su22FullHorizontalAlgebra 1 := by
    have hk_mem : (⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have hw_mem : (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_right _ (by simp))
    have heq : s1 = -((⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩ : EvenCohB) ^ 2) -
        (2 : ℚ) • ⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ := by
      apply Subtype.ext; change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) = _
      rw [hS.1, map_sub, map_neg, map_pow, map_smul]; rfl
    rw [heq]
    exact sub_mem (neg_mem (pow_mem hk_mem 2)) (Subalgebra.smul_mem _ hw_mem 2)
  have he1_mem : e1 ∈ su22FullHorizontalAlgebra 1 := by
    have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have h23 : (⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have heq : e1 = ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ -
        ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
      apply Subtype.ext; dsimp only [e1, lorE1]; rw [map_sub]; rfl
    rw [heq]; exact sub_mem h01 h23
  have hvE_mem : vE ∈ su22FullHorizontalAlgebra 1 := by
    have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have h23 : (⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have heq : vE = ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ *
        ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
      apply Subtype.ext
      change pullE volE = pullE (eE 0 * eE 1) * pullE (eE 2 * eE 3)
      dsimp only [volE]; rw [← map_mul, mul_assoc (eE 0 * eE 1)]
    rw [heq]; exact mul_mem h01 h23
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [ch2, ch3, ch4, ch5, ch6]
    rw [htr2, htr3, htr4, htr5, htr6]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Subalgebra.smul_mem _ (sub_mem (mul_mem (ofNat_mem _ 2) hs1_mem)
        (mul_mem (ofNat_mem _ 20) hvE_mem)) _
    · exact Subalgebra.smul_mem _ (mul_mem (mul_mem (ofNat_mem _ 6) hs1_mem) he1_mem) _
    · exact Subalgebra.smul_mem _ (sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hs1_mem 2))
        (mul_mem (mul_mem (ofNat_mem _ 40) hs1_mem) hvE_mem)) _
    · exact Subalgebra.smul_mem _
        (mul_mem (mul_mem (ofNat_mem _ 10) (pow_mem hs1_mem 2)) he1_mem) _
    · exact Subalgebra.smul_mem _
        (mul_mem (mul_mem (neg_mem (ofNat_mem _ 84)) (pow_mem hs1_mem 2)) hvE_mem) _
  -- 2) Künneth `volE`-contraction and Weil pairing:
  have hch2_val : ch2.val = s1.val - (10 : ℚ) • vE.val := by
    change (1 / 2 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 2)).1.val = _
    have := congrArg Subtype.val htr2
    rw [this]; change (1 / 2 : ℚ) • ((2 : CohB) * s1.val - (20 : CohB) * vE.val) = _
    rw [show (2 : CohB) * s1.val = (2 : ℚ) • s1.val by rw [two_mul, two_smul],
      show (20 : CohB) * vE.val = (20 : ℚ) • vE.val by rw [Algebra.smul_def, map_ofNat],
      smul_sub, smul_smul, smul_smul]
    norm_num
  have hcont : contractE2 ch2.val volE = -((kahlerA 1) ^ 2) - (2 : ℚ) • weilReA := by
    rw [hch2_val]
    have h1 : contractE2 s1.val volE = quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2 := by
      have h0 := contractE2_pullA_mul_pullE (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) 1 volE
      rw [map_one, mul_one, one_mul, hL.2.2.2.2.2.2.2.2.2.2, one_smul] at h0
      exact h0
    have h2 : contractE2 vE.val volE = 0 := by
      simpa [vE, volE_mul_volE] using contractE2_pullA_mul_pullE 1 volE volE
    dsimp only [contractE2] at h1 h2 ⊢
    rw [sub_mul, smul_mul_assoc, map_sub, map_smul, h1, h2, smul_zero, sub_zero, hS.1]
  have hvol56 : (s1 ^ 2 * vE).val = (56 : ℚ) • volB := by
    change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) ^ 2 * pullE volE = (56 : ℚ) • volB
    rw [← map_pow, hS.2.1, kahlerA1_pow_four_eq_24_volA, smul_smul, map_smul, smul_mul_assoc,
      volA_mul_volE_eq_volB]
    congr 1; norm_num
  have hint_s2v : intB (s1 ^ 2 * vE).val = 56 := by
    rw [hvol56, map_smul, intB_volB50, smul_eq_mul, mul_one]
  have hweil_pair : intB (ch2.val * (pullA weilReA * pullE volE)) = -16 := by
    rw [hch2_val, sub_mul, smul_mul_assoc]
    have hv0 : vE.val * (pullA weilReA * pullE volE) = 0 := by
      have hcomm : vE.val * pullA weilReA = pullA weilReA * vE.val :=
        evenSubalgebra_central 12 vE.prop _
      rw [← mul_assoc, hcomm, mul_assoc]
      change pullA weilReA * (pullE volE * pullE volE) = 0
      rw [← map_mul, volE_mul_volE, map_zero, mul_zero]
    rw [hv0, smul_zero, sub_zero, ← mul_assoc]
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) * pullA weilReA * pullE volE) = -16
    rw [← map_mul, hS.1, sub_mul, neg_mul, smul_mul_assoc]
    have hkw : (kahlerA 1) ^ 2 * weilReA = 0 := by
      rw [sq, mul_assoc, (su22_weilFourfold_exact_identities.1 1).1, mul_zero]
    rw [hkw, neg_zero, zero_sub, su22_weilFourfold_exact_identities.2.1.2.2,
      kahlerA1_pow_four_eq_24_volA, smul_smul, smul_smul, map_neg, map_smul, neg_mul,
      smul_mul_assoc, volA_mul_volE_eq_volB, map_neg, map_smul, intB_volB50, smul_eq_mul, mul_one]
    norm_num
  -- 3) Exact Euler characteristic `χ(Ω₃) = -1036 / 5 < 0`:
  have hint6 : intB ch6.val = -196 / 30 := by
    change intB ((1 / 720 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 6)).1.val) = _
    rw [congrArg Subtype.val htr6]
    have hmul : (-84 * s1 ^ 2 * vE).val = (-84 : ℚ) • (s1 ^ 2 * vE).val := by
      change (-(84 : CohB) * s1.val ^ 2) * vE.val = (-84 : ℚ) • (s1.val ^ 2 * vE.val)
      rw [mul_assoc, Algebra.smul_def, map_neg, map_ofNat, neg_mul]
    rw [hmul, smul_smul, map_smul, hint_s2v, smul_eq_mul]; norm_num
  have hint24 : intB (ch2.val * ch4.val) = -140 := by
    have hch4_val : ch4.val = (1 / 12 : ℚ) • (s1 ^ 2).val - (5 / 3 : ℚ) • (s1 * vE).val := by
      change (1 / 24 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 4)).1.val = _
      rw [congrArg Subtype.val htr4]
      change (1 / 24 : ℚ) • ((2 : CohB) * (s1 ^ 2).val - (40 : CohB) * s1.val * vE.val) = _
      rw [show (2 : CohB) * (s1 ^ 2).val = (2 : ℚ) • (s1 ^ 2).val by rw [two_mul, two_smul],
        mul_assoc (40 : CohB),
        show (40 : CohB) * (s1.val * vE.val) = (40 : ℚ) • (s1 * vE).val by
          rw [Algebra.smul_def, map_ofNat]; rfl,
        smul_sub, smul_smul, smul_smul]
      norm_num
    have hs3_zero : (s1.val * (s1 ^ 2).val) = 0 := by
      have hs3 : (s1 ^ 3).val = 0 := by
        change (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2)) ^ 3 = 0
        rw [← map_pow, pow_succ, hS.2.1, hS.1, smul_mul_assoc, mul_sub, mul_neg, mul_smul_comm]
        have hk6 : (kahlerA 1) ^ 4 * (kahlerA 1) ^ 2 = 0 := by
          rw [sq, ← mul_assoc, ← pow_succ, kahlerA1_pow_five_eq_zero, zero_mul]
        have hkw : (kahlerA 1) ^ 4 * weilReA = 0 := by
          rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, mul_assoc,
            (su22_weilFourfold_exact_identities.1 1).1, mul_zero]
        rw [hk6, hkw, neg_zero, smul_zero, sub_self, smul_zero, map_zero]
      have : s1.val * (s1 ^ 2).val = (s1 ^ 3).val := by
        change s1.val * s1.val ^ 2 = s1.val ^ 3; rw [← pow_succ']
      rw [this, hs3]
    have hv2_zero : vE.val * (s1 * vE).val = 0 := by
      have hc : vE.val * s1.val = s1.val * vE.val := evenSubalgebra_central 12 vE.prop _
      change vE.val * (s1.val * vE.val) = 0
      rw [← mul_assoc, hc, mul_assoc]
      have hvv : vE.val * vE.val = 0 := by
        change pullE volE * pullE volE = 0
        rw [← map_mul, volE_mul_volE, map_zero]
      rw [hvv, mul_zero]
    have hprod : ch2.val * ch4.val = (-5 / 2 : ℚ) • (s1 ^ 2 * vE).val := by
      rw [hch2_val, hch4_val, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hs3_zero, hv2_zero, smul_zero,
        zero_sub, sub_zero]
      have h1 : s1.val * (s1 * vE).val = (s1 ^ 2 * vE).val := by
        change s1.val * (s1.val * vE.val) = s1.val ^ 2 * vE.val; rw [← mul_assoc, sq]
      have h2 : vE.val * (s1 ^ 2).val = (s1 ^ 2 * vE).val :=
        evenSubalgebra_central 12 vE.prop _
      rw [h1, h2, ← neg_smul, ← sub_smul, show -(5 / 3 : ℚ) - (1 / 12 : ℚ) * 10 = -5 / 2 by
        norm_num]
    rw [hprod, map_smul, hint_s2v, smul_eq_mul]; norm_num
  have hint33 : intB (ch3.val * ch3.val) = -112 := by
    have hch3_val : ch3.val = (s1 * e1).val := by
      change (1 / 6 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 3)).1.val = _
      rw [congrArg Subtype.val htr3]
      change (1 / 6 : ℚ) • ((6 : CohB) * s1.val * e1.val) = s1.val * e1.val
      rw [mul_assoc (6 : CohB),
        show (6 : CohB) * (s1.val * e1.val) = (6 : ℚ) • (s1.val * e1.val) by
          rw [Algebra.smul_def, map_ofNat],
        smul_smul]
      norm_num
    have hsq3 : ch3.val * ch3.val = (-2 : ℚ) • (s1 ^ 2 * vE).val := by
      rw [hch3_val]
      have hc : e1.val * s1.val = s1.val * e1.val := evenSubalgebra_central 12 e1.prop _
      have he1sq : e1.val * e1.val = (-2 : ℚ) • vE.val := by
        change pullE lorE1 * pullE lorE1 = (-2 : ℚ) • pullE volE
        rw [← map_mul, ← sq, hL.2.1, map_smul]
      calc (s1 * e1).val * (s1 * e1).val
          = s1.val * (e1.val * s1.val) * e1.val := by simp only [Subalgebra.coe_mul, mul_assoc]
        _ = s1.val * s1.val * (e1.val * e1.val) := by rw [hc]; simp only [mul_assoc]
        _ = (-2 : ℚ) • (s1 ^ 2 * vE).val := by rw [he1sq, mul_smul_comm, ← sq]; rfl
    rw [hsq3, map_smul, hint_s2v, smul_eq_mul]; norm_num
  have hchi_eq : χ = -1036 / 5 := by dsimp only [χ]; rw [hint6, hint24, hint33]; norm_num
  refine ⟨hsu22, hcont, hweil_pair, hchi_eq, by linarith, by rw [hchi_eq]; norm_num⟩

end LorentzianRank3SixfoldLift

-- === SECTION 5: Split-Curvature EE-Saturation Semiregularity Wall & Phase 50A Master Synthesis ===

section SplitCurvatureEESaturationWall

/-- Real and imaginary parts of the `(0, 2)`-form `d\bar{w}_0 ∧ d\bar{w}_1` (`eeBarForm`) on `E²`:
`Re = e₀e₂ - e₁e₃`, `Im = -(e₀e₃ + e₁e₂)`. -/
def eeBarForm : CohE × CohE := (eE 0 * eE 2 - eE 1 * eE 3, -(eE 0 * eE 3 + eE 1 * eE 2))

/-- Subspace `H^{1,1}(E²)` (`Span{e₀e₁, e₂e₃, reG25E, imG25E} ≤ CohE`). -/
def h11SubspaceE : Submodule ℚ CohE :=
  Submodule.span ℚ {eE 0 * eE 1, eE 2 * eE 3, reG25E, imG25E}

/-- **SPLIT-CURVATURE `EE`-SECTOR IDENTICALLY ANNIHILATES THE `E²`-PART
(`splitCurvature_ee_sector_kills_E_part`)**:
For every `ω ∈ h11SubspaceE` in `H^{1,1}(E²)`, `ω * eeBarForm.1 = 0` and `ω * eeBarForm.2 = 0`!
Therefore, every split curvature `Ω = Ω_A + Ω_E` without mixed `(A_t, E²)` terms completely loses
`Ω_E` in the `EE`-obstruction sector! -/
theorem splitCurvature_ee_sector_kills_E_part (ω : CohE) (hω : ω ∈ h11SubspaceE) :
    ω * eeBarForm.1 = 0 ∧ ω * eeBarForm.2 = 0 := by
  have heSq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have heSw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  have heComm : ∀ i j k l : Fin 4, (eE i * eE j) * (eE k * eE l) = (eE k * eE l) * (eE i * eE j) :=
    fun i j k l ↦ evenSubalgebra_central 4 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _
  have hrep : ∀ i j k : Fin 4, (eE i * eE j) * (eE i * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE i * eE k) = eE i * (eE j * eE i) * eE k := by simp only [mul_assoc]
      _ = -((eE i * eE i) * (eE j * eE k)) := by rw [heSw j i]; noncomm_ring
      _ = 0 := by rw [heSq, zero_mul, neg_zero]
  have hrep2 : ∀ i j k : Fin 4, (eE i * eE j) * (eE k * eE j) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE k * eE j) = eE i * (eE j * eE k) * eE j := by simp only [mul_assoc]
      _ = -(eE i * eE k * (eE j * eE j)) := by rw [heSw j k]; noncomm_ring
      _ = 0 := by rw [heSq, mul_zero, neg_zero]
  have hrep3 : ∀ i j k : Fin 4, (eE i * eE j) * (eE j * eE k) = 0 := fun i j k ↦ by
    calc eE i * eE j * (eE j * eE k) = eE i * (eE j * eE j) * eE k := by simp only [mul_assoc]
      _ = 0 := by rw [heSq, mul_zero, zero_mul]
  have hpairSq : ∀ i j : Fin 4, (eE i * eE j) * (eE i * eE j) = 0 := fun i j ↦ by
    calc eE i * eE j * (eE i * eE j) = eE i * (eE j * eE i) * eE j := by simp only [mul_assoc]
      _ = -((eE i * eE i) * (eE j * eE j)) := by rw [heSw j i]; noncomm_ring
      _ = 0 := by rw [heSq, zero_mul, neg_zero]
  refine Submodule.span_induction (p := fun u _ ↦ u * eeBarForm.1 = 0 ∧ u * eeBarForm.2 = 0) ?_
    ⟨zero_mul _, zero_mul _⟩
    (fun u v _ _ hu hv ↦ ⟨by rw [add_mul, hu.1, hv.1, add_zero],
      by rw [add_mul, hu.2, hv.2, add_zero]⟩)
    (fun q u _ hu ↦ ⟨by rw [smul_mul_assoc, hu.1, smul_zero],
      by rw [smul_mul_assoc, hu.2, smul_zero]⟩) hω
  rintro x (rfl | rfl | rfl | rfl)
  · dsimp only [eeBarForm]
    exact ⟨by rw [mul_sub, hrep 0 1 2, hrep3 0 1 3, sub_self],
      by rw [mul_neg, mul_add, hrep 0 1 3, hrep3 0 1 2, add_zero, neg_zero]⟩
  · dsimp only [eeBarForm]
    have h1 : (eE 2 * eE 3) * (eE 0 * eE 2) = 0 := by rw [heComm 2 3 0 2, hrep3 0 2 3]
    have h2 : (eE 2 * eE 3) * (eE 1 * eE 2) = 0 := by rw [heComm 2 3 1 2, hrep3 1 2 3]
    exact ⟨by rw [mul_sub, h1, hrep2 2 3 1, sub_self],
      by rw [mul_neg, mul_add, hrep2 2 3 0, h2, add_zero, neg_zero]⟩
  · dsimp only [reG25E, eeBarForm]
    exact ⟨by rw [add_mul, mul_sub, mul_sub, hpairSq, hpairSq, heComm 1 3 0 2]; abel,
      by rw [mul_neg, add_mul, mul_add, mul_add, hrep 0 2 3, hrep2 0 2 1, hrep2 1 3 0,
        hrep 1 3 2]; simp⟩
  · dsimp only [imG25E, eeBarForm]
    exact ⟨by rw [sub_mul, mul_sub, mul_sub, hrep2 1 2 0, hrep 1 2 3, hrep 0 3 2,
        hrep2 0 3 1]; simp,
      by rw [mul_neg, sub_mul, mul_add, mul_add, hpairSq, hpairSq, heComm 1 2 0 3]; abel⟩

/-- **2+1 BLOCK-DIAGONAL `Ω_A` FORCES `EE`-KERNEL `≥ 4` IN SPLIT CURVATURES
(`splitCurvature_blockDiag_forces_semireg_kernel`)**:
For any `2+1` block-diagonal `3 × 3` curvature matrix `Ω_A` over any commutative `ℚ`-algebra `R`
(`Ω_A 0 2 = Ω_A 1 2 = Ω_A 2 0 = Ω_A 2 1 = 0`, e.g. the `A_t`-part of `Ω₃`!),
for **EVERY `η ∈ W_off`** in the **4-dimensional** obstruction subspace of the `2+1` off-diagonal block
`W_off := {η ∈ sl₃(ℚ) | η 0 0 = η 0 1 = η 1 0 = η 1 1 = η 2 2 = 0}`
and **EVERY `k : ℕ`**, **`tr(η · Ω_A^k) = 0`** and `dim_ℚ W_off = 4`!
Therefore, killing the `EE`-kernel requires either a full `3 × 3` irreducible `Ω_A` or mixed
`(A_t, E²)` curvature terms! -/
theorem splitCurvature_blockDiag_forces_semireg_kernel {R : Type*} [CommRing R] [Algebra ℚ R]
    (ΩA : Matrix (Fin 3) (Fin 3) R)
    (h02 : ΩA 0 2 = 0) (h12 : ΩA 1 2 = 0) (h20 : ΩA 2 0 = 0) (h21 : ΩA 2 1 = 0) :
    let Woff : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
      { carrier := {η | η 0 0 = 0 ∧ η 0 1 = 0 ∧ η 1 0 = 0 ∧ η 1 1 = 0 ∧ η 2 2 = 0}
        add_mem' := fun {a b} ha hb ↦
          ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
           by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2, hb.2.2.2.2]⟩
        zero_mem' := by simp
        smul_mem' := fun c {a} ha ↦
          ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1],
           by simp [ha.2.2.2.1], by simp [ha.2.2.2.2]⟩ }
    Module.finrank ℚ Woff = 4 ∧
    (∀ η ∈ Woff, Matrix.trace η = 0) ∧
    (∀ η ∈ Woff, ∀ k : ℕ, Matrix.trace (η.map (algebraMap ℚ R) * ΩA ^ k) = 0) := by
  intro Woff
  have hpow : ∀ k : ℕ, (ΩA ^ k) 0 2 = 0 ∧ (ΩA ^ k) 1 2 = 0 ∧
      (ΩA ^ k) 2 0 = 0 ∧ (ΩA ^ k) 2 1 = 0 := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2,
          h02, h12, h20, h21]
  have htr_zero : ∀ η ∈ Woff, ∀ k : ℕ, Matrix.trace (η.map (algebraMap ℚ R) * ΩA ^ k) = 0 := by
    intro η hη k
    have hp := hpow k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
      hη.1, hη.2.1, hη.2.2.1, hη.2.2.2.1, hη.2.2.2.2, map_zero, zero_mul,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, mul_zero, add_zero]
  have hdim : Module.finrank ℚ Woff = 4 := by
    let e : (Fin 4 → ℚ) ≃ₗ[ℚ] Woff :=
      { toFun := fun v ↦
          ⟨!![0, 0, v 0; 0, 0, v 1; v 2, v 3, 0], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        invFun := fun η ↦ ![η.val 0 2, η.val 1 2, η.val 2 0, η.val 2 1]
        left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨η, hη⟩ ↦ by
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;>
            simp [hη.1, hη.2.1, hη.2.2.1, hη.2.2.2.1, hη.2.2.2.2]
        map_add' := fun u v ↦ by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
        map_smul' := fun c v ↦ by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  exact ⟨hdim, fun η hη ↦ by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    hη.1, hη.2.2.2.1, hη.2.2.2.2], htr_zero⟩

/-- **PHASE 50A MASTER SYNTHESIS (`abelianSixfold_hyperholomorphic_master_synthesis`)**:
1. The 12D `K`-charge-0 subspace strictly contains the 5D horizontal space, and all curvatures
   `Δ ∈ M_r(kChargeZeroH11Subspace)` are completely blind to Weil classes,
2. No nonzero rank-2 `SU(2,2)`-invariant traceless curvature on an abelian 4-fold can satisfy
   `χ ≤ 0` (`χ = (4/3)(24a² + 8b² + 8c²) > 0`),
3. Two special fiber quaternionic triples (`S₁, S₂`) are `100%` `SU(2,2)`-invariant and span the
   entire 2D Weil space `weilSpaceA`,
4. The `r = 3` (`r ∈ {3, 4, 5}`) Lorentzian 6-fold lift `Ω₃` is `100%` `SU(2,2)`-invariant,
   Weil-active, and achieves **`χ(Ω₃) = -1036 / 5 < 0`**,
5. The split-curvature `2+1` block-diagonal `Ω_A` architecture forces a `dim ≥ 4` kernel in the `EE`-sector! -/
theorem abelianSixfold_hyperholomorphic_master_synthesis :
    (su22HorH11Subspace 1 < kChargeZeroH11Subspace) ∧
    (∀ {r : ℕ} (Δ : Matrix (Fin r) (Fin r) EvenCohB),
      (∀ i j, Δ i j ∈ kChargeZeroH11Subspace) → ∀ k : ℕ,
      intB ((Matrix.trace (Δ ^ k)).val * weilFormB.1) = 0 ∧
      intB ((Matrix.trace (Δ ^ k)).val * weilFormB.2) = 0) ∧
    (weilSpaceA ≤ Submodule.span ℚ
      {(kahlerA 1) ^ 2,
       quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2,
       quatX2A ^ 2 + quatY2A ^ 2 + quatZ2A ^ 2}) ∧
    (let : CommRing EvenCohB := evenSubalgebraCommRing 12
     let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 2)).1
     let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 3)).1
     let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 4)).1
     let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat3Trace (cMat3Pow weilSixfoldRank3Omega 6)).1
     6 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val) = -1036 / 5) ∧
    (∀ ω ∈ h11SubspaceE, ω * eeBarForm.1 = 0 ∧ ω * eeBarForm.2 = 0) := by
  have h50 := weilSixfold_rank3_lorentzian_lift_su22_invariant_and_neg_euler
  exact ⟨(kChargeZero_h11_strictly_larger_than_su22Hor 1).2.2.2,
    fun Δ hΔ k ↦ ⟨(kChargeZero_curvature_blind_to_weil Δ hΔ k).2.2.1,
      (kChargeZero_curvature_blind_to_weil Δ hΔ k).2.2.2.1⟩,
    weilFourfold_hyperholomorphic_spans_full_weilSpace,
    h50.2.2.2.1,
    splitCurvature_ee_sector_kills_E_part⟩

end SplitCurvatureEESaturationWall

end HodgeConjecture.Research
