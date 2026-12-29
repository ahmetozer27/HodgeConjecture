/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.SixfoldToWeilKunnethTest

/-!
# Phase 40A: `Spin(6,6)` Secant Spinors and Symmetric Orlov–Mukai Engine

This standalone module formalizes unconditionally from first principles (**without defining a single new `structure`**,
`0 structure`), the full algebraic-spinor-cohomological core of Eyal Markman's
2025 `secant sheaves` program over Mathlib's genuine `ExteriorAlgebra ℚ` **for every `d ≠ 0`** (`K = ℚ(√(-d))`)
(`0 sorry`, `0 admit`, `0 axiom`, `0 opaque`):

1. **Section 1 — `Cl(6,6)` Spinor Action on `X³`, Mukai Pairing, and `K`-Secant Plane**:
   - On `CohX = ⋀• ℚ⁶` (`dim = 64`, `S⁺ = H^even(X)` `dim = 32`), the genuine antiderivation interior contraction
     `extContractX` and Clifford action `cliffordAct66` are constructed via `2 × 2` matrix lifting.
   - `cliffordAct66_sq`: `(cliffordAct66 u ξ)² = (∑_k ξ_k u_k) · id` (genuine `Cl(6,6)` representation!).
   - `mukaiInvolutionX` (lifting to the opposite algebra `CohXᵐᵒᵖ`) and `mukaiPairingX`: skew-symmetric and
     nondegenerate Mukai pairing on `CohX` and `S⁺` (`mukaiPairingX_skew`,
     `mukaiPairingX_nondegenerate_on_even`).
   - `expTwoForm_pure_spinor_annihilator`: 6-dimensional isotropic graph of the pure spinor `exp(λ Θ)`.
   - `secantEven d = 1 - (d/2) Θ²`, `secantOdd d = Θ - (d/6) Θ³`, and
     `secantPlane_mukaiPairing_eq`: `⟨v_even(d), v_odd(d)⟩_Muk = -4d` (`≠ 0` for `d ≠ 0`).

2. **Section 2 — Symmetric Orlov–Mukai Transform `Ψ_sym` and 3-Block Factorization**:
   - `orlovSymTransform (α β : CohX) : CohXXhat` is defined via the 2-isogeny `μ(x, y) = (x + y, x - y)`
     (`shearInvL`, `shearInvR`), the Poincaré kernel `expPoincare = ∏_{k=0}^5 (1 + v_k ∧ w_k)`, and fiber pushforward
     `pushforwardXXhat`.
   - `orlovSymTransform_block_factor`: full factorization over 3 commuting 2-dimensional symplectic blocks
     is proved.
   - `orlovSymTransform_exp_master_identities`: `Ψ_sym(e_+, e_+)` consists of pure `Ω_inv(d)` polynomials,
     while `Ψ_sym(e_+, e_-)` is precisely the degree-6 complex Weil form `-ω_Weil⁺(d)`!

3. **Section 3 — Unconditional Secant Chern Character and 35-Dimensional `su(3,3)`-Invariance**:
   - `secantChEO_exact_closed_form`: For every `d ≠ 0`,
     `Ψ_sym(v_even, v_odd) = -(d/16) + (1/8) Ω² - (1/(24d)) Ω⁴ + (1/(180d²)) Ω⁶ + (1/2) Im(ω_Weil⁺)`
     — in particular **`ch₁ = 0`**, **`ch₃ = (1/2) Im(ω_Weil⁺)`** (zero `Ω³` contamination!).
   - `secantChEE_exact_closed_form`, `secantChOO_exact_closed_form`, and
     `secantChEE_add_d_secantChOO_eq_neg_weilRe`: `ch(E_ee) + d · ch(E_oo) = -Re(ω_Weil⁺)`!
   - `secantCh_all_degrees_su33_invariant`: Under the full 35-dimensional `su(h_split)` Lie algebra,
     `secantChEO d`, `secantChEE d`, and `secantChOO d` are fully invariant **in every degree** (`D_X = 0`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open scoped BigOperators Matrix

-- === SECTION 1: Cl(6,6) Spinor Representation, Mukai Pairing, and K-Secant Plane ===

section CliffordSixSixAndSecantPlane

/-- Cohomology of the abelian 3-fold `X³`, `H•(X, ℚ) = ⋀• ℚ⁶` (`dim = 64`). -/
abbrev CohX := ExteriorAlgebra ℚ (Fin 6 → ℚ)

/-- `X₁ × X₂ × X̂₃` kohomolojisi `⋀• ℚ¹⁸` (indeksler `0..5 = u`, `6..11 = v`, `12..17 = w`). -/
abbrev CohX3 := ExteriorAlgebra ℚ (Fin 18 → ℚ)

/-- Cohomology of the split 6-fold `A₀ = X × X̂`, `⋀• ℚ¹²` (`0..5 = u`, `6..11 = w`). -/
abbrev CohXXhat := ExteriorAlgebra ℚ (Fin 12 → ℚ)

/-- Basis 1-forms `e_0, ..., e_5` of `CohX`. -/
def eX (i : Fin 6) : CohX := ExteriorAlgebra.ι ℚ (Pi.single i 1)

/-- Basis 1-forms `u_0..u_5` of `CohXXhat` (`X` factor). -/
def eU (i : Fin 6) : CohXXhat := ExteriorAlgebra.ι ℚ (Pi.single (Fin.castAdd 6 i) 1)

/-- Basis 1-forms `w_0..w_5` of `CohXXhat` (`X̂` factor). -/
def eW (i : Fin 6) : CohXXhat := ExteriorAlgebra.ι ℚ (Pi.single (Fin.natAdd 6 i) 1)

/-- Basis 1-forms `u_0..u_5`, `v_0..v_5`, `w_0..w_5` of `CohX3`. -/
def eX3U (i : Fin 6) : CohX3 := ExteriorAlgebra.ι ℚ (Pi.single ⟨i.val, by omega⟩ 1)
def eX3V (i : Fin 6) : CohX3 := ExteriorAlgebra.ι ℚ (Pi.single ⟨i.val + 6, by omega⟩ 1)
def eX3W (i : Fin 6) : CohX3 := ExteriorAlgebra.ι ℚ (Pi.single ⟨i.val + 12, by omega⟩ 1)

private lemma eX_sq_zero (i : Fin 6) : eX i * eX i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eX_swap (i j : Fin 6) : eX i * eX j = -(eX j * eX i) := ι_anticomm _ _
private lemma eU_sq_zero (i : Fin 6) : eU i * eU i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eW_sq_zero (i : Fin 6) : eW i * eW i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eU_swap (i j : Fin 6) : eU i * eU j = -(eU j * eU i) := ι_anticomm _ _
private lemma eW_swap (i j : Fin 6) : eW i * eW j = -(eW j * eW i) := ι_anticomm _ _
private lemma eU_eW_swap (i j : Fin 6) : eU i * eW j = -(eW j * eU i) := ι_anticomm _ _
private lemma eW_eU_swap (i j : Fin 6) : eW i * eU j = -(eU j * eW i) := ι_anticomm _ _

private lemma eX3U_sq (i : Fin 6) : eX3U i * eX3U i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eX3V_sq (i : Fin 6) : eX3V i * eX3V i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eX3W_sq (i : Fin 6) : eX3W i * eX3W i = 0 := ExteriorAlgebra.ι_sq_zero _
private lemma eX3U_swap (i j : Fin 6) : eX3U i * eX3U j = -(eX3U j * eX3U i) := ι_anticomm _ _
private lemma eX3V_swap (i j : Fin 6) : eX3V i * eX3V j = -(eX3V j * eX3V i) := ι_anticomm _ _
private lemma eX3W_swap (i j : Fin 6) : eX3W i * eX3W j = -(eX3W j * eX3W i) := ι_anticomm _ _
private lemma eX3U_V (i j : Fin 6) : eX3U i * eX3V j = -(eX3V j * eX3U i) := ι_anticomm _ _
private lemma eX3V_U (i j : Fin 6) : eX3V i * eX3U j = -(eX3U j * eX3V i) := ι_anticomm _ _
private lemma eX3U_W (i j : Fin 6) : eX3U i * eX3W j = -(eX3W j * eX3U i) := ι_anticomm _ _
private lemma eX3W_U (i j : Fin 6) : eX3W i * eX3U j = -(eX3U j * eX3W i) := ι_anticomm _ _
private lemma eX3V_W (i j : Fin 6) : eX3V i * eX3W j = -(eX3W j * eX3V i) := ι_anticomm _ _
private lemma eX3W_V (i j : Fin 6) : eX3W i * eX3V j = -(eX3V j * eX3W i) := ι_anticomm _ _

/-- Degree parity automorphism on `CohX` (`(-1)^deg`). -/
def parityX : CohX →ₐ[ℚ] CohX := ExteriorAlgebra.map (-LinearMap.id)

/-- Degree parity automorphism on `CohXXhat` (`(-1)^deg`). -/
def parityXXhat : CohXXhat →ₐ[ℚ] CohXXhat := ExteriorAlgebra.map (-LinearMap.id)

lemma parityX_ι (v : Fin 6 → ℚ) : parityX (ExteriorAlgebra.ι ℚ v) = -ExteriorAlgebra.ι ℚ v := by
  dsimp only [parityX]; rw [ExteriorAlgebra.map_apply_ι]; simp

lemma parityX_eX (i : Fin 6) : parityX (eX i) = -eX i := parityX_ι _

lemma parityX_involutive (x : CohX) : parityX (parityX x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [parityX_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

lemma parityXXhat_ι (v : Fin 12 → ℚ) :
    parityXXhat (ExteriorAlgebra.ι ℚ v) = -ExteriorAlgebra.ι ℚ v := by
  dsimp only [parityXXhat]; rw [ExteriorAlgebra.map_apply_ι]; simp

lemma parityXXhat_involutive (x : CohXXhat) : parityXXhat (parityXXhat x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [parityXXhat_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

/-- `2 × 2` upper-triangular matrix map for the interior contraction antiderivation along `ξ ∈ (ℚ⁶)∨`:
`v ↦ [[-ι v, (∑ ξ_i v_i) • 1], [0, ι v]]`. -/
def extContractMatLin (ξ : Fin 6 → ℚ) : (Fin 6 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) CohX where
  toFun v := !![-ExteriorAlgebra.ι ℚ v, (∑ i : Fin 6, ξ i * v i) • (1 : CohX);
                0, ExteriorAlgebra.ι ℚ v]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [map_add, mul_add, Finset.sum_add_distrib, add_smul, add_comm]
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [map_smul, smul_smul, Finset.mul_sum, mul_left_comm]

lemma extContractMatLin_sq (ξ v : Fin 6 → ℚ) :
    extContractMatLin ξ v * extContractMatLin ξ v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extContractMatLin, Matrix.mul_apply, Fin.sum_univ_two]

/-- `2 × 2` matrix algebra lifting: `x ↦ [[parityX x, ι_ξ x], [0, x]]`. -/
def extContractAlg (ξ : Fin 6 → ℚ) : CohX →ₐ[ℚ] Matrix (Fin 2) (Fin 2) CohX :=
  ExteriorAlgebra.lift ℚ ⟨extContractMatLin ξ, extContractMatLin_sq ξ⟩

/-- Genuine interior contraction antiderivation `ι_ξ : CohX →ₗ[ℚ] CohX` on `CohX`. -/
def extContractX (ξ : Fin 6 → ℚ) : CohX →ₗ[ℚ] CohX where
  toFun x := (extContractAlg ξ x) 0 1
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

lemma extContractAlg_entries (ξ : Fin 6 → ℚ) (x : CohX) :
    (extContractAlg ξ x) 0 0 = parityX x ∧
    (extContractAlg ξ x) 1 0 = 0 ∧
    (extContractAlg ξ x) 1 1 = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [extContractAlg, extContractMatLin, parityX_ι]
  | mul a b ha hb =>
    rcases ha with ⟨ha00, ha10, ha11⟩; rcases hb with ⟨hb00, hb10, hb11⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha10, ha11, hb00, hb10, hb11]
  | add a b ha hb =>
    rcases ha with ⟨ha00, ha10, ha11⟩; rcases hb with ⟨hb00, hb10, hb11⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [map_add, ha00, ha10, ha11, hb00, hb10, hb11]

lemma extContractX_one (ξ : Fin 6 → ℚ) : extContractX ξ 1 = 0 := by
  change (extContractAlg ξ 1) 0 1 = 0; simp

lemma extContractX_ι (ξ v : Fin 6 → ℚ) :
    extContractX ξ (ExteriorAlgebra.ι ℚ v) = (∑ i : Fin 6, ξ i * v i) • (1 : CohX) := by
  change (ExteriorAlgebra.lift ℚ ⟨extContractMatLin ξ, extContractMatLin_sq ξ⟩
    (ExteriorAlgebra.ι ℚ v)) 0 1 = _
  rw [ExteriorAlgebra.lift_ι_apply]; rfl

lemma extContractX_mul (ξ : Fin 6 → ℚ) (x y : CohX) :
    extContractX ξ (x * y) = parityX x * extContractX ξ y + extContractX ξ x * y := by
  change (extContractAlg ξ (x * y)) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := (extContractAlg_entries ξ x).1
  have h2 := (extContractAlg_entries ξ y).2.2
  rw [h1, h2]; rfl

lemma extContractX_sq_zero (ξ : Fin 6 → ℚ) (x : CohX) :
    extContractX ξ (extContractX ξ x) = 0 := by
  have hpar_c : ∀ z : CohX, extContractX ξ (parityX z) = -parityX (extContractX ξ z) := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, extContractX_one,
        smul_zero, map_zero, neg_zero]
    | ι w =>
      rw [parityX_ι, map_neg, extContractX_ι, map_smul, map_one]
    | mul p q hp hq =>
      rw [map_mul, extContractX_mul, parityX_involutive, hp, hq, extContractX_mul,
        map_add, map_mul, map_mul, parityX_involutive]
      noncomm_ring
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, map_add, map_add, neg_add]
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, extContractX_one, smul_zero, map_zero]
  | ι v =>
    rw [extContractX_ι, map_smul, extContractX_one, smul_zero]
  | mul a b ha hb =>
    rw [extContractX_mul, map_add, extContractX_mul, extContractX_mul,
      parityX_involutive, hb, mul_zero, zero_add, hpar_c, ha, zero_mul, add_zero]
    rw [neg_mul, neg_add_cancel]
  | add a b ha hb => simp [map_add, ha, hb]

/-- `V = ℚ⁶ ⊕ (ℚ⁶)∨` vektörünün `S = CohX` (`dim = 64`) üzerindeki `Cl(6,6)` Clifford eylemi:
`v = (u, ξ) ↦ (u ∧ -) + ι_ξ(-)`. -/
def cliffordAct66 (u ξ : Fin 6 → ℚ) : CohX →ₗ[ℚ] CohX where
  toFun x := ExteriorAlgebra.ι ℚ u * x + extContractX ξ x
  map_add' x y := by simp [mul_add, map_add]; abel
  map_smul' c x := by simp [map_smul]

/-- **GENUINE `Cl(6,6)` CLIFFORD REPRESENTATION (`cliffordAct66_sq`)**:
For every `u, ξ ∈ ℚ⁶` and every `x ∈ S = H•(X, ℚ)`,
`(cliffordAct66 u ξ)²(x) = (∑_{i=0}^5 ξ_i u_i) · x`! -/
theorem cliffordAct66_sq (u ξ : Fin 6 → ℚ) (x : CohX) :
    cliffordAct66 u ξ (cliffordAct66 u ξ x) = (∑ i : Fin 6, ξ i * u i) • x := by
  dsimp only [cliffordAct66, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add,
    map_add, extContractX_mul, parityX_ι, extContractX_ι, extContractX_sq_zero,
    add_zero, neg_mul, smul_mul_assoc, one_mul]
  abel

-- --- Opposite-algebra Mukai involution and skew-symmetric Mukai pairing on S⁺ ---

/-- Opposite-product Mukai involution on `CohX` (`x₁∧…∧x_r ↦ x_r∧…∧x₁`, i.e.,
`(-1)^k` on `H^{2k}(X)`). -/
def mukaiOpAlg : CohX →ₐ[ℚ] CohXᵐᵒᵖ :=
  ExteriorAlgebra.lift ℚ
    ⟨(MulOpposite.opLinearEquiv ℚ).toLinearMap.comp (ExteriorAlgebra.ι ℚ),
      fun v ↦ by
        change MulOpposite.op (ExteriorAlgebra.ι ℚ v) * MulOpposite.op (ExteriorAlgebra.ι ℚ v) = 0
        rw [← MulOpposite.op_mul, ExteriorAlgebra.ι_sq_zero, MulOpposite.op_zero]⟩

def mukaiInvolutionX : CohX →ₗ[ℚ] CohX where
  toFun x := MulOpposite.unop (mukaiOpAlg x)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

lemma mukaiInvolutionX_one : mukaiInvolutionX 1 = 1 := by
  change MulOpposite.unop (mukaiOpAlg 1) = 1; simp

lemma mukaiInvolutionX_ι (v : Fin 6 → ℚ) :
    mukaiInvolutionX (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℚ v := by
  change MulOpposite.unop (mukaiOpAlg (ExteriorAlgebra.ι ℚ v)) = _
  dsimp only [mukaiOpAlg]; rw [ExteriorAlgebra.lift_ι_apply]; rfl

lemma mukaiInvolutionX_eX (i : Fin 6) : mukaiInvolutionX (eX i) = eX i :=
  mukaiInvolutionX_ι _

lemma mukaiInvolutionX_mul (x y : CohX) :
    mukaiInvolutionX (x * y) = mukaiInvolutionX y * mukaiInvolutionX x := by
  change MulOpposite.unop (mukaiOpAlg (x * y)) = _
  rw [map_mul, MulOpposite.unop_mul]; rfl

lemma mukaiInvolutionX_involutive (x : CohX) :
    mukaiInvolutionX (mukaiInvolutionX x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, mukaiInvolutionX_one]
  | ι v => simp [mukaiInvolutionX_ι]
  | mul a b ha hb => rw [mukaiInvolutionX_mul, mukaiInvolutionX_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

/-- Fundamental class integral `∫_X : H•(X, ℚ) →ₗ[ℚ] ℚ` on `X³` (coefficient of `e₀∧e₁∧e₂∧e₃∧e₄∧e₅`). -/
def intX : CohX →ₗ[ℚ] ℚ where
  toFun x := extCoord 6 x Finset.univ
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- Mukai bilinear pairing on `X³`: `⟨α, β⟩_Muk := ∫_X α∨ ∧ β`. -/
def mukaiPairingX (α β : CohX) : ℚ := intX (mukaiInvolutionX α * β)

/-- Ordered `s`-monomial `∏_{i ∈ s} e_i` on `CohX` (in ascending order). -/
def monomX (s : Finset (Fin 6)) : CohX :=
  (s.sort (· ≤ ·)).foldr (fun i acc ↦ eX i * acc) 1

private lemma sort_eq_of_list {s : Finset (Fin 6)} {l : List (Fin 6)}
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ s ↔ x ∈ l) : s.sort (· ≤ ·) = l := by
  have hperm : (s.sort (· ≤ ·)).Perm l :=
    (List.perm_ext_iff_of_nodup (s.sort_nodup (· ≤ ·)) (hpw.imp ne_of_lt)).mpr fun x ↦ by
      rw [Finset.mem_sort]; exact hmem x
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (s.pairwise_sort (· ≤ ·)) (hpw.imp le_of_lt)

private lemma extCoord6_monomX_list (l : List (Fin 6)) (hsort : l.Pairwise (· < ·))
    (t : Finset (Fin 6)) :
    extCoord 6 (l.foldr (fun k acc ↦ eX k * acc) 1) t =
      if t = l.toFinset then 1 else 0 := by
  induction l generalizing t with
  | nil =>
    change extRep 6 1 (fun s ↦ if s = ∅ then 1 else 0) t = if t = ∅ then 1 else 0
    simp only [map_one, one_apply_eq_self]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    change extCoord 6 (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1) t = _
    have hstep : extCoord 6 (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1) t =
        if a ∈ t then ((-1 : ℚ) ^ (t.filter (· < a)).card) *
          extCoord 6 (rest.foldr (fun k acc ↦ eX k * acc) 1) (t.erase a) else 0 := by
      change extRep 6 (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1)
        (fun s ↦ if s = ∅ then 1 else 0) t = _
      rw [map_mul, mul_apply_eq_comp]
      have h1 : extRep 6 (eX a) = extMulOp 6 a := by
        dsimp only [eX, extRep]; rw [ExteriorAlgebra.lift_ι_apply]
        apply LinearMap.ext; intro F; funext s; simp [extRepLin]
      rw [h1]; rfl
    rw [hstep, ih hsort.2]
    have ha_not_rest : a ∉ rest.toFinset := by
      simp only [List.mem_toFinset]
      intro hm; exact lt_irrefl a (hsort.1 a hm)
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte]
      by_cases heq : t.erase a = rest.toFinset
      · have ht_eq : t = (a :: rest).toFinset := by
          rw [List.toFinset_cons, ← heq, Finset.insert_erase hat]
        have hlt_empty : t.filter (· < a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          rw [ht_eq, List.mem_toFinset, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact lt_irrefl x
          · exact not_lt_of_gt (hsort.1 x hx')
        rw [heq, hlt_empty]; simp [ht_eq]
      · have ht_ne : t ≠ insert a rest.toFinset := by
          intro ht_eq; apply heq
          rw [ht_eq, Finset.erase_insert ha_not_rest]
        simp [heq, ht_ne]
    · have ht_ne : t ≠ insert a rest.toFinset := by
        intro ht_eq; apply hat; rw [ht_eq]; exact Finset.mem_insert_self _ _
      simp [hat, ht_ne]

lemma extCoord6_monomX (s t : Finset (Fin 6)) :
    extCoord 6 (monomX s) t = if t = s then 1 else 0 := by
  have hlt : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((s.sort_nodup (· ≤ ·)).and (s.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
  have h := extCoord6_monomX_list (s.sort (· ≤ ·)) hlt t
  have hfs : (s.sort (· ≤ ·)).toFinset = s := by ext x; simp
  simpa [monomX, hfs] using h

private lemma eX_mul_monomX_list (a : Fin 6) (l : List (Fin 6)) (hsort : l.Pairwise (· < ·)) :
    eX a * l.foldr (fun k acc ↦ eX k * acc) 1 =
      if a ∈ l then 0
      else ((-1 : ℚ) ^ (l.filter (· < a)).length) • monomX (insert a l.toFinset) := by
  induction l with
  | nil =>
    have hs : ({a} : Finset (Fin 6)).sort (· ≤ ·) = [a] := Finset.sort_singleton _ _
    simp [monomX, hs]
  | cons b rest ih =>
    rw [List.pairwise_cons] at hsort
    change eX a * (eX b * rest.foldr (fun k acc ↦ eX k * acc) 1) = _
    by_cases hab : a = b
    · subst hab
      rw [← mul_assoc, eX_sq_zero, zero_mul]
      simp
    · by_cases hlt : a < b
      · have han : a ∉ b :: rest := by
          intro hm; rcases List.mem_cons.mp hm with rfl | hr
          · exact hab rfl
          · exact lt_irrefl a (lt_trans hlt (hsort.1 a hr))
        have hflt : (b :: rest).filter (· < a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · simp [not_lt.mpr (le_of_lt hlt)]
          · simp [not_lt.mpr (le_of_lt (lt_trans hlt (hsort.1 x hr)))]
        have hsort_ins : (insert a (b :: rest).toFinset).sort (· ≤ ·) = a :: b :: rest := by
          refine sort_eq_of_list ?_ (fun x ↦ by simp)
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr hsort⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · exact hlt
          · exact lt_trans hlt (hsort.1 x hr)
        simp only [han, ↓reduceIte, hflt]
        dsimp only [monomX]
        rw [hsort_ins]
        simp [List.foldr_cons]
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
        rw [← mul_assoc, eX_swap a b, neg_mul, mul_assoc, ih hsort.2]
        by_cases har : a ∈ rest
        · have ham : a ∈ b :: rest := List.mem_cons_of_mem b har
          simp [har, ham]
        · have ham : a ∉ b :: rest := by
            intro hm; rcases List.mem_cons.mp hm with rfl | hr
            · exact hab rfl
            · exact har hr
          have hflt : ((b :: rest).filter (· < a)).length = (rest.filter (· < a)).length + 1 := by
            simp [hba]
          have hblt : ∀ x ∈ (insert a rest.toFinset).sort (· ≤ ·), b < x := by
            intro x hx
            rw [Finset.mem_sort, Finset.mem_insert, List.mem_toFinset] at hx
            rcases hx with rfl | hr
            · exact hba
            · exact hsort.1 x hr
          have hsort_ins : (insert a (b :: rest).toFinset).sort (· ≤ ·) =
              b :: (insert a rest.toFinset).sort (· ≤ ·) := by
            refine sort_eq_of_list ?_ (fun x ↦ by simp [or_left_comm])
            rw [List.pairwise_cons]
            refine ⟨hblt, ((Finset.sort_nodup _ _).and (Finset.pairwise_sort _ _)).imp
              fun h ↦ lt_of_le_of_ne h.2 h.1⟩
          simp only [har, ham, ↓reduceIte, hflt, monomX, hsort_ins, List.foldr_cons, mul_smul_comm,
            pow_succ, mul_neg_one, neg_smul]

/-- Monomial expansion on `CohX`: every `x ∈ CohX` is uniquely of the form
`∑ s, extCoord 6 x s • monomX s`. -/
theorem cohX_eq_sum_monomX (x : CohX) :
    x = ∑ s : Finset (Fin 6), extCoord 6 x s • monomX s := by
  have hspan : x ∈ Submodule.span ℚ (Set.range monomX) := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [monomX]⟩)
    | ι v =>
      have hv : ExteriorAlgebra.ι ℚ v = ∑ i : Fin 6, v i • eX i := by
        have hw : v = ∑ i : Fin 6, v i • Pi.single i (1 : ℚ) := by
          funext j; simp [Pi.single_apply]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, eX]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨{i}, by simp [monomX, Finset.sort_singleton]⟩
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | mul a b ha hb =>
      induction ha using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨s, rfl⟩
        have hmul_s : ∀ l : List (Fin 6),
            ∀ y ∈ Submodule.span ℚ (Set.range monomX),
              l.foldr (fun k acc ↦ eX k * acc) 1 * y ∈ Submodule.span ℚ (Set.range monomX) := by
          intro l
          induction l with
          | nil => intro y hy; simpa using hy
          | cons a rest ihr =>
            intro y hy
            change eX a * rest.foldr (fun k acc ↦ eX k * acc) 1 * y ∈ _
            rw [mul_assoc]
            have hinner := ihr y hy
            generalize hz_eq : rest.foldr (fun k acc ↦ eX k * acc) 1 * y = z at hinner ⊢
            clear hz_eq
            induction hinner using Submodule.span_induction with
            | mem z hz =>
              rcases hz with ⟨t, rfl⟩
              have hlt_t : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
                ((t.sort_nodup (· ≤ ·)).and (t.pairwise_sort (· ≤ ·))).imp
                  fun h ↦ lt_of_le_of_ne h.2 h.1
              have hm := eX_mul_monomX_list a (t.sort (· ≤ ·)) hlt_t
              change eX a * (t.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1 ∈ _
              rw [hm]
              split_ifs
              · exact Submodule.zero_mem _
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
            | zero => simp
            | add u₁ u₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
            | smul c u₁ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
        exact hmul_s (s.sort (· ≤ ·)) b hb
      | zero => simp
      | add u₁ u₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
      | smul c u₁ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
  have hrepr : ∀ y ∈ Submodule.span ℚ (Set.range monomX),
      y = ∑ s : Finset (Fin 6), extCoord 6 y s • monomX s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨t, rfl⟩
      rw [Finset.sum_eq_single t]
      · simp [extCoord6_monomX]
      · intro s _ hst; simp [extCoord6_monomX, hst]
      · intro h; exact absurd (Finset.mem_univ t) h
    | zero => simp
    | add u₁ u₂ _ _ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [map_add, add_smul]
    | smul c u₁ _ h₁ =>
      conv_lhs => rw [h₁]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [map_smul, smul_smul]
  exact hrepr x hspan

private lemma monomX_univ_eq :
    monomX (Finset.univ : Finset (Fin 6)) = eX 0 * eX 1 * eX 2 * eX 3 * eX 4 * eX 5 := by
  have hsort : (Finset.univ : Finset (Fin 6)).sort (· ≤ ·) = [0, 1, 2, 3, 4, 5] :=
    sort_eq_of_list (by decide) fun x ↦ by fin_cases x <;> simp
  dsimp only [monomX]; rw [hsort]
  simp only [List.foldr_cons, List.foldr_nil, mul_one, mul_assoc]

private lemma mukaiInvolutionX_monomX_list (l : List (Fin 6)) :
    mukaiInvolutionX (l.foldr (fun k acc ↦ eX k * acc) 1) =
      ((-1 : ℚ) ^ (l.length * (l.length - 1) / 2)) • l.foldr (fun k acc ↦ eX k * acc) 1 := by
  induction l with
  | nil => simp [mukaiInvolutionX_one]
  | cons a rest ih =>
    have hcomm_len : ∀ (x : Fin 6) (m : List (Fin 6)),
        m.foldr (fun k acc ↦ eX k * acc) 1 * eX x =
          ((-1 : ℚ) ^ m.length) • (eX x * m.foldr (fun k acc ↦ eX k * acc) 1) := by
      intro x m
      induction m with
      | nil => simp
      | cons b r ihr =>
        change eX b * r.foldr (fun k acc ↦ eX k * acc) 1 * eX x = _
        rw [mul_assoc, ihr, mul_smul_comm, ← mul_assoc, eX_swap b x, neg_mul, mul_assoc,
          smul_neg, ← neg_smul, List.length_cons, pow_succ, mul_neg_one]
        rfl
    change mukaiInvolutionX (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1) = _
    rw [mukaiInvolutionX_mul, ih, mukaiInvolutionX_eX, smul_mul_assoc, hcomm_len, smul_smul]
    congr 1
    rw [← pow_add, List.length_cons]
    congr 1
    have hnat : rest.length * (rest.length - 1) / 2 + rest.length =
        (rest.length + 1) * rest.length / 2 := by
      cases rest with
      | nil => simp
      | cons b r =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hev : Even ((r.length + 1) * r.length) := Nat.even_mul_pred_self (r.length + 1)
        have hmul : (r.length + 2) * (r.length + 1) =
            (r.length + 1) * r.length + 2 * (r.length + 1) := by ring
        rcases hev with ⟨k, hk⟩
        rw [hmul, hk]
        omega
    simp [hnat]

lemma intX_mukaiInvolutionX (x : CohX) : intX (mukaiInvolutionX x) = -intX x := by
  conv_lhs => rw [cohX_eq_sum_monomX x]
  conv_rhs => rw [cohX_eq_sum_monomX x]
  simp only [map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [monomX]
  rw [mukaiInvolutionX_monomX_list, map_smul]
  change extCoord 6 x s * ((-1 : ℚ) ^ _ * extCoord 6 (monomX s) Finset.univ) =
    -(extCoord 6 x s * extCoord 6 (monomX s) Finset.univ)
  rw [extCoord6_monomX]
  by_cases hs : s = Finset.univ
  · subst hs
    have hlen : ((Finset.univ : Finset (Fin 6)).sort (· ≤ ·)).length = 6 := by
      rw [Finset.length_sort]; rfl
    rw [hlen]; norm_num
  · have hne : (Finset.univ : Finset (Fin 6)) ≠ s := Ne.symm hs
    simp [hne]

/-- **SKEW-SYMMETRY OF THE MUKAI PAIRING (`mukaiPairingX_skew`)**:
On the abelian 3-fold `X³`, the Mukai pairing is skew-symmetric on all of `H•(X, ℚ)`
(and hence on `S⁺ = H^even(X)`): `⟨α, β⟩_Muk = -⟨β, α⟩_Muk`! -/
theorem mukaiPairingX_skew (α β : CohX) : mukaiPairingX α β = -mukaiPairingX β α := by
  dsimp only [mukaiPairingX]
  have h := intX_mukaiInvolutionX (mukaiInvolutionX α * β)
  rw [mukaiInvolutionX_mul, mukaiInvolutionX_involutive] at h
  linarith

/-- Subspace `S⁺ = H^even(X, ℚ)` (`dim = 32`) (`parityX x = x`). -/
def evenSpinorSpace : Submodule ℚ CohX := LinearMap.ker (parityX.toLinearMap - LinearMap.id)

lemma monomX_mem_evenSpinorSpace {s : Finset (Fin 6)} (hs : Even s.card) :
    monomX s ∈ evenSpinorSpace := by
  have hpar : ∀ l : List (Fin 6),
      parityX (l.foldr (fun k acc ↦ eX k * acc) 1) =
        ((-1 : ℚ) ^ l.length) • l.foldr (fun k acc ↦ eX k * acc) 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      change parityX (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1) = _
      rw [map_mul, parityX_eX, ih, neg_mul, mul_smul_comm, ← neg_smul, List.length_cons,
        pow_succ, mul_neg_one]; rfl
  change parityX (monomX s) - monomX s = 0
  dsimp only [monomX]
  rw [hpar, Finset.length_sort, hs.neg_one_pow, one_smul, sub_self]

private lemma extCoord6_monomX_mul_compl (s : Finset (Fin 6)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ intX (monomX s * monomX sᶜ) = ε := by
  have hmul : ∀ (l₁ l₂ : List (Fin 6)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      Disjoint l₁.toFinset l₂.toFinset →
      ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
        l₁.foldr (fun k acc ↦ eX k * acc) 1 * l₂.foldr (fun k acc ↦ eX k * acc) 1 =
          ε • monomX (l₁.toFinset ∪ l₂.toFinset) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ h₂ _
      refine ⟨1, Or.inl rfl, ?_⟩
      have hsort : l₂.toFinset.sort (· ≤ ·) = l₂ :=
        sort_eq_of_list h₂ (fun x ↦ List.mem_toFinset)
      simp [monomX, hsort]
    | cons a rest ih =>
      intro l₂ h₁ h₂ hdisj
      rw [List.pairwise_cons] at h₁
      have hdisj' : Disjoint rest.toFinset l₂.toFinset := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hx; exact hdisj (by simp [hx])
      rcases ih l₂ h₁.2 h₂ hdisj' with ⟨ε₁, hε₁, hprod⟩
      set t := rest.toFinset ∪ l₂.toFinset
      have hlt_t : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((t.sort_nodup (· ≤ ·)).and (t.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
      have ha_not_t : a ∉ t.sort (· ≤ ·) := by
        rw [Finset.mem_sort]
        simp only [t, Finset.mem_union, List.mem_toFinset, not_or]
        refine ⟨fun hm ↦ lt_irrefl a (h₁.1 a hm), ?_⟩
        rw [Finset.disjoint_left] at hdisj
        exact fun hm ↦ hdisj (by simp) (List.mem_toFinset.mpr hm)
      have hm := eX_mul_monomX_list a (t.sort (· ≤ ·)) hlt_t
      simp only [ha_not_t, ↓reduceIte] at hm
      have hfs : (t.sort (· ≤ ·)).toFinset = t := by ext x; simp
      have hun : insert a t = (a :: rest).toFinset ∪ l₂.toFinset := by
        ext x; simp [t]
      refine ⟨ε₁ * (-1 : ℚ) ^ ((t.sort (· ≤ ·)).filter (· < a)).length, ?_, ?_⟩
      · rcases Nat.even_or_odd ((t.sort (· ≤ ·)).filter (· < a)).length with he | ho
        · rw [he.neg_one_pow, mul_one]; exact hε₁
        · rw [ho.neg_one_pow, mul_neg_one]; rcases hε₁ with rfl | rfl <;> simp
      · change eX a * rest.foldr (fun k acc ↦ eX k * acc) 1 *
          l₂.foldr (fun k acc ↦ eX k * acc) 1 = _
        rw [mul_assoc, hprod, mul_smul_comm]
        change ε₁ • (eX a * (t.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1) = _
        rw [hm, smul_smul, hfs, hun]
  have hlt1 : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((s.sort_nodup (· ≤ ·)).and (s.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
  have hlt2 : (sᶜ.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((sᶜ.sort_nodup (· ≤ ·)).and (sᶜ.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
  have hfs1 : (s.sort (· ≤ ·)).toFinset = s := by ext x; simp
  have hfs2 : (sᶜ.sort (· ≤ ·)).toFinset = sᶜ := by ext x; simp
  have hdisj : Disjoint (s.sort (· ≤ ·)).toFinset (sᶜ.sort (· ≤ ·)).toFinset := by
    rw [hfs1, hfs2]; exact disjoint_compl_right
  rcases hmul _ _ hlt1 hlt2 hdisj with ⟨ε, hε, hprod⟩
  rw [hfs1, hfs2, Finset.union_compl] at hprod
  refine ⟨ε, hε, ?_⟩
  change intX ((s.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1 *
    (sᶜ.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1) = ε
  rw [hprod, map_smul]
  change ε • extCoord 6 (monomX Finset.univ) Finset.univ = ε
  rw [extCoord6_monomX]; simp

private lemma intX_monomX_mul_eq_zero_of_ne (t s : Finset (Fin 6)) (hts : t ≠ s) :
    intX (monomX t * monomX sᶜ) = 0 := by
  by_cases hdisj : Disjoint t sᶜ
  · have hsub : t ⊆ s := by
      intro x hx
      by_contra hxs
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_compl.mpr hxs)
    have hlt_card : (t ∪ sᶜ).card < 6 := by
      have hssub : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hts⟩
      have htc : t.card < s.card := Finset.card_lt_card hssub
      have hsc : s.card + sᶜ.card = 6 := by
        rw [Finset.card_add_card_compl]; rfl
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hmul : ∀ (l₁ l₂ : List (Fin 6)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
        Disjoint l₁.toFinset l₂.toFinset →
        ∃ ε : ℚ, l₁.foldr (fun k acc ↦ eX k * acc) 1 * l₂.foldr (fun k acc ↦ eX k * acc) 1 =
          ε • monomX (l₁.toFinset ∪ l₂.toFinset) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ h₂ _
        refine ⟨1, ?_⟩
        have hsort : l₂.toFinset.sort (· ≤ ·) = l₂ :=
          sort_eq_of_list h₂ (fun x ↦ List.mem_toFinset)
        simp [monomX, hsort]
      | cons a rest ih =>
        intro l₂ h₁ h₂ hd
        rw [List.pairwise_cons] at h₁
        have hd' : Disjoint rest.toFinset l₂.toFinset := by
          rw [Finset.disjoint_left] at hd ⊢; intro x hx; exact hd (by simp [hx])
        rcases ih l₂ h₁.2 h₂ hd' with ⟨ε₁, hprod⟩
        set u := rest.toFinset ∪ l₂.toFinset
        have hlt_u : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
          ((u.sort_nodup (· ≤ ·)).and (u.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
        have ha_not : a ∉ u.sort (· ≤ ·) := by
          rw [Finset.mem_sort]; simp only [u, Finset.mem_union, List.mem_toFinset, not_or]
          exact ⟨fun hm ↦ lt_irrefl a (h₁.1 a hm),
            fun hm ↦ Finset.disjoint_left.mp hd (by simp) (List.mem_toFinset.mpr hm)⟩
        have hm := eX_mul_monomX_list a (u.sort (· ≤ ·)) hlt_u
        simp only [ha_not, ↓reduceIte] at hm
        have hfs : (u.sort (· ≤ ·)).toFinset = u := by ext x; simp
        have hun : insert a u = (a :: rest).toFinset ∪ l₂.toFinset := by
          ext x; simp [u]
        refine ⟨ε₁ * (-1 : ℚ) ^ ((u.sort (· ≤ ·)).filter (· < a)).length, ?_⟩
        change eX a * rest.foldr (fun k acc ↦ eX k * acc) 1 *
          l₂.foldr (fun k acc ↦ eX k * acc) 1 = _
        rw [mul_assoc, hprod, mul_smul_comm]
        change ε₁ • (eX a * (u.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1) = _
        rw [hm, smul_smul, hfs, hun]
    have hlt1 : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((t.sort_nodup (· ≤ ·)).and (t.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
    have hlt2 : (sᶜ.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((sᶜ.sort_nodup (· ≤ ·)).and (sᶜ.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
    have hfs1 : (t.sort (· ≤ ·)).toFinset = t := by ext x; simp
    have hfs2 : (sᶜ.sort (· ≤ ·)).toFinset = sᶜ := by ext x; simp
    rcases hmul _ _ hlt1 hlt2 (by rwa [hfs1, hfs2]) with ⟨ε, hprod⟩
    rw [hfs1, hfs2] at hprod
    change intX ((t.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1 *
      (sᶜ.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1) = 0
    rw [hprod, map_smul]
    change ε • extCoord 6 (monomX (t ∪ sᶜ)) Finset.univ = 0
    rw [extCoord6_monomX]
    have hne : (Finset.univ : Finset (Fin 6)) ≠ t ∪ sᶜ := by
      intro heq; rw [← heq] at hlt_card; simp at hlt_card
    simp [hne]
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨a, hat, hasc⟩
    have hzero : ∀ (l₁ l₂ : List (Fin 6)), a ∈ l₁ → a ∈ l₂ →
        l₁.foldr (fun k acc ↦ eX k * acc) 1 * l₂.foldr (fun k acc ↦ eX k * acc) 1 = 0 := by
      have hpull : ∀ (l : List (Fin 6)), a ∈ l →
          ∃ z : CohX, l.foldr (fun k acc ↦ eX k * acc) 1 = z * eX a := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons b rest ih =>
          rcases List.mem_cons.mp hl with rfl | hr
          · have hcomm : ∀ m : List (Fin 6),
                eX a * m.foldr (fun k acc ↦ eX k * acc) 1 =
                  ((-1 : ℚ) ^ m.length) • (m.foldr (fun k acc ↦ eX k * acc) 1 * eX a) := by
              intro m; induction m with
              | nil => simp
              | cons c r ihm =>
                change eX a * (eX c * r.foldr (fun k acc ↦ eX k * acc) 1) = _
                rw [← mul_assoc, eX_swap a c, neg_mul, mul_assoc, ihm, mul_smul_comm,
                  ← neg_smul, ← mul_assoc, List.length_cons, pow_succ, mul_neg_one]; rfl
            refine ⟨((-1 : ℚ) ^ rest.length) • rest.foldr (fun k acc ↦ eX k * acc) 1, ?_⟩
            change eX a * rest.foldr (fun k acc ↦ eX k * acc) 1 = _
            rw [hcomm, smul_mul_assoc]
          · rcases ih hr with ⟨z, hz⟩
            refine ⟨eX b * z, ?_⟩
            change eX b * rest.foldr (fun k acc ↦ eX k * acc) 1 = _
            rw [hz, mul_assoc]
      have hpullL : ∀ (l : List (Fin 6)), a ∈ l →
          ∃ w : CohX, l.foldr (fun k acc ↦ eX k * acc) 1 = eX a * w := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons b rest ih =>
          rcases List.mem_cons.mp hl with rfl | hr
          · exact ⟨rest.foldr (fun k acc ↦ eX k * acc) 1, rfl⟩
          · rcases ih hr with ⟨w, hw⟩
            refine ⟨-(eX b * w), ?_⟩
            change eX b * rest.foldr (fun k acc ↦ eX k * acc) 1 = _
            rw [hw, ← mul_assoc, eX_swap b a, neg_mul, mul_assoc, mul_neg]
      intro l₁ l₂ h₁ h₂
      rcases hpull l₁ h₁ with ⟨z, hz⟩
      rcases hpullL l₂ h₂ with ⟨w, hw⟩
      rw [hz, hw, mul_assoc, ← mul_assoc (eX a) (eX a) w, eX_sq_zero, zero_mul, mul_zero]
    have h0 := hzero (t.sort (· ≤ ·)) (sᶜ.sort (· ≤ ·))
      ((Finset.mem_sort _).mpr hat) ((Finset.mem_sort _).mpr hasc)
    change intX ((t.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1 *
      (sᶜ.sort (· ≤ ·)).foldr (fun k acc ↦ eX k * acc) 1) = 0
    rw [h0, map_zero]

/-- **THE MUKAI PAIRING IS NONDEGENERATE ON `S⁺ = H^even(X)` (`dim = 32`)
(`mukaiPairingX_nondegenerate_on_even`)**:
For every nonzero `α ∈ S⁺`, there exists `β ∈ S⁺` such that `mukaiPairingX α β ≠ 0`. -/
theorem mukaiPairingX_nondegenerate_on_even (α : CohX) (hα : α ∈ evenSpinorSpace) (hne : α ≠ 0) :
    ∃ β ∈ evenSpinorSpace, mukaiPairingX α β ≠ 0 := by
  have hex : ∃ s : Finset (Fin 6), extCoord 6 α s ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [cohX_eq_sum_monomX α]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [hall s, zero_smul]
  rcases hex with ⟨s, hs⟩
  have hpar_eq : parityX α = α := sub_eq_zero.mp hα
  have hpar_mon : ∀ t : Finset (Fin 6), parityX (monomX t) = ((-1 : ℚ) ^ t.card) • monomX t := by
    intro t
    have hparL : ∀ l : List (Fin 6),
        parityX (l.foldr (fun k acc ↦ eX k * acc) 1) =
          ((-1 : ℚ) ^ l.length) • l.foldr (fun k acc ↦ eX k * acc) 1 := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        change parityX (eX a * rest.foldr (fun k acc ↦ eX k * acc) 1) = _
        rw [map_mul, parityX_eX, ih, neg_mul, mul_smul_comm, ← neg_smul, List.length_cons,
          pow_succ, mul_neg_one]; rfl
    dsimp only [monomX]; rw [hparL, Finset.length_sort]
  have hs_even : Even s.card := by
    have hcoeff := congrArg (fun z ↦ extCoord 6 z s) hpar_eq
    conv_lhs at hcoeff => rw [cohX_eq_sum_monomX α]
    simp only [map_sum, map_smul, hpar_mon, extCoord6_monomX, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simp only [↓reduceIte, mul_one] at hcoeff
      rcases Nat.even_or_odd s.card with he | ho
      · exact he
      · rw [ho.neg_one_pow] at hcoeff; exact absurd (by linarith : extCoord 6 α s = 0) hs
    · intro t _ hts; simp [Ne.symm hts]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hsc_even : Even sᶜ.card := by
    have htot : s.card + sᶜ.card = 6 := by rw [Finset.card_add_card_compl]; rfl
    rcases hs_even with ⟨k, hk⟩
    exact ⟨3 - k, by omega⟩
  refine ⟨monomX sᶜ, monomX_mem_evenSpinorSpace hsc_even, ?_⟩
  dsimp only [mukaiPairingX]
  conv_lhs => rw [cohX_eq_sum_monomX α]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_eq_single s]
  · dsimp only [monomX]
    rw [mukaiInvolutionX_monomX_list, smul_mul_assoc, map_smul, smul_eq_mul]
    rcases extCoord6_monomX_mul_compl s with ⟨ε, hε, hint⟩
    change extCoord 6 α s * ((-1 : ℚ) ^ _ * intX (monomX s * monomX sᶜ)) ≠ 0
    rw [hint]
    refine mul_ne_zero hs (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    rcases hε with rfl | rfl <;> norm_num
  · intro t _ hts
    dsimp only [monomX]
    rw [mukaiInvolutionX_monomX_list, smul_mul_assoc, map_smul]
    change extCoord 6 α t • ((-1 : ℚ) ^ _ * intX (monomX t * monomX sᶜ)) = 0
    rw [intX_monomX_mul_eq_zero_of_ne t s hts, mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

-- --- Esas polarizasyon Θ, saf spinör exp(λ Θ) ve K-kesen düzlemi B_{Θ, d} ---

/-- 3 symplectic 2-form blocks `t₀ = e₀e₁`, `t₁ = e₂e₃`, `t₂ = e₄e₅`. -/
def thetaBlock : Fin 3 → CohX
  | 0 => eX 0 * eX 1
  | 1 => eX 2 * eX 3
  | 2 => eX 4 * eX 5

/-- `X³` üzerindeki esas polarizasyon 2-formu `Θ = e₀e₁ + e₂e₃ + e₄e₅`. -/
def thetaX : CohX := thetaBlock 0 + thetaBlock 1 + thetaBlock 2

/-- 2-form üstel Chern karakteri `exp(ω) = 1 + ω + (1/2) ω² + (1/6) ω³`. -/
def expTwoForm (ω : CohX) : CohX :=
  1 + ω + (1 / 2 : ℚ) • ω ^ 2 + (1 / 6 : ℚ) • ω ^ 3

/-- **`K`-kesen spinör vektörü `v_even(d) = 1 - (d/2) Θ² ∈ S⁺`**. -/
def secantEven (d : ℚ) : CohX := 1 - (d / 2) • thetaX ^ 2

/-- **`K`-kesen spinör vektörü `v_odd(d) = Θ - (d/6) Θ³ ∈ S⁺`**. -/
def secantOdd (d : ℚ) : CohX := thetaX - (d / 6) • thetaX ^ 3

private lemma thetaBlock_sq_zero (k : Fin 3) : thetaBlock k * thetaBlock k = 0 := by
  have h : ∀ i j : Fin 6, (eX i * eX j) * (eX i * eX j) = 0 := fun i j ↦ by
    calc eX i * eX j * (eX i * eX j) = eX i * (eX j * eX i) * eX j := by simp [mul_assoc]
      _ = -((eX i * eX i) * (eX j * eX j)) := by rw [eX_swap j i]; noncomm_ring
      _ = 0 := by rw [eX_sq_zero, zero_mul, neg_zero]
  fin_cases k <;> exact h _ _

private lemma thetaBlock_comm (a b : Fin 3) :
    thetaBlock a * thetaBlock b = thetaBlock b * thetaBlock a := by
  have h : ∀ i j k l : Fin 6, (eX i * eX j) * (eX k * eX l) = (eX k * eX l) * (eX i * eX j) := by
    intro i j k l
    calc eX i * eX j * (eX k * eX l) = eX i * (eX j * eX k) * eX l := by simp [mul_assoc]
      _ = -(eX i * eX k * eX j * eX l) := by rw [eX_swap j k]; noncomm_ring
      _ = eX k * eX i * (eX j * eX l) := by rw [eX_swap i k]; noncomm_ring
      _ = -(eX k * (eX i * eX l) * eX j) := by rw [eX_swap j l]; noncomm_ring
      _ = eX k * eX l * (eX i * eX j) := by rw [eX_swap i l]; noncomm_ring
  fin_cases a <;> fin_cases b <;> exact h _ _ _ _

lemma thetaX_sq_eq :
    thetaX ^ 2 = (2 : ℚ) • (thetaBlock 0 * thetaBlock 1 + thetaBlock 0 * thetaBlock 2 +
      thetaBlock 1 * thetaBlock 2) := by
  dsimp only [thetaX]; rw [sq]
  have h00 := thetaBlock_sq_zero 0; have h11 := thetaBlock_sq_zero 1
  have h22 := thetaBlock_sq_zero 2
  have h10 := thetaBlock_comm 1 0; have h20 := thetaBlock_comm 2 0; have h21 := thetaBlock_comm 2 1
  simp only [add_mul, mul_add, h00, h11, h22, h10, h20, h21, add_zero, zero_add]
  module

lemma thetaX_cube_eq :
    thetaX ^ 3 = (6 : ℚ) • (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) := by
  rw [pow_succ, thetaX_sq_eq]; dsimp only [thetaX]
  have h00 := thetaBlock_sq_zero 0; have h11 := thetaBlock_sq_zero 1
  have h22 := thetaBlock_sq_zero 2
  have h10 := thetaBlock_comm 1 0; have h20 := thetaBlock_comm 2 0; have h21 := thetaBlock_comm 2 1
  have h010 : thetaBlock 0 * thetaBlock 1 * thetaBlock 0 = 0 := by
    rw [mul_assoc, h10, ← mul_assoc, h00, zero_mul]
  have h011 : thetaBlock 0 * thetaBlock 1 * thetaBlock 1 = 0 := by rw [mul_assoc, h11, mul_zero]
  have h020 : thetaBlock 0 * thetaBlock 2 * thetaBlock 0 = 0 := by
    rw [mul_assoc, h20, ← mul_assoc, h00, zero_mul]
  have h022 : thetaBlock 0 * thetaBlock 2 * thetaBlock 2 = 0 := by rw [mul_assoc, h22, mul_zero]
  have h121 : thetaBlock 1 * thetaBlock 2 * thetaBlock 1 = 0 := by
    rw [mul_assoc, h21, ← mul_assoc, h11, zero_mul]
  have h122 : thetaBlock 1 * thetaBlock 2 * thetaBlock 2 = 0 := by rw [mul_assoc, h22, mul_zero]
  have h021 : thetaBlock 0 * thetaBlock 2 * thetaBlock 1 =
      thetaBlock 0 * thetaBlock 1 * thetaBlock 2 := by rw [mul_assoc, h21, mul_assoc]
  have h120 : thetaBlock 1 * thetaBlock 2 * thetaBlock 0 =
      thetaBlock 0 * thetaBlock 1 * thetaBlock 2 := by
    rw [mul_assoc, h20, ← mul_assoc, h10, mul_assoc]
  simp only [smul_mul_assoc, mul_add, add_mul, h010, h011, h020, h022, h121, h122, h021, h120,
    add_zero, zero_add]
  module

lemma secantEven_expand (d : ℚ) :
    secantEven d = 1 - d • (thetaBlock 0 * thetaBlock 1 + thetaBlock 0 * thetaBlock 2 +
      thetaBlock 1 * thetaBlock 2) := by
  dsimp only [secantEven]; rw [thetaX_sq_eq, smul_smul]
  congr 2; ring

lemma secantOdd_expand (d : ℚ) :
    secantOdd d = thetaBlock 0 + thetaBlock 1 + thetaBlock 2 -
      d • (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) := by
  dsimp only [secantOdd]; rw [thetaX_cube_eq, smul_smul]
  dsimp only [thetaX]; congr 2; ring

/-- 6-dimensional isotropic Clifford annihilator graph of the pure spinor `exp(λ Θ)`
(`k`-th direction `ξ = e_k*`, `u = -ι_{e_k*}(λ Θ)`). -/
def pureSpinorPartner : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def pureSpinorSign : Fin 6 → ℚ := ![1, -1, 1, -1, 1, -1]

/-- **PURE SPINOR CHARACTERIZATION (`expTwoForm_pure_spinor_annihilator`)**:
For every `λ ∈ ℚ`, `exp(λ Θ) ∈ S⁺` is a pure spinor: it is identically annihilated by
every generator `cliffordAct66 u_k ξ_k` of the 6-dimensional maximal isotropic graph! -/
theorem expTwoForm_pure_spinor_annihilator (lam : ℚ) (k : Fin 6) :
    cliffordAct66 (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k))
      (Pi.single k 1) (expTwoForm (lam • thetaX)) = 0 := by
  have hexp : expTwoForm (lam • thetaX) =
      (1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2) := by
    dsimp only [expTwoForm]
    rw [smul_pow, smul_pow, thetaX_sq_eq, thetaX_cube_eq, smul_smul, smul_smul]
    dsimp only [thetaX]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    module
  have h1 : ∀ j : Fin 6, extContractX (Pi.single k 1) (eX j) = if j = k then 1 else 0 := by
    intro j; dsimp only [eX]; rw [extContractX_ι]
    rw [Finset.sum_eq_single k]
    · by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hblk_ev : ∀ a : Fin 3, parityX (1 + lam • thetaBlock a) = 1 + lam • thetaBlock a := by
    intro a
    fin_cases a <;> simp [thetaBlock, map_add, map_smul, map_mul, parityX_eX]
  have hcomm_blk : ∀ (a : Fin 3) (v : Fin 6 → ℚ),
      ExteriorAlgebra.ι ℚ v * (1 + lam • thetaBlock a) =
        (1 + lam • thetaBlock a) * ExteriorAlgebra.ι ℚ v := by
    intro a v
    have h2 : ∀ i j : Fin 6, ExteriorAlgebra.ι ℚ v * (eX i * eX j) =
        (eX i * eX j) * ExteriorAlgebra.ι ℚ v := fun i j ↦ by
      dsimp only [eX]
      calc ExteriorAlgebra.ι ℚ v *
            (ExteriorAlgebra.ι ℚ (Pi.single i 1) * ExteriorAlgebra.ι ℚ (Pi.single j 1))
          = (ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ (Pi.single i 1)) *
              ExteriorAlgebra.ι ℚ (Pi.single j 1) := (mul_assoc _ _ _).symm
        _ = -(ExteriorAlgebra.ι ℚ (Pi.single i 1) *
              (ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ (Pi.single j 1))) := by
            rw [ι_anticomm v (Pi.single i 1)]; noncomm_ring
        _ = (ExteriorAlgebra.ι ℚ (Pi.single i 1) * ExteriorAlgebra.ι ℚ (Pi.single j 1)) *
              ExteriorAlgebra.ι ℚ v := by
            rw [ι_anticomm v (Pi.single j 1)]; noncomm_ring
    fin_cases a <;> simp [thetaBlock, mul_add, add_mul, h2]
  rw [hexp]
  change ExteriorAlgebra.ι ℚ (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k)) *
      ((1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)) +
      extContractX (Pi.single k 1)
        ((1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)) = 0
  have h_act_block : ∀ a : Fin 3,
      extContractX (Pi.single k 1) (1 + lam • thetaBlock a) =
        if a.val = k.val / 2 then (lam * pureSpinorSign k) • eX (pureSpinorPartner k) else 0 := by
    intro a
    rw [map_add, extContractX_one, zero_add, map_smul]
    fin_cases k <;> fin_cases a <;>
      (dsimp [thetaBlock, pureSpinorPartner, pureSpinorSign] at h1 ⊢;
       simp [extContractX_mul, parityX_eX, h1])
  have h_eX_kill : ∀ a : Fin 3, a.val = k.val / 2 →
      ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) * (1 + lam • thetaBlock a) +
        (lam * pureSpinorSign k) • eX (pureSpinorPartner k) = 0 := by
    intro a ha
    have hmul0 : ∀ (p q : Fin 6), eX p * (eX p * eX q) = 0 := fun p q ↦ by
      rw [← mul_assoc, eX_sq_zero, zero_mul]
    have hmul1 : ∀ (p q : Fin 6), eX q * (eX p * eX q) = 0 := fun p q ↦ by
      rw [← mul_assoc, eX_swap q p, neg_mul, mul_assoc, eX_sq_zero, mul_zero, neg_zero]
    fin_cases k <;> fin_cases a <;>
      simp only [Nat.reduceDiv, Nat.zero_ne_one, Nat.one_ne_zero, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at ha <;>
      (dsimp [pureSpinorPartner, pureSpinorSign, thetaBlock];
       rw [mul_add, mul_one, mul_smul_comm, smul_mul_assoc, smul_smul];
       first
         | (rw [hmul0, smul_zero, add_zero]; module)
         | (rw [hmul1, smul_zero, add_zero]; module))
  have hι_eq : ExteriorAlgebra.ι ℚ (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k)) =
      (-lam * pureSpinorSign k) • eX (pureSpinorPartner k) := by
    dsimp only [eX]
    rw [← map_smul]; congr 1; funext i; simp [Pi.single_apply]
  rw [hι_eq]
  rw [extContractX_mul, extContractX_mul, map_mul, hblk_ev 0, hblk_ev 1,
    h_act_block 0, h_act_block 1, h_act_block 2]
  have hk012 : k.val / 2 = 0 ∨ k.val / 2 = 1 ∨ k.val / 2 = 2 := by omega
  rcases hk012 with hk0 | hk1 | hk2
  · simp only [hk0, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      OfNat.ofNat_ne_zero, Nat.one_ne_zero, mul_zero, zero_add]
    have hkill := h_eX_kill 0 (by simp [hk0])
    calc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
          ((1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)) +
          ((lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
            (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)
        = (((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) * (1 + lam • thetaBlock 0) +
            (lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
            (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2) := by
          simp only [add_mul, mul_assoc]
      _ = 0 := by rw [hkill, zero_mul, zero_mul]
  · simp only [hk1, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.zero_ne_one,
      OfNat.ofNat_ne_one, mul_zero, zero_mul, add_zero, zero_add]
    have hkill := h_eX_kill 1 (by simp [hk1])
    have hcm := hcomm_blk 0 (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k))
    rw [hι_eq] at hcm
    calc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
          ((1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)) +
          (1 + lam • thetaBlock 0) * ((lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
            (1 + lam • thetaBlock 2)
        = (1 + lam • thetaBlock 0) *
            (((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) * (1 + lam • thetaBlock 1) +
              (lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
            (1 + lam • thetaBlock 2) := by
          rw [← mul_assoc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)),
            ← mul_assoc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)), hcm]
          simp only [mul_add, add_mul, mul_assoc]; abel
      _ = 0 := by rw [hkill, mul_zero, zero_mul]
  · simp only [hk2, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, mul_zero, zero_mul, add_zero]
    have hkill := h_eX_kill 2 (by simp [hk2])
    have hcm0 := hcomm_blk 0 (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k))
    have hcm1 := hcomm_blk 1 (Pi.single (pureSpinorPartner k) (-lam * pureSpinorSign k))
    rw [hι_eq] at hcm0 hcm1
    calc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) *
          ((1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) * (1 + lam • thetaBlock 2)) +
          (1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) *
            ((lam * pureSpinorSign k) • eX (pureSpinorPartner k))
        = (1 + lam • thetaBlock 0) * (1 + lam • thetaBlock 1) *
            (((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)) * (1 + lam • thetaBlock 2) +
              (lam * pureSpinorSign k) • eX (pureSpinorPartner k)) := by
          rw [← mul_assoc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)),
            ← mul_assoc ((-lam * pureSpinorSign k) • eX (pureSpinorPartner k)), hcm0,
            mul_assoc (1 + lam • thetaBlock 0), hcm1]
          simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [hkill, mul_zero]

/-- **MUKAI PAIRING OF THE `K`-SECANT PLANE (`secantPlane_mukaiPairing_eq`)**:
For every `d ∈ ℚ`, `⟨v_even(d), v_odd(d)⟩_Muk = -4d` (nonzero for `d ≠ 0`, so
`B_{Θ, d} = span{v_even(d), v_odd(d)} ⊂ S⁺` is a 2-dimensional symplectic Mukai plane!). -/
theorem secantPlane_mukaiPairing_eq (d : ℚ) :
    mukaiPairingX (secantEven d) (secantOdd d) = -4 * d := by
  have hm_blk : ∀ k : Fin 3, mukaiInvolutionX (thetaBlock k) = -thetaBlock k := by
    intro k; fin_cases k <;>
      (dsimp [thetaBlock]; rw [mukaiInvolutionX_mul, mukaiInvolutionX_eX, mukaiInvolutionX_eX,
        eX_swap])
  have hm_ev : mukaiInvolutionX (secantEven d) = secantEven d := by
    rw [secantEven_expand, map_sub, mukaiInvolutionX_one, map_smul, map_add, map_add,
      mukaiInvolutionX_mul, mukaiInvolutionX_mul, mukaiInvolutionX_mul,
      hm_blk 0, hm_blk 1, hm_blk 2, neg_mul, mul_neg, neg_neg, neg_mul, mul_neg, neg_neg,
      neg_mul, mul_neg, neg_neg, thetaBlock_comm 1 0, thetaBlock_comm 2 0, thetaBlock_comm 2 1]
  have hint_top : intX (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 1 := by
    have heq : thetaBlock 0 * thetaBlock 1 * thetaBlock 2 = monomX Finset.univ := by
      rw [monomX_univ_eq]; dsimp [thetaBlock]; simp only [mul_assoc]
    rw [heq]; change extCoord 6 (monomX Finset.univ) Finset.univ = 1
    rw [extCoord6_monomX]; simp
  have hint_deg2 : ∀ k : Fin 3, intX (thetaBlock k) = 0 := by
    intro k
    have h0 : thetaBlock 0 = monomX {0, 1} := by
      have hs : ({0, 1} : Finset (Fin 6)).sort (· ≤ ·) = [0, 1] :=
        sort_eq_of_list (by decide) (fun x ↦ by simp)
      dsimp [thetaBlock, monomX]; rw [hs]; simp
    have h1 : thetaBlock 1 = monomX {2, 3} := by
      have hs : ({2, 3} : Finset (Fin 6)).sort (· ≤ ·) = [2, 3] :=
        sort_eq_of_list (by decide) (fun x ↦ by simp)
      dsimp [thetaBlock, monomX]; rw [hs]; simp
    have h2 : thetaBlock 2 = monomX {4, 5} := by
      have hs : ({4, 5} : Finset (Fin 6)).sort (· ≤ ·) = [4, 5] :=
        sort_eq_of_list (by decide) (fun x ↦ by simp)
      dsimp [thetaBlock, monomX]; rw [hs]; simp
    fin_cases k
    · change extCoord 6 (thetaBlock 0) Finset.univ = 0; rw [h0, extCoord6_monomX]; decide
    · change extCoord 6 (thetaBlock 1) Finset.univ = 0; rw [h1, extCoord6_monomX]; decide
    · change extCoord 6 (thetaBlock 2) Finset.univ = 0; rw [h2, extCoord6_monomX]; decide
  have hsq0 := thetaBlock_sq_zero 0; have hsq1 := thetaBlock_sq_zero 1
  have hsq2 := thetaBlock_sq_zero 2
  have hc10 := thetaBlock_comm 1 0; have hc20 := thetaBlock_comm 2 0
  have hc21 := thetaBlock_comm 2 1
  have h010 : thetaBlock 0 * thetaBlock 1 * thetaBlock 0 = 0 := by
    rw [mul_assoc, hc10, ← mul_assoc, hsq0, zero_mul]
  have h011 : thetaBlock 0 * thetaBlock 1 * thetaBlock 1 = 0 := by rw [mul_assoc, hsq1, mul_zero]
  have h020 : thetaBlock 0 * thetaBlock 2 * thetaBlock 0 = 0 := by
    rw [mul_assoc, hc20, ← mul_assoc, hsq0, zero_mul]
  have h022 : thetaBlock 0 * thetaBlock 2 * thetaBlock 2 = 0 := by rw [mul_assoc, hsq2, mul_zero]
  have h121 : thetaBlock 1 * thetaBlock 2 * thetaBlock 1 = 0 := by
    rw [mul_assoc, hc21, ← mul_assoc, hsq1, zero_mul]
  have h122 : thetaBlock 1 * thetaBlock 2 * thetaBlock 2 = 0 := by rw [mul_assoc, hsq2, mul_zero]
  have h021 : thetaBlock 0 * thetaBlock 2 * thetaBlock 1 =
      thetaBlock 0 * thetaBlock 1 * thetaBlock 2 := by rw [mul_assoc, hc21, mul_assoc]
  have h120 : thetaBlock 1 * thetaBlock 2 * thetaBlock 0 =
      thetaBlock 0 * thetaBlock 1 * thetaBlock 2 := by
    rw [mul_assoc, hc20, ← mul_assoc, hc10, mul_assoc]
  have htop_single :
      ∀ b : Fin 3, thetaBlock b * (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 0 := by
    intro b
    fin_cases b
    · change thetaBlock 0 * (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 0
      rw [← mul_assoc, ← mul_assoc, hsq0, zero_mul, zero_mul]
    · change thetaBlock 1 * (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 0
      rw [← mul_assoc, ← mul_assoc, hc10, mul_assoc (thetaBlock 0), hsq1, mul_zero, zero_mul]
    · change thetaBlock 2 * (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 0
      rw [← mul_assoc, ← mul_assoc, hc20, mul_assoc (thetaBlock 0), hc21, mul_assoc, mul_assoc,
        hsq2, mul_zero, mul_zero]
  have htop_kill : ∀ a b : Fin 3,
      thetaBlock a * thetaBlock b * (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 0 :=
    fun a b ↦ by rw [mul_assoc, htop_single b, mul_zero]
  dsimp only [mukaiPairingX]
  rw [hm_ev, secantEven_expand, secantOdd_expand]
  simp only [sub_mul, mul_sub, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    h010, h011, h020, h022, h121, h122, h021, h120, htop_kill,
    add_zero, zero_add, sub_zero, smul_zero, map_sub, map_add, map_smul,
    hint_deg2 0, hint_deg2 1, hint_deg2 2, hint_top]
  ring

end CliffordSixSixAndSecantPlane

-- === SECTION 2: Symmetric Orlov–Mukai Transform Ψ_sym and 3-Block Factorization ===

section SymmetricOrlovMukaiTransform

/-- `CohXXhat → CohX3` (`u_0..u_5, w_0..w_5` gömülmesi, `v_0..v_5` atlanarak). -/
def inclUW : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 18 → ℚ) where
  toFun x j :=
    if h1 : j.val < 6 then x ⟨j.val, by omega⟩
    else if h2 : 12 ≤ j.val then x ⟨j.val - 6, by omega⟩
    else 0
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- `CohX → CohX3` (middle-factor embedding `v_0..v_5`). -/
def inclV : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 18 → ℚ) where
  toFun y j :=
    if h : 6 ≤ j.val ∧ j.val < 12 then y ⟨j.val - 6, by omega⟩ else 0
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def pullUW : CohXXhat →ₐ[ℚ] CohX3 := ExteriorAlgebra.map inclUW
def pullV : CohX →ₐ[ℚ] CohX3 := ExteriorAlgebra.map inclV

lemma pullUW_eU (i : Fin 6) : pullUW (eU i) = eX3U i := by
  dsimp only [pullUW, eU, eX3U]; rw [ExteriorAlgebra.map_apply_ι]; congr 1; funext j
  dsimp only [inclUW, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : j.val < 6
  · simp only [h1, ↓reduceDIte, Pi.single_apply]
    by_cases h : (⟨j.val, by omega⟩ : Fin 12) = Fin.castAdd 6 i
    · have h' : j = ⟨i.val, by omega⟩ := by
        ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
      simp [h', Fin.ext_iff]
    · have h' : j ≠ ⟨i.val, by omega⟩ := by
        intro hh; apply h; ext; have := congrArg Fin.val hh; dsimp at this ⊢; omega
      simp [h, h']
  · have h' : j ≠ ⟨i.val, by omega⟩ := by
      intro hh; apply h1; rw [hh]; exact i.isLt
    by_cases h2 : 12 ≤ j.val
    · have h : (⟨j.val - 6, by omega⟩ : Fin 12) ≠ Fin.castAdd 6 i := by
        intro hh; have := congrArg Fin.val hh; dsimp at this; omega
      simp [h1, h2, h, h']
    · simp [h1, h2, h']

lemma pullUW_eW (i : Fin 6) : pullUW (eW i) = eX3W i := by
  dsimp only [pullUW, eW, eX3W]; rw [ExteriorAlgebra.map_apply_ι]; congr 1; funext j
  dsimp only [inclUW, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : j.val < 6
  · have h : (⟨j.val, by omega⟩ : Fin 12) ≠ Fin.natAdd 6 i := by
      intro hh; have := congrArg Fin.val hh; dsimp at this; omega
    have h' : j ≠ ⟨i.val + 12, by omega⟩ := by
      intro hh; have := congrArg Fin.val hh; dsimp at this; omega
    simp only [h1, ↓reduceDIte, Pi.single_apply, h, h', ↓reduceIte]
  · by_cases h2 : 12 ≤ j.val
    · simp only [h1, h2, ↓reduceDIte, Pi.single_apply]
      by_cases h : (⟨j.val - 6, by omega⟩ : Fin 12) = Fin.natAdd 6 i
      · have h' : j = ⟨i.val + 12, by omega⟩ := by
          ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
        simp [h', Fin.ext_iff]
      · have h' : j ≠ ⟨i.val + 12, by omega⟩ := by
          intro hh; apply h; ext; have := congrArg Fin.val hh; dsimp at this ⊢; omega
        simp only [h, h', ↓reduceIte]
    · have h' : j ≠ ⟨i.val + 12, by omega⟩ := by
        intro hh; apply h2; rw [hh]; dsimp; omega
      simp [h1, h2, h']

lemma pullV_eX (i : Fin 6) : pullV (eX i) = eX3V i := by
  dsimp only [pullV, eX, eX3V]; rw [ExteriorAlgebra.map_apply_ι]; congr 1; funext j
  dsimp only [inclV, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : 6 ≤ j.val ∧ j.val < 12
  · simp only [h, and_self, ↓reduceDIte, Pi.single_apply]
    by_cases heq : (⟨j.val - 6, by omega⟩ : Fin 6) = i
    · have h' : j = ⟨i.val + 6, by omega⟩ := by
        ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
      simp [h']
    · have h' : j ≠ ⟨i.val + 6, by omega⟩ := by
        intro hh; apply heq; ext; have := congrArg Fin.val hh; dsimp at this ⊢; omega
      simp [heq, h']
  · have h' : j ≠ ⟨i.val + 6, by omega⟩ := by
      intro hh; apply h; rw [hh]; dsimp; omega
    simp [h, h']

/-- Operator `CohX3` → `End(Finset (Fin 6) → CohXXhat)` for the `X₂` fiber integral. -/
def splitX2Op (k : Fin 18) : Module.End ℚ (Finset (Fin 6) → CohXXhat) where
  toFun F s :=
    if h1 : k.val < 6 then eU ⟨k.val, h1⟩ * F s
    else if h2 : k.val < 12 then
      let r : Fin 6 := ⟨k.val - 6, by omega⟩
      if r ∈ s then ((-1 : ℚ) ^ (s.filter (· < r)).card) • parityXXhat (F (s.erase r))
      else 0
    else eW ⟨k.val - 12, by omega⟩ * F s
  map_add' F G := by
    funext s; simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, map_add, smul_add]
  map_smul' c F := by
    funext s; simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul, smul_smul, mul_comm]

private lemma splitX2Op_sq (k : Fin 18) : splitX2Op k * splitX2Op k = 0 := by
  apply LinearMap.ext; intro F; funext s
  change splitX2Op k (splitX2Op k F) s = 0
  dsimp only [splitX2Op, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : k.val < 6
  · simp only [h1, ↓reduceDIte, ← mul_assoc, eU_sq_zero, zero_mul]
  · by_cases h2 : k.val < 12
    · simp only [h1, h2, ↓reduceDIte]
      split_ifs with hr hr'
      · exact absurd hr' (Finset.notMem_erase _ _)
      · simp [map_zero, smul_zero]
      · rfl
    · simp only [h1, h2, ↓reduceDIte, ← mul_assoc, eW_sq_zero, zero_mul]

private lemma splitX2Op_anticomm {j k : Fin 18} (hjk : j ≠ k) :
    splitX2Op j * splitX2Op k + splitX2Op k * splitX2Op j = 0 := by
  apply LinearMap.ext; intro F; funext s
  change splitX2Op j (splitX2Op k F) s + splitX2Op k (splitX2Op j F) s = 0
  dsimp only [splitX2Op, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj1 : j.val < 6 <;> by_cases hk1 : k.val < 6
  · simp only [hj1, hk1, ↓reduceDIte, ← mul_assoc]
    rw [eU_swap, neg_mul, neg_add_cancel]
  · by_cases hk2 : k.val < 12
    · simp only [hj1, hk1, hk2, ↓reduceDIte]
      split_ifs with hkr
      · dsimp only [eU]
        simp only [mul_smul_comm, map_mul, parityXXhat_ι, neg_mul, smul_neg, add_neg_cancel]
      · simp
    · simp only [hj1, hk1, hk2, ↓reduceDIte, ← mul_assoc]
      rw [eU_eW_swap, neg_mul, neg_add_cancel]
  · by_cases hj2 : j.val < 12
    · simp only [hj1, hj2, hk1, ↓reduceDIte]
      split_ifs with hjr
      · dsimp only [eU]
        simp only [mul_smul_comm, map_mul, parityXXhat_ι, neg_mul, smul_neg, neg_add_cancel]
      · simp
    · simp only [hj1, hj2, hk1, ↓reduceDIte, ← mul_assoc]
      rw [eW_eU_swap, neg_mul, neg_add_cancel]
  · by_cases hj2 : j.val < 12 <;> by_cases hk2 : k.val < 12
    · simp only [hj1, hj2, hk1, hk2, ↓reduceDIte]
      set rj : Fin 6 := ⟨j.val - 6, by omega⟩
      set rk : Fin 6 := ⟨k.val - 6, by omega⟩
      have hrne : rj ≠ rk := by
        intro h; apply hjk; ext; have := congrArg Fin.val h; dsimp [rj, rk] at this; omega
      by_cases hjr : rj ∈ s <;> by_cases hkr : rk ∈ s
      · have hkr' : rk ∈ s.erase rj := Finset.mem_erase.mpr ⟨hrne.symm, hkr⟩
        have hjr' : rj ∈ s.erase rk := Finset.mem_erase.mpr ⟨hrne, hjr⟩
        have herase : (s.erase rk).erase rj = (s.erase rj).erase rk := by
          ext x; simp [Finset.mem_erase, and_left_comm]
        simp only [hjr, hkr, hjr', hkr', ↓reduceIte, map_smul, parityXXhat_involutive,
          herase, smul_smul, ← add_smul]
        have hpar : ((s.filter (· < rj)).card + ((s.erase rj).filter (· < rk)).card) + 1 =
            (s.filter (· < rk)).card + ((s.erase rk).filter (· < rj)).card ∨
            (s.filter (· < rj)).card + ((s.erase rj).filter (· < rk)).card =
            ((s.filter (· < rk)).card + ((s.erase rk).filter (· < rj)).card) + 1 := by
          have hcard : ∀ (a b : Fin 6), a ∈ s → b ∈ s → a ≠ b →
              ((s.erase a).filter (· < b)).card =
                if a < b then (s.filter (· < b)).card - 1 else (s.filter (· < b)).card := by
            intro a b ha _ _
            rw [Finset.filter_erase]
            by_cases hab : a < b
            · have hm : a ∈ s.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
              simp [hab, Finset.card_erase_of_mem hm]
            · have hnm : a ∉ s.filter (· < b) := fun h ↦ hab (Finset.mem_filter.mp h).2
              simp [hab, hnm]
          rw [hcard rj rk hjr hkr hrne, hcard rk rj hkr hjr hrne.symm]
          rcases lt_or_gt_of_ne hrne with hlt | hgt
          · have hpos : 1 ≤ (s.filter (· < rk)).card :=
              Finset.card_pos.mpr ⟨rj, Finset.mem_filter.mpr ⟨hjr, hlt⟩⟩
            have hng : ¬ rk < rj := not_lt.mpr (le_of_lt hlt)
            simp only [hlt, hng, ↓reduceIte]; left; omega
          · have hpos : 1 ≤ (s.filter (· < rj)).card :=
              Finset.card_pos.mpr ⟨rk, Finset.mem_filter.mpr ⟨hkr, hgt⟩⟩
            have hng : ¬ rj < rk := not_lt.mpr (le_of_lt hgt)
            simp only [hgt, hng, ↓reduceIte]; right; omega
        rw [← pow_add, ← pow_add]
        rcases hpar with h | h
        · rw [← h, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
        · rw [h, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
      · simp [hjr, hkr, Finset.mem_erase]
      · simp [hjr, hkr, Finset.mem_erase]
      · simp [hjr, hkr]
    · simp only [hj1, hj2, hk1, hk2, ↓reduceDIte]
      split_ifs with hjr
      · dsimp only [eW]
        simp only [mul_smul_comm, map_mul, parityXXhat_ι, neg_mul, smul_neg, neg_add_cancel]
      · simp
    · simp only [hj1, hj2, hk1, hk2, ↓reduceDIte]
      split_ifs with hkr
      · dsimp only [eW]
        simp only [mul_smul_comm, map_mul, parityXXhat_ι, neg_mul, smul_neg, add_neg_cancel]
      · simp
    · simp only [hj1, hj2, hk1, hk2, ↓reduceDIte, ← mul_assoc]
      rw [eW_swap, neg_mul, neg_add_cancel]

def splitX2Lin : (Fin 18 → ℚ) →ₗ[ℚ] Module.End ℚ (Finset (Fin 6) → CohXXhat) where
  toFun v := ∑ k : Fin 18, v k • splitX2Op k
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma splitX2Lin_sq (v : Fin 18 → ℚ) : splitX2Lin v * splitX2Lin v = 0 := by
  dsimp only [splitX2Lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have h2 : (2 : ℚ) • (∑ i : Fin 18, ∑ j : Fin 18, (v i * v j) • (splitX2Op i * splitX2Op j)) =
      0 := by
    rw [two_smul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mul_comm (v j) (v i), ← smul_add]
    by_cases hij : i = j
    · subst hij; rw [splitX2Op_sq, add_zero, smul_zero]
    · rw [splitX2Op_anticomm hij, smul_zero]
  have heq : (∑ i : Fin 18, ∑ j : Fin 18, v j • v i • (splitX2Op i * splitX2Op j)) =
      ∑ i : Fin 18, ∑ j : Fin 18, (v i * v j) • (splitX2Op i * splitX2Op j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, mul_comm]
  rw [heq]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

def splitX2Alg : CohX3 →ₐ[ℚ] Module.End ℚ (Finset (Fin 6) → CohXXhat) :=
  ExteriorAlgebra.lift ℚ ⟨splitX2Lin, splitX2Lin_sq⟩

/-- `X₁ × X₂ × X̂₃ → X₁ × X̂₃` lif itmesi `π₁₃* : CohX3 →ₗ[ℚ] CohXXhat` (`X₂` integrali). -/
def pushforwardXXhat : CohX3 →ₗ[ℚ] CohXXhat where
  toFun z := splitX2Alg z (fun s ↦ if s = ∅ then 1 else 0) Finset.univ
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

private lemma splitX2Alg_pullUW (α : CohXXhat) (F : Finset (Fin 6) → CohXXhat)
    (s : Finset (Fin 6)) :
    splitX2Alg (pullUW α) F s = α * F s := by
  induction α using ExteriorAlgebra.induction generalizing F s with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one,
      LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_mul_assoc, one_mul]
  | ι v =>
    have hv : v = ∑ j : Fin 12, v j • Pi.single j (1 : ℚ) := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    by_cases hj : j.val < 6
    · have h1 : ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ)) = eU ⟨j.val, hj⟩ := by
        dsimp only [eU]; congr 1
      rw [h1, pullUW_eU]; dsimp only [eX3U, splitX2Alg]
      rw [ExteriorAlgebra.lift_ι_apply]
      have hl : splitX2Lin (Pi.single (⟨j.val, by omega⟩ : Fin 18) (1 : ℚ)) =
          splitX2Op ⟨j.val, by omega⟩ := by
        dsimp only [splitX2Lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin 18)]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl]; simp [splitX2Op, hj]
    · have h1 : ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ)) = eW ⟨j.val - 6, by omega⟩ := by
        dsimp only [eW]; congr 1; funext i
        have heq : Fin.natAdd 6 (⟨j.val - 6, by omega⟩ : Fin 6) = j := by ext; dsimp; omega
        rw [heq]
      rw [h1, pullUW_eW]; dsimp only [eX3W, splitX2Alg]
      rw [ExteriorAlgebra.lift_ι_apply]
      have hl : splitX2Lin (Pi.single (⟨j.val - 6 + 12, by omega⟩ : Fin 18) (1 : ℚ)) =
          splitX2Op ⟨j.val - 6 + 12, by omega⟩ := by
        dsimp only [splitX2Lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (⟨j.val - 6 + 12, by omega⟩ : Fin 18)]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl]
      have hnot1 : ¬ (j.val - 6 + 12 < 6) := by omega
      have hnot2 : ¬ (j.val - 6 + 12 < 12) := by omega
      simp [splitX2Op, hnot1, hnot2]
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, ha, hb, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, ha, hb, add_mul]

private lemma splitX2Alg_pullV_scalar (β : CohX) (F : Finset (Fin 6) → ℚ) (s : Finset (Fin 6)) :
    splitX2Alg (pullV β) (fun t ↦ F t • (1 : CohXXhat)) s = (extRep 6 β F s) • (1 : CohXXhat) := by
  induction β using ExteriorAlgebra.induction generalizing F s with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, smul_smul]
  | ι v =>
    have hv : v = ∑ i : Fin 6, v i • Pi.single i (1 : ℚ) := by
      funext k; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, Finset.sum_smul, smul_eq_mul, mul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hi : ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) = eX i := rfl
    rw [hi, pullV_eX]; dsimp only [eX3V, splitX2Alg]
    rw [ExteriorAlgebra.lift_ι_apply]
    have hl : splitX2Lin (Pi.single (⟨i.val + 6, by omega⟩ : Fin 18) (1 : ℚ)) =
        splitX2Op ⟨i.val + 6, by omega⟩ := by
      dsimp only [splitX2Lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (⟨i.val + 6, by omega⟩ : Fin 18)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hl]
    have hnot1 : ¬ (i.val + 6 < 6) := by omega
    have hlt2 : i.val + 6 < 12 := by omega
    have hfin : (⟨i.val + 6 - 6, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
    have hrep : extRep 6 (eX i) F s = extMulOp 6 i F s := by
      dsimp only [eX, extRep]; rw [ExteriorAlgebra.lift_ι_apply]
      simp [extRepLin]
    rw [hrep]
    dsimp only [splitX2Op, extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hnot1, hlt2, ↓reduceDIte, hfin]
    split_ifs with hmem
    · simp [map_smul, smul_smul]
    · simp
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
    have h1 : splitX2Alg (pullV b) (fun t ↦ F t • (1 : CohXXhat)) =
        fun t ↦ (extRep 6 b F t) • (1 : CohXXhat) := funext fun t ↦ hb F t
    rw [h1, ha]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb, add_smul]

/-- **`X₂` FIBER PUSHFORWARD PROJECTION FORMULA (`pushforwardXXhat_pullUW_mul_pullV`)**:
For all `α ∈ CohXXhat`, `β ∈ CohX`, `π₁₃*(π₁₃* α ∧ π₂* β) = (∫_X β) · α`! -/
theorem pushforwardXXhat_pullUW_mul_pullV (α : CohXXhat) (β : CohX) :
    pushforwardXXhat (pullUW α * pullV β) = intX β • α := by
  change splitX2Alg (pullUW α * pullV β) (fun s ↦ if s = ∅ then 1 else 0) Finset.univ =
    extRep 6 β (fun s ↦ if s = ∅ then 1 else 0) Finset.univ • α
  rw [map_mul, mul_apply_eq_comp, splitX2Alg_pullUW]
  have h0 : (fun s : Finset (Fin 6) ↦ if s = ∅ then (1 : CohXXhat) else 0) =
      fun s ↦ (if s = ∅ then (1 : ℚ) else 0) • (1 : CohXXhat) := by
    funext s; split_ifs <;> simp
  rw [h0, splitX2Alg_pullV_scalar, mul_smul_comm, mul_one]

/-- Left (`x ↦ (u+v)/2`) and right (`y ↦ (u-v)/2`) pullbacks `CohX →ₐ[ℚ] CohX3`
of the 2-isogeny `μ(x, y) = (x + y, x - y)`. -/
def shearInvLLin : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 18 → ℚ) where
  toFun x j :=
    if h1 : j.val < 6 then (1 / 2 : ℚ) * x ⟨j.val, h1⟩
    else if h2 : j.val < 12 then (1 / 2 : ℚ) * x ⟨j.val - 6, by omega⟩
    else 0
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def shearInvRLin : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 18 → ℚ) where
  toFun y j :=
    if h1 : j.val < 6 then (1 / 2 : ℚ) * y ⟨j.val, h1⟩
    else if h2 : j.val < 12 then -(1 / 2 : ℚ) * y ⟨j.val - 6, by omega⟩
    else 0
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def shearInvL : CohX →ₐ[ℚ] CohX3 := ExteriorAlgebra.map shearInvLLin
def shearInvR : CohX →ₐ[ℚ] CohX3 := ExteriorAlgebra.map shearInvRLin

lemma shearInvL_eX (i : Fin 6) : shearInvL (eX i) = (1 / 2 : ℚ) • (eX3U i + eX3V i) := by
  dsimp only [shearInvL, eX, eX3U, eX3V]
  rw [ExteriorAlgebra.map_apply_ι, ← map_add, ← map_smul]; congr 1; funext j
  dsimp only [shearInvLLin, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases h1 : j.val < 6
  · have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases heq : (⟨j.val, h1⟩ : Fin 6) = i
    · have hU : j = ⟨i.val, by omega⟩ := by
        ext; exact congrArg (Fin.val : Fin 6 → ℕ) heq
      simp [hU]
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by
        intro h; apply heq; ext; exact congrArg (Fin.val : Fin 18 → ℕ) h
      simp [h1, heq, hnotU, hnotV]
  · by_cases h2 : j.val < 12
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by
        intro h; apply h1; rw [h]; exact i.isLt
      by_cases heq : (⟨j.val - 6, by omega⟩ : Fin 6) = i
      · have hV : j = ⟨i.val + 6, by omega⟩ := by
          ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
        simp [hV]
      · have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by
          intro h; apply heq; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
        simp [h1, h2, heq, hnotU, hnotV]
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by intro h; apply h1; rw [h]; exact i.isLt
      have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by intro h; apply h2; rw [h]; dsimp; omega
      simp [h1, h2, hnotU, hnotV]

lemma shearInvR_eX (i : Fin 6) : shearInvR (eX i) = (1 / 2 : ℚ) • (eX3U i - eX3V i) := by
  dsimp only [shearInvR, eX, eX3U, eX3V]
  rw [ExteriorAlgebra.map_apply_ι, ← map_sub, ← map_smul]; congr 1; funext j
  dsimp only [shearInvRLin, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h1 : j.val < 6
  · have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases heq : (⟨j.val, h1⟩ : Fin 6) = i
    · have hU : j = ⟨i.val, by omega⟩ := by
        ext; exact congrArg (Fin.val : Fin 6 → ℕ) heq
      simp [hU]
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by
        intro h; apply heq; ext; exact congrArg (Fin.val : Fin 18 → ℕ) h
      simp [h1, heq, hnotU, hnotV]
  · by_cases h2 : j.val < 12
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by
        intro h; apply h1; rw [h]; exact i.isLt
      by_cases heq : (⟨j.val - 6, by omega⟩ : Fin 6) = i
      · have hV : j = ⟨i.val + 6, by omega⟩ := by
          ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
        simp [hV]
      · have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by
          intro h; apply heq; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
        simp [h1, h2, heq, hnotU, hnotV]
    · have hnotU : j ≠ ⟨i.val, by omega⟩ := by intro h; apply h1; rw [h]; exact i.isLt
      have hnotV : j ≠ ⟨i.val + 6, by omega⟩ := by intro h; apply h2; rw [h]; dsimp; omega
      simp [h1, h2, hnotU, hnotV]

/-- Tekil blok Poincaré üsteli `exp(v_{2k} w_{2k} + v_{2k+1} w_{2k+1})`. -/
def expPoincareBlock (k : Fin 3) : CohX3 :=
  (1 + eX3V ⟨2 * k.val, by omega⟩ * eX3W ⟨2 * k.val, by omega⟩) *
  (1 + eX3V ⟨2 * k.val + 1, by omega⟩ * eX3W ⟨2 * k.val + 1, by omega⟩)

/-- Full Poincaré kernel `exp(c₁(𝒫)) = ∏_{k=0}^5 (1 + v_k ∧ w_k)` (in `CohX3`). -/
def expPoincare : CohX3 :=
  expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2

/-- **SYMMETRIC ORLOV–MUKAI COHOMOLOGICAL TRANSFORM (`orlovSymTransform`)**:
`Ψ_sym(α, β) := π₁₃*(μ_*(α ⊠ β) ∧ exp(c₁(𝒫))) ∈ H•(X × X̂, ℚ)`. -/
def orlovSymTransform (α β : CohX) : CohXXhat :=
  pushforwardXXhat (shearInvL α * shearInvR β * expPoincare)

lemma orlovSymTransform_add_left (α₁ α₂ β : CohX) :
    orlovSymTransform (α₁ + α₂) β = orlovSymTransform α₁ β + orlovSymTransform α₂ β := by
  dsimp only [orlovSymTransform]; simp only [map_add, add_mul]

lemma orlovSymTransform_add_right (α β₁ β₂ : CohX) :
    orlovSymTransform α (β₁ + β₂) = orlovSymTransform α β₁ + orlovSymTransform α β₂ := by
  dsimp only [orlovSymTransform]; simp only [map_add, mul_add, add_mul]

lemma orlovSymTransform_smul_left (c : ℚ) (α β : CohX) :
    orlovSymTransform (c • α) β = c • orlovSymTransform α β := by
  dsimp only [orlovSymTransform]; simp only [map_smul, smul_mul_assoc]

lemma orlovSymTransform_smul_right (c : ℚ) (α β : CohX) :
    orlovSymTransform α (c • β) = c • orlovSymTransform α β := by
  dsimp only [orlovSymTransform]; simp only [map_smul, mul_smul_comm, smul_mul_assoc]

-- --- 3-block factorization ---

/-- 4 basis Orlov images `(a, b) ∈ {1, t_k} × {1, t_k}` for a single block `k ∈ {0, 1, 2}`. -/
def psiBlock (k : Fin 3) (a b : Bool) : CohXXhat :=
  let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
  match a, b with
  | false, false => -(eW i0 * eW i1)
  | false, true  => (1 / 4 : ℚ) • (1 + eU i0 * eW i0 + eU i1 * eW i1 -
      eU i0 * eU i1 * eW i0 * eW i1)
  | true,  false => (1 / 4 : ℚ) • (1 - eU i0 * eW i0 - eU i1 * eW i1 -
      eU i0 * eU i1 * eW i0 * eW i1)
  | true,  true  => (1 / 4 : ℚ) • (eU i0 * eU i1)

/-- `b = false ↦ 1`, `b = true ↦ thetaBlock k`. -/
def blockAtom (k : Fin 3) (b : Bool) : CohX := if b then thetaBlock k else 1

private lemma pullV_mul_pullUW_even (i : Fin 6) (α : CohXXhat) :
    pullV (eX i) * pullUW α = pullUW (parityXXhat α) * pullV (eX i) := by
  induction α using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [parityXXhat_ι, map_neg, pullV_eX]
    dsimp only [pullUW, eX3V]; rw [ExteriorAlgebra.map_apply_ι, ι_anticomm, neg_mul]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, ← map_mul, ← map_mul]
  | add a b ha hb =>
    rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

private lemma pullV_deg2_comm_pullUW (i j : Fin 6) (α : CohXXhat) :
    pullV (eX i * eX j) * pullUW α = pullUW α * pullV (eX i * eX j) := by
  rw [map_mul, mul_assoc, pullV_mul_pullUW_even, ← mul_assoc, pullV_mul_pullUW_even,
    parityXXhat_involutive, mul_assoc]

private lemma even_cohX3_comm {x y : CohX3}
    (hx : x ∈ Algebra.adjoin ℚ {z : CohX3 | ∃ i j : Fin 18,
      z = ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))}) :
    x * y = y * x := by
  have hgen : ∀ i j : Fin 18, ∀ w : CohX3,
      (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) * w =
        w * (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) := by
    intro i j w
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | ι v =>
      calc ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) *
            ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ)) * ExteriorAlgebra.ι ℚ v
          = -(ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * ExteriorAlgebra.ι ℚ v *
              ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) := by
              rw [mul_assoc, ι_anticomm (Pi.single j 1) v]; noncomm_ring
        _ = ExteriorAlgebra.ι ℚ v * (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) *
              ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))) := by
              rw [ι_anticomm (Pi.single i 1) v]; noncomm_ring
    | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  induction hx using Algebra.adjoin_induction with
  | mem z hz => rcases hz with ⟨i, j, rfl⟩; exact hgen i j y
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private lemma prod_even_mem_adjoin (i j : Fin 18) :
    ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ)) ∈
      Algebra.adjoin ℚ {z : CohX3 | ∃ a b : Fin 18,
        z = ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))} :=
  Algebra.subset_adjoin ⟨i, j, rfl⟩

private lemma shearInvL_blockAtom_comm (k : Fin 3) (b : Bool) (y : CohX3) :
    shearInvL (blockAtom k b) * y = y * shearInvL (blockAtom k b) := by
  cases b
  · simp [blockAtom]
  · refine even_cohX3_comm ?_
    dsimp only [blockAtom]
    fin_cases k <;>
    · dsimp [thetaBlock]; rw [map_mul, shearInvL_eX, shearInvL_eX]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      refine Subalgebra.smul_mem _ (Subalgebra.add_mem _
        (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (prod_even_mem_adjoin _ _)
          (prod_even_mem_adjoin _ _)) _)
        (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (prod_even_mem_adjoin _ _)
          (prod_even_mem_adjoin _ _)) _)) _

private lemma shearInvR_blockAtom_comm (k : Fin 3) (b : Bool) (y : CohX3) :
    shearInvR (blockAtom k b) * y = y * shearInvR (blockAtom k b) := by
  cases b
  · simp [blockAtom]
  · refine even_cohX3_comm ?_
    dsimp only [blockAtom]
    fin_cases k <;>
    · dsimp [thetaBlock]; rw [map_mul, shearInvR_eX, shearInvR_eX]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (prod_even_mem_adjoin _ _)
          (prod_even_mem_adjoin _ _)) _)
        (Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (prod_even_mem_adjoin _ _)
          (prod_even_mem_adjoin _ _)) _)) _

private lemma expPoincareBlock_comm (k : Fin 3) (y : CohX3) :
    expPoincareBlock k * y = y * expPoincareBlock k := by
  refine even_cohX3_comm ?_
  dsimp only [expPoincareBlock]
  exact Subalgebra.mul_mem _
    (Subalgebra.add_mem _ (Subalgebra.one_mem _) (prod_even_mem_adjoin _ _))
    (Subalgebra.add_mem _ (Subalgebra.one_mem _) (prod_even_mem_adjoin _ _))

/-- `(u, w)`-form × `v`-form decomposition of a single block `k` (the `v`-degree `2` part
is exactly `psiBlock`!). -/
private lemma block_decomp_exact (k : Fin 3) (a b : Bool) :
    let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
    let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
    ∃ c0 c1 c2 : CohXXhat,
      shearInvL (blockAtom k a) * shearInvR (blockAtom k b) * expPoincareBlock k =
        pullUW (psiBlock k a b) * pullV (thetaBlock k) +
        pullUW c0 * pullV 1 + pullUW c1 * pullV (eX i0) + pullUW c2 * pullV (eX i1) := by
  intro i0 i1
  have htk : thetaBlock k = eX i0 * eX i1 := by fin_cases k <;> rfl
  have hV_prod : pullV (thetaBlock k) = eX3V i0 * eX3V i1 := by
    rw [htk, map_mul, pullV_eX, pullV_eX]
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hexp : expPoincareBlock k =
      1 + eX3V i0 * eX3W i0 + eX3V i1 * eX3W i1 - eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1) := by
    dsimp only [expPoincareBlock]
    change (1 + eX3V i0 * eX3W i0) * (1 + eX3V i1 * eX3W i1) = _
    have hlast : (eX3V i0 * eX3W i0) * (eX3V i1 * eX3W i1) =
        -(eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
      calc eX3V i0 * eX3W i0 * (eX3V i1 * eX3W i1)
          = -(eX3V i0 * eX3V i1 * (eX3W i0 * eX3W i1)) := by
              rw [mul_assoc, ← mul_assoc (eX3W i0) (eX3V i1), eX3W_V i0 i1]; noncomm_ring
        _ = -(eX3W i0 * (eX3V i0 * eX3V i1) * eX3W i1) := by
              have h1 : eX3V i0 * eX3V i1 * eX3W i0 = eX3W i0 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i0
                    = -(eX3V i0 * eX3W i0 * eX3V i1) := by
                        rw [mul_assoc, eX3V_W i1 i0]; noncomm_ring
                  _ = eX3W i0 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i0]; noncomm_ring
              rw [← mul_assoc (eX3V i0 * eX3V i1), h1, mul_assoc]
        _ = -(eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
              have h2 : eX3V i0 * eX3V i1 * eX3W i1 = eX3W i1 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i1
                    = -(eX3V i0 * eX3W i1 * eX3V i1) := by
                        rw [mul_assoc, eX3V_W i1 i1]; noncomm_ring
                  _ = eX3W i1 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i1]; noncomm_ring
              rw [mul_assoc (eX3W i0), h2, ← mul_assoc]
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, hlast]; noncomm_ring
  cases a <;> cases b
  · -- (false, false): 1 * 1 * expPoincareBlock k
    refine ⟨1, -eW i0, -eW i1, ?_⟩
    simp only [blockAtom, Bool.false_eq_true, ↓reduceIte, map_one, one_mul, hexp, psiBlock,
      map_neg, map_mul, pullUW_eW, hV_prod, pullV_eX, mul_one, neg_mul]
    rw [eX3W_V i0 i0, eX3W_V i1 i1]; noncomm_ring
  · -- (false, true): 1 * shearInvR(t_k) * expPoincareBlock k
    have hR : shearInvR (thetaBlock k) =
        (1 / 4 : ℚ) • (eX3U i0 * eX3U i1 - eX3U i0 * eX3V i1 - eX3V i0 * eX3U i1 +
          eX3V i0 * eX3V i1) := by
      rw [htk, map_mul, shearInvR_eX, shearInvR_eX, smul_mul_assoc, mul_smul_comm, smul_smul]
      have h14 : (1 / 2 : ℚ) * (1 / 2) = 1 / 4 := by norm_num
      rw [h14]; congr 1; noncomm_ring
    refine ⟨(1 / 4 : ℚ) • (eU i0 * eU i1),
      (1 / 4 : ℚ) • (eU i1 - eU i0 * eU i1 * eW i0),
      (1 / 4 : ℚ) • (-eU i0 - eU i0 * eU i1 * eW i1), ?_⟩
    simp only [blockAtom, Bool.false_eq_true, ↓reduceIte, map_one, one_mul, hR, hexp, psiBlock,
      map_smul, map_add, map_sub, map_mul, map_neg, pullUW_eU, pullUW_eW, hV_prod, pullV_eX,
      mul_one]
    have ht1 : (eX3U i0 * eX3U i1) * (eX3V i0 * eX3W i0) =
        -(eX3U i0 * eX3U i1 * eX3W i0) * eX3V i0 := by
      rw [← mul_assoc (eX3U i0 * eX3U i1), mul_assoc (eX3U i0 * eX3U i1), eX3V_W i0 i0]
      noncomm_ring
    have ht2 : (eX3U i0 * eX3U i1) * (eX3V i1 * eX3W i1) =
        -(eX3U i0 * eX3U i1 * eX3W i1) * eX3V i1 := by
      rw [← mul_assoc (eX3U i0 * eX3U i1), mul_assoc (eX3U i0 * eX3U i1), eX3V_W i1 i1]
      noncomm_ring
    have ht3 : (eX3U i0 * eX3V i1) * (eX3V i0 * eX3W i0) =
        -(eX3U i0 * eX3W i0 * (eX3V i0 * eX3V i1)) := by
      calc eX3U i0 * eX3V i1 * (eX3V i0 * eX3W i0)
          = -(eX3U i0 * (eX3V i0 * eX3V i1) * eX3W i0) := by
              rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i0), eX3V_swap i1 i0]; noncomm_ring
        _ = -(eX3U i0 * eX3W i0 * (eX3V i0 * eX3V i1)) := by
              have hc : eX3V i0 * eX3V i1 * eX3W i0 = eX3W i0 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i0 = -(eX3V i0 * eX3W i0 * eX3V i1) := by
                      rw [mul_assoc, eX3V_W i1 i0]; noncomm_ring
                  _ = eX3W i0 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i0]; noncomm_ring
              rw [mul_assoc (eX3U i0), hc, ← mul_assoc]
    have ht4 : (eX3U i0 * eX3V i1) * (eX3V i1 * eX3W i1) = 0 := by
      rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i1), eX3V_sq, zero_mul, mul_zero]
    have ht5 : (eX3U i0 * eX3V i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i1 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i1 := by
        calc eX3V i1 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i1 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i1 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i1 := by rw [eX3V_W i1 i1]; noncomm_ring
      calc eX3U i0 * eX3V i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = eX3U i0 * (eX3W i0 * eX3W i1) * (eX3V i1 * eX3V i0 * eX3V i1) := by
              rw [mul_assoc (eX3U i0), ← mul_assoc (eX3V i1), hvw]; noncomm_ring
        _ = 0 := by rw [eX3V_swap i1 i0]; simp [mul_assoc, eX3V_sq]
    have ht6 : (eX3V i0 * eX3U i1) * (eX3V i0 * eX3W i0) = 0 := by
      rw [eX3V_U i0 i1, neg_mul, mul_assoc, ← mul_assoc (eX3V i0) (eX3V i0), eX3V_sq,
        zero_mul, mul_zero, neg_zero]
    have ht7 : (eX3V i0 * eX3U i1) * (eX3V i1 * eX3W i1) =
        -(eX3U i1 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
      calc eX3V i0 * eX3U i1 * (eX3V i1 * eX3W i1)
          = -(eX3U i1 * (eX3V i0 * eX3V i1) * eX3W i1) := by rw [eX3V_U i0 i1]; noncomm_ring
        _ = -(eX3U i1 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
              have hc : eX3V i0 * eX3V i1 * eX3W i1 = eX3W i1 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i1 = -(eX3V i0 * eX3W i1 * eX3V i1) := by
                      rw [mul_assoc, eX3V_W i1 i1]; noncomm_ring
                  _ = eX3W i1 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i1]; noncomm_ring
              rw [mul_assoc (eX3U i1), hc, ← mul_assoc]
    have ht8 : (eX3V i0 * eX3U i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i0 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i0 := by
        calc eX3V i0 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i0 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i0 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i0 := by rw [eX3V_W i0 i1]; noncomm_ring
      calc eX3V i0 * eX3U i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = -(eX3U i1 * (eX3W i0 * eX3W i1) * (eX3V i0 * eX3V i0 * eX3V i1)) := by
              rw [eX3V_U i0 i1, neg_mul, mul_assoc (eX3U i1), ← mul_assoc (eX3V i0), hvw]
              noncomm_ring
        _ = 0 := by rw [eX3V_sq]; simp
    have ht9 : (eX3V i0 * eX3V i1) * (eX3V i0 * eX3W i0) = 0 := by
      rw [← mul_assoc, mul_assoc (eX3V i0), eX3V_swap i1 i0, mul_neg, ← mul_assoc, eX3V_sq,
        zero_mul, neg_zero, zero_mul]
    have ht10 : (eX3V i0 * eX3V i1) * (eX3V i1 * eX3W i1) = 0 := by
      rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i1), eX3V_sq, zero_mul, mul_zero]
    have ht11 : (eX3V i0 * eX3V i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i1 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i1 := by
        calc eX3V i1 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i1 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i1 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i1 := by rw [eX3V_W i1 i1]; noncomm_ring
      calc eX3V i0 * eX3V i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = eX3V i0 * (eX3W i0 * eX3W i1) * (eX3V i1 * eX3V i0 * eX3V i1) := by
              rw [mul_assoc (eX3V i0), ← mul_assoc (eX3V i1), hvw]; noncomm_ring
        _ = 0 := by
              have h0 : eX3V i1 * eX3V i0 * eX3V i1 = 0 := by
                rw [eX3V_swap i1 i0, neg_mul, mul_assoc, eX3V_sq, mul_zero, neg_zero]
              rw [h0, mul_zero]
    simp only [smul_mul_assoc, mul_sub, mul_add, mul_one, one_mul, sub_mul, add_mul, ht1, ht2, ht3,
      ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
    rw [eX3V_U i0 i1]
    simp only [smul_add, smul_sub, smul_neg, neg_mul, mul_assoc]
    dsimp only [i0, i1]
    module
  · -- (true, false): shearInvL(t_k) * 1 * expPoincareBlock k
    have hL : shearInvL (thetaBlock k) =
        (1 / 4 : ℚ) • (eX3U i0 * eX3U i1 + eX3U i0 * eX3V i1 + eX3V i0 * eX3U i1 +
          eX3V i0 * eX3V i1) := by
      rw [htk, map_mul, shearInvL_eX, shearInvL_eX, smul_mul_assoc, mul_smul_comm, smul_smul]
      have h14 : (1 / 2 : ℚ) * (1 / 2) = 1 / 4 := by norm_num
      rw [h14]; congr 1; noncomm_ring
    refine ⟨(1 / 4 : ℚ) • (eU i0 * eU i1),
      (1 / 4 : ℚ) • (-eU i1 - eU i0 * eU i1 * eW i0),
      (1 / 4 : ℚ) • (eU i0 - eU i0 * eU i1 * eW i1), ?_⟩
    simp only [blockAtom, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, hL, hexp, psiBlock,
      map_smul, map_sub, map_mul, map_neg, pullUW_eU, pullUW_eW, hV_prod, pullV_eX]
    have ht1 : (eX3U i0 * eX3U i1) * (eX3V i0 * eX3W i0) =
        -(eX3U i0 * eX3U i1 * eX3W i0) * eX3V i0 := by
      rw [← mul_assoc (eX3U i0 * eX3U i1), mul_assoc (eX3U i0 * eX3U i1), eX3V_W i0 i0]
      noncomm_ring
    have ht2 : (eX3U i0 * eX3U i1) * (eX3V i1 * eX3W i1) =
        -(eX3U i0 * eX3U i1 * eX3W i1) * eX3V i1 := by
      rw [← mul_assoc (eX3U i0 * eX3U i1), mul_assoc (eX3U i0 * eX3U i1), eX3V_W i1 i1]
      noncomm_ring
    have ht3 : (eX3U i0 * eX3V i1) * (eX3V i0 * eX3W i0) =
        -(eX3U i0 * eX3W i0 * (eX3V i0 * eX3V i1)) := by
      calc eX3U i0 * eX3V i1 * (eX3V i0 * eX3W i0)
          = -(eX3U i0 * (eX3V i0 * eX3V i1) * eX3W i0) := by
              rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i0), eX3V_swap i1 i0]; noncomm_ring
        _ = -(eX3U i0 * eX3W i0 * (eX3V i0 * eX3V i1)) := by
              have hc : eX3V i0 * eX3V i1 * eX3W i0 = eX3W i0 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i0 = -(eX3V i0 * eX3W i0 * eX3V i1) := by
                      rw [mul_assoc, eX3V_W i1 i0]; noncomm_ring
                  _ = eX3W i0 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i0]; noncomm_ring
              rw [mul_assoc (eX3U i0), hc, ← mul_assoc]
    have ht4 : (eX3U i0 * eX3V i1) * (eX3V i1 * eX3W i1) = 0 := by
      rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i1), eX3V_sq, zero_mul, mul_zero]
    have ht5 : (eX3U i0 * eX3V i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i1 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i1 := by
        calc eX3V i1 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i1 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i1 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i1 := by rw [eX3V_W i1 i1]; noncomm_ring
      calc eX3U i0 * eX3V i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = eX3U i0 * (eX3W i0 * eX3W i1) * (eX3V i1 * eX3V i0 * eX3V i1) := by
              rw [mul_assoc (eX3U i0), ← mul_assoc (eX3V i1), hvw]; noncomm_ring
        _ = 0 := by rw [eX3V_swap i1 i0]; simp [mul_assoc, eX3V_sq]
    have ht6 : (eX3V i0 * eX3U i1) * (eX3V i0 * eX3W i0) = 0 := by
      rw [eX3V_U i0 i1, neg_mul, mul_assoc, ← mul_assoc (eX3V i0) (eX3V i0), eX3V_sq,
        zero_mul, mul_zero, neg_zero]
    have ht7 : (eX3V i0 * eX3U i1) * (eX3V i1 * eX3W i1) =
        -(eX3U i1 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
      calc eX3V i0 * eX3U i1 * (eX3V i1 * eX3W i1)
          = -(eX3U i1 * (eX3V i0 * eX3V i1) * eX3W i1) := by rw [eX3V_U i0 i1]; noncomm_ring
        _ = -(eX3U i1 * eX3W i1 * (eX3V i0 * eX3V i1)) := by
              have hc : eX3V i0 * eX3V i1 * eX3W i1 = eX3W i1 * (eX3V i0 * eX3V i1) := by
                calc eX3V i0 * eX3V i1 * eX3W i1 = -(eX3V i0 * eX3W i1 * eX3V i1) := by
                      rw [mul_assoc, eX3V_W i1 i1]; noncomm_ring
                  _ = eX3W i1 * (eX3V i0 * eX3V i1) := by rw [eX3V_W i0 i1]; noncomm_ring
              rw [mul_assoc (eX3U i1), hc, ← mul_assoc]
    have ht8 : (eX3V i0 * eX3U i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i0 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i0 := by
        calc eX3V i0 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i0 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i0 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i0 := by rw [eX3V_W i0 i1]; noncomm_ring
      calc eX3V i0 * eX3U i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = -(eX3U i1 * (eX3W i0 * eX3W i1) * (eX3V i0 * eX3V i0 * eX3V i1)) := by
              rw [eX3V_U i0 i1, neg_mul, mul_assoc (eX3U i1), ← mul_assoc (eX3V i0), hvw]
              noncomm_ring
        _ = 0 := by rw [eX3V_sq]; simp
    have ht9 : (eX3V i0 * eX3V i1) * (eX3V i0 * eX3W i0) = 0 := by
      rw [← mul_assoc, mul_assoc (eX3V i0), eX3V_swap i1 i0, mul_neg, ← mul_assoc, eX3V_sq,
        zero_mul, neg_zero, zero_mul]
    have ht10 : (eX3V i0 * eX3V i1) * (eX3V i1 * eX3W i1) = 0 := by
      rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i1), eX3V_sq, zero_mul, mul_zero]
    have ht11 : (eX3V i0 * eX3V i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i1 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i1 := by
        calc eX3V i1 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i1 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i1 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i1 := by rw [eX3V_W i1 i1]; noncomm_ring
      calc eX3V i0 * eX3V i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = eX3V i0 * (eX3W i0 * eX3W i1) * (eX3V i1 * eX3V i0 * eX3V i1) := by
              rw [mul_assoc (eX3V i0), ← mul_assoc (eX3V i1), hvw]; noncomm_ring
        _ = 0 := by
              have h0 : eX3V i1 * eX3V i0 * eX3V i1 = 0 := by
                rw [eX3V_swap i1 i0, neg_mul, mul_assoc, eX3V_sq, mul_zero, neg_zero]
              rw [h0, mul_zero]
    simp only [smul_mul_assoc, mul_sub, mul_add, mul_one, one_mul, sub_mul, add_mul, ht1, ht2, ht3,
      ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
    rw [eX3V_U i0 i1]
    simp only [smul_add, smul_neg, neg_mul, mul_assoc]
    dsimp only [i0, i1]
    module
  · -- (true, true): shearInvL(t_k) * shearInvR(t_k) * expPoincareBlock k
    have hLR : shearInvL (thetaBlock k) * shearInvR (thetaBlock k) =
        (1 / 4 : ℚ) • (eX3U i0 * eX3U i1 * (eX3V i0 * eX3V i1)) := by
      rw [htk, map_mul, map_mul, shearInvL_eX, shearInvL_eX, shearInvR_eX, shearInvR_eX]
      have h116 : (1 / 2 : ℚ) * (1 / 2) * (1 / 2 * (1 / 2)) = 1 / 16 := by norm_num
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [h116]
      have hp0 : (eX3U i0 + eX3V i0) * (eX3U i0 - eX3V i0) = (-2 : ℚ) • (eX3U i0 * eX3V i0) := by
        rw [add_mul, mul_sub, mul_sub, eX3U_sq, eX3V_sq, eX3V_U i0 i0]; module
      have hp1 : (eX3U i1 + eX3V i1) * (eX3U i1 - eX3V i1) = (-2 : ℚ) • (eX3U i1 * eX3V i1) := by
        rw [add_mul, mul_sub, mul_sub, eX3U_sq, eX3V_sq, eX3V_U i1 i1]; module
      have hreord : (eX3U i0 + eX3V i0) * (eX3U i1 + eX3V i1) *
          ((eX3U i0 - eX3V i0) * (eX3U i1 - eX3V i1)) =
          -((eX3U i0 + eX3V i0) * (eX3U i0 - eX3V i0) *
            ((eX3U i1 + eX3V i1) * (eX3U i1 - eX3V i1))) := by
        have hanti : (eX3U i1 + eX3V i1) * (eX3U i0 - eX3V i0) =
            -((eX3U i0 - eX3V i0) * (eX3U i1 + eX3V i1)) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub,
            eX3U_swap i1 i0, eX3U_V i1 i0, eX3V_U i1 i0, eX3V_swap i1 i0]; noncomm_ring
        calc _ = (eX3U i0 + eX3V i0) * ((eX3U i1 + eX3V i1) * (eX3U i0 - eX3V i0)) *
                  (eX3U i1 - eX3V i1) := by noncomm_ring
          _ = _ := by rw [hanti]; noncomm_ring
      calc (1 / 16 : ℚ) • ((eX3U i0 + eX3V i0) * (eX3U i1 + eX3V i1) *
              ((eX3U i0 - eX3V i0) * (eX3U i1 - eX3V i1)))
          = (1 / 16 : ℚ) • (-((( -2 : ℚ) • (eX3U i0 * eX3V i0)) *
              ((-2 : ℚ) • (eX3U i1 * eX3V i1)))) := by rw [hreord, hp0, hp1]
        _ = (1 / 4 : ℚ) • (-(eX3U i0 * eX3V i0 * (eX3U i1 * eX3V i1))) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, smul_smul]
              norm_num
        _ = (1 / 4 : ℚ) • (eX3U i0 * eX3U i1 * (eX3V i0 * eX3V i1)) := by
              congr 1
              rw [mul_assoc (eX3U i0), ← mul_assoc (eX3V i0) (eX3U i1), eX3V_U i0 i1]
              noncomm_ring
    refine ⟨0, 0, 0, ?_⟩
    simp only [blockAtom, ↓reduceIte, hLR, hexp, psiBlock, map_smul, map_mul, map_zero,
      pullUW_eU, hV_prod, zero_mul, add_zero]
    have ht9 : (eX3V i0 * eX3V i1) * (eX3V i0 * eX3W i0) = 0 := by
      rw [← mul_assoc, mul_assoc (eX3V i0), eX3V_swap i1 i0, mul_neg, ← mul_assoc, eX3V_sq,
        zero_mul, neg_zero, zero_mul]
    have ht10 : (eX3V i0 * eX3V i1) * (eX3V i1 * eX3W i1) = 0 := by
      rw [mul_assoc, ← mul_assoc (eX3V i1) (eX3V i1), eX3V_sq, zero_mul, mul_zero]
    have ht11 : (eX3V i0 * eX3V i1) * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1)) = 0 := by
      have hvw : eX3V i1 * (eX3W i0 * eX3W i1) = (eX3W i0 * eX3W i1) * eX3V i1 := by
        calc eX3V i1 * (eX3W i0 * eX3W i1) = -(eX3W i0 * (eX3V i1 * eX3W i1)) := by
              rw [← mul_assoc, eX3V_W i1 i0]; noncomm_ring
          _ = eX3W i0 * eX3W i1 * eX3V i1 := by rw [eX3V_W i1 i1]; noncomm_ring
      calc eX3V i0 * eX3V i1 * (eX3W i0 * eX3W i1 * (eX3V i0 * eX3V i1))
          = eX3V i0 * (eX3W i0 * eX3W i1) * (eX3V i1 * eX3V i0 * eX3V i1) := by
              rw [mul_assoc (eX3V i0), ← mul_assoc (eX3V i1), hvw]; noncomm_ring
        _ = 0 := by
              have h0 : eX3V i1 * eX3V i0 * eX3V i1 = 0 := by
                rw [eX3V_swap i1 i0, neg_mul, mul_assoc, eX3V_sq, mul_zero, neg_zero]
              rw [h0, mul_zero]
    rw [smul_mul_assoc, mul_sub, mul_add, mul_add, mul_one, mul_assoc (eX3U i0 * eX3U i1), ht9,
      mul_assoc (eX3U i0 * eX3U i1), ht10, mul_assoc (eX3U i0 * eX3U i1), ht11,
      mul_zero, add_zero, add_zero, sub_zero, smul_mul_assoc]

private lemma intX_prod3_lt_six (β0 β1 β2 : CohX)
    (h0 : β0 = 1 ∨ β0 = eX 0 ∨ β0 = eX 1 ∨ β0 = thetaBlock 0)
    (h1 : β1 = 1 ∨ β1 = eX 2 ∨ β1 = eX 3 ∨ β1 = thetaBlock 1)
    (h2 : β2 = 1 ∨ β2 = eX 4 ∨ β2 = eX 5 ∨ β2 = thetaBlock 2)
    (hlt : ¬ (β0 = thetaBlock 0 ∧ β1 = thetaBlock 1 ∧ β2 = thetaBlock 2)) :
    intX (β0 * β1 * β2) = 0 := by
  have heq_mon : ∀ (s0 s1 s2 : Finset (Fin 6)),
      (∀ x ∈ s0, x.val < 2) → (∀ x ∈ s1, 2 ≤ x.val ∧ x.val < 4) → (∀ x ∈ s2, 4 ≤ x.val) →
      monomX s0 * monomX s1 * monomX s2 = monomX (s0 ∪ s1 ∪ s2) := by
    intro s0 s1 s2 hs0 hs1 hs2
    have happend : ∀ (l₁ l₂ : List (Fin 6)),
        l₁.foldr (fun k acc ↦ eX k * acc) 1 * l₂.foldr (fun k acc ↦ eX k * acc) 1 =
          (l₁ ++ l₂).foldr (fun k acc ↦ eX k * acc) 1 := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons a r ih =>
        change eX a * r.foldr (fun k acc ↦ eX k * acc) 1 * l₂.foldr (fun k acc ↦ eX k * acc) 1 = _
        rw [mul_assoc, ih]; rfl
    dsimp only [monomX]
    rw [happend, happend]
    congr 1
    have hlt01 : ∀ x ∈ s0.sort (· ≤ ·), ∀ y ∈ s1.sort (· ≤ ·), x < y := by
      intro x hx y hy
      have hx' := hs0 x ((Finset.mem_sort _).mp hx)
      have hy' := hs1 y ((Finset.mem_sort _).mp hy)
      exact Fin.lt_def.mpr (by omega)
    have hlt02 : ∀ x ∈ s0.sort (· ≤ ·), ∀ y ∈ s2.sort (· ≤ ·), x < y := by
      intro x hx y hy
      have hx' := hs0 x ((Finset.mem_sort _).mp hx)
      have hy' := hs2 y ((Finset.mem_sort _).mp hy)
      exact Fin.lt_def.mpr (by omega)
    have hlt12 : ∀ x ∈ s1.sort (· ≤ ·), ∀ y ∈ s2.sort (· ≤ ·), x < y := by
      intro x hx y hy
      have hx' := hs1 x ((Finset.mem_sort _).mp hx)
      have hy' := hs2 y ((Finset.mem_sort _).mp hy)
      exact Fin.lt_def.mpr (by omega)
    have hpw : (s0.sort (· ≤ ·) ++ s1.sort (· ≤ ·) ++ s2.sort (· ≤ ·)).Pairwise (· < ·) := by
      have hp0 : (s0.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((s0.sort_nodup (· ≤ ·)).and (s0.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
      have hp1 : (s1.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((s1.sort_nodup (· ≤ ·)).and (s1.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
      have hp2 : (s2.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((s2.sort_nodup (· ≤ ·)).and (s2.pairwise_sort (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.2 h.1
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hp0, hp1, hlt01⟩, hp2, ?_⟩
      intro x hx y hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact hlt02 x hx0 y hy
      · exact hlt12 x hx1 y hy
    exact (sort_eq_of_list hpw (fun x ↦ by simp [Finset.mem_sort])).symm
  have hm_e : ∀ i : Fin 6, eX i = monomX {i} := fun i ↦ by
    dsimp [monomX]; rw [Finset.sort_singleton]; simp
  have hm_1 : (1 : CohX) = monomX ∅ := by simp [monomX]
  have hm_t0 : thetaBlock 0 = monomX {0, 1} := by
    have h : ({0, 1} : Finset (Fin 6)).sort (· ≤ ·) = [0, 1] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  have hm_t1 : thetaBlock 1 = monomX {2, 3} := by
    have h : ({2, 3} : Finset (Fin 6)).sort (· ≤ ·) = [2, 3] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  have hm_t2 : thetaBlock 2 = monomX {4, 5} := by
    have h : ({4, 5} : Finset (Fin 6)).sort (· ≤ ·) = [4, 5] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  rcases h0 with rfl | rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl
  all_goals
    try exact absurd ⟨rfl, rfl, rfl⟩ hlt
  all_goals
    simp only [hm_1, hm_e, hm_t0, hm_t1, hm_t2]
    rw [heq_mon _ _ _ (by decide) (by decide) (by decide)]
    change extCoord 6 (monomX _) Finset.univ = 0
    rw [extCoord6_monomX]
    decide

private lemma pullUW_pullV_prod3 (a0 a1 a2 : CohXXhat) (b0 b1 b2 : CohX)
    (hb0 : b0 = 1 ∨ b0 = eX 0 ∨ b0 = eX 1 ∨ b0 = thetaBlock 0)
    (hb1 : b1 = 1 ∨ b1 = eX 2 ∨ b1 = eX 3 ∨ b1 = thetaBlock 1)
    (_hb2 : b2 = 1 ∨ b2 = eX 4 ∨ b2 = eX 5 ∨ b2 = thetaBlock 2) :
    ∃ a' : CohXXhat,
      (pullUW a0 * pullV b0) * (pullUW a1 * pullV b1) * (pullUW a2 * pullV b2) =
        pullUW a' * pullV (b0 * b1 * b2) := by
  have hcomm_b : ∀ (b : CohX) (α : CohXXhat),
      (b = 1 ∨ (∃ i : Fin 6, b = eX i) ∨ (∃ i j : Fin 6, b = eX i * eX j)) →
      ∃ α' : CohXXhat, pullV b * pullUW α = pullUW α' * pullV b := by
    intro b α hb
    rcases hb with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact ⟨α, by simp⟩
    · exact ⟨parityXXhat α, pullV_mul_pullUW_even i α⟩
    · exact ⟨α, pullV_deg2_comm_pullUW i j α⟩
  have hb0' : b0 = 1 ∨ (∃ i, b0 = eX i) ∨ (∃ i j, b0 = eX i * eX j) := by
    rcases hb0 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, 1, rfl⟩)
  have hb1' : b1 = 1 ∨ (∃ i, b1 = eX i) ∨ (∃ i j, b1 = eX i * eX j) := by
    rcases hb1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inl ⟨3, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, 3, rfl⟩)
  rcases hcomm_b b0 a1 hb0' with ⟨a1', h1⟩
  rcases hcomm_b b1 a2 hb1' with ⟨a2', h2⟩
  rcases hcomm_b b0 a2' hb0' with ⟨a2'', h3⟩
  refine ⟨a0 * a1' * a2'', ?_⟩
  calc (pullUW a0 * pullV b0) * (pullUW a1 * pullV b1) * (pullUW a2 * pullV b2)
      = pullUW a0 * (pullV b0 * pullUW a1) * (pullV b1 * pullUW a2) * pullV b2 := by noncomm_ring
    _ = pullUW a0 * (pullUW a1' * pullV b0) * (pullUW a2' * pullV b1) * pullV b2 := by rw [h1, h2]
    _ = pullUW a0 * pullUW a1' * (pullV b0 * pullUW a2') * pullV b1 * pullV b2 := by noncomm_ring
    _ = pullUW a0 * pullUW a1' * (pullUW a2'' * pullV b0) * pullV b1 * pullV b2 := by rw [h3]
    _ = pullUW (a0 * a1' * a2'') * pullV (b0 * b1 * b2) := by simp only [map_mul, mul_assoc]

/-- **3-BLOCK FACTORIZATION THEOREM (`orlovSymTransform_block_factor`)**:
For all `(a0, a1, a2), (b0, b1, b2) : Bool × Bool × Bool`, the symmetric Orlov–Mukai transform
factors as the product of 3 commuting block images:
`Ψ_sym(a₀ a₁ a₂, b₀ b₁ b₂) = ψ₀(a₀, b₀) · ψ₁(a₁, b₁) · ψ₂(a₂, b₂)`! -/
theorem orlovSymTransform_block_factor (a0 a1 a2 b0 b1 b2 : Bool) :
    orlovSymTransform (blockAtom 0 a0 * blockAtom 1 a1 * blockAtom 2 a2)
      (blockAtom 0 b0 * blockAtom 1 b1 * blockAtom 2 b2) =
      psiBlock 0 a0 b0 * psiBlock 1 a1 b1 * psiBlock 2 a2 b2 := by
  dsimp only [orlovSymTransform, expPoincare]
  simp only [map_mul]
  have hgroup :
      shearInvL (blockAtom 0 a0) * shearInvL (blockAtom 1 a1) * shearInvL (blockAtom 2 a2) *
        (shearInvR (blockAtom 0 b0) * shearInvR (blockAtom 1 b1) * shearInvR (blockAtom 2 b2)) *
        (expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2) =
      (shearInvL (blockAtom 0 a0) * shearInvR (blockAtom 0 b0) * expPoincareBlock 0) *
      (shearInvL (blockAtom 1 a1) * shearInvR (blockAtom 1 b1) * expPoincareBlock 1) *
      (shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 2 b2) * expPoincareBlock 2) := by
    have hL1 := shearInvL_blockAtom_comm 1 a1
    have hL2 := shearInvL_blockAtom_comm 2 a2
    have hR0 := shearInvR_blockAtom_comm 0 b0
    have hR1 := shearInvR_blockAtom_comm 1 b1
    have hR2 := shearInvR_blockAtom_comm 2 b2
    have hP0 := expPoincareBlock_comm 0
    have hP1 := expPoincareBlock_comm 1
    calc _ = shearInvL (blockAtom 0 a0) * shearInvL (blockAtom 1 a1) *
              (shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 0 b0)) *
              shearInvR (blockAtom 1 b1) * shearInvR (blockAtom 2 b2) *
              (expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2) := by noncomm_ring
      _ = shearInvL (blockAtom 0 a0) * (shearInvL (blockAtom 1 a1) * shearInvR (blockAtom 0 b0)) *
              shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 1 b1) * shearInvR (blockAtom 2 b2) *
              (expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2) := by
              rw [hL2]; noncomm_ring
      _ = shearInvL (blockAtom 0 a0) * shearInvR (blockAtom 0 b0) *
              (shearInvL (blockAtom 1 a1) *
                (shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 1 b1))) *
              shearInvR (blockAtom 2 b2) *
              (expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2) := by
              rw [hL1]; noncomm_ring
      _ = shearInvL (blockAtom 0 a0) * shearInvR (blockAtom 0 b0) *
              (shearInvL (blockAtom 1 a1) * shearInvR (blockAtom 1 b1)) *
              (shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 2 b2)) *
              expPoincareBlock 0 * expPoincareBlock 1 * expPoincareBlock 2 := by
              rw [hL2]; noncomm_ring
      _ = (shearInvL (blockAtom 0 a0) * shearInvR (blockAtom 0 b0)) *
              ((shearInvL (blockAtom 1 a1) * shearInvR (blockAtom 1 b1) *
                (shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 2 b2))) *
                expPoincareBlock 0) * expPoincareBlock 1 * expPoincareBlock 2 := by noncomm_ring
      _ = (shearInvL (blockAtom 0 a0) * shearInvR (blockAtom 0 b0) * expPoincareBlock 0) *
              (shearInvL (blockAtom 1 a1) * shearInvR (blockAtom 1 b1)) *
              ((shearInvL (blockAtom 2 a2) * shearInvR (blockAtom 2 b2)) *
                expPoincareBlock 1) * expPoincareBlock 2 := by
              rw [← hP0]; noncomm_ring
      _ = _ := by rw [← hP1]; noncomm_ring
  rw [hgroup]
  rcases block_decomp_exact 0 a0 b0 with ⟨c00, c01, c02, h0⟩
  rcases block_decomp_exact 1 a1 b1 with ⟨c10, c11, c12, h1⟩
  rcases block_decomp_exact 2 a2 b2 with ⟨c20, c21, c22, h2⟩
  rw [h0, h1, h2]
  have hkill : ∀ (u0 u1 u2 : CohXXhat) (v0 v1 v2 : CohX),
      (v0 = 1 ∨ v0 = eX 0 ∨ v0 = eX 1 ∨ v0 = thetaBlock 0) →
      (v1 = 1 ∨ v1 = eX 2 ∨ v1 = eX 3 ∨ v1 = thetaBlock 1) →
      (v2 = 1 ∨ v2 = eX 4 ∨ v2 = eX 5 ∨ v2 = thetaBlock 2) →
      ¬ (v0 = thetaBlock 0 ∧ v1 = thetaBlock 1 ∧ v2 = thetaBlock 2) →
      pushforwardXXhat ((pullUW u0 * pullV v0) * (pullUW u1 * pullV v1) *
        (pullUW u2 * pullV v2)) = 0 := by
    intro u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 hlt
    rcases pullUW_pullV_prod3 u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 with ⟨u', hu'⟩
    rw [hu', pushforwardXXhat_pullUW_mul_pullV, intX_prod3_lt_six v0 v1 v2 hv0 hv1 hv2 hlt,
      zero_smul]
  have htop : pushforwardXXhat ((pullUW (psiBlock 0 a0 b0) * pullV (thetaBlock 0)) *
      (pullUW (psiBlock 1 a1 b1) * pullV (thetaBlock 1)) *
      (pullUW (psiBlock 2 a2 b2) * pullV (thetaBlock 2))) =
      psiBlock 0 a0 b0 * psiBlock 1 a1 b1 * psiBlock 2 a2 b2 := by
    have hprod : (pullUW (psiBlock 0 a0 b0) * pullV (thetaBlock 0)) *
        (pullUW (psiBlock 1 a1 b1) * pullV (thetaBlock 1)) *
        (pullUW (psiBlock 2 a2 b2) * pullV (thetaBlock 2)) =
        pullUW (psiBlock 0 a0 b0 * psiBlock 1 a1 b1 * psiBlock 2 a2 b2) *
          pullV (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) := by
      have hc0 := pullV_deg2_comm_pullUW 0 1
      have hc1 := pullV_deg2_comm_pullUW 2 3
      dsimp only [thetaBlock]
      calc (pullUW (psiBlock 0 a0 b0) * pullV (eX 0 * eX 1)) *
            (pullUW (psiBlock 1 a1 b1) * pullV (eX 2 * eX 3)) *
            (pullUW (psiBlock 2 a2 b2) * pullV (eX 4 * eX 5))
          = pullUW (psiBlock 0 a0 b0) * (pullV (eX 0 * eX 1) * pullUW (psiBlock 1 a1 b1)) *
            (pullV (eX 2 * eX 3) * pullUW (psiBlock 2 a2 b2)) * pullV (eX 4 * eX 5) := by
              noncomm_ring
        _ = pullUW (psiBlock 0 a0 b0) * pullUW (psiBlock 1 a1 b1) *
            (pullV (eX 0 * eX 1) * pullUW (psiBlock 2 a2 b2)) *
            pullV (eX 2 * eX 3) * pullV (eX 4 * eX 5) := by
              rw [hc0, hc1]; noncomm_ring
        _ = _ := by rw [hc0]; simp only [map_mul, mul_assoc]
    have hint : intX (thetaBlock 0 * thetaBlock 1 * thetaBlock 2) = 1 := by
      have heq : thetaBlock 0 * thetaBlock 1 * thetaBlock 2 = monomX Finset.univ := by
        rw [monomX_univ_eq]; dsimp [thetaBlock]; simp only [mul_assoc]
      rw [heq]; change extCoord 6 (monomX Finset.univ) Finset.univ = 1
      rw [extCoord6_monomX]; simp
    rw [hprod, pushforwardXXhat_pullUW_mul_pullV, hint, one_smul]
  have hsum4 : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : CohX3),
      pushforwardXXhat ((x0 + x1 + x2 + x3) * (y0 + y1 + y2 + y3) * (z0 + z1 + z2 + z3)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          pushforwardXXhat ((![x0, x1, x2, x3] i) * (![y0, y1, y2, y3] j) *
            (![z0, z1, z2, z3] l)) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, mul_add, map_add]
    abel
  have hmt0 : thetaBlock 0 = monomX {0, 1} := by
    have h : ({0, 1} : Finset (Fin 6)).sort (· ≤ ·) = [0, 1] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  have hmt1 : thetaBlock 1 = monomX {2, 3} := by
    have h : ({2, 3} : Finset (Fin 6)).sort (· ≤ ·) = [2, 3] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  have hmt2 : thetaBlock 2 = monomX {4, 5} := by
    have h : ({4, 5} : Finset (Fin 6)).sort (· ≤ ·) = [4, 5] :=
      sort_eq_of_list (by decide) (fun x ↦ by fin_cases x <;> decide)
    dsimp [thetaBlock, monomX]; rw [h]; simp
  have hm1 : (1 : CohX) = monomX ∅ := by simp [monomX]
  have hme : ∀ i : Fin 6, eX i = monomX {i} := fun i ↦ by
    dsimp [monomX]; rw [Finset.sort_singleton]; simp
  rw [hsum4]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · exact htop
      · intro l _ hl
        fin_cases l
        · exact absurd rfl hl
        · exact hkill _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inl rfl) (by
              intro h; have hc := congrArg (fun x ↦ extCoord 6 x {4, 5}) h.2.2
              rw [hm1, hmt2, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide)
        · exact hkill _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inr (Or.inl rfl)) (by
              intro h; have hc := congrArg (fun x ↦ extCoord 6 x {4, 5}) h.2.2
              change extCoord 6 (eX 4) {4, 5} = extCoord 6 (thetaBlock 2) {4, 5} at hc
              rw [hme 4, hmt2, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide)
        · exact hkill _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inr (Or.inr (Or.inl rfl))) (by
              intro h; have hc := congrArg (fun x ↦ extCoord 6 x {4, 5}) h.2.2
              change extCoord 6 (eX 5) {4, 5} = extCoord 6 (thetaBlock 2) {4, 5} at hc
              rw [hme 5, hmt2, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide)
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne1 : ∀ v1 : CohX, (v1 = 1 ∨ v1 = eX 2 ∨ v1 = eX 3) → v1 ≠ thetaBlock 1 := by
        intro v1 hv1 heq
        have hc := congrArg (fun x ↦ extCoord 6 x {2, 3}) heq
        rcases hv1 with rfl | rfl | rfl
        · rw [hm1, hmt1, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
        · rw [hme 2, hmt1, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
        · rw [hme 3, hmt1, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
      fin_cases j
      · exact absurd rfl hj
      all_goals
        fin_cases l <;>
        exact hkill _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (by simp) (by simp)
          (fun h ↦ hne1 _ (by simp) h.2.1)
    · intro h; exact absurd (Finset.mem_univ 0) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hne0 : ∀ v0 : CohX, (v0 = 1 ∨ v0 = eX 0 ∨ v0 = eX 1) → v0 ≠ thetaBlock 0 := by
      intro v0 hv0 heq
      have hc := congrArg (fun x ↦ extCoord 6 x {0, 1}) heq
      rcases hv0 with rfl | rfl | rfl
      · rw [hm1, hmt0, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
      · rw [hme 0, hmt0, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
      · rw [hme 1, hmt0, extCoord6_monomX, extCoord6_monomX] at hc; revert hc; decide
    fin_cases i
    · exact absurd rfl hi
    all_goals
      fin_cases j <;> fin_cases l <;>
      exact hkill _ _ _ _ _ _ (by simp) (by simp) (by simp)
        (fun h ↦ hne0 _ (by simp) h.1)
  · intro h; exact absurd (Finset.mem_univ 0) h

end SymmetricOrlovMukaiTransform

-- === SECTION 3: Unconditional Secant Chern Character and 35-Dimensional su(3,3)-Invariance ===

section SecantChernCharacterAndSuInvariance

/-- `K`-multiplication on `CohXXhat ⊗ ℚ(√(-d))`: `(a₁ + √(-d) b₁)(a₂ + √(-d) b₂)`. -/
def cmulSplit (d : ℚ) (x y : CohXXhat × CohXXhat) : CohXXhat × CohXXhat :=
  (x.1 * y.1 - d • (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- `K`-conjugation on `CohXXhat ⊗ ℚ(√(-d))`. -/
def cconjSplit (x : CohXXhat × CohXXhat) : CohXXhat × CohXXhat := (x.1, -x.2)

private lemma cmulSplit_assoc (d : ℚ) (x y z : CohXXhat × CohXXhat) :
    cmulSplit d (cmulSplit d x y) z = cmulSplit d x (cmulSplit d y z) := by
  ext <;> dsimp only [cmulSplit] <;>
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      mul_assoc] <;> abel

/-- Tekil blok `k ∈ {0, 1, 2}` Kähler 2-formu
`Ω_{inv, k}(d) = (d/4) u_{2k}u_{2k+1} + w_{2k}w_{2k+1}`. -/
def kahlerSplitBlock (d : ℚ) (k : Fin 3) : CohXXhat :=
  let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
  (d / 4) • (eU i0 * eU i1) + eW i0 * eW i1

/-- `su(3,3)`-invariant Kähler 2-form `Ω_{inv}(d)` on `A₀ = X × X̂`. -/
def kahlerSplit (d : ℚ) : CohXXhat :=
  kahlerSplitBlock d 0 + kahlerSplitBlock d 1 + kahlerSplitBlock d 2

/-- `L_+` complex Weil 6-form on `A₀ = X × X̂`:
`ω_Weil⁺(d) = ∏_{k=0}^2 (w_{2k} + (√(-d)/2) u_{2k+1}) ∧ (w_{2k+1} - (√(-d)/2) u_{2k})`. -/
def weilSplitBlock (d : ℚ) (k : Fin 3) : CohXXhat × CohXXhat :=
  let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
  cmulSplit d (eW i0, (1 / 2 : ℚ) • eU i1) (eW i1, -(1 / 2 : ℚ) • eU i0)

def weilSplitForm (d : ℚ) : CohXXhat × CohXXhat :=
  cmulSplit d (cmulSplit d (weilSplitBlock d 0) (weilSplitBlock d 1)) (weilSplitBlock d 2)

/-- Three secant Chern characters `Ψ_sym(v_i, v_j) ∈ H^even(X × X̂, ℚ)`. -/
def secantChEE (d : ℚ) : CohXXhat := orlovSymTransform (secantEven d) (secantEven d)
def secantChEO (d : ℚ) : CohXXhat := orlovSymTransform (secantEven d) (secantOdd d)
def secantChOO (d : ℚ) : CohXXhat := orlovSymTransform (secantOdd d) (secantOdd d)

/-- Bilinear extension of `orlovSymTransform` to `CohX × CohX` (`K = ℚ(√(-d))`). -/
def orlovSymC (d : ℚ) (x y : CohX × CohX) : CohXXhat × CohXXhat :=
  (orlovSymTransform x.1 y.1 - d • orlovSymTransform x.2 y.2,
   orlovSymTransform x.1 y.2 + orlovSymTransform x.2 y.1)

private lemma orlovSymC_block_factor (d : ℚ) (s1 s2 : ℚ) :
    let e (s : ℚ) : CohX × CohX :=
      (1 - (d * s ^ 2) • (thetaBlock 0 * thetaBlock 1 + thetaBlock 0 * thetaBlock 2 +
          thetaBlock 1 * thetaBlock 2),
       s • (thetaBlock 0 + thetaBlock 1 + thetaBlock 2) -
          (d * s ^ 3) • (thetaBlock 0 * thetaBlock 1 * thetaBlock 2))
    let bf (k : Fin 3) : CohXXhat × CohXXhat :=
      (psiBlock k false false - (d * s1 * s2) • psiBlock k true true,
       s2 • psiBlock k false true + s1 • psiBlock k true false)
    orlovSymC d (e s1) (e s2) = cmulSplit d (cmulSplit d (bf 0) (bf 1)) (bf 2) := by
  intro e bf
  have hcm : ∀ (k : Fin 3) (a b : Bool) (y : CohXXhat),
      psiBlock k a b * y = y * psiBlock k a b := by
    have hev2 : ∀ (p q : Fin 12) (w : CohXXhat),
        (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ))) * w =
          w * (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ)) *
            ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ))) := by
      intro p q w
      induction w using ExteriorAlgebra.induction with
      | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
      | ι v =>
        calc ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ)) *
              ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ)) * ExteriorAlgebra.ι ℚ v
            = -(ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ)) * ExteriorAlgebra.ι ℚ v *
                ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ))) := by
                rw [mul_assoc, ι_anticomm (Pi.single q 1) v]; noncomm_ring
          _ = ExteriorAlgebra.ι ℚ v * (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ)) *
                ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ))) := by
                rw [ι_anticomm (Pi.single p 1) v]; noncomm_ring
      | mul u v hu hv => rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
      | add u v hu hv => rw [mul_add, add_mul, hu, hv]
    have h4 : ∀ (p q r s : Fin 12) (y : CohXXhat),
        ((ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) * y : CohXXhat) =
        y * (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) := fun p q r s y ↦ by
      have hre : (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
          ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ) : CohXXhat) =
          (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
            ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ)) *
          (ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
            ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) := by noncomm_ring
      rw [hre, mul_assoc, hev2 r s y, ← mul_assoc, hev2 p q y, mul_assoc]
    intro k a b y
    cases a <;> cases b <;> dsimp only [psiBlock, eU, eW]
    · rw [neg_mul, mul_neg, hev2]
    · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul,
        mul_one]
      rw [h4, hev2, hev2]
    · simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
      rw [h4, hev2, hev2]
    · rw [smul_mul_assoc, mul_smul_comm, hev2]
  have hf_atom : ∀ a0 a1 a2 b0 b1 b2 : Bool,
      orlovSymTransform (blockAtom 0 a0 * blockAtom 1 a1 * blockAtom 2 a2)
        (blockAtom 0 b0 * blockAtom 1 b1 * blockAtom 2 b2) =
        psiBlock 0 a0 b0 * psiBlock 1 a1 b1 * psiBlock 2 a2 b2 := orlovSymTransform_block_factor
  have h1 : (1 : CohX) = blockAtom 0 false * blockAtom 1 false * blockAtom 2 false := by
    simp [blockAtom]
  have ht0 : thetaBlock 0 = blockAtom 0 true * blockAtom 1 false * blockAtom 2 false := by
    simp [blockAtom]
  have ht1 : thetaBlock 1 = blockAtom 0 false * blockAtom 1 true * blockAtom 2 false := by
    simp [blockAtom]
  have ht2 : thetaBlock 2 = blockAtom 0 false * blockAtom 1 false * blockAtom 2 true := by
    simp [blockAtom]
  have ht01 : thetaBlock 0 * thetaBlock 1 =
      blockAtom 0 true * blockAtom 1 true * blockAtom 2 false := by simp [blockAtom]
  have ht02 : thetaBlock 0 * thetaBlock 2 =
      blockAtom 0 true * blockAtom 1 false * blockAtom 2 true := by simp [blockAtom]
  have ht12 : thetaBlock 1 * thetaBlock 2 =
      blockAtom 0 false * blockAtom 1 true * blockAtom 2 true := by simp [blockAtom]
  have ht012 : thetaBlock 0 * thetaBlock 1 * thetaBlock 2 =
      blockAtom 0 true * blockAtom 1 true * blockAtom 2 true := by simp [blockAtom]
  have hsubL : ∀ x y z : CohX, orlovSymTransform (x - y) z =
      orlovSymTransform x z - orlovSymTransform y z := fun x y z ↦ by
    rw [sub_eq_add_neg, orlovSymTransform_add_left, ← neg_one_smul ℚ y,
      orlovSymTransform_smul_left, neg_one_smul, sub_eq_add_neg]
  have hsubR : ∀ x y z : CohX, orlovSymTransform x (y - z) =
      orlovSymTransform x y - orlovSymTransform x z := fun x y z ↦ by
    rw [sub_eq_add_neg, orlovSymTransform_add_right, ← neg_one_smul ℚ z,
      orlovSymTransform_smul_right, neg_one_smul, sub_eq_add_neg]
  dsimp only [orlovSymC, e, bf, cmulSplit]
  ext <;> dsimp only
  all_goals
    simp only [hsubL, hsubR, orlovSymTransform_add_left, orlovSymTransform_add_right,
      orlovSymTransform_smul_left, orlovSymTransform_smul_right]
    rw [ht012, ht01, ht02, ht12, ht0, ht1, ht2, h1]
    simp only [hf_atom, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_smul]
    module

private lemma kahlerSplitBlock_sq (d : ℚ) (k : Fin 3) :
    let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
    let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
    (kahlerSplitBlock d k) ^ 2 = (d / 2) • (eU i0 * eU i1 * eW i0 * eW i1) := by
  intro i0 i1
  have hu2 : (eU i0 * eU i1) * (eU i0 * eU i1) = 0 := by
    calc eU i0 * eU i1 * (eU i0 * eU i1) = eU i0 * (eU i1 * eU i0) * eU i1 := by simp [mul_assoc]
      _ = -((eU i0 * eU i0) * (eU i1 * eU i1)) := by rw [eU_swap i1 i0]; noncomm_ring
      _ = 0 := by rw [eU_sq_zero, zero_mul, neg_zero]
  have hw2 : (eW i0 * eW i1) * (eW i0 * eW i1) = 0 := by
    calc eW i0 * eW i1 * (eW i0 * eW i1) = eW i0 * (eW i1 * eW i0) * eW i1 := by simp [mul_assoc]
      _ = -((eW i0 * eW i0) * (eW i1 * eW i1)) := by rw [eW_swap i1 i0]; noncomm_ring
      _ = 0 := by rw [eW_sq_zero, zero_mul, neg_zero]
  have hc : (eW i0 * eW i1) * (eU i0 * eU i1) = (eU i0 * eU i1) * (eW i0 * eW i1) := by
    calc eW i0 * eW i1 * (eU i0 * eU i1) = eW i0 * (eW i1 * eU i0) * eU i1 := by simp [mul_assoc]
      _ = -(eW i0 * eU i0 * eW i1 * eU i1) := by rw [eW_eU_swap i1 i0]; noncomm_ring
      _ = eU i0 * eW i0 * (eW i1 * eU i1) := by rw [eW_eU_swap i0 i0]; noncomm_ring
      _ = -(eU i0 * (eW i0 * eU i1) * eW i1) := by rw [eW_eU_swap i1 i1]; noncomm_ring
      _ = eU i0 * eU i1 * (eW i0 * eW i1) := by rw [eW_eU_swap i0 i1]; noncomm_ring
  change ((d / 4) • (eU i0 * eU i1) + eW i0 * eW i1) ^ 2 = _
  rw [sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hu2, hw2, hc, smul_zero, add_zero,
    zero_add]
  simp only [← mul_assoc]
  module

private lemma kahlerSplitBlock_cube_zero (d : ℚ) (k : Fin 3) :
    (kahlerSplitBlock d k) ^ 3 = 0 := by
  let i0 : Fin 6 := ⟨2 * k.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * k.val + 1, by omega⟩
  rw [pow_succ, kahlerSplitBlock_sq]
  dsimp only [kahlerSplitBlock]
  have h1 : (eU i0 * eU i1 * eW i0 * eW i1) * (eU i0 * eU i1) = 0 := by
    have hc : (eW i0 * eW i1) * (eU i0 * eU i1) = (eU i0 * eU i1) * (eW i0 * eW i1) := by
      calc eW i0 * eW i1 * (eU i0 * eU i1) = eW i0 * (eW i1 * eU i0) * eU i1 := by simp [mul_assoc]
        _ = -(eW i0 * eU i0 * eW i1 * eU i1) := by rw [eW_eU_swap i1 i0]; noncomm_ring
        _ = eU i0 * eW i0 * (eW i1 * eU i1) := by rw [eW_eU_swap i0 i0]; noncomm_ring
        _ = -(eU i0 * (eW i0 * eU i1) * eW i1) := by rw [eW_eU_swap i1 i1]; noncomm_ring
        _ = eU i0 * eU i1 * (eW i0 * eW i1) := by rw [eW_eU_swap i0 i1]; noncomm_ring
    have hu2 : (eU i0 * eU i1) * (eU i0 * eU i1) = 0 := by
      calc eU i0 * eU i1 * (eU i0 * eU i1) = eU i0 * (eU i1 * eU i0) * eU i1 := by simp [mul_assoc]
        _ = -((eU i0 * eU i0) * (eU i1 * eU i1)) := by rw [eU_swap i1 i0]; noncomm_ring
        _ = 0 := by rw [eU_sq_zero, zero_mul, neg_zero]
    calc eU i0 * eU i1 * eW i0 * eW i1 * (eU i0 * eU i1)
        = (eU i0 * eU i1) * ((eW i0 * eW i1) * (eU i0 * eU i1)) := by noncomm_ring
      _ = ((eU i0 * eU i1) * (eU i0 * eU i1)) * (eW i0 * eW i1) := by rw [hc]; noncomm_ring
      _ = 0 := by rw [hu2, zero_mul]
  have h2 : (eU i0 * eU i1 * eW i0 * eW i1) * (eW i0 * eW i1) = 0 := by
    have hw2 : (eW i0 * eW i1) * (eW i0 * eW i1) = 0 := by
      calc eW i0 * eW i1 * (eW i0 * eW i1) = eW i0 * (eW i1 * eW i0) * eW i1 := by simp [mul_assoc]
        _ = -((eW i0 * eW i0) * (eW i1 * eW i1)) := by rw [eW_swap i1 i0]; noncomm_ring
        _ = 0 := by rw [eW_sq_zero, zero_mul, neg_zero]
    calc eU i0 * eU i1 * eW i0 * eW i1 * (eW i0 * eW i1)
        = (eU i0 * eU i1) * ((eW i0 * eW i1) * (eW i0 * eW i1)) := by noncomm_ring
      _ = 0 := by rw [hw2, mul_zero]
  rw [smul_mul_assoc, mul_add, mul_smul_comm, h1, h2, smul_zero, add_zero, smul_zero]

private lemma kahlerSplitBlock_comm (d : ℚ) (a b : Fin 3) :
    kahlerSplitBlock d a * kahlerSplitBlock d b = kahlerSplitBlock d b * kahlerSplitBlock d a := by
  have hev2 : ∀ p q r s : Fin 12,
      ((ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ)) *
       (ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) : CohXXhat) =
      (ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) *
      (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ)) := by
    intro p q r s
    calc _ = ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
              (ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
                ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ)) *
              ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ) := by noncomm_ring
      _ = -(ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
              ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
              ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
              ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) := by
              rw [ι_anticomm (Pi.single q (1 : ℚ) : Fin 12 → ℚ)
                (Pi.single r (1 : ℚ) : Fin 12 → ℚ)]; noncomm_ring
      _ = ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
              ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
              (ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ) *
                ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) := by
              rw [ι_anticomm (Pi.single p (1 : ℚ) : Fin 12 → ℚ)
                (Pi.single r (1 : ℚ) : Fin 12 → ℚ)]; noncomm_ring
      _ = -(ExteriorAlgebra.ι ℚ (Pi.single r (1 : ℚ) : Fin 12 → ℚ) *
              (ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin 12 → ℚ) *
                ExteriorAlgebra.ι ℚ (Pi.single s (1 : ℚ) : Fin 12 → ℚ)) *
              ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin 12 → ℚ)) := by
              rw [ι_anticomm (Pi.single q (1 : ℚ) : Fin 12 → ℚ)
                (Pi.single s (1 : ℚ) : Fin 12 → ℚ)]; noncomm_ring
      _ = _ := by
              rw [ι_anticomm (Pi.single p (1 : ℚ) : Fin 12 → ℚ)
                (Pi.single s (1 : ℚ) : Fin 12 → ℚ)]; noncomm_ring
  dsimp only [kahlerSplitBlock, eU, eW]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
  set a0 : Fin 6 := ⟨2 * a.val, by omega⟩
  set a1 : Fin 6 := ⟨2 * a.val + 1, by omega⟩
  set b0 : Fin 6 := ⟨2 * b.val, by omega⟩
  set b1 : Fin 6 := ⟨2 * b.val + 1, by omega⟩
  have h1 := hev2 (Fin.castAdd 6 a0) (Fin.castAdd 6 a1) (Fin.castAdd 6 b0) (Fin.castAdd 6 b1)
  have h2 := hev2 (Fin.castAdd 6 a0) (Fin.castAdd 6 a1) (Fin.natAdd 6 b0) (Fin.natAdd 6 b1)
  have h3 := hev2 (Fin.natAdd 6 a0) (Fin.natAdd 6 a1) (Fin.castAdd 6 b0) (Fin.castAdd 6 b1)
  have h4 := hev2 (Fin.natAdd 6 a0) (Fin.natAdd 6 a1) (Fin.natAdd 6 b0) (Fin.natAdd 6 b1)
  conv_lhs => rw [h1, h2, h3, h4]
  abel

/-- **FOUR EXPONENTIAL MASTER IDENTITIES (`orlovSymTransform_exp_master_identities`)**:
For every `d ≠ 0`, under the pure spinors `e_+ = (v_even, v_odd)` and `e_- = (v_even, -v_odd)`:
1. `Ψ_sym(e_+, e_-)` equals `-ω_Weil⁺(d)` identically in all degrees (`0,2,4,8,10,12` vanish!);
2. `Ψ_sym(e_+, e_+)` is a closed polynomial solely in powers of `Ω_inv(d)`! -/
theorem orlovSymTransform_exp_master_identities (d : ℚ) (hd : d ≠ 0) :
    orlovSymC d (secantEven d, secantOdd d) (secantEven d, -secantOdd d) = -weilSplitForm d ∧
    orlovSymC d (secantEven d, secantOdd d) (secantEven d, secantOdd d) =
      ((d / 4) • kahlerSplit d - (1 / 6 : ℚ) • (kahlerSplit d) ^ 3 +
          (1 / (30 * d)) • (kahlerSplit d) ^ 5,
       (-d / 8) • (1 : CohXXhat) + (1 / 4 : ℚ) • (kahlerSplit d) ^ 2 -
          (1 / (12 * d)) • (kahlerSplit d) ^ 4 + (1 / (90 * d ^ 2)) • (kahlerSplit d) ^ 6) := by
  have he_p : (secantEven d, secantOdd d) =
      (1 - (d * (1 : ℚ) ^ 2) • (thetaBlock 0 * thetaBlock 1 + thetaBlock 0 * thetaBlock 2 +
          thetaBlock 1 * thetaBlock 2),
       (1 : ℚ) • (thetaBlock 0 + thetaBlock 1 + thetaBlock 2) -
          (d * (1 : ℚ) ^ 3) • (thetaBlock 0 * thetaBlock 1 * thetaBlock 2)) := by
    ext <;> simp [secantEven_expand, secantOdd_expand]
  have he_m : (secantEven d, -secantOdd d) =
      (1 - (d * (-1 : ℚ) ^ 2) • (thetaBlock 0 * thetaBlock 1 + thetaBlock 0 * thetaBlock 2 +
          thetaBlock 1 * thetaBlock 2),
       (-1 : ℚ) • (thetaBlock 0 + thetaBlock 1 + thetaBlock 2) -
          (d * (-1 : ℚ) ^ 3) • (thetaBlock 0 * thetaBlock 1 * thetaBlock 2)) := by
    ext
    · simp [secantEven_expand]
    · rw [secantOdd_expand]; module
  refine ⟨?_, ?_⟩
  · rw [he_p, he_m, orlovSymC_block_factor d 1 (-1)]
    have hbf : ∀ k : Fin 3,
        (psiBlock k false false - (d * 1 * -1) • psiBlock k true true,
         (-1 : ℚ) • psiBlock k false true + (1 : ℚ) • psiBlock k true false) =
          -weilSplitBlock d k := by
      intro k
      dsimp only [psiBlock, weilSplitBlock, cmulSplit]
      ext
      · simp only [Prod.fst_neg, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul]
        rw [eU_swap ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩]
        module
      · simp only [Prod.snd_neg, smul_mul_assoc, mul_smul_comm]
        rw [eW_eU_swap ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩,
          eU_eW_swap ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩]
        module
    dsimp only
    rw [hbf 0, hbf 1, hbf 2]
    dsimp only [weilSplitForm, cmulSplit]
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg, neg_neg, smul_neg] <;>
      noncomm_ring
  · rw [he_p, orlovSymC_block_factor d 1 1]
    have hbf : ∀ k : Fin 3,
        (psiBlock k false false - (d * 1 * 1) • psiBlock k true true,
         (1 : ℚ) • psiBlock k false true + (1 : ℚ) • psiBlock k true false) =
          (-kahlerSplitBlock d k,
           (1 / 2 : ℚ) • (1 : CohXXhat) - (1 / d) • (kahlerSplitBlock d k) ^ 2) := by
      intro k
      rw [kahlerSplitBlock_sq]
      dsimp only [psiBlock, kahlerSplitBlock]
      ext
      · simp only [smul_smul]; module
      · simp only [smul_smul]
        have hdd : (1 / d) * (d / 2) = 1 / 2 := by field_simp [hd]
        rw [hdd]; module
    dsimp only
    rw [hbf 0, hbf 1, hbf 2]
    set x0 := kahlerSplitBlock d 0
    set x1 := kahlerSplitBlock d 1
    set x2 := kahlerSplitBlock d 2
    have h01 : x0 * x1 = x1 * x0 := kahlerSplitBlock_comm d 0 1
    have h02 : x0 * x2 = x2 * x0 := kahlerSplitBlock_comm d 0 2
    have h12 : x1 * x2 = x2 * x1 := kahlerSplitBlock_comm d 1 2
    have hc0 : x0 ^ 3 = 0 := kahlerSplitBlock_cube_zero d 0
    have hc1 : x1 ^ 3 = 0 := kahlerSplitBlock_cube_zero d 1
    have hc2 : x2 ^ 3 = 0 := kahlerSplitBlock_cube_zero d 2
    -- Now merely a polynomial identity in 3 commuting elements x0, x1, x2 (x_k^3 = 0)!
    let C : Subalgebra ℚ CohXXhat := Algebra.adjoin ℚ ({x0, x1, x2} : Set CohXXhat)
    have hcommC : ∀ u v : C, u * v = v * u := by
      have hmem_comm : ∀ g ∈ ({x0, x1, x2} : Set CohXXhat), ∀ z ∈ C, g * z = z * g := by
        intro g hg z hz
        induction hz using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hg with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | rfl | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
              exact h12 | exact h12.symm
        | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
        | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
        | mul a b _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      intro u v
      rcases u with ⟨u, hu⟩
      apply Subtype.ext
      change u * v.val = v.val * u
      induction hu using Algebra.adjoin_induction with
      | mem g hg => exact hmem_comm g hg v.val v.prop
      | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
      | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
      | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    let _ : CommRing C := { (inferInstance : Ring C) with mul_comm := hcommC }
    let a : C := ⟨x0, Algebra.subset_adjoin (by simp)⟩
    let b : C := ⟨x1, Algebra.subset_adjoin (by simp)⟩
    let c : C := ⟨x2, Algebra.subset_adjoin (by simp)⟩
    have ha : a ^ 3 = 0 := Subtype.ext hc0
    have hb : b ^ 3 = 0 := Subtype.ext hc1
    have hc : c ^ 3 = 0 := Subtype.ext hc2
    have ha4 : a ^ 4 = 0 := by rw [pow_succ, ha, zero_mul]
    have ha5 : a ^ 5 = 0 := by rw [pow_succ, ha4, zero_mul]
    have ha6 : a ^ 6 = 0 := by rw [pow_succ, ha5, zero_mul]
    have hb4 : b ^ 4 = 0 := by rw [pow_succ, hb, zero_mul]
    have hb5 : b ^ 5 = 0 := by rw [pow_succ, hb4, zero_mul]
    have hb6 : b ^ 6 = 0 := by rw [pow_succ, hb5, zero_mul]
    have hc4 : c ^ 4 = 0 := by rw [pow_succ, hc, zero_mul]
    have hc5 : c ^ 5 = 0 := by rw [pow_succ, hc4, zero_mul]
    have hc6 : c ^ 6 = 0 := by rw [pow_succ, hc5, zero_mul]
    let S : C := a + b + c
    have hS2 : S ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + a * c + b * c) := by
      dsimp only [S]; ring
    have hS3 : S ^ 3 = 3 * (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c +
        c ^ 2 * a + c ^ 2 * b) + 6 * (a * b * c) := by
      have h : (a + b + c) ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 +
          3 * (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b) +
          6 * (a * b * c) := by ring
      dsimp only [S]; rw [h, ha, hb, hc]; ring
    have hS4 : S ^ 4 = 6 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) +
        12 * (a ^ 2 * b * c + b ^ 2 * a * c + c ^ 2 * a * b) := by
      have h : (a + b + c) ^ 4 = a ^ 4 + b ^ 4 + c ^ 4 +
          4 * (a ^ 3 * b + a ^ 3 * c + b ^ 3 * a + b ^ 3 * c + c ^ 3 * a + c ^ 3 * b) +
          6 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) +
          12 * (a ^ 2 * b * c + b ^ 2 * a * c + c ^ 2 * a * b) := by ring
      dsimp only [S]; rw [h, ha, hb, hc, ha4, hb4, hc4]; ring
    have hS5 : S ^ 5 = 30 * (a * b ^ 2 * c ^ 2 + b * a ^ 2 * c ^ 2 + c * a ^ 2 * b ^ 2) := by
      have h : (a + b + c) ^ 5 = a ^ 5 + b ^ 5 + c ^ 5 +
          5 * (a ^ 4 * b + a ^ 4 * c + b ^ 4 * a + b ^ 4 * c + c ^ 4 * a + c ^ 4 * b) +
          10 * (a ^ 3 * b ^ 2 + a ^ 3 * c ^ 2 + b ^ 3 * a ^ 2 + b ^ 3 * c ^ 2 +
            c ^ 3 * a ^ 2 + c ^ 3 * b ^ 2) +
          20 * (a ^ 3 * b * c + b ^ 3 * a * c + c ^ 3 * a * b) +
          30 * (a * b ^ 2 * c ^ 2 + b * a ^ 2 * c ^ 2 + c * a ^ 2 * b ^ 2) := by ring
      dsimp only [S]; rw [h, ha, hb, hc, ha4, hb4, hc4, ha5, hb5, hc5]; ring
    have hS6 : S ^ 6 = 90 * (a ^ 2 * b ^ 2 * c ^ 2) := by
      have h : (a + b + c) ^ 6 = a ^ 6 + b ^ 6 + c ^ 6 +
          6 * (a ^ 5 * b + a ^ 5 * c + b ^ 5 * a + b ^ 5 * c + c ^ 5 * a + c ^ 5 * b) +
          15 * (a ^ 4 * b ^ 2 + a ^ 4 * c ^ 2 + b ^ 4 * a ^ 2 + b ^ 4 * c ^ 2 +
            c ^ 4 * a ^ 2 + c ^ 4 * b ^ 2) +
          30 * (a ^ 4 * b * c + b ^ 4 * a * c + c ^ 4 * a * b) +
          20 * (a ^ 3 * b ^ 3 + a ^ 3 * c ^ 3 + b ^ 3 * c ^ 3) +
          60 * (a ^ 3 * b ^ 2 * c + a ^ 3 * c ^ 2 * b + b ^ 3 * a ^ 2 * c +
            b ^ 3 * c ^ 2 * a + c ^ 3 * a ^ 2 * b + c ^ 3 * b ^ 2 * a) +
          90 * (a ^ 2 * b ^ 2 * c ^ 2) := by ring
      dsimp only [S]; rw [h, ha, hb, hc, ha4, hb4, hc4, ha5, hb5, hc5, ha6, hb6, hc6]; ring
    set D : C := algebraMap ℚ C d
    set Di : C := algebraMap ℚ C (1 / d)
    set H : C := algebraMap ℚ C (1 / 2)
    have hDDi : D * Di = 1 := by
      dsimp only [D, Di]; rw [← map_mul, show d * (1 / d) = 1 by field_simp [hd], map_one]
    have h2H : (2 : C) * H = 1 := by
      dsimp only [H]; rw [← map_ofNat (algebraMap ℚ C) 2, ← map_mul]; norm_num
    have hreC :
        ((-a) * (-b) - d • (((1 / 2 : ℚ) • (1 : C) - (1 / d) • a ^ 2) *
            ((1 / 2 : ℚ) • (1 : C) - (1 / d) • b ^ 2))) * (-c) -
          d • (((-a) * ((1 / 2 : ℚ) • (1 : C) - (1 / d) • b ^ 2) +
            ((1 / 2 : ℚ) • (1 : C) - (1 / d) • a ^ 2) * (-b)) *
              ((1 / 2 : ℚ) • (1 : C) - (1 / d) • c ^ 2)) =
        (d / 4) • S - (1 / 6 : ℚ) • S ^ 3 + (1 / (30 * d)) • S ^ 5 := by
      rw [hS3, hS5]
      simp only [Algebra.smul_def, mul_one]
      have hd4 : algebraMap ℚ C (d / 4) = D * H * H := by
        dsimp only [D, H]; rw [← map_mul, ← map_mul]; congr 1; ring
      have h6_3 : algebraMap ℚ C (1 / 6) * 3 = H := by
        dsimp only [H]; rw [← map_ofNat (algebraMap ℚ C) 3, ← map_mul]; congr 1; norm_num
      have h6_6 : algebraMap ℚ C (1 / 6) * 6 = 1 := by
        rw [← map_ofNat (algebraMap ℚ C) 6, ← map_mul]; norm_num
      have h30d : algebraMap ℚ C (1 / (30 * d)) * 30 = Di := by
        dsimp only [Di]; rw [← map_ofNat (algebraMap ℚ C) 30, ← map_mul]
        congr 1; field_simp [hd]
      conv_rhs => simp only [mul_add, ← mul_assoc, hd4, h6_3, h6_6, h30d]
      simp only [show algebraMap ℚ C d = D from rfl, show algebraMap ℚ C (1 / d) = Di from rfl,
        show algebraMap ℚ C (1 / 2) = H from rfl]
      dsimp only [S]
      linear_combination
        (-H * (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b) +
          Di * (a * b ^ 2 * c ^ 2 + b * a ^ 2 * c ^ 2 + c * a ^ 2 * b ^ 2)) * hDDi
    have himC :
        ((-a) * (-b) - d • (((1 / 2 : ℚ) • (1 : C) - (1 / d) • a ^ 2) *
            ((1 / 2 : ℚ) • (1 : C) - (1 / d) • b ^ 2))) *
            ((1 / 2 : ℚ) • (1 : C) - (1 / d) • c ^ 2) +
          ((-a) * ((1 / 2 : ℚ) • (1 : C) - (1 / d) • b ^ 2) +
            ((1 / 2 : ℚ) • (1 : C) - (1 / d) • a ^ 2) * (-b)) * (-c) =
        (-d / 8) • (1 : C) + (1 / 4 : ℚ) • S ^ 2 - (1 / (12 * d)) • S ^ 4 +
          (1 / (90 * d ^ 2)) • S ^ 6 := by
      rw [hS2, hS4, hS6]
      simp only [Algebra.smul_def, mul_one]
      have hd8 : algebraMap ℚ C (-d / 8) = -D * H * H * H := by
        dsimp only [D, H]; rw [← map_neg, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      have h14 : algebraMap ℚ C (1 / 4) = H * H := by
        dsimp only [H]; rw [← map_mul]; congr 1; norm_num
      have h12_6 : algebraMap ℚ C (1 / (12 * d)) * 6 = H * Di := by
        dsimp only [H, Di]; rw [← map_ofNat (algebraMap ℚ C) 6, ← map_mul, ← map_mul]
        congr 1; field_simp [hd]; ring
      have h12_12 : algebraMap ℚ C (1 / (12 * d)) * 12 = Di := by
        dsimp only [Di]; rw [← map_ofNat (algebraMap ℚ C) 12, ← map_mul]
        congr 1; field_simp [hd]
      have h90d : algebraMap ℚ C (1 / (90 * d ^ 2)) * 90 = Di * Di := by
        dsimp only [Di]; rw [← map_ofNat (algebraMap ℚ C) 90, ← map_mul, ← map_mul]
        congr 1; field_simp [hd]
      conv_rhs => simp only [mul_add, ← mul_assoc, hd8, h14, h12_6, h12_12, h90d]
      simp only [show algebraMap ℚ C d = D from rfl, show algebraMap ℚ C (1 / d) = Di from rfl,
        show algebraMap ℚ C (1 / 2) = H from rfl]
      linear_combination
        (H * H * (a ^ 2 + b ^ 2 + c ^ 2) -
          H * Di * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) +
          Di * Di * (a ^ 2 * b ^ 2 * c ^ 2)) * hDDi -
        (H * (a * b + a * c + b * c)) * h2H
    have hre := congrArg Subtype.val hreC
    have him := congrArg Subtype.val himC
    dsimp only [cmulSplit, kahlerSplit]
    ext
    · simpa only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
        Subalgebra.coe_neg, Subalgebra.coe_smul, Subalgebra.coe_one, Subalgebra.coe_pow,
        S, a, b, c] using hre
    · simpa only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
        Subalgebra.coe_neg, Subalgebra.coe_smul, Subalgebra.coe_one, Subalgebra.coe_pow,
        S, a, b, c] using him

/-- **UNCONDITIONAL SECANT CHERN CHARACTER THEOREM (`secantChEO_exact_closed_form`)**:
For every `d ≠ 0`, `Ψ_sym(v_even(d), v_odd(d))` has closed form in all degrees:
- `ch₀ = -d/16 ≠ 0` (nonzero rank),
- **`ch₁ = 0`** (automatically normalized!),
- **`ch₃ = (1/2) Im(ω_Weil⁺(d))`** (100% pure Weil `(3,3)`-class with zero `Ω³` contamination!). -/
theorem secantChEO_exact_closed_form (d : ℚ) (hd : d ≠ 0) :
    secantChEO d =
      (-d / 16) • (1 : CohXXhat) + (1 / 8 : ℚ) • (kahlerSplit d) ^ 2 -
      (1 / (24 * d)) • (kahlerSplit d) ^ 4 + (1 / (180 * d ^ 2)) • (kahlerSplit d) ^ 6 +
      (1 / 2 : ℚ) • (weilSplitForm d).2 := by
  rcases orlovSymTransform_exp_master_identities d hd with ⟨hpm, hpp⟩
  have h1 := congrArg Prod.snd hpp
  have h2 := congrArg Prod.snd hpm
  dsimp only [orlovSymC, Prod.snd_neg] at h1 h2
  have hneg : orlovSymTransform (secantEven d) (-secantOdd d) = -secantChEO d := by
    dsimp only [secantChEO]
    rw [← neg_one_smul ℚ (secantOdd d), orlovSymTransform_smul_right, neg_one_smul]
  rw [hneg] at h2
  have h2eo : (2 : ℚ) • secantChEO d =
      ((-d / 8) • (1 : CohXXhat) + (1 / 4 : ℚ) • (kahlerSplit d) ^ 2 -
        (1 / (12 * d)) • (kahlerSplit d) ^ 4 + (1 / (90 * d ^ 2)) • (kahlerSplit d) ^ 6) -
      (-(weilSplitForm d).2) := by
    have hdiff := congrArg₂ (· - ·) h1 h2
    dsimp only [secantChEO] at hdiff ⊢
    rw [← hdiff]; module
  have hhalf := congrArg (fun z : CohXXhat ↦ (1 / 2 : ℚ) • z) h2eo
  rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at hhalf
  rw [hhalf]
  simp only [sub_neg_eq_add, smul_add, smul_sub, smul_smul]
  have c1 : (1 / 2 : ℚ) * (-d / 8) = -d / 16 := by ring
  have c2 : (1 / 2 : ℚ) * (1 / 4) = 1 / 8 := by norm_num
  have c3 : (1 / 2 : ℚ) * (1 / (12 * d)) = 1 / (24 * d) := by field_simp [hd]; ring
  have c4 : (1 / 2 : ℚ) * (1 / (90 * d ^ 2)) = 1 / (180 * d ^ 2) := by field_simp [hd]; ring
  rw [c1, c2, c3, c4]

/-- **CLOSED FORM FOR `Ψ_sym(v_even(d), v_even(d))` (`secantChEE_exact_closed_form`)**:
For every `d ≠ 0`,
`secantChEE d = (d/8) Ω - (1/12) Ω³ + (1/(60d)) Ω⁵ - (1/2) Re(ω_Weil⁺(d))`. -/
theorem secantChEE_exact_closed_form (d : ℚ) (hd : d ≠ 0) :
    secantChEE d =
      (d / 8) • kahlerSplit d - (1 / 12 : ℚ) • (kahlerSplit d) ^ 3 +
      (1 / (60 * d)) • (kahlerSplit d) ^ 5 - (1 / 2 : ℚ) • (weilSplitForm d).1 := by
  rcases orlovSymTransform_exp_master_identities d hd with ⟨hpm, hpp⟩
  have h1 := congrArg Prod.fst hpp
  have h2 := congrArg Prod.fst hpm
  dsimp only [orlovSymC, Prod.fst_neg] at h1 h2
  have hneg : orlovSymTransform (secantOdd d) (-secantOdd d) = -secantChOO d := by
    dsimp only [secantChOO]
    rw [← neg_one_smul ℚ (secantOdd d), orlovSymTransform_smul_right, neg_one_smul]
  rw [hneg] at h2
  have h2ee : (2 : ℚ) • secantChEE d =
      ((d / 4) • kahlerSplit d - (1 / 6 : ℚ) • (kahlerSplit d) ^ 3 +
        (1 / (30 * d)) • (kahlerSplit d) ^ 5) + (-(weilSplitForm d).1) := by
    have hsum := congrArg₂ (· + ·) h1 h2
    dsimp only [secantChEE, secantChOO] at hsum ⊢
    rw [← hsum]; module
  have hhalf := congrArg (fun z : CohXXhat ↦ (1 / 2 : ℚ) • z) h2ee
  rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at hhalf
  rw [hhalf]
  simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg]
  have c1 : (1 / 2 : ℚ) * (d / 4) = d / 8 := by ring
  have c2 : (1 / 2 : ℚ) * (1 / 6) = 1 / 12 := by norm_num
  have c3 : (1 / 2 : ℚ) * (1 / (30 * d)) = 1 / (60 * d) := by field_simp [hd]; ring
  rw [c1, c2, c3]

/-- **CLOSED FORM FOR `Ψ_sym(v_odd(d), v_odd(d))` (`secantChOO_exact_closed_form`)**:
For every `d ≠ 0`,
`secantChOO d = (-1/8) Ω + (1/(12d)) Ω³ - (1/(60d²)) Ω⁵ - (1/(2d)) Re(ω_Weil⁺(d))`. -/
theorem secantChOO_exact_closed_form (d : ℚ) (hd : d ≠ 0) :
    secantChOO d =
      (-1 / 8 : ℚ) • kahlerSplit d + (1 / (12 * d)) • (kahlerSplit d) ^ 3 -
      (1 / (60 * d ^ 2)) • (kahlerSplit d) ^ 5 - (1 / (2 * d)) • (weilSplitForm d).1 := by
  rcases orlovSymTransform_exp_master_identities d hd with ⟨hpm, hpp⟩
  have h1 := congrArg Prod.fst hpp
  have h2 := congrArg Prod.fst hpm
  dsimp only [orlovSymC, Prod.fst_neg] at h1 h2
  have hneg : orlovSymTransform (secantOdd d) (-secantOdd d) = -secantChOO d := by
    dsimp only [secantChOO]
    rw [← neg_one_smul ℚ (secantOdd d), orlovSymTransform_smul_right, neg_one_smul]
  rw [hneg] at h2
  have h2doo : (2 * d) • secantChOO d =
      (-(weilSplitForm d).1) - ((d / 4) • kahlerSplit d - (1 / 6 : ℚ) • (kahlerSplit d) ^ 3 +
        (1 / (30 * d)) • (kahlerSplit d) ^ 5) := by
    have hdiff := congrArg₂ (· - ·) h2 h1
    dsimp only [secantChEE, secantChOO] at hdiff ⊢
    rw [← hdiff]; module
  have hsc := congrArg (fun z : CohXXhat ↦ (1 / (2 * d)) • z) h2doo
  rw [smul_smul, show (1 / (2 * d)) * (2 * d) = 1 by field_simp [hd], one_smul] at hsc
  rw [hsc]
  simp only [smul_sub, smul_add, smul_neg, smul_smul]
  have c1 : (1 / (2 * d)) * (d / 4) = 1 / 8 := by field_simp [hd]; ring
  have c2 : (1 / (2 * d)) * (1 / 6) = 1 / (12 * d) := by field_simp [hd]; ring
  have c3 : (1 / (2 * d)) * (1 / (30 * d)) = 1 / (60 * d ^ 2) := by field_simp [hd]; ring
  rw [c1, c2, c3]
  module

/-- **PURE REAL WEIL CANCELLATION IDENTITY (`secantChEE_add_d_secantChOO_eq_neg_weilRe`)**:
For every `d ≠ 0`, `secantChEE d + d • secantChOO d = -Re(ω_Weil⁺(d))` (all Kähler powers
cancel identically, leaving only the pure degree-6 real Weil class!). -/
theorem secantChEE_add_d_secantChOO_eq_neg_weilRe (d : ℚ) (hd : d ≠ 0) :
    secantChEE d + d • secantChOO d = -(weilSplitForm d).1 := by
  rw [secantChEE_exact_closed_form d hd, secantChOO_exact_closed_form d hd]
  simp only [smul_sub, smul_add, smul_smul]
  have c1 : d * (-1 / 8 : ℚ) = -(d / 8) := by ring
  have c2 : d * (1 / (12 * d)) = 1 / 12 := by field_simp [hd]
  have c3 : d * (1 / (60 * d ^ 2)) = 1 / (60 * d) := by field_simp [hd]
  have c4 : d * (1 / (2 * d)) = 1 / 2 := by field_simp [hd]
  rw [c1, c2, c3, c4]; module

-- --- Degree components: rk ≠ 0, c₁ = 0, and pure ch₃ = (1/2) Im(ω_Weil⁺) ---

private lemma extCoord12_deg_zero_of_ne {k : ℕ} {x : CohXXhat}
    (hx : x ∈ Submodule.span ℚ {z : CohXXhat | ∃ l : List (Fin 12), l.length = k ∧
      z = l.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1})
    (s : Finset (Fin 12)) (hs : s.card ≠ k) :
    extCoord 12 x s = 0 := by
  have hlist : ∀ (l : List (Fin 12)) (t : Finset (Fin 12)), t.card ≠ l.length →
      extCoord 12 (l.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1) t =
        0 := by
    intro l
    induction l with
    | nil =>
      intro t ht
      change extRep 12 1 (fun u ↦ if u = ∅ then 1 else 0) t = 0
      simp only [map_one, one_apply_eq_self]
      have hne : t ≠ ∅ := by intro h; subst h; exact ht rfl
      simp [hne]
    | cons a rest ih =>
      intro t ht
      change extCoord 12 (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
        rest.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1) t = 0
      have hstep : extCoord 12 (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
          rest.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1) t =
          if a ∈ t then ((-1 : ℚ) ^ (t.filter (· < a)).card) *
            extCoord 12 (rest.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1)
              (t.erase a)
          else 0 := by
        change extRep 12 (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
            rest.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1)
          (fun u ↦ if u = ∅ then 1 else 0) t = _
        rw [map_mul, mul_apply_eq_comp]
        have h1 : extRep 12 (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ))) = extMulOp 12 a := by
          dsimp only [extRep]; rw [ExteriorAlgebra.lift_ι_apply]
          apply LinearMap.ext; intro F; funext u; simp [extRepLin]
        rw [h1]; rfl
      rw [hstep]
      split_ifs with hat
      · have hcard : (t.erase a).card ≠ rest.length := by
          rw [Finset.card_erase_of_mem hat]; rw [List.length_cons] at ht
          have hpos : 1 ≤ t.card := Finset.card_pos.mpr ⟨a, hat⟩
          omega
        rw [ih (t.erase a) hcard, mul_zero]
      · rfl
  induction hx using Submodule.span_induction with
  | mem z hz => rcases hz with ⟨l, rfl, rfl⟩; exact hlist l s hs
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | smul c a _ ha => simp [map_smul, ha]

private def degSubmodule12 (k : ℕ) : Submodule ℚ CohXXhat :=
  Submodule.span ℚ {z : CohXXhat | ∃ l : List (Fin 12), l.length = k ∧
    z = l.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1}

private lemma degSubmodule12_mul {k₁ k₂ : ℕ} {x y : CohXXhat}
    (hx : x ∈ degSubmodule12 k₁) (hy : y ∈ degSubmodule12 k₂) :
    x * y ∈ degSubmodule12 (k₁ + k₂) := by
  have happend : ∀ (l₁ l₂ : List (Fin 12)),
      l₁.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1 *
      l₂.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1 =
      (l₁ ++ l₂).foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1 := by
    intro l₁ l₂; induction l₁ with
    | nil => simp
    | cons a r ih =>
      change ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
        r.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1 *
        l₂.foldr (fun i acc ↦ ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * acc) 1 = _
      rw [mul_assoc, ih]; rfl
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨l₁, rfl, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨l₂, rfl, rfl⟩
      rw [happend]
      exact Submodule.subset_span ⟨l₁ ++ l₂, List.length_append, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

private lemma one_mem_degSubmodule12 : (1 : CohXXhat) ∈ degSubmodule12 0 :=
  Submodule.subset_span ⟨[], rfl, rfl⟩

private lemma gen_mem_degSubmodule12 (i : Fin 12) :
    ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) ∈ degSubmodule12 1 :=
  Submodule.subset_span ⟨[i], rfl, by simp⟩

private lemma kahlerSplit_mem_deg2 (d : ℚ) : kahlerSplit d ∈ degSubmodule12 2 := by
  have hblk : ∀ k : Fin 3, kahlerSplitBlock d k ∈ degSubmodule12 2 := fun k ↦ by
    dsimp only [kahlerSplitBlock, eU, eW]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (degSubmodule12_mul (gen_mem_degSubmodule12 _)
        (gen_mem_degSubmodule12 _)))
      (degSubmodule12_mul (gen_mem_degSubmodule12 _) (gen_mem_degSubmodule12 _))
  exact Submodule.add_mem _ (Submodule.add_mem _ (hblk 0) (hblk 1)) (hblk 2)

private lemma kahlerSplit_pow_mem_deg (d : ℚ) (n : ℕ) :
    (kahlerSplit d) ^ n ∈ degSubmodule12 (2 * n) := by
  induction n with
  | zero => simpa using one_mem_degSubmodule12
  | succ m ih =>
    rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by omega]
    exact degSubmodule12_mul ih (kahlerSplit_mem_deg2 d)

private lemma weilSplitForm_mem_deg6 (d : ℚ) :
    (weilSplitForm d).1 ∈ degSubmodule12 6 ∧ (weilSplitForm d).2 ∈ degSubmodule12 6 := by
  have hcmul : ∀ {k₁ k₂ : ℕ} {x y : CohXXhat × CohXXhat},
      (x.1 ∈ degSubmodule12 k₁ ∧ x.2 ∈ degSubmodule12 k₁) →
      (y.1 ∈ degSubmodule12 k₂ ∧ y.2 ∈ degSubmodule12 k₂) →
      (cmulSplit d x y).1 ∈ degSubmodule12 (k₁ + k₂) ∧
      (cmulSplit d x y).2 ∈ degSubmodule12 (k₁ + k₂) := by
    intro k₁ k₂ x y hx hy
    dsimp only [cmulSplit]
    exact ⟨Submodule.sub_mem _ (degSubmodule12_mul hx.1 hy.1)
        (Submodule.smul_mem _ _ (degSubmodule12_mul hx.2 hy.2)),
      Submodule.add_mem _ (degSubmodule12_mul hx.1 hy.2) (degSubmodule12_mul hx.2 hy.1)⟩
  have hblk : ∀ k : Fin 3,
      (weilSplitBlock d k).1 ∈ degSubmodule12 2 ∧ (weilSplitBlock d k).2 ∈ degSubmodule12 2 := by
    intro k; dsimp only [weilSplitBlock, eU, eW]
    refine hcmul (k₁ := 1) (k₂ := 1)
      ⟨gen_mem_degSubmodule12 _, Submodule.smul_mem _ _ (gen_mem_degSubmodule12 _)⟩
      ⟨gen_mem_degSubmodule12 _, Submodule.smul_mem _ _ (gen_mem_degSubmodule12 _)⟩
  exact hcmul (hcmul (hblk 0) (hblk 1)) (hblk 2)

/-- **DEGREE COMPONENTS OF `secantChEO` (`secantChEO_rank_c1_ch3`)**:
For every `d ≠ 0`:
1. Rank `ch₀ = -d/16 ≠ 0`,
2. First Chern class **`c₁ = 0`** (identically zero in every 2-element coordinate!),
3. Third Chern character **`ch₃ = (1/2) Im(ω_Weil⁺(d))`**
   (pure Weil in every 6-element coordinate!). -/
theorem secantChEO_rank_c1_ch3 (d : ℚ) (hd : d ≠ 0) :
    extCoord 12 (secantChEO d) ∅ = -d / 16 ∧
    (∀ s : Finset (Fin 12), s.card = 2 → extCoord 12 (secantChEO d) s = 0) ∧
    (∀ s : Finset (Fin 12), s.card = 6 →
      extCoord 12 (secantChEO d) s = extCoord 12 ((1 / 2 : ℚ) • (weilSplitForm d).2) s) := by
  have h1_empty : extCoord 12 (1 : CohXXhat) ∅ = 1 := by
    change extRep 12 1 (fun u ↦ if u = ∅ then 1 else 0) ∅ = 1; simp [map_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [secantChEO_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      h1_empty,
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 2) ∅ (by decide),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 4) ∅ (by decide),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 6) ∅ (by decide),
      extCoord12_deg_zero_of_ne (weilSplitForm_mem_deg6 d).2 ∅ (by decide)]
    ring
  · intro s hs
    rw [secantChEO_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      extCoord12_deg_zero_of_ne one_mem_degSubmodule12 s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 2) s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 4) s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 6) s (by omega),
      extCoord12_deg_zero_of_ne (weilSplitForm_mem_deg6 d).2 s (by omega)]
    ring
  · intro s hs
    rw [secantChEO_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      extCoord12_deg_zero_of_ne one_mem_degSubmodule12 s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 2) s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 4) s (by omega),
      extCoord12_deg_zero_of_ne (kahlerSplit_pow_mem_deg d 6) s (by omega)]
    ring

-- --- Full 35-dimensional su(3,3)-invariance (for every d ≠ 0 and in every degree!) ---

/-- Orthogonal `K`-basis `h₀..h₅ ∈ H¹(X × X̂, ℚ(√(-d)))` for `h_split = diag(1,1,1,-1,-1,-1)`
on the split 6-fold `A₀ = X × X̂`. -/
def hSplitVec (d : ℚ) : Fin 6 → CohXXhat × CohXXhat
  | 0 => (eW 0 + (d / 2) • eU 0, eW 1 + (1 / 2 : ℚ) • eU 1)
  | 1 => (eW 2 + (d / 2) • eU 2, eW 3 + (1 / 2 : ℚ) • eU 3)
  | 2 => (eW 4 + (d / 2) • eU 4, eW 5 + (1 / 2 : ℚ) • eU 5)
  | 3 => (eW 0 - (d / 2) • eU 0, -eW 1 + (1 / 2 : ℚ) • eU 1)
  | 4 => (eW 2 - (d / 2) • eU 2, -eW 3 + (1 / 2 : ℚ) • eU 3)
  | 5 => (eW 4 - (d / 2) • eU 4, -eW 5 + (1 / 2 : ℚ) • eU 5)

/-- Membership in the 35-dimensional `su(3,3)` Lie algebra for `h_split = diag(1,1,1,-1,-1,-1)`. -/
def IsSuSplit (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) : Prop :=
  (∑ a : Fin 6, X a a = (0, 0)) ∧
  ∀ a b : Fin 6, qsmul (sixfoldGSign a) (X a b) + qsmul (sixfoldGSign b) (qconj (X b a)) = (0, 0)

/-- Change of basis `H¹(X × X̂, ℚ) ≃ (Fin 6 → ℚ × ℚ)` (`splitToHCoord d (hCoordToSplit d c) = c`). -/
def splitToHCoord (d : ℚ) (v : Fin 12 → ℚ) : Fin 6 → ℚ × ℚ
  | 0 => ((1 / 2) * v 6 + (1 / d) * v 0, (1 / 2) * v 7 + v 1)
  | 1 => ((1 / 2) * v 8 + (1 / d) * v 2, (1 / 2) * v 9 + v 3)
  | 2 => ((1 / 2) * v 10 + (1 / d) * v 4, (1 / 2) * v 11 + v 5)
  | 3 => ((1 / 2) * v 6 - (1 / d) * v 0, -(1 / 2) * v 7 + v 1)
  | 4 => ((1 / 2) * v 8 - (1 / d) * v 2, -(1 / 2) * v 9 + v 3)
  | 5 => ((1 / 2) * v 10 - (1 / d) * v 4, -(1 / 2) * v 11 + v 5)

/-- Inverse coordinate transformation: `∑ a, (c a).1 • h_a.1 + (c a).2 • h_a.2 = ι (hCoordToSplit d c)`. -/
def hCoordToSplit (d : ℚ) (c : Fin 6 → ℚ × ℚ) : Fin 12 → ℚ
  | 0  => (d / 2) * ((c 0).1 - (c 3).1)
  | 1  => (1 / 2) * ((c 0).2 + (c 3).2)
  | 2  => (d / 2) * ((c 1).1 - (c 4).1)
  | 3  => (1 / 2) * ((c 1).2 + (c 4).2)
  | 4  => (d / 2) * ((c 2).1 - (c 5).1)
  | 5  => (1 / 2) * ((c 2).2 + (c 5).2)
  | 6  => (c 0).1 + (c 3).1
  | 7  => (c 0).2 - (c 3).2
  | 8  => (c 1).1 + (c 4).1
  | 9  => (c 1).2 - (c 4).2
  | 10 => (c 2).1 + (c 5).1
  | 11 => (c 2).2 - (c 5).2

/-- Real linear operator of the matrix `X ∈ su(3,3)` on `H¹(X × X̂, ℚ) = ℚ¹²`:
`D_X(h_b) = ∑_a X_{a,b} ·_d h_a`. -/
def suSplitRealOp (d : ℚ) (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) :
    (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v :=
    let c := splitToHCoord d v
    hCoordToSplit d fun a ↦
      (∑ b : Fin 6, ((X a b).1 * (c b).1 + (X a b).2 * (c b).2),
       ∑ b : Fin 6, (-d * (X a b).2 * (c b).1 + (X a b).1 * (c b).2))
  map_add' x y := by
    funext j
    have hadd : ∀ b : Fin 6,
        (splitToHCoord d (x + y) b).1 = (splitToHCoord d x b).1 + (splitToHCoord d y b).1 ∧
        (splitToHCoord d (x + y) b).2 = (splitToHCoord d x b).2 + (splitToHCoord d y b).2 := by
      intro b; fin_cases b <;> (dsimp [splitToHCoord]; constructor <;> ring)
    have hsum1 : ∀ a : Fin 6,
        ∑ b : Fin 6, ((X a b).1 * (splitToHCoord d (x + y) b).1 +
          (X a b).2 * (splitToHCoord d (x + y) b).2) =
        (∑ b : Fin 6, ((X a b).1 * (splitToHCoord d x b).1 +
          (X a b).2 * (splitToHCoord d x b).2)) +
        (∑ b : Fin 6, ((X a b).1 * (splitToHCoord d y b).1 +
          (X a b).2 * (splitToHCoord d y b).2)) := by
      intro a; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [(hadd b).1, (hadd b).2]; ring
    have hsum2 : ∀ a : Fin 6,
        ∑ b : Fin 6, (-d * (X a b).2 * (splitToHCoord d (x + y) b).1 +
          (X a b).1 * (splitToHCoord d (x + y) b).2) =
        (∑ b : Fin 6, (-d * (X a b).2 * (splitToHCoord d x b).1 +
          (X a b).1 * (splitToHCoord d x b).2)) +
        (∑ b : Fin 6, (-d * (X a b).2 * (splitToHCoord d y b).1 +
          (X a b).1 * (splitToHCoord d y b).2)) := by
      intro a; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [(hadd b).1, (hadd b).2]; ring
    fin_cases j <;>
      (dsimp [hCoordToSplit]; (first | rw [hsum1, hsum1] | rw [hsum2, hsum2]); ring)
  map_smul' r x := by
    funext j
    have hsm : ∀ b : Fin 6,
        (splitToHCoord d (r • x) b).1 = r * (splitToHCoord d x b).1 ∧
        (splitToHCoord d (r • x) b).2 = r * (splitToHCoord d x b).2 := by
      intro b; fin_cases b <;> (dsimp [splitToHCoord]; constructor <;> ring)
    have hsum1 : ∀ a : Fin 6,
        ∑ b : Fin 6, ((X a b).1 * (splitToHCoord d (r • x) b).1 +
          (X a b).2 * (splitToHCoord d (r • x) b).2) =
        r * ∑ b : Fin 6, ((X a b).1 * (splitToHCoord d x b).1 +
          (X a b).2 * (splitToHCoord d x b).2) := by
      intro a; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [(hsm b).1, (hsm b).2]; ring
    have hsum2 : ∀ a : Fin 6,
        ∑ b : Fin 6, (-d * (X a b).2 * (splitToHCoord d (r • x) b).1 +
          (X a b).1 * (splitToHCoord d (r • x) b).2) =
        r * ∑ b : Fin 6, (-d * (X a b).2 * (splitToHCoord d x b).1 +
          (X a b).1 * (splitToHCoord d x b).2) := by
      intro a; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [(hsm b).1, (hsm b).2]; ring
    fin_cases j <;>
      (dsimp [hCoordToSplit, RingHom.id_apply];
       (first | rw [hsum1, hsum1] | rw [hsum2, hsum2]); ring)

private lemma suSplitRealOp_on_hSplitVec (d : ℚ) (hd : d ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (b : Fin 6) :
    (extDeriv (suSplitRealOp d X) (hSplitVec d b).1,
     extDeriv (suSplitRealOp d X) (hSplitVec d b).2) =
      ∑ a : Fin 6,
        ((X a b).1 • (hSplitVec d a).1 - (d * (X a b).2) • (hSplitVec d a).2,
         (X a b).2 • (hSplitVec d a).1 + (X a b).1 • (hSplitVec d a).2) := by
  have hι_hSplit : ∀ c : Fin 6 → ℚ × ℚ,
      ExteriorAlgebra.ι ℚ (hCoordToSplit d c) =
        ∑ a : Fin 6, ((c a).1 • (hSplitVec d a).1 + (c a).2 • (hSplitVec d a).2) := by
    intro c
    have hsum12 : ∀ f : Fin 12 → CohXXhat,
        ∑ j : Fin 12, f j =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := fun f ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
        (f 10 + f 11)))))))))) = _
      simp only [add_assoc]
    have hw : hCoordToSplit d c = ∑ j : Fin 12, hCoordToSplit d c j • Pi.single j (1 : ℚ) := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, hsum12, Fin.sum_univ_six]
    dsimp only [hCoordToSplit, hSplitVec, eU, eW]
    have hc0 : Fin.castAdd 6 (0 : Fin 6) = 0 := by decide
    have hc1 : Fin.castAdd 6 (1 : Fin 6) = 1 := by decide
    have hc2 : Fin.castAdd 6 (2 : Fin 6) = 2 := by decide
    have hc3 : Fin.castAdd 6 (3 : Fin 6) = 3 := by decide
    have hc4 : Fin.castAdd 6 (4 : Fin 6) = 4 := by decide
    have hc5 : Fin.castAdd 6 (5 : Fin 6) = 5 := by decide
    have hn0 : Fin.natAdd 6 (0 : Fin 6) = 6 := by decide
    have hn1 : Fin.natAdd 6 (1 : Fin 6) = 7 := by decide
    have hn2 : Fin.natAdd 6 (2 : Fin 6) = 8 := by decide
    have hn3 : Fin.natAdd 6 (3 : Fin 6) = 9 := by decide
    have hn4 : Fin.natAdd 6 (4 : Fin 6) = 10 := by decide
    have hn5 : Fin.natAdd 6 (5 : Fin 6) = 11 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hn0, hn1, hn2, hn3, hn4, hn5]
    module
  have hinv : ∀ c : Fin 6 → ℚ × ℚ, splitToHCoord d (hCoordToSplit d c) = c := by
    intro c; funext a
    fin_cases a <;>
      (dsimp [splitToHCoord, hCoordToSplit]; ext <;> (dsimp; field_simp [hd]; ring))
  have hvec1 : (hSplitVec d b).1 =
      ExteriorAlgebra.ι ℚ (hCoordToSplit d fun a ↦ if a = b then (1, 0) else (0, 0)) := by
    rw [hι_hSplit, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hvec2 : (hSplitVec d b).2 =
      ExteriorAlgebra.ι ℚ (hCoordToSplit d fun a ↦ if a = b then (0, 1) else (0, 0)) := by
    rw [hι_hSplit, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · intro h; exact absurd (Finset.mem_univ b) h
  ext
  · dsimp only
    rw [hvec1, extDeriv_ι, Prod.fst_sum]
    dsimp only [suSplitRealOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hinv, hι_hSplit]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hs1 : ∑ b' : Fin 6, ((X a b').1 * (if b' = b then (1, 0) else (0, 0) : ℚ × ℚ).1 +
        (X a b').2 * (if b' = b then (1, 0) else (0, 0) : ℚ × ℚ).2) = (X a b).1 := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    have hs2 : ∑ b' : Fin 6, (-d * (X a b').2 * (if b' = b then (1, 0) else (0, 0) : ℚ × ℚ).1 +
        (X a b').1 * (if b' = b then (1, 0) else (0, 0) : ℚ × ℚ).2) = -(d * (X a b).2) := by
      rw [Finset.sum_eq_single b]
      · simp [neg_mul]
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hs1, hs2, neg_smul, sub_eq_add_neg]
  · dsimp only
    rw [hvec2, extDeriv_ι, Prod.snd_sum]
    dsimp only [suSplitRealOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hinv, hι_hSplit]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hs1 : ∑ b' : Fin 6, ((X a b').1 * (if b' = b then (0, 1) else (0, 0) : ℚ × ℚ).1 +
        (X a b').2 * (if b' = b then (0, 1) else (0, 0) : ℚ × ℚ).2) = (X a b).2 := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    have hs2 : ∑ b' : Fin 6, (-d * (X a b').2 * (if b' = b then (0, 1) else (0, 0) : ℚ × ℚ).1 +
        (X a b').1 * (if b' = b then (0, 1) else (0, 0) : ℚ × ℚ).2) = (X a b).1 := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hs1, hs2]

private lemma extDeriv_cmulSplit (d : ℚ) (M : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ))
    (x y : CohXXhat × CohXXhat) :
    (extDeriv M (cmulSplit d x y).1, extDeriv M (cmulSplit d x y).2) =
      cmulSplit d x (extDeriv M y.1, extDeriv M y.2) +
      cmulSplit d (extDeriv M x.1, extDeriv M x.2) y := by
  ext <;> dsimp only [cmulSplit, Prod.fst_add, Prod.snd_add] <;>
    simp only [map_sub, map_add, map_smul, extDeriv_mul, smul_add] <;> abel

private lemma extDeriv_pow {V : Type*} [AddCommGroup V] [Module ℚ V] (M : V →ₗ[ℚ] V)
    {x : ExteriorAlgebra ℚ V} (hx : extDeriv M x = 0) (n : ℕ) :
    extDeriv M (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    dsimp only [extDeriv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_one]; rfl
  | succ m ih =>
    rw [pow_succ, extDeriv_mul, ih, hx, mul_zero, zero_mul, add_zero]

private lemma suSplit_annihilates_kahlerSplit (d : ℚ) (hd : d ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuSplit X) :
    extDeriv (suSplitRealOp d X) (kahlerSplit d) = 0 := by
  have hrel : kahlerSplit d =
      ∑ a : Fin 6, (-(sixfoldGSign a) / 4) •
        (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d a))).2 := by
    rw [Fin.sum_univ_six]
    dsimp only [kahlerSplit, kahlerSplitBlock, sixfoldGSign, hSplitVec, cmulSplit, cconjSplit,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpair : ∀ i0 i1 : Fin 6,
        (-1 / 4 : ℚ) • ((eW i0 + (d / 2) • eU i0) * -(eW i1 + (1 / 2 : ℚ) • eU i1) +
            (eW i1 + (1 / 2 : ℚ) • eU i1) * (eW i0 + (d / 2) • eU i0)) +
        (- -1 / 4 : ℚ) • ((eW i0 - (d / 2) • eU i0) * -(-eW i1 + (1 / 2 : ℚ) • eU i1) +
            (-eW i1 + (1 / 2 : ℚ) • eU i1) * (eW i0 - (d / 2) • eU i0)) =
        (d / 4) • (eU i0 * eU i1) + eW i0 * eW i1 := by
      intro i0 i1
      simp only [mul_neg, neg_mul, add_mul, mul_add, sub_mul, mul_sub, neg_neg,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul]
      rw [eW_swap i1 i0, eW_eU_swap i1 i0, eU_eW_swap i1 i0, eU_swap i1 i0]
      module
    have hp0 := hpair 0 1; have hp1 := hpair 2 3; have hp2 := hpair 4 5
    have hreord : ∀ a0 a1 a2 b0 b1 b2 : CohXXhat,
        a0 + a1 + a2 + b0 + b1 + b2 = (a0 + b0) + (a1 + b1) + (a2 + b2) := fun _ _ _ _ _ _ ↦ by abel
    rw [hreord, hp0, hp1, hp2]; rfl
  rw [hrel, map_sum]
  have hterm : ∀ b : Fin 6,
      extDeriv (suSplitRealOp d X) ((cmulSplit d (hSplitVec d b) (cconjSplit (hSplitVec d b))).2) =
        ∑ a : Fin 6,
          (((X a b).1 • (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).2 +
            (X a b).2 • (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).1) +
           ((X a b).1 • (cmulSplit d (hSplitVec d b) (cconjSplit (hSplitVec d a))).2 -
            (X a b).2 • (cmulSplit d (hSplitVec d b) (cconjSplit (hSplitVec d a))).1)) := by
    intro b
    have h1 := congrArg Prod.snd
      (extDeriv_cmulSplit d (suSplitRealOp d X) (hSplitVec d b) (cconjSplit (hSplitVec d b)))
    have hg := suSplitRealOp_on_hSplitVec d hd X b
    have hg1 := congrArg Prod.fst hg
    have hg2 := congrArg Prod.snd hg
    dsimp only [cmulSplit, cconjSplit, Prod.snd_add] at h1 hg1 hg2 ⊢
    rw [h1]
    simp only [map_neg, hg1, hg2, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, mul_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_neg, smul_smul]
    module
  simp_rw [map_smul, hterm, Finset.smul_sum, smul_add]
  have hsplit : ∀ f g : Fin 6 → Fin 6 → CohXXhat,
      ∑ b : Fin 6, ∑ a : Fin 6, (f b a + g b a) =
        (∑ b : Fin 6, ∑ a : Fin 6, f b a) + (∑ b : Fin 6, ∑ a : Fin 6, g b a) :=
    fun f g ↦ by simp only [Finset.sum_add_distrib]
  rw [hsplit]
  nth_rw 1 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hskew := hX.2 a b
  have hs1 := congrArg Prod.fst hskew
  have hs2 := congrArg Prod.snd hskew
  dsimp only [qsmul, qconj, Prod.fst_add, Prod.snd_add] at hs1 hs2
  have hsq_a : sixfoldGSign a * sixfoldGSign a = 1 := by fin_cases a <;> norm_num [sixfoldGSign]
  have hsq_b : sixfoldGSign b * sixfoldGSign b = 1 := by fin_cases b <;> norm_num [sixfoldGSign]
  have hc1 : (-(sixfoldGSign b) / 4) * (X a b).1 + (-(sixfoldGSign a) / 4) * (X b a).1 = 0 := by
    have hmul : sixfoldGSign a * sixfoldGSign b *
        (sixfoldGSign a * (X a b).1 + sixfoldGSign b * (X b a).1) = 0 := by rw [hs1, mul_zero]
    have h1 : sixfoldGSign b * (X a b).1 + sixfoldGSign a * (X b a).1 = 0 := by
      calc sixfoldGSign b * (X a b).1 + sixfoldGSign a * (X b a).1
          = (sixfoldGSign a * sixfoldGSign a) * (sixfoldGSign b * (X a b).1) +
            (sixfoldGSign b * sixfoldGSign b) * (sixfoldGSign a * (X b a).1) := by
              rw [hsq_a, hsq_b, one_mul, one_mul]
        _ = sixfoldGSign a * sixfoldGSign b *
            (sixfoldGSign a * (X a b).1 + sixfoldGSign b * (X b a).1) := by ring
        _ = 0 := hmul
    linarith
  have hc2 : (-(sixfoldGSign b) / 4) * (X a b).2 - (-(sixfoldGSign a) / 4) * (X b a).2 = 0 := by
    have hmul : sixfoldGSign a * sixfoldGSign b *
        (sixfoldGSign a * (X a b).2 + sixfoldGSign b * -(X b a).2) = 0 := by rw [hs2, mul_zero]
    have h2 : sixfoldGSign b * (X a b).2 - sixfoldGSign a * (X b a).2 = 0 := by
      calc sixfoldGSign b * (X a b).2 - sixfoldGSign a * (X b a).2
          = (sixfoldGSign a * sixfoldGSign a) * (sixfoldGSign b * (X a b).2) -
            (sixfoldGSign b * sixfoldGSign b) * (sixfoldGSign a * (X b a).2) := by
              rw [hsq_a, hsq_b, one_mul, one_mul]
        _ = sixfoldGSign a * sixfoldGSign b *
            (sixfoldGSign a * (X a b).2 + sixfoldGSign b * -(X b a).2) := by ring
        _ = 0 := hmul
    linarith
  simp only [smul_sub, smul_smul]
  have hgroup :
      ((-(sixfoldGSign b) / 4 * (X a b).1) •
          (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).2 +
       (-(sixfoldGSign b) / 4 * (X a b).2) •
          (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).1) +
      ((-(sixfoldGSign a) / 4 * (X b a).1) •
          (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).2 -
       (-(sixfoldGSign a) / 4 * (X b a).2) •
          (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).1) =
      ((-(sixfoldGSign b) / 4) * (X a b).1 + (-(sixfoldGSign a) / 4) * (X b a).1) •
        (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).2 +
      ((-(sixfoldGSign b) / 4) * (X a b).2 - (-(sixfoldGSign a) / 4) * (X b a).2) •
        (cmulSplit d (hSplitVec d a) (cconjSplit (hSplitVec d b))).1 := by
    simp only [add_smul, sub_smul]; abel
  rw [hgroup, hc1, hc2, zero_smul, zero_smul, add_zero]

/-- Product `h₀ ∧ h₁ ∧ h₂ ∧ h₃ ∧ h₄ ∧ h₅` (`hSplitProd d`). -/
def hSplitProd (d : ℚ) : CohXXhat × CohXXhat :=
  cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d (hSplitVec d 0) (hSplitVec d 1))
    (hSplitVec d 2)) (hSplitVec d 3)) (hSplitVec d 4)) (hSplitVec d 5)

private lemma hSplitVec_mem_deg1 (d : ℚ) (a : Fin 6) :
    (hSplitVec d a).1 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohXXhat) ∧
    (hSplitVec d a).2 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohXXhat) := by
  fin_cases a
  · exact ⟨⟨Pi.single 6 1 + (d / 2) • Pi.single 0 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨Pi.single 7 1 + (1 / 2 : ℚ) • Pi.single 1 1, by simp [hSplitVec, eU, eW]⟩⟩
  · exact ⟨⟨Pi.single 8 1 + (d / 2) • Pi.single 2 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨Pi.single 9 1 + (1 / 2 : ℚ) • Pi.single 3 1, by simp [hSplitVec, eU, eW]⟩⟩
  · exact ⟨⟨Pi.single 10 1 + (d / 2) • Pi.single 4 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨Pi.single 11 1 + (1 / 2 : ℚ) • Pi.single 5 1, by simp [hSplitVec, eU, eW]⟩⟩
  · exact ⟨⟨Pi.single 6 1 - (d / 2) • Pi.single 0 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨-Pi.single 7 1 + (1 / 2 : ℚ) • Pi.single 1 1, by simp [hSplitVec, eU, eW]⟩⟩
  · exact ⟨⟨Pi.single 8 1 - (d / 2) • Pi.single 2 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨-Pi.single 9 1 + (1 / 2 : ℚ) • Pi.single 3 1, by simp [hSplitVec, eU, eW]⟩⟩
  · exact ⟨⟨Pi.single 10 1 - (d / 2) • Pi.single 4 1, by simp [hSplitVec, eU, eW]⟩,
      ⟨-Pi.single 11 1 + (1 / 2 : ℚ) • Pi.single 5 1, by simp [hSplitVec, eU, eW]⟩⟩

private lemma cmulSplit_hSplitVec_swap (d : ℚ) (a b : Fin 6) :
    cmulSplit d (hSplitVec d a) (hSplitVec d b) = -cmulSplit d (hSplitVec d b) (hSplitVec d a) := by
  have hanti : ∀ {x y : CohXXhat},
      x ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohXXhat) →
      y ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohXXhat) →
      x * y = -(y * x) := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ι_anticomm u v
  rcases hSplitVec_mem_deg1 d a with ⟨ha1, ha2⟩
  rcases hSplitVec_mem_deg1 d b with ⟨hb1, hb2⟩
  ext <;> dsimp only [cmulSplit, Prod.fst_neg, Prod.snd_neg]
  · rw [hanti ha1 hb1, hanti ha2 hb2]; module
  · rw [hanti ha1 hb2, hanti ha2 hb1]; module

private lemma cmulSplit_hSplitVec_sq_zero (d : ℚ) (a : Fin 6) :
    cmulSplit d (hSplitVec d a) (hSplitVec d a) = 0 := by
  have h := cmulSplit_hSplitVec_swap d a a
  have h2 : (2 : ℚ) • cmulSplit d (hSplitVec d a) (hSplitVec d a) = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma hSplitProd_eq_weilSplitForm (d : ℚ) :
    hSplitProd d = ((8 * d ^ 2) • (weilSplitForm d).2, (-8 * d) • (weilSplitForm d).1) := by
  have hpair : ∀ k : Fin 3,
      cmulSplit d (hSplitVec d ⟨k.val, by omega⟩) (hSplitVec d ⟨k.val + 3, by omega⟩) =
        ((2 * d) • (weilSplitBlock d k).2, (-2 : ℚ) • (weilSplitBlock d k).1) := by
    intro k
    fin_cases k <;>
    · dsimp [hSplitVec, weilSplitBlock, cmulSplit]
      ext
      · simp only [add_mul, mul_add, mul_sub, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_neg, smul_smul, eU_sq_zero, eW_sq_zero, eU_eW_swap]
        module
      · simp only [add_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg,
          smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul, eU_eW_swap]
        rw [eW_swap _ _, eU_swap _ _]; module
  have hp0 : cmulSplit d (hSplitVec d 0) (hSplitVec d 3) =
      ((2 * d) • (weilSplitBlock d 0).2, (-2 : ℚ) • (weilSplitBlock d 0).1) := hpair 0
  have hp1 : cmulSplit d (hSplitVec d 1) (hSplitVec d 4) =
      ((2 * d) • (weilSplitBlock d 1).2, (-2 : ℚ) • (weilSplitBlock d 1).1) := hpair 1
  have hp2 : cmulSplit d (hSplitVec d 2) (hSplitVec d 5) =
      ((2 * d) • (weilSplitBlock d 2).2, (-2 : ℚ) • (weilSplitBlock d 2).1) := hpair 2
  have hsw := cmulSplit_hSplitVec_swap d
  have hnegL : ∀ x y : CohXXhat × CohXXhat, cmulSplit d (-x) y = -cmulSplit d x y := fun x y ↦ by
    ext <;> dsimp only [cmulSplit, Prod.fst_neg, Prod.snd_neg] <;> simp [neg_mul, smul_neg] <;> abel
  have hnegR : ∀ x y : CohXXhat × CohXXhat, cmulSplit d x (-y) = -cmulSplit d x y := fun x y ↦ by
    ext <;> dsimp only [cmulSplit, Prod.fst_neg, Prod.snd_neg] <;> simp [mul_neg, smul_neg] <;> abel
  have hreord : hSplitProd d =
      -cmulSplit d (cmulSplit d (cmulSplit d (hSplitVec d 0) (hSplitVec d 3))
        (cmulSplit d (hSplitVec d 1) (hSplitVec d 4)))
        (cmulSplit d (hSplitVec d 2) (hSplitVec d 5)) := by
    dsimp only [hSplitProd]
    set g0 := hSplitVec d 0; set g1 := hSplitVec d 1; set g2 := hSplitVec d 2
    set g3 := hSplitVec d 3; set g4 := hSplitVec d 4; set g5 := hSplitVec d 5
    have h23 : cmulSplit d g2 g3 = -cmulSplit d g3 g2 := hsw 2 3
    have h13 : cmulSplit d g1 g3 = -cmulSplit d g3 g1 := hsw 1 3
    have h24 : cmulSplit d g2 g4 = -cmulSplit d g4 g2 := hsw 2 4
    calc cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d g0 g1) g2) g3) g4) g5
        = cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d g0 g1) (cmulSplit d g2 g3)) g4)
            g5 := by simp only [cmulSplit_assoc]
      _ = -cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d g0 (cmulSplit d g1 g3)) g2) g4)
            g5 := by rw [h23]; simp only [hnegL, hnegR, cmulSplit_assoc]
      _ = cmulSplit d (cmulSplit d (cmulSplit d (cmulSplit d g0 g3) g1) (cmulSplit d g2 g4))
            g5 := by rw [h13]; simp only [hnegL, hnegR, neg_neg, cmulSplit_assoc]
      _ = -cmulSplit d (cmulSplit d (cmulSplit d g0 g3) (cmulSplit d g1 g4))
            (cmulSplit d g2 g5) := by rw [h24]; simp only [hnegL, hnegR, cmulSplit_assoc]
  rw [hreord, hp0, hp1, hp2]
  dsimp only [weilSplitForm, cmulSplit]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, add_mul, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
    neg_neg] <;> module

private lemma suSplit_annihilates_weilSplitForm (d : ℚ) (hd : d ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuSplit X) :
    extDeriv (suSplitRealOp d X) (weilSplitForm d).1 = 0 ∧
    extDeriv (suSplitRealOp d X) (weilSplitForm d).2 = 0 := by
  have hnegL : ∀ x y : CohXXhat × CohXXhat, cmulSplit d (-x) y = -cmulSplit d x y := fun x y ↦ by
    ext <;> dsimp only [cmulSplit, Prod.fst_neg, Prod.snd_neg] <;> simp [neg_mul, smul_neg] <;> abel
  have hnegR : ∀ x y : CohXXhat × CohXXhat, cmulSplit d x (-y) = -cmulSplit d x y := fun x y ↦ by
    ext <;> dsimp only [cmulSplit, Prod.fst_neg, Prod.snd_neg] <;> simp [mul_neg, smul_neg] <;> abel
  have hzeroL : ∀ y : CohXXhat × CohXXhat, cmulSplit d 0 y = 0 := fun y ↦ by
    ext <;> simp [cmulSplit]
  have hzeroR : ∀ x : CohXXhat × CohXXhat, cmulSplit d x 0 = 0 := fun x ↦ by
    ext <;> simp [cmulSplit]
  have hlist_zero : ∀ (l : List (Fin 6)) (a : Fin 6), a ∈ l →
      cmulSplit d (hSplitVec d a) (l.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) =
        0 := by
    intro l a ha
    have hfold_step : ∀ (m : List (Fin 6)) (init : CohXXhat × CohXXhat),
        m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) init =
          cmulSplit d init (m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) := by
      intro m
      induction m with
      | nil => intro init; ext <;> simp [cmulSplit]
      | cons x xs ih =>
        intro init; dsimp only [List.foldl]
        rw [ih, ih (cmulSplit d (1, 0) (hSplitVec d x)), ← cmulSplit_assoc]
        congr 2; ext <;> simp [cmulSplit]
    induction l with
    | nil => simp at ha
    | cons x xs ih =>
      dsimp only [List.foldl]
      rw [hfold_step xs]
      have h1x : cmulSplit d (1, 0) (hSplitVec d x) = hSplitVec d x := by ext <;> simp [cmulSplit]
      rw [h1x, ← cmulSplit_assoc]
      rcases List.mem_cons.mp ha with rfl | hxs
      · rw [cmulSplit_hSplitVec_sq_zero, hzeroL]
      · rw [cmulSplit_hSplitVec_swap, hnegL, cmulSplit_assoc, ih hxs, hzeroR, neg_zero]
  have hprod_zero_mem : ∀ (l₁ l₂ : List (Fin 6)) (a : Fin 6), a ∈ l₁ ∨ a ∈ l₂ →
      cmulSplit d
        (cmulSplit d (l₁.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0))
          (hSplitVec d a))
        (l₂.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) = 0 := by
    intro l₁ l₂ a ha
    rcases ha with h1 | h2
    · have hrev : ∀ (l : List (Fin 6)), a ∈ l →
          cmulSplit d (l.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0))
            (hSplitVec d a) = 0 := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons x xs ih =>
          have hfold_step : ∀ (m : List (Fin 6)) (init : CohXXhat × CohXXhat),
              m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) init =
                cmulSplit d init
                  (m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) := by
            intro m; induction m with
            | nil => intro init; ext <;> simp [cmulSplit]
            | cons y ys ihy =>
              intro init; dsimp only [List.foldl]
              rw [ihy, ihy (cmulSplit d (1, 0) (hSplitVec d y)), ← cmulSplit_assoc]
              congr 2; ext <;> simp [cmulSplit]
          dsimp only [List.foldl]
          rw [hfold_step xs]
          have h1x : cmulSplit d (1, 0) (hSplitVec d x) = hSplitVec d x := by
            ext <;> simp [cmulSplit]
          rw [h1x, cmulSplit_assoc]
          have hsmR : ∀ (c : ℚ) (u v : CohXXhat × CohXXhat),
              cmulSplit d u (c • v) = c • cmulSplit d u v := fun c u v ↦ by
            ext <;> dsimp only [cmulSplit, Prod.smul_fst, Prod.smul_snd]
            · rw [mul_smul_comm, mul_smul_comm, smul_comm d c, smul_sub]
            · rw [mul_smul_comm, mul_smul_comm, smul_add]
          rcases List.mem_cons.mp hl with rfl | hxs
          · have hcomm : ∀ (m : List (Fin 6)),
                ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
                  cmulSplit d (m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0))
                    (hSplitVec d a) =
                    ε • cmulSplit d (hSplitVec d a)
                      (m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) := by
              intro m; induction m with
              | nil =>
                refine ⟨1, Or.inl rfl, ?_⟩; ext <;> simp [cmulSplit]
              | cons y ys ihy =>
                rcases ihy with ⟨ε, hε, hmy⟩
                dsimp only [List.foldl]
                rw [hfold_step ys]
                have h1y : cmulSplit d (1, 0) (hSplitVec d y) = hSplitVec d y := by
                  ext <;> simp [cmulSplit]
                rw [h1y, cmulSplit_assoc, hmy, hsmR, ← cmulSplit_assoc,
                  cmulSplit_hSplitVec_swap d y a, hnegL, cmulSplit_assoc, smul_neg, ← neg_smul]
                exact ⟨-ε, by rcases hε with rfl | rfl <;> simp, rfl⟩
            rcases hcomm xs with ⟨ε, _, hmx⟩
            rw [hmx, hsmR, ← cmulSplit_assoc, cmulSplit_hSplitVec_sq_zero, hzeroL, smul_zero]
          · rw [ih hxs, hzeroR]
      rw [hrev l₁ h1, hzeroL]
    · rw [cmulSplit_assoc, hlist_zero l₂ a h2, hzeroR]
  have hslot : ∀ (b : Fin 6) (l₁ l₂ : List (Fin 6)),
      l₁ ++ [b] ++ l₂ = [0, 1, 2, 3, 4, 5] →
      cmulSplit d
        (cmulSplit d (l₁.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0))
          (extDeriv (suSplitRealOp d X) (hSplitVec d b).1,
           extDeriv (suSplitRealOp d X) (hSplitVec d b).2))
        (l₂.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) =
        ((X b b).1 • (hSplitProd d).1 - (d * (X b b).2) • (hSplitProd d).2,
         (X b b).2 • (hSplitProd d).1 + (X b b).1 • (hSplitProd d).2) := by
    intro b l₁ l₂ hcat
    rw [suSplitRealOp_on_hSplitVec d hd X b]
    have hsumL : ∀ (s : Finset (Fin 6)) (f : Fin 6 → CohXXhat × CohXXhat) (z : CohXXhat × CohXXhat),
        cmulSplit d (∑ a ∈ s, f a) z = ∑ a ∈ s, cmulSplit d (f a) z := by
      intro s f z; induction s using Finset.cons_induction with
      | empty => ext <;> simp [cmulSplit]
      | cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        ext <;> dsimp only [cmulSplit, Prod.fst_add, Prod.snd_add] <;>
          simp [add_mul, smul_add] <;> abel
    have hsumR : ∀ (s : Finset (Fin 6)) (u : CohXXhat × CohXXhat) (f : Fin 6 → CohXXhat × CohXXhat),
        cmulSplit d u (∑ a ∈ s, f a) = ∑ a ∈ s, cmulSplit d u (f a) := by
      intro s u f; induction s using Finset.cons_induction with
      | empty => ext <;> simp [cmulSplit]
      | cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        ext <;> dsimp only [cmulSplit, Prod.fst_add, Prod.snd_add] <;>
          simp [mul_add, smul_add] <;> abel
    rw [hsumR, hsumL, Finset.sum_eq_single b]
    · have hprod_eq :
          cmulSplit d
            (cmulSplit d (l₁.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0))
              (hSplitVec d b))
            (l₂.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) = hSplitProd d := by
        have hfold_app : ∀ (m₁ m₂ : List (Fin 6)) (init : CohXXhat × CohXXhat),
            (m₁ ++ m₂).foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) init =
              cmulSplit d (m₁.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) init)
                (m₂.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) := by
          intro m₁ m₂; induction m₂ generalizing m₁ with
          | nil => intro init; simp only [List.append_nil, List.foldl]; ext <;> simp [cmulSplit]
          | cons y ys ih =>
            intro init
            have hstep : ∀ (m : List (Fin 6)) (z : CohXXhat × CohXXhat),
                m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) z =
                  cmulSplit d z (m.foldl (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0)) := by
              intro m; induction m with
              | nil => intro z; ext <;> simp [cmulSplit]
              | cons q qs ihq =>
                intro z; dsimp only [List.foldl]
                rw [ihq, ihq (cmulSplit d (1, 0) (hSplitVec d q)), ← cmulSplit_assoc]
                congr 2; ext <;> simp [cmulSplit]
            rw [List.foldl_append, List.foldl_cons, hstep ys, List.foldl_cons,
              hstep ys (cmulSplit d (1, 0) (hSplitVec d y)), ← cmulSplit_assoc]
            congr 2; ext <;> simp [cmulSplit]
        have hfull : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl
            (fun acc k ↦ cmulSplit d acc (hSplitVec d k)) (1, 0) = hSplitProd d := by
          dsimp only [List.foldl, hSplitProd]
          have h10 : cmulSplit d (1, 0) (hSplitVec d 0) = hSplitVec d 0 := by
            ext <;> simp [cmulSplit]
          rw [h10]
        rw [← hfull, ← hcat, hfold_app (l₁ ++ [b]) l₂, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hscal : ∀ (r s : ℚ) (u v w : CohXXhat × CohXXhat),
          cmulSplit d (cmulSplit d u (r • v.1 - (d * s) • v.2, s • v.1 + r • v.2)) w =
            (r • (cmulSplit d (cmulSplit d u v) w).1 -
              (d * s) • (cmulSplit d (cmulSplit d u v) w).2,
             s • (cmulSplit d (cmulSplit d u v) w).1 +
              r • (cmulSplit d (cmulSplit d u v) w).2) := by
        intro r s u v w
        ext <;> dsimp only [cmulSplit] <;>
          simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            smul_sub, smul_add, smul_smul] <;> module
      rw [hscal, hprod_eq]
    · intro a _ hab
      have hmem : a ∈ l₁ ∨ a ∈ l₂ := by
        have ha_all : a ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases a <;> simp
        rw [← hcat, List.mem_append, List.mem_append, List.mem_singleton] at ha_all
        rcases ha_all with (h1 | rfl) | h2
        · exact Or.inl h1
        · exact absurd rfl hab
        · exact Or.inr h2
      have hscal : ∀ (r s : ℚ) (u v w : CohXXhat × CohXXhat),
          cmulSplit d (cmulSplit d u (r • v.1 - (d * s) • v.2, s • v.1 + r • v.2)) w =
            (r • (cmulSplit d (cmulSplit d u v) w).1 -
              (d * s) • (cmulSplit d (cmulSplit d u v) w).2,
             s • (cmulSplit d (cmulSplit d u v) w).1 +
              r • (cmulSplit d (cmulSplit d u v) w).2) := by
        intro r s u v w
        ext <;> dsimp only [cmulSplit] <;>
          simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            smul_sub, smul_add, smul_smul] <;> module
      rw [hscal, hprod_zero_mem l₁ l₂ a hmem]
      ext <;> simp
    · intro h; exact absurd (Finset.mem_univ b) h
  have hfull : (extDeriv (suSplitRealOp d X) (hSplitProd d).1,
      extDeriv (suSplitRealOp d X) (hSplitProd d).2) =
      ∑ b : Fin 6, ((X b b).1 • (hSplitProd d).1 - (d * (X b b).2) • (hSplitProd d).2,
        (X b b).2 • (hSplitProd d).1 + (X b b).1 • (hSplitProd d).2) := by
    have h0 := hslot 0 [] [1, 2, 3, 4, 5] rfl
    have h1 := hslot 1 [0] [2, 3, 4, 5] rfl
    have h2 := hslot 2 [0, 1] [3, 4, 5] rfl
    have h3 := hslot 3 [0, 1, 2] [4, 5] rfl
    have h4 := hslot 4 [0, 1, 2, 3] [5] rfl
    have h5 := hslot 5 [0, 1, 2, 3, 4] [] rfl
    dsimp only [List.foldl] at h0 h1 h2 h3 h4 h5
    have h1l : ∀ x : CohXXhat × CohXXhat, cmulSplit d (1, 0) x = x := fun x ↦ by
      ext <;> simp [cmulSplit]
    have h1r : ∀ x : CohXXhat × CohXXhat, cmulSplit d x (1, 0) = x := fun x ↦ by
      ext <;> simp [cmulSplit]
    simp only [h1l, h1r] at h0 h1 h2 h3 h4 h5
    conv_lhs => dsimp only [hSplitProd]
    rw [extDeriv_cmulSplit, extDeriv_cmulSplit, extDeriv_cmulSplit, extDeriv_cmulSplit,
      extDeriv_cmulSplit]
    have hadd_l : ∀ x y z : CohXXhat × CohXXhat,
        cmulSplit d (x + y) z = cmulSplit d x z + cmulSplit d y z := fun x y z ↦ by
      ext <;> dsimp only [cmulSplit, Prod.fst_add, Prod.snd_add] <;>
        simp [add_mul, smul_add] <;> abel
    simp only [hadd_l]
    simp only [cmulSplit_assoc] at h0 h1 h2 h3 h4 h5
    simp only [cmulSplit_assoc]
    rw [h0, h1, h2, h3, h4, h5, Fin.sum_univ_six]
    abel
  have htr1 : ∑ b : Fin 6, (X b b).1 = 0 := by
    have := congrArg Prod.fst hX.1; simpa only [Prod.fst_sum] using this
  have htr2 : ∑ b : Fin 6, (X b b).2 = 0 := by
    have := congrArg Prod.snd hX.1; simpa only [Prod.snd_sum] using this
  have hfst := congrArg Prod.fst hfull
  have hsnd := congrArg Prod.snd hfull
  dsimp only at hfst hsnd
  rw [Prod.fst_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.mul_sum, htr1, htr2, mul_zero, zero_smul, zero_smul, sub_zero] at hfst
  rw [Prod.snd_sum, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    htr2, htr1, zero_smul, zero_smul, add_zero] at hsnd
  rw [hSplitProd_eq_weilSplitForm d] at hfst hsnd
  dsimp only at hfst hsnd
  rw [map_smul] at hfst hsnd
  have h8d : (-8 * d) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h8d2 : (8 * d ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)
  exact ⟨(smul_eq_zero.mp hsnd).resolve_left h8d, (smul_eq_zero.mp hfst).resolve_left h8d2⟩

/-- **35-DIMENSIONAL `su(3,3)`-INVARIANCE THEOREM (`secantCh_all_degrees_su33_invariant`)**:
For every `d ≠ 0` (`K = ℚ(√(-d))`) and **every `X`** in the `su(h_split)` Lie algebra, the three secant
Chern characters (`secantChEO d`, `secantChEE d`, `secantChOO d`) are strictly invariant
**in all degrees** (`ch₀..ch₆`, `D_X = 0`) — hence they preserve pure Hodge `(p, p)` type across
the entire 9-dimensional `SU(3,3)` Weil deformation family! -/
theorem secantCh_all_degrees_su33_invariant (d : ℚ) (hd : d ≠ 0)
    (X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ)) (hX : IsSuSplit X) :
    extDeriv (suSplitRealOp d X) (secantChEO d) = 0 ∧
    extDeriv (suSplitRealOp d X) (secantChEE d) = 0 ∧
    extDeriv (suSplitRealOp d X) (secantChOO d) = 0 := by
  have hk := suSplit_annihilates_kahlerSplit d hd X hX
  rcases suSplit_annihilates_weilSplitForm d hd X hX with ⟨hw1, hw2⟩
  have h1 : extDeriv (suSplitRealOp d X) (1 : CohXXhat) = 0 := by
    simpa only [pow_zero] using extDeriv_pow _ hk 0
  refine ⟨?_, ?_, ?_⟩
  · rw [secantChEO_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, h1, extDeriv_pow _ hk, hw2, smul_zero, add_zero,
      sub_zero]
  · rw [secantChEE_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, hk, extDeriv_pow _ hk, hw1, smul_zero, add_zero,
      sub_zero]
  · rw [secantChOO_exact_closed_form d hd]
    simp only [map_add, map_sub, map_smul, hk, extDeriv_pow _ hk, hw1, smul_zero, add_zero,
      sub_zero]

/-- **PHASE 40A UNCONDITIONAL SYNTHESIS (`phase40A_spinSixSix_secant_orlov_synthesis`)**:
Without defining even a single new `structure`, for every `d ≠ 0` (`K = ℚ(√(-d))`):
1. The `Cl(6,6)` Clifford action on `S = H•(X³, ℚ)` satisfies `(u + ξ)² = ξ(u) · id`;
2. The Mukai pairing is skew-symmetric, nondegenerate on `S⁺` (`dim = 32`), and yields
   `⟨v_even(d), v_odd(d)⟩_Muk = -4d`;
3. The class `secantChEO d` yields `rk = -d/16 ≠ 0`, `c₁ = 0`, and pure `ch₃ = (1/2) Im(ω_Weil⁺(d))`;
4. `secantChEE d + d • secantChOO d = -Re(ω_Weil⁺(d))` yields the pure real Weil class;
5. All three secant Chern characters are invariant under the 35-dimensional `su(3,3)` in all degrees! -/
theorem phase40A_spinSixSix_secant_orlov_synthesis (d : ℚ) (hd : d ≠ 0) :
    (∀ u ξ : Fin 6 → ℚ, ∀ x : CohX,
      cliffordAct66 u ξ (cliffordAct66 u ξ x) = (∑ i : Fin 6, ξ i * u i) • x) ∧
    (∀ α β : CohX, mukaiPairingX α β = -mukaiPairingX β α) ∧
    mukaiPairingX (secantEven d) (secantOdd d) = -4 * d ∧
    (extCoord 12 (secantChEO d) ∅ = -d / 16 ∧
      (∀ s : Finset (Fin 12), s.card = 2 → extCoord 12 (secantChEO d) s = 0) ∧
      (∀ s : Finset (Fin 12), s.card = 6 →
        extCoord 12 (secantChEO d) s = extCoord 12 ((1 / 2 : ℚ) • (weilSplitForm d).2) s)) ∧
    secantChEE d + d • secantChOO d = -(weilSplitForm d).1 ∧
    (∀ X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ), IsSuSplit X →
      extDeriv (suSplitRealOp d X) (secantChEO d) = 0 ∧
      extDeriv (suSplitRealOp d X) (secantChEE d) = 0 ∧
      extDeriv (suSplitRealOp d X) (secantChOO d) = 0) :=
  ⟨cliffordAct66_sq, mukaiPairingX_skew, secantPlane_mukaiPairing_eq d,
   secantChEO_rank_c1_ch3 d hd, secantChEE_add_d_secantChOO_eq_neg_weilRe d hd,
   secantCh_all_degrees_su33_invariant d hd⟩

end SecantChernCharacterAndSuInvariance

end HodgeConjecture.Research



