/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.K3CMvsRM
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Track 3 Novel Discovery Engine: Four-Square Similitude Lift & Division-Algebra Defect Quantization

This module proves two original structural reductions bridging **Track 1** (Real Multiplication K3
surfaces / Hodge similitudes), **Track 2** (counterexample defect bounds), and **Track 3**
(division-algebra representation theory):

1. **Four-Square Quaternion Similitude-to-Isometry Lifting Theorem**
   (`positive_similitude_embeds_in_fourfold_isometry`):
   Using **Lagrange's Four-Square Theorem** (`Nat.sum_four_squares`) and the orthogonal Hamilton
   quaternion block matrix `M(r₁, r₂, r₃, r₄)`, EVERY positive rational **Hodge similitude**
   `φ ∈ End_HS(V)` (`Q(φ u, φ v) = μ · Q(u, v)`, `μ > 0`) — in particular, `√d` on ANY quadratic
   Real Multiplication K3 surface! — embeds canonically as a nonzero scalar multiple of a block
   entry inside an **EXACT HODGE ISOMETRY** `Φ` of the 4-fold polarized direct sum `V^{⊕4}`!
2. **Division-Algebra Hodge Defect Quantization & Half-Space Gap Theorem**:
   For ANY finite-dimensional simple pure Hodge structure `V` (e.g., `T(S)_ℚ` of ANY K3 surface,
   or any simple abelian variety) and ANY `ℚ`-subalgebra `A ≤ End_HS(V)` (such as algebraic
   correspondences `AlgEnd(V)`):
   - **Exact Divisibility (`endSubalgebra_finrank_dvd`)**: `dim_ℚ A ∣ dim_ℚ End_HS(V)`!
   - **Half-Space Defect Gap (`endSubalgebra_defect_ge_half_of_ne_top`)**: If `A ≠ ⊤` (even ONE
     endomorphism fails to be algebraic), then **AT LEAST HALF** of `End_HS(V)` fails to be
     algebraic: `dim_ℚ End_HS(V) ≤ 2 * dim_ℚ (End_HS(V) ⧸ A)`!
   - **Strict-Half Threshold (`endSubalgebra_eq_top_of_two_mul_gt`)**: If `2 * dim_ℚ A > dim_ℚ E`,
     then **100%** of `End_HS(V)` is algebraic (`A = ⊤`)!
   - **Prime-Degree RM Collapse (`endSubalgebra_eq_top_of_prime_dim`)**: If `dim_ℚ End_HS(V)` is
     prime, exhibiting JUST ONE non-scalar algebraic endomorphism (`2 ≤ dim_ℚ A`) forces `A = ⊤`!
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Direct Sum of Polarized Pure Hodge Structures (V ⊕ W and V^{⊕4}) ===

/-- Direct sum of two bilinear forms on `V × W`:
`(Q₁ ⊕ Q₂)((v₁, w₁), (v₂, w₂)) = Q₁ v₁ v₂ + Q₂ w₁ w₂`. -/
def bilinFormDirectSum {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (Q₁ : LinearMap.BilinForm ℚ V) (Q₂ : LinearMap.BilinForm ℚ W) :
    LinearMap.BilinForm ℚ (V × W) :=
  LinearMap.mk₂ ℚ
    (fun p₁ p₂ ↦ Q₁ p₁.1 p₂.1 + Q₂ p₁.2 p₂.2)
    (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp]
lemma bilinFormDirectSum_apply {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (Q₁ : LinearMap.BilinForm ℚ V) (Q₂ : LinearMap.BilinForm ℚ W)
    (p₁ p₂ : V × W) :
    bilinFormDirectSum Q₁ Q₂ p₁ p₂ = Q₁ p₁.1 p₂.1 + Q₂ p₁.2 p₂.2 :=
  rfl

/-- Complexified direct-sum bilinear form splits cleanly via `complexifyFst` and `complexifySnd`. -/
lemma complexifyBilinForm_directSum {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (Q₁ : LinearMap.BilinForm ℚ V) (Q₂ : LinearMap.BilinForm ℚ W)
    (x y : Complexification (V × W)) :
    complexifyBilinForm (bilinFormDirectSum Q₁ Q₂) x y =
      complexifyBilinForm Q₁ (complexifyFst x) (complexifyFst y) +
      complexifyBilinForm Q₂ (complexifySnd x) (complexifySnd y) := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ p₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul z₂ p₂ =>
      simp only [complexifyBilinForm_tmul, bilinFormDirectSum_apply, complexifyFst, complexifySnd,
        LinearMap.baseChange_tmul, LinearMap.fst_apply, LinearMap.snd_apply, Rat.cast_add]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
      ring
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply,
      map_add, LinearMap.add_apply, hx₁, hx₂]
    ring

/-- The Weil operator on `V.directSum W` acts componentwise on `complexifyFst`. -/
lemma weilOperator_directSum_fst {k : ℤ} (V W : PureHodgeStructure k)
    (x : Complexification (V.directSum W).carrier) :
    complexifyFst (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator x) =
      V.weilOperator (complexifyFst (V := V.carrier) (W := W.carrier) x) := by
  classical
  let d := DirectSum.decompose (V.directSum W).hodgePiece x
  have hxsum : x = ∑ p ∈ d.support, ((d p : Complexification (V.directSum W).carrier)) :=
    (DirectSum.sum_support_decompose (V.directSum W).hodgePiece x).symm
  have hL : (V.directSum W).weilOperator x =
      ∑ p ∈ d.support, (V.directSum W).weilOperator (d p) := by
    conv_lhs => rw [hxsum]
    exact map_sum _ _ _
  have hL' : complexifyFst (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator x) =
      ∑ p ∈ d.support,
        complexifyFst (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator (d p)) := by
    rw [hL]
    exact map_sum (complexifyFst (V := V.carrier) (W := W.carrier))
      (fun p ↦ ((V.directSum W).weilOperator (d p) : Complexification (V.carrier × W.carrier)))
      d.support
  have hR : complexifyFst (V := V.carrier) (W := W.carrier) x =
      ∑ p ∈ d.support, complexifyFst (V := V.carrier) (W := W.carrier) (d p).val := by
    conv_lhs => rw [hxsum]
    exact map_sum (complexifyFst (V := V.carrier) (W := W.carrier))
      (fun p ↦ ((d p).val : Complexification (V.carrier × W.carrier))) d.support
  rw [hL', hR, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdp : ((d p : Complexification (V.directSum W).carrier)) ∈ (V.directSum W).hodgePiece p :=
    (d p).property
  rw [(V.directSum W).weilOperator_apply_of_mem hdp]
  have hsmul : complexifyFst (V := V.carrier) (W := W.carrier)
      ((Complex.I ^ (2 * p - k)) • ((d p).val : Complexification (V.carrier × W.carrier))) =
      (Complex.I ^ (2 * p - k)) • complexifyFst (V := V.carrier) (W := W.carrier) (d p).val :=
    map_smul _ _ _
  rw [hsmul, V.weilOperator_apply_of_mem hdp.1]

/-- The Weil operator on `V.directSum W` acts componentwise on `complexifySnd`. -/
lemma weilOperator_directSum_snd {k : ℤ} (V W : PureHodgeStructure k)
    (x : Complexification (V.directSum W).carrier) :
    complexifySnd (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator x) =
      W.weilOperator (complexifySnd (V := V.carrier) (W := W.carrier) x) := by
  classical
  let d := DirectSum.decompose (V.directSum W).hodgePiece x
  have hxsum : x = ∑ p ∈ d.support, ((d p : Complexification (V.directSum W).carrier)) :=
    (DirectSum.sum_support_decompose (V.directSum W).hodgePiece x).symm
  have hL : (V.directSum W).weilOperator x =
      ∑ p ∈ d.support, (V.directSum W).weilOperator (d p) := by
    conv_lhs => rw [hxsum]
    exact map_sum _ _ _
  have hL' : complexifySnd (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator x) =
      ∑ p ∈ d.support,
        complexifySnd (V := V.carrier) (W := W.carrier) ((V.directSum W).weilOperator (d p)) := by
    rw [hL]
    exact map_sum (complexifySnd (V := V.carrier) (W := W.carrier))
      (fun p ↦ ((V.directSum W).weilOperator (d p) : Complexification (V.carrier × W.carrier)))
      d.support
  have hR : complexifySnd (V := V.carrier) (W := W.carrier) x =
      ∑ p ∈ d.support, complexifySnd (V := V.carrier) (W := W.carrier) (d p).val := by
    conv_lhs => rw [hxsum]
    exact map_sum (complexifySnd (V := V.carrier) (W := W.carrier))
      (fun p ↦ ((d p).val : Complexification (V.carrier × W.carrier))) d.support
  rw [hL', hR, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdp : ((d p : Complexification (V.directSum W).carrier)) ∈ (V.directSum W).hodgePiece p :=
    (d p).property
  rw [(V.directSum W).weilOperator_apply_of_mem hdp]
  have hsmul : complexifySnd (V := V.carrier) (W := W.carrier)
      ((Complex.I ^ (2 * p - k)) • ((d p).val : Complexification (V.carrier × W.carrier))) =
      (Complex.I ^ (2 * p - k)) • complexifySnd (V := V.carrier) (W := W.carrier) (d p).val :=
    map_smul _ _ _
  rw [hsmul, W.weilOperator_apply_of_mem hdp.2]

/-- Direct sum of two **polarized** pure `ℚ`-Hodge structures of the same weight `k`. -/
def polarizedDirectSum {k : ℤ} (V W : PolarizedHodgeStructure k) :
    PolarizedHodgeStructure k where
  toPureHodgeStructure := V.toPureHodgeStructure.directSum W.toPureHodgeStructure
  polarization :=
    { form := bilinFormDirectSum V.polarization.form W.polarization.form
      parity_symm := fun p q ↦ by
        change V.polarization.form p.1 q.1 + W.polarization.form p.2 q.2 =
          (-1 : ℚ) ^ k * (V.polarization.form q.1 p.1 + W.polarization.form q.2 p.2)
        rw [V.polarization.parity_symm p.1 q.1, W.polarization.parity_symm p.2 q.2]
        ring
      hodgeRiemann_ortho := fun p r hpr u hu v hv ↦ by
        let u' : Complexification
            (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier) := u
        let v' : Complexification
            (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier) := v
        have hsplit := complexifyBilinForm_directSum V.polarization.form W.polarization.form u' v'
        have h0 : complexifyBilinForm (bilinFormDirectSum V.polarization.form W.polarization.form)
            u' v' = 0 := by
          rw [hsplit]
          rw [V.polarization.hodgeRiemann_ortho p r hpr _ hu.1 _ hv.1]
          rw [W.polarization.hodgeRiemann_ortho p r hpr _ hu.2 _ hv.2, add_zero]
        exact h0
      hodgeRiemann_pos := fun u hu0 ↦ by
        let Cu' : Complexification
            (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier) :=
          (V.toPureHodgeStructure.directSum W.toPureHodgeStructure).weilOperator u
        let uConj' : Complexification
            (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier) :=
          complexificationConj
            (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier) u
        have hsplit := complexifyBilinForm_directSum V.polarization.form W.polarization.form
          Cu' uConj'
        have hpos' : 0 < (complexifyBilinForm
            (bilinFormDirectSum V.polarization.form W.polarization.form) Cu' uConj').re := by
          rw [hsplit, Complex.add_re]
          have hCu1 : complexifyFst Cu' =
              V.toPureHodgeStructure.weilOperator
                (complexifyFst (V := V.toPureHodgeStructure.carrier)
                  (W := W.toPureHodgeStructure.carrier) u) :=
            weilOperator_directSum_fst V.toPureHodgeStructure W.toPureHodgeStructure u
          have hCu2 : complexifySnd Cu' =
              W.toPureHodgeStructure.weilOperator
                (complexifySnd (V := V.toPureHodgeStructure.carrier)
                  (W := W.toPureHodgeStructure.carrier) u) :=
            weilOperator_directSum_snd V.toPureHodgeStructure W.toPureHodgeStructure u
          have hCj1 : complexifyFst uConj' =
              complexificationConj V.toPureHodgeStructure.carrier
                (complexifyFst (V := V.toPureHodgeStructure.carrier)
                  (W := W.toPureHodgeStructure.carrier) u) :=
            complexifyFst_conj u
          have hCj2 : complexifySnd uConj' =
              complexificationConj W.toPureHodgeStructure.carrier
                (complexifySnd (V := V.toPureHodgeStructure.carrier)
                  (W := W.toPureHodgeStructure.carrier) u) :=
            complexifySnd_conj u
          rw [hCu1, hCu2, hCj1, hCj2]
          let uf := complexifyFst (V := V.toPureHodgeStructure.carrier)
            (W := W.toPureHodgeStructure.carrier) u
          let us := complexifySnd (V := V.toPureHodgeStructure.carrier)
            (W := W.toPureHodgeStructure.carrier) u
          have h1_nonneg : 0 ≤ (complexifyBilinForm V.polarization.form
              (V.toPureHodgeStructure.weilOperator uf)
              (complexificationConj V.toPureHodgeStructure.carrier uf)).re := by
            by_cases hf : uf = 0
            · simp [hf]
            · exact le_of_lt (V.polarization.hodgeRiemann_pos _ hf)
          have h2_nonneg : 0 ≤ (complexifyBilinForm W.polarization.form
              (W.toPureHodgeStructure.weilOperator us)
              (complexificationConj W.toPureHodgeStructure.carrier us)).re := by
            by_cases hs : us = 0
            · simp [hs]
            · exact le_of_lt (W.polarization.hodgeRiemann_pos _ hs)
          by_cases hf : uf = 0
          · have hs : us ≠ 0 := by
              intro hs0
              apply hu0
              have : (u : Complexification
                  (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier)) = 0 := by
                rw [← complexifyInl_fst_add_inr_snd
                  (u : Complexification
                    (V.toPureHodgeStructure.carrier × W.toPureHodgeStructure.carrier)),
                  show complexifyFst (V := V.toPureHodgeStructure.carrier)
                    (W := W.toPureHodgeStructure.carrier) u = 0 from hf,
                  show complexifySnd (V := V.toPureHodgeStructure.carrier)
                    (W := W.toPureHodgeStructure.carrier) u = 0 from hs0,
                  map_zero, map_zero, add_zero]
                rfl
              exact this
            linarith [W.polarization.hodgeRiemann_pos _ hs]
          · linarith [V.polarization.hodgeRiemann_pos _ hf]
        exact hpos' }

/-- Four-fold polarized direct sum `V^{⊕4} := (V ⊕ V) ⊕ (V ⊕ V)`. -/
def polarizedDirectSum4 {k : ℤ} (V : PolarizedHodgeStructure k) :
    PolarizedHodgeStructure k :=
  polarizedDirectSum (polarizedDirectSum V V) (polarizedDirectSum V V)

/-- Canonical first-slot inclusion `ι₁ : V →ₗ[ℚ] V^{⊕4}` sending `v ↦ ((v, 0), (0, 0))`. -/
def directSum4Inl1 {k : ℤ} (V : PolarizedHodgeStructure k) :
    V.toPureHodgeStructure.carrier →ₗ[ℚ] (polarizedDirectSum4 V).toPureHodgeStructure.carrier :=
  (LinearMap.inl ℚ (V.toPureHodgeStructure.carrier × V.toPureHodgeStructure.carrier)
      (V.toPureHodgeStructure.carrier × V.toPureHodgeStructure.carrier)).comp
    (LinearMap.inl ℚ V.toPureHodgeStructure.carrier V.toPureHodgeStructure.carrier)

-- === SECTION 2: Lagrange Four-Square Quaternion Similarity-to-Isometry Lifting Theorem ===

/-- **Rational Lagrange Four-Square Representation**: Every strictly positive rational number
`μ > 0` is a sum of four rational squares `μ = r₁² + r₂² + r₃² + r₄²`. -/
theorem rat_sum_four_squares {μ : ℚ} (hμ : 0 < μ) :
    ∃ r₁ r₂ r₃ r₄ : ℚ, r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 = μ := by
  have hnum_pos : 0 < μ.num := Rat.num_pos.mpr hμ
  have hden_ne : (μ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr μ.den_nz
  let n : ℕ := μ.num.toNat * μ.den
  obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares n
  refine ⟨(a : ℚ) / μ.den, (b : ℚ) / μ.den, (c : ℚ) / μ.den, (d : ℚ) / μ.den, ?_⟩
  have hnum_cast : ((μ.num.toNat : ℕ) : ℚ) = (μ.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have h4q : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 =
      (μ.num : ℚ) * (μ.den : ℚ) := by
    have h4' : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast h4
    push_cast at h4'
    rw [h4']
    simp only [n, Nat.cast_mul, hnum_cast]
  have hμ_eq : μ = (μ.num : ℚ) / (μ.den : ℚ) := (Rat.num_div_den μ).symm
  conv_rhs => rw [hμ_eq]
  field_simp [hden_ne]
  linarith [h4q]

/-- Helper: Any `ℚ`-linear combination of `φ` on the 4 coordinates of `V^{⊕4}` preserves the
complexified `hodgePiece p` whenever `φ` is a Hodge endomorphism of `V`. -/
private lemma complexify_linearCombo4_mem {k : ℤ} {V : PureHodgeStructure k}
    (φ : HodgeMorphism V V) (c₁ c₂ c₃ c₄ : ℚ) (p : ℤ)
    (x : Complexification ((V.carrier × V.carrier) × (V.carrier × V.carrier)))
    (hx : x ∈ ((V.directSum V).directSum (V.directSum V)).hodgePiece p) :
    let f : ((V.carrier × V.carrier) × (V.carrier × V.carrier)) →ₗ[ℚ] V.carrier :=
      c₁ • (φ.toLinearMap.comp ((LinearMap.fst ℚ V.carrier V.carrier).comp
              (LinearMap.fst ℚ (V.carrier × V.carrier) (V.carrier × V.carrier)))) +
      c₂ • (φ.toLinearMap.comp ((LinearMap.snd ℚ V.carrier V.carrier).comp
              (LinearMap.fst ℚ (V.carrier × V.carrier) (V.carrier × V.carrier)))) +
      c₃ • (φ.toLinearMap.comp ((LinearMap.fst ℚ V.carrier V.carrier).comp
              (LinearMap.snd ℚ (V.carrier × V.carrier) (V.carrier × V.carrier)))) +
      c₄ • (φ.toLinearMap.comp ((LinearMap.snd ℚ V.carrier V.carrier).comp
              (LinearMap.snd ℚ (V.carrier × V.carrier) (V.carrier × V.carrier))))
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f x ∈ V.hodgePiece p := by
  intro f
  have hmap : ∀ y : Complexification ((V.carrier × V.carrier) × (V.carrier × V.carrier)),
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f y =
      (c₁ : ℂ) • TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap
          (complexifyFst (complexifyFst y)) +
      (c₂ : ℂ) • TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap
          (complexifySnd (complexifyFst y)) +
      (c₃ : ℂ) • TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap
          (complexifyFst (complexifySnd y)) +
      (c₄ : ℂ) • TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap
          (complexifySnd (complexifySnd y)) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul z v =>
      rcases v with ⟨⟨v₁, v₂⟩, ⟨v₃, v₄⟩⟩
      simp only [f, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        complexifyFst, complexifySnd, LinearMap.baseChange_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      rfl
    | add a b ha hb =>
      simp only [map_add, smul_add] at ha hb ⊢
      rw [ha, hb]
      abel
  rw [hmap x]
  refine (V.hodgePiece p).add_mem ((V.hodgePiece p).add_mem ((V.hodgePiece p).add_mem ?_ ?_) ?_) ?_
  · exact (V.hodgePiece p).smul_mem _ (φ.map_hodgePiece p _ hx.1.1)
  · exact (V.hodgePiece p).smul_mem _ (φ.map_hodgePiece p _ hx.1.2)
  · exact (V.hodgePiece p).smul_mem _ (φ.map_hodgePiece p _ hx.2.1)
  · exact (V.hodgePiece p).smul_mem _ (φ.map_hodgePiece p _ hx.2.2)

/-- **Four-Square Quaternion Similitude-to-Isometry Lifting Theorem (Track 3 Novel Reduction)**:
Let `(V, Q)` be ANY polarized pure `ℚ`-Hodge structure and let `φ : HodgeMorphism V V` be a
**positive Hodge similitude** of multiplier `μ > 0` (`Q(φ u, φ v) = μ * Q(u, v)` — for instance,
`√d` on ANY quadratic Real Multiplication K3 surface!).
Then there exists an **EXACT HODGE ISOMETRY** `Φ : V^{⊕4} → V^{⊕4}` of the 4-fold polarized
direct sum `V^{⊕4}` together with a coordinate projection `π_k : V^{⊕4} →ₗ[ℚ] V` and a nonzero
rational scalar `c ≠ 0` such that:
`π_k (Φ ((v, 0), (0, 0))) = c • φ(v)` for EVERY `v ∈ V`!
Thus `φ` is recovered explicitly by restricting `Φ` to a single block `(k, 1)` and scaling
by `c⁻¹`. -/
theorem positive_similitude_embeds_in_fourfold_isometry {k : ℤ}
    (V : PolarizedHodgeStructure k)
    (φ : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure)
    (μ : ℚ) (hμ : 0 < μ)
    (hsim : ∀ u v : V.toPureHodgeStructure.carrier,
      V.polarization.form (φ.toLinearMap u) (φ.toLinearMap v) = μ * V.polarization.form u v) :
    ∃ (Φ : HodgeMorphism (polarizedDirectSum4 V).toPureHodgeStructure
        (polarizedDirectSum4 V).toPureHodgeStructure)
      (proj : (polarizedDirectSum4 V).toPureHodgeStructure.carrier →ₗ[ℚ]
        V.toPureHodgeStructure.carrier)
      (c : ℚ),
      IsHodgeIsometry (V := polarizedDirectSum4 V) (W := polarizedDirectSum4 V) Φ ∧
      c ≠ 0 ∧
      ∀ v : V.toPureHodgeStructure.carrier,
        proj (Φ.toLinearMap (directSum4Inl1 V v)) = c • φ.toLinearMap v := by
  obtain ⟨r₁, r₂, r₃, r₄, hr⟩ := rat_sum_four_squares hμ
  have hμne : μ ≠ 0 := ne_of_gt hμ
  let Vc := V.toPureHodgeStructure.carrier
  let p1 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (LinearMap.fst ℚ Vc Vc).comp (LinearMap.fst ℚ (Vc × Vc) (Vc × Vc))
  let p2 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (LinearMap.snd ℚ Vc Vc).comp (LinearMap.fst ℚ (Vc × Vc) (Vc × Vc))
  let p3 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (LinearMap.fst ℚ Vc Vc).comp (LinearMap.snd ℚ (Vc × Vc) (Vc × Vc))
  let p4 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (LinearMap.snd ℚ Vc Vc).comp (LinearMap.snd ℚ (Vc × Vc) (Vc × Vc))
  let f1 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (r₁ / μ) • (φ.toLinearMap.comp p1) + (r₂ / μ) • (φ.toLinearMap.comp p2) +
    (r₃ / μ) • (φ.toLinearMap.comp p3) + (r₄ / μ) • (φ.toLinearMap.comp p4)
  let f2 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (-r₂ / μ) • (φ.toLinearMap.comp p1) + (r₁ / μ) • (φ.toLinearMap.comp p2) +
    (r₄ / μ) • (φ.toLinearMap.comp p3) + (-r₃ / μ) • (φ.toLinearMap.comp p4)
  let f3 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (-r₃ / μ) • (φ.toLinearMap.comp p1) + (-r₄ / μ) • (φ.toLinearMap.comp p2) +
    (r₁ / μ) • (φ.toLinearMap.comp p3) + (r₂ / μ) • (φ.toLinearMap.comp p4)
  let f4 : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc :=
    (-r₄ / μ) • (φ.toLinearMap.comp p1) + (r₃ / μ) • (φ.toLinearMap.comp p2) +
    (-r₂ / μ) • (φ.toLinearMap.comp p3) + (r₁ / μ) • (φ.toLinearMap.comp p4)
  let Φlin : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] ((Vc × Vc) × (Vc × Vc)) :=
    (f1.prod f2).prod (f3.prod f4)
  have hcomp_proj : ∀ (g : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc)
      (h : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] Vc)
      (x : Complexification ((Vc × Vc) × (Vc × Vc))),
      complexifyFst (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (g.prod h) x) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g x ∧
      complexifySnd (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (g.prod h) x) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) h x := by
    intro g h x
    induction x using TensorProduct.inductionOn with
    | tmul z v =>
      constructor <;> simp [complexifyFst, complexifySnd]
    | add a b ha hb =>
      exact ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
  have hcomp_proj2 : ∀ (g : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] (Vc × Vc))
      (h : ((Vc × Vc) × (Vc × Vc)) →ₗ[ℚ] (Vc × Vc))
      (x : Complexification ((Vc × Vc) × (Vc × Vc))),
      complexifyFst (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (g.prod h) x) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g x ∧
      complexifySnd (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (g.prod h) x) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) h x := by
    intro g h x
    induction x using TensorProduct.inductionOn with
    | tmul z v =>
      constructor <;> simp [complexifyFst, complexifySnd]
    | add a b ha hb =>
      exact ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
  have hΦ_hodge : ∀ (p : ℤ)
      (x : Complexification (polarizedDirectSum4 V).toPureHodgeStructure.carrier),
      x ∈ (polarizedDirectSum4 V).toPureHodgeStructure.hodgePiece p →
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
          (Φlin : (polarizedDirectSum4 V).toPureHodgeStructure.carrier →ₗ[ℚ]
            (polarizedDirectSum4 V).toPureHodgeStructure.carrier) x ∈
          (polarizedDirectSum4 V).toPureHodgeStructure.hodgePiece p := by
    intro p x hx
    let x' : Complexification ((Vc × Vc) × (Vc × Vc)) := x
    have htop := hcomp_proj2 (f1.prod f2) (f3.prod f4) x'
    have hL := hcomp_proj f1 f2 x'
    have hR := hcomp_proj f3 f4 x'
    have hf1 : complexifyFst (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f1 x' := by
      change complexifyFst (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) ((f1.prod f2).prod (f3.prod f4)) x')) = _
      rw [htop.1, hL.1]
    have hf2 : complexifySnd (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f2 x' := by
      change complexifySnd (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) ((f1.prod f2).prod (f3.prod f4)) x')) = _
      rw [htop.1, hL.2]
    have hf3 : complexifyFst (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f3 x' := by
      change complexifyFst (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) ((f1.prod f2).prod (f3.prod f4)) x')) = _
      rw [htop.2, hR.1]
    have hf4 : complexifySnd (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f4 x' := by
      change complexifySnd (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) ((f1.prod f2).prod (f3.prod f4)) x')) = _
      rw [htop.2, hR.2]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change complexifyFst (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) ∈
          V.toPureHodgeStructure.hodgePiece p
      rw [hf1]
      exact complexify_linearCombo4_mem φ (r₁ / μ) (r₂ / μ) (r₃ / μ) (r₄ / μ) p x' hx
    · change complexifySnd (complexifyFst
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) ∈
          V.toPureHodgeStructure.hodgePiece p
      rw [hf2]
      exact complexify_linearCombo4_mem φ (-r₂ / μ) (r₁ / μ) (r₄ / μ) (-r₃ / μ) p x' hx
    · change complexifyFst (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) ∈
          V.toPureHodgeStructure.hodgePiece p
      rw [hf3]
      exact complexify_linearCombo4_mem φ (-r₃ / μ) (-r₄ / μ) (r₁ / μ) (r₂ / μ) p x' hx
    · change complexifySnd (complexifySnd
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) Φlin x')) ∈
          V.toPureHodgeStructure.hodgePiece p
      rw [hf4]
      exact complexify_linearCombo4_mem φ (-r₄ / μ) (r₃ / μ) (-r₂ / μ) (r₁ / μ) p x' hx
  let Φ : HodgeMorphism (polarizedDirectSum4 V).toPureHodgeStructure
      (polarizedDirectSum4 V).toPureHodgeStructure :=
    ⟨Φlin, hΦ_hodge⟩
  have hΦ_iso : IsHodgeIsometry (V := polarizedDirectSum4 V) (W := polarizedDirectSum4 V) Φ := by
    intro u v
    rcases u with ⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩⟩
    rcases v with ⟨⟨v₁, v₂⟩, ⟨v₃, v₄⟩⟩
    change (V.polarization.form (f1 ((u₁, u₂), (u₃, u₄))) (f1 ((v₁, v₂), (v₃, v₄))) +
            V.polarization.form (f2 ((u₁, u₂), (u₃, u₄))) (f2 ((v₁, v₂), (v₃, v₄)))) +
           (V.polarization.form (f3 ((u₁, u₂), (u₃, u₄))) (f3 ((v₁, v₂), (v₃, v₄))) +
            V.polarization.form (f4 ((u₁, u₂), (u₃, u₄))) (f4 ((v₁, v₂), (v₃, v₄)))) =
           (V.polarization.form u₁ v₁ + V.polarization.form u₂ v₂) +
           (V.polarization.form u₃ v₃ + V.polarization.form u₄ v₄)
    simp only [f1, f2, f3, f4, p1, p2, p3, p4, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_smul,
      smul_eq_mul, hsim]
    field_simp [hμne]
    rw [← hr]
    ring
  -- At least one of r₁, r₂, r₃, r₄ is nonzero since r₁² + r₂² + r₃² + r₄² = μ > 0
  by_cases hr1 : r₁ ≠ 0
  · refine ⟨Φ, p1, r₁ / μ, hΦ_iso, div_ne_zero hr1 hμne, fun v ↦ ?_⟩
    change f1 ((v, 0), (0, 0)) = (r₁ / μ) • φ.toLinearMap v
    simp [f1, p1, p2, p3, p4]
  · by_cases hr2 : r₂ ≠ 0
    · refine ⟨Φ, p2, -r₂ / μ, hΦ_iso, div_ne_zero (neg_ne_zero.mpr hr2) hμne, fun v ↦ ?_⟩
      change f2 ((v, 0), (0, 0)) = (-r₂ / μ) • φ.toLinearMap v
      simp [f2, p1, p2, p3, p4]
    · by_cases hr3 : r₃ ≠ 0
      · refine ⟨Φ, p3, -r₃ / μ, hΦ_iso, div_ne_zero (neg_ne_zero.mpr hr3) hμne, fun v ↦ ?_⟩
        change f3 ((v, 0), (0, 0)) = (-r₃ / μ) • φ.toLinearMap v
        simp [f3, p1, p2, p3, p4]
      · have hr4 : r₄ ≠ 0 := by
          push Not at hr1 hr2 hr3
          intro h4
          rw [hr1, hr2, hr3, h4] at hr
          norm_num at hr
          linarith
        refine ⟨Φ, p4, -r₄ / μ, hΦ_iso, div_ne_zero (neg_ne_zero.mpr hr4) hμne, fun v ↦ ?_⟩
        change f4 ((v, 0), (0, 0)) = (-r₄ / μ) • φ.toLinearMap v
        simp [f4, p1, p2, p3, p4]

-- === SECTION 3: Division Algebra Defect Quantization and Half-Space Jumping Theorem ===

/-- Auxiliary `DivisionRing` structure on any `ℚ`-subalgebra `A ≤ End_HS(V)` of a nontrivial
finite-dimensional simple pure Hodge structure `V`, extending the canonical `Ring A` instance. -/
@[instance_reducible]
def endSubalgebraDivisionRing {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier] [Nontrivial V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V)) :
    DivisionRing A := by
  classical
  have h1ne : (1 : A) ≠ 0 := by
    intro h10
    have hval : (1 : HodgeEndSubalgebra V) = 0 := congrArg Subtype.val h10
    obtain ⟨v, hv⟩ := exists_ne (0 : V.carrier)
    have h0 := LinearMap.congr_fun (congrArg Subtype.val hval) v
    exact hv (by simpa using h0)
  let invFun : A → A := fun x ↦
    if hx : x = 0 then 0
    else
      let h := subalgebra_exists_inv_mem hV A x.property (fun h0 ↦ hx (Subtype.ext h0))
      ⟨h.choose, h.choose_spec.1⟩
  exact
    { (inferInstance : Ring A) with
      inv := invFun
      exists_pair_ne := ⟨1, 0, h1ne⟩
      inv_zero := dite_eq_left rfl
      mul_inv_cancel := fun x hx ↦ by
        dsimp [invFun]
        rw [dite_eq_right hx]
        apply Subtype.ext
        exact
          (subalgebra_exists_inv_mem hV A x.property (fun h0 ↦ hx (Subtype.ext h0))).choose_spec.2.1
      nnqsmul := _
      qsmul := _ }

/-- **Division-Algebra Degree Divisibility Theorem (Track 3 Novel Reduction)**:
For ANY finite-dimensional simple pure Hodge structure `V` (e.g., `T(S)_ℚ` of ANY K3 surface or
any simple abelian variety) and ANY `ℚ`-subalgebra `A ≤ End_HS(V)` (such as algebraic
correspondences `AlgEnd(V)`), `dim_ℚ A` **DIVIDES** `dim_ℚ End_HS(V)`! -/
theorem endSubalgebra_finrank_dvd {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V)) :
    Module.finrank ℚ A ∣ Module.finrank ℚ (HodgeEndSubalgebra V) := by
  by_cases hnt : Nontrivial V.carrier
  · have : Nontrivial V.carrier := hnt
    let _instDiv : DivisionRing A := endSubalgebraDivisionRing hV A
    let _instMod : Module A (HodgeEndSubalgebra V) :=
      { smul := fun a e ↦ a.val * e
        one_smul := fun e ↦ one_mul e
        mul_smul := fun a b e ↦ mul_assoc a.val b.val e
        smul_zero := fun a ↦ mul_zero a.val
        smul_add := fun a e₁ e₂ ↦ mul_add a.val e₁ e₂
        add_smul := fun a b e ↦ add_mul a.val b.val e
        zero_smul := fun e ↦ zero_mul e }
    let _instTower : IsScalarTower ℚ A (HodgeEndSubalgebra V) :=
      { smul_assoc := fun q a e ↦ by
          change (q • a.val) * e = q • (a.val * e)
          exact Algebra.smul_mul_assoc q a.val e }
    let b := Module.Basis.ofVectorSpace A (HodgeEndSubalgebra V)
    let eQ : HodgeEndSubalgebra V ≃ₗ[ℚ]
        (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V) →₀ A) :=
      b.repr.restrictScalars ℚ
    have : Module.Finite ℚ (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V) →₀ A) :=
      Module.Finite.equiv eQ
    have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V)) := by
      have : Module.Finite A (HodgeEndSubalgebra V) :=
        Module.Finite.of_restrictScalars_finite ℚ A (HodgeEndSubalgebra V)
      exact Module.Basis.finite_index_of_rank_lt_aleph0 b
        (Module.rank_lt_aleph0 A (HodgeEndSubalgebra V))
    let _instFin : Fintype (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V)) :=
      Fintype.ofFinite _
    let ePi : HodgeEndSubalgebra V ≃ₗ[ℚ]
        (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V) → A) :=
      eQ.trans (Finsupp.linearEquivFunOnFinite ℚ A _)
    have hdim : Module.finrank ℚ (HodgeEndSubalgebra V) =
        Fintype.card (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V)) *
          Module.finrank ℚ A := by
      rw [ePi.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    exact ⟨Fintype.card (Module.Basis.ofVectorSpaceIndex A (HodgeEndSubalgebra V)),
      by rw [hdim, mul_comm]⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton V.carrier := hnt
    have : Subsingleton (HodgeEndSubalgebra V) :=
      ⟨fun x y ↦ Subtype.ext (LinearMap.ext fun v ↦ Subsingleton.elim _ _)⟩
    simp [Module.finrank_zero_of_subsingleton]

/-- **Half-Space Endomorphism Defect Gap Theorem (Track 3 Novel Reduction)**:
If a `ℚ`-subalgebra `A ≤ End_HS(V)` of a finite-dimensional simple pure Hodge structure `V`
is strictly smaller than `End_HS(V)` (`A ≠ ⊤`), then **AT LEAST HALF** of `End_HS(V)` lies in
the defect quotient `End_HS(V) ⧸ A`:
`dim_ℚ End_HS(V) ≤ 2 * dim_ℚ (End_HS(V) ⧸ A)`! -/
theorem endSubalgebra_defect_ge_half_of_ne_top {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V))
    (hne : A ≠ ⊤) :
    Module.finrank ℚ (HodgeEndSubalgebra V) ≤
      2 * Module.finrank ℚ (HodgeEndSubalgebra V ⧸ A.toSubmodule) := by
  have : Nontrivial V.carrier := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have : Subsingleton (HodgeEndSubalgebra V) :=
      ⟨fun x y ↦ Subtype.ext (LinearMap.ext fun v ↦ Subsingleton.elim _ _)⟩
    exact hne (le_antisymm le_top fun x _ ↦ by
      have : x = 0 := Subsingleton.elim x 0
      rw [this]
      exact A.zero_mem)
  obtain ⟨q, hq⟩ := endSubalgebra_finrank_dvd hV A
  have hadd : Module.finrank ℚ (HodgeEndSubalgebra V ⧸ A.toSubmodule) +
      Module.finrank ℚ A.toSubmodule = Module.finrank ℚ (HodgeEndSubalgebra V) :=
    Submodule.finrank_quotient_add_finrank A.toSubmodule
  have hA_lt : Module.finrank ℚ A < Module.finrank ℚ (HodgeEndSubalgebra V) := by
    rw [← finrank_top ℚ (HodgeEndSubalgebra V)]
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (fun h ↦ hne (Subalgebra.toSubmodule_injective h)))
  have hA_pos : 0 < Module.finrank ℚ A := by
    have h1ne : (1 : A) ≠ 0 := (endSubalgebraDivisionRing hV A).exists_pair_ne.elim
      fun x hx ↦ by
        intro h10
        obtain ⟨y, hy⟩ := hx
        have : x = y := by
          calc
            x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [h10]
            _ = 0 := mul_zero x
            _ = y * 0 := (mul_zero y).symm
            _ = y * 1 := by rw [← h10]
            _ = y := mul_one y
        exact hy this
    exact Module.finrank_pos_iff.mpr ⟨1, 0, h1ne⟩
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    push Not at hlt
    interval_cases q
    · omega
    · omega
  have h2A_le : 2 * Module.finrank ℚ A ≤ Module.finrank ℚ (HodgeEndSubalgebra V) := by
    rw [hq]
    calc
      2 * Module.finrank ℚ A = Module.finrank ℚ A * 2 := mul_comm _ _
      _ ≤ Module.finrank ℚ A * q := Nat.mul_le_mul_left _ hq_ge2
  change Module.finrank ℚ (HodgeEndSubalgebra V ⧸ A.toSubmodule) +
      Module.finrank ℚ A = Module.finrank ℚ (HodgeEndSubalgebra V) at hadd
  omega

/-- **Strict-Half Threshold Algebraicity Theorem**:
If a `ℚ`-subalgebra `A ≤ End_HS(V)` (e.g., algebraic correspondences) spans **strictly more than
half** of `End_HS(V)` (`2 * dim_ℚ A > dim_ℚ End_HS(V)`), then **`A = ⊤`**! -/
theorem endSubalgebra_eq_top_of_two_mul_gt {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V))
    (hgt : Module.finrank ℚ (HodgeEndSubalgebra V) < 2 * Module.finrank ℚ A) :
    A = ⊤ := by
  by_contra hne
  have hdef := endSubalgebra_defect_ge_half_of_ne_top hV A hne
  have hadd : Module.finrank ℚ (HodgeEndSubalgebra V ⧸ A.toSubmodule) +
      Module.finrank ℚ A = Module.finrank ℚ (HodgeEndSubalgebra V) :=
    Submodule.finrank_quotient_add_finrank A.toSubmodule
  omega

/-- **Prime-Degree Collapse Theorem (Quadratic / Cubic / Prime-Degree RM K3 Surfaces)**:
If `dim_ℚ End_HS(V) = p` is **prime** (for example, any quadratic Real Multiplication K3 surface
`E = ℚ(√d)` with `p = 2`!), then ANY `ℚ`-subalgebra `A ≤ End_HS(V)` containing even **ONE**
non-scalar endomorphism (`dim_ℚ A ≥ 2`) equals **ALL** of `End_HS(V)` (`A = ⊤`)! -/
theorem endSubalgebra_eq_top_of_prime_dim {k : ℤ} {V : PureHodgeStructure k}
    [Module.Finite ℚ V.carrier]
    (hV : PureHodgeStructure.IsSimple V)
    (hprime : Nat.Prime (Module.finrank ℚ (HodgeEndSubalgebra V)))
    (A : Subalgebra ℚ (HodgeEndSubalgebra V))
    (hge2 : 2 ≤ Module.finrank ℚ A) :
    A = ⊤ := by
  have hdvd := endSubalgebra_finrank_dvd hV A
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · omega
  · have htop : A.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq heq
    exact Subalgebra.toSubmodule_injective htop

end HodgeConjecture.Research
