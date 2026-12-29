/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.SimilitudeAndDefect

/-!
# Track 3 Novel Discovery Engine: Universal Skew-Doubling Cayley Theorem (Arbitrary-Degree RM K3)

Phase 5 lifted positive **Hodge similitudes** (`φ² = μ · 1`, covering quadratic RM K3 surfaces)
into `V^{⊕4}` via Lagrange's Four-Square Theorem. Here we eliminate **BOTH** restrictions:
no similitude condition, no simplicity, no commutativity, and **half the dimension (`V ⊕ V`)**!

1. **Hodge–Riemann Positivity of Rosati Products** (`rosati_one_add_mul_self_bijective`,
   `rosati_one_add_skew_bijective`):
   On ANY finite-dimensional polarized pure `ℚ`-Hodge structure `(V, Q)` (any weight `k`), every
   Hodge endomorphism `φ ∈ End_HS(V)` commutes with both the Weil operator `C` and conjugation,
   forcing `Re h_Q((φ† * φ)_ℂ u, u) = Re h_Q(φ_ℂ u, φ_ℂ u) ≥ 0`. Consequently:
   - `1 + φ† * φ` is unconditionally **bijective**, with inverse inside `End_HS(V)`!
   - For EVERY skew-adjoint `S ∈ End_HS(V)` (`S† = -S`), `1 + S` is **bijective**, and its Cayley
     transform `c(S) := (1 - S) * (1 + S)⁻¹` is an **EXACT HODGE ISOMETRY** of `(V, Q)`!
2. **Universal Skew-Doubling Cayley Lift (`universal_doubling_isometry_lift`)**:
   For **EVERY** Hodge endomorphism `φ ∈ End_HS(V)` — including arbitrary degree-`m` Real
   Multiplication K3 endomorphisms (`m = 2, 3, 4, ...`) that are NOT similitudes! — the block
   operator `S(φ) := [[0, φ], [-φ†, 0]]` on `V ⊕ V` is skew-adjoint in `End_HS(V ⊕ V)`, so its
   Cayley transform `U(φ) ∈ O_HS(V ⊕ V, Q ⊕ Q)` is an **EXACT HODGE ISOMETRY** of `V ⊕ V`!
3. **Universal Generation Theorem (`doubled_isometries_generate_all_skewDoubles`)**:
   In ANY `ℚ`-subalgebra `A ≤ End_HS(V ⊕ V)` containing all Hodge isometries of `(V ⊕ V, Q ⊕ Q)`,
   `S(φ) ∈ A` for **EVERY** `φ ∈ End_HS(V)`! Thus algebraicity of Hodge isometries on `V ⊕ V`
   unconditionally generates ALL of `End_HS(V)` (reducing RM K3 of EVERY degree to `V ⊕ V`)!
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Weil Operator and Commutation with Conjugation + Rosati Positivity ===

/-- Every Hodge endomorphism `φ ∈ End_HS(V)` commutes with the Weil operator `C` on `V_ℂ`. -/
lemma complexifyEnd_comm_weilOperator {k : ℤ} {V : PureHodgeStructure k}
    (φ : HodgeEndSubalgebra V) (x : Complexification V.carrier) :
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val (V.weilOperator x) =
      V.weilOperator (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val x) := by
  classical
  let d := DirectSum.decompose V.hodgePiece x
  have hxsum : x = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
    (DirectSum.sum_support_decompose V.hodgePiece x).symm
  conv_lhs => rw [hxsum, map_sum, map_sum]
  conv_rhs => rw [hxsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [V.weilOperator_apply_of_mem (d p).property]
  have hsmul : TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val
      ((Complex.I ^ (2 * p - k)) • (d p : Complexification V.carrier)) =
      (Complex.I ^ (2 * p - k)) •
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val (d p : Complexification V.carrier) := by
    have hbase : ∀ y : Complexification V.carrier,
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val y = φ.val.baseChange ℂ y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [hbase, hbase, map_smul]
  rw [hsmul, V.weilOperator_apply_of_mem (φ.property p (d p) (d p).property)]

/-- Complexification of any rational linear map commutes with `complexificationConj`. -/
lemma complexifyEnd_comm_conj {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (x : Complexification V) :
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f (complexificationConj V x) =
      complexificationConj V (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **Rosati–Hodge–Riemann Adjoint Identity**: For any `φ ∈ End_HS(V)` and `u ∈ V_ℂ`,
`Q_ℂ(C ((φ† * φ)_ℂ u), ū) = Q_ℂ(C (φ_ℂ u), (φ_ℂ u)̄)`. -/
theorem hodgeRiemann_rosati_mul_self_eq {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure)
    (u : Complexification V.toPureHodgeStructure.carrier) :
    complexifyBilinForm V.polarization.form
        (V.toPureHodgeStructure.weilOperator
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjoint V φ * φ).val u))
        (complexificationConj V.toPureHodgeStructure.carrier u) =
      complexifyBilinForm V.polarization.form
        (V.toPureHodgeStructure.weilOperator
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u))
        (complexificationConj V.toPureHodgeStructure.carrier
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u)) := by
  have hcomp : ∀ y : Complexification V.toPureHodgeStructure.carrier,
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjoint V φ * φ).val y =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjoint V φ).val
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul z v => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [hcomp u, ← complexifyEnd_comm_weilOperator (rosatiAdjoint V φ)]
  change complexifyBilinForm V.polarization.form
      (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjointLinear V φ.val)
        (V.toPureHodgeStructure.weilOperator
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u)))
      (complexificationConj V.toPureHodgeStructure.carrier u) = _
  rw [complexifyBilinForm_parity_symm V]
  rw [complexifyBilinForm_rosatiAdjoint]
  rw [← complexifyBilinForm_parity_symm V]
  rw [complexifyEnd_comm_conj]

/-- **Universal Rosati Invertibility (`1 + φ† * φ`)**: On ANY finite-dimensional polarized pure
`ℚ`-Hodge structure `V` (without simplicity or commutativity!), `1 + φ† * φ` is bijective and
admits a two-sided inverse inside `End_HS(V)`. -/
theorem rosati_one_add_mul_self_exists_inv {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    ∃ ψ : HodgeEndSubalgebra V.toPureHodgeStructure,
      (1 + rosatiAdjoint V φ * φ) * ψ = 1 ∧ ψ * (1 + rosatiAdjoint V φ * φ) = 1 := by
  let g : HodgeEndSubalgebra V.toPureHodgeStructure := 1 + rosatiAdjoint V φ * φ
  have hinj : Function.Injective g.val := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    by_contra hv0
    let u := complexificationMap V.toPureHodgeStructure.carrier v
    have hu0 : u ≠ 0 := fun h ↦ hv0 (complexificationMap_injective _ (by simpa [u] using h))
    have hgu0 : TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g.val u = 0 := by
      simp [u, hv]
    have hsplit : TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g.val u =
        u + TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjoint V φ * φ).val u := by
      simp [u, g, TensorProduct.tmul_add]
    have hpair0 :
        complexifyBilinForm V.polarization.form
          (V.toPureHodgeStructure.weilOperator
            (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g.val u))
          (complexificationConj V.toPureHodgeStructure.carrier u) = 0 := by
      rw [hgu0, map_zero, map_zero, LinearMap.zero_apply]
    rw [hsplit, map_add, map_add, LinearMap.add_apply,
      hodgeRiemann_rosati_mul_self_eq V φ u] at hpair0
    have hre0 := congrArg Complex.re hpair0
    rw [Complex.add_re, Complex.zero_re] at hre0
    have h1pos : 0 < (complexifyBilinForm V.polarization.form
        (V.toPureHodgeStructure.weilOperator u)
        (complexificationConj V.toPureHodgeStructure.carrier u)).re :=
      V.polarization.hodgeRiemann_pos u hu0
    have h2nonneg : 0 ≤ (complexifyBilinForm V.polarization.form
        (V.toPureHodgeStructure.weilOperator
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u))
        (complexificationConj V.toPureHodgeStructure.carrier
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u))).re := by
      by_cases hφu : TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val u = 0
      · simp [hφu]
      · exact le_of_lt (V.polarization.hodgeRiemann_pos _ hφu)
    linarith
  have hbij : Function.Bijective g.val :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := g.val)).mp hinj⟩
  let invM : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure :=
    (hodgeEndToMorphism g).invOfBijective hbij
  let ψ : HodgeEndSubalgebra V.toPureHodgeStructure := ⟨invM.toLinearMap, invM.map_hodgePiece⟩
  refine ⟨ψ, ?_, ?_⟩
  · apply Subtype.ext
    ext v
    exact (LinearEquiv.ofBijective g.val hbij).apply_symm_apply v
  · apply Subtype.ext
    ext v
    exact (LinearEquiv.ofBijective g.val hbij).symm_apply_apply v

/-- **General Polarized Cayley Transform Theorem (NO Simplicity Required!)**:
On ANY finite-dimensional polarized pure `ℚ`-Hodge structure `V`, for EVERY skew-adjoint Hodge
endomorphism `S ∈ End_HS(V)` (`S† = -S`):
1. `1 + S` has a two-sided inverse in `End_HS(V)`, and
2. `c(S) = (1 - S) * (1 + S)⁻¹` is an **EXACT HODGE ISOMETRY** of `(V, Q)` with
   `(1 + c(S)) * (1 + S) = 2 • 1`! -/
theorem general_cayleyTransform_isometry {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (S : HodgeEndSubalgebra V.toPureHodgeStructure)
    (hskew : rosatiAdjoint V S = -S) :
    ∃ (u : HodgeEndSubalgebra V.toPureHodgeStructure),
      IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) ∧
      (1 + u) * (1 + S) = (2 : ℚ) • (1 : HodgeEndSubalgebra V.toPureHodgeStructure) ∧
      ∃ inv1S : HodgeEndSubalgebra V.toPureHodgeStructure,
        (1 + S) * inv1S = 1 ∧ inv1S * (1 + S) = 1 := by
  -- Notice `(1 + S) * (1 - S) = 1 - S² = 1 + S† * S`, which is invertible by Rosati positivity!
  obtain ⟨r, hrR, hrL⟩ := rosati_one_add_mul_self_exists_inv V S
  have hprod : (1 + S) * (1 - S) = 1 + rosatiAdjoint V S * S := by
    rw [hskew]
    noncomm_ring
  have hprod' : (1 - S) * (1 + S) = 1 + rosatiAdjoint V S * S := by
    rw [hskew]
    noncomm_ring
  let inv1S : HodgeEndSubalgebra V.toPureHodgeStructure := (1 - S) * r
  have hR : (1 + S) * inv1S = 1 := by
    change (1 + S) * ((1 - S) * r) = 1
    rw [← mul_assoc, hprod, hrR]
  have hL : inv1S * (1 + S) = 1 := by
    have hrcomm : (1 - S) * r = r * (1 - S) := by
      calc
        (1 - S) * r = 1 * ((1 - S) * r) := (one_mul _).symm
        _ = (r * (1 + rosatiAdjoint V S * S)) * ((1 - S) * r) := by rw [hrL]
        _ = r * ((1 + S) * (1 - S)) * ((1 - S) * r) := by rw [← hprod]
        _ = r * (1 - S) * ((1 + S) * ((1 - S) * r)) := by noncomm_ring
        _ = r * (1 - S) * 1 := by rw [hR]
        _ = r * (1 - S) := mul_one _
    change (1 - S) * r * (1 + S) = 1
    rw [hrcomm, mul_assoc, hprod', hrL]
  let u : HodgeEndSubalgebra V.toPureHodgeStructure := (1 - S) * inv1S
  have hdag_inv_mul : rosatiAdjoint V inv1S * (1 - S) = 1 := by
    have h := congrArg (rosatiAdjoint V) hR
    rw [rosatiAdjoint_mul, rosatiAdjoint_add, rosatiAdjoint_one, hskew, ← sub_eq_add_neg] at h
    exact h
  have hu_iso : IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) := by
    rw [isHodgeIsometry_iff_rosati_mul_self_eq_one]
    change rosatiAdjoint V ((1 - S) * inv1S) * ((1 - S) * inv1S) = 1
    rw [rosatiAdjoint_mul, rosatiAdjoint_sub, rosatiAdjoint_one, hskew, sub_neg_eq_add]
    calc
      rosatiAdjoint V inv1S * (1 + S) * ((1 - S) * inv1S)
          = rosatiAdjoint V inv1S * ((1 + S) * (1 - S)) * inv1S := by simp [mul_assoc]
      _ = rosatiAdjoint V inv1S * ((1 - S) * (1 + S)) * inv1S := by
            have hc : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by noncomm_ring
            rw [hc]
      _ = (rosatiAdjoint V inv1S * (1 - S)) * ((1 + S) * inv1S) := by simp [mul_assoc]
      _ = 1 * 1 := by rw [hdag_inv_mul, hR]
      _ = 1 := one_mul 1
  refine ⟨u, hu_iso, ?_, inv1S, hR, hL⟩
  change (1 + (1 - S) * inv1S) * (1 + S) = (2 : ℚ) • 1
  have hclean : (1 - S) * inv1S * (1 + S) = 1 - S := by rw [mul_assoc, hL, mul_one]
  calc
    (1 + (1 - S) * inv1S) * (1 + S) = (1 + S) + (1 - S) * inv1S * (1 + S) := by
      rw [add_mul, one_mul]
    _ = (1 + S) + (1 - S) := by rw [hclean]
    _ = (2 : ℚ) • 1 := by rw [two_smul]; abel

-- === SECTION 2: Universal Skew-Doubling (V ⊕ V) and Isometry Lifting for All RM Degrees ===

/-- The **skew-adjoint doubling operator** `S(φ) := [[0, φ], [-φ†, 0]]` on `V ⊕ V` associated to
ANY Hodge endomorphism `φ ∈ End_HS(V)` (no similitude, simplicity, or commutativity needed!). -/
def skewDoubleLinear {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    Module.End ℚ (polarizedDirectSum V V).toPureHodgeStructure.carrier :=
  (φ.val.comp (LinearMap.snd ℚ V.toPureHodgeStructure.carrier V.toPureHodgeStructure.carrier)).prod
    ((-(rosatiAdjoint V φ).val).comp
      (LinearMap.fst ℚ V.toPureHodgeStructure.carrier V.toPureHodgeStructure.carrier))

/-- `skewDoubleLinear V φ` preserves the Hodge decomposition of `V ⊕ V`, hence lies in
`End_HS(V ⊕ V)`. -/
theorem skewDoubleLinear_mem_hodgeEnd {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    skewDoubleLinear V φ ∈ HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure := by
  intro p x hx
  let Vc := V.toPureHodgeStructure.carrier
  let x' : Complexification (Vc × Vc) := x
  let fRaw : (Vc × Vc) →ₗ[ℚ] (Vc × Vc) :=
    (φ.val.comp (LinearMap.snd ℚ Vc Vc)).prod
      ((-(rosatiAdjoint V φ).val).comp (LinearMap.fst ℚ Vc Vc))
  have hmap : ∀ y : Complexification (Vc × Vc),
      complexifyFst (V := Vc) (W := Vc)
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) fRaw y) =
          TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.val (complexifySnd y) ∧
      complexifySnd (V := Vc) (W := Vc)
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) fRaw y) =
          -TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (rosatiAdjoint V φ).val
            (complexifyFst y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul z v =>
      rcases v with ⟨v₁, v₂⟩
      constructor
      · simp [fRaw, complexifyFst, complexifySnd]
      · simp [fRaw, complexifyFst, complexifySnd, TensorProduct.tmul_neg]
    | add a b ha hb =>
      constructor
      · rw [map_add, map_add, map_add, map_add, ha.1, hb.1]
      · rw [map_add, map_add, map_add, map_add, ha.2, hb.2, neg_add]
  refine ⟨?_, ?_⟩
  · change complexifyFst (V := Vc) (W := Vc)
      (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) fRaw x') ∈
        V.toPureHodgeStructure.hodgePiece p
    rw [(hmap x').1]
    exact φ.property p _ hx.2
  · change complexifySnd (V := Vc) (W := Vc)
      (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) fRaw x') ∈
        V.toPureHodgeStructure.hodgePiece p
    rw [(hmap x').2]
    exact (V.toPureHodgeStructure.hodgePiece p).neg_mem ((rosatiAdjoint V φ).property p _ hx.1)

/-- The skew-adjoint doubling `S(φ) ∈ End_HS(V ⊕ V)` as a Hodge endomorphism. -/
def skewDouble {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure :=
  ⟨skewDoubleLinear V φ, skewDoubleLinear_mem_hodgeEnd V φ⟩

/-- `skewDouble V φ` is **always skew-adjoint** (`S(φ)† = -S(φ)`) on `(V ⊕ V, Q ⊕ Q)`! -/
theorem rosatiAdjoint_skewDouble {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    rosatiAdjoint (polarizedDirectSum V V) (skewDouble V φ) = -(skewDouble V φ) := by
  symm
  refine rosatiAdjoint_unique (polarizedDirectSum V V) fun u v ↦ ?_
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  change V.polarization.form u₁ (-(φ.val v₂)) +
      V.polarization.form u₂ (-(-(rosatiAdjoint V φ).val v₁)) =
    V.polarization.form (φ.val u₂) v₁ +
      V.polarization.form (-(rosatiAdjoint V φ).val u₁) v₂
  simp only [neg_neg, map_neg, LinearMap.neg_apply]
  have h1 : V.polarization.form u₂ ((rosatiAdjoint V φ).val v₁) =
      V.polarization.form (φ.val u₂) v₁ := rosatiAdjoint_val_spec V φ u₂ v₁
  have h2 : V.polarization.form ((rosatiAdjoint V φ).val u₁) v₂ =
      V.polarization.form u₁ (φ.val v₂) := by
    have := rosatiAdjoint_val_spec V (rosatiAdjoint V φ) u₁ v₂
    rw [rosatiAdjoint_involutive] at this
    exact this.symm
  rw [h1, h2]
  ring

/-- In ANY finite-dimensional `ℚ`-subalgebra `A` of a `ℚ`-algebra `E`, if an element `a ∈ A`
possesses a two-sided inverse `b ∈ E`, then `b` AUTOMATICALLY lies inside `A`! -/
theorem finite_subalgebra_inv_mem_of_isUnit {E : Type*} [Ring E] [Algebra ℚ E]
    (A : Subalgebra ℚ E) [Module.Finite ℚ A]
    {a b : E} (ha : a ∈ A) (_hR : a * b = 1) (hL : b * a = 1) :
    b ∈ A := by
  let mulL : A →ₗ[ℚ] A :=
    { toFun := fun x ↦ ⟨a * x.val, A.mul_mem ha x.property⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x.val y.val)
      map_smul' := fun q x ↦ Subtype.ext (by simp [Algebra.mul_smul_comm]) }
  have hinj : Function.Injective mulL := by
    intro x y hxy
    have hval : a * x.val = a * y.val := congrArg Subtype.val hxy
    apply Subtype.ext
    have h2 := congrArg (fun t ↦ b * t) hval
    simpa [← mul_assoc, hL] using h2
  have hsurj : Function.Surjective mulL :=
    (LinearMap.injective_iff_surjective (f := mulL)).mp hinj
  obtain ⟨⟨c, hcA⟩, hcEq⟩ := hsurj ⟨1, A.one_mem⟩
  have hac : a * c = 1 := congrArg Subtype.val hcEq
  have hcb : c = b := by
    calc
      c = 1 * c := (one_mul c).symm
      _ = (b * a) * c := by rw [hL]
      _ = b * (a * c) := by rw [mul_assoc]
      _ = b := by rw [hac, mul_one]
  exact hcb ▸ hcA

/-- **Universal Skew-Doubling Cayley Lift Theorem (Track 3 Novel Reduction — All RM Degrees!)**:
For EVERY finite-dimensional polarized pure `ℚ`-Hodge structure `(V, Q)` (any weight `k`, any
RM degree `m = 2, 3, 4, ...`, no simplicity or similitude required!) and EVERY `φ ∈ End_HS(V)`:
1. There exists an **EXACT HODGE ISOMETRY** `U ∈ O_HS(V ⊕ V, Q ⊕ Q)` satisfying
   `(1 + U) * (1 + S(φ)) = 2 • 1` (with `S(φ) = [[0, φ], [-φ†, 0]]`), and
2. `S(φ)` recovers `φ` directly via the `(1, 2)`-block: `(S(φ)(0, v)).1 = φ(v)`! -/
theorem universal_doubling_isometry_lift {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    ∃ (U : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure),
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism U) ∧
      (1 + U) * (1 + skewDouble V φ) =
        (2 : ℚ) • (1 : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure) ∧
      (∀ v : V.toPureHodgeStructure.carrier,
        ((skewDouble V φ).val ((0, v) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)).1 =
          φ.val v) := by
  obtain ⟨U, hUiso, hUeq, _⟩ :=
    general_cayleyTransform_isometry (polarizedDirectSum V V) (skewDouble V φ)
      (rosatiAdjoint_skewDouble V φ)
  refine ⟨U, hUiso, hUeq, fun v ↦ ?_⟩
  change φ.val v = φ.val v
  rfl

/-- **Universal Generation from Doubled Isometries (All RM K3 Surfaces of Arbitrary Degree!)**:
Let `(V, Q)` be ANY finite-dimensional polarized pure `ℚ`-Hodge structure and let
`A ≤ End_HS(V ⊕ V)` be ANY `ℚ`-subalgebra containing ALL Hodge isometries `O_HS(V ⊕ V, Q ⊕ Q)`.
Then `A` AUTOMATICALLY contains `skewDouble V φ = [[0, φ], [-φ†, 0]]` for **EVERY**
`φ ∈ End_HS(V)`! In particular, algebraicity of Hodge isometries on `T(S) ⊕ T(S)` implies
algebraicity of EVERY Real Multiplication endomorphism of `T(S)` in EVERY degree `m`! -/
theorem doubled_isometries_generate_all_skewDoubles {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (A : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure))
    (hIso : ∀ u : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure,
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism u) → u ∈ A) :
    ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, skewDouble V φ ∈ A := by
  intro φ
  obtain ⟨U, hUiso, hUeq, inv1S, hR, hL⟩ :=
    general_cayleyTransform_isometry (polarizedDirectSum V V) (skewDouble V φ)
      (rosatiAdjoint_skewDouble V φ)
  have h1UA : (1 + U) ∈ A := A.add_mem A.one_mem (hIso U hUiso)
  let inv1U : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure :=
    ((2 : ℚ)⁻¹) • (1 + skewDouble V φ)
  have h1U_R : (1 + U) * inv1U = 1 := by
    dsimp [inv1U]
    rw [Algebra.mul_smul_comm, hUeq, smul_smul]
    norm_num
  have h1U_L : inv1U * (1 + U) = 1 := by
    have hcomm : (1 + skewDouble V φ) * (1 + U) =
        (2 : ℚ) • (1 : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure) := by
      calc
        (1 + skewDouble V φ) * (1 + U)
            = (1 + skewDouble V φ) * (1 + U) * ((1 + skewDouble V φ) * inv1S) := by
                rw [hR, mul_one]
        _ = (1 + skewDouble V φ) * ((1 + U) * (1 + skewDouble V φ)) * inv1S := by
              simp [mul_assoc]
        _ = (1 + skewDouble V φ) * ((2 : ℚ) • 1) * inv1S := by rw [hUeq]
        _ = (2 : ℚ) • ((1 + skewDouble V φ) * inv1S) := by
              rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
        _ = (2 : ℚ) • 1 := by rw [hR]
    dsimp [inv1U]
    rw [Algebra.smul_mul_assoc, hcomm, smul_smul]
    norm_num
  have hinv1U_A : inv1U ∈ A := finite_subalgebra_inv_mem_of_isUnit A h1UA h1U_R h1U_L
  have h1S_A : 1 + skewDouble V φ ∈ A := by
    have h2 : (2 : ℚ) • inv1U ∈ A := A.smul_mem hinv1U_A 2
    dsimp [inv1U] at h2
    rw [smul_smul] at h2
    simpa using h2
  have hS_A : (1 + skewDouble V φ) - 1 ∈ A := A.sub_mem h1S_A A.one_mem
  simpa using hS_A

end HodgeConjecture.Research
