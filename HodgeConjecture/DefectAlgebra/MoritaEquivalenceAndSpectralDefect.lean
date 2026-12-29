/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.DoubleCommutantAndMoritaDefect

/-!
# Phase 47A: General Morita Ideal Equivalence, Künneth Central/Bridgeable Decomposition & Multi-Layer
# Geometric Coniveau Spectral Tower

This module extends the abstract star-algebra theory in `HodgeConjecture/DefectAlgebra/` without adding
any new `structure` (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`) via three deep
structural theorems:

1. **Section 1 — General Full-Corner Morita Theorem Without Two-Sidedness Hypotheses**:
   - For every full `⋆`-idempotent `p ∈ A.hdgSub` (`A.centralSupport p = 1`, i.e., `1 ∈ A · p · A`),
     the maps `J ↦ cornerTwoSidedIdeal p J` (`p J p`) and `K ↦ liftCornerTwoSidedIdeal p K` (`A K A`)
     form an order-preserving exact bijection between two-sided ideals of `A.hdgSub` and `(A.corner p).hdgSub`
     (`fullCorner_twoSidedIdeal_bijection`).
   - Central `⋆`-idempotents (`z ↦ p z p`) and minimal central `⋆`-idempotents (Artin–Wedderburn
     simple factors) are preserved bijectively in the full corner (`fullCorner_centralIdempotent_bijection`,
     `fullCorner_minimalCentralIdempotent_iff`).
   - For a general (non-two-sided!) `R`, `p * z_Ph(A) * p ≤ z_Ph(p A p)` always holds in the full corner;
     exact equality `z_Ph(p A p) = p * z_Ph(A) * p` holds **if and only if**
     `A · (p R p) · A = A · R · A`
     (`fullCorner_centralPhantom_eq_iff_fullSupport`).
2. **Section 2 — Künneth Tensor Product `A ⊗_ℚ B` Central vs. Bridgeable Decomposition**:
   - `tensorProd_centralPhantomIdempotent_eq`: `z_Ph(A ⊗ B) = z_Ph(A) ⊗ z_Ph(B)` and
     `tr(z_Ph(A ⊗ B)) = tr(z_Ph(A)) · tr(z_Ph(B))`.
   - `tensorProd_centralPhantom_iff`: `z_Ph(A ⊗ B) = 0 ↔ z_Ph(A) = 0 ∨ z_Ph(B) = 0`.
   - `tensorProd_bridgeablePhantom_eq`:
     `e_br(A ⊗ B) = e_br(A) ⊗ z_Ph(B) + z_Ph(A) ⊗ e_br(B) + e_br(A) ⊗ e_br(B)`.
   - `matrix2_tensor_purePhantom_bridgeable_witness`: In the concrete `M₂(ℚ) ⊗ ℚ_Ph` model,
     `z_Ph = 0`, `e_br = e_Ph ≠ 0`, `tr(e_br) = 1` (central phantom × pure bridgeable phantom
     = pure bridgeable phantom!).
3. **Section 3 — Arbitrary `m`-Layer Geometric Coniveau Spectral Tower**:
   - `geomConiveauLevelRightIdeal e c`: The right ideals `smoothConiveauSubspace c (2 * m) m`
     inside the genuine `2m`-fold `geometricConiveauStarAlgebra e` (`⊤` for `c = 0`,
     `A.rightIdeal` for `c = 1`, `≤ primConiveauAlgRightIdeal e` for `c ≥ m - 1`).
   - `geometric_multiLayer_coniveau_spectral_decomp`: Pairwise orthogonal `⋆`-projectors
     `Δ_0, …, Δ_{m-1}, p_m` (`Δ_0 = e_Ph`, `(∑ j, Δ_j) + p_m = 1`, `tr(1) = (∑ tr Δ_j) + tr p_m`).
   - `geometric_multiLayer_trace_decomposition` & `geometric_starPositive_phantom_trace_bound`:
     Spectral trace decomposition for self-adjoint operators and phantom trace bound for `⋆`-positive operators.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix TensorProduct

universe u

-- === SECTION 1: General Full-Corner Morita Ideal & Wedderburn Equivalence Without Two-Sidedness ===

namespace ConiveauStarAlgebra

section GeneralFullCornerMorita

variable (A : ConiveauStarAlgebra.{u})

/-- Restriction of a submodule `J` of `A.hdgSub` to the corner `p A p` (`{x ∈ pAp | x ∈ J}`). -/
def cornerIdeal (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (J : Submodule ℚ A.hdgSub) : Submodule ℚ (A.corner p hp_sq hp_star).hdgSub where
  carrier := {x | (⟨x.val.val, x.prop⟩ : A.hdgSub) ∈ J}
  add_mem' {_ _} hx hy := Submodule.add_mem J hx hy
  zero_mem' := Submodule.zero_mem J
  smul_mem' q {_} hx := Submodule.smul_mem J q hx

/-- Two-sided ideal `A · K · A` generated in `A.hdgSub` by a submodule `K` of `p A p`. -/
def liftCornerTwoSidedIdeal (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (K : Submodule ℚ (A.corner p hp_sq hp_star).hdgSub) : Submodule ℚ A.hdgSub :=
  Submodule.span ℚ
    {y : A.hdgSub | ∃ (a b : A.hdgSub) (k : (A.corner p hp_sq hp_star).hdgSub),
      k ∈ K ∧ y = a * ⟨k.val.val, k.prop⟩ * b}

/-- Compresses an element `a ∈ A.hdgSub` into the corner `p * a * p ∈ (A.corner p).hdgSub`. -/
def cornerCompress (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (a : A.hdgSub) : (A.corner p hp_sq hp_star).hdgSub :=
  ⟨⟨(p * a * p).val, by
    have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
    change p.val * (p.val * a.val * p.val) * p.val = p.val * a.val * p.val
    calc p.val * (p.val * a.val * p.val) * p.val
        = (p.val * p.val) * a.val * (p.val * p.val) := by simp only [mul_assoc]
      _ = p.val * a.val * p.val := by rw [hpp]⟩,
    (p * a * p).prop⟩

private lemma cornerCompress_val (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (a : A.hdgSub) :
    (⟨(A.cornerCompress p hp_sq hp_star a).val.val,
      (A.cornerCompress p hp_sq hp_star a).prop⟩ : A.hdgSub) = p * a * p := rfl

private lemma cornerCompress_zero (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p) :
    A.cornerCompress p hp_sq hp_star 0 = 0 := by
  apply Subtype.ext; apply Subtype.ext
  change (p * 0 * p).val = (0 : A.carrier)
  rw [mul_zero, zero_mul]; rfl

private lemma cornerElem_mul_p (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (x : (A.corner p hp_sq hp_star).hdgSub) :
    (⟨x.val.val, x.prop⟩ : A.hdgSub) * p = ⟨x.val.val, x.prop⟩ := by
  apply Subtype.ext
  have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
  change x.val.val * p.val = x.val.val
  calc x.val.val * p.val = (p.val * x.val.val * p.val) * p.val := by rw [x.val.prop]
    _ = p.val * x.val.val * (p.val * p.val) := by simp only [mul_assoc]
    _ = x.val.val := by rw [hpp, x.val.prop]

private lemma p_mul_cornerElem (p : A.hdgSub) (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (x : (A.corner p hp_sq hp_star).hdgSub) :
    p * (⟨x.val.val, x.prop⟩ : A.hdgSub) = ⟨x.val.val, x.prop⟩ := by
  apply Subtype.ext
  have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
  change p.val * x.val.val = x.val.val
  calc p.val * x.val.val = p.val * (p.val * x.val.val * p.val) := by rw [x.val.prop]
    _ = (p.val * p.val) * x.val.val * p.val := by simp only [mul_assoc]
    _ = x.val.val := by rw [hpp, x.val.prop]

lemma liftCornerTwoSidedIdeal_mul_right (p : A.hdgSub) (hp_sq : p * p = p)
    (hp_star : A.hdgStar p = p) (K : Submodule ℚ (A.corner p hp_sq hp_star).hdgSub)
    {y : A.hdgSub} (c : A.hdgSub) (hy : y ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K) :
    y * c ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K := by
  refine Submodule.span_induction
    (p := fun w _ ↦ w * c ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, b, k, hk, rfl⟩
    rw [mul_assoc]
    exact Submodule.subset_span ⟨a, b * c, k, hk, rfl⟩
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu

lemma liftCornerTwoSidedIdeal_mul_left (p : A.hdgSub) (hp_sq : p * p = p)
    (hp_star : A.hdgStar p = p) (K : Submodule ℚ (A.corner p hp_sq hp_star).hdgSub)
    (c : A.hdgSub) {y : A.hdgSub} (hy : y ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K) :
    c * y ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K := by
  refine Submodule.span_induction
    (p := fun w _ ↦ c * w ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, b, k, hk, rfl⟩
    rw [← mul_assoc, ← mul_assoc]
    exact Submodule.subset_span ⟨c * a, b, k, hk, rfl⟩
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu

/-- **FULL-CORNER TWO-SIDED IDEAL MORITA BIJECTION (`fullCorner_twoSidedIdeal_bijection`)**:
WITHOUT any two-sidedness assumption, for every full `⋆`-idempotent `p` (`A.centralSupport p = 1`):
1. If `J` is a two-sided ideal, then `cornerIdeal p J` is a two-sided ideal in `p A p` and `A (p J p) A = J`;
2. If `K` is a two-sided ideal in `p A p`, then `p (A K A) p = K`;
3. `J ↦ p J p` and `K ↦ A K A` are order-preserving mutually inverse bijections! -/
theorem fullCorner_twoSidedIdeal_bijection (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) :
    let Ap := A.corner p hp_sq hp_star
    (∀ (J : Submodule ℚ A.hdgSub),
      (∀ {x} (a : A.hdgSub), x ∈ J → x * a ∈ J) →
      (∀ (a : A.hdgSub) {x}, x ∈ J → a * x ∈ J) →
      (∀ {x : Ap.hdgSub} (a : Ap.hdgSub),
        x ∈ A.cornerIdeal p hp_sq hp_star J → x * a ∈ A.cornerIdeal p hp_sq hp_star J) ∧
      (∀ (a : Ap.hdgSub) {x : Ap.hdgSub},
        x ∈ A.cornerIdeal p hp_sq hp_star J → a * x ∈ A.cornerIdeal p hp_sq hp_star J) ∧
      A.liftCornerTwoSidedIdeal p hp_sq hp_star (A.cornerIdeal p hp_sq hp_star J) = J) ∧
    (∀ (K : Submodule ℚ Ap.hdgSub),
      (∀ {x : Ap.hdgSub} (a : Ap.hdgSub), x ∈ K → x * a ∈ K) →
      (∀ (a : Ap.hdgSub) {x : Ap.hdgSub}, x ∈ K → a * x ∈ K) →
      A.cornerIdeal p hp_sq hp_star (A.liftCornerTwoSidedIdeal p hp_sq hp_star K) = K) := by
  intro Ap
  have h1_mem : (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p :=
    (A.centralSupport_spec p).2.2.2.mp hfull
  constructor
  · intro J hJr hJl
    have hcR : ∀ {x : Ap.hdgSub} (a : Ap.hdgSub),
        x ∈ A.cornerIdeal p hp_sq hp_star J → x * a ∈ A.cornerIdeal p hp_sq hp_star J :=
      fun {x} a hx ↦ hJr ⟨a.val.val, a.prop⟩ hx
    have hcL : ∀ (a : Ap.hdgSub) {x : Ap.hdgSub},
        x ∈ A.cornerIdeal p hp_sq hp_star J → a * x ∈ A.cornerIdeal p hp_sq hp_star J :=
      fun a {x} hx ↦ hJl ⟨a.val.val, a.prop⟩ hx
    have hEq : A.liftCornerTwoSidedIdeal p hp_sq hp_star (A.cornerIdeal p hp_sq hp_star J) = J := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, b, k, hk, rfl⟩
        exact hJr b (hJl a hk)
      · intro x hx
        have hstep1 : ∀ u ∈ A.twoSidedIdealGenerated p, ∀ v ∈ A.twoSidedIdealGenerated p,
            u * x * v ∈
              A.liftCornerTwoSidedIdeal p hp_sq hp_star (A.cornerIdeal p hp_sq hp_star J) := by
          intro u hu
          refine Submodule.span_induction
            (p := fun u0 _ ↦ ∀ v ∈ A.twoSidedIdealGenerated p,
              u0 * x * v ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star
                (A.cornerIdeal p hp_sq hp_star J)) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨a₁, b₁, rfl⟩ v hv
            refine Submodule.span_induction
              (p := fun v0 _ ↦ (a₁ * p * b₁) * x * v0 ∈
                A.liftCornerTwoSidedIdeal p hp_sq hp_star
                  (A.cornerIdeal p hp_sq hp_star J)) ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨a₂, b₂, rfl⟩
              let k : Ap.hdgSub := A.cornerCompress p hp_sq hp_star (b₁ * x * a₂)
              have hk : k ∈ A.cornerIdeal p hp_sq hp_star J := by
                change p * (b₁ * x * a₂) * p ∈ J
                exact hJr p (hJl p (hJr a₂ (hJl b₁ hx)))
              have heq : (a₁ * p * b₁) * x * (a₂ * p * b₂) =
                  a₁ * ⟨k.val.val, k.prop⟩ * b₂ := by
                rw [A.cornerCompress_val]
                simp only [mul_assoc]
              rw [heq]
              exact Submodule.subset_span ⟨a₁, b₂, k, hk, rfl⟩
            · rw [mul_zero]; exact Submodule.zero_mem _
            · intro w₁ w₂ _ _ hw₁ hw₂; rw [mul_add]; exact Submodule.add_mem _ hw₁ hw₂
            · intro q w _ hw; rw [mul_smul_comm]; exact Submodule.smul_mem _ q hw
          · intro v _; rw [zero_mul, zero_mul]; exact Submodule.zero_mem _
          · intro u₁ u₂ _ _ hu₁ hu₂ v hv
            rw [add_mul, add_mul]; exact Submodule.add_mem _ (hu₁ v hv) (hu₂ v hv)
          · intro q u0 _ hu0 v hv
            rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ q (hu0 v hv)
        have h1x1 := hstep1 1 h1_mem 1 h1_mem
        simpa only [one_mul, mul_one] using h1x1
    exact ⟨hcR, hcL, hEq⟩
  · intro K hKr hKl
    apply le_antisymm
    · intro x hx
      have hgen : ∀ y ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K,
          A.cornerCompress p hp_sq hp_star y ∈ K := by
        intro y hy
        refine Submodule.span_induction
          (p := fun w _ ↦ A.cornerCompress p hp_sq hp_star w ∈ K) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a, b, k, hk, rfl⟩
          have heq : A.cornerCompress p hp_sq hp_star (a * ⟨k.val.val, k.prop⟩ * b) =
              A.cornerCompress p hp_sq hp_star a * k * A.cornerCompress p hp_sq hp_star b := by
            apply Subtype.ext; apply Subtype.ext
            change (p * (a * ⟨k.val.val, k.prop⟩ * b) * p).val =
              ((p * a * p) * ⟨k.val.val, k.prop⟩ * (p * b * p)).val
            congr 1
            calc p * (a * ⟨k.val.val, k.prop⟩ * b) * p
                = p * a * (p * ⟨k.val.val, k.prop⟩ * p) * b * p := by
                  rw [A.p_mul_cornerElem p hp_sq hp_star k,
                    A.cornerElem_mul_p p hp_sq hp_star k]
                  simp only [mul_assoc]
              _ = (p * a * p) * ⟨k.val.val, k.prop⟩ * (p * b * p) := by
                  simp only [mul_assoc]
          rw [heq]
          exact hKr _ (hKl _ hk)
        · rw [A.cornerCompress_zero p hp_sq hp_star]; exact Submodule.zero_mem K
        · intro u v _ _ hu hv
          have hadd : A.cornerCompress p hp_sq hp_star (u + v) =
              A.cornerCompress p hp_sq hp_star u + A.cornerCompress p hp_sq hp_star v := by
            apply Subtype.ext; apply Subtype.ext
            change (p * (u + v) * p).val = (p * u * p).val + (p * v * p).val
            rw [mul_add, add_mul]; rfl
          rw [hadd]; exact Submodule.add_mem K hu hv
        · intro q u _ hu
          have hsm : A.cornerCompress p hp_sq hp_star (q • u) =
              q • A.cornerCompress p hp_sq hp_star u := by
            apply Subtype.ext; apply Subtype.ext
            change (p * (q • u) * p).val = q • (p * u * p).val
            rw [mul_smul_comm, smul_mul_assoc]; rfl
          rw [hsm]; exact Submodule.smul_mem K q hu
      have hcx := hgen ⟨x.val.val, x.prop⟩ hx
      have hxeq : A.cornerCompress p hp_sq hp_star ⟨x.val.val, x.prop⟩ = x := by
        apply Subtype.ext; apply Subtype.ext
        exact x.val.prop
      rwa [hxeq] at hcx
    · intro x hx
      change (⟨x.val.val, x.prop⟩ : A.hdgSub) ∈ A.liftCornerTwoSidedIdeal p hp_sq hp_star K
      exact Submodule.subset_span ⟨1, 1, x, hx, by simp⟩

/-- **FULL-CORNER CENTRAL `⋆`-IDEMPOTENT & WEDDERBURN BIJECTION
(`fullCorner_centralIdempotent_bijection`)**:
For every full `⋆`-idempotent `p` (`A.centralSupport p = 1`), `z ↦ p * z * p`:
1. Sends every central `⋆`-idempotent in `A` to a central `⋆`-idempotent in `p A p`;
2. Preserves `0, 1`, multiplication, and orthogonality;
3. Is injective and surjective (every central `⋆`-idempotent in `p A p` arises from a unique `z`)! -/
theorem fullCorner_centralIdempotent_bijection (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) :
    let Ap := A.corner p hp_sq hp_star
    let φ : A.hdgSub → Ap.hdgSub := A.cornerCompress p hp_sq hp_star
    (∀ z : A.hdgSub, A.IsCentralStarIdempotent z → Ap.IsCentralStarIdempotent (φ z)) ∧
    (∀ z₁ z₂ : A.hdgSub, A.IsCentralStarIdempotent z₁ → A.IsCentralStarIdempotent z₂ →
      φ (z₁ * z₂) = φ z₁ * φ z₂) ∧
    (∀ z₁ z₂ : A.hdgSub, A.IsCentralStarIdempotent z₁ → A.IsCentralStarIdempotent z₂ →
      φ z₁ = φ z₂ → z₁ = z₂) ∧
    (∀ w : Ap.hdgSub, Ap.IsCentralStarIdempotent w →
      ∃ z : A.hdgSub, A.IsCentralStarIdempotent z ∧ φ z = w) := by
  intro Ap φ
  have hbij := A.fullCorner_twoSidedIdeal_bijection p hp_sq hp_star hfull
  have hφ_cent_val : ∀ z : A.hdgSub, (∀ a : A.hdgSub, a * z = z * a) →
      (⟨(φ z).val.val, (φ z).prop⟩ : A.hdgSub) = p * z := fun z hz ↦ by
    rw [A.cornerCompress_val, mul_assoc, ← hz p, ← mul_assoc, hp_sq]
  have hmap : ∀ z : A.hdgSub, A.IsCentralStarIdempotent z → Ap.IsCentralStarIdempotent (φ z) := by
    rintro z ⟨hz_st, hz_sq, hz_c⟩
    have hval : (⟨(φ z).val.val, (φ z).prop⟩ : A.hdgSub) = p * z := hφ_cent_val z hz_c
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      change A.starOp (φ z).val.val = (φ z).val.val
      have h : A.hdgStar (p * z) = p * z := by rw [A.hdgStar_mul, hp_star, hz_st, hz_c p]
      have hv : (φ z).val.val = (p * z).val := congrArg Subtype.val hval
      rw [hv]; exact congrArg Subtype.val h
    · apply Subtype.ext; apply Subtype.ext
      have hv : (φ z).val.val = (p * z).val := congrArg Subtype.val hval
      change (φ z).val.val * (φ z).val.val = (φ z).val.val
      rw [hv]
      have h : (p * z) * (p * z) = p * z := by
        calc (p * z) * (p * z) = p * (z * p) * z := by simp only [mul_assoc]
          _ = (p * p) * (z * z) := by rw [← hz_c p]; simp only [mul_assoc]
          _ = p * z := by rw [hp_sq, hz_sq]
      exact congrArg Subtype.val h
    · intro x
      apply Subtype.ext; apply Subtype.ext
      have hv : (φ z).val.val = (p * z).val := congrArg Subtype.val hval
      change x.val.val * (φ z).val.val = (φ z).val.val * x.val.val
      rw [hv]
      have hxp : (⟨x.val.val, x.prop⟩ : A.hdgSub) * p = ⟨x.val.val, x.prop⟩ :=
        A.cornerElem_mul_p p hp_sq hp_star x
      have hpx : p * (⟨x.val.val, x.prop⟩ : A.hdgSub) = ⟨x.val.val, x.prop⟩ :=
        A.p_mul_cornerElem p hp_sq hp_star x
      have h : (⟨x.val.val, x.prop⟩ : A.hdgSub) * (p * z) =
          (p * z) * ⟨x.val.val, x.prop⟩ := by
        calc (⟨x.val.val, x.prop⟩ : A.hdgSub) * (p * z)
            = ((⟨x.val.val, x.prop⟩ : A.hdgSub) * p) * z := by rw [mul_assoc]
          _ = (⟨x.val.val, x.prop⟩ : A.hdgSub) * z := by rw [hxp]
          _ = z * ⟨x.val.val, x.prop⟩ := hz_c _
          _ = z * (p * ⟨x.val.val, x.prop⟩) := by rw [hpx]
          _ = (z * p) * ⟨x.val.val, x.prop⟩ := by rw [mul_assoc]
          _ = (p * z) * ⟨x.val.val, x.prop⟩ := by rw [← hz_c p]
      exact congrArg Subtype.val h
  have hmul : ∀ z₁ z₂ : A.hdgSub, A.IsCentralStarIdempotent z₁ → A.IsCentralStarIdempotent z₂ →
      φ (z₁ * z₂) = φ z₁ * φ z₂ := by
    rintro z₁ z₂ ⟨_, _, hz₁_c⟩ ⟨_, _, hz₂_c⟩
    have hz12_c : ∀ a : A.hdgSub, a * (z₁ * z₂) = (z₁ * z₂) * a := fun a ↦ by
      rw [← mul_assoc, hz₁_c a, mul_assoc, hz₂_c a, ← mul_assoc]
    apply Subtype.ext; apply Subtype.ext
    have h1 : (φ (z₁ * z₂)).val.val = (p * (z₁ * z₂)).val :=
      congrArg Subtype.val (hφ_cent_val (z₁ * z₂) hz12_c)
    have h2 : (φ z₁).val.val = (p * z₁).val := congrArg Subtype.val (hφ_cent_val z₁ hz₁_c)
    have h3 : (φ z₂).val.val = (p * z₂).val := congrArg Subtype.val (hφ_cent_val z₂ hz₂_c)
    change (φ (z₁ * z₂)).val.val = (φ z₁).val.val * (φ z₂).val.val
    rw [h1, h2, h3]
    have h : p * (z₁ * z₂) = (p * z₁) * (p * z₂) := by
      calc p * (z₁ * z₂) = (p * p) * z₁ * z₂ := by rw [hp_sq, mul_assoc]
        _ = p * (p * z₁) * z₂ := by simp only [mul_assoc]
        _ = p * (z₁ * p) * z₂ := by rw [hz₁_c p]
        _ = (p * z₁) * (p * z₂) := by simp only [mul_assoc]
    exact congrArg Subtype.val h
  have hideal_eq : ∀ z : A.hdgSub, A.IsCentralStarIdempotent z →
      A.cornerIdeal p hp_sq hp_star (A.centralIdeal z) = Ap.centralIdeal (φ z) := by
    intro z hz
    ext x
    change z * (⟨x.val.val, x.prop⟩ : A.hdgSub) = ⟨x.val.val, x.prop⟩ ↔ φ z * x = x
    have hv : (⟨(φ z).val.val, (φ z).prop⟩ : A.hdgSub) = p * z := hφ_cent_val z hz.2.2
    have hpx : p * (⟨x.val.val, x.prop⟩ : A.hdgSub) = ⟨x.val.val, x.prop⟩ :=
      A.p_mul_cornerElem p hp_sq hp_star x
    constructor
    · intro hzx
      apply Subtype.ext; apply Subtype.ext
      change (φ z).val.val * x.val.val = x.val.val
      have h : (⟨(φ z).val.val, (φ z).prop⟩ : A.hdgSub) * ⟨x.val.val, x.prop⟩ =
          ⟨x.val.val, x.prop⟩ := by
        rw [hv, mul_assoc, hzx, hpx]
      exact congrArg Subtype.val h
    · intro hφx
      have h : (p * z) * (⟨x.val.val, x.prop⟩ : A.hdgSub) = ⟨x.val.val, x.prop⟩ := by
        rw [← hv]; exact Subtype.ext (congrArg (fun u : Ap.hdgSub ↦ u.val.val) hφx)
      calc z * (⟨x.val.val, x.prop⟩ : A.hdgSub)
          = z * (p * ⟨x.val.val, x.prop⟩) := by rw [hpx]
        _ = (z * p) * ⟨x.val.val, x.prop⟩ := by rw [← mul_assoc]
        _ = (p * z) * ⟨x.val.val, x.prop⟩ := by rw [← hz.2.2 p]
        _ = ⟨x.val.val, x.prop⟩ := h
  have hinj : ∀ z₁ z₂ : A.hdgSub, A.IsCentralStarIdempotent z₁ → A.IsCentralStarIdempotent z₂ →
      φ z₁ = φ z₂ → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ heq
    have hc1 := hideal_eq z₁ hz₁
    have hc2 := hideal_eq z₂ hz₂
    rw [heq] at hc1
    have hI : A.centralIdeal z₁ = A.centralIdeal z₂ := by
      have h1 := (hbij.1 (A.centralIdeal z₁) (A.centralIdeal_mul_right)
        (A.centralIdeal_mul_left hz₁)).2.2
      have h2 := (hbij.1 (A.centralIdeal z₂) (A.centralIdeal_mul_right)
        (A.centralIdeal_mul_left hz₂)).2.2
      rw [← h1, ← h2, hc1, hc2]
    have h1 : z₁ = A.rightIdealProj (A.centralIdeal z₁) A.centralIdeal_mul_right :=
      (A.centralIdeal_proj_eq hz₁).symm
    have h2 : z₂ = A.rightIdealProj (A.centralIdeal z₂) A.centralIdeal_mul_right :=
      (A.centralIdeal_proj_eq hz₂).symm
    have hspec2 := A.rightIdealProj_spec (A.centralIdeal z₂) A.centralIdeal_mul_right
    have huniq := hspec2.2.2.2.2.2.2 z₁ hz₁.1 hz₁.2.1 (fun x ↦ by
      rw [← hI]
      exact (A.rightIdealProj_spec (A.centralIdeal z₁) A.centralIdeal_mul_right).2.2.2.2.1 x
        |>.trans (by rw [A.centralIdeal_proj_eq hz₁]))
    exact huniq.trans h2.symm
  have hsurj : ∀ w : Ap.hdgSub, Ap.IsCentralStarIdempotent w →
      ∃ z : A.hdgSub, A.IsCentralStarIdempotent z ∧ φ z = w := by
    intro w hw
    let K : Submodule ℚ Ap.hdgSub := Ap.centralIdeal w
    let J : Submodule ℚ A.hdgSub := A.liftCornerTwoSidedIdeal p hp_sq hp_star K
    have hJr : ∀ {y : A.hdgSub} (c : A.hdgSub), y ∈ J → y * c ∈ J :=
      fun {_} c hy ↦ A.liftCornerTwoSidedIdeal_mul_right p hp_sq hp_star K c hy
    have hJl : ∀ (c : A.hdgSub) {y : A.hdgSub}, y ∈ J → c * y ∈ J :=
      fun c {_} hy ↦ A.liftCornerTwoSidedIdeal_mul_left p hp_sq hp_star K c hy
    let z : A.hdgSub := A.rightIdealProj J hJr
    have h2s := A.twoSidedIdeal_proj_central J hJr hJl
    have hz : A.IsCentralStarIdempotent z := ⟨h2s.1, h2s.2.1, h2s.2.2.1⟩
    have hJ_eq : A.centralIdeal z = J := by
      ext x; exact (h2s.2.2.2.1 x).symm
    have hK_eq : Ap.centralIdeal (φ z) = Ap.centralIdeal w := by
      rw [← hideal_eq z hz, hJ_eq]
      exact hbij.2 K Ap.centralIdeal_mul_right (Ap.centralIdeal_mul_left hw)
    have hφz_c : Ap.IsCentralStarIdempotent (φ z) := hmap z hz
    have hspec_w := Ap.rightIdealProj_spec (Ap.centralIdeal w) Ap.centralIdeal_mul_right
    have hw_eq : Ap.rightIdealProj (Ap.centralIdeal w) Ap.centralIdeal_mul_right = w :=
      Ap.centralIdeal_proj_eq hw
    have huniq := hspec_w.2.2.2.2.2.2 (φ z) hφz_c.1 hφz_c.2.1 (fun x ↦ by
      rw [← hK_eq]
      exact (Ap.rightIdealProj_spec (Ap.centralIdeal (φ z)) Ap.centralIdeal_mul_right).2.2.2.2.1 x
        |>.trans (by rw [Ap.centralIdeal_proj_eq hφz_c]))
    exact ⟨z, hz, huniq.trans hw_eq⟩
  exact ⟨hmap, hmul, hinj, hsurj⟩

/-- **ARTIN–WEDDERBURN SIMPLE FACTOR PRESERVATION (`fullCorner_minimalCentralIdempotent_iff`)**:
For every full `⋆`-idempotent `p` (`A.centralSupport p = 1`) and every central `⋆`-idempotent `z`:
`z` is a minimal central `⋆`-idempotent in `A` ⇔ `p * z * p` is minimal in `p A p`! -/
theorem fullCorner_minimalCentralIdempotent_iff (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) (z : A.hdgSub) (hz : A.IsCentralStarIdempotent z) :
    let Ap := A.corner p hp_sq hp_star
    A.IsMinimalCentralStarIdempotent z ↔
      Ap.IsMinimalCentralStarIdempotent (A.cornerCompress p hp_sq hp_star z) := by
  intro Ap
  have hcb := A.fullCorner_centralIdempotent_bijection p hp_sq hp_star hfull
  let φ := A.cornerCompress p hp_sq hp_star
  have h0_cent : A.IsCentralStarIdempotent 0 :=
    ⟨map_zero _, zero_mul _, fun a ↦ by simp⟩
  have hφ0 : φ 0 = 0 := A.cornerCompress_zero p hp_sq hp_star
  constructor
  · rintro ⟨hz_c, hz_ne, hz_min⟩
    refine ⟨hcb.1 z hz_c, fun h0 ↦ hz_ne (hcb.2.2.1 z 0 hz_c h0_cent (h0.trans hφ0.symm)), ?_⟩
    intro w hw_c hwz
    obtain ⟨u, hu_c, rfl⟩ := hcb.2.2.2 w hw_c
    have huz : u * z = u := by
      have hmul_eq : φ (u * z) = φ u := (hcb.2.1 u z hu_c hz_c).trans hwz
      have huz_c : A.IsCentralStarIdempotent (u * z) :=
        ⟨by rw [A.hdgStar_mul, hz_c.1, hu_c.1, hz_c.2.2 u],
         by calc (u * z) * (u * z) = u * (z * u) * z := by simp only [mul_assoc]
              _ = (u * u) * (z * z) := by rw [← hz_c.2.2 u]; simp only [mul_assoc]
              _ = u * z := by rw [hu_c.2.1, hz_c.2.1],
         fun a ↦ by rw [← mul_assoc, hu_c.2.2 a, mul_assoc, hz_c.2.2 a, ← mul_assoc]⟩
      exact hcb.2.2.1 (u * z) u huz_c hu_c hmul_eq
    rcases hz_min u hu_c huz with rfl | rfl
    · exact Or.inl hφ0
    · exact Or.inr rfl
  · rintro ⟨_, hφz_ne, hφz_min⟩
    refine ⟨hz, fun hz0 ↦ hφz_ne (by rw [hz0]; exact hφ0), ?_⟩
    intro u hu_c huz
    have hφuz : φ u * φ z = φ u := by
      rw [← hcb.2.1 u z hu_c hz, huz]
    rcases hφz_min (φ u) (hcb.1 u hu_c) hφuz with h0 | hEq
    · exact Or.inl (hcb.2.2.1 u 0 hu_c h0_cent (h0.trans hφ0.symm))
    · exact Or.inr (hcb.2.2.1 u z hu_c hz hEq)

/-- **FULL-CORNER ARTIN–WEDDERBURN TRANSFER (`fullCorner_wedderburn_transfer`)**:
Every Artin–Wedderburn central decomposition `(z_i)` (`∑ z_i = 1`) in `A` transfers bijectively to the full
corner `p A p` as a minimal central `⋆`-idempotent decomposition `w_i = p * z_i * p` (`∑ w_i = 1`, `w_i * w_j = 0`)! -/
theorem fullCorner_wedderburn_transfer (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) {k : ℕ} (z : Fin k → A.hdgSub)
    (hmin : ∀ i, A.IsMinimalCentralStarIdempotent (z i))
    (horth : ∀ i j, i ≠ j → z i * z j = 0)
    (hsum : ∑ i, z i = 1) :
    let Ap := A.corner p hp_sq hp_star
    let w : Fin k → Ap.hdgSub := fun i ↦ A.cornerCompress p hp_sq hp_star (z i)
    (∀ i, Ap.IsMinimalCentralStarIdempotent (w i)) ∧
    (∀ i j, i ≠ j → w i * w j = 0) ∧
    ∑ i, w i = 1 := by
  intro Ap w
  have hcb := A.fullCorner_centralIdempotent_bijection p hp_sq hp_star hfull
  have hφ0 : A.cornerCompress p hp_sq hp_star 0 = 0 := A.cornerCompress_zero p hp_sq hp_star
  refine ⟨fun i ↦ (A.fullCorner_minimalCentralIdempotent_iff p hp_sq hp_star hfull
      (z i) (hmin i).1).mp (hmin i), ?_, ?_⟩
  · intro i j hij
    dsimp only [w]
    rw [← hcb.2.1 (z i) (z j) (hmin i).1 (hmin j).1, horth i j hij, hφ0]
  · apply Subtype.ext; apply Subtype.ext
    have hsum_val : (∑ i : Fin k, w i).val.val = ∑ i : Fin k, (w i).val.val := by
      clear hsum horth hmin hcb hφ0
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        exact congrArg (· + _) (ih (fun i ↦ z i.castSucc))
    rw [hsum_val]
    change (∑ i : Fin k, (p * z i * p).val) = p.val
    have h : ∑ i : Fin k, (p * z i * p) = p := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, hp_sq]
    have hval_sum : ∀ (S : Finset (Fin k)) (f : Fin k → A.hdgSub),
        (∑ i ∈ S, (f i).val) = (∑ i ∈ S, f i).val := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; rfl
    rw [hval_sum Finset.univ (fun i ↦ p * z i * p), h]

/-- **GENERAL (NON-TWO-SIDED!) FULL-CORNER CENTRAL PHANTOM EXACT EQUALITY CRITERION
(`fullCorner_centralPhantom_eq_iff_fullSupport`)**:
For every full `⋆`-idempotent `p` (`A.centralSupport p = 1`):
1. `p * z_Ph(A) * p` is always a sub-projector of `z_Ph(p A p)`;
2. Exact equality `z_Ph(p A p) = p * z_Ph(A) * p` holds **IF AND ONLY IF**
   `A · (p A p).twoSidedConiveauIdeal · A = A.twoSidedConiveauIdeal`!
3. Under this full-support condition, `z_Ph(p A p) = 0 ↔ z_Ph(A) = 0` holds bidirectionally! -/
theorem fullCorner_centralPhantom_eq_iff_fullSupport (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) :
    let Ap := A.corner p hp_sq hp_star
    let φ := A.cornerCompress p hp_sq hp_star
    φ A.centralPhantomIdempotent * Ap.centralPhantomIdempotent = φ A.centralPhantomIdempotent ∧
    (Ap.centralPhantomIdempotent = φ A.centralPhantomIdempotent ↔
      A.liftCornerTwoSidedIdeal p hp_sq hp_star Ap.twoSidedConiveauIdeal =
        A.twoSidedConiveauIdeal) ∧
    (A.liftCornerTwoSidedIdeal p hp_sq hp_star Ap.twoSidedConiveauIdeal =
        A.twoSidedConiveauIdeal →
      (Ap.centralPhantomIdempotent = 0 ↔ A.centralPhantomIdempotent = 0)) := by
  intro Ap φ
  have hcb := A.fullCorner_centralIdempotent_bijection p hp_sq hp_star hfull
  have hbij := A.fullCorner_twoSidedIdeal_bijection p hp_sq hp_star hfull
  have h2sA := A.twoSidedIdeal_proj_central A.twoSidedConiveauIdeal
    A.twoSidedConiveauIdeal_mul_right A.twoSidedConiveauIdeal_mul_left
  have h2sAp := Ap.twoSidedIdeal_proj_central Ap.twoSidedConiveauIdeal
    Ap.twoSidedConiveauIdeal_mul_right Ap.twoSidedConiveauIdeal_mul_left
  have hzConA : A.IsCentralStarIdempotent A.centralConiveauIdempotent :=
    ⟨h2sA.1, h2sA.2.1, h2sA.2.2.1⟩
  have hzPhA : A.IsCentralStarIdempotent A.centralPhantomIdempotent :=
    ⟨A.central_and_bridgeable_phantom_decomp.1.1,
     A.central_and_bridgeable_phantom_decomp.1.2,
     A.central_and_bridgeable_phantom_decomp.2.2.2.1⟩
  have hzConAp : Ap.IsCentralStarIdempotent Ap.centralConiveauIdempotent :=
    ⟨h2sAp.1, h2sAp.2.1, h2sAp.2.2.1⟩
  have hφ_sub : φ A.centralPhantomIdempotent = 1 - φ A.centralConiveauIdempotent := by
    apply Subtype.ext; apply Subtype.ext
    change (p * (1 - A.centralConiveauIdempotent) * p).val =
      p.val - (p * A.centralConiveauIdempotent * p).val
    have h : p * (1 - A.centralConiveauIdempotent) * p =
        p - p * A.centralConiveauIdempotent * p := by
      rw [mul_sub, mul_one, sub_mul, hp_sq]
    exact congrArg Subtype.val h
  have hJ_Ap_le : Ap.twoSidedConiveauIdeal ≤
      A.cornerIdeal p hp_sq hp_star A.twoSidedConiveauIdeal := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, r, hr, rfl⟩
    change (⟨a.val.val, a.prop⟩ : A.hdgSub) * ⟨r.val.val, r.prop⟩ ∈ A.twoSidedConiveauIdeal
    exact A.twoSidedConiveauIdeal_mul_left ⟨a.val.val, a.prop⟩
      (A.rightIdeal_le_twoSidedConiveauIdeal hr)
  have hcorner_ideal_eq :
      A.cornerIdeal p hp_sq hp_star A.twoSidedConiveauIdeal =
        Ap.centralIdeal (φ A.centralConiveauIdempotent) := by
    have hA_eq : A.twoSidedConiveauIdeal = A.centralIdeal A.centralConiveauIdempotent := by
      ext x; exact h2sA.2.2.2.1 x
    rw [hA_eq]
    ext x
    change A.centralConiveauIdempotent * (⟨x.val.val, x.prop⟩ : A.hdgSub) =
      ⟨x.val.val, x.prop⟩ ↔ φ A.centralConiveauIdempotent * x = x
    have hv : (⟨(φ A.centralConiveauIdempotent).val.val,
        (φ A.centralConiveauIdempotent).prop⟩ : A.hdgSub) = p * A.centralConiveauIdempotent := by
      rw [A.cornerCompress_val, mul_assoc, ← hzConA.2.2 p, ← mul_assoc, hp_sq]
    have hpx := A.p_mul_cornerElem p hp_sq hp_star x
    constructor
    · intro hzx
      apply Subtype.ext; apply Subtype.ext
      change (φ A.centralConiveauIdempotent).val.val * x.val.val = x.val.val
      have h : (⟨(φ A.centralConiveauIdempotent).val.val,
            (φ A.centralConiveauIdempotent).prop⟩ : A.hdgSub) * ⟨x.val.val, x.prop⟩ =
          ⟨x.val.val, x.prop⟩ := by rw [hv, mul_assoc, hzx, hpx]
      exact congrArg Subtype.val h
    · intro hφx
      have h : (p * A.centralConiveauIdempotent) * (⟨x.val.val, x.prop⟩ : A.hdgSub) =
          ⟨x.val.val, x.prop⟩ := by
        rw [← hv]; exact Subtype.ext (congrArg (fun u : Ap.hdgSub ↦ u.val.val) hφx)
      calc A.centralConiveauIdempotent * (⟨x.val.val, x.prop⟩ : A.hdgSub)
          = A.centralConiveauIdempotent * (p * ⟨x.val.val, x.prop⟩) := by rw [hpx]
        _ = (A.centralConiveauIdempotent * p) * ⟨x.val.val, x.prop⟩ := by rw [← mul_assoc]
        _ = (p * A.centralConiveauIdempotent) * ⟨x.val.val, x.prop⟩ := by rw [← hzConA.2.2 p]
        _ = ⟨x.val.val, x.prop⟩ := h
  have hcon_ord : Ap.centralConiveauIdempotent * φ A.centralConiveauIdempotent =
      Ap.centralConiveauIdempotent := by
    have hAp_mem : Ap.centralConiveauIdempotent ∈ Ap.twoSidedConiveauIdeal :=
      (Ap.rightIdealProj_spec Ap.twoSidedConiveauIdeal
        Ap.twoSidedConiveauIdeal_mul_right).2.2.1
    have hmem' :
        Ap.centralConiveauIdempotent ∈ Ap.centralIdeal (φ A.centralConiveauIdempotent) := by
      rw [← hcorner_ideal_eq]; exact hJ_Ap_le hAp_mem
    exact ((hcb.1 A.centralConiveauIdempotent hzConA).2.2 Ap.centralConiveauIdempotent).trans hmem'
  have hsub_le : φ A.centralPhantomIdempotent * Ap.centralPhantomIdempotent =
      φ A.centralPhantomIdempotent := by
    change φ A.centralPhantomIdempotent * (1 - Ap.centralConiveauIdempotent) =
      φ A.centralPhantomIdempotent
    rw [hφ_sub, mul_sub, mul_one, sub_mul, one_mul]
    have hcomm : φ A.centralConiveauIdempotent * Ap.centralConiveauIdempotent =
        Ap.centralConiveauIdempotent :=
      (hzConAp.2.2 (φ A.centralConiveauIdempotent)).trans hcon_ord
    rw [hcomm, sub_self, sub_zero]
  have heq_iff : Ap.centralPhantomIdempotent = φ A.centralPhantomIdempotent ↔
      A.liftCornerTwoSidedIdeal p hp_sq hp_star Ap.twoSidedConiveauIdeal =
        A.twoSidedConiveauIdeal := by
    have h1 : Ap.centralPhantomIdempotent = φ A.centralPhantomIdempotent ↔
        Ap.centralConiveauIdempotent = φ A.centralConiveauIdempotent := by
      change 1 - Ap.centralConiveauIdempotent = φ A.centralPhantomIdempotent ↔ _
      rw [hφ_sub]
      constructor
      · intro h; exact sub_right_inj.mp h
      · intro h; rw [h]
    rw [h1]
    constructor
    · intro hEq
      have hK : Ap.twoSidedConiveauIdeal =
          A.cornerIdeal p hp_sq hp_star A.twoSidedConiveauIdeal := by
        rw [hcorner_ideal_eq, ← hEq]
        ext x; exact h2sAp.2.2.2.1 x
      rw [hK]
      exact (hbij.1 A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right
        A.twoSidedConiveauIdeal_mul_left).2.2
    · intro hLift
      have hK : Ap.twoSidedConiveauIdeal =
          Ap.centralIdeal (φ A.centralConiveauIdempotent) := by
        rw [← hcorner_ideal_eq, ← hLift]
        exact (hbij.2 Ap.twoSidedConiveauIdeal Ap.twoSidedConiveauIdeal_mul_right
          Ap.twoSidedConiveauIdeal_mul_left).symm
      have hφc := hcb.1 A.centralConiveauIdempotent hzConA
      have hspec := Ap.rightIdealProj_spec Ap.twoSidedConiveauIdeal
        Ap.twoSidedConiveauIdeal_mul_right
      exact (hspec.2.2.2.2.2.2 (φ A.centralConiveauIdempotent) hφc.1 hφc.2.1 (fun x ↦ by
        rw [hK]
        exact (Ap.rightIdealProj_spec (Ap.centralIdeal (φ A.centralConiveauIdempotent))
          Ap.centralIdeal_mul_right).2.2.2.2.1 x |>.trans
          (by rw [Ap.centralIdeal_proj_eq hφc]))).symm
  refine ⟨hsub_le, heq_iff, fun hLift ↦ ?_⟩
  have hEq := heq_iff.mpr hLift
  have h0_cent : A.IsCentralStarIdempotent 0 := ⟨map_zero _, zero_mul _, fun a ↦ by simp⟩
  have hφ0 : φ 0 = 0 := A.cornerCompress_zero p hp_sq hp_star
  rw [hEq]
  constructor
  · intro h0; exact hcb.2.2.1 A.centralPhantomIdempotent 0 hzPhA h0_cent (h0.trans hφ0.symm)
  · intro h0; rw [h0]; exact hφ0

end GeneralFullCornerMorita

-- === SECTION 2: Künneth Tensor Product `A ⊗_ℚ B` Central vs. Bridgeable Decomposition ===

section TensorProdCentralAndBridgeable

/-- **KÜNNETH TWO-SIDED IDEAL DECOMPOSITION (`tensorProd_twoSidedConiveauIdeal_eq`)**:
`(A ⊗ B).twoSidedConiveauIdeal` is spanned exactly by `(J_A ⊗ Hdg_B) ⊔ (Hdg_A ⊗ J_B)`! -/
theorem tensorProd_twoSidedConiveauIdeal_eq (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.tensorProd A B
    AB.twoSidedConiveauIdeal =
      Submodule.span ℚ
        ({z : AB.hdgSub |
            ∃ (j : A.hdgSub) (_ : j ∈ A.twoSidedConiveauIdeal) (b : B.hdgSub),
              z.val = j.val ⊗ₜ[ℚ] b.val} ∪
         {z : AB.hdgSub |
            ∃ (a : A.hdgSub) (j : B.hdgSub) (_ : j ∈ B.twoSidedConiveauIdeal),
              z.val = a.val ⊗ₜ[ℚ] j.val}) := by
  intro AB
  let S : Set AB.hdgSub :=
    {z | ∃ (j : A.hdgSub) (_ : j ∈ A.twoSidedConiveauIdeal) (b : B.hdgSub),
      z.val = j.val ⊗ₜ[ℚ] b.val} ∪
    {z | ∃ (a : A.hdgSub) (j : B.hdgSub) (_ : j ∈ B.twoSidedConiveauIdeal),
      z.val = a.val ⊗ₜ[ℚ] j.val}
  have htmul_mem_AB : ∀ (a : A.hdgSub) (b : B.hdgSub),
      a.val ⊗ₜ[ℚ] b.val ∈ AB.hdgSub := fun a b ↦
    ⟨a ⊗ₜ[ℚ] b, Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val a b⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, r, hr, rfl⟩
    rcases x.prop with ⟨w, hw⟩
    let mkAB (t : A.hdgSub ⊗[ℚ] B.hdgSub) : AB.hdgSub := ⟨tensorProdHdgMap A B t, ⟨t, rfl⟩⟩
    have hx_eq : x = mkAB w := Subtype.ext hw.symm
    rw [hx_eq]
    have hmul_gen : ∀ (w0 : A.hdgSub ⊗[ℚ] B.hdgSub) (r0 : AB.hdgSub),
        r0 ∈ AB.rightIdeal → mkAB w0 * r0 ∈ Submodule.span ℚ S := by
      intro w0 r0 hr0
      refine Submodule.span_induction
        (p := fun y _ ↦ mkAB w0 * y ∈ Submodule.span ℚ S) ?_ ?_ ?_ ?_ hr0
      · rintro y (⟨rA, hrA, b, hy⟩ | ⟨a, rB, hrB, hy⟩)
        · induction w0 using TensorProduct.inductionOn with
          | tmul c d =>
            refine Submodule.subset_span (Or.inl ⟨c * rA,
              A.twoSidedConiveauIdeal_mul_left c (A.rightIdeal_le_twoSidedConiveauIdeal hrA),
              d * b, ?_⟩)
            change (tensorProdHdgMap A B (c ⊗ₜ[ℚ] d)) *
              (show A.carrier ⊗[ℚ] B.carrier from y.val) = _
            rw [show (show A.carrier ⊗[ℚ] B.carrier from y.val) = rA.val ⊗ₜ[ℚ] b.val from hy,
              tensorProdHdgMap, Algebra.TensorProduct.map_tmul,
              Algebra.TensorProduct.tmul_mul_tmul]; rfl
          | add w₁ w₂ hw₁ hw₂ =>
            have hadd : mkAB (w₁ + w₂) = mkAB w₁ + mkAB w₂ := Subtype.ext (map_add _ _ _)
            rw [hadd, add_mul]; exact Submodule.add_mem _ hw₁ hw₂
        · induction w0 using TensorProduct.inductionOn with
          | tmul c d =>
            refine Submodule.subset_span (Or.inr ⟨c * a, d * rB,
              B.twoSidedConiveauIdeal_mul_left d (B.rightIdeal_le_twoSidedConiveauIdeal hrB), ?_⟩)
            change (tensorProdHdgMap A B (c ⊗ₜ[ℚ] d)) *
              (show A.carrier ⊗[ℚ] B.carrier from y.val) = _
            rw [show (show A.carrier ⊗[ℚ] B.carrier from y.val) = a.val ⊗ₜ[ℚ] rB.val from hy,
              tensorProdHdgMap, Algebra.TensorProduct.map_tmul,
              Algebra.TensorProduct.tmul_mul_tmul]; rfl
          | add w₁ w₂ hw₁ hw₂ =>
            have hadd : mkAB (w₁ + w₂) = mkAB w₁ + mkAB w₂ := Subtype.ext (map_add _ _ _)
            rw [hadd, add_mul]; exact Submodule.add_mem _ hw₁ hw₂
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro q u _ hu
        change mkAB w0 * (q • u) ∈ Submodule.span ℚ S
        have hsm : mkAB w0 * (q • u) = q • (mkAB w0 * u) :=
          Subtype.ext (mul_smul_comm q (show A.carrier ⊗[ℚ] B.carrier from (mkAB w0).val)
            (show A.carrier ⊗[ℚ] B.carrier from u.val))
        rw [hsm]; exact Submodule.smul_mem _ q hu
    exact hmul_gen w r hr
  · refine Submodule.span_le.mpr ?_
    rintro z (⟨j, hj, b, hz⟩ | ⟨a, j, hj, hz⟩)
    · have hmem_gen : ∀ y ∈ A.twoSidedConiveauIdeal,
          (⟨y.val ⊗ₜ[ℚ] b.val, htmul_mem_AB y b⟩ : AB.hdgSub) ∈ AB.twoSidedConiveauIdeal := by
        intro y hy
        refine Submodule.span_induction
          (p := fun w _ ↦
            (⟨w.val ⊗ₜ[ℚ] b.val, htmul_mem_AB w b⟩ : AB.hdgSub) ∈ AB.twoSidedConiveauIdeal)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a, r, hr, rfl⟩
          let a1 : AB.hdgSub := ⟨a.val ⊗ₜ[ℚ] (1 : B.carrier), htmul_mem_AB a 1⟩
          let rb : AB.hdgSub := ⟨r.val ⊗ₜ[ℚ] b.val, htmul_mem_AB r b⟩
          have hrb : rb ∈ AB.rightIdeal :=
            @Submodule.subset_span ℚ (tensorProdHdgMap A B).range _ _ _ _ rb
              (Or.inl ⟨r, hr, b, rfl⟩)
          have heq : (⟨(a * r).val ⊗ₜ[ℚ] b.val, htmul_mem_AB (a * r) b⟩ : AB.hdgSub) = a1 * rb := by
            apply Subtype.ext
            change (a.val * r.val) ⊗ₜ[ℚ] b.val = (a.val ⊗ₜ[ℚ] (1 : B.carrier)) * (r.val ⊗ₜ[ℚ] b.val)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [heq]
          exact AB.twoSidedConiveauIdeal_mul_left a1 (AB.rightIdeal_le_twoSidedConiveauIdeal hrb)
        · have h0 : (⟨(0 : A.hdgSub).val ⊗ₜ[ℚ] b.val, htmul_mem_AB 0 b⟩ : AB.hdgSub) = 0 := by
            apply Subtype.ext; change (0 : A.carrier) ⊗ₜ[ℚ] b.val = 0; simp
          rw [h0]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv
          have hadd : (⟨(u + v).val ⊗ₜ[ℚ] b.val, htmul_mem_AB (u + v) b⟩ : AB.hdgSub) =
              ⟨u.val ⊗ₜ[ℚ] b.val, htmul_mem_AB u b⟩ + ⟨v.val ⊗ₜ[ℚ] b.val, htmul_mem_AB v b⟩ := by
            apply Subtype.ext; exact TensorProduct.add_tmul _ _ _
          rw [hadd]; exact Submodule.add_mem _ hu hv
        · intro q u _ hu
          have hsm : (⟨(q • u).val ⊗ₜ[ℚ] b.val, htmul_mem_AB (q • u) b⟩ : AB.hdgSub) =
              q • ⟨u.val ⊗ₜ[ℚ] b.val, htmul_mem_AB u b⟩ := by
            apply Subtype.ext; exact TensorProduct.smul_tmul' _ _ _
          rw [hsm]; exact Submodule.smul_mem _ q hu
      have hz_eq : z = ⟨j.val ⊗ₜ[ℚ] b.val, htmul_mem_AB j b⟩ := Subtype.ext hz
      rw [hz_eq]; exact hmem_gen j hj
    · have hmem_gen : ∀ y ∈ B.twoSidedConiveauIdeal,
          (⟨a.val ⊗ₜ[ℚ] y.val, htmul_mem_AB a y⟩ : AB.hdgSub) ∈ AB.twoSidedConiveauIdeal := by
        intro y hy
        refine Submodule.span_induction
          (p := fun w _ ↦
            (⟨a.val ⊗ₜ[ℚ] w.val, htmul_mem_AB a w⟩ : AB.hdgSub) ∈ AB.twoSidedConiveauIdeal)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨b, r, hr, rfl⟩
          let b1 : AB.hdgSub := ⟨(1 : A.carrier) ⊗ₜ[ℚ] b.val, htmul_mem_AB 1 b⟩
          let ar : AB.hdgSub := ⟨a.val ⊗ₜ[ℚ] r.val, htmul_mem_AB a r⟩
          have har : ar ∈ AB.rightIdeal :=
            @Submodule.subset_span ℚ (tensorProdHdgMap A B).range _ _ _ _ ar
              (Or.inr ⟨a, r, hr, rfl⟩)
          have heq : (⟨a.val ⊗ₜ[ℚ] (b * r).val, htmul_mem_AB a (b * r)⟩ : AB.hdgSub) = b1 * ar := by
            apply Subtype.ext
            change a.val ⊗ₜ[ℚ] (b.val * r.val) = ((1 : A.carrier) ⊗ₜ[ℚ] b.val) * (a.val ⊗ₜ[ℚ] r.val)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [heq]
          exact AB.twoSidedConiveauIdeal_mul_left b1 (AB.rightIdeal_le_twoSidedConiveauIdeal har)
        · have h0 : (⟨a.val ⊗ₜ[ℚ] (0 : B.hdgSub).val, htmul_mem_AB a 0⟩ : AB.hdgSub) = 0 := by
            apply Subtype.ext; change a.val ⊗ₜ[ℚ] (0 : B.carrier) = 0; simp
          rw [h0]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv
          have hadd : (⟨a.val ⊗ₜ[ℚ] (u + v).val, htmul_mem_AB a (u + v)⟩ : AB.hdgSub) =
              ⟨a.val ⊗ₜ[ℚ] u.val, htmul_mem_AB a u⟩ + ⟨a.val ⊗ₜ[ℚ] v.val, htmul_mem_AB a v⟩ := by
            apply Subtype.ext; exact TensorProduct.tmul_add _ _ _
          rw [hadd]; exact Submodule.add_mem _ hu hv
        · intro q u _ hu
          have hsm : (⟨a.val ⊗ₜ[ℚ] (q • u).val, htmul_mem_AB a (q • u)⟩ : AB.hdgSub) =
              q • ⟨a.val ⊗ₜ[ℚ] u.val, htmul_mem_AB a u⟩ := by
            apply Subtype.ext; exact TensorProduct.tmul_smul _ _ _
          rw [hsm]; exact Submodule.smul_mem _ q hu
      have hz_eq : z = ⟨a.val ⊗ₜ[ℚ] j.val, htmul_mem_AB a j⟩ := Subtype.ext hz
      rw [hz_eq]; exact hmem_gen j hj

/-- **KÜNNETH CENTRAL PHANTOM MULTIPLICATIVITY (`tensorProd_centralPhantomIdempotent_eq`)**:
For any two `ConiveauStarAlgebra`s `A, B`:
1. `z_Ph(A ⊗ B) = z_Ph(A) ⊗ z_Ph(B)`,
2. `tr(z_Ph(A ⊗ B)) = tr(z_Ph(A)) · tr(z_Ph(B))`! -/
theorem tensorProd_centralPhantomIdempotent_eq (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.tensorProd A B
    AB.centralPhantomIdempotent.val =
      A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val ∧
    AB.hdgTr AB.centralPhantomIdempotent =
      A.hdgTr A.centralPhantomIdempotent * B.hdgTr B.centralPhantomIdempotent := by
  intro AB
  have htmul_mem : ∀ (a : A.hdgSub) (b : B.hdgSub), a.val ⊗ₜ[ℚ] b.val ∈ AB.hdgSub := fun a b ↦
    ⟨a ⊗ₜ[ℚ] b, Algebra.TensorProduct.map_tmul A.hdgSub.val B.hdgSub.val a b⟩
  let zPh : AB.hdgSub :=
    ⟨A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val,
      htmul_mem A.centralPhantomIdempotent B.centralPhantomIdempotent⟩
  let t1 : AB.hdgSub :=
    ⟨A.centralConiveauIdempotent.val ⊗ₜ[ℚ] (1 : B.carrier),
      htmul_mem A.centralConiveauIdempotent 1⟩
  let t2 : AB.hdgSub :=
    ⟨A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralConiveauIdempotent.val,
      htmul_mem A.centralPhantomIdempotent B.centralConiveauIdempotent⟩
  let zCon : AB.hdgSub := t1 + t2
  have hsum : zCon + zPh = 1 := by
    apply Subtype.ext
    change (A.centralConiveauIdempotent.val ⊗ₜ[ℚ] (1 : B.carrier) +
        A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralConiveauIdempotent.val) +
        A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val = 1
    have hAsum : A.centralConiveauIdempotent.val + A.centralPhantomIdempotent.val = 1 := by
      have h : A.centralConiveauIdempotent + A.centralPhantomIdempotent = 1 :=
        add_sub_cancel _ _
      exact congrArg Subtype.val h
    have hBsum : B.centralConiveauIdempotent.val + B.centralPhantomIdempotent.val = 1 := by
      have h : B.centralConiveauIdempotent + B.centralPhantomIdempotent = 1 :=
        add_sub_cancel _ _
      exact congrArg Subtype.val h
    rw [add_assoc, ← TensorProduct.tmul_add, hBsum, ← TensorProduct.add_tmul, hAsum,
      ← Algebra.TensorProduct.one_def]
  have hzCon_J : zCon ∈ AB.twoSidedConiveauIdeal := by
    rw [tensorProd_twoSidedConiveauIdeal_eq A B]
    have hAc : A.centralConiveauIdempotent ∈ A.twoSidedConiveauIdeal :=
      (A.rightIdealProj_spec A.twoSidedConiveauIdeal A.twoSidedConiveauIdeal_mul_right).2.2.1
    have hBc : B.centralConiveauIdempotent ∈ B.twoSidedConiveauIdeal :=
      (B.rightIdealProj_spec B.twoSidedConiveauIdeal B.twoSidedConiveauIdeal_mul_right).2.2.1
    exact Submodule.add_mem _
      (Submodule.subset_span (Or.inl ⟨A.centralConiveauIdempotent, hAc, 1, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨A.centralPhantomIdempotent, B.centralConiveauIdempotent,
        hBc, rfl⟩))
  have hzPh_ortho : zPh ∈ AB.starOrtho AB.twoSidedConiveauIdeal := by
    intro y hy
    rw [tensorProd_twoSidedConiveauIdeal_eq A B] at hy
    refine Submodule.span_induction (p := fun w _ ↦ AB.starInner w zPh = 0) ?_ ?_ ?_ ?_ hy
    · rintro w (⟨jA, hjA, b, hw⟩ | ⟨a, jB, hjB, hw⟩)
      · change tensorProdTr A B (tensorProdStarOp A B w.val *
            (A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val)) = 0
        rw [hw, tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]
        have h0 : A.starInner jA A.centralPhantomIdempotent = 0 := by
          have h2sA := A.twoSidedIdeal_proj_central A.twoSidedConiveauIdeal
            A.twoSidedConiveauIdeal_mul_right A.twoSidedConiveauIdeal_mul_left
          have hmul : A.centralConiveauIdempotent * jA = jA := (h2sA.2.2.2.1 jA).mp hjA
          have hsc : A.hdgStar A.centralConiveauIdempotent = A.centralConiveauIdempotent := h2sA.1
          have hstar : A.hdgStar jA * A.centralPhantomIdempotent = 0 := by
            have h1 : A.hdgStar jA * A.centralConiveauIdempotent = A.hdgStar jA := by
              have h := congrArg A.hdgStar hmul
              rwa [A.hdgStar_mul, hsc] at h
            change A.hdgStar jA * (1 - A.centralConiveauIdempotent) = 0
            rw [mul_sub, mul_one, h1, sub_self]
          change A.tr (A.hdgStar jA * A.centralPhantomIdempotent).val = 0
          rw [hstar]; exact map_zero A.tr
        change A.starInner jA A.centralPhantomIdempotent *
          B.starInner b B.centralPhantomIdempotent = 0
        rw [h0, zero_mul]
      · change tensorProdTr A B (tensorProdStarOp A B w.val *
            (A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val)) = 0
        rw [hw, tensorProdStarOp_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorProdTr_tmul]
        have h0 : B.starInner jB B.centralPhantomIdempotent = 0 := by
          have h2sB := B.twoSidedIdeal_proj_central B.twoSidedConiveauIdeal
            B.twoSidedConiveauIdeal_mul_right B.twoSidedConiveauIdeal_mul_left
          have hmul : B.centralConiveauIdempotent * jB = jB := (h2sB.2.2.2.1 jB).mp hjB
          have hsc : B.hdgStar B.centralConiveauIdempotent = B.centralConiveauIdempotent := h2sB.1
          have hstar : B.hdgStar jB * B.centralPhantomIdempotent = 0 := by
            have h1 : B.hdgStar jB * B.centralConiveauIdempotent = B.hdgStar jB := by
              have h := congrArg B.hdgStar hmul
              rwa [B.hdgStar_mul, hsc] at h
            change B.hdgStar jB * (1 - B.centralConiveauIdempotent) = 0
            rw [mul_sub, mul_one, h1, sub_self]
          change B.tr (B.hdgStar jB * B.centralPhantomIdempotent).val = 0
          rw [hstar]; exact map_zero B.tr
        change A.starInner a A.centralPhantomIdempotent *
          B.starInner jB B.centralPhantomIdempotent = 0
        rw [h0, mul_zero]
    · exact AB.starInner_zero_left zPh
    · intro u v _ _ hu hv; rw [AB.starInner_add_left, hu, hv, add_zero]
    · intro q u _ hu; rw [AB.starInner_smul_left, hu, mul_zero]
  have h2sAB := AB.twoSidedIdeal_proj_central AB.twoSidedConiveauIdeal
    AB.twoSidedConiveauIdeal_mul_right AB.twoSidedConiveauIdeal_mul_left
  have hzCon_AB_mem : AB.centralConiveauIdempotent ∈ AB.twoSidedConiveauIdeal :=
    (AB.rightIdealProj_spec AB.twoSidedConiveauIdeal AB.twoSidedConiveauIdeal_mul_right).2.2.1
  have hzPh_AB_ortho : AB.centralPhantomIdempotent ∈ AB.starOrtho AB.twoSidedConiveauIdeal := by
    intro y hy
    have hmul : AB.centralConiveauIdempotent * y = y := (h2sAB.2.2.2.1 y).mp hy
    have hsc : AB.hdgStar AB.centralConiveauIdempotent = AB.centralConiveauIdempotent := h2sAB.1
    have hstar : AB.hdgStar y * AB.centralPhantomIdempotent = 0 := by
      have h1 : AB.hdgStar y * AB.centralConiveauIdempotent = AB.hdgStar y := by
        have h := congrArg AB.hdgStar hmul
        rwa [AB.hdgStar_mul, hsc] at h
      change AB.hdgStar y * (1 - AB.centralConiveauIdempotent) = 0
      rw [mul_sub, mul_one, h1, sub_self]
    change AB.tr (AB.hdgStar y * AB.centralPhantomIdempotent).val = 0
    rw [hstar]; exact map_zero AB.tr
  have hdisj := (AB.isCompl_starOrtho AB.twoSidedConiveauIdeal).disjoint
  have hdiff : AB.centralConiveauIdempotent - zCon = -(AB.centralPhantomIdempotent - zPh) := by
    have h1 : AB.centralConiveauIdempotent + AB.centralPhantomIdempotent = 1 := add_sub_cancel _ _
    have h2 := congrArg₂ (· - ·) h1 hsum
    simp only [sub_self] at h2
    have h3 : (AB.centralConiveauIdempotent - zCon) + (AB.centralPhantomIdempotent - zPh) = 0 := by
      rw [← h2]; abel
    exact eq_neg_of_add_eq_zero_left h3
  have hC : AB.centralConiveauIdempotent - zCon ∈ AB.twoSidedConiveauIdeal :=
    Submodule.sub_mem _ hzCon_AB_mem hzCon_J
  have hP : AB.centralConiveauIdempotent - zCon ∈ AB.starOrtho AB.twoSidedConiveauIdeal := by
    rw [hdiff]
    exact Submodule.neg_mem _ (Submodule.sub_mem _ hzPh_AB_ortho hzPh_ortho)
  have h0 := (Submodule.disjoint_def.mp hdisj) _ hC hP
  rw [h0] at hdiff
  have hzPh_eq : AB.centralPhantomIdempotent = zPh := sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  refine ⟨congrArg Subtype.val hzPh_eq, ?_⟩
  rw [hzPh_eq]
  exact tensorProdTr_tmul A B A.centralPhantomIdempotent.val B.centralPhantomIdempotent.val

/-- **KÜNNETH CENTRAL PHANTOM VANISHING LAW (`tensorProd_centralPhantom_iff`)**:
`z_Ph(A ⊗ B) = 0 ↔ z_Ph(A) = 0 ∨ z_Ph(B) = 0`! -/
theorem tensorProd_centralPhantom_iff (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.tensorProd A B
    AB.centralPhantomIdempotent = 0 ↔
      A.centralPhantomIdempotent = 0 ∨ B.centralPhantomIdempotent = 0 := by
  intro AB
  have htr_zero : ∀ (C : ConiveauStarAlgebra.{u}),
      C.centralPhantomIdempotent = 0 ↔ C.hdgTr C.centralPhantomIdempotent = 0 := fun C ↦ by
    have hcp := C.central_and_bridgeable_phantom_decomp
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      refine (C.starInner_self_eq_zero_iff C.centralPhantomIdempotent).mp ?_
      change C.hdgTr (C.hdgStar C.centralPhantomIdempotent * C.centralPhantomIdempotent) = 0
      rwa [hcp.1.1, hcp.1.2]
  rw [htr_zero AB, htr_zero A, htr_zero B, (tensorProd_centralPhantomIdempotent_eq A B).2,
    mul_eq_zero]

/-- **KÜNNETH BRIDGEABLE PHANTOM FORMULA (`tensorProd_bridgeablePhantom_eq`)**:
`e_br(A ⊗ B) = e_br(A) ⊗ z_Ph(B) + z_Ph(A) ⊗ e_br(B) + e_br(A) ⊗ e_br(B)` and
`tr(e_br(A ⊗ B)) = tr(e_br(A)) tr(z_Ph(B)) + tr(z_Ph(A)) tr(e_br(B)) + tr(e_br(A)) tr(e_br(B))`! -/
theorem tensorProd_bridgeablePhantom_eq (A B : ConiveauStarAlgebra.{u}) :
    let AB := ConiveauStarAlgebra.tensorProd A B
    AB.bridgeablePhantomIdempotent.val =
      A.bridgeablePhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val +
      A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.bridgeablePhantomIdempotent.val +
      A.bridgeablePhantomIdempotent.val ⊗ₜ[ℚ] B.bridgeablePhantomIdempotent.val ∧
    AB.hdgTr AB.bridgeablePhantomIdempotent =
      A.hdgTr A.bridgeablePhantomIdempotent * B.hdgTr B.centralPhantomIdempotent +
      A.hdgTr A.centralPhantomIdempotent * B.hdgTr B.bridgeablePhantomIdempotent +
      A.hdgTr A.bridgeablePhantomIdempotent * B.hdgTr B.bridgeablePhantomIdempotent := by
  intro AB
  have heA : A.phantomIdempotent.val =
      A.centralPhantomIdempotent.val + A.bridgeablePhantomIdempotent.val :=
    congrArg Subtype.val A.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
  have heB : B.phantomIdempotent.val =
      B.centralPhantomIdempotent.val + B.bridgeablePhantomIdempotent.val :=
    congrArg Subtype.val B.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
  have hval : AB.bridgeablePhantomIdempotent.val =
      A.bridgeablePhantomIdempotent.val ⊗ₜ[ℚ] B.centralPhantomIdempotent.val +
      A.centralPhantomIdempotent.val ⊗ₜ[ℚ] B.bridgeablePhantomIdempotent.val +
      A.bridgeablePhantomIdempotent.val ⊗ₜ[ℚ] B.bridgeablePhantomIdempotent.val := by
    have hbr_def : AB.bridgeablePhantomIdempotent.val =
        AB.phantomIdempotent.val - AB.centralPhantomIdempotent.val := rfl
    rw [hbr_def, (tensorProd_phantomIdempotent_eq A B).1,
      (tensorProd_centralPhantomIdempotent_eq A B).1, heA, heB,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  refine ⟨hval, ?_⟩
  change tensorProdTr A B AB.bridgeablePhantomIdempotent.val = _
  rw [hval, map_add, map_add, tensorProdTr_tmul, tensorProdTr_tmul, tensorProdTr_tmul]
  rfl

end TensorProdCentralAndBridgeable

end ConiveauStarAlgebra

/-- **CONCRETE `M₂(ℚ) ⊗ ℚ_Ph` PURE BRIDGEABLE TENSOR WITNESS
(`matrix2_tensor_purePhantom_bridgeable_witness`)**:
The Künneth tensor product `M₂(ℚ) ⊗ ℚ_Ph` of the pure bridgeable algebra `M₂(ℚ)` (`z_Ph = 0, e_br ≠ 0, tr = 1`)
and the pure central phantom algebra `ℚ_Ph` (`z_Ph = 1, e_br = 0, tr = 1`):
1. Has ZERO central phantom (`z_Ph = 0`, `tr(z_Ph) = 0`),
2. Has NONZERO bridgeable phantom (`e_br = e_Ph ≠ 0`, `tr(e_br) = 1`),
3. Has nonzero phantom sector (`P(M₂ ⊗ ℚ_Ph) ≠ ⊥`)! -/
theorem matrix2_tensor_purePhantom_bridgeable_witness :
    let T := ConiveauStarAlgebra.tensorProd matrix2BridgeableModel purePhantomScalarModel
    T.centralPhantomIdempotent = 0 ∧
    T.bridgeablePhantomIdempotent = T.phantomIdempotent ∧
    T.bridgeablePhantomIdempotent ≠ 0 ∧
    T.hdgTr T.bridgeablePhantomIdempotent = 1 ∧
    T.phantomSector ≠ ⊥ := by
  intro T
  have hM2 := matrix2BridgeableModel_exact_structure
  have hQ := purePhantomScalarModel_props
  have hM2_z0 : matrix2BridgeableModel.centralPhantomIdempotent = 0 := hM2.2.2.2.1
  have hT_z0 : T.centralPhantomIdempotent = 0 :=
    (ConiveauStarAlgebra.tensorProd_centralPhantom_iff matrix2BridgeableModel
      purePhantomScalarModel).mpr (Or.inl hM2_z0)
  have hT_br_eq : T.bridgeablePhantomIdempotent = T.phantomIdempotent := by
    have h := T.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
    rw [hT_z0, zero_add] at h
    exact h.symm
  have hT_tr : T.hdgTr T.bridgeablePhantomIdempotent = 1 := by
    rw [hT_br_eq, (ConiveauStarAlgebra.tensorProd_phantomIdempotent_eq matrix2BridgeableModel
      purePhantomScalarModel).2, hM2.2.2.1, hQ.2.2.2.1]
    norm_num
  have hT_br_ne : T.bridgeablePhantomIdempotent ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hT_tr; norm_num at hT_tr
  have hT_P_ne : T.phantomSector ≠ ⊥ := fun hbot ↦
    hT_br_ne (hT_br_eq.trans (T.phantomSector_eq_bot_iff.1.mp hbot))
  exact ⟨hT_z0, hT_br_eq, hT_br_ne, hT_tr, hT_P_ne⟩

-- === SECTION 3: Arbitrary `m`-Layer Geometric Coniveau Spectral Tower ===

section GeometricMultiLayerSpectralTower

/-- The `c`-th geometric coniveau right ideal inside `geometricConiveauStarAlgebra e`:
`R_c(e) := {f ∈ Hdg | ∀ v, (f v).val ∈ smoothConiveauSubspace c (2 * m) m toSpecX}`. -/
def geomConiveauLevelRightIdeal {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (c : ℕ) :
    Submodule ℚ (geometricConiveauStarAlgebra (m := m) e).hdgSub where
  carrier := {f | ∀ v : primitiveMiddleHodgeSubspace (m := m) e,
    (geomEndOf (m := m) e f v).val ∈ smoothConiveauSubspace c (2 * m) m toSpecX}
  add_mem' {_ _} hf hg v := Submodule.add_mem _ (hf v) (hg v)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' q {_} hf v := Submodule.smul_mem _ q (hf v)

lemma geomConiveauLevelRightIdeal_mul_right {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (c : ℕ)
    {f : (geometricConiveauStarAlgebra (m := m) e).hdgSub}
    (g : (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hf : f ∈ geomConiveauLevelRightIdeal (m := m) e c) :
    f * g ∈ geomConiveauLevelRightIdeal (m := m) e c :=
  fun v ↦ hf (geomEndOf (m := m) e g v)

lemma geomConiveauLevelRightIdeal_antitone {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    geomConiveauLevelRightIdeal (m := m) e c₂ ≤ geomConiveauLevelRightIdeal (m := m) e c₁ :=
  fun _ hf v ↦ smoothConiveauSubspace_antitone hc toSpecX (hf v)

/-- At level `c = 0`, `geomConiveauLevelRightIdeal e 0 = ⊤`! -/
theorem geomConiveauLevelRightIdeal_zero_eq_top {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    geomConiveauLevelRightIdeal (m := m) e 0 = ⊤ := by
  rw [eq_top_iff]; intro f _ v
  refine Submodule.subset_span ?_
  refine ⟨X, 2 * m, toSpecX, inferInstance, inferInstance, 𝟙 X, Category.id_comp toSpecX,
    by omega, by omega, by omega, ?_, ?_⟩
  · have hdeg : 2 * (m - (2 * m - 2 * m)) = 2 * m := by omega
    exact Eq.mp (congrArg (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)))
      hdeg.symm) (geomEndOf (m := m) e f v).val
  · have haux : ∀ (a : ℕ) (ha : a = 2 * m) (h1 : a ≤ 2 * (2 * m)) (h2 : 2 * m ≤ 2 * (2 * m))
        (hd : 2 * (2 * m) - a = 2 * (2 * m) - 2 * m)
        (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) (𝟙 X)
          (Category.id_comp toSpecX) h1 h2 hd
          (Eq.mp (congrArg (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)))
            ha.symm) α) = α := by
      rintro _ rfl h1 _ _ α
      exact smoothProjective_gysinPushforward_id h1 α
    exact haux (2 * (m - (2 * m - 2 * m))) (by omega) _ _ _ (geomEndOf (m := m) e f v).val

/-- At level `c = 1`, `geomConiveauLevelRightIdeal e 1` is identically `A.rightIdeal`! -/
theorem geomConiveauLevelRightIdeal_one_eq_rightIdeal {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    geomConiveauLevelRightIdeal (m := m) e 1 =
      (geometricConiveauStarAlgebra (m := m) e).rightIdeal := by
  ext f
  change (∀ v, (geomEndOf (m := m) e f v).val ∈ smoothConiveauSubspace 1 (2 * m) m toSpecX) ↔
    (∀ v, (geomEndOf (m := m) e f v).val ∈ smoothConiveauOneMiddleSubspace m toSpecX)
  rw [smoothConiveauSubspace_one_middle_eq (m := m) toSpecX]

/-- For `m ≥ 1`, level `c = m - 1` (and hence `c = m`) is unconditionally algebraic:
`geomConiveauLevelRightIdeal e (m - 1) ≤ primConiveauAlgRightIdeal e`! -/
theorem geomConiveauLevelRightIdeal_pred_le_alg {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    geomConiveauLevelRightIdeal (m := m) e (m - 1) ≤ primConiveauAlgRightIdeal (m := m) e := by
  intro f hf
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [← geomConiveauLevelRightIdeal_one_eq_rightIdeal (m := m) e]
    exact geomConiveauLevelRightIdeal_antitone (m := m) e (by omega : 1 ≤ m - 1) hf
  · exact hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := m - 1) (d := 2 * m) (p := m)
      toSpecX
      (fun Y d_Y toSpecY _ _ hdrop hcod _ ↦ by
        have hq : m - (2 * m - d_Y) = 0 ∨ m - (2 * m - d_Y) = 1 := by omega
        rcases hq with h0 | h1
        · rw [h0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
        · rw [h1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY)
      (geomEndOf (m := m) e f v).prop.2 (hf v)

/-- **ARBITRARY `m`-LAYER GEOMETRIC CONIVEAU SPECTRAL TOWER
(`geometric_multiLayer_coniveau_spectral_decomp`)**:
For every `m ≥ 1`, every smooth projective `2m`-fold `X^{2m}`, and every projective embedding `e`:
The orthogonal projectors `p_0, …, p_m` and layer differences `Δ_j = p_j - p_{j+1}` (`j : Fin m`)
of the filtration `N^m_sm ≤ N^{m-1}_sm ≤ … ≤ N¹_sm ≤ N⁰_sm = ⊤` satisfy:
1. `p 0 = 1`, `p ⟨1, _⟩ = A.coniveauIdempotent`, and **`Δ 0 = A.phantomIdempotent`**;
2. All `Δ_j` and `p_m` are pairwise orthogonal `⋆`-idempotents (`tr ≥ 0`);
3. `(∑ j : Fin m, Δ j) + p (Fin.last m) = 1`;
4. `tr(1) = (∑ j : Fin m, tr(Δ j)) + tr(p (Fin.last m))`;
5. `Δ 0 = 0 ↔ A.phantomSector = ⊥`! -/
theorem geometric_multiLayer_coniveau_spectral_decomp {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let I : Fin (m + 1) → Submodule ℚ A.hdgSub :=
      fun j ↦ geomConiveauLevelRightIdeal (m := m) e j.val
    let hR : ∀ j : Fin (m + 1), ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I j → r * a ∈ I j :=
      fun j {_} a hr ↦ geomConiveauLevelRightIdeal_mul_right (m := m) e j.val a hr
    let p : Fin (m + 1) → A.hdgSub := fun j ↦ A.rightIdealProj (I j) (hR j)
    let Δ : Fin m → A.hdgSub := fun j ↦ p j.castSucc - p j.succ
    p 0 = 1 ∧
    p ⟨1, by omega⟩ = A.coniveauIdempotent ∧
    Δ ⟨0, by omega⟩ = A.phantomIdempotent ∧
    (∀ j : Fin m, A.hdgStar (Δ j) = Δ j ∧ Δ j * Δ j = Δ j) ∧
    (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Δ j₁ * Δ j₂ = 0) ∧
    (∀ j : Fin m, Δ j * p (Fin.last m) = 0 ∧ p (Fin.last m) * Δ j = 0) ∧
    (∑ j : Fin m, Δ j) + p (Fin.last m) = 1 ∧
    A.hdgTr 1 = (∑ j : Fin m, A.hdgTr (Δ j)) + A.hdgTr (p (Fin.last m)) ∧
    (∀ j : Fin m, 0 ≤ A.hdgTr (Δ j)) ∧
    (Δ ⟨0, by omega⟩ = 0 ↔ A.phantomSector = ⊥) := by
  intro A I hR p Δ
  have hanti : ∀ i j : Fin (m + 1), i ≤ j → I j ≤ I i := fun i j hij ↦
    geomConiveauLevelRightIdeal_antitone (m := m) e hij
  have htower := A.coniveauTower_ortho_spectral_decomp I hR hanti
  have hp0 : p 0 = 1 := by
    have hI0 : I 0 = ⊤ := geomConiveauLevelRightIdeal_zero_eq_top (m := m) e
    have hspec := A.rightIdealProj_spec (I 0) (hR 0)
    exact (hspec.2.2.2.2.2.2 1 A.hdgStar_one (one_mul 1) (fun x ↦ by
      rw [hI0]; exact ⟨fun _ ↦ ⟨x, (one_mul x).symm⟩, fun _ ↦ trivial⟩)).symm
  have hp1 : p ⟨1, by omega⟩ = A.coniveauIdempotent := by
    have hI1 : I ⟨1, by omega⟩ = A.rightIdeal :=
      geomConiveauLevelRightIdeal_one_eq_rightIdeal (m := m) e
    have hspec := A.rightIdealProj_spec (I ⟨1, by omega⟩) (hR ⟨1, by omega⟩)
    have hcs := A.phantomIdempotent_properties
    exact (hspec.2.2.2.2.2.2 A.coniveauIdempotent hcs.1.2 hcs.2.1.2.1 (fun x ↦ by
      rw [hI1]
      exact (A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right).2.2.2.2.1 x
        |>.trans (by
          have heq : A.rightIdealProj A.rightIdeal A.rightIdeal_mul_right = A.coniveauIdempotent :=
            (A.rightIdealProj_spec A.rightIdeal A.rightIdeal_mul_right).2.2.2.2.2.2
              A.coniveauIdempotent hcs.1.2 hcs.2.1.2.1 (fun y ↦ by
                constructor
                · intro hy
                  exact ⟨y, ((A.mem_rightIdeal_iff_coniveauIdempotent_mul y).mp hy).symm⟩
                · rintro ⟨a, rfl⟩
                  exact A.rightIdeal_mul_right a hcs.2.2.2.2.1) |>.symm
          rw [heq]))).symm
  have hΔ0 : Δ ⟨0, by omega⟩ = A.phantomIdempotent := by
    change p ⟨0, by omega⟩ - p ⟨1, by omega⟩ = A.phantomIdempotent
    have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0eq, hp0, hp1]
    have hsum := A.coniveauIdempotent_add_phantomIdempotent
    exact (eq_sub_of_add_eq' hsum).symm
  have hsum1 : (∑ j : Fin m, Δ j) + p (Fin.last m) = 1 :=
    htower.2.2.2.1.trans hp0
  have htr1 : A.hdgTr 1 = (∑ j : Fin m, A.hdgTr (Δ j)) + A.hdgTr (p (Fin.last m)) := by
    rw [← hp0]; exact htower.2.2.2.2.1
  have hΔ0_iff : Δ ⟨0, by omega⟩ = 0 ↔ A.phantomSector = ⊥ := by
    rw [hΔ0]; exact A.phantomSector_eq_bot_iff.1.symm
  exact ⟨hp0, hp1, hΔ0, htower.1, htower.2.1, htower.2.2.1, hsum1, htr1,
    htower.2.2.2.2.2, hΔ0_iff⟩

/-- **SPECTRAL TRACE DECOMPOSITION (`geometric_multiLayer_trace_decomposition`)**:
For every `x ∈ A.hdgSub`, the trace decomposes exactly along the `m`-layer coniveau spectral
projectors: `tr(x) = (∑ j : Fin m, tr(Δ_j * x * Δ_j)) + tr(p_m * x * p_m)`! -/
theorem geometric_multiLayer_trace_decomposition {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (x : (geometricConiveauStarAlgebra (m := m) e).hdgSub) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let I : Fin (m + 1) → Submodule ℚ A.hdgSub :=
      fun j ↦ geomConiveauLevelRightIdeal (m := m) e j.val
    let hR : ∀ j : Fin (m + 1), ∀ {r : A.hdgSub} (a : A.hdgSub), r ∈ I j → r * a ∈ I j :=
      fun j {_} a hr ↦ geomConiveauLevelRightIdeal_mul_right (m := m) e j.val a hr
    let p : Fin (m + 1) → A.hdgSub := fun j ↦ A.rightIdealProj (I j) (hR j)
    let Δ : Fin m → A.hdgSub := fun j ↦ p j.castSucc - p j.succ
    A.hdgTr x = (∑ j : Fin m, A.hdgTr (Δ j * x * Δ j)) +
      A.hdgTr (p (Fin.last m) * x * p (Fin.last m)) := by
  intro A I hR p Δ
  have hspec := geometric_multiLayer_coniveau_spectral_decomp (m := m) hm e
  have h1 : x = (∑ j : Fin m, Δ j * x) + p (Fin.last m) * x := by
    calc x = 1 * x := (one_mul x).symm
      _ = ((∑ j : Fin m, Δ j) + p (Fin.last m)) * x := by rw [hspec.2.2.2.2.2.2.1]
      _ = (∑ j : Fin m, Δ j * x) + p (Fin.last m) * x := by rw [add_mul, Finset.sum_mul]
  have htr_idemp : ∀ (q : A.hdgSub), q * q = q → A.hdgTr (q * x * q) = A.hdgTr (q * x) := by
    intro q hq
    calc A.hdgTr (q * x * q) = A.hdgTr (q * (q * x)) := A.hdgTr_mul_comm (q * x) q
      _ = A.hdgTr ((q * q) * x) := by rw [mul_assoc]
      _ = A.hdgTr (q * x) := by rw [hq]
  have hpm_sq : p (Fin.last m) * p (Fin.last m) = p (Fin.last m) :=
    (A.rightIdealProj_spec (I (Fin.last m)) (hR (Fin.last m))).2.1
  conv_lhs => rw [h1, map_add, map_sum]
  rw [htr_idemp (p (Fin.last m)) hpm_sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (htr_idemp (Δ j) (hspec.2.2.2.1 j).2).symm

/-- **`⋆`-POSITIVE OPERATOR PHANTOM TRACE BOUND (`geometric_starPositive_phantom_trace_bound`)**:
For every `y ∈ A.hdgSub` (`⋆`-positive operator `y⋆ * y`):
1. `0 ≤ tr(e_Ph * (y⋆ * y)) ≤ tr(y⋆ * y)`,
2. `tr(e_Ph * (y⋆ * y)) = tr(y⋆ * y) ↔ y * e_con = 0`,
3. `tr(e_Ph * (y⋆ * y)) = 0 ↔ y * e_Ph = 0`! -/
theorem geometric_starPositive_phantom_trace_bound {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (y : (geometricConiveauStarAlgebra (m := m) e).hdgSub) :
    let A := geometricConiveauStarAlgebra (m := m) e
    0 ≤ A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) ∧
    A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) ≤ A.hdgTr (A.hdgStar y * y) ∧
    (A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) = A.hdgTr (A.hdgStar y * y) ↔
      y * A.coniveauIdempotent = 0) ∧
    (A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) = 0 ↔ y * A.phantomIdempotent = 0) := by
  intro A
  rcases A.phantomIdempotent_properties with ⟨⟨hp_st, hc_st⟩, ⟨hp_sq, hc_sq, _, _⟩, _, _, _⟩
  have htr_p : A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) =
      A.starInner (y * A.phantomIdempotent) (y * A.phantomIdempotent) := by
    change A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) =
      A.hdgTr (A.hdgStar (y * A.phantomIdempotent) * (y * A.phantomIdempotent))
    rw [A.hdgStar_mul, hp_st]
    calc A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y))
        = A.hdgTr ((A.phantomIdempotent * A.phantomIdempotent) * (A.hdgStar y * y)) := by
          rw [hp_sq]
      _ = A.hdgTr (A.phantomIdempotent * (A.phantomIdempotent * (A.hdgStar y * y))) := by
          rw [mul_assoc]
      _ = A.hdgTr ((A.phantomIdempotent * (A.hdgStar y * y)) * A.phantomIdempotent) :=
          A.hdgTr_mul_comm _ _
      _ = A.hdgTr ((A.phantomIdempotent * A.hdgStar y) * (y * A.phantomIdempotent)) := by
          simp only [mul_assoc]
  have htr_c : A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) =
      A.starInner (y * A.coniveauIdempotent) (y * A.coniveauIdempotent) := by
    change A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) =
      A.hdgTr (A.hdgStar (y * A.coniveauIdempotent) * (y * A.coniveauIdempotent))
    rw [A.hdgStar_mul, hc_st]
    calc A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y))
        = A.hdgTr ((A.coniveauIdempotent * A.coniveauIdempotent) * (A.hdgStar y * y)) := by
          rw [hc_sq]
      _ = A.hdgTr (A.coniveauIdempotent * (A.coniveauIdempotent * (A.hdgStar y * y))) := by
          rw [mul_assoc]
      _ = A.hdgTr ((A.coniveauIdempotent * (A.hdgStar y * y)) * A.coniveauIdempotent) :=
          A.hdgTr_mul_comm _ _
      _ = A.hdgTr ((A.coniveauIdempotent * A.hdgStar y) * (y * A.coniveauIdempotent)) := by
          simp only [mul_assoc]
  have hsum : A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) +
      A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) = A.hdgTr (A.hdgStar y * y) := by
    rw [← map_add, ← add_mul, A.coniveauIdempotent_add_phantomIdempotent, one_mul]
  have hnn_p : 0 ≤ A.hdgTr (A.phantomIdempotent * (A.hdgStar y * y)) := by
    rw [htr_p]; exact A.starInner_nonneg _
  have hnn_c : 0 ≤ A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) := by
    rw [htr_c]; exact A.starInner_nonneg _
  refine ⟨hnn_p, by linarith, ?_, ?_⟩
  · constructor
    · intro heq
      have hc0 : A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) = 0 := by linarith
      rw [htr_c] at hc0
      exact (A.starInner_self_eq_zero_iff _).mp hc0
    · intro h0
      have hc0 : A.hdgTr (A.coniveauIdempotent * (A.hdgStar y * y)) = 0 := by
        rw [htr_c, h0]; exact A.starInner_zero_left 0
      linarith
  · rw [htr_p]; exact A.starInner_self_eq_zero_iff _

end GeometricMultiLayerSpectralTower

end HodgeConjecture.DefectAlgebra
