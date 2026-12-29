/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ProductFubiniTrace
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Phase 45B: Universal Smooth-Projective Künneth Isomorphism and External Algebraic Cycle Product

With **zero new `structure`s**, **zero custom `axiom`s**, and **zero `sorry`s**, this module proves
two fundamental universal theorems for every pair of smooth complex projective varieties
`(X^{d₁}, Y^{d₂})`:

1. **Universal Rational Künneth Isomorphism and Hodge Bidegree Compatibility (`SECTION 1`)**:
   - `smoothProjective_prod_finrank_eq`: Via the good-cover `C^∞` de Rham Mayer–Vietoris Five Lemma,
     `b_k(X × Y) = ∑_{a + b = k} b_a(X) · b_b(Y)`.
   - `smoothProjective_kunnethMap_injective`: Injectivity of `Φ_k^ℚ` via Fubini trace
     (`smoothProjective_traceTop_prod_cup`) and non-degeneracy of Poincaré duality.
   - `smoothProjective_kunneth_bijective` & `smoothProjective_kunneth_equiv`:
     `H^k(X × Y, ℚ) ≃ₗ[ℚ] ⨁_{a + b = k} H^a(X, ℚ) ⊗_ℚ H^b(Y, ℚ)`.
   - `smoothProjective_kunneth_hodgePiece_eq`: Full `(r, s)`-Hodge bidegree decomposition under
     Künneth `H^{r, k - r}(X × Y) = ⨁_{a, r₁} H^{r₁, a - r₁}(X) boxtimes H^{r - r₁, …}(Y)`.
2. **Nullstellensatz Integrality and Unconditional External Algebraic Cycle Product (`SECTION 2`)**:
   - `tensorProduct_isDomain_of_finiteType_isAlgClosed`: The tensor product of finitely generated
     `ULift ℂ`-integral domains is an integral domain via Mathlib `IsJacobsonRing` + Zariski's Lemma.
   - `irreducibleCycleClass_prod_eq_externalProd`:
     `cl_{p + q}([Z₁ × Z₂]) = pr₁^*(cl_p([Z₁])) ⌣ pr₂^*(cl_q([Z₂]))`.
   - `externalProd_mem_canonicalAlgebraicClasses`, `prodFst_pullback_mem_canonicalAlgebraicClasses`,
     `prodSnd_pullback_mem_canonicalAlgebraicClasses`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Cohomology HodgeConjecture.Statement
open CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

universe u

namespace HodgeConjecture.Research

-- === SECTION 1A: Shifted / Product Cochain Complexes and Real C^∞ External Product ===

section ShiftedAndPiCochainComplexes

/-- Degree cast along `h : m = n` for a `SimpleCochainComplex`. -/
private def scObjCast {K : Type*} [Field K] (C : SimpleCochainComplex K) {m n : ℕ} (h : m = n) :
    C.obj m ≃ₗ[K] C.obj n := by
  subst h; exact LinearEquiv.refl K _

private lemma scObjCast_refl {K : Type*} [Field K] (C : SimpleCochainComplex K) {m : ℕ}
    (x : C.obj m) : scObjCast C rfl x = x := rfl

private lemma scObjCast_d {K : Type*} [Field K] (C : SimpleCochainComplex K) {m n : ℕ}
    (h : m = n) (x : C.obj m) :
    C.d n (scObjCast C h x) = scObjCast C (congrArg (· + 1) h) (C.d m x) := by
  subst h; rfl

private lemma scObjCast_trans {K : Type*} [Field K] (C : SimpleCochainComplex K) {m n p : ℕ}
    (h₁ : m = n) (h₂ : n = p) (x : C.obj m) :
    scObjCast C h₂ (scObjCast C h₁ x) = scObjCast C (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Shifted cochain complex `(C[a])^k = Fin (if a ≤ k then 1 else 0) → C^{k - a}` with
Koszul-signed differential `(-1)^a • d_C`. -/
private def shiftComplex (a : ℕ) (C : SimpleCochainComplex ℂ) : SimpleCochainComplex ℂ where
  obj k := Fin (if a ≤ k then 1 else 0) → C.obj (k - a)
  addCommGroup _ := Pi.addCommGroup
  module _ := Pi.module _ _ _
  d k :=
    if h : a ≤ k then
      { toFun := fun x _ ↦
          ((-1 : ℂ) ^ a) • scObjCast C (by omega : k - a + 1 = k + 1 - a)
            (C.d (k - a) (x ⟨0, by simp [h]⟩))
        map_add' := fun x y ↦ by funext _; simp [map_add, smul_add]
        map_smul' := fun c x ↦ by
          funext _; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm c] }
    else 0
  d_comp_d k x := by
    by_cases h : a ≤ k
    · have h1 : a ≤ k + 1 := by omega
      funext j
      simp only [h, h1, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        scObjCast_d, C.d_comp_d, map_zero, smul_zero]
      rfl
    · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]

private lemma shiftComplex_d_of_le (a : ℕ) (C : SimpleCochainComplex ℂ) {k : ℕ} (h : a ≤ k)
    (x : (shiftComplex a C).obj k) (j : Fin (if a ≤ k + 1 then 1 else 0)) :
    ((shiftComplex a C).d k x) j =
      ((-1 : ℂ) ^ a) • scObjCast C (by omega : k - a + 1 = k + 1 - a)
        (C.d (k - a) (x ⟨0, by simp [h]⟩)) := by
  dsimp only [shiftComplex]
  simp only [h, ↓reduceDIte]
  rfl

private lemma shiftComplex_d_of_not_le (a : ℕ) (C : SimpleCochainComplex ℂ) {k : ℕ} (h : ¬ a ≤ k)
    (x : (shiftComplex a C).obj k) :
    (shiftComplex a C).d k x = 0 := by
  dsimp only [shiftComplex]
  simp only [h, ↓reduceDIte]
  rfl

/-- Functorial action of `shiftComplex a` on `SimpleCochainHom`. -/
private def shiftHom (a : ℕ) {A B : SimpleCochainComplex ℂ} (φ : SimpleCochainHom A B) :
    SimpleCochainHom (shiftComplex a A) (shiftComplex a B) where
  f k :=
    { toFun := fun x j ↦ φ.f (k - a) (x j)
      map_add' := fun _ _ ↦ by funext _; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by funext _; exact map_smul _ _ _ }
  comm k x := by
    let xB : (shiftComplex a B).obj k := fun i ↦ φ.f (k - a) (x i)
    by_cases h : a ≤ k
    · funext j
      change ((shiftComplex a B).d k xB) j = φ.f (k + 1 - a) (((shiftComplex a A).d k x) j)
      rw [shiftComplex_d_of_le a B h xB j, shiftComplex_d_of_le a A h x j, φ.comm, map_smul]
      congr 1
      have hcast : ∀ {m n : ℕ} (hmn : m = n) (y : A.obj m),
          scObjCast B hmn (φ.f m y) = φ.f n (scObjCast A hmn y) := by
        rintro m _ rfl y; rfl
      exact hcast (by omega) _
    · funext j
      change ((shiftComplex a B).d k xB) j = φ.f (k + 1 - a) (((shiftComplex a A).d k x) j)
      rw [shiftComplex_d_of_not_le a B h xB, shiftComplex_d_of_not_le a A h x]
      exact (map_zero (φ.f (k + 1 - a))).symm

/-- Exactness preservation of `shiftComplex a` on `SimpleCochainSES`. -/
private def shiftSES (a : ℕ) {A B C : SimpleCochainComplex ℂ} (S : SimpleCochainSES A B C) :
    SimpleCochainSES (shiftComplex a A) (shiftComplex a B) (shiftComplex a C) where
  i := shiftHom a S.i
  p := shiftHom a S.p
  i_inj k x y hxy := by
    funext j
    exact S.i_inj (k - a) (congrFun hxy j)
  p_surj k z := by
    by_cases h : a ≤ k
    · obtain ⟨b, hb⟩ := S.p_surj (k - a) (z ⟨0, by simp [h]⟩)
      refine ⟨fun _ ↦ b, funext fun j ↦ ?_⟩
      have hj : j = ⟨0, by simp [h]⟩ := Fin.ext (by have := j.isLt; simp [h] at this; omega)
      subst hj; exact hb
    · refine ⟨0, funext fun j ↦ ?_⟩
      have : j.val < 0 := by simpa [h] using j.isLt
      exact absurd this (Nat.not_lt_zero _)
  exact k y := by
    constructor
    · intro hp
      by_cases h : a ≤ k
      · have hp0 : S.p.f (k - a) (y ⟨0, by simp [h]⟩) = 0 := congrFun hp ⟨0, by simp [h]⟩
        obtain ⟨x₀, hx₀⟩ := (S.exact (k - a) _).mp hp0
        refine ⟨fun _ ↦ x₀, funext fun j ↦ ?_⟩
        have hj : j = ⟨0, by simp [h]⟩ := Fin.ext (by have := j.isLt; simp [h] at this; omega)
        subst hj; exact hx₀
      · refine ⟨0, funext fun j ↦ ?_⟩
        have : j.val < 0 := by simpa [h] using j.isLt
        exact absurd this (Nat.not_lt_zero _)
    · rintro ⟨x, rfl⟩
      funext j
      exact (S.exact (k - a) (S.i.f (k - a) (x j))).mpr ⟨x j, rfl⟩

/-- Cohomology of a shifted complex:
`H^k(C[a]) ≃ₗ[ℂ] (Fin (if a ≤ k then 1 else 0) → H^{k-a}(C))`. -/
private def shiftComplexCohomEquiv (a : ℕ) (C : SimpleCochainComplex ℂ) (k : ℕ) :
    (shiftComplex a C).H k ≃ₗ[ℂ] (Fin (if a ≤ k then 1 else 0) → C.H (k - a)) := by
  by_cases h : a ≤ k
  · have hsign_ne : ((-1 : ℂ) ^ a) ≠ 0 := pow_ne_zero a (by norm_num)
    let j0 : Fin (if a ≤ k then 1 else 0) := ⟨0, by simp [h]⟩
    have hj_uniq : ∀ j : Fin (if a ≤ k then 1 else 0), j = j0 := fun j ↦ by
      apply Fin.ext
      have hlt : j.val < 1 := by simpa [h] using j.isLt
      change j.val = 0
      omega
    let fwdZ : (shiftComplex a C).Z k →ₗ[ℂ] (Fin (if a ≤ k then 1 else 0) → C.H (k - a)) :=
      { toFun := fun z _ ↦
          C.mkClass (z.val j0) (by
            have hker : (shiftComplex a C).d k z.val = 0 := z.prop
            have hdz := congrFun hker ⟨0, by simp [show a ≤ k + 1 by omega]⟩
            rw [shiftComplex_d_of_le a C h] at hdz
            have h1 := (smul_eq_zero.mp hdz).resolve_left hsign_ne
            exact (scObjCast C (by omega : k - a + 1 = k + 1 - a)).injective
              (h1.trans (map_zero _).symm))
        map_add' := fun _ _ ↦ by funext _; rfl
        map_smul' := fun _ _ ↦ by funext _; rfl }
    let fwd : (shiftComplex a C).H k →ₗ[ℂ] (Fin (if a ≤ k then 1 else 0) → C.H (k - a)) :=
      Submodule.liftQ ((shiftComplex a C).B k) fwdZ (by
        intro z hz
        funext _
        cases k with
        | zero =>
          rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz
          subst hz; rfl
        | succ k' =>
          rcases hz with ⟨y, hy⟩
          by_cases h' : a ≤ k'
          · have hksub : k' + 1 - a = (k' - a) + 1 := by omega
            have hdy : ((-1 : ℂ) ^ a) • scObjCast C hksub.symm
                (C.d (k' - a) (y ⟨0, by simp [h']⟩)) = z.val j0 := by
              have h1 := congrFun hy j0
              rwa [shiftComplex_d_of_le a C h'] at h1
            have hdz : C.d (k' + 1 - a) (z.val j0) = 0 := by
              have hker : (shiftComplex a C).d (k' + 1) z.val = 0 := z.prop
              have h1 := congrFun hker ⟨0, by simp [show a ≤ k' + 2 by omega]⟩
              rw [shiftComplex_d_of_le a C h] at h1
              have h2 := (smul_eq_zero.mp h1).resolve_left hsign_ne
              exact (scObjCast C (by omega : k' + 1 - a + 1 = k' + 2 - a)).injective
                (h2.trans (map_zero _).symm)
            have hmk_zero : ∀ {n m : ℕ} (hm : n = m + 1) (w : C.obj n)
                (hw : C.d n w = 0) (v : C.obj m),
                scObjCast C hm.symm (C.d m v) = w → C.mkClass w hw = 0 := by
              rintro _ m rfl w hw v hv
              exact (C.mkClass_eq_zero_succ hw).mpr ⟨v, hv⟩
            refine hmk_zero hksub (z.val j0) hdz (((-1 : ℂ) ^ a) • y ⟨0, by simp [h']⟩) ?_
            rw [map_smul, map_smul]; exact hdy
          · have hy0 : (shiftComplex a C).d k' y = 0 := shiftComplex_d_of_not_le a C h' y
            have hz0 : z.val = 0 := by
              have hy' : (shiftComplex a C).d k' y = z.val := hy
              rw [← hy', hy0]
            have hz0' : z = 0 := Subtype.ext hz0
            subst hz0'; rfl)
    let bwdSingle : C.H (k - a) →ₗ[ℂ] (shiftComplex a C).H k :=
      Submodule.liftQ (C.B (k - a))
        { toFun := fun w ↦
            (shiftComplex a C).mkClass (fun _ ↦ w.val) (by
              funext j
              have hw0 : C.d (k - a) w.val = 0 := w.prop
              rw [shiftComplex_d_of_le a C h (fun _ ↦ w.val) j, hw0, map_zero, smul_zero]; rfl)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (by
          intro w hw
          by_cases hka : k - a = 0
          · have hbot : C.B (k - a) = ⊥ := by rw [hka]; rfl
            rw [hbot, Submodule.mem_bot] at hw; subst hw; rfl
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hka
            have hk_pos : 0 < k := by omega
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
            have h' : a ≤ k' := by omega
            have hm_eq : m = k' - a := by omega
            subst hm_eq
            have hB : ∃ v : C.obj (k' - a), scObjCast C hm.symm (C.d (k' - a) v) = w.val := by
              have haux : ∀ {n : ℕ} (hn : n = k' - a + 1) (u : C.Z n),
                  u ∈ C.B n →
                    ∃ v : C.obj (k' - a), scObjCast C hn.symm (C.d (k' - a) v) = u.val := by
                rintro _ rfl u hu
                rcases hu with ⟨v, hv⟩
                exact ⟨v, hv⟩
              exact haux hm w hw
            obtain ⟨v, hv⟩ := hB
            let w_sh : (shiftComplex a C).obj (k' + 1) := fun _ ↦ w.val
            have hcl : (shiftComplex a C).d (k' + 1) w_sh = 0 := by
              funext j
              have hw0 : C.d (k' + 1 - a) w.val = 0 := w.prop
              rw [shiftComplex_d_of_le a C h w_sh j, hw0, map_zero, smul_zero]; rfl
            change (shiftComplex a C).mkClass w_sh hcl = 0
            rw [SimpleCochainComplex.mkClass_eq_zero_succ]
            let v_sh : (shiftComplex a C).obj k' := fun _ ↦ (((-1 : ℂ) ^ a)⁻¹) • v
            refine ⟨v_sh, funext fun j ↦ ?_⟩
            rw [shiftComplex_d_of_le a C h' v_sh j, map_smul, map_smul, smul_smul,
              mul_inv_cancel₀ hsign_ne, one_smul]
            exact hv)
    let bwd : (Fin (if a ≤ k then 1 else 0) → C.H (k - a)) →ₗ[ℂ] (shiftComplex a C).H k :=
      bwdSingle.comp (LinearMap.proj j0)
    exact LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun g ↦ by
        funext j
        rw [hj_uniq j, LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [bwd, LinearMap.comp_apply, LinearMap.proj_apply]
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (g j0)
        rw [← hw]; rfl)
      (LinearMap.ext fun x ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext; funext j
        exact congrArg z.val (hj_uniq j).symm)
  · have hsub₁ : Subsingleton ((shiftComplex a C).H k) := by
      have h0 : Subsingleton ((shiftComplex a C).obj k) := by
        refine ⟨fun x y ↦ funext fun j ↦ ?_⟩
        have : j.val < 0 := by simpa [h] using j.isLt
        exact absurd this (Nat.not_lt_zero _)
      infer_instance
    have hsub₂ : Subsingleton (Fin (if a ≤ k then 1 else 0) → C.H (k - a)) := by
      refine ⟨fun x y ↦ funext fun j ↦ ?_⟩
      have : j.val < 0 := by simpa [h] using j.isLt
      exact absurd this (Nat.not_lt_zero _)
    exact LinearEquiv.ofLinearMap 0 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- Finite product `SimpleCochainComplex` over an index type `ι`. -/
private def piComplex {ι : Type} (C : ι → SimpleCochainComplex ℂ) : SimpleCochainComplex ℂ where
  obj k := (i : ι) → (C i).obj k
  addCommGroup _ := Pi.addCommGroup
  module _ := Pi.module _ _ _
  d k :=
    { toFun := fun x i ↦ (C i).d k (x i)
      map_add' := fun _ _ ↦ by funext _; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by funext _; exact map_smul _ _ _ }
  d_comp_d k x := by funext i; exact (C i).d_comp_d k (x i)

private def piHom {ι : Type} {A B : ι → SimpleCochainComplex ℂ}
    (φ : ∀ i, SimpleCochainHom (A i) (B i)) :
    SimpleCochainHom (piComplex A) (piComplex B) where
  f k :=
    { toFun := fun x i ↦ (φ i).f k (x i)
      map_add' := fun _ _ ↦ by funext _; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by funext _; exact map_smul _ _ _ }
  comm k x := by funext i; exact (φ i).comm k (x i)

private def piSES {ι : Type} {A B C : ι → SimpleCochainComplex ℂ}
    (S : ∀ i, SimpleCochainSES (A i) (B i) (C i)) :
    SimpleCochainSES (piComplex A) (piComplex B) (piComplex C) where
  i := piHom fun i ↦ (S i).i
  p := piHom fun i ↦ (S i).p
  i_inj k x y hxy := funext fun i ↦ (S i).i_inj k (congrFun hxy i)
  p_surj k z := by
    choose b hb using fun i ↦ (S i).p_surj k (z i)
    exact ⟨b, funext hb⟩
  exact k y := by
    constructor
    · intro hp
      choose x hx using fun i ↦ ((S i).exact k (y i)).mp (congrFun hp i)
      exact ⟨x, funext hx⟩
    · rintro ⟨x, rfl⟩
      funext i
      exact ((S i).exact k _).mpr ⟨x i, rfl⟩

/-- Cohomology commutes with arbitrary products of cochain complexes:
`H^k(∏_i C_i) ≃ₗ[ℂ] ∏_i H^k(C_i)`. -/
private def piComplexCohomEquiv {ι : Type} (C : ι → SimpleCochainComplex ℂ) (k : ℕ) :
    (piComplex C).H k ≃ₗ[ℂ] ((i : ι) → (C i).H k) := by
  let fwdZ : (piComplex C).Z k →ₗ[ℂ] ((i : ι) → (C i).H k) :=
    { toFun := fun z i ↦
        (C i).mkClass (z.val i) (congrFun (show (piComplex C).d k z.val = 0 from z.prop) i)
      map_add' := fun _ _ ↦ by funext _; rfl
      map_smul' := fun _ _ ↦ by funext _; rfl }
  let fwd : (piComplex C).H k →ₗ[ℂ] ((i : ι) → (C i).H k) :=
    Submodule.liftQ ((piComplex C).B k) fwdZ (by
      intro z hz
      funext i
      cases k with
      | zero =>
        rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz; rfl
      | succ k' =>
        rcases hz with ⟨y, hy⟩
        have hdz : (C i).d (k' + 1) (z.val i) = 0 :=
          congrFun (show (piComplex C).d (k' + 1) z.val = 0 from z.prop) i
        exact ((C i).mkClass_eq_zero_succ hdz).mpr ⟨y i, congrFun hy i⟩)
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      cases k with
      | zero =>
        change Submodule.Quotient.mk z = 0
        rw [Submodule.Quotient.mk_eq_zero, SimpleCochainComplex.B, Submodule.mem_bot]
        apply Subtype.ext; funext i
        have hi := congrFun hx i
        have hdz : (C i).d 0 (z.val i) = 0 :=
          congrFun (show (piComplex C).d 0 z.val = 0 from z.prop) i
        exact ((C i).mkClass_eq_zero_zero hdz).mp hi
      | succ k' =>
        have hex : ∀ i, ∃ y : (C i).obj k', (C i).d k' y = z.val i := fun i ↦ by
          have hdz : (C i).d (k' + 1) (z.val i) = 0 :=
            congrFun (show (piComplex C).d (k' + 1) z.val = 0 from z.prop) i
          exact ((C i).mkClass_eq_zero_succ hdz).mp (congrFun hx i)
        choose y hy using hex
        change Submodule.Quotient.mk z = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨y, funext hy⟩
    · intro g
      have hrep : ∀ i, ∃ w : (C i).Z k, Submodule.Quotient.mk w = g i := fun i ↦
        Submodule.Quotient.mk_surjective _ (g i)
      choose w hw using hrep
      let z : (piComplex C).Z k := ⟨fun i ↦ (w i).val,
        LinearMap.mem_ker.mpr (funext fun i ↦ LinearMap.mem_ker.mp (w i).prop)⟩
      refine ⟨Submodule.Quotient.mk z, funext fun i ↦ ?_⟩
      exact hw i
  exact LinearEquiv.ofBijective fwd hfwd_bij

/-- Degree cast on `RealCInfForm E M` along `h : a = b` (works for ANY real `C^∞` manifold). -/
private def realFormCastDeg {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {a b : ℕ} (h : a = b) : RealCInfForm E M a ≃ₗ[ℂ] RealCInfForm E M b := by
  subst h; exact LinearEquiv.refl ℂ _

/-- Wedge product on `RealCInfForm (Fin n → ℂ) M`. -/
private def realCInfWedge (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M] (p q : ℕ)
    (α : RealCInfForm (Fin n → ℂ) M p) (β : RealCInfForm (Fin n → ℂ) M q) :
    RealCInfForm (Fin n → ℂ) M (p + q) where
  inChart e he w := altWedge (α.inChart e he w) (β.inChart e he w)
  zero_outside e he w hw := by rw [α.zero_outside e he w hw, altWedge_zero_left_form]
  contDiffOn e he :=
    ((altWedgeCLM n p q).contDiff.comp_contDiffOn (α.contDiffOn e he)).clm_apply (β.contDiffOn e he)
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    rw [altWedge_compContinuousLinearMap, α.pullback_compat e₁ he₁ e₂ he₂ w hw,
      β.pullback_compat e₁ he₁ e₂ he₂ w hw]

private lemma realCInfWedge_add_right {n p q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (α : RealCInfForm (Fin n → ℂ) M p) (β₁ β₂ : RealCInfForm (Fin n → ℂ) M q) :
    realCInfWedge n M p q α (β₁ + β₂) =
      realCInfWedge n M p q α β₁ + realCInfWedge n M p q α β₂ := by
  apply RealCInfForm.ext; intro e he w
  exact altWedge_add_right _ _ _

private lemma realCInfWedge_smul_right {n p q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (α : RealCInfForm (Fin n → ℂ) M p) (c : ℂ) (β : RealCInfForm (Fin n → ℂ) M q) :
    realCInfWedge n M p q α (c • β) = c • realCInfWedge n M p q α β := by
  apply RealCInfForm.ext; intro e he w
  exact altWedge_smul_right c (α.inChart e he w) (β.inChart e he w)

private lemma realCInfWedge_zero_left {n p q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (β : RealCInfForm (Fin n → ℂ) M q) :
    realCInfWedge n M p q 0 β = 0 := by
  apply RealCInfForm.ext; intro e he w
  exact altWedge_zero_left_form _

/-- Graded Leibniz rule `d(α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ` for `RealCInfForm (Fin n → ℂ)`. -/
private lemma realCInfExtDeriv_wedge {n p q : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (α : RealCInfForm (Fin n → ℂ) M p) (β : RealCInfForm (Fin n → ℂ) M q) :
    realCInfExtDeriv (Fin n → ℂ) M (p + q) (realCInfWedge n M p q α β) =
      realFormCastDeg (Nat.succ_add p q)
        (realCInfWedge n M (p + 1) q (realCInfExtDeriv (Fin n → ℂ) M p α) β) +
      ((-1 : ℂ) ^ p) • realCInfWedge n M p (q + 1) α (realCInfExtDeriv (Fin n → ℂ) M q β) := by
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [realCInfExtDeriv_inChart_of_mem _ e he hw, RealCInfForm.inChart_add,
      RealCInfForm.inChart_smul]
    have hα : DifferentiableAt ℝ (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
      ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hcast_eq : ∀ {m : ℕ} (hm : p + 1 + q = m)
        (η : RealCInfForm (Fin n → ℂ) M (p + 1 + q)),
        (realFormCastDeg hm η).inChart e he w = altDomCast hm (η.inChart e he w) := by
      rintro _ rfl η; ext v; rfl
    rw [hcast_eq (Nat.succ_add p q)]
    change extDeriv (fun y ↦ altWedge (α.inChart e he y) (β.inChart e he y)) w =
      altDomCast (Nat.succ_add p q)
        (altWedge ((realCInfExtDeriv (Fin n → ℂ) M p α).inChart e he w) (β.inChart e he w)) +
      ((-1 : ℂ) ^ p) •
        altWedge (α.inChart e he w) ((realCInfExtDeriv (Fin n → ℂ) M q β).inChart e he w)
    rw [realCInfExtDeriv_inChart_of_mem α e he hw, realCInfExtDeriv_inChart_of_mem β e he hw]
    exact extDeriv_altWedge hα hβ
  · rw [(realCInfExtDeriv (Fin n → ℂ) M (p + q) _).zero_outside e he w hw,
      RealCInfForm.inChart_add, RealCInfForm.inChart_smul,
      (realFormCastDeg _ _).zero_outside e he w hw,
      (realCInfWedge n M p (q + 1) _ _).zero_outside e he w hw, smul_zero, add_zero]

/-- Pullback commutes with `realCInfWedge` for every `RealSmoothMap`. -/
private lemma realCInfPullbackForm_wedge {n₁ n₂ p q : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℝ, Fin n₁ → ℂ)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℝ, Fin n₂ → ℂ)) ∞ M₂]
    (f : RealSmoothMap (Fin n₁ → ℂ) (Fin n₂ → ℂ) M₁ M₂)
    (α : RealCInfForm (Fin n₂ → ℂ) M₂ p) (β : RealCInfForm (Fin n₂ → ℂ) M₂ q) :
    realCInfPullbackForm f (p + q) (realCInfWedge n₂ M₂ p q α β) =
      realCInfWedge n₁ M₁ p q (realCInfPullbackForm f p α) (realCInfPullbackForm f q β) := by
  apply RealCInfForm.ext; intro e₁ he₁ w
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt (Fin n₂ → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin n₂ → ℂ) M₂ := chart_mem_atlas _ _
    have hmem₂ : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    rw [realCInfPullbackForm_inChart_of_mem f _ he₁ he₂ hw hmem₂]
    change (altWedge (α.inChart e₂ he₂ _) (β.inChart e₂ he₂ _)).compContinuousLinearMap _ =
      altWedge ((realCInfPullbackForm f p α).inChart e₁ he₁ w)
        ((realCInfPullbackForm f q β).inChart e₁ he₁ w)
    rw [realCInfPullbackForm_inChart_of_mem f α he₁ he₂ hw hmem₂,
      realCInfPullbackForm_inChart_of_mem f β he₁ he₂ hw hmem₂,
      altWedge_compContinuousLinearMap]
  · rw [(realCInfPullbackForm f (p + q) _).zero_outside e₁ he₁ w hw,
      (realCInfWedge n₁ M₁ p q _ _).zero_outside e₁ he₁ w hw]

private lemma realCInfPullbackForm_castDeg {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) {a b : ℕ} (h : a = b) (η : RealCInfForm E₂ M₂ a) :
    realCInfPullbackForm f b (realFormCastDeg h η) =
      realFormCastDeg h (realCInfPullbackForm f a η) := by
  subst h; rfl

/-- Cochain morphism induced by pullback along any `RealSmoothMap`. -/
private def realPullbackCochainHom {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) :
    SimpleCochainHom (realCInfDeRhamComplex E₂ M₂) (realCInfDeRhamComplex E₁ M₁) where
  f m := realCInfPullbackForm f m
  comm m ξ := realCInfExtDeriv_pullbackForm f m ξ

end ShiftedAndPiCochainComplexes

-- === SECTION 1B: Good-Cover C^∞ de Rham Künneth Isomorphism and Betti Product Formula ===

section GoodCoverDeRhamKunneth

/-- Open cylinder `M × W ⊆ M × N` for any open set `W : Opens N`. -/
private def prodOpen (M : Type u) {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (W : Opens N) : Opens (M × N) :=
  ⟨Set.univ ×ˢ (W : Set N), isOpen_univ.prod W.isOpen⟩

private lemma prodOpen_sup (M : Type u) {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (W₁ W₂ : Opens N) : prodOpen M (W₁ ⊔ W₂) = prodOpen M W₁ ⊔ prodOpen M W₂ := by
  ext ⟨m, y⟩; simp [prodOpen]

private lemma prodOpen_inf (M : Type u) {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (W₁ W₂ : Opens N) : prodOpen M (W₁ ⊓ W₂) = prodOpen M W₁ ⊓ prodOpen M W₂ := by
  ext ⟨m, y⟩; simp [prodOpen]

private lemma prodOpen_top (M N : Type u) [TopologicalSpace M] [TopologicalSpace N] :
    prodOpen M (⊤ : Opens N) = ⊤ := by
  ext ⟨m, y⟩; simp [prodOpen]

/-- Smooth first projection `prodOpen M W → M`. -/
private def prodOpenFstMap {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    (W : Opens N) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₁ M
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin d₁ → ℂ) (prodOpen M W) M := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  exact (holomorphic_toRealSmoothMap (prodManifoldFstHolo d₁ d₂ M N)).comp
    (RealSmoothMap.opensSubtypeVal (E := Fin (d₁ + d₂) → ℂ) (prodOpen M W))

/-- Smooth second projection `prodOpen M W → W`. -/
private def prodOpenSndMap {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    (W : Opens N) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin d₂ → ℂ) (prodOpen M W) W := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  refine RealSmoothMap.ofLocalChart (fun p ↦ ⟨p.val.2, p.prop.2⟩)
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk fun p ↦ p.prop.2) fun p ↦ ?_
  let eM := chartAt (Fin d₁ → ℂ) p.val.1
  let eN := chartAt (Fin d₂ → ℂ) p.val.2
  let eP := prodComplexChart eM eN
  let ePW := eP.subtypeRestr ⟨p⟩
  let y : W := ⟨p.val.2, p.prop.2⟩
  let eW := eN.subtypeRestr ⟨y⟩
  have hpP : p.val ∈ eP.source := by
    rw [prodComplexChart_source]; exact ⟨mem_chart_source _ _, mem_chart_source _ _⟩
  refine ⟨ePW, chart_mem_atlas _ p, eW, chart_mem_atlas _ y,
    mem_chart_source _ p, mem_chart_source _ y, ?_⟩
  have hev : (eW ∘ (fun q : prodOpen M W ↦ (⟨q.val.2, q.prop.2⟩ : W)) ∘ ePW.symm) =ᶠ[
      𝓝 (ePW p)] (finSplitProj₂ d₁ d₂) := by
    filter_upwards [ePW.open_target.mem_nhds (ePW.map_source (mem_chart_source _ p))] with w hw
    have hwP : w ∈ eP.target := hw.1
    rw [prodComplexChart_target] at hwP
    have hsym : (ePW.symm w).val = eP.symm w := eP.subtypeRestr_symm_apply ⟨p⟩ hw
    change eN ((ePW.symm w).val.2) = ((finAppendCLE d₁ d₂).symm w).2
    rw [hsym]
    exact eN.right_inv hwP.2
  exact (finSplitProj₂ d₁ d₂).contDiff.contDiffAt.congr_of_eventuallyEq hev

/-- Smooth homotopy equivalence `prodOpen M W ≃ M` whenever `W` is smoothly contractible! -/
private def prodOpen_homotopyEquiv_left {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    (W : Opens N)
    (e : letI := isManifold_real_infty d₂ N
      RealSmoothHomotopyEquiv (Fin d₂ → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1}) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₁ M
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    RealSmoothHomotopyEquiv (Fin (d₁ + d₂) → ℂ) (Fin d₁ → ℂ) (prodOpen M W) M := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  let y₀ : W := e.invFun.toFun PUnit.unit
  let fwd := prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W
  let bwd : RealSmoothMap (Fin d₁ → ℂ) (Fin (d₁ + d₂) → ℂ) M (prodOpen M W) :=
    RealSmoothMap.ofLocalChart (fun m ↦ ⟨(m, y₀.val), ⟨trivial, y₀.prop⟩⟩)
      ((continuous_id.prodMk continuous_const).subtype_mk fun _ ↦ ⟨trivial, y₀.prop⟩) fun m ↦ by
        let eM := chartAt (Fin d₁ → ℂ) m
        let eN := chartAt (Fin d₂ → ℂ) y₀.val
        let p : prodOpen M W := ⟨(m, y₀.val), ⟨trivial, y₀.prop⟩⟩
        let eP := prodComplexChart eM eN
        let ePW := eP.subtypeRestr ⟨p⟩
        refine ⟨eM, chart_mem_atlas _ m, ePW, chart_mem_atlas _ p,
          mem_chart_source _ m, mem_chart_source _ p, ?_⟩
        have hev : (ePW ∘ (fun x : M ↦ (⟨(x, y₀.val), ⟨trivial, y₀.prop⟩⟩ : prodOpen M W)) ∘
            eM.symm) =ᶠ[𝓝 (eM m)] (fun z ↦ finAppendCLE d₁ d₂ (z, eN y₀.val)) := by
          filter_upwards [eM.open_target.mem_nhds (eM.map_source (mem_chart_source _ m))] with z hz
          change finAppendCLE d₁ d₂ (eM (eM.symm z), eN y₀.val) =
            finAppendCLE d₁ d₂ (z, eN y₀.val)
          rw [eM.right_inv hz]
        have hcd : ContDiff ℝ ∞ (fun z : Fin d₁ → ℂ ↦ finAppendCLE d₁ d₂ (z, eN y₀.val)) :=
          ((finAppendCLE d₁ d₂).contDiff.restrict_scalars ℝ).comp
            (contDiff_id.prodMk contDiff_const)
        exact hcd.contDiffAt.congr_of_eventuallyEq hev
  let _ := realProdChartedSpace ℝ (Fin (d₁ + d₂) → ℂ) ℝ (prodOpen M W)
  let _ := isManifold_real_prod ℝ (Fin (d₁ + d₂) → ℂ) ℝ (prodOpen M W)
  let _ := realProdChartedSpace ℝ (Fin d₂ → ℂ) ℝ W
  let _ := isManifold_real_prod ℝ (Fin d₂ → ℂ) ℝ W
  let H_W := e.left_inv.homotopy
  have hL : RealSmoothHomotopy (bwd.comp fwd) (RealSmoothMap.id _ (prodOpen M W)) :=
    { homotopy := RealSmoothMap.ofLocalChart
        (fun tp : ℝ × prodOpen M W ↦
          let y' : W := H_W.toFun (tp.1, ⟨tp.2.val.2, tp.2.prop.2⟩)
          ⟨(tp.2.val.1, y'.val), ⟨trivial, y'.prop⟩⟩)
        (by
          have h1 : Continuous (fun tp : ℝ × prodOpen M W ↦ tp.2.val.1) :=
            continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
          have h2 : Continuous (fun tp : ℝ × prodOpen M W ↦
              (H_W.toFun (tp.1, ⟨tp.2.val.2, tp.2.prop.2⟩)).val) :=
            continuous_subtypeVal.comp (H_W.continuous.comp
              (continuous_fst.prodMk ((continuous_snd.comp
                (continuous_subtypeVal.comp continuous_snd)).subtype_mk fun tp ↦ tp.2.prop.2)))
          exact (h1.prodMk h2).subtype_mk fun tp ↦ ⟨trivial, (H_W.toFun _).prop⟩)
        (fun tp ↦ by
          let t := tp.1
          let p := tp.2
          let y : W := ⟨p.val.2, p.prop.2⟩
          let y' : W := H_W.toFun (t, y)
          let q : prodOpen M W := ⟨(p.val.1, y'.val), ⟨trivial, y'.prop⟩⟩
          let eM := chartAt (Fin d₁ → ℂ) p.val.1
          let eN := chartAt (Fin d₂ → ℂ) p.val.2
          let eP := prodComplexChart eM eN
          let ePW := eP.subtypeRestr ⟨p⟩
          let eR := chartAt ℝ t
          let eDom := eR.prod ePW
          let eN' := chartAt (Fin d₂ → ℂ) y'.val
          let eP' := prodComplexChart eM eN'
          let ePW' := eP'.subtypeRestr ⟨q⟩
          let eW := eN.subtypeRestr ⟨y⟩
          let eW' := eN'.subtypeRestr ⟨y'⟩
          have hdom_mem : eDom ∈ atlas (ℝ × (Fin (d₁ + d₂) → ℂ)) (ℝ × prodOpen M W) :=
            chart_mem_atlas _ tp
          have hcdH := H_W.contDiffOn_inCharts (e₁ := eR.prod eW) (chart_mem_atlas _ (t, y))
            (e₂ := eW') (chart_mem_atlas _ y')
          have hty_tgt : (eR.prod eW) (t, y) ∈ (eR.prod eW).target ∩
              (eR.prod eW).symm ⁻¹' (H_W.toFun ⁻¹' eW'.source) :=
            ⟨(eR.prod eW).map_source (mem_chart_source _ (t, y)), by
              change H_W.toFun ((eR.prod eW).symm ((eR.prod eW) (t, y))) ∈ eW'.source
              rw [(eR.prod eW).left_inv (mem_chart_source _ (t, y))]
              exact mem_chart_source _ y'⟩
          have hcdH_at : ContDiffAt ℝ ∞ (eW' ∘ H_W.toFun ∘ (eR.prod eW).symm)
              ((eR.prod eW) (t, y)) :=
            hcdH.contDiffAt (((eR.prod eW).isOpen_inter_preimage_symm
              (eW'.open_source.preimage H_W.continuous)).mem_nhds hty_tgt)
          let projRW : ℝ × (Fin (d₁ + d₂) → ℂ) → ℝ × (Fin d₂ → ℂ) :=
            fun uv ↦ (uv.1, finSplitProj₂ d₁ d₂ uv.2)
          have hproj_val : projRW (eDom tp) = (eR.prod eW) (t, y) := by
            apply Prod.ext
            · rfl
            · change ((finAppendCLE d₁ d₂).symm (finAppendCLE d₁ d₂ (eM p.val.1, eN p.val.2))).2 =
                eN p.val.2
              simp
          have hcomp2 : ContDiffAt ℝ ∞ ((eW' ∘ H_W.toFun ∘ (eR.prod eW).symm) ∘ projRW)
              (eDom tp) :=
            (hproj_val ▸ hcdH_at).comp (eDom tp)
              (contDiff_fst.prodMk ((finSplitProj₂ d₁ d₂).contDiff.comp contDiff_snd)).contDiffAt
          have hcomp1 : ContDiffAt ℝ ∞ (fun uv : ℝ × (Fin (d₁ + d₂) → ℂ) ↦
              finSplitProj₁ d₁ d₂ uv.2) (eDom tp) :=
            ((finSplitProj₁ d₁ d₂).contDiff.comp contDiff_snd).contDiffAt
          have hcd_target : ContDiffAt ℝ ∞ (fun uv : ℝ × (Fin (d₁ + d₂) → ℂ) ↦
              finAppendCLE d₁ d₂ (finSplitProj₁ d₁ d₂ uv.2,
                (eW' ∘ H_W.toFun ∘ (eR.prod eW).symm) (projRW uv))) (eDom tp) :=
            (((finAppendCLE d₁ d₂).contDiff.restrict_scalars ℝ).contDiffAt).comp _
              (hcomp1.prodMk hcomp2)
          refine ⟨eDom, hdom_mem, ePW', chart_mem_atlas _ q,
            mem_chart_source _ tp, mem_chart_source _ q, ?_⟩
          refine hcd_target.congr_of_eventuallyEq ?_
          filter_upwards [eDom.open_target.mem_nhds (eDom.map_source (mem_chart_source _ tp))]
            with uv huv
          have huv2 : uv.2 ∈ eP.target := huv.2.1
          rw [prodComplexChart_target] at huv2
          have hfst : eM ((eP.symm uv.2).1) = finSplitProj₁ d₁ d₂ uv.2 := eM.right_inv huv2.1
          have hsymP : (ePW.symm uv.2).val = eP.symm uv.2 :=
            eP.subtypeRestr_symm_apply ⟨p⟩ huv.2
          have hy_in_W : (eP.symm uv.2).2 ∈ W := hsymP ▸ (ePW.symm uv.2).prop.2
          have hy_mem_src : (⟨(eP.symm uv.2).2, hy_in_W⟩ : W) ∈ eW.source := by
            rw [OpenPartialHomeomorph.subtypeRestr_source]
            exact eN.map_target huv2.2
          have hy_map : eW ⟨(eP.symm uv.2).2, hy_in_W⟩ = finSplitProj₂ d₁ d₂ uv.2 :=
            eN.right_inv huv2.2
          have hy_eq : (⟨(eP.symm uv.2).2, hy_in_W⟩ : W) = eW.symm (finSplitProj₂ d₁ d₂ uv.2) := by
            rw [← hy_map, eW.left_inv hy_mem_src]
          change finAppendCLE d₁ d₂ (eM ((ePW.symm uv.2).val.1),
              eN' (H_W.toFun (eR.symm uv.1, ⟨(ePW.symm uv.2).val.2, _⟩)).val) =
            finAppendCLE d₁ d₂ (finSplitProj₁ d₁ d₂ uv.2,
              eN' (H_W.toFun (eR.symm uv.1, eW.symm (finSplitProj₂ d₁ d₂ uv.2))).val)
          simp only [hsymP, hfst, hy_eq])
      map_zero := fun p ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · have hz := e.left_inv.map_zero ⟨p.val.2, p.prop.2⟩
          have hunit : e.toFun.toFun ⟨p.val.2, p.prop.2⟩ = PUnit.unit := rfl
          change (H_W.toFun (0, ⟨p.val.2, p.prop.2⟩)).val = y₀.val
          rw [hz]; change (e.invFun.toFun (e.toFun.toFun ⟨p.val.2, p.prop.2⟩)).val = _
          rw [hunit]
      map_one := fun p ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · have ho := e.left_inv.map_one ⟨p.val.2, p.prop.2⟩
          change (H_W.toFun (1, ⟨p.val.2, p.prop.2⟩)).val = p.val.2
          rw [ho]; rfl }
  let _ := realProdChartedSpace ℝ (Fin d₁ → ℂ) ℝ M
  let _ := isManifold_real_prod ℝ (Fin d₁ → ℂ) ℝ M
  have hR : RealSmoothHomotopy (fwd.comp bwd) (RealSmoothMap.id _ M) :=
    { homotopy := RealSmoothMap.ofLocalChart (fun tm : ℝ × M ↦ tm.2) continuous_snd fun tm ↦ by
        let eR := chartAt ℝ tm.1
        let eM := chartAt (Fin d₁ → ℂ) tm.2
        refine ⟨eR.prod eM, chart_mem_atlas _ tm, eM, chart_mem_atlas _ tm.2,
          mem_chart_source _ tm, mem_chart_source _ tm.2, ?_⟩
        have hev : (eM ∘ (fun x : ℝ × M ↦ x.2) ∘ (eR.prod eM).symm) =ᶠ[
            𝓝 ((eR.prod eM) tm)] Prod.snd := by
          filter_upwards [(eR.prod eM).open_target.mem_nhds
            ((eR.prod eM).map_source (mem_chart_source _ tm))] with uv huv
          exact eM.right_inv huv.2
        exact contDiffAt_snd.congr_of_eventuallyEq hev
      map_zero := fun _ ↦ rfl
      map_one := fun _ ↦ rfl }
  exact ⟨fwd, bwd, hL, hR⟩

private lemma realCInfPullbackForm_comp_obj {E₁ E₂ E₃ M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold (𝓘(ℝ, E₃)) ∞ M₃]
    (g : RealSmoothMap E₂ E₃ M₂ M₃) (f : RealSmoothMap E₁ E₂ M₁ M₂)
    (k : ℕ) (α : (realCInfDeRhamComplex E₃ M₃).obj k) :
    realCInfPullbackForm f k (realCInfPullbackForm g k α) =
      realCInfPullbackForm (g.comp f) k α :=
  (realCInfPullbackForm_comp g f k α).symm

private lemma realCInfExtDeriv_pullbackForm_obj {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) (α : (realCInfDeRhamComplex E₂ M₂).obj k) :
    realCInfExtDeriv E₁ M₁ k (realCInfPullbackForm f k α) =
      realCInfPullbackForm f (k + 1) (realCInfExtDeriv E₂ M₂ k α) :=
  realCInfExtDeriv_pullbackForm f k α

private lemma realCInfPullbackForm_comp_id_obj {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (g : RealSmoothMap E₂ E₁ M₂ M₁) (f : RealSmoothMap E₁ E₂ M₁ M₂)
    (hfg : ∀ x, g.toFun (f.toFun x) = x) (k : ℕ)
    (α : (realCInfDeRhamComplex E₁ M₁).obj k) :
    realCInfPullbackForm f k (realCInfPullbackForm g k α) = α := by
  rw [realCInfPullbackForm_comp_obj]
  have h : realCInfPullbackForm (g.comp f) k = realCInfPullbackForm (RealSmoothMap.id E₁ M₁) k :=
    realCInfPullbackForm_congr (f := g.comp f) (g := RealSmoothMap.id E₁ M₁) hfg k
  exact (LinearMap.congr_fun h α).trans (realCInfPullbackForm_id k α)

private lemma realCInfPullbackForm_add_obj {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ)
    (α β : (realCInfDeRhamComplex E₂ M₂).obj k) :
    realCInfPullbackForm f k (α + β) =
      realCInfPullbackForm f k α + realCInfPullbackForm f k β :=
  map_add (realCInfPullbackForm f k) α β

private lemma realCInfPullbackForm_sub_obj {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ)
    (α β : (realCInfDeRhamComplex E₂ M₂).obj k) :
    realCInfPullbackForm f k (α - β) =
      realCInfPullbackForm f k α - realCInfPullbackForm f k β :=
  map_sub (realCInfPullbackForm f k) α β

private lemma realCInfPullbackForm_smul_obj {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) (c : ℂ)
    (α : (realCInfDeRhamComplex E₂ M₂).obj k) :
    realCInfPullbackForm f k (c • α) = c • realCInfPullbackForm f k α :=
  map_smul (realCInfPullbackForm f k) c α

/-- **Künneth Cochain Morphism** on any open cylinder `prodOpen M W ⊆ M × N`:
given a finite family of closed `RealCInfForm`s `ω : (idx : ι) → RealCInfForm M (deg idx)` on `M`,
maps `∏_{idx} (Ω^*(W)[deg idx])` into `Ω^*(prodOpen M W)` via
`∑_{idx} pr₁^*(ω idx) ∧ pr₂^*(η idx)`. -/
private def kunnethDeRhamHom {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    (W : Opens N) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    SimpleCochainHom
      (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W))
      (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)) := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  let π₁ := prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W
  let π₂ := prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W
  let term : ∀ (idx : ι) (k : ℕ),
      (shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).obj k →ₗ[ℂ]
      RealCInfForm (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k := fun idx k ↦
    if h : deg idx ≤ k then
      { toFun := fun η ↦
          realFormCastDeg (by omega : deg idx + (k - deg idx) = k)
            (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) (k - deg idx)
              (realCInfPullbackForm π₁ (deg idx) (forms idx))
              (realCInfPullbackForm π₂ (k - deg idx) (η ⟨0, by simp [h]⟩)))
        map_add' := fun η₁ η₂ ↦ by
          let a₁ : RealCInfForm (Fin d₂ → ℂ) W (k - deg idx) := η₁ ⟨0, by simp [h]⟩
          let a₂ : RealCInfForm (Fin d₂ → ℂ) W (k - deg idx) := η₂ ⟨0, by simp [h]⟩
          change realFormCastDeg _ (realCInfWedge _ _ _ _ _
            (realCInfPullbackForm π₂ _ (a₁ + a₂))) = _
          rw [map_add, realCInfWedge_add_right, map_add]
        map_smul' := fun c η ↦ by
          let a₁ : RealCInfForm (Fin d₂ → ℂ) W (k - deg idx) := η ⟨0, by simp [h]⟩
          change realFormCastDeg _ (realCInfWedge _ _ _ _ _
            (realCInfPullbackForm π₂ _ (c • a₁))) = _
          rw [map_smul, realCInfWedge_smul_right, map_smul]; rfl }
    else 0
  refine
    { f := fun k ↦
        { toFun := fun x ↦ ∑ idx : ι, term idx k (x idx)
          map_add' := fun x y ↦ by
            calc ∑ idx : ι, term idx k ((x + y) idx)
                = ∑ idx : ι, (term idx k (x idx) + term idx k (y idx)) :=
                  Finset.sum_congr rfl fun idx _ ↦ map_add (term idx k) (x idx) (y idx)
              _ = _ := Finset.sum_add_distrib
          map_smul' := fun c x ↦ by
            calc ∑ idx : ι, term idx k ((c • x) idx)
                = ∑ idx : ι, c • term idx k (x idx) :=
                  Finset.sum_congr rfl fun idx _ ↦ map_smul (term idx k) c (x idx)
              _ = _ := (Finset.smul_sum).symm }
      comm := fun k x ↦ ?_ }
  change realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k
      (∑ idx : ι, term idx k (x idx)) =
    ∑ idx : ι, term idx (k + 1) (((shiftComplex (deg idx) _).d k) (x idx))
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases h : deg idx ≤ k
  · have h1 : deg idx ≤ k + 1 := by omega
    dsimp only [term]
    simp only [h, h1, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    have hd_cast : ∀ {a b : ℕ} (hab : a = b)
        (γ : RealCInfForm (Fin (d₁ + d₂) → ℂ) (prodOpen M W) a),
        realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) b (realFormCastDeg hab γ) =
          realFormCastDeg (congrArg (· + 1) hab)
            (realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) a γ) := by
      rintro a _ rfl γ; rfl
    rw [hd_cast (by omega : deg idx + (k - deg idx) = k), realCInfExtDeriv_wedge,
      realCInfExtDeriv_pullbackForm, hforms idx, map_zero, realCInfWedge_zero_left, map_zero,
      zero_add, realCInfExtDeriv_pullbackForm_obj, map_smul]
    rw [shiftComplex_d_of_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) h]
    rw [realCInfPullbackForm_smul_obj, realCInfWedge_smul_right, map_smul]
    congr 1
    have hpull_cast : ∀ {a b : ℕ} (hab : a = b)
        (η : RealCInfForm (Fin d₂ → ℂ) W a)
        (h_lhs : deg idx + a = k + 1) (h_rhs : deg idx + b = k + 1),
        realFormCastDeg h_lhs
          (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) a
            (realCInfPullbackForm π₁ (deg idx) (forms idx)) (realCInfPullbackForm π₂ a η)) =
        realFormCastDeg h_rhs
          (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) b
            (realCInfPullbackForm π₁ (deg idx) (forms idx))
            (realCInfPullbackForm π₂ b
              (scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W) hab η))) := by
      rintro a _ rfl η h_lhs h_rhs; rfl
    exact hpull_cast (by omega : k - deg idx + 1 = k + 1 - deg idx) _ _ _
  · dsimp only [term]
    simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    rw [shiftComplex_d_of_not_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) h]
    by_cases h1 : deg idx ≤ k + 1
    · simp only [h1, ↓reduceDIte, map_zero]
    · simp only [h1, ↓reduceDIte, LinearMap.zero_apply]

/-- Naturality of `kunnethDeRhamHom` under open inclusions `W₁ ≤ W₂` on `N`. -/
private lemma kunnethDeRhamHom_naturality {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    {W₁ W₂ : Opens N} (hW : W₁ ≤ W₂) (k : ℕ)
    (x : letI := isManifold_real_infty d₂ N
      (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj k) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    have hPW : prodOpen M W₁ ≤ prodOpen M W₂ := fun _ hp ↦ ⟨trivial, hW hp.2⟩
    realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin (d₁ + d₂) → ℂ) hPW) k
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₂).f k x) =
      (kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₁).f k
        (fun idx j ↦ realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d₂ → ℂ) hW)
          (k - deg idx) (x idx j)) := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  intro hPW
  let incP := RealSmoothMap.opensInclusion (E := Fin (d₁ + d₂) → ℂ) hPW
  let incW := RealSmoothMap.opensInclusion (E := Fin d₂ → ℂ) hW
  change realCInfPullbackForm incP k (∑ idx : ι, _) = ∑ idx : ι, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases h : deg idx ≤ k
  · simp only [h, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    rw [realCInfPullbackForm_castDeg, realCInfPullbackForm_wedge]
    congr 1
    rw [← realCInfPullbackForm_comp, realCInfPullbackForm_comp_obj]
    have h1 : realCInfPullbackForm ((prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W₂).comp incP)
          (deg idx) =
        realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W₁) (deg idx) :=
      realCInfPullbackForm_congr (fun _ ↦ rfl) (deg idx)
    have h2 : realCInfPullbackForm ((prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W₂).comp incP)
          (k - deg idx) =
        realCInfPullbackForm (incW.comp (prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W₁))
          (k - deg idx) :=
      realCInfPullbackForm_congr (fun _ ↦ rfl) (k - deg idx)
    rw [h1, h2, ← realCInfPullbackForm_comp_obj]
  · simp only [h, ↓reduceDIte, LinearMap.zero_apply]
    exact map_zero (realCInfPullbackForm incP k)

/-- Pullback of `punitOneForm` along any `RealSmoothMap` into `PUnit` is the constant `1` 0-form,
which acts as the right identity for `realCInfWedge`. -/
private lemma realCInfWedge_pullback_punitOneForm {n p : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (f : RealSmoothMap (Fin n → ℂ) (Fin 0 → ℝ) M PUnit.{u + 1})
    (α : RealCInfForm (Fin n → ℂ) M p) :
    realFormCastDeg (Nat.add_zero p)
      (realCInfWedge n M p 0 α (realCInfPullbackForm f 0 punitOneForm.{u})) = α := by
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · have hcast_ev : ∀ {m : ℕ} (hm : p + 0 = m) (η : RealCInfForm (Fin n → ℂ) M (p + 0)),
        (realFormCastDeg hm η).inChart e he w = altDomCast hm (η.inChart e he w) := by
      rintro _ rfl η; ext v; rfl
    rw [hcast_ev (Nat.add_zero p)]
    ext v
    have hp1 : (realCInfPullbackForm f 0 punitOneForm.{u}).inChart e he w =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (ι := Fin 0) (1 : ℂ) := by
      rw [realCInfPullbackForm_inChart_of_mem f punitOneForm.{u} he (Set.mem_singleton _) hw
        (Set.mem_univ _)]
      ext u; rfl
    change altDomCast (Nat.add_zero p)
      (altWedge (α.inChart e he w) ((realCInfPullbackForm f 0 punitOneForm.{u}).inChart e he w)) v =
      α.inChart e he w v
    rw [hp1, altDomCast_apply]
    have hfac_ne : ((p.factorial * (0 : ℕ).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero 0)
    apply mul_left_cancel₀ hfac_ne
    rw [altWedge_eq_perm_sum]
    have hcard : ∀ σ : Equiv.Perm (Fin (p + 0)),
        (Equiv.Perm.sign σ : ℤ) • (α.inChart e he w (fun i : Fin p ↦
          v (finCongr (Nat.add_zero p) (σ (Fin.castAdd 0 i))))) =
        α.inChart e he w v := fun σ ↦ by
      let τ : Equiv.Perm (Fin p) := Equiv.permCongr (finCongr (Nat.add_zero p)) σ
      have hvec : (fun i : Fin p ↦ v (finCongr (Nat.add_zero p) (σ (Fin.castAdd 0 i)))) =
          v ∘ τ := by
        funext i
        change v (finCongr (Nat.add_zero p) (σ (Fin.castAdd 0 i))) =
          v (finCongr (Nat.add_zero p) (σ ((finCongr (Nat.add_zero p)).symm i)))
        rfl
      have hmp : (α.inChart e he w) (v ∘ τ) = (Equiv.Perm.sign τ : ℤ) • (α.inChart e he w) v :=
        (α.inChart e he w).toAlternatingMap.map_perm v τ
      rw [hvec, hmp]
      have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr _ _
      rw [hsign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    simp only [Nat.factorial_zero, mul_one, ContinuousAlternatingMap.constOfIsEmpty_apply,
      Function.comp_apply]
    rw [Finset.sum_congr rfl fun σ _ ↦ hcard σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.add_zero, nsmul_eq_mul]
  · rw [(realFormCastDeg _ _).zero_outside e he w hw, α.zero_outside e he w hw]

/-- **Contractible Base Case** for `kunnethDeRhamHom`: when `W` is smoothly homotopy equivalent to
`PUnit`, and `{ω idx}` represents a `ℂ`-basis of `H^a_{dR}(M)` in every degree `a`,
`kunnethDeRhamHom W` is bijective on cohomology in EVERY degree `k`! -/
private lemma kunnethDeRhamHom_bijective_of_contractible {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    (hbasis : letI := isManifold_real_infty d₁ M
      ∀ k : ℕ, Function.Bijective
        (fun c : {idx : ι // deg idx = k} → ℂ ↦
          ∑ p : {idx : ι // deg idx = k},
            c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
              have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                  realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                  realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
                rintro a _ rfl γ h0; exact h0
              exact haux p.prop _ (hforms p.val))))
    (W : Opens N)
    (e : letI := isManifold_real_infty d₂ N
      RealSmoothHomotopyEquiv (Fin d₂ → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1}) (k : ℕ) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    Function.Bijective
      ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W).cohom k) := by
  classical
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  let K := kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W
  let hpi := piComplexCohomEquiv
    (fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)) k
  let hsh (idx : ι) := shiftComplexCohomEquiv (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) k
  let eW : ∀ m, RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} m ≃ₗ[ℂ]
      RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m := fun m ↦ e.deRhamEquiv m
  -- Build a `ℂ`-linear equivalence `({idx // deg idx = k} → ℂ) ≃ₗ[ℂ] domain(K.cohom k)`:
  let h1 : (piComplex fun idx ↦
      shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).H k ≃ₗ[ℂ]
      ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
        RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) :=
    hpi.trans (LinearEquiv.piCongrRight hsh)
  let toCoeff : ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
      RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) →ₗ[ℂ]
      ({idx : ι // deg idx = k} → ℂ) :=
    { toFun := fun f p ↦
        realCInfDeRhamCohomology_punit_zero
          ((eW 0).symm (by
            have h0 : k - deg p.val = 0 := by omega
            exact h0 ▸ f p.val ⟨0, by simp [show deg p.val ≤ k by omega]⟩))
      map_add' := fun f g ↦ by
        funext p
        have h0 : k - deg p.val = 0 := by omega
        have haux : ∀ {m : ℕ} (hm : m = 0)
            (a b : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m),
            (hm ▸ (a + b) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0) = (hm ▸ a) + (hm ▸ b) := by
          rintro _ rfl _ _; rfl
        change realCInfDeRhamCohomology_punit_zero
          ((eW 0).symm (h0 ▸ (f p.val _ + g p.val _))) = _
        rw [haux h0, LinearEquiv.map_add, LinearEquiv.map_add]; rfl
      map_smul' := fun c f ↦ by
        funext p
        have h0 : k - deg p.val = 0 := by omega
        have haux : ∀ {m : ℕ} (hm : m = 0)
            (a : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m),
            (hm ▸ (c • a) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0) = c • (hm ▸ a) := by
          rintro _ rfl _; rfl
        change realCInfDeRhamCohomology_punit_zero
          ((eW 0).symm (h0 ▸ (c • f p.val _))) = _
        rw [haux h0, LinearEquiv.map_smul, LinearEquiv.map_smul]; rfl }
  let fromCoeff : ({idx : ι // deg idx = k} → ℂ) →ₗ[ℂ]
      ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
        RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) :=
    { toFun := fun c idx _ ↦
        if h : deg idx = k then
          have h0 : 0 = k - deg idx := by omega
          h0 ▸ (eW 0 (realCInfDeRhamCohomology_punit_zero.symm (c ⟨idx, h⟩)))
        else 0
      map_add' := fun c₁ c₂ ↦ by
        funext idx j
        by_cases h : deg idx = k
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          have h0 : 0 = k - deg idx := by omega
          have haux : ∀ {m : ℕ} (hm : 0 = m)
              (a b : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0),
              (hm ▸ (a + b) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m) = (hm ▸ a) + (hm ▸ b) := by
            rintro _ rfl _ _; rfl
          rw [LinearEquiv.map_add, LinearEquiv.map_add, haux h0]
        · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
      map_smul' := fun r c ↦ by
        funext idx j
        by_cases h : deg idx = k
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          have h0 : 0 = k - deg idx := by omega
          have haux : ∀ {m : ℕ} (hm : 0 = m)
              (a : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0),
              (hm ▸ (r • a) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m) = r • (hm ▸ a) := by
            rintro _ rfl _; rfl
          rw [LinearEquiv.map_smul, LinearEquiv.map_smul, haux h0]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero] }
  have hto_from : toCoeff.comp fromCoeff = LinearMap.id := by
    apply LinearMap.ext; intro c; funext p
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toCoeff, fromCoeff, LinearMap.coe_mk,
      AddHom.coe_mk, p.prop, ↓reduceDIte]
    have h0 : k - deg p.val = 0 := by omega
    have haux : ∀ {m : ℕ} (hm : m = 0) (u : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0),
        (hm ▸ (hm.symm ▸ u) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W 0) = u := by
      rintro _ rfl u; rfl
    rw [haux h0, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hfrom_to : fromCoeff.comp toCoeff = LinearMap.id := by
    apply LinearMap.ext; intro f; funext idx j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toCoeff, fromCoeff, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases h : deg idx = k
    · simp only [h, ↓reduceDIte, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      have hle : deg idx ≤ k := le_of_eq h
      have hj : j = ⟨0, by simp [hle]⟩ := Fin.ext (by have := j.isLt; simp [hle] at this; omega)
      subst hj
      have h0 : k - deg idx = 0 := by omega
      have haux : ∀ {m : ℕ} (hm : m = 0) (u : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m),
          (hm.symm ▸ (hm ▸ u) : RealCInfDeRhamCohomology (Fin d₂ → ℂ) W m) = u := by
        rintro _ rfl u; rfl
      exact haux h0 _
    · simp only [h, ↓reduceDIte]
      by_cases hle : deg idx ≤ k
      · have hpos : 0 < k - deg idx := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hsubP : Subsingleton (RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} (m + 1)) :=
          realCInfDeRhamCohomology_punit_succ.{u} m
        have hsubW : Subsingleton (RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) := by
          have hm' : k - deg idx = m + 1 := hm
          rw [hm']
          exact @Equiv.subsingleton _ _ (eW (m + 1)).symm.toEquiv hsubP
        exact hsubW.elim _ _
      · have : j.val < 0 := by simpa [hle] using j.isLt
        exact absurd this (Nat.not_lt_zero _)
  let eCoeff : ({idx : ι // deg idx = k} → ℂ) ≃ₗ[ℂ]
      ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
        RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) :=
    LinearEquiv.ofLinearMap fromCoeff toCoeff hfrom_to hto_from
  let hCoeff : ({idx : ι // deg idx = k} → ℂ) ≃ₗ[ℂ]
      (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).H k :=
    eCoeff.trans h1.symm
  -- Compute `(K.cohom k) (hCoeff c)`:
  let hEqProd := (prodOpen_homotopyEquiv_left (d₁ := d₁) (d₂ := d₂) (M := M) W e).deRhamEquiv k
  have hcomp : ∀ c : {idx : ι // deg idx = k} → ℂ,
      K.cohom k (hCoeff c) = hEqProd
        (∑ p : {idx : ι // deg idx = k},
          c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
            have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
              rintro a _ rfl γ h0; exact h0
            exact haux p.prop _ (hforms p.val))) := by
    intro c
    -- Build an explicit cocycle `z` in `piComplex` representing `hCoeff c`:
    let zfun : (piComplex fun idx ↦
        shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).obj k :=
      fun idx _ ↦
        if h : deg idx = k then
          realFormCastDeg (by omega : 0 = k - deg idx)
            (realCInfPullbackForm e.toFun 0 (c ⟨idx, h⟩ • punitOneForm.{u}))
        else 0
    have hz_cl : (piComplex fun idx ↦
        shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).d k zfun = 0 := by
      have hcast0 : ∀ {a b : ℕ} (hab : a = b) (η : RealCInfForm (Fin d₂ → ℂ) W a),
          η = 0 → scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W) hab η = 0 := by
        rintro a _ rfl η h; exact h
      funext idx j
      by_cases h : deg idx = k
      · have hle : deg idx ≤ k := le_of_eq h
        change ((shiftComplex (deg idx)
          (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).d k (zfun idx)) j = 0
        rw [shiftComplex_d_of_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) hle]
        have h0 : realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx)
            (zfun idx ⟨0, by simp [hle]⟩) = 0 := by
          dsimp only [zfun]
          simp only [h, ↓reduceDIte]
          have haux : ∀ {m : ℕ} (hm : 0 = m) (η : RealCInfForm (Fin d₂ → ℂ) W 0),
              realCInfExtDeriv (Fin d₂ → ℂ) W 0 η = 0 →
              realCInfExtDeriv (Fin d₂ → ℂ) W m (realFormCastDeg hm η) = 0 := by
            rintro _ rfl η h0; exact h0
          refine haux (by omega) _ ?_
          rw [realCInfExtDeriv_pullbackForm]
          have hsub1 : Subsingleton (RealCInfForm (Fin 0 → ℝ) PUnit.{u + 1} 1) := by
            refine ⟨fun α β ↦ RealCInfForm.ext fun e' he' w' ↦ ?_⟩
            ext v
            have hv0 : v 0 = 0 := Subsingleton.elim _ _
            exact ((α.inChart e' he' w').map_coord_zero 0 hv0).trans
              ((β.inChart e' he' w').map_coord_zero 0 hv0).symm
          rw [Subsingleton.elim (realCInfExtDeriv _ _ 0 _) 0, map_zero]
        change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W) _
          (realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx) (zfun idx ⟨0, by simp [hle]⟩)) = 0
        rw [hcast0 _ _ h0, smul_zero]
      · by_cases hle : deg idx ≤ k
        · change ((shiftComplex (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).d k (zfun idx)) j = 0
          rw [shiftComplex_d_of_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) hle]
          change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W) _
            (realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx) (zfun idx ⟨0, by simp [hle]⟩)) = 0
          have h0 : realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx)
              (zfun idx ⟨0, by simp [hle]⟩) = 0 := by
            dsimp only [zfun]; simp only [h, ↓reduceDIte]
            exact map_zero (realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx))
          rw [hcast0 _ _ h0, smul_zero]
        · change ((shiftComplex (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).d k (zfun idx)) j = 0
          rw [shiftComplex_d_of_not_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W) hle]; rfl
    have hmk_eq : (piComplex fun idx ↦
        shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).mkClass zfun hz_cl =
        hCoeff c := by
      apply h1.injective
      dsimp only [hCoeff, LinearEquiv.trans_apply]
      rw [h1.apply_symm_apply]
      change h1 ((piComplex _).mkClass zfun hz_cl) = fromCoeff c
      funext idx j
      by_cases h : deg idx = k
      · have hle : deg idx ≤ k := le_of_eq h
        have hη0 : realCInfExtDeriv (Fin d₂ → ℂ) W 0
            (realCInfPullbackForm e.toFun 0 (c ⟨idx, h⟩ • punitOneForm.{u})) = 0 := by
          rw [realCInfExtDeriv_pullbackForm]
          have hsub1 : Subsingleton (RealCInfForm (Fin 0 → ℝ) PUnit.{u + 1} 1) := by
            refine ⟨fun α β ↦ RealCInfForm.ext fun e' he' w' ↦ ?_⟩
            ext v
            have hv0 : v 0 = 0 := Subsingleton.elim _ _
            exact ((α.inChart e' he' w').map_coord_zero 0 hv0).trans
              ((β.inChart e' he' w').map_coord_zero 0 hv0).symm
          rw [Subsingleton.elim (realCInfExtDeriv _ _ 0 _) 0, map_zero]
        have hz_idx_cl : realCInfExtDeriv (Fin d₂ → ℂ) W (k - deg idx)
            (zfun idx ⟨0, by simp [hle]⟩) = 0 := by
          dsimp only [zfun]
          simp only [h, ↓reduceDIte]
          have haux : ∀ {m : ℕ} (hm : 0 = m) (η : RealCInfForm (Fin d₂ → ℂ) W 0),
              realCInfExtDeriv (Fin d₂ → ℂ) W 0 η = 0 →
              realCInfExtDeriv (Fin d₂ → ℂ) W m (realFormCastDeg hm η) = 0 := by
            rintro _ rfl η h0; exact h0
          exact haux (by omega) _ hη0
        have h1_eval : (h1 ((piComplex _).mkClass zfun hz_cl)) idx j =
            (realCInfDeRhamComplex (Fin d₂ → ℂ) W).mkClass
              (zfun idx ⟨0, by simp [hle]⟩) hz_idx_cl := by
          dsimp only [h1, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
          change (shiftComplexCohomEquiv (deg idx) _ k)
            ((shiftComplex (deg idx) _).mkClass (zfun idx) (congrFun hz_cl idx)) j = _
          dsimp only [shiftComplexCohomEquiv]
          simp only [hle, ↓reduceDIte]; rfl
        rw [h1_eval]
        dsimp only [fromCoeff, LinearMap.coe_mk, AddHom.coe_mk, zfun]
        simp only [h, ↓reduceDIte]
        have haux : ∀ {m : ℕ} (hm : 0 = m) (η : RealCInfForm (Fin d₂ → ℂ) W 0)
            (hη : realCInfExtDeriv (Fin d₂ → ℂ) W 0 η = 0)
            (hη' : realCInfExtDeriv (Fin d₂ → ℂ) W m (realFormCastDeg hm η) = 0),
            (realCInfDeRhamComplex (Fin d₂ → ℂ) W).mkClass (realFormCastDeg hm η) hη' =
              hm ▸ (realCInfDeRhamComplex (Fin d₂ → ℂ) W).mkClass η hη := by
          rintro _ rfl η hη hη'; rfl
        exact haux (by omega : 0 = k - deg idx) _ hη0 _
      · dsimp only [fromCoeff, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [h, ↓reduceDIte]
        by_cases hle : deg idx ≤ k
        · have hpos : 0 < k - deg idx := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have hsubP : Subsingleton (RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} (m + 1)) :=
            realCInfDeRhamCohomology_punit_succ.{u} m
          have hsubW : Subsingleton (RealCInfDeRhamCohomology (Fin d₂ → ℂ) W (k - deg idx)) := by
            have hm' : k - deg idx = m + 1 := hm
            rw [hm']
            exact @Equiv.subsingleton _ _ (eW (m + 1)).symm.toEquiv hsubP
          exact hsubW.elim _ _
        · have : j.val < 0 := by simpa [hle] using j.isLt
          exact absurd this (Nat.not_lt_zero _)
    rw [← hmk_eq, SimpleCochainHom.cohom_mk]
    -- Compare the resulting closed `k`-form on `prodOpen M W` directly:
    have hform_eq : K.f k zfun =
        ∑ p : {idx : ι // deg idx = k},
          c p • realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) k
            (realFormCastDeg p.prop (forms p.val)) := by
      let termFn : ι → RealCInfForm (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k := fun idx ↦
        if h : deg idx ≤ k then
          realFormCastDeg (by omega : deg idx + (k - deg idx) = k)
            (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) (k - deg idx)
              (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (deg idx) (forms idx))
              (realCInfPullbackForm (prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (k - deg idx) (zfun idx ⟨0, by simp [h]⟩)))
        else 0
      have hK_eq : K.f k zfun = ∑ idx : ι, termFn idx := by
        change ∑ idx : ι, _ = ∑ idx : ι, termFn idx
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp only [termFn]
        by_cases h : deg idx ≤ k <;> simp [h]
      rw [hK_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : ι ↦ deg idx = k)]
      have hrest : ∑ idx ∈ Finset.univ.filter (fun idx : ι ↦ ¬ deg idx = k), termFn idx = 0 := by
        refine Finset.sum_eq_zero fun idx hidx ↦ ?_
        have hne : deg idx ≠ k := (Finset.mem_filter.mp hidx).2
        dsimp only [termFn]
        by_cases hle : deg idx ≤ k
        · simp only [hle, ↓reduceDIte, zfun, hne]
          change realFormCastDeg (by omega : deg idx + (k - deg idx) = k)
            (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) (k - deg idx)
              (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (deg idx) (forms idx))
              (realCInfPullbackForm (prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (k - deg idx) 0)) = 0
          have hz : realCInfWedge (d₁ + d₂) (prodOpen M W) (deg idx) (k - deg idx)
              (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (deg idx) (forms idx)) 0 = 0 := by
            apply RealCInfForm.ext; intro e' he' w'; exact altWedge_zero_right_form _
          rw [map_zero, hz, map_zero]
        · simp only [hle, ↓reduceDIte]
      rw [hrest, add_zero]
      symm
      refine Finset.sum_bij (fun p _ ↦ p.val) (fun p _ ↦ by simp [p.prop])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun idx hidx ↦ ⟨⟨idx, (Finset.mem_filter.mp hidx).2⟩, Finset.mem_univ _, rfl⟩)
        fun p _ ↦ ?_
      have hle : deg p.val ≤ k := le_of_eq p.prop
      have hdite : ∀ {P : Prop} [Decidable P] (h : P) {α : Type u} (t : P → α) (f : ¬ P → α),
          dite P t f = t h := by
        intro P inst h α t f
        cases inst with
        | isTrue h' => rfl
        | isFalse hn => exact absurd h hn
      have hz_p : zfun p.val ⟨0, by simp [hle]⟩ =
          realFormCastDeg (by omega : 0 = k - deg p.val)
            (realCInfPullbackForm e.toFun 0 (c ⟨p.val, p.prop⟩ • punitOneForm.{u})) := by
        dsimp only [zfun]
        exact hdite p.prop _ _
      have ht_p : termFn p.val =
          realFormCastDeg (by omega : deg p.val + (k - deg p.val) = k)
            (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg p.val) (k - deg p.val)
              (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (deg p.val) (forms p.val))
              (realCInfPullbackForm (prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W)
                (k - deg p.val)
                (realFormCastDeg (by omega : 0 = k - deg p.val)
                  (realCInfPullbackForm e.toFun 0 (c ⟨p.val, p.prop⟩ • punitOneForm.{u}))))) := by
        dsimp only [termFn]
        refine Eq.trans (hdite hle _ _) ?_
        exact congrArg (realFormCastDeg _)
          (congrArg (realCInfWedge (d₁ + d₂) (prodOpen M W) (deg p.val) (k - deg p.val) _)
            (congrArg (realCInfPullbackForm _ (k - deg p.val)) hz_p))
      rw [ht_p]
      conv_rhs =>
        rw [realCInfPullbackForm_castDeg, ← realCInfPullbackForm_comp, map_smul]
      have haux : ∀ {a : ℕ} (ha : a = k) (α : RealCInfForm (Fin d₁ → ℂ) M a),
          c ⟨p.val, p.prop⟩ • realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂)
            (M := M) W) k (realFormCastDeg ha α) =
          realFormCastDeg (by omega : a + (k - a) = k)
            (realCInfWedge (d₁ + d₂) (prodOpen M W) a (k - a)
              (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) a α)
              (realFormCastDeg (by omega : 0 = k - a)
                (c ⟨p.val, p.prop⟩ • realCInfPullbackForm
                  (e.toFun.comp (prodOpenSndMap (d₁ := d₁) (d₂ := d₂) (M := M) W))
                  0 punitOneForm.{u}))) := by
        rintro a rfl α
        have hzero : a - a = 0 := Nat.sub_self a
        have hsub : ∀ {m : ℕ} (hm : 0 = m) (η : RealCInfForm (Fin (d₁ + d₂) → ℂ)
            (prodOpen M W) 0),
            realFormCastDeg (by omega : a + m = a)
              (realCInfWedge (d₁ + d₂) (prodOpen M W) a m
                (realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) a α)
                (realFormCastDeg hm η)) =
            realFormCastDeg (Nat.add_zero a)
              (realCInfWedge (d₁ + d₂) (prodOpen M W) a 0
                (realCInfPullbackForm
                  (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) a α) η) := by
          rintro _ rfl η; rfl
        rw [hsub hzero.symm, realCInfWedge_smul_right, map_smul,
          realCInfWedge_pullback_punitOneForm]; rfl
      exact haux p.prop (forms p.val)
    have hms_gen : ∀ (s : Finset {idx : ι // deg idx = k})
        (g : {idx : ι // deg idx = k} → RealCInfDeRhamCohomology (Fin d₁ → ℂ) M k),
        hEqProd (∑ p ∈ s, g p) = ∑ p ∈ s, hEqProd (g p) := fun s g ↦ by
      induction s using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, hEqProd.map_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hEqProd.map_add, ih]
    rw [hms_gen]
    have hsmul_rw : (∑ p : {idx : ι // deg idx = k},
        hEqProd (c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
          have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
              realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
              realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
            rintro a _ rfl γ h0; exact h0
          exact haux p.prop _ (hforms p.val)))) =
        ∑ p : {idx : ι // deg idx = k},
          c p • hEqProd (realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
            have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
              rintro a _ rfl γ h0; exact h0
            exact haux p.prop _ (hforms p.val))) :=
      Finset.sum_congr rfl fun p _ ↦ hEqProd.map_smul _ _
    rw [hsmul_rw]
    have hsum_cls :
        (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass (K.f k zfun)
          (by rw [K.comm k, hz_cl, map_zero]) =
        ∑ p : {idx : ι // deg idx = k},
          c p • hEqProd (realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
            have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
              rintro a _ rfl γ h0; exact h0
            exact haux p.prop _ (hforms p.val))) := by
      have hmk_congr : ∀ {γ₁ γ₂ : RealCInfForm (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k}
          (h₁ : realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k γ₁ = 0)
          (h₂ : realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k γ₂ = 0),
          γ₁ = γ₂ →
          (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass γ₁ h₁ =
          (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass γ₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      have hmk_sum : ∀ (s : Finset {idx : ι // deg idx = k})
          (F : {idx : ι // deg idx = k} → RealCInfForm (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k)
          (hF : ∀ p, realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k (F p) = 0),
          (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass (∑ p ∈ s, F p)
            (show realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k (∑ p ∈ s, F p) = 0 by
              rw [map_sum]; exact Finset.sum_eq_zero fun p _ ↦ hF p) =
          ∑ p ∈ s, (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass
            (F p) (hF p) := by
        intro s F hF
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          have hs_cl :
              realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k (∑ p ∈ s, F p) = 0 := by
            rw [map_sum]; exact Finset.sum_eq_zero fun p _ ↦ hF p
          exact (hmk_congr _ (by rw [map_add, hF a, hs_cl, add_zero])
            (Finset.sum_cons ha)).trans
            (((realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (prodOpen M W)).mkClass_add
                (hF a) hs_cl).trans
              (by rw [Finset.sum_cons]; exact congrArg (_ + ·) ih))
      have hF_cl : ∀ p : {idx : ι // deg idx = k},
          realCInfExtDeriv (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k
            (c p • realCInfPullbackForm (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) k
              (realFormCastDeg p.prop (forms p.val))) = 0 := fun p ↦ by
        rw [map_smul, realCInfExtDeriv_pullbackForm]
        have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
            realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
            realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
          rintro a _ rfl γ h0; exact h0
        rw [haux p.prop _ (hforms p.val), map_zero, smul_zero]
      refine (hmk_congr _ _ hform_eq).trans ((hmk_sum Finset.univ _ hF_cl).trans ?_)
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change _ = c p • realCInfDeRhamPullback (prodOpenFstMap (d₁ := d₁) (d₂ := d₂) (M := M) W) k _
      rfl
    exact hsum_cls
  -- `K.cohom k ∘ hCoeff = hEqProd ∘ basisMap`, and `hCoeff`, `hEqProd`, `basisMap` are bijective:
  have hcomp_bij : Function.Bijective (fun c ↦ K.cohom k (hCoeff c)) := by
    have hfun : (fun c ↦ K.cohom k (hCoeff c)) =
        hEqProd ∘ (fun c : {idx : ι // deg idx = k} → ℂ ↦
          ∑ p : {idx : ι // deg idx = k},
            c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
              have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                  realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                  realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
                rintro a _ rfl γ h0; exact h0
              exact haux p.prop _ (hforms p.val))) := funext hcomp
    rw [hfun]
    exact hEqProd.bijective.comp (hbasis k)
  exact (Function.Bijective.of_comp_iff (K.cohom k) hCoeff.bijective).mp hcomp_bij

/-- **Mayer–Vietoris Inductive Step** for `kunnethDeRhamHom`: bijectivity on `W₁`, `W₂`, and
`W₁ ⊓ W₂` implies bijectivity on `W₁ ⊔ W₂` via `SimpleCochainSESMorphism.bijective_of_sides`! -/
private lemma kunnethDeRhamHom_mayerVietoris {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    [T2Space N] [SigmaCompactSpace N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    {W₁ W₂ : Opens N}
    (h₁ : letI := prodComplexChartedSpace d₁ d₂ M N
      letI := prodComplexIsManifold d₁ d₂ M N
      letI := isManifold_real_infty d₂ N
      letI := isManifold_real_infty (d₁ + d₂) (M × N)
      ∀ k, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₁).cohom k))
    (h₂ : letI := prodComplexChartedSpace d₁ d₂ M N
      letI := prodComplexIsManifold d₁ d₂ M N
      letI := isManifold_real_infty d₂ N
      letI := isManifold_real_infty (d₁ + d₂) (M × N)
      ∀ k, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₂).cohom k))
    (h₁₂ : letI := prodComplexChartedSpace d₁ d₂ M N
      letI := prodComplexIsManifold d₁ d₂ M N
      letI := isManifold_real_infty d₂ N
      letI := isManifold_real_infty (d₁ + d₂) (M × N)
      ∀ k, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N)
          deg forms hforms (W₁ ⊓ W₂)).cohom k))
    (k : ℕ) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    Function.Bijective
      ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N)
        deg forms hforms (W₁ ⊔ W₂)).cohom k) := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  let W : Opens N := W₁ ⊔ W₂
  let PW : Opens (M × N) := prodOpen M W
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact (Fin d₂ → ℂ) N
  have : SecondCountableTopology W := inferInstance
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (Fin d₂ → ℂ) W
  have : SigmaCompactSpace W := inferInstance
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Fin d₁ → ℂ) M
  have : SecondCountableTopology (M × N) := inferInstance
  have : SecondCountableTopology PW := inferInstance
  have : LocallyCompactSpace PW := ChartedSpace.locallyCompactSpace (Fin (d₁ + d₂) → ℂ) PW
  have : SigmaCompactSpace PW := inferInstance
  let U' : Opens W := ⟨Subtype.val ⁻¹' (W₁ : Set N), W₁.isOpen.preimage continuous_subtypeVal⟩
  let V' : Opens W := ⟨Subtype.val ⁻¹' (W₂ : Set N), W₂.isOpen.preimage continuous_subtypeVal⟩
  have hcovW : U' ⊔ V' = ⊤ := by ext ⟨y, hy⟩; simpa [U', V', W] using hy
  let PU' : Opens PW :=
    ⟨Subtype.val ⁻¹' (prodOpen M W₁ : Set (M × N)),
      (prodOpen M W₁).isOpen.preimage continuous_subtypeVal⟩
  let PV' : Opens PW :=
    ⟨Subtype.val ⁻¹' (prodOpen M W₂ : Set (M × N)),
      (prodOpen M W₂).isOpen.preimage continuous_subtypeVal⟩
  have hcovP : PU' ⊔ PV' = ⊤ := by
    ext ⟨⟨m, y⟩, hmy⟩
    constructor
    · intro _; trivial
    · intro _
      rcases hmy.2 with h1 | h2
      · exact Or.inl ⟨trivial, h1⟩
      · exact Or.inr ⟨trivial, h2⟩
  -- Diffeomorphisms between `U', V', U' ⊓ V'` and `W₁, W₂, W₁ ⊓ W₂` (and likewise for `prodOpen`):
  let dU := opensPullbackDiffeo (E := Fin d₂ → ℂ) (le_sup_left : W₁ ≤ W)
  let dV := opensPullbackDiffeo (E := Fin d₂ → ℂ) (le_sup_right : W₂ ≤ W)
  let hUV_eq : U' ⊓ V' =
      ⟨Subtype.val ⁻¹' ((W₁ ⊓ W₂ : Opens N) : Set N),
        (W₁ ⊓ W₂).isOpen.preimage continuous_subtypeVal⟩ := by ext ⟨y, hy⟩; rfl
  let dUV := (opensPullbackDiffeo (E := Fin d₂ → ℂ) (inf_le_left.trans le_sup_left : W₁ ⊓ W₂ ≤ W))
  let dpU := opensPullbackDiffeo (E := Fin (d₁ + d₂) → ℂ)
    (show prodOpen M W₁ ≤ PW from fun _ hp ↦ ⟨trivial, Or.inl hp.2⟩)
  let dpV := opensPullbackDiffeo (E := Fin (d₁ + d₂) → ℂ)
    (show prodOpen M W₂ ≤ PW from fun _ hp ↦ ⟨trivial, Or.inr hp.2⟩)
  let dpUV := opensPullbackDiffeo (E := Fin (d₁ + d₂) → ℂ)
    (show prodOpen M (W₁ ⊓ W₂) ≤ PW from fun _ hp ↦ ⟨trivial, Or.inl hp.2.1⟩)
  have hPUV_eq : PU' ⊓ PV' =
      ⟨Subtype.val ⁻¹' (prodOpen M (W₁ ⊓ W₂) : Set (M × N)),
        (prodOpen M (W₁ ⊓ W₂)).isOpen.preimage continuous_subtypeVal⟩ := by
    ext ⟨⟨m, y⟩, _⟩; simp [PU', PV', prodOpen]
  -- Transport `K(W₁), K(W₂), K(W₁ ⊓ W₂)` along `dU, dV, dUV` and `dpU, dpV, dpUV`:
  let K_W := kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W
  let K_1 := kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₁
  let K_2 := kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₂
  let K_12 := kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms (W₁ ⊓ W₂)
  let S_top := piSES fun idx ↦ shiftSES (deg idx) (deRhamMayerVietorisSES (E := Fin d₂ → ℂ) hcovW)
  let S_bot := deRhamMayerVietorisSES (E := Fin (d₁ + d₂) → ℂ) hcovP
  -- Middle morphism `β : (∏ shift (forms U' × Ω V')) → (forms PU' × Ω PV')`:
  let β_hom : SimpleCochainHom
      (piComplex fun idx ↦ shiftComplex (deg idx)
        ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod (realCInfDeRhamComplex (Fin d₂ → ℂ) V')))
      ((realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) PU').prod
        (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) PV')) :=
    { f := fun m ↦
        { toFun := fun x ↦
            (realCInfPullbackForm dpU.invFun m
              (K_1.f m fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1),
             realCInfPullbackForm dpV.invFun m
              (K_2.f m fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2))
          map_add' := fun x y ↦ by
            apply Prod.ext
            · let a1 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).obj m :=
                fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1
              let b1 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).obj m :=
                fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (y idx j).1
              have h1 : (fun idx j ↦
                  realCInfPullbackForm dU.toFun (m - deg idx) ((x + y) idx j).1) =
                  a1 + b1 := funext fun idx ↦ funext fun j ↦ map_add _ _ _
              change realCInfPullbackForm dpU.invFun m (K_1.f m _) =
                realCInfPullbackForm dpU.invFun m (K_1.f m a1) +
                realCInfPullbackForm dpU.invFun m (K_1.f m b1)
              rw [h1, map_add (K_1.f m), realCInfPullbackForm_add_obj]
            · let a2 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj m :=
                fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2
              let b2 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj m :=
                fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (y idx j).2
              have h2 : (fun idx j ↦
                  realCInfPullbackForm dV.toFun (m - deg idx) ((x + y) idx j).2) =
                  a2 + b2 := funext fun idx ↦ funext fun j ↦ map_add _ _ _
              change realCInfPullbackForm dpV.invFun m (K_2.f m _) =
                realCInfPullbackForm dpV.invFun m (K_2.f m a2) +
                realCInfPullbackForm dpV.invFun m (K_2.f m b2)
              rw [h2, map_add (K_2.f m), realCInfPullbackForm_add_obj]
          map_smul' := fun c x ↦ by
            apply Prod.ext
            · let a1 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).obj m :=
                fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1
              have h1 : (fun idx j ↦
                  realCInfPullbackForm dU.toFun (m - deg idx) ((c • x) idx j).1) =
                  c • a1 := funext fun idx ↦ funext fun j ↦ map_smul _ _ _
              change realCInfPullbackForm dpU.invFun m (K_1.f m _) =
                c • realCInfPullbackForm dpU.invFun m (K_1.f m a1)
              rw [h1, map_smul (K_1.f m), realCInfPullbackForm_smul_obj]
            · let a2 : (piComplex fun idx ↦
                  shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj m :=
                fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2
              have h2 : (fun idx j ↦
                  realCInfPullbackForm dV.toFun (m - deg idx) ((c • x) idx j).2) =
                  c • a2 := funext fun idx ↦ funext fun j ↦ map_smul _ _ _
              change realCInfPullbackForm dpV.invFun m (K_2.f m _) =
                c • realCInfPullbackForm dpV.invFun m (K_2.f m a2)
              rw [h2, map_smul (K_2.f m), realCInfPullbackForm_smul_obj] }
      comm := fun m x ↦ by
        apply Prod.ext
        · change realCInfExtDeriv _ PU' m (realCInfPullbackForm dpU.invFun m _) =
            realCInfPullbackForm dpU.invFun (m + 1) _
          rw [realCInfExtDeriv_pullbackForm_obj]
          congr 1
          let x1 : (piComplex fun idx ↦
              shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).obj m :=
            fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1
          refine (K_1.comm m x1).trans ?_
          congr 1; funext idx j
          by_cases hle : deg idx ≤ m
          · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d m
                (x1 idx)) j) =
              realCInfPullbackForm dU.toFun (m + 1 - deg idx)
                (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d m (x idx)) j).1
            rw [shiftComplex_d_of_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁) hle]
            rw [shiftComplex_d_of_le (deg idx)
              ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hle]
            change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)
              (by omega : m - deg idx + 1 = m + 1 - deg idx)
              (realCInfExtDeriv (Fin d₂ → ℂ) W₁ (m - deg idx)
                (realCInfPullbackForm dU.toFun (m - deg idx) (x idx ⟨0, by simp [hle]⟩).1)) =
              realCInfPullbackForm dU.toFun (m + 1 - deg idx)
                (((-1 : ℂ) ^ deg idx) • (scObjCast
                  ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                  (by omega : m - deg idx + 1 = m + 1 - deg idx)
                  (realCInfExtDeriv (Fin d₂ → ℂ) U' (m - deg idx) (x idx ⟨0, by simp [hle]⟩).1,
                   realCInfExtDeriv (Fin d₂ → ℂ) V' (m - deg idx) (x idx ⟨0, by simp [hle]⟩).2)).1)
            rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]
            congr 1
            have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) U' a)
                (η₂ : RealCInfForm (Fin d₂ → ℂ) V' a),
                scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁) hab
                  (realCInfPullbackForm dU.toFun a η₁) =
                realCInfPullbackForm dU.toFun b
                  ((scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab (η₁, η₂)).1) := by
              rintro a _ rfl η₁ η₂; rfl
            exact hcast (by omega) _ _
          · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d m _) j) =
              realCInfPullbackForm dU.toFun (m + 1 - deg idx)
                (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d m (x idx)) j).1
            rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle]
            exact (map_zero (realCInfPullbackForm dU.toFun (m + 1 - deg idx))).symm
        · change realCInfExtDeriv _ PV' m (realCInfPullbackForm dpV.invFun m _) =
            realCInfPullbackForm dpV.invFun (m + 1) _
          rw [realCInfExtDeriv_pullbackForm_obj]
          congr 1
          let x2 : (piComplex fun idx ↦
              shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj m :=
            fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2
          refine (K_2.comm m x2).trans ?_
          congr 1; funext idx j
          by_cases hle : deg idx ≤ m
          · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d m
                (x2 idx)) j) =
              realCInfPullbackForm dV.toFun (m + 1 - deg idx)
                (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d m (x idx)) j).2
            rw [shiftComplex_d_of_le (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂) hle]
            rw [shiftComplex_d_of_le (deg idx)
              ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hle]
            change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)
              (by omega : m - deg idx + 1 = m + 1 - deg idx)
              (realCInfExtDeriv (Fin d₂ → ℂ) W₂ (m - deg idx)
                (realCInfPullbackForm dV.toFun (m - deg idx) (x idx ⟨0, by simp [hle]⟩).2)) =
              realCInfPullbackForm dV.toFun (m + 1 - deg idx)
                (((-1 : ℂ) ^ deg idx) • (scObjCast
                  ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                  (by omega : m - deg idx + 1 = m + 1 - deg idx)
                  (realCInfExtDeriv (Fin d₂ → ℂ) U' (m - deg idx) (x idx ⟨0, by simp [hle]⟩).1,
                   realCInfExtDeriv (Fin d₂ → ℂ) V' (m - deg idx) (x idx ⟨0, by simp [hle]⟩).2)).2)
            rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]
            congr 1
            have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) U' a)
                (η₂ : RealCInfForm (Fin d₂ → ℂ) V' a),
                scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂) hab
                  (realCInfPullbackForm dV.toFun a η₂) =
                realCInfPullbackForm dV.toFun b
                  ((scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab (η₁, η₂)).2) := by
              rintro a _ rfl η₁ η₂; rfl
            exact hcast (by omega) _ _
          · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d m _) j) =
              realCInfPullbackForm dV.toFun (m + 1 - deg idx)
                (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d m (x idx)) j).2
            rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle]
            exact (map_zero (realCInfPullbackForm dV.toFun (m + 1 - deg idx))).symm }
  -- Right morphism `γ : (∏ shift (forms (U' ⊓ V'))) → Ω (PU' ⊓ PV')`:
  let eUV_diffeo := opensEqDiffeo (E := Fin d₂ → ℂ) hUV_eq
  let ePUV_diffeo := opensEqDiffeo (E := Fin (d₁ + d₂) → ℂ) hPUV_eq
  let γ_hom : SimpleCochainHom
      (piComplex fun idx ↦ shiftComplex (deg idx)
        (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W)))
      (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) (PU' ⊓ PV' : Opens PW)) :=
    { f := fun m ↦
        { toFun := fun x ↦
            realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
              (K_12.f m fun idx j ↦
                realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx) (x idx j))
          map_add' := fun x y ↦ by
            let a1 : (piComplex fun idx ↦ shiftComplex (deg idx)
                (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
              fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                (m - deg idx) (x idx j)
            let b1 : (piComplex fun idx ↦ shiftComplex (deg idx)
                (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
              fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                (m - deg idx) (y idx j)
            have h1 : (fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                  (m - deg idx) ((x + y) idx j)) = a1 + b1 :=
              funext fun idx ↦ funext fun j ↦ map_add _ _ _
            change realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m (K_12.f m _) =
              realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m (K_12.f m a1) +
              realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m (K_12.f m b1)
            rw [h1, map_add (K_12.f m), realCInfPullbackForm_add_obj]
          map_smul' := fun c x ↦ by
            let a1 : (piComplex fun idx ↦ shiftComplex (deg idx)
                (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
              fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                (m - deg idx) (x idx j)
            have h1 : (fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                  (m - deg idx) ((c • x) idx j)) = c • a1 :=
              funext fun idx ↦ funext fun j ↦
                map_smul (realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx))
                  c (x idx j)
            change realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m (K_12.f m _) =
              c • realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m (K_12.f m a1)
            rw [h1, map_smul (K_12.f m), realCInfPullbackForm_smul_obj] }
      comm := fun m x ↦ by
        change realCInfExtDeriv _ (PU' ⊓ PV' : Opens PW) m (realCInfPullbackForm _ m _) =
          realCInfPullbackForm _ (m + 1) _
        rw [realCInfExtDeriv_pullbackForm_obj]
        congr 1
        let x12 : (piComplex fun idx ↦ shiftComplex (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
          fun idx j ↦
            realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx) (x idx j)
        refine (K_12.comm m x12).trans ?_
        congr 1; funext idx j
        by_cases hle : deg idx ≤ m
        · change (((shiftComplex (deg idx)
              (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).d m (x12 idx)) j) =
            realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m + 1 - deg idx)
              (((shiftComplex (deg idx)
                (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W))).d m (x idx)) j)
          rw [shiftComplex_d_of_le (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N)) hle]
          rw [shiftComplex_d_of_le (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W)) hle]
          change ((-1 : ℂ) ^ deg idx) •
            scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))
            (by omega : m - deg idx + 1 = m + 1 - deg idx)
            (realCInfExtDeriv (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N) (m - deg idx)
              (realCInfPullbackForm _ (m - deg idx) (x idx ⟨0, by simp [hle]⟩))) =
            realCInfPullbackForm _ (m + 1 - deg idx)
              (((-1 : ℂ) ^ deg idx) •
                scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W))
                (by omega : m - deg idx + 1 = m + 1 - deg idx)
                (realCInfExtDeriv (Fin d₂ → ℂ) (U' ⊓ V' : Opens W) (m - deg idx)
                  (x idx ⟨0, by simp [hle]⟩)))
          rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]
          congr 1
          have hcast : ∀ {a b : ℕ} (hab : a = b)
              (η : RealCInfForm (Fin d₂ → ℂ) (U' ⊓ V' : Opens W) a),
              scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N)) hab
                (realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) a η) =
              realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) b
                (scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W)) hab η) := by
            rintro a _ rfl η; rfl
          exact hcast (by omega) _
        · change (((shiftComplex (deg idx)
              (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).d m (x12 idx)) j) =
            realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m + 1 - deg idx)
              (((shiftComplex (deg idx)
                (realCInfDeRhamComplex (Fin d₂ → ℂ) (U' ⊓ V' : Opens W))).d m (x idx)) j)
          rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle]
          exact (map_zero (realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
            (m + 1 - deg idx))).symm }
  let M_ses : SimpleCochainSESMorphism S_top S_bot :=
    { α := K_W
      β := β_hom
      γ := γ_hom
      comm_i := fun m x ↦ by
        apply Prod.ext
        · change realCInfPullbackForm (RealSmoothMap.opensSubtypeVal PU') m (K_W.f m x) =
            realCInfPullbackForm dpU.invFun m
              (K_1.f m fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx)
                (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal U') (m - deg idx) (x idx j)))
          have hcompP : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal PU') m (K_W.f m x) =
              realCInfPullbackForm dpU.invFun m
                (realCInfPullbackForm (RealSmoothMap.opensInclusion
                  (show prodOpen M W₁ ≤ PW from fun _ hp ↦ ⟨trivial, Or.inl hp.2⟩)) m
                  (K_W.f m x)) := by
            rw [realCInfPullbackForm_comp_obj]
            exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) m) _
          rw [hcompP, kunnethDeRhamHom_naturality deg forms hforms (le_sup_left : W₁ ≤ W) m x]
          congr 2; funext idx j
          rw [realCInfPullbackForm_comp_obj]
          exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) _) _
        · change realCInfPullbackForm (RealSmoothMap.opensSubtypeVal PV') m (K_W.f m x) =
            realCInfPullbackForm dpV.invFun m
              (K_2.f m fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx)
                (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal V') (m - deg idx) (x idx j)))
          have hcompP : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal PV') m (K_W.f m x) =
              realCInfPullbackForm dpV.invFun m
                (realCInfPullbackForm (RealSmoothMap.opensInclusion
                  (show prodOpen M W₂ ≤ PW from fun _ hp ↦ ⟨trivial, Or.inr hp.2⟩)) m
                  (K_W.f m x)) := by
            rw [realCInfPullbackForm_comp_obj]
            exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) m) _
          rw [hcompP, kunnethDeRhamHom_naturality deg forms hforms (le_sup_right : W₂ ≤ W) m x]
          congr 2; funext idx j
          rw [realCInfPullbackForm_comp_obj]
          exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) _) _
      comm_p := fun m x ↦ by
        change realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_left : PU' ⊓ PV' ≤ PU'))
            m (realCInfPullbackForm dpU.invFun m _) -
          realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_right : PU' ⊓ PV' ≤ PV'))
            m (realCInfPullbackForm dpV.invFun m _) =
          realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
            (K_12.f m fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
              (m - deg idx)
              (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_left : U' ⊓ V' ≤ U'))
                  (m - deg idx) (x idx j).1 -
                realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_right : U' ⊓ V' ≤ V'))
                  (m - deg idx) (x idx j).2))
        have h1P : realCInfPullbackForm
            (RealSmoothMap.opensInclusion (inf_le_left : PU' ⊓ PV' ≤ PU'))
            m (realCInfPullbackForm dpU.invFun m
              (K_1.f m fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1)) =
            realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
              (K_12.f m fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                (m - deg idx)
                (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_left : U' ⊓ V' ≤ U'))
                  (m - deg idx) (x idx j).1)) := by
          rw [realCInfPullbackForm_comp_obj]
          have hfac : realCInfPullbackForm (dpU.invFun.comp (RealSmoothMap.opensInclusion
              (inf_le_left : PU' ⊓ PV' ≤ PU'))) m
              (K_1.f m fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1) =
            realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
              (realCInfPullbackForm (RealSmoothMap.opensInclusion
                (show prodOpen M (W₁ ⊓ W₂) ≤ prodOpen M W₁ from fun _ hp ↦ ⟨trivial, hp.2.1⟩)) m
                (K_1.f m fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1)) := by
            rw [realCInfPullbackForm_comp_obj]
            exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) m) _
          rw [hfac]
          congr 1
          let x1 : (piComplex fun idx ↦
              shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).obj m :=
            fun idx j ↦ realCInfPullbackForm dU.toFun (m - deg idx) (x idx j).1
          refine (kunnethDeRhamHom_naturality deg forms hforms (inf_le_left : W₁ ⊓ W₂ ≤ W₁) m
            x1).trans ?_
          congr 1; funext idx j
          rw [realCInfPullbackForm_comp_obj, realCInfPullbackForm_comp_obj]
          exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) _) _
        have h2P : realCInfPullbackForm
            (RealSmoothMap.opensInclusion (inf_le_right : PU' ⊓ PV' ≤ PV'))
            m (realCInfPullbackForm dpV.invFun m
              (K_2.f m fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2)) =
            realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
              (K_12.f m fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun)
                (m - deg idx)
                (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_right : U' ⊓ V' ≤ V'))
                  (m - deg idx) (x idx j).2)) := by
          rw [realCInfPullbackForm_comp_obj]
          have hfac : realCInfPullbackForm (dpV.invFun.comp (RealSmoothMap.opensInclusion
              (inf_le_right : PU' ⊓ PV' ≤ PV'))) m
              (K_2.f m fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2) =
            realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m
              (realCInfPullbackForm (RealSmoothMap.opensInclusion
                (show prodOpen M (W₁ ⊓ W₂) ≤ prodOpen M W₂ from fun _ hp ↦ ⟨trivial, hp.2.2⟩)) m
                (K_2.f m fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2)) := by
            rw [realCInfPullbackForm_comp_obj]
            exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) m) _
          rw [hfac]
          congr 1
          let x2 : (piComplex fun idx ↦
              shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).obj m :=
            fun idx j ↦ realCInfPullbackForm dV.toFun (m - deg idx) (x idx j).2
          refine (kunnethDeRhamHom_naturality deg forms hforms (inf_le_right : W₁ ⊓ W₂ ≤ W₂) m
            x2).trans ?_
          congr 1; funext idx j
          rw [realCInfPullbackForm_comp_obj, realCInfPullbackForm_comp_obj]
          exact LinearMap.congr_fun (realCInfPullbackForm_congr (fun _ ↦ rfl) _) _
        let a12 : (piComplex fun idx ↦ shiftComplex (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
          fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx)
            (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_left : U' ⊓ V' ≤ U'))
              (m - deg idx) (x idx j).1)
        let b12 : (piComplex fun idx ↦ shiftComplex (deg idx)
            (realCInfDeRhamComplex (Fin d₂ → ℂ) (W₁ ⊓ W₂ : Opens N))).obj m :=
          fun idx j ↦ realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx)
            (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_right : U' ⊓ V' ≤ V'))
              (m - deg idx) (x idx j).2)
        have hsub : (fun idx j ↦
            realCInfPullbackForm (eUV_diffeo.invFun.comp dUV.toFun) (m - deg idx)
              (realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_left : U' ⊓ V' ≤ U'))
                  (m - deg idx) (x idx j).1 -
                realCInfPullbackForm (RealSmoothMap.opensInclusion (inf_le_right : U' ⊓ V' ≤ V'))
                  (m - deg idx) (x idx j).2)) = a12 - b12 :=
          funext fun idx ↦ funext fun j ↦ map_sub _ _ _
        rw [h1P, h2P, hsub, map_sub (K_12.f m), realCInfPullbackForm_sub_obj] }
  -- Verify `β_hom.cohom m` and `γ_hom.cohom m` are bijective via cochain-level factorizations!
  have hβ_bij : ∀ m, Function.Bijective (β_hom.cohom m) := fun m ↦ by
    let splitFwd : SimpleCochainHom
        (piComplex fun idx ↦ shiftComplex (deg idx)
          ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod (realCInfDeRhamComplex (Fin d₂ → ℂ) V')))
        ((piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).prod
         (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂))) :=
      { f := fun n ↦
          { toFun := fun x ↦
              (fun idx j ↦ realCInfPullbackForm dU.toFun (n - deg idx) (x idx j).1,
               fun idx j ↦ realCInfPullbackForm dV.toFun (n - deg idx) (x idx j).2)
            map_add' := fun _ _ ↦ by
              apply Prod.ext <;> funext idx j <;> exact map_add _ _ _
            map_smul' := fun _ _ ↦ by
              apply Prod.ext <;> funext idx j <;> exact map_smul _ _ _ }
        comm := fun n x ↦ by
          apply Prod.ext <;> funext idx j
          · by_cases hle : deg idx ≤ n
            · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d n _) j) =
                realCInfPullbackForm dU.toFun (n + 1 - deg idx)
                  (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n (x idx)) j).1
              rw [shiftComplex_d_of_le _ _ hle, shiftComplex_d_of_le _ _ hle]
              change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)
                (by omega : n - deg idx + 1 = n + 1 - deg idx)
                (realCInfExtDeriv (Fin d₂ → ℂ) W₁ (n - deg idx)
                  (realCInfPullbackForm dU.toFun (n - deg idx) (x idx ⟨0, by simp [hle]⟩).1)) =
                realCInfPullbackForm dU.toFun (n + 1 - deg idx)
                  (((-1 : ℂ) ^ deg idx) • (scObjCast
                    ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                    (by omega : n - deg idx + 1 = n + 1 - deg idx)
                    (realCInfExtDeriv (Fin d₂ → ℂ) U' (n - deg idx) (x idx ⟨0, by simp [hle]⟩).1,
                     realCInfExtDeriv (Fin d₂ → ℂ) V' (n - deg idx)
                       (x idx ⟨0, by simp [hle]⟩).2)).1)
              rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]; congr 1
              have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) U' a)
                  (η₂ : RealCInfForm (Fin d₂ → ℂ) V' a),
                  scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁) hab
                    (realCInfPullbackForm dU.toFun a η₁) =
                  realCInfPullbackForm dU.toFun b
                    ((scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                      (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab (η₁, η₂)).1) := by
                rintro a _ rfl η₁ η₂; rfl
              exact hcast (by omega : n - deg idx + 1 = n + 1 - deg idx) _ _
            · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d n _) j) =
                realCInfPullbackForm dU.toFun (n + 1 - deg idx)
                  (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n (x idx)) j).1
              rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle]
              exact (map_zero (realCInfPullbackForm dU.toFun (n + 1 - deg idx))).symm
          · by_cases hle : deg idx ≤ n
            · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d n _) j) =
                realCInfPullbackForm dV.toFun (n + 1 - deg idx)
                  (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n (x idx)) j).2
              rw [shiftComplex_d_of_le _ _ hle, shiftComplex_d_of_le _ _ hle]
              change ((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)
                (by omega : n - deg idx + 1 = n + 1 - deg idx)
                (realCInfExtDeriv (Fin d₂ → ℂ) W₂ (n - deg idx)
                  (realCInfPullbackForm dV.toFun (n - deg idx) (x idx ⟨0, by simp [hle]⟩).2)) =
                realCInfPullbackForm dV.toFun (n + 1 - deg idx)
                  (((-1 : ℂ) ^ deg idx) • (scObjCast
                    ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                    (by omega : n - deg idx + 1 = n + 1 - deg idx)
                    (realCInfExtDeriv (Fin d₂ → ℂ) U' (n - deg idx) (x idx ⟨0, by simp [hle]⟩).1,
                     realCInfExtDeriv (Fin d₂ → ℂ) V' (n - deg idx)
                       (x idx ⟨0, by simp [hle]⟩).2)).2)
              rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]; congr 1
              have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) U' a)
                  (η₂ : RealCInfForm (Fin d₂ → ℂ) V' a),
                  scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂) hab
                    (realCInfPullbackForm dV.toFun a η₂) =
                  realCInfPullbackForm dV.toFun b
                    ((scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                      (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab (η₁, η₂)).2) := by
                rintro a _ rfl η₁ η₂; rfl
              exact hcast (by omega : n - deg idx + 1 = n + 1 - deg idx) _ _
            · change (((shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d n _) j) =
                realCInfPullbackForm dV.toFun (n + 1 - deg idx)
                  (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n (x idx)) j).2
              rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle]
              exact (map_zero (realCInfPullbackForm dV.toFun (n + 1 - deg idx))).symm }
    let splitBwd : SimpleCochainHom
        ((piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).prod
         (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)))
        (piComplex fun idx ↦ shiftComplex (deg idx)
          ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))) :=
      { f := fun n ↦
          { toFun := fun p idx j ↦
              (realCInfPullbackForm dU.invFun (n - deg idx) (p.1 idx j),
               realCInfPullbackForm dV.invFun (n - deg idx) (p.2 idx j))
            map_add' := fun _ _ ↦ by
              funext idx j; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
            map_smul' := fun c p ↦ by
              funext idx j
              exact Prod.ext (map_smul (realCInfPullbackForm dU.invFun (n - deg idx)) c (p.1 idx j))
                (map_smul (realCInfPullbackForm dV.invFun (n - deg idx)) c (p.2 idx j)) }
        comm := fun n p ↦ by
          funext idx j
          by_cases hle : deg idx ≤ n
          · change (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n _) j) =
              (realCInfPullbackForm dU.invFun (n + 1 - deg idx)
                (((shiftComplex (deg idx)
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d n (p.1 idx)) j),
               realCInfPullbackForm dV.invFun (n + 1 - deg idx)
                (((shiftComplex (deg idx)
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d n (p.2 idx)) j))
            rw [shiftComplex_d_of_le _ _ hle, shiftComplex_d_of_le _ _ hle,
              shiftComplex_d_of_le _ _ hle]
            apply Prod.ext
            · change (((-1 : ℂ) ^ deg idx) • (scObjCast
                ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                (by omega : n - deg idx + 1 = n + 1 - deg idx)
                (realCInfExtDeriv (Fin d₂ → ℂ) U' (n - deg idx)
                  (realCInfPullbackForm dU.invFun (n - deg idx) (p.1 idx ⟨0, by simp [hle]⟩)),
                 realCInfExtDeriv (Fin d₂ → ℂ) V' (n - deg idx)
                  (realCInfPullbackForm dV.invFun (n - deg idx) (p.2 idx ⟨0, by simp [hle]⟩)))).1) =
                realCInfPullbackForm dU.invFun (n + 1 - deg idx)
                  (((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)
                    (by omega : n - deg idx + 1 = n + 1 - deg idx)
                    (realCInfExtDeriv (Fin d₂ → ℂ) W₁ (n - deg idx) (p.1 idx ⟨0, by simp [hle]⟩)))
              rw [realCInfExtDeriv_pullbackForm_obj, realCInfPullbackForm_smul_obj]; congr 1
              have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) W₁ a)
                  (η₂ : RealCInfForm (Fin d₂ → ℂ) V' a),
                  (scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab
                    (realCInfPullbackForm dU.invFun a η₁, η₂)).1 =
                  realCInfPullbackForm dU.invFun b
                    (scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁) hab η₁) := by
                rintro a _ rfl η₁ η₂; rfl
              exact hcast (by omega : n - deg idx + 1 = n + 1 - deg idx) _ _
            · change (((-1 : ℂ) ^ deg idx) • (scObjCast
                ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))
                (by omega : n - deg idx + 1 = n + 1 - deg idx)
                (realCInfExtDeriv (Fin d₂ → ℂ) U' (n - deg idx)
                  (realCInfPullbackForm dU.invFun (n - deg idx) (p.1 idx ⟨0, by simp [hle]⟩)),
                 realCInfExtDeriv (Fin d₂ → ℂ) V' (n - deg idx)
                  (realCInfPullbackForm dV.invFun (n - deg idx) (p.2 idx ⟨0, by simp [hle]⟩)))).2) =
                realCInfPullbackForm dV.invFun (n + 1 - deg idx)
                  (((-1 : ℂ) ^ deg idx) • scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)
                    (by omega : n - deg idx + 1 = n + 1 - deg idx)
                    (realCInfExtDeriv (Fin d₂ → ℂ) W₂ (n - deg idx) (p.2 idx ⟨0, by simp [hle]⟩)))
              simp_rw [realCInfExtDeriv_pullbackForm_obj]
              rw [realCInfPullbackForm_smul_obj]; congr 1
              have hcast : ∀ {a b : ℕ} (hab : a = b) (η₁ : RealCInfForm (Fin d₂ → ℂ) U' a)
                  (η₂ : RealCInfForm (Fin d₂ → ℂ) W₂ a),
                  (scObjCast ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                    (realCInfDeRhamComplex (Fin d₂ → ℂ) V')) hab
                    (η₁, realCInfPullbackForm dV.invFun a η₂)).2 =
                  realCInfPullbackForm dV.invFun b
                    (scObjCast (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂) hab η₂) := by
                rintro a _ rfl η₁ η₂; rfl
              exact hcast (by omega : n - deg idx + 1 = n + 1 - deg idx) _ _
          · change (((shiftComplex (deg idx) ((realCInfDeRhamComplex (Fin d₂ → ℂ) U').prod
                (realCInfDeRhamComplex (Fin d₂ → ℂ) V'))).d n _) j) =
              (realCInfPullbackForm dU.invFun (n + 1 - deg idx)
                (((shiftComplex (deg idx)
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁)).d n (p.1 idx)) j),
               realCInfPullbackForm dV.invFun (n + 1 - deg idx)
                (((shiftComplex (deg idx)
                  (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)).d n (p.2 idx)) j))
            rw [shiftComplex_d_of_not_le _ _ hle, shiftComplex_d_of_not_le _ _ hle,
              shiftComplex_d_of_not_le _ _ hle]
            exact Prod.ext
              (map_zero (realCInfPullbackForm dU.invFun (n + 1 - deg idx))).symm
              (map_zero (realCInfPullbackForm dV.invFun (n + 1 - deg idx))).symm }
    have hsplit_bij : Function.Bijective (splitFwd.cohom m) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨splitBwd.cohom m, ?_, ?_⟩
      · intro x
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext; funext idx j
        exact Prod.ext
          (realCInfPullbackForm_comp_id_obj dU.toFun dU.invFun (fun _ ↦ rfl) _ _)
          (realCInfPullbackForm_comp_id_obj dV.toFun dV.invFun (fun _ ↦ rfl) _ _)
      · intro y
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext; apply Prod.ext <;> funext idx j
        · exact realCInfPullbackForm_comp_id_obj dU.invFun dU.toFun (fun _ ↦ rfl) _ _
        · exact realCInfPullbackForm_comp_id_obj dV.invFun dV.toFun (fun _ ↦ rfl) _ _
    let eMid := SimpleCochainComplex.prodCohomEquiv
      (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₁))
      (piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W₂)) m
    let eTgt := (SimpleCochainComplex.prodCohomEquiv
        (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) PU')
        (realCInfDeRhamComplex (Fin (d₁ + d₂) → ℂ) PV') m).trans
      ((dpU.deRhamEquiv m).prodCongr (dpV.deRhamEquiv m))
    have hfac : ∀ x, eTgt (β_hom.cohom m x) =
        Prod.map (K_1.cohom m) (K_2.cohom m) (eMid (splitFwd.cohom m x)) := by
      intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      apply Prod.ext
      · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext
        exact realCInfPullbackForm_comp_id_obj dpU.invFun dpU.toFun (fun _ ↦ rfl) m _
      · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext
        exact realCInfPullbackForm_comp_id_obj dpV.invFun dpV.toFun (fun _ ↦ rfl) m _
    have hcomp_bij : Function.Bijective (eTgt ∘ β_hom.cohom m) := by
      have hfun : (eTgt ∘ β_hom.cohom m) =
          Prod.map (K_1.cohom m) (K_2.cohom m) ∘ eMid ∘ splitFwd.cohom m := funext hfac
      rw [hfun]
      exact (Function.Bijective.prodMap (h₁ m) (h₂ m)).comp (eMid.bijective.comp hsplit_bij)
    exact (Function.Bijective.of_comp_iff' eTgt.bijective _).mp hcomp_bij
  have hγ_bij : ∀ m, Function.Bijective (γ_hom.cohom m) := fun m ↦ by
    let fSrc := piHom fun idx ↦
      shiftHom (deg idx) (realPullbackCochainHom (eUV_diffeo.invFun.comp dUV.toFun))
    let gSrc := piHom fun idx ↦
      shiftHom (deg idx) (realPullbackCochainHom (dUV.invFun.comp eUV_diffeo.toFun))
    have hfSrc_bij : Function.Bijective (fSrc.cohom m) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨gSrc.cohom m, ?_, ?_⟩
      · intro x
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext; funext idx j
        exact realCInfPullbackForm_comp_id_obj
          (eUV_diffeo.invFun.comp dUV.toFun) (dUV.invFun.comp eUV_diffeo.toFun) (fun _ ↦ rfl) _ _
      · intro y
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        congr 1; apply Subtype.ext; funext idx j
        exact realCInfPullbackForm_comp_id_obj
          (dUV.invFun.comp eUV_diffeo.toFun) (eUV_diffeo.invFun.comp dUV.toFun) (fun _ ↦ rfl) _ _
    let eTgt := (ePUV_diffeo.deRhamEquiv m).symm.trans (dpUV.deRhamEquiv m)
    have hfac : ∀ x, eTgt (γ_hom.cohom m x) = K_12.cohom m (fSrc.cohom m x) := by
      intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      change realCInfPullbackForm dpUV.toFun m
        (realCInfPullbackForm ePUV_diffeo.invFun m
          (realCInfPullbackForm (dpUV.invFun.comp ePUV_diffeo.toFun) m _)) = _
      rw [← realCInfPullbackForm_comp]
      exact realCInfPullbackForm_comp_id_obj
        (dpUV.invFun.comp ePUV_diffeo.toFun) (ePUV_diffeo.invFun.comp dpUV.toFun)
        (fun _ ↦ rfl) m _
    have hcomp_bij : Function.Bijective (eTgt ∘ γ_hom.cohom m) := by
      have hfun : (eTgt ∘ γ_hom.cohom m) = K_12.cohom m ∘ fSrc.cohom m := funext hfac
      rw [hfun]; exact (h₁₂ m).comp hfSrc_bij
    exact (Function.Bijective.of_comp_iff' eTgt.bijective _).mp hcomp_bij
  exact M_ses.bijective_of_sides hβ_bij hγ_bij k

/-- Helper: `kunnethDeRhamHom` is bijective on equal open subsets `W₁ = W₂`. -/
private lemma kunnethDeRhamHom_bijective_congr {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    {W₁ W₂ : Opens N} (hEq : W₁ = W₂) (k : ℕ) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₁).cohom k) ↔
      Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N)
          deg forms hforms W₂).cohom k) := by
  subst hEq; exact Iff.rfl

/-- Helper: `kunnethDeRhamHom` is bijective on an empty open subset `W : Opens N`. -/
private lemma kunnethDeRhamHom_bijective_of_isEmpty {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    (W : Opens N) [IsEmpty W] (k : ℕ) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    Function.Bijective
      ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W).cohom k) := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  have hEmpP : IsEmpty (prodOpen M W) := ⟨fun p ↦ IsEmpty.false (⟨p.val.2, p.prop.2⟩ : W)⟩
  have hsubTgt : Subsingleton (RealCInfDeRhamCohomology (Fin (d₁ + d₂) → ℂ) (prodOpen M W) k) :=
    realCInfDeRham_subsingleton_of_isEmpty (E := Fin (d₁ + d₂) → ℂ) k
  have h0 : Subsingleton
      ((piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).obj k) :=
    ⟨fun x y ↦ funext fun idx ↦ funext fun j ↦
      (realCInfForm_subsingleton_of_isEmpty (E := Fin d₂ → ℂ) (M := W) (k - deg idx)).elim _ _⟩
  have hsubSrc : Subsingleton
      ((piComplex fun idx ↦ shiftComplex (deg idx) (realCInfDeRhamComplex (Fin d₂ → ℂ) W)).H k) :=
    ⟨fun x y ↦ by
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      congr 1; exact Subtype.ext (h0.elim _ _)⟩
  exact ⟨fun _ _ _ ↦ hsubSrc.elim _ _, fun y ↦ ⟨0, hsubTgt.elim _ _⟩⟩

private lemma opens_inf_finset_sup_loc {N : Type u} [TopologicalSpace N] {α : Type*}
    (s : Finset α) (W : Opens N) (f : α → Opens N) :
    W ⊓ s.sup f = s.sup (fun i ↦ W ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sup_insert, inf_sup_left, ih]

private lemma opens_inf_finset_inf_loc {N : Type u} [TopologicalSpace N] {α : Type*}
    {s : Finset α} (hs : s.Nonempty) (W : Opens N) (f : α → Opens N) :
    W ⊓ s.inf f = s.inf (fun i ↦ W ⊓ f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ← ih, ← inf_assoc (W ⊓ f a) W,
      inf_right_comm W (f a) W, inf_idem, inf_assoc]

/-- **Good-Cover Induction for de Rham Künneth**: if `U : Fin r → Opens N` is a finite good
family on `N`, then `kunnethDeRhamHom (Finset.univ.sup U)` is bijective in every degree `k`! -/
private lemma kunnethDeRhamHom_bijective_of_goodFamily {d₁ d₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d₁ → ℂ) M] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M]
    [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace (Fin d₂ → ℂ) N] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω N]
    [T2Space N] [SigmaCompactSpace N]
    {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (forms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, RealCInfForm (Fin d₁ → ℂ) M (deg idx))
    (hforms : letI := isManifold_real_infty d₁ M
      ∀ idx : ι, realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) (forms idx) = 0)
    (hbasis : letI := isManifold_real_infty d₁ M
      ∀ k : ℕ, Function.Bijective
        (fun c : {idx : ι // deg idx = k} → ℂ ↦
          ∑ p : {idx : ι // deg idx = k},
            c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
              have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                  realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                  realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
                rintro a _ rfl γ h0; exact h0
              exact haux p.prop _ (hforms p.val))))
    (r : ℕ) :
    letI := prodComplexChartedSpace d₁ d₂ M N
    letI := prodComplexIsManifold d₁ d₂ M N
    letI := isManifold_real_infty d₂ N
    letI := isManifold_real_infty (d₁ + d₂) (M × N)
    ∀ (U : Fin r → Opens N),
      (∀ s : Finset (Fin r), s.Nonempty → ((s.inf U : Opens N) : Set N).Nonempty →
        Nonempty (RealSmoothHomotopyEquiv (Fin d₂ → ℂ) (Fin 0 → ℝ) (s.inf U : Opens N)
          PUnit.{u + 1})) →
      ∀ k, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms
          (Finset.univ.sup U)).cohom k) := by
  let _ := prodComplexChartedSpace d₁ d₂ M N
  let _ := prodComplexIsManifold d₁ d₂ M N
  let _ := isManifold_real_infty d₁ M
  let _ := isManifold_real_infty d₂ N
  let _ := isManifold_real_infty (d₁ + d₂) (M × N)
  induction r with
  | zero =>
    intro U _ k
    have hbot : Finset.univ.sup U = ⊥ := by simp
    have : IsEmpty (Finset.univ.sup U : Opens N) := by
      rw [hbot]; exact ⟨fun ⟨_, hx⟩ ↦ hx⟩
    exact kunnethDeRhamHom_bijective_of_isEmpty deg forms hforms (Finset.univ.sup U) k
  | succ r ih =>
    intro U hgood k
    let W₁ : Opens N := U 0
    let U' : Fin r → Opens N := fun i ↦ U i.succ
    let W₂ : Opens N := Finset.univ.sup U'
    have hsup : Finset.univ.sup U = W₁ ⊔ W₂ := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
    have hW₁ : ∀ m, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₁).cohom m) :=
      fun m ↦ by
        by_cases hne : (W₁ : Set N).Nonempty
        · have hs : ({0} : Finset (Fin (r + 1))).inf U = W₁ := by simp [W₁]
          have hne' : ((({0} : Finset (Fin (r + 1))).inf U : Opens N) : Set N).Nonempty := by
            rwa [hs]
          obtain ⟨e⟩ := hgood {0} (Finset.singleton_nonempty 0) hne'
          exact (kunnethDeRhamHom_bijective_congr deg forms hforms hs m).mp
            (kunnethDeRhamHom_bijective_of_contractible deg forms hforms hbasis _ e m)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have : IsEmpty W₁ := ⟨fun ⟨y, hy⟩ ↦ by
            have : y ∈ (∅ : Set N) := hne ▸ hy
            exact this⟩
          exact kunnethDeRhamHom_bijective_of_isEmpty deg forms hforms W₁ m
    have hW₂ : ∀ m, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N) deg forms hforms W₂).cohom m) :=
      ih U' fun s hs hne ↦ by
        have hEq : (s.image Fin.succ).inf U = s.inf U' := by rw [Finset.inf_image]; rfl
        have hne' : (((s.image Fin.succ).inf U : Opens N) : Set N).Nonempty := by rwa [hEq]
        obtain ⟨e⟩ := hgood (s.image Fin.succ) (hs.image Fin.succ) hne'
        exact ⟨hEq ▸ e⟩
    have hW₁₂ : ∀ m, Function.Bijective
        ((kunnethDeRhamHom (d₁ := d₁) (d₂ := d₂) (M := M) (N := N)
          deg forms hforms (W₁ ⊓ W₂)).cohom m) :=
      fun m ↦ by
        let U'' : Fin r → Opens N := fun i ↦ W₁ ⊓ U' i
        have hdist : W₁ ⊓ W₂ = Finset.univ.sup U'' := opens_inf_finset_sup_loc Finset.univ W₁ U'
        have hbij := ih U'' (fun s hs hne ↦ by
          have hEq : (insert 0 (s.image Fin.succ)).inf U = s.inf U'' := by
            rw [Finset.inf_insert, Finset.inf_image]
            exact opens_inf_finset_inf_loc hs W₁ U'
          have hne' : (((insert 0 (s.image Fin.succ)).inf U : Opens N) : Set N).Nonempty := by
            rwa [hEq]
          obtain ⟨e⟩ := hgood (insert 0 (s.image Fin.succ)) (Finset.insert_nonempty _ _) hne'
          exact ⟨hEq ▸ e⟩) m
        exact (kunnethDeRhamHom_bijective_congr deg forms hforms hdist m).mpr hbij
    exact (kunnethDeRhamHom_bijective_congr deg forms hforms hsup k).mpr
      (kunnethDeRhamHom_mayerVietoris deg forms hforms hW₁ hW₂ hW₁₂ k)

/-- **UNIVERSAL BETTI PRODUCT FORMULA (`smoothProjective_prod_finrank_eq`)**:
For **EVERY** pair of smooth complex projective varieties `X^{d₁}, Y^{d₂}` over `Spec ℂ` and
**EVERY** degree `k : ℕ`:
`b_k(X × Y) = ∑_{a : Fin (k + 1)} b_a(X) · b_{k - a}(Y)`! -/
theorem smoothProjective_prod_finrank_eq {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) :
    Module.finrank ℚ
        (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k) =
      ∑ a : Fin (k + 1),
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val) *
        Module.finrank ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := by
  classical
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints toSpecX × ComplexPoints toSpecY)
  let M := ComplexPoints toSpecX
  let N := ComplexPoints toSpecY
  let MZ := ComplexPoints (fiberProdToSpecC toSpecX toSpecY)
  -- Step 1: Helper equating `finrank ℚ H^m(Z, ℚ)` with `finrank ℂ (RealCInfDeRhamCohomology Z m)`:
  have hfin_eq : ∀ {Z : Scheme.{u}} {d : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ] (m : ℕ),
      letI := smoothProjectiveChartedSpace d toSpecZ
      letI := smoothProjectiveIsManifold d toSpecZ
      letI := isManifold_real_infty d (ComplexPoints toSpecZ)
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m) =
        Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d → ℂ) (ComplexPoints toSpecZ) m) := by
    intro Z d toSpecZ _ _ m
    let _ := smoothProjectiveChartedSpace d toSpecZ
    let _ := smoothProjectiveIsManifold d toSpecZ
    let _ := isManifold_real_infty d (ComplexPoints toSpecZ)
    have hfd : FiniteDimensional ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m) :=
      (smoothProjective_canonicalPureHodgeStructure (d := d)
        (toSpecC := toSpecZ) m).finiteDimensional
    have h1 : Module.finrank ℂ (Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m) :=
      Module.finrank_baseChange
    have h2 : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m) ≃ₗ[ℂ]
        RealCInfDeRhamCohomology (Fin d → ℂ) (ComplexPoints toSpecZ) m :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m).symm.trans
        (cinfDeRhamEquivReal d (ComplexPoints toSpecZ) m)
    rw [← h1, h2.finrank_eq]
  -- Step 2: Biholomorphism `MZ ≃ M × N` gives `H^k_{dR}(MZ) ≃ H^k_{dR}(M × N)`:
  let Φ := complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
  let Φ_fwd : RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin (d₁ + d₂) → ℂ) MZ (M × N) :=
    { toFun := Φ
      continuous := Φ.continuous
      contDiffOn_inCharts := fun {eZ} heZ {eP} heP ↦
        (complexPointsFiberProdHomeo_contDiffOn (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) eZ heZ eP heP).restrict_scalars ℝ
          |>.of_le (by simp) }
  let Φ_bwd : RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin (d₁ + d₂) → ℂ) (M × N) MZ :=
    { toFun := Φ.symm
      continuous := Φ.symm.continuous
      contDiffOn_inCharts := fun {eP} heP {eZ} heZ ↦
        (complexPointsFiberProdHomeo_symm_contDiffOn (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) eP heP eZ heZ).restrict_scalars ℝ
          |>.of_le (by simp) }
  let eMZ : RealSmoothHomotopyEquiv (Fin (d₁ + d₂) → ℂ) (Fin (d₁ + d₂) → ℂ) MZ (M × N) :=
    RealSmoothHomotopyEquiv.ofDiffeo Φ_fwd Φ_bwd Φ.left_inv Φ.right_inv
  -- Step 3: Pick finite `ℂ`-bases of `H^a_{dR}(M)` for `a ≤ 2 * d₁`, lifted to closed forms:
  have hfdM : ∀ a : ℕ, FiniteDimensional ℂ (RealCInfDeRhamCohomology (Fin d₁ → ℂ) M a) := fun a ↦ by
    have hq : Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) a) :=
      (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
        a).finiteDimensional
    have hc : Module.Finite ℂ (Complexification (RationalSingularCohomology (TopCat.of M) a)) :=
      Module.Finite.of_basis
        ((Module.finBasis ℚ (RationalSingularCohomology (TopCat.of M) a)).baseChange ℂ)
    exact Module.Finite.equiv
      ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a).symm.trans
      (cinfDeRhamEquivReal d₁ M a))
  have hfdN : ∀ b : ℕ, FiniteDimensional ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N b) := fun b ↦ by
    have hq : Module.Finite ℚ (RationalSingularCohomology (TopCat.of N) b) :=
      (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
        b).finiteDimensional
    have hc : Module.Finite ℂ (Complexification (RationalSingularCohomology (TopCat.of N) b)) :=
      Module.Finite.of_basis
        ((Module.finBasis ℚ (RationalSingularCohomology (TopCat.of N) b)).baseChange ℂ)
    exact Module.Finite.equiv
      ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) b).symm.trans
      (cinfDeRhamEquivReal d₂ N b))
  let β : ℕ → ℕ := fun a ↦ Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₁ → ℂ) M a)
  let bM : ∀ a : Fin (2 * d₁ + 1),
      Module.Basis (Fin (β a.val)) ℂ (RealCInfDeRhamCohomology (Fin d₁ → ℂ) M a.val) := fun a ↦
    Module.finBasisOfFinrankEq ℂ _ rfl
  let ι := Σ a : Fin (2 * d₁ + 1), Fin (β a.val)
  let deg : ι → ℕ := fun idx ↦ idx.1.val
  have hrep : ∀ idx : ι, ∃ γ : RealCInfForm (Fin d₁ → ℂ) M (deg idx),
      ∃ hγ : realCInfExtDeriv (Fin d₁ → ℂ) M (deg idx) γ = 0,
        realCInfDeRhamClass γ hγ = bM idx.1 idx.2 := fun idx ↦ by
    obtain ⟨⟨γ, hγ⟩, hmk⟩ := Submodule.Quotient.mk_surjective _ (bM idx.1 idx.2)
    exact ⟨γ, hγ, hmk⟩
  choose forms hforms hforms_cls using hrep
  have hbasis : ∀ m : ℕ, Function.Bijective
      (fun c : {idx : ι // deg idx = m} → ℂ ↦
        ∑ p : {idx : ι // deg idx = m},
          c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
            have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
              rintro a _ rfl γ h0; exact h0
            exact haux p.prop _ (hforms p.val))) := fun m ↦ by
    by_cases hm : m ≤ 2 * d₁
    · let mFin : Fin (2 * d₁ + 1) := ⟨m, by omega⟩
      let eIdx : {idx : ι // deg idx = m} ≃ Fin (β m) :=
        { toFun := fun p ↦ (congrArg (fun n ↦ Fin (β n)) p.prop).mp p.val.2
          invFun := fun i ↦ ⟨⟨mFin, i⟩, rfl⟩
          left_inv := fun ⟨⟨⟨a, ha⟩, i⟩, hp⟩ ↦ by
            dsimp only [deg] at hp; subst hp; rfl
          right_inv := fun i ↦ rfl }
      have hfun : (fun c : {idx : ι // deg idx = m} → ℂ ↦
          ∑ p : {idx : ι // deg idx = m},
            c p • realCInfDeRhamClass (realFormCastDeg p.prop (forms p.val)) (by
              have haux : ∀ {a b : ℕ} (hab : a = b) (γ : RealCInfForm (Fin d₁ → ℂ) M a),
                  realCInfExtDeriv (Fin d₁ → ℂ) M a γ = 0 →
                  realCInfExtDeriv (Fin d₁ → ℂ) M b (realFormCastDeg hab γ) = 0 := by
                rintro a _ rfl γ h0; exact h0
              exact haux p.prop _ (hforms p.val))) =
          (bM mFin).equivFun.symm ∘ (Equiv.arrowCongr eIdx (Equiv.refl ℂ)) := by
        funext c
        rw [Function.comp_apply, Module.Basis.equivFun_symm_apply]
        symm
        refine Fintype.sum_equiv eIdx.symm _ _ fun i ↦ ?_
        have hcls :
            realCInfDeRhamClass (realFormCastDeg (rfl : deg ⟨mFin, i⟩ = m) (forms ⟨mFin, i⟩))
            (hforms ⟨mFin, i⟩) = bM mFin i := hforms_cls ⟨mFin, i⟩
        change c (eIdx.symm i) • bM mFin i =
          c (eIdx.symm i) • realCInfDeRhamClass (realFormCastDeg (rfl : deg ⟨mFin, i⟩ = m)
            (forms ⟨mFin, i⟩)) (hforms ⟨mFin, i⟩)
        rw [hcls]
      rw [hfun]
      exact (bM mFin).equivFun.symm.bijective.comp (Equiv.arrowCongr eIdx (Equiv.refl ℂ)).bijective
    · have hgt : 2 * d₁ < m := by omega
      have hsubM : Subsingleton (RealCInfDeRhamCohomology (Fin d₁ → ℂ) M m) := by
        have := realCInfForm_subsingleton_of_gt (d := d₁) (M := M) hgt
        infer_instance
      have hEmp : IsEmpty {idx : ι // deg idx = m} := ⟨fun p ↦ by
        have : p.val.1.val < 2 * d₁ + 1 := p.val.1.isLt
        have : p.val.1.val = m := p.prop
        omega⟩
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- Step 4: Apply good-cover induction to `exists_goodCover_smoothProjective` on `N`:
  obtain ⟨r, U, hcov, hgood⟩ := exists_goodCover_smoothProjective (d := d₂) (toSpecC := toSpecY)
  have hbij_sup := kunnethDeRhamHom_bijective_of_goodFamily (d₁ := d₁) (d₂ := d₂) (M := M) (N := N)
    deg forms hforms hbasis r U hgood k
  have hbij_top := (kunnethDeRhamHom_bijective_congr deg forms hforms hcov k).mp hbij_sup
  -- Step 5: Compute `finrank ℂ` on both sides of the isomorphism `K_top.cohom k`:
  let eTopN := opensTopDiffeo (Fin d₂ → ℂ) N
  let eTopMN_dR : RealCInfDeRhamCohomology (Fin (d₁ + d₂) → ℂ) (prodOpen M ⊤) k ≃ₗ[ℂ]
      RealCInfDeRhamCohomology (Fin (d₁ + d₂) → ℂ) (M × N) k :=
    ((opensEqDiffeo (E := Fin (d₁ + d₂) → ℂ) (prodOpen_top M N).symm).deRhamEquiv k).trans
      ((opensTopDiffeo (Fin (d₁ + d₂) → ℂ) (M × N)).deRhamEquiv k)
  let eKunneth : ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
      RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - deg idx)) ≃ₗ[ℂ]
      RealCInfDeRhamCohomology (Fin (d₁ + d₂) → ℂ) MZ k :=
    ((piComplexCohomEquiv _ k).trans
      (LinearEquiv.piCongrRight fun idx ↦
        (shiftComplexCohomEquiv (deg idx) _ k).trans
          (LinearEquiv.piCongrRight fun _ ↦ eTopN.deRhamEquiv (k - deg idx)))).symm.trans
    ((LinearEquiv.ofBijective _ hbij_top).trans
      (eTopMN_dR.trans (eMZ.deRhamEquiv k)))
  have hLHS : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of MZ) k) =
      Module.finrank ℂ ((idx : ι) → Fin (if deg idx ≤ k then 1 else 0) →
        RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - deg idx)) := by
    rw [hfin_eq (d := d₁ + d₂) (toSpecZ := fiberProdToSpecC toSpecX toSpecY) k,
      ← eKunneth.finrank_eq]
  have _ : ∀ b, Module.Finite ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N b) := hfdN
  rw [hLHS, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  -- Evaluate the sum over `ι = Σ a : Fin (2 * d₁ + 1), Fin (β a)`:
  rw [Fintype.sum_sigma]
  have hinner : ∀ a : Fin (2 * d₁ + 1),
      (∑ _ : Fin (β a.val), (if a.val ≤ k then 1 else 0) *
        Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val))) =
      β a.val * ((if a.val ≤ k then 1 else 0) *
        Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val))) := fun a ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change (∑ a : Fin (2 * d₁ + 1), ∑ _ : Fin (β a.val), (if a.val ≤ k then 1 else 0) *
      Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val))) = _
  simp_rw [hinner]
  have hRHS_eq : ∀ a : Fin (k + 1),
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) a.val) *
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of N) (k - a.val)) =
      β a.val * Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val)) :=
    fun a ↦ by
      rw [hfin_eq (d := d₁) (toSpecZ := toSpecX) a.val,
        hfin_eq (d := d₂) (toSpecZ := toSpecY) (k - a.val)]
  change _ = ∑ a : Fin (k + 1),
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) a.val) *
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of N) (k - a.val))
  simp_rw [hRHS_eq]
  have hβ_zero : ∀ m : ℕ, 2 * d₁ < m → β m = 0 := fun m hm ↦ by
    have := realCInfForm_subsingleton_of_gt (d := d₁) (M := M) hm
    have : Subsingleton (RealCInfDeRhamCohomology (Fin d₁ → ℂ) M m) := inferInstance
    exact Module.finrank_zero_of_subsingleton
  -- Both sums equal `∑ a ∈ Finset.range (min (2 * d₁ + 1) (k + 1)), β a * b_{k - a}(N)`:
  have hL_range : (∑ a : Fin (2 * d₁ + 1),
      β a.val * ((if a.val ≤ k then 1 else 0) *
        Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val)))) =
      ∑ a ∈ (Finset.range (2 * d₁ + 1)).filter (· ≤ k),
        β a * Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a)) := by
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ β a * ((if a ≤ k then 1 else 0) *
      Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a))))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ≤ k <;> simp [ha]
  have hR_range : (∑ a : Fin (k + 1),
      β a.val * Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a.val))) =
      ∑ a ∈ (Finset.range (k + 1)).filter (· ≤ 2 * d₁),
        β a * Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a)) := by
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ β a *
      Module.finrank ℂ (RealCInfDeRhamCohomology (Fin d₂ → ℂ) N (k - a)))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ≤ 2 * d₁
    · simp [ha]
    · simp [ha, hβ_zero a (by omega)]
  rw [hL_range, hR_range]
  congr 1
  ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega

end GoodCoverDeRhamKunneth

-- === SECTION 1C: Universal Rational Künneth Isomorphism and Hodge Bidegree Compatibility ===

section UniversalRationalKunneth

/-- **External Cohomology Product** `α ⊠ β := pr₁^* α ⌣ pr₂^* β`. -/
def smoothProjective_externalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (a b : ℕ) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a →ₗ[ℚ]
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (a + b) :=
  ((rationalSingularCupProduct
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) a b).comp
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a)).flip.comp
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b) |>.flip

lemma smoothProjective_externalProd_apply {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (a b : ℕ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) :
    smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂) (toSpecX := toSpecX) (toSpecY := toSpecY)
        a b α β =
      rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) a b
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a α)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b β) := rfl

/-- **Rational Künneth Linear Map**
`Φ_k^ℚ : (∀ a : Fin (k + 1), H^a(X, ℚ) ⊗_ℚ H^{k - a}(Y, ℚ)) →ₗ[ℚ] H^k(X × Y, ℚ)`. -/
def smoothProjective_kunnethMap {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) :
    ((a : Fin (k + 1)) →
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k :=
  ∑ a : Fin (k + 1),
    ((cohomCast (by omega : a.val + (k - a.val) = k)).comp
      (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)))).comp
      (LinearMap.proj a)

lemma smoothProjective_kunnethMap_apply {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ)
    (x : (a : Fin (k + 1)) →
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) :
    smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂) (toSpecX := toSpecX) (toSpecY := toSpecY)
        k x =
      ∑ a : Fin (k + 1),
        cohomCast (by omega : a.val + (k - a.val) = k)
          (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)) (x a)) := by
  simp only [smoothProjective_kunnethMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

/-- Helper: vanishing of `RationalSingularCohomology (X(ℂ)) m` for `m > 2 * d`. -/
lemma smoothProjective_cohomology_subsingleton_of_gt {X : Scheme.{u}} {d m : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hm : 2 * d < m) :
    Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) m) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  have hsubR : Subsingleton (RealCInfDeRhamCohomology (Fin d → ℂ) (ComplexPoints toSpecC) m) := by
    have := realCInfForm_subsingleton_of_gt (d := d) (M := ComplexPoints toSpecC) hm
    infer_instance
  have hsubC : Subsingleton
      (Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) m)) :=
    @Equiv.subsingleton _ _
      ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) m).symm.trans
        (cinfDeRhamEquivReal d (ComplexPoints toSpecC) m)).toEquiv hsubR
  exact ⟨fun x y ↦ complexificationMap_injective _ (hsubC.elim _ _)⟩

private lemma sp_cinfExtDeriv_wedge_zero {n p q : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {γ₁ : CInfDifferentialForm n M p} {γ₂ : CInfDifferentialForm n M q}
    (h1 : cinfExtDeriv n M p γ₁ = 0) (h2 : cinfExtDeriv n M q γ₂ = 0) :
    cinfExtDeriv n M (p + q) (cinfWedge n M p q γ₁ γ₂) = 0 := by
  rw [cinfExtDeriv_wedge, h1, h2, cinfWedge_zero_left, cinfWedge_zero_right, map_zero,
    smul_zero, add_zero]

private lemma sp_cinfExtDeriv_cast_zero {n p q : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hpq : p = q) {γ : CInfDifferentialForm n M p} (h : cinfExtDeriv n M p γ = 0) :
    cinfExtDeriv n M q (cinfFormCastDeg hpq γ) = 0 := by
  subst hpq; exact h

private lemma sp_deRhamIso_cast {Z : Scheme.{u}} {d m₁ m₂ : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (hm : m₁ = m₂) (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m₁)
    (γ : letI := smoothProjectiveChartedSpace d toSpecZ
         letI := smoothProjectiveIsManifold d toSpecZ
         CInfDifferentialForm d (ComplexPoints toSpecZ) m₁)
    (hγ : letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          cinfExtDeriv d (ComplexPoints toSpecZ) m₁ γ = 0)
    (h : letI := smoothProjectiveChartedSpace d toSpecZ
         letI := smoothProjectiveIsManifold d toSpecZ
         complexificationMap _ x = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₁
           (cinfDeRhamClass γ hγ)) :
    letI := smoothProjectiveChartedSpace d toSpecZ
    letI := smoothProjectiveIsManifold d toSpecZ
    complexificationMap _ (cohomCast hm x) =
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₂
        (cinfDeRhamClass (cinfFormCastDeg hm γ) (sp_cinfExtDeriv_cast_zero hm hγ)) := by
  subst hm; exact h

private lemma sp_deRhamIso_pullback {Z W : Scheme.{u}} {dZ dW m : ℕ}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension dZ toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension dW toSpecW] [IsProjectiveOverSpecC toSpecW]
    (f : Z ⟶ W) (hf : f ≫ toSpecW = toSpecZ)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) m)
    (γ : letI := smoothProjectiveChartedSpace dW toSpecW
         letI := smoothProjectiveIsManifold dW toSpecW
         CInfDifferentialForm dW (ComplexPoints toSpecW) m)
    (hγ : letI := smoothProjectiveChartedSpace dW toSpecW
          letI := smoothProjectiveIsManifold dW toSpecW
          cinfExtDeriv dW (ComplexPoints toSpecW) m γ = 0)
    (hx : letI := smoothProjectiveChartedSpace dW toSpecW
          letI := smoothProjectiveIsManifold dW toSpecW
          complexificationMap _ x = smoothProjective_deRhamIso (d := dW) (toSpecC := toSpecW) m
            (cinfDeRhamClass γ hγ)) :
    letI := smoothProjectiveChartedSpace dZ toSpecZ
    letI := smoothProjectiveIsManifold dZ toSpecZ
    letI := smoothProjectiveChartedSpace dW toSpecW
    letI := smoothProjectiveIsManifold dW toSpecW
    complexificationMap _ (smoothProjective_pullback (d₁ := dZ) (d₂ := dW) f hf m x) =
      smoothProjective_deRhamIso (d := dZ) (toSpecC := toSpecZ) m
        (cinfDeRhamClass
          (holomorphic_cinfPullbackForm
            (complexPoints_holomorphicMap_of_hom (d₁ := dZ) (d₂ := dW) f hf) m γ)
          (by rw [holomorphic_cinfPullbackForm_extDeriv, hγ, map_zero])) := by
  let _ := smoothProjectiveChartedSpace dZ toSpecZ
  let _ := smoothProjectiveIsManifold dZ toSpecZ
  let _ := smoothProjectiveChartedSpace dW toSpecW
  let _ := smoothProjectiveIsManifold dW toSpecW
  have hpb := smoothProjective_deRhamIso_pullback (d₁ := dZ) (d₂ := dW) f hf γ hγ
  dsimp only at hpb
  rw [← hx] at hpb
  change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] x) = _ at hpb
  rw [LinearMap.baseChange_tmul] at hpb
  exact hpb

private lemma sp_deRhamIso_cup {Z : Scheme.{u}} {d m₁ m₂ : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m₁)
    (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) m₂)
    (γ₁ : letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          CInfDifferentialForm d (ComplexPoints toSpecZ) m₁)
    (hγ₁ : letI := smoothProjectiveChartedSpace d toSpecZ
           letI := smoothProjectiveIsManifold d toSpecZ
           cinfExtDeriv d (ComplexPoints toSpecZ) m₁ γ₁ = 0)
    (γ₂ : letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          CInfDifferentialForm d (ComplexPoints toSpecZ) m₂)
    (hγ₂ : letI := smoothProjectiveChartedSpace d toSpecZ
           letI := smoothProjectiveIsManifold d toSpecZ
           cinfExtDeriv d (ComplexPoints toSpecZ) m₂ γ₂ = 0)
    (hx₁ : letI := smoothProjectiveChartedSpace d toSpecZ
           letI := smoothProjectiveIsManifold d toSpecZ
           complexificationMap _ x₁ = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₁
             (cinfDeRhamClass γ₁ hγ₁))
    (hx₂ : letI := smoothProjectiveChartedSpace d toSpecZ
           letI := smoothProjectiveIsManifold d toSpecZ
           complexificationMap _ x₂ = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₂
             (cinfDeRhamClass γ₂ hγ₂)) :
    letI := smoothProjectiveChartedSpace d toSpecZ
    letI := smoothProjectiveIsManifold d toSpecZ
    complexificationMap _ (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ))
        m₁ m₂ x₁ x₂) =
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) (m₁ + m₂)
        (cinfDeRhamClass (cinfWedge d (ComplexPoints toSpecZ) m₁ m₂ γ₁ γ₂)
          (sp_cinfExtDeriv_wedge_zero hγ₁ hγ₂)) := by
  let _ := smoothProjectiveChartedSpace d toSpecZ
  let _ := smoothProjectiveIsManifold d toSpecZ
  have hw := smoothProjective_deRhamIso_wedge_eq_cup (d := d) (toSpecC := toSpecZ)
    (cinfDeRhamClass γ₁ hγ₁) (cinfDeRhamClass γ₂ hγ₂)
  rw [← hx₁, ← hx₂] at hw
  have hcc : complexSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) m₁ m₂
      (complexificationMap _ x₁) (complexificationMap _ x₂) =
      complexificationMap _ (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ))
        m₁ m₂ x₁ x₂) := by
    change ((1 : ℂ) * (1 : ℂ)) ⊗ₜ[ℚ] _ = (1 : ℂ) ⊗ₜ[ℚ] _
    rw [mul_one]
  rw [hcc] at hw
  exact hw.symm

private lemma sp_traceTopC_of_deRhamIso {Z : Scheme.{u}} {d : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * d))
    (γ : letI := smoothProjectiveChartedSpace d toSpecZ
         letI := smoothProjectiveIsManifold d toSpecZ
         CInfDifferentialForm d (ComplexPoints toSpecZ) (2 * d))
    (hγ : letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          cinfExtDeriv d (ComplexPoints toSpecZ) (2 * d) γ = 0)
    (hx : letI := smoothProjectiveChartedSpace d toSpecZ
          letI := smoothProjectiveIsManifold d toSpecZ
          complexificationMap _ x = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ)
            (2 * d) (cinfDeRhamClass γ hγ)) :
    letI := smoothProjectiveChartedSpace d toSpecZ
    letI := smoothProjectiveIsManifold d toSpecZ
    smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecZ) (complexificationMap _ x) =
      manifoldIntegral d (ComplexPoints toSpecZ) γ := by
  let _ := smoothProjectiveChartedSpace d toSpecZ
  let _ := smoothProjectiveIsManifold d toSpecZ
  rw [hx]
  dsimp only [smoothProjective_canonicalTraceTopC]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact cinfDeRhamTraceTop_cinfDeRhamClass γ hγ

private lemma sp_fourfold_wedge_swap {d₁ d₂ a b p₁ q₁ k : ℕ}
    {M₁ M₂ MZ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    [TopologicalSpace MZ] [ChartedSpace (Fin (d₁ + d₂) → ℂ) MZ]
    [IsManifold (𝓘(ℂ, Fin (d₁ + d₂) → ℂ)) ω MZ]
    (π₁Hol : HolomorphicMap (d₁ + d₂) d₁ MZ M₁) (π₂Hol : HolomorphicMap (d₁ + d₂) d₂ MZ M₂)
    (hk : a + b = k) (htot : k + (p₁ + q₁) = 2 * (d₁ + d₂))
    (ω₁ : CInfDifferentialForm d₁ M₁ a) (ω₂ : CInfDifferentialForm d₂ M₂ b)
    (η₁ : CInfDifferentialForm d₁ M₁ p₁) (η₂ : CInfDifferentialForm d₂ M₂ q₁) :
    cinfFormCastDeg htot
      (cinfWedge (d₁ + d₂) MZ k (p₁ + q₁)
        (cinfFormCastDeg hk
          (cinfWedge (d₁ + d₂) MZ a b
            (holomorphic_cinfPullbackForm π₁Hol a ω₁)
            (holomorphic_cinfPullbackForm π₂Hol b ω₂)))
        (cinfWedge (d₁ + d₂) MZ p₁ q₁
          (holomorphic_cinfPullbackForm π₁Hol p₁ η₁)
          (holomorphic_cinfPullbackForm π₂Hol q₁ η₂))) =
      ((-1 : ℂ) ^ (b * p₁)) •
        cinfFormCastDeg (by omega : (a + p₁) + (b + q₁) = 2 * (d₁ + d₂))
          (cinfWedge (d₁ + d₂) MZ (a + p₁) (b + q₁)
            (holomorphic_cinfPullbackForm π₁Hol (a + p₁) (cinfWedge d₁ M₁ a p₁ ω₁ η₁))
            (holomorphic_cinfPullbackForm π₂Hol (b + q₁) (cinfWedge d₂ M₂ b q₁ ω₂ η₂))) := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · have hcast_in : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
        (γ : CInfDifferentialForm (d₁ + d₂) MZ m₁),
        (cinfFormCastDeg hm γ).inChart e he w = altDomCast hm (γ.inChart e he w) := by
      rintro m₁ _ rfl γ; ext v; rfl
    have hpb_w : ∀ (dW r₁ r₂ : ℕ) (MW : Type u) [TopologicalSpace MW]
        [ChartedSpace (Fin dW → ℂ) MW] [IsManifold (𝓘(ℂ, Fin dW → ℂ)) ω MW]
        (f : HolomorphicMap (d₁ + d₂) dW MZ MW)
        (γ₁ : CInfDifferentialForm dW MW r₁) (γ₂ : CInfDifferentialForm dW MW r₂),
        (holomorphic_cinfPullbackForm f (r₁ + r₂) (cinfWedge dW MW r₁ r₂ γ₁ γ₂)).inChart e he w =
          altWedge ((holomorphic_cinfPullbackForm f r₁ γ₁).inChart e he w)
            ((holomorphic_cinfPullbackForm f r₂ γ₂).inChart e he w) := by
      intro dW r₁ r₂ MW _ _ _ f γ₁ γ₂
      let _ := isManifold_real_infty dW MW
      let _ := isManifold_real_infty (d₁ + d₂) MZ
      have h := realCInfPullbackForm_wedge (holomorphic_toRealSmoothMap f)
        (cinfFormEquivReal dW MW r₁ γ₁) (cinfFormEquivReal dW MW r₂ γ₂)
      exact congrArg (fun ξ ↦ ξ.inChart e he w) h
    let A := (holomorphic_cinfPullbackForm π₁Hol a ω₁).inChart e he w
    let B := (holomorphic_cinfPullbackForm π₂Hol b ω₂).inChart e he w
    let C := (holomorphic_cinfPullbackForm π₁Hol p₁ η₁).inChart e he w
    let D := (holomorphic_cinfPullbackForm π₂Hol q₁ η₂).inChart e he w
    have hcast_wedgeL : ∀ {m₁ m₂ r : ℕ} (hm : m₁ = m₂)
        (x : (Fin (d₁ + d₂) → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ)
        (y : (Fin (d₁ + d₂) → ℂ) [⋀^Fin r]→L[ℝ] ℂ),
        altWedge (altDomCast hm x) y =
          altDomCast (congrArg (· + r) hm) (altWedge x y) := by
      rintro m₁ _ r rfl x y; ext v; rfl
    have hcast_wedgeR : ∀ {r m₁ m₂ : ℕ} (hm : m₁ = m₂)
        (x : (Fin (d₁ + d₂) → ℂ) [⋀^Fin r]→L[ℝ] ℂ)
        (y : (Fin (d₁ + d₂) → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ),
        altWedge x (altDomCast hm y) =
          altDomCast (congrArg (r + ·) hm) (altWedge x y) := by
      rintro r m₁ _ rfl x y; ext v; rfl
    have hcast_comp : ∀ {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
        (x : (Fin (d₁ + d₂) → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ),
        altDomCast h₂ (altDomCast h₁ x) = altDomCast (h₁.trans h₂) x := by
      rintro m₁ _ _ rfl rfl x; rfl
    have hcast_smul : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (c : ℂ)
        (x : (Fin (d₁ + d₂) → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ),
        altDomCast hm (c • x) = c • altDomCast hm x := by
      rintro m₁ _ rfl c x; rfl
    rw [CInfDifferentialForm.inChart_smul, hcast_in, hcast_in]
    change altDomCast htot
        (altWedge ((cinfFormCastDeg hk _).inChart e he w) (altWedge C D)) =
      ((-1 : ℂ) ^ (b * p₁)) •
        altDomCast (by omega : (a + p₁) + (b + q₁) = 2 * (d₁ + d₂))
          (altWedge
            ((holomorphic_cinfPullbackForm π₁Hol (a + p₁)
              (cinfWedge d₁ M₁ a p₁ ω₁ η₁)).inChart e he w)
            ((holomorphic_cinfPullbackForm π₂Hol (b + q₁)
              (cinfWedge d₂ M₂ b q₁ ω₂ η₂)).inChart e he w))
    rw [hcast_in, hcast_wedgeL, hcast_comp,
      hpb_w d₁ a p₁ M₁ π₁Hol ω₁ η₁, hpb_w d₂ b q₁ M₂ π₂Hol ω₂ η₂]
    have h1 : altDomCast (Nat.add_assoc a b (p₁ + q₁)) (altWedge (altWedge A B) (altWedge C D)) =
        altWedge A (altWedge B (altWedge C D)) := altWedge_assoc A B (altWedge C D)
    have h2 : altDomCast (Nat.add_assoc b p₁ q₁) (altWedge (altWedge B C) D) =
        altWedge B (altWedge C D) := altWedge_assoc B C D
    have h3' : altDomCast (Nat.add_comm b p₁) (altWedge B C) =
        ((-1 : ℂ) ^ (b * p₁)) • altWedge C B := by
      have h := altWedge_comm C B
      rwa [Nat.mul_comm p₁ b] at h
    have h4 : altDomCast (Nat.add_assoc p₁ b q₁) (altWedge (altWedge C B) D) =
        altWedge C (altWedge B D) := altWedge_assoc C B D
    have h5 : altDomCast (Nat.add_assoc a p₁ (b + q₁)) (altWedge (altWedge A C) (altWedge B D)) =
        altWedge A (altWedge C (altWedge B D)) := altWedge_assoc A C (altWedge B D)
    calc
      altDomCast (by omega : (a + b) + (p₁ + q₁) = 2 * (d₁ + d₂))
          (altWedge (altWedge A B) (altWedge C D))
        = altDomCast (by omega : a + (b + (p₁ + q₁)) = 2 * (d₁ + d₂))
            (altDomCast (Nat.add_assoc a b (p₁ + q₁))
              (altWedge (altWedge A B) (altWedge C D))) := by rw [hcast_comp]
      _ = altDomCast (by omega : a + (b + (p₁ + q₁)) = 2 * (d₁ + d₂))
            (altWedge A (altDomCast (Nat.add_assoc b p₁ q₁) (altWedge (altWedge B C) D))) := by
          rw [h1, h2]
      _ = altDomCast (by omega : a + ((b + p₁) + q₁) = 2 * (d₁ + d₂))
            (altWedge A (altWedge (altWedge B C) D)) := by
          rw [hcast_wedgeR, hcast_comp]
      _ = altDomCast (by omega : a + ((p₁ + b) + q₁) = 2 * (d₁ + d₂))
            (altWedge A (altWedge (altDomCast (Nat.add_comm b p₁) (altWedge B C)) D)) := by
          rw [hcast_wedgeL, hcast_wedgeR, hcast_comp]
      _ = altDomCast (by omega : a + ((p₁ + b) + q₁) = 2 * (d₁ + d₂))
            (altWedge A (altWedge (((-1 : ℂ) ^ (b * p₁)) • altWedge C B) D)) := by rw [h3']
      _ = ((-1 : ℂ) ^ (b * p₁)) •
            altDomCast (by omega : a + ((p₁ + b) + q₁) = 2 * (d₁ + d₂))
              (altWedge A (altWedge (altWedge C B) D)) := by
          rw [altWedge_smul_left, altWedge_smul_right, hcast_smul]
      _ = ((-1 : ℂ) ^ (b * p₁)) •
            altDomCast (by omega : a + (p₁ + (b + q₁)) = 2 * (d₁ + d₂))
              (altWedge A (altDomCast (Nat.add_assoc p₁ b q₁) (altWedge (altWedge C B) D))) := by
          rw [hcast_wedgeR, hcast_comp]
      _ = ((-1 : ℂ) ^ (b * p₁)) •
            altDomCast (by omega : a + (p₁ + (b + q₁)) = 2 * (d₁ + d₂))
              (altDomCast (Nat.add_assoc a p₁ (b + q₁))
                (altWedge (altWedge A C) (altWedge B D))) := by rw [h4, h5]
      _ = ((-1 : ℂ) ^ (b * p₁)) •
            altDomCast (by omega : (a + p₁) + (b + q₁) = 2 * (d₁ + d₂))
              (altWedge (altWedge A C) (altWedge B D)) := by rw [hcast_comp]
  · rw [(cinfFormCastDeg _ _).zero_outside e he w hw,
      (((-1 : ℂ) ^ (b * p₁)) • cinfFormCastDeg _ _).zero_outside e he w hw]

private lemma sp_traceTop_prod_cup_integral {X Y : Scheme.{u}} {d₁ d₂ a p₁ b q₁ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (h1 : a + p₁ = 2 * d₁) (h2 : b + q₁ = 2 * d₂)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) p₁)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) q₁)
    (ω₁ : letI := smoothProjectiveChartedSpace d₁ toSpecX
          letI := smoothProjectiveIsManifold d₁ toSpecX
          CInfDifferentialForm d₁ (ComplexPoints toSpecX) a)
    (hω₁ : letI := smoothProjectiveChartedSpace d₁ toSpecX
           letI := smoothProjectiveIsManifold d₁ toSpecX
           cinfExtDeriv d₁ (ComplexPoints toSpecX) a ω₁ = 0)
    (η₁ : letI := smoothProjectiveChartedSpace d₁ toSpecX
          letI := smoothProjectiveIsManifold d₁ toSpecX
          CInfDifferentialForm d₁ (ComplexPoints toSpecX) p₁)
    (hη₁ : letI := smoothProjectiveChartedSpace d₁ toSpecX
           letI := smoothProjectiveIsManifold d₁ toSpecX
           cinfExtDeriv d₁ (ComplexPoints toSpecX) p₁ η₁ = 0)
    (ω₂ : letI := smoothProjectiveChartedSpace d₂ toSpecY
          letI := smoothProjectiveIsManifold d₂ toSpecY
          CInfDifferentialForm d₂ (ComplexPoints toSpecY) b)
    (hω₂ : letI := smoothProjectiveChartedSpace d₂ toSpecY
           letI := smoothProjectiveIsManifold d₂ toSpecY
           cinfExtDeriv d₂ (ComplexPoints toSpecY) b ω₂ = 0)
    (η₂ : letI := smoothProjectiveChartedSpace d₂ toSpecY
          letI := smoothProjectiveIsManifold d₂ toSpecY
          CInfDifferentialForm d₂ (ComplexPoints toSpecY) q₁)
    (hη₂ : letI := smoothProjectiveChartedSpace d₂ toSpecY
           letI := smoothProjectiveIsManifold d₂ toSpecY
           cinfExtDeriv d₂ (ComplexPoints toSpecY) q₁ η₂ = 0)
    (hα_iso : letI := smoothProjectiveChartedSpace d₁ toSpecX
              letI := smoothProjectiveIsManifold d₁ toSpecX
              complexificationMap _ α =
                smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a
                  (cinfDeRhamClass ω₁ hω₁))
    (hu_iso : letI := smoothProjectiveChartedSpace d₁ toSpecX
              letI := smoothProjectiveIsManifold d₁ toSpecX
              complexificationMap _ u =
                smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) p₁
                  (cinfDeRhamClass η₁ hη₁))
    (hβ_iso : letI := smoothProjectiveChartedSpace d₂ toSpecY
              letI := smoothProjectiveIsManifold d₂ toSpecY
              complexificationMap _ β =
                smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) b
                  (cinfDeRhamClass ω₂ hω₂))
    (hv_iso : letI := smoothProjectiveChartedSpace d₂ toSpecY
              letI := smoothProjectiveIsManifold d₂ toSpecY
              complexificationMap _ v =
                smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) q₁
                  (cinfDeRhamClass η₂ hη₂)) :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    letI := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    letI := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    manifoldIntegral (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
        (cinfFormCastDeg (by omega : (a + p₁) + (b + q₁) = 2 * (d₁ + d₂))
          (cinfWedge (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)) (a + p₁) (b + q₁)
            (holomorphic_cinfPullbackForm
              (complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
                (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY))
              (a + p₁) (cinfWedge d₁ (ComplexPoints toSpecX) a p₁ ω₁ η₁))
            (holomorphic_cinfPullbackForm
              (complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
                (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY))
              (b + q₁) (cinfWedge d₂ (ComplexPoints toSpecY) b q₁ ω₂ η₂)))) =
      (smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
        (cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a p₁ α u)) :
          ℂ) *
      (smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
        (cohomCast h2 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) b q₁ β v)) :
          ℂ) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let MZ := ComplexPoints (fiberProdToSpecC toSpecX toSpecY)
  let π₁Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
  let π₂Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
  let αu := cohomCast h1 (rationalSingularCupProduct (TopCat.of M₁) a p₁ α u)
  let βv := cohomCast h2 (rationalSingularCupProduct (TopCat.of M₂) b q₁ β v)
  let γ₁ := cinfFormCastDeg h1 (cinfWedge d₁ M₁ a p₁ ω₁ η₁)
  let γ₂ := cinfFormCastDeg h2 (cinfWedge d₂ M₂ b q₁ ω₂ η₂)
  have hγ₁ : cinfExtDeriv d₁ M₁ (2 * d₁) γ₁ = 0 :=
    sp_cinfExtDeriv_cast_zero h1 (sp_cinfExtDeriv_wedge_zero hω₁ hη₁)
  have hγ₂ : cinfExtDeriv d₂ M₂ (2 * d₂) γ₂ = 0 :=
    sp_cinfExtDeriv_cast_zero h2 (sp_cinfExtDeriv_wedge_zero hω₂ hη₂)
  have htr12 := congrArg (Rat.cast (K := ℂ))
    (smoothProjective_traceTop_prod_cup (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) αu βv)
  rw [Rat.cast_mul, smoothProjective_canonicalTraceTop_cast] at htr12
  have hcup1 := sp_deRhamIso_cast (d := d₁) (toSpecZ := toSpecX) h1
    (rationalSingularCupProduct (TopCat.of M₁) a p₁ α u)
    (cinfWedge d₁ M₁ a p₁ ω₁ η₁) (sp_cinfExtDeriv_wedge_zero hω₁ hη₁)
    (sp_deRhamIso_cup (d := d₁) (toSpecZ := toSpecX) α u ω₁ hω₁ η₁ hη₁ hα_iso hu_iso)
  have hcup2 := sp_deRhamIso_cast (d := d₂) (toSpecZ := toSpecY) h2
    (rationalSingularCupProduct (TopCat.of M₂) b q₁ β v)
    (cinfWedge d₂ M₂ b q₁ ω₂ η₂) (sp_cinfExtDeriv_wedge_zero hω₂ hη₂)
    (sp_deRhamIso_cup (d := d₂) (toSpecZ := toSpecY) β v ω₂ hω₂ η₂ hη₂ hβ_iso hv_iso)
  have hpb1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
    (toSpecZ := fiberProdToSpecC toSpecX toSpecY) (toSpecW := toSpecX)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) αu γ₁ hγ₁ hcup1
  have hpb2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
    (toSpecZ := fiberProdToSpecC toSpecX toSpecY) (toSpecW := toSpecY)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) βv γ₂ hγ₂ hcup2
  let pγ₁ := holomorphic_cinfPullbackForm π₁Hol (2 * d₁) γ₁
  let pγ₂ := holomorphic_cinfPullbackForm π₂Hol (2 * d₂) γ₂
  have hpγ₁ : cinfExtDeriv (d₁ + d₂) MZ (2 * d₁) pγ₁ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hγ₁, map_zero]
  have hpγ₂ : cinfExtDeriv (d₁ + d₂) MZ (2 * d₂) pγ₂ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hγ₂, map_zero]
  have hcup12 := sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := fiberProdToSpecC toSpecX toSpecY)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) αu)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) βv)
    pγ₁ hpγ₁ pγ₂ hpγ₂ hpb1 hpb2
  have hprod_iso := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := fiberProdToSpecC toSpecX toSpecY)
    (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
    (rationalSingularCupProduct (TopCat.of MZ) (2 * d₁) (2 * d₂)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) αu)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) βv))
    (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂) pγ₁ pγ₂)
    (sp_cinfExtDeriv_wedge_zero hpγ₁ hpγ₂) hcup12
  have htr_prod_raw := sp_traceTopC_of_deRhamIso (d := d₁ + d₂)
    (toSpecZ := fiberProdToSpecC toSpecX toSpecY) _ _ _ hprod_iso
  have hform_eq : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ = 2 * d₁) (hr₂ : r₂ = 2 * d₂)
      (ζ₁ : CInfDifferentialForm d₁ M₁ r₁) (ζ₂ : CInfDifferentialForm d₂ M₂ r₂),
      cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂)
          (holomorphic_cinfPullbackForm π₁Hol (2 * d₁) (cinfFormCastDeg hr₁ ζ₁))
          (holomorphic_cinfPullbackForm π₂Hol (2 * d₂) (cinfFormCastDeg hr₂ ζ₂))) =
      cinfFormCastDeg (by omega : r₁ + r₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) MZ r₁ r₂
          (holomorphic_cinfPullbackForm π₁Hol r₁ ζ₁)
          (holomorphic_cinfPullbackForm π₂Hol r₂ ζ₂)) := by
    rintro _ _ rfl rfl ζ₁ ζ₂; rfl
  rw [hform_eq h1 h2 (cinfWedge d₁ M₁ a p₁ ω₁ η₁) (cinfWedge d₂ M₂ b q₁ ω₂ η₂)] at htr_prod_raw
  rw [← htr_prod_raw, htr12]

/-- **Exact Product Trace of Four-Fold External Cup Pairing**:
for `a + b = k`, `a₀ + b₀ = k`, `a₀ ≤ 2 d₁`, `b₀ ≤ 2 d₂`,
`Tr_{X × Y}((α ⊠ β) ⌣ (u ⊠ v)) = (-1)^{b₀(2d₁ - a₀)} Tr_X(α ⌣ u) Tr_Y(β ⌣ v)`
if `a = a₀`, else `0`. -/
lemma smoothProjective_traceTop_externalProd_pairing {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a a₀ : Fin (k + 1)) (ha₀ : a₀.val ≤ 2 * d₁) (hb₀ : k - a₀.val ≤ 2 * d₂)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val))
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁ - a₀.val))
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - (k - a₀.val))) :
    smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
        (cohomCast (by omega : k + ((2 * d₁ - a₀.val) + (2 * d₂ - (k - a₀.val))) = 2 * (d₁ + d₂))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
            k ((2 * d₁ - a₀.val) + (2 * d₂ - (k - a₀.val)))
            (cohomCast (by omega : a.val + (k - a.val) = k)
              (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) α β))
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY)
              (2 * d₁ - a₀.val) (2 * d₂ - (k - a₀.val)) u v))) =
      if h : a = a₀ then
        ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₁ - a₀.val))) *
          smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
            (cohomCast (by omega : a.val + (2 * d₁ - a₀.val) = 2 * d₁)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                a.val (2 * d₁ - a₀.val) α u)) *
          smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega : (k - a.val) + (2 * d₂ - (k - a₀.val)) = 2 * d₂)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                (k - a.val) (2 * d₂ - (k - a₀.val)) β v))
      else 0 := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let MZ := ComplexPoints (fiberProdToSpecC toSpecX toSpecY)
  let b := k - a.val
  let p₁ := 2 * d₁ - a₀.val
  let q₁ := 2 * d₂ - (k - a₀.val)
  apply Rat.cast_injective (α := ℂ)
  rw [smoothProjective_canonicalTraceTop_cast]
  -- Pick closed `C^∞` representatives `ω₁, ω₂, η₁, η₂`:
  obtain ⟨⟨ω₁, hω₁⟩, hω₁_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val).symm
      (complexificationMap _ α))
  obtain ⟨⟨ω₂, hω₂⟩, hω₂_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) b).symm
      (complexificationMap _ β))
  obtain ⟨⟨η₁, hη₁⟩, hη₁_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) p₁).symm
      (complexificationMap _ u))
  obtain ⟨⟨η₂, hη₂⟩, hη₂_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) q₁).symm
      (complexificationMap _ v))
  have hα_iso : complexificationMap _ α =
      smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val (cinfDeRhamClass ω₁ hω₁) := by
    have h1 := congrArg (smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val) hω₁_eq
    simpa [cinfDeRhamClass] using h1.symm
  have hβ_iso : complexificationMap _ β =
      smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) b (cinfDeRhamClass ω₂ hω₂) := by
    have h2 := congrArg (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) b) hω₂_eq
    simpa [cinfDeRhamClass] using h2.symm
  have hu_iso : complexificationMap _ u =
      smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) p₁ (cinfDeRhamClass η₁ hη₁) := by
    have h3 := congrArg (smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) p₁) hη₁_eq
    simpa [cinfDeRhamClass] using h3.symm
  have hv_iso : complexificationMap _ v =
      smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) q₁ (cinfDeRhamClass η₂ hη₂) := by
    have h4 := congrArg (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) q₁) hη₂_eq
    simpa [cinfDeRhamClass] using h4.symm
  let π₁Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
  let π₂Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
  let pω₁ := holomorphic_cinfPullbackForm π₁Hol a.val ω₁
  let pω₂ := holomorphic_cinfPullbackForm π₂Hol b ω₂
  let pη₁ := holomorphic_cinfPullbackForm π₁Hol p₁ η₁
  let pη₂ := holomorphic_cinfPullbackForm π₂Hol q₁ η₂
  have hpω₁ : cinfExtDeriv (d₁ + d₂) MZ a.val pω₁ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hω₁, map_zero]
  have hpω₂ : cinfExtDeriv (d₁ + d₂) MZ b pω₂ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hω₂, map_zero]
  have hpη₁ : cinfExtDeriv (d₁ + d₂) MZ p₁ pη₁ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hη₁, map_zero]
  have hpη₂ : cinfExtDeriv (d₁ + d₂) MZ q₁ pη₂ = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hη₂, map_zero]
  -- Rewrite the LHS complexified class via `smoothProjective_deRhamIso`:
  let lhsForm : CInfDifferentialForm (d₁ + d₂) MZ (2 * (d₁ + d₂)) :=
    cinfFormCastDeg (by omega : k + (p₁ + q₁) = 2 * (d₁ + d₂))
      (cinfWedge (d₁ + d₂) MZ k (p₁ + q₁)
        (cinfFormCastDeg (by omega : a.val + b = k) (cinfWedge (d₁ + d₂) MZ a.val b pω₁ pω₂))
        (cinfWedge (d₁ + d₂) MZ p₁ q₁ pη₁ pη₂))
  have hlhsForm_cl : cinfExtDeriv (d₁ + d₂) MZ (2 * (d₁ + d₂)) lhsForm = 0 :=
    sp_cinfExtDeriv_cast_zero _ (sp_cinfExtDeriv_wedge_zero
      (sp_cinfExtDeriv_cast_zero _ (sp_cinfExtDeriv_wedge_zero hpω₁ hpω₂))
      (sp_cinfExtDeriv_wedge_zero hpη₁ hpη₂))
  have hlhs_iso :
      complexificationMap _ (cohomCast (by omega : k + (p₁ + q₁) = 2 * (d₁ + d₂))
        (rationalSingularCupProduct (TopCat.of MZ) k (p₁ + q₁)
          (cohomCast (by omega : a.val + b = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val b α β))
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) p₁ q₁ u v))) =
      smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
        (2 * (d₁ + d₂)) (cinfDeRhamClass lhsForm hlhsForm_cl) :=
    sp_deRhamIso_cast _ _ _ _ (sp_deRhamIso_cup _ _ _ _ _ _
      (sp_deRhamIso_cast _ _ _ _ (sp_deRhamIso_cup _ _ _ _ _ _
        (sp_deRhamIso_pullback (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
          α ω₁ hω₁ hα_iso)
        (sp_deRhamIso_pullback (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
          β ω₂ hω₂ hβ_iso)))
      (sp_deRhamIso_cup _ _ _ _ _ _
        (sp_deRhamIso_pullback (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
          u η₁ hη₁ hu_iso)
        (sp_deRhamIso_pullback (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
          v η₂ hη₂ hv_iso)))
  have hlhs_int := sp_traceTopC_of_deRhamIso _ lhsForm hlhsForm_cl hlhs_iso
  rw [hlhs_int]
  -- Pointwise algebraic reordering:
  -- `((pω₁ ∧ pω₂) ∧ (pη₁ ∧ pη₂)) = (-1)^{b * p₁} • ((pω₁ ∧ pη₁) ∧ (pω₂ ∧ pη₂))`!
  let rhsForm : CInfDifferentialForm (d₁ + d₂) MZ (2 * (d₁ + d₂)) :=
    ((-1 : ℂ) ^ (b * p₁)) •
      cinfFormCastDeg (by omega : (a.val + p₁) + (b + q₁) = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) MZ (a.val + p₁) (b + q₁)
          (holomorphic_cinfPullbackForm π₁Hol (a.val + p₁) (cinfWedge d₁ M₁ a.val p₁ ω₁ η₁))
          (holomorphic_cinfPullbackForm π₂Hol (b + q₁) (cinfWedge d₂ M₂ b q₁ ω₂ η₂)))
  have hlhs_eq_rhs : lhsForm = rhsForm :=
    sp_fourfold_wedge_swap π₁Hol π₂Hol (by omega) (by omega) ω₁ ω₂ η₁ η₂
  rw [hlhs_eq_rhs]
  by_cases ha : a = a₀
  · subst ha
    simp only [↓reduceDIte, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    have htr := sp_traceTop_prod_cup_integral (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY)
      (by omega : a.val + p₁ = 2 * d₁) (by omega : b + q₁ = 2 * d₂)
      α u β v ω₁ hω₁ η₁ hη₁ ω₂ hω₂ η₂ hη₂ hα_iso hu_iso hβ_iso hv_iso
    dsimp only [rhsForm]
    rw [map_smul, smul_eq_mul, htr]
    ring
  · simp only [ha, ↓reduceDIte, Rat.cast_zero]
    have hne : a.val ≠ a₀.val := fun h ↦ ha (Fin.ext h)
    have hzero : rhsForm = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt₂ : 2 * d₂ < b + q₁ := by omega
        have h0 : cinfWedge d₂ M₂ b q₁ ω₂ η₂ = 0 := cinfDifferentialForm_eq_zero_of_gt hgt₂ _
        dsimp only [rhsForm]
        rw [h0, map_zero, cinfWedge_zero_right, map_zero, smul_zero]
      · have hgt₁ : 2 * d₁ < a.val + p₁ := by omega
        have h0 : cinfWedge d₁ M₁ a.val p₁ ω₁ η₁ = 0 := cinfDifferentialForm_eq_zero_of_gt hgt₁ _
        dsimp only [rhsForm]
        rw [h0, map_zero, cinfWedge_zero_left, map_zero, smul_zero]
    rw [hzero, map_zero]

/-- **INJECTIVITY OF THE RATIONAL KÜNNETH MAP (`smoothProjective_kunnethMap_injective`)**:
proved directly from `smoothProjective_traceTop_externalProd_pairing` and Poincaré duality
nondegeneracy on `X` and `Y`! -/
theorem smoothProjective_kunnethMap_injective {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) :
    Function.Injective (smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext a₀
  by_cases ha₀ : a₀.val ≤ 2 * d₁
  · by_cases hb₀ : k - a₀.val ≤ 2 * d₂
    · let V₁ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val
      let V₂ := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val)
      have hfd₁ : FiniteDimensional ℚ V₁ :=
        (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
          a₀.val).finiteDimensional
      have hfd₂ : FiniteDimensional ℚ V₂ :=
        (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
          (k - a₀.val)).finiteDimensional
      have hfd₁' : FiniteDimensional ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁ - a₀.val)) :=
        (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
          (2 * d₁ - a₀.val)).finiteDimensional
      have hfd₂' : FiniteDimensional ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * d₂ - (k - a₀.val))) :=
        (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
          (2 * d₂ - (k - a₀.val))).finiteDimensional
      -- Poincaré pairing `H^{2d₁ - a₀}(X) →ₗ[ℚ] Module.Dual ℚ H^{a₀}(X)` is surjective!
      have hP₁_surj : Function.Surjective
          (smoothProjective_rationalPoincarePairing (d := d₁) (toSpecC := toSpecX)
            (k := 2 * d₁ - a₀.val) (by omega)) := by
        have hinj := smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁)
          (toSpecC := toSpecX) (k := 2 * d₁ - a₀.val) (by omega)
        have hsub : 2 * d₁ - (2 * d₁ - a₀.val) = a₀.val := by omega
        have hfd_sub : FiniteDimensional ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
              (2 * d₁ - (2 * d₁ - a₀.val))) :=
          (smoothProjective_canonicalPureHodgeStructure (d := d₁)
            (toSpecC := toSpecX) _).finiteDimensional
        have hfin : Module.finrank ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁ - a₀.val)) =
            Module.finrank ℚ (Module.Dual ℚ
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
                (2 * d₁ - (2 * d₁ - a₀.val)))) := by
          rw [Subspace.dual_finrank_eq (V := RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecX)) (2 * d₁ - (2 * d₁ - a₀.val))), hsub]
          exact (smoothProjective_betti_symmetry (d := d₁) (toSpecC := toSpecX) ha₀).symm
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
      have hP₂_surj : Function.Surjective
          (smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY)
            (k := 2 * d₂ - (k - a₀.val)) (by omega)) := by
        have hinj := smoothProjective_rationalPoincarePairing_nondegenerate (d := d₂)
          (toSpecC := toSpecY) (k := 2 * d₂ - (k - a₀.val)) (by omega)
        have hsub : 2 * d₂ - (2 * d₂ - (k - a₀.val)) = k - a₀.val := by omega
        have hfd_sub : FiniteDimensional ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
              (2 * d₂ - (2 * d₂ - (k - a₀.val)))) :=
          (smoothProjective_canonicalPureHodgeStructure (d := d₂)
            (toSpecC := toSpecY) _).finiteDimensional
        have hfin : Module.finrank ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
              (2 * d₂ - (k - a₀.val))) =
            Module.finrank ℚ (Module.Dual ℚ
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
                (2 * d₂ - (2 * d₂ - (k - a₀.val))))) := by
          rw [Subspace.dual_finrank_eq (V := RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - (2 * d₂ - (k - a₀.val)))), hsub]
          exact (smoothProjective_betti_symmetry (d := d₂) (toSpecC := toSpecY) hb₀).symm
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
      -- Define the explicit bilinear map `(α, β) ↦ Tr_X(α ⌣ u) * Tr_Y(β ⌣ v)`:
      have hpair_zero : ∀ (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
            (2 * d₁ - a₀.val))
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * d₂ - (k - a₀.val))),
          let φu : V₁ →ₗ[ℚ] ℚ :=
            (smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)).comp
              ((cohomCast (by omega : a₀.val + (2 * d₁ - a₀.val) = 2 * d₁)).comp
                ((rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                  a₀.val (2 * d₁ - a₀.val)).flip u))
          let ψv : V₂ →ₗ[ℚ] ℚ :=
            (smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)).comp
              ((cohomCast (by omega : (k - a₀.val) + (2 * d₂ - (k - a₀.val)) = 2 * d₂)).comp
                ((rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                  (k - a₀.val) (2 * d₂ - (k - a₀.val))).flip v))
          ((LinearMap.mul' ℚ ℚ).comp (TensorProduct.map φu ψv)) (x a₀) = 0 := by
        intro u v φu ψv
        let pairZ : RationalSingularCohomology
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k →ₗ[ℚ] ℚ :=
          (smoothProjective_canonicalTraceTop (d := d₁ + d₂)
              (toSpecC := fiberProdToSpecC toSpecX toSpecY)).comp
            ((cohomCast (by omega : k + ((2 * d₁ - a₀.val) + (2 * d₂ - (k - a₀.val))) =
                2 * (d₁ + d₂))).comp
              ((rationalSingularCupProduct
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
                k ((2 * d₁ - a₀.val) + (2 * d₂ - (k - a₀.val)))).flip
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY)
                  (2 * d₁ - a₀.val) (2 * d₂ - (k - a₀.val)) u v)))
        have h0 : pairZ (smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) k x) = 0 := by
          rw [hx, map_zero]
        rw [smoothProjective_kunnethMap_apply, map_sum] at h0
        have hterm : ∀ a : Fin (k + 1),
            pairZ (cohomCast (by omega : a.val + (k - a.val) = k)
              (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)) (x a))) =
            if h : a = a₀ then
              ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₁ - a₀.val))) *
                ((LinearMap.mul' ℚ ℚ).comp (TensorProduct.map φu ψv)) (x a₀)
            else 0 := fun a ↦ by
          by_cases ha : a = a₀
          · subst ha
            simp only [↓reduceDIte]
            induction x a using TensorProduct.inductionOn with
            | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, map_add, map_add, ht₁, ht₂, mul_add]
            | tmul α β =>
              simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
                LinearMap.mul'_apply]
              have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a a ha₀ hb₀ α β u v
              simp only [↓reduceDIte] at htr
              dsimp only [pairZ]
              simp only [LinearMap.comp_apply, LinearMap.flip_apply]
              rw [htr, mul_assoc]; rfl
          · simp only [ha, ↓reduceDIte]
            induction x a using TensorProduct.inductionOn with
            | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, map_add, ht₁, ht₂, add_zero]
            | tmul α β =>
              simp only [TensorProduct.lift.tmul]
              have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a a₀ ha₀ hb₀ α β u v
              simp only [ha, ↓reduceDIte] at htr
              exact htr
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_dite_eq'] at h0
        simp only [Finset.mem_univ, ↓reduceIte] at h0
        have hsign : ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₁ - a₀.val))) ≠ 0 :=
          pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h0).resolve_left hsign
      -- `φ_u` ranges over all `Module.Dual ℚ V₁` (up to sign), `ψ_v` over all `Dual ℚ V₂`:
      -- Wait: `smoothProjective_rationalPoincarePairing` puts `u` on the LEFT (`Tr_X(u ⌣ α)`),
      -- `φ_u` puts `α` on the left (`Tr_X(α ⌣ u)`), and `Tr_X(α ⌣ u) = ± Tr_X(u ⌣ α)`!
      have hcomm_tr : ∀ {Z : Scheme.{u}} {d r : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
          [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ] (hr : r ≤ 2 * d)
          (p : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) r)
          (q : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * d - r)),
          smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecZ)
            (cohomCast (by omega : r + (2 * d - r) = 2 * d)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) r (2 * d - r) p q)) =
          ((-1 : ℚ) ^ (r * (2 * d - r))) *
            smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecZ)
              (cohomCast (by omega : (2 * d - r) + r = 2 * d)
                (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ))
                  (2 * d - r) r q p)) := by
        intro Z d r toSpecZ _ _ hr p q
        let _ := smoothProjectiveChartedSpace d toSpecZ
        let _ := smoothProjectiveIsManifold d toSpecZ
        let MZ' := ComplexPoints toSpecZ
        apply Rat.cast_injective (α := ℂ)
        rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          smoothProjective_canonicalTraceTop_cast, smoothProjective_canonicalTraceTop_cast]
        obtain ⟨⟨γ₁, hγ₁⟩, hγ₁_eq⟩ := Submodule.Quotient.mk_surjective _
          ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) r).symm
            (complexificationMap _ p))
        obtain ⟨⟨γ₂, hγ₂⟩, hγ₂_eq⟩ := Submodule.Quotient.mk_surjective _
          ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) (2 * d - r)).symm
            (complexificationMap _ q))
        have hp_iso : complexificationMap _ p =
            smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) r
              (cinfDeRhamClass γ₁ hγ₁) := by
          simpa [cinfDeRhamClass] using
            (congrArg (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) r) hγ₁_eq).symm
        have hq_iso : complexificationMap _ q =
            smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) (2 * d - r)
              (cinfDeRhamClass γ₂ hγ₂) := by
          simpa [cinfDeRhamClass] using
            (congrArg (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) (2 * d - r))
              hγ₂_eq).symm
        have htr_form : ∀ {m₁ m₂ : ℕ} (hm : m₁ + m₂ = 2 * d)
            (x₁ : RationalSingularCohomology (TopCat.of MZ') m₁)
            (x₂ : RationalSingularCohomology (TopCat.of MZ') m₂)
            (ξ₁ : CInfDifferentialForm d MZ' m₁) (hξ₁ : cinfExtDeriv d MZ' m₁ ξ₁ = 0)
            (ξ₂ : CInfDifferentialForm d MZ' m₂) (hξ₂ : cinfExtDeriv d MZ' m₂ ξ₂ = 0),
            complexificationMap _ x₁ = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₁
                (cinfDeRhamClass ξ₁ hξ₁) →
            complexificationMap _ x₂ = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) m₂
                (cinfDeRhamClass ξ₂ hξ₂) →
            smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecZ)
                (complexificationMap _ (cohomCast hm
                  (rationalSingularCupProduct (TopCat.of MZ') m₁ m₂ x₁ x₂))) =
              manifoldIntegral d MZ' (cinfFormCastDeg hm (cinfWedge d MZ' m₁ m₂ ξ₁ ξ₂)) := by
          intro m₁ m₂ hm x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂ hx₁ hx₂
          have hclw : cinfExtDeriv d MZ' (m₁ + m₂) (cinfWedge d MZ' m₁ m₂ ξ₁ ξ₂) = 0 := by
            rw [cinfExtDeriv_wedge, hξ₁, hξ₂, cinfWedge_zero_left, cinfWedge_zero_right, map_zero,
              smul_zero, add_zero]
          have hw := smoothProjective_deRhamIso_wedge_eq_cup (d := d) (toSpecC := toSpecZ)
            (cinfDeRhamClass ξ₁ hξ₁) (cinfDeRhamClass ξ₂ hξ₂)
          rw [← hx₁, ← hx₂] at hw
          have hcc : complexSingularCupProduct (TopCat.of MZ') m₁ m₂
              (complexificationMap _ x₁) (complexificationMap _ x₂) =
              complexificationMap _ (rationalSingularCupProduct (TopCat.of MZ') m₁ m₂ x₁ x₂) := by
            change ((1 : ℂ) * (1 : ℂ)) ⊗ₜ[ℚ] _ = (1 : ℂ) ⊗ₜ[ℚ] _; rw [mul_one]
          rw [hcc] at hw
          have haux : ∀ {n : ℕ} (hn : m₁ + m₂ = n)
              (y : RationalSingularCohomology (TopCat.of MZ') (m₁ + m₂))
              (ζ : CInfDifferentialForm d MZ' (m₁ + m₂)) (hζ : cinfExtDeriv d MZ' (m₁ + m₂) ζ = 0),
              complexificationMap _ y = smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ)
                  (m₁ + m₂) (cinfDeRhamClass ζ hζ) →
              complexificationMap _ (cohomCast hn y) =
                smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) n
                  (cinfDeRhamClass (cinfFormCastDeg hn ζ) (by subst hn; exact hζ)) := by
            rintro _ rfl y ζ hζ hy; exact hy
          rw [haux hm _ _ hclw hw.symm]
          dsimp only [smoothProjective_canonicalTraceTopC]
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
          exact cinfDeRhamTraceTop_cinfDeRhamClass _ _
        rw [htr_form (by omega) p q γ₁ hγ₁ γ₂ hγ₂ hp_iso hq_iso,
          htr_form (by omega) q p γ₂ hγ₂ γ₁ hγ₁ hq_iso hp_iso]
        have hform : cinfFormCastDeg (by omega : r + (2 * d - r) = 2 * d)
            (cinfWedge d MZ' r (2 * d - r) γ₁ γ₂) =
            ((-1 : ℂ) ^ (r * (2 * d - r))) •
              cinfFormCastDeg (by omega : (2 * d - r) + r = 2 * d)
                (cinfWedge d MZ' (2 * d - r) r γ₂ γ₁) := by
          apply CInfDifferentialForm.ext; intro e he w
          have hcast_in : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (ζ : CInfDifferentialForm d MZ' m₁),
              (cinfFormCastDeg hm ζ).inChart e he w = altDomCast hm (ζ.inChart e he w) := by
            rintro _ _ rfl ζ; ext v; rfl
          rw [CInfDifferentialForm.inChart_smul, hcast_in, hcast_in]
          have hcomm := altWedge_comm (γ₂.inChart e he w) (γ₁.inChart e he w)
          rw [Nat.mul_comm (2 * d - r) r] at hcomm
          have hcomp : ∀ {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
              (x : (Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ),
              altDomCast h₂ (altDomCast h₁ x) = altDomCast (h₁.trans h₂) x := by
            rintro _ _ _ rfl rfl x; rfl
          have hsmul : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (c : ℂ)
              (x : (Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ),
              altDomCast hm (c • x) = c • altDomCast hm x := by
            rintro _ _ rfl c x; rfl
          calc
            altDomCast (by omega : r + (2 * d - r) = 2 * d)
                (altWedge (γ₁.inChart e he w) (γ₂.inChart e he w))
              = altDomCast (by omega : (2 * d - r) + r = 2 * d)
                  (altDomCast (Nat.add_comm r (2 * d - r))
                    (altWedge (γ₁.inChart e he w) (γ₂.inChart e he w))) := by rw [hcomp]
            _ = altDomCast (by omega : (2 * d - r) + r = 2 * d)
                  (((-1 : ℂ) ^ (r * (2 * d - r))) •
                    altWedge (γ₂.inChart e he w) (γ₁.inChart e he w)) := by rw [hcomm]
            _ = _ := hsmul _ _ _
        rw [hform, map_smul, smul_eq_mul]
      -- Expand `x a₀` in `ℚ`-bases of `V₁` and `V₂` and test with dual basis elements!
      let b₁ := Module.finBasis ℚ V₁
      let b₂ := Module.finBasis ℚ V₂
      let b₁₂ := b₁.tensorProduct b₂
      apply b₁₂.repr.injective
      ext ⟨i, j⟩
      rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]
      let f₁ : Module.Dual ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
            (2 * d₁ - (2 * d₁ - a₀.val))) :=
        (b₁.dualBasis i).comp (cohomCast (by omega : 2 * d₁ - (2 * d₁ - a₀.val) = a₀.val))
      let f₂ : Module.Dual ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * d₂ - (2 * d₂ - (k - a₀.val)))) :=
        (b₂.dualBasis j).comp
          (cohomCast (by omega : 2 * d₂ - (2 * d₂ - (k - a₀.val)) = k - a₀.val))
      obtain ⟨u, hu⟩ := hP₁_surj f₁
      obtain ⟨v, hv⟩ := hP₂_surj f₂
      let φu : V₁ →ₗ[ℚ] ℚ :=
        (smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)).comp
          ((cohomCast (by omega : a₀.val + (2 * d₁ - a₀.val) = 2 * d₁)).comp
            ((rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
              a₀.val (2 * d₁ - a₀.val)).flip u))
      let ψv : V₂ →ₗ[ℚ] ℚ :=
        (smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)).comp
          ((cohomCast (by omega : (k - a₀.val) + (2 * d₂ - (k - a₀.val)) = 2 * d₂)).comp
            ((rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
              (k - a₀.val) (2 * d₂ - (k - a₀.val))).flip v))
      let Lpair : (V₁ ⊗[ℚ] V₂) →ₗ[ℚ] ℚ := (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map φu ψv)
      have hp0 : Lpair (x a₀) = 0 := hpair_zero u v
      -- Express `x a₀ = ∑ p, b₁₂.repr (x a₀) p • (b₁ p.1 ⊗ₜ b₂ p.2)` and evaluate `hp0`:
      have hdecomp : x a₀ = ∑ p : Fin (Module.finrank ℚ V₁) × Fin (Module.finrank ℚ V₂),
          (b₁₂.repr (x a₀) p) • (b₁ p.1 ⊗ₜ[ℚ] b₂ p.2) := by
        conv_lhs => rw [← b₁₂.sum_repr (x a₀)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Module.Basis.tensorProduct_apply]
      rw [hdecomp, map_sum] at hp0
      have hval₁ : ∀ i' : Fin (Module.finrank ℚ V₁),
          smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
            (cohomCast (by omega : a₀.val + (2 * d₁ - a₀.val) = 2 * d₁)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                a₀.val (2 * d₁ - a₀.val) (b₁ i') u)) =
          ((-1 : ℚ) ^ (a₀.val * (2 * d₁ - a₀.val))) * (if i' = i then 1 else 0) := fun i' ↦ by
        rw [hcomm_tr ha₀ (b₁ i') u]
        congr 1
        have h1 := LinearMap.congr_fun hu
          (cohomCast (by omega : a₀.val = 2 * d₁ - (2 * d₁ - a₀.val)) (b₁ i'))
        have hcast_id : cohomCast (by omega : 2 * d₁ - (2 * d₁ - a₀.val) = a₀.val)
            (cohomCast (by omega : a₀.val = 2 * d₁ - (2 * d₁ - a₀.val)) (b₁ i')) = b₁ i' := by
          have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁),
              cohomCast hm.symm (cohomCast hm y) = y := by rintro _ _ rfl y; rfl
          exact haux (by omega) (b₁ i')
        have hf1 : f₁ (cohomCast (by omega : a₀.val = 2 * d₁ - (2 * d₁ - a₀.val)) (b₁ i')) =
            if i' = i then 1 else 0 := by
          dsimp only [f₁]
          rw [LinearMap.comp_apply, hcast_id, Module.Basis.dualBasis_apply_self]
        rw [hf1] at h1
        have haux : ∀ {m : ℕ} (hm : a₀.val = m)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val),
            cohomCast (by omega : (2 * d₁ - a₀.val) + a₀.val = 2 * d₁)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * d₁ - a₀.val) a₀.val u y) =
            cohomCast (by omega : (2 * d₁ - a₀.val) + m = 2 * d₁)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * d₁ - a₀.val) m u (cohomCast hm y)) := by
          rintro _ rfl y; rfl
        rw [haux (by omega : a₀.val = 2 * d₁ - (2 * d₁ - a₀.val)) (b₁ i')]
        exact h1
      have hval₂ : ∀ j' : Fin (Module.finrank ℚ V₂),
          smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega : (k - a₀.val) + (2 * d₂ - (k - a₀.val)) = 2 * d₂)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                (k - a₀.val) (2 * d₂ - (k - a₀.val)) (b₂ j') v)) =
          ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₂ - (k - a₀.val)))) * (if j' = j then 1 else 0) :=
        fun j' ↦ by
        rw [hcomm_tr hb₀ (b₂ j') v]
        congr 1
        have h2 := LinearMap.congr_fun hv
          (cohomCast (by omega : k - a₀.val = 2 * d₂ - (2 * d₂ - (k - a₀.val))) (b₂ j'))
        have hcast_id : cohomCast (by omega : 2 * d₂ - (2 * d₂ - (k - a₀.val)) = k - a₀.val)
            (cohomCast (by omega : k - a₀.val = 2 * d₂ - (2 * d₂ - (k - a₀.val))) (b₂ j')) =
            b₂ j' := by
          have haux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m₁),
              cohomCast hm.symm (cohomCast hm y) = y := by rintro _ _ rfl y; rfl
          exact haux (by omega) (b₂ j')
        have hf2 : f₂ (cohomCast (by omega : k - a₀.val = 2 * d₂ - (2 * d₂ - (k - a₀.val)))
            (b₂ j')) = if j' = j then 1 else 0 := by
          dsimp only [f₂]
          rw [LinearMap.comp_apply, hcast_id, Module.Basis.dualBasis_apply_self]
        rw [hf2] at h2
        have haux : ∀ {m : ℕ} (hm : k - a₀.val = m)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val)),
            cohomCast (by omega : (2 * d₂ - (k - a₀.val)) + (k - a₀.val) = 2 * d₂)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                (2 * d₂ - (k - a₀.val)) (k - a₀.val) v y) =
            cohomCast (by omega : (2 * d₂ - (k - a₀.val)) + m = 2 * d₂)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                (2 * d₂ - (k - a₀.val)) m v (cohomCast hm y)) := by
          rintro _ rfl y; rfl
        rw [haux (by omega : k - a₀.val = 2 * d₂ - (2 * d₂ - (k - a₀.val))) (b₂ j')]
        exact h2
      have hsum_single : (∑ p : Fin (Module.finrank ℚ V₁) × Fin (Module.finrank ℚ V₂),
          Lpair ((b₁₂.repr (x a₀) p) • (b₁ p.1 ⊗ₜ[ℚ] b₂ p.2))) =
          b₁₂.repr (x a₀) (i, j) *
            (((-1 : ℚ) ^ (a₀.val * (2 * d₁ - a₀.val))) *
             ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₂ - (k - a₀.val))))) := by
        rw [Finset.sum_eq_single (i, j)]
        · dsimp only [Lpair, φu, ψv]
          simp only [map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.flip_apply, smul_eq_mul]
          rw [hval₁ i, hval₂ j]
          simp only [↓reduceIte, mul_one]
        · intro p _ hp
          dsimp only [Lpair, φu, ψv]
          simp only [map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.flip_apply, smul_eq_mul]
          rw [hval₁ p.1, hval₂ p.2]
          by_cases h1 : p.1 = i
          · have h2 : p.2 ≠ j := fun h2 ↦ hp (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_single] at hp0
      have hsign_ne : ((-1 : ℚ) ^ (a₀.val * (2 * d₁ - a₀.val))) *
          ((-1 : ℚ) ^ ((k - a₀.val) * (2 * d₂ - (k - a₀.val)))) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
      exact (mul_eq_zero.mp hp0).resolve_right hsign_ne
    · have hsubY : Subsingleton (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val)) :=
        smoothProjective_cohomology_subsingleton_of_gt (d := d₂) (toSpecC := toSpecY) (by omega)
      have hsubT : Subsingleton
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val)) :=
        ⟨fun t₁ t₂ ↦ by
          have hz : ∀ t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val ⊗[ℚ]
              RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val),
              t = 0 := fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | add u v hu hv => rw [hu, hv, add_zero]
            | tmul u v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
          rw [hz t₁, hz t₂]⟩
      exact Subsingleton.elim _ _
  · have hsubX : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecX)) a₀.val) :=
      smoothProjective_cohomology_subsingleton_of_gt (d := d₁) (toSpecC := toSpecX) (by omega)
    have hsubT : Subsingleton
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val)) :=
      ⟨fun t₁ t₂ ↦ by
        have hz : ∀ t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₀.val ⊗[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a₀.val),
            t = 0 := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | add u v hu hv => rw [hu, hv, add_zero]
          | tmul u v => rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]
        rw [hz t₁, hz t₂]⟩
    exact Subsingleton.elim _ _

/-- **UNIVERSAL SMOOTH PROJECTIVE RATIONAL KÜNNETH BIJECTION**:
For **EVERY** pair of smooth complex projective varieties `X^{d₁}, Y^{d₂}` over `Spec ℂ` and
**EVERY** degree `k : ℕ`, `smoothProjective_kunnethMap k` is **BIJECTIVE**! -/
theorem smoothProjective_kunneth_bijective {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) :
    Function.Bijective (smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k) := by
  have hfdX : ∀ a : Fin (k + 1), FiniteDimensional ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val) := fun a ↦
    (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
      a.val).finiteDimensional
  have hfdY : ∀ a : Fin (k + 1), FiniteDimensional ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := fun a ↦
    (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
      (k - a.val)).finiteDimensional
  have hfdXY : FiniteDimensional ℚ
      (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k) :=
    (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY) k).finiteDimensional
  have hfin : Module.finrank ℚ
      ((a : Fin (k + 1)) →
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) =
      Module.finrank ℚ (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k) := by
    rw [Module.finrank_pi_fintype, smoothProjective_prod_finrank_eq (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) k]
    refine Finset.sum_congr rfl fun a _ ↦ Module.finrank_tensorProduct
  have hinj := smoothProjective_kunnethMap_injective (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **UNIVERSAL SMOOTH PROJECTIVE RATIONAL KÜNNETH ISOMORPHISM (`smoothProjective_kunneth_equiv`)**:
`((a : Fin (k + 1)) → H^a(X, ℚ) ⊗_ℚ H^{k - a}(Y, ℚ)) ≃ₗ[ℚ] H^k(X × Y, ℚ)`. -/
def smoothProjective_kunneth_equiv {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) :
    ((a : Fin (k + 1)) →
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a.val ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) ≃ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k :=
  LinearEquiv.ofBijective _ (smoothProjective_kunneth_bijective (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k)

/-- **Complexified External Product** on `Complexification H^a(X)` and `Complexification H^b(Y)`. -/
def smoothProjective_complexExternalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (a b : ℕ) :
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a) →ₗ[ℂ]
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b) →ₗ[ℂ]
    Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (a + b)) :=
  ((complexSingularCupProduct
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) a b).comp
    (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a))).flip.comp
    (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b)) |>.flip

/-- **HODGE BIDEGREE COMPATIBILITY OF KÜNNETH (`smoothProjective_kunneth_hodgePiece_eq`)**:
For **EVERY** smooth complex projective `X^{d₁}, Y^{d₂}`, **EVERY** `k : ℕ`, and **EVERY** `r : ℤ`:
`H^{r, k - r}(X × Y) = ⨆_{a : Fin (k + 1), r₁ : ℤ} (H^{r₁, a - r₁}(X) ⊠ H^{r - r₁, …}(Y))`! -/
theorem smoothProjective_kunneth_hodgePiece_eq {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] (k : ℕ) (r : ℤ) :
    let HXY := smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY) k
    let HX (a : ℕ) := smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX) a
    let HY (b : ℕ) := smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY) b
    HXY.hodgePiece r =
      ⨆ (a : Fin (k + 1)) (r₁ : ℤ),
        Submodule.span ℂ
          {z | ∃ x ∈ (HX a.val).hodgePiece r₁, ∃ y ∈ (HY (k - a.val)).hodgePiece (r - r₁),
            z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))
              (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) x y)} := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  intro HXY HX HY
  let extCast (a : Fin (k + 1)) :
      Complexification (HX a.val).carrier →ₗ[ℂ]
      Complexification (HY (k - a.val)).carrier →ₗ[ℂ]
      Complexification HXY.carrier :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (k - a.val) = k))
              (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) x y)
          map_add' := fun y₁ y₂ ↦ by
            let f := smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) x
            let y₁' : Complexification (RationalSingularCohomology
                (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := y₁
            let y₂' : Complexification (RationalSingularCohomology
                (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := y₂
            change LinearMap.baseChange ℂ (cohomCast _) (f (y₁' + y₂')) =
              LinearMap.baseChange ℂ (cohomCast _) (f y₁') +
              LinearMap.baseChange ℂ (cohomCast _) (f y₂')
            rw [f.map_add, map_add]; rfl
          map_smul' := fun c y ↦ by
            let f := smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) x
            let y' : Complexification (RationalSingularCohomology
                (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := y
            change LinearMap.baseChange ℂ (cohomCast _) (f (c • y')) =
              c • LinearMap.baseChange ℂ (cohomCast _) (f y')
            rw [f.map_smul, map_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        let g := smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)
        let x₁' : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecX)) a.val) := x₁
        let x₂' : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecX)) a.val) := x₂
        let y' : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := y
        change LinearMap.baseChange ℂ (cohomCast _) (g (x₁' + x₂') y') =
          LinearMap.baseChange ℂ (cohomCast _) (g x₁' y') +
          LinearMap.baseChange ℂ (cohomCast _) (g x₂' y')
        rw [g.map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        let g := smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)
        let x' : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecX)) a.val) := x
        let y' : Complexification (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecY)) (k - a.val)) := y
        change LinearMap.baseChange ℂ (cohomCast _) (g (c • x') y') =
          c • LinearMap.baseChange ℂ (cohomCast _) (g x' y')
        rw [g.map_smul, LinearMap.smul_apply, map_smul] }
  let L : ℤ → Submodule ℂ (Complexification HXY.carrier) := fun s ↦
    ⨆ (a : Fin (k + 1)) (r₁ : ℤ),
      Submodule.span ℂ
        {z | ∃ x ∈ (HX a.val).hodgePiece r₁, ∃ y ∈ (HY (k - a.val)).hodgePiece (s - r₁),
          z = extCast a x y}
  have hvanish_neg : ∀ {Z : Scheme.{u}} {d m : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ] {p : ℤ} (hp : p < 0),
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecZ) m).hodgePiece p =
        ⊥ := by
    intro Z d m toSpecZ _ _ p hp
    change canonicalHodgePieceOfCInfHarmonics _ m _ _ _ p = ⊥
    dsimp only [canonicalHodgePieceOfCInfHarmonics]
    have hnot : ¬ (0 ≤ p) := not_le.mpr hp
    simp only [hnot, ↓reduceIte]
  have hvanish_gt : ∀ {Z : Scheme.{u}} {d m : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      {p : ℤ} (hp : (m : ℤ) < p),
      (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecZ) m).hodgePiece p =
        ⊥ := by
    intro Z d m toSpecZ _ _ p hp
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    let H := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecZ) m
    have hconj : complexificationConj H.carrier v ∈ H.hodgePiece ((m : ℤ) - p) :=
      H.hodgeSymmetry p v hv
    have hbot : H.hodgePiece ((m : ℤ) - p) = ⊥ := hvanish_neg (by omega)
    rw [hbot, Submodule.mem_bot] at hconj
    have h2 := congrArg (complexificationConj H.carrier) hconj
    rwa [complexificationConj_involutive, map_zero] at h2
  -- Step 1: For EVERY `s : ℤ`, `L s ≤ HXY.hodgePiece s`:
  have hle : ∀ s : ℤ, L s ≤ HXY.hodgePiece s := fun s ↦ by
    refine iSup_le fun a ↦ iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    let r₂ := s - r₁
    by_cases hr₁ : 0 ≤ r₁ ∧ r₁.toNat ≤ a.val
    · by_cases hr₂ : 0 ≤ r₂ ∧ r₂.toNat ≤ k - a.val
      · have hpx : LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a.val) x ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
              (toSpecC := fiberProdToSpecC toSpecX toSpecY) a.val).hodgePiece r₁ :=
          smoothProjective_pullback_mem_hodgePiece (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a.val r₁ x hx
        have hpy : LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (k - a.val)) y ∈
            (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
              (toSpecC := fiberProdToSpecC toSpecX toSpecY) (k - a.val)).hodgePiece r₂ :=
          smoothProjective_pullback_mem_hodgePiece (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (k - a.val) r₂ y hy
        have hr₁_eq : ((r₁.toNat : ℕ) : ℤ) = r₁ := Int.toNat_of_nonneg hr₁.1
        have hr₂_eq : ((r₂.toNat : ℕ) : ℤ) = r₂ := Int.toNat_of_nonneg hr₂.1
        rw [← hr₁_eq] at hpx; rw [← hr₂_eq] at hpy
        have hcup := canonicalHodgePiece_cup_mem
          (smoothProjective_kahlerMetric (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY))
          hr₁.2 hr₂.2
          (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) a.val)
          (smoothProjective_singularToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) a.val)
          (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) (k - a.val))
          (smoothProjective_singularToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) (k - a.val))
          (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) (a.val + (k - a.val)))
          (smoothProjective_singularToSmoothSingular_bijective (d := d₁ + d₂)
            (toSpecC := fiberProdToSpecC toSpecX toSpecY) (a.val + (k - a.val)))
          hpx hpy
        have hsum_r : ((r₁.toNat + r₂.toNat : ℕ) : ℤ) = s := by omega
        rw [hsum_r] at hcup
        have hcast_hodge : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
            (w : Complexification (RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) m₁)),
            w ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
                (toSpecC := fiberProdToSpecC toSpecX toSpecY) m₁).hodgePiece s →
            LinearMap.baseChange ℂ (cohomCast hm) w ∈
              (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
                (toSpecC := fiberProdToSpecC toSpecX toSpecY) m₂).hodgePiece s := by
          rintro m₁ _ rfl w hw
          simpa [cohomCast] using hw
        exact hcast_hodge (by omega : a.val + (k - a.val) = k) _ hcup
      · have hy0 : y = 0 := by
          by_cases hneg : r₂ < 0
          · have hbot := hvanish_neg (d := d₂) (m := k - a.val) (toSpecZ := toSpecY) hneg
            rw [hbot, Submodule.mem_bot] at hy; exact hy
          · have hgt : ((k - a.val : ℕ) : ℤ) < r₂ := by omega
            have hbot := hvanish_gt (d := d₂) (m := k - a.val) (toSpecZ := toSpecY) hgt
            rw [hbot, Submodule.mem_bot] at hy; exact hy
        rw [hy0, map_zero]; exact Submodule.zero_mem _
    · have hx0 : x = 0 := by
        by_cases hneg : r₁ < 0
        · have hbot := hvanish_neg (d := d₁) (m := a.val) (toSpecZ := toSpecX) hneg
          rw [hbot, Submodule.mem_bot] at hx; exact hx
        · have hgt : (a.val : ℤ) < r₁ := by omega
          have hbot := hvanish_gt (d := d₁) (m := a.val) (toSpecZ := toSpecX) hgt
          rw [hbot, Submodule.mem_bot] at hx; exact hx
      rw [hx0, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  -- Step 2: `⨆ s : ℤ, L s = ⊤` by surjectivity of `smoothProjective_kunneth_bijective`!
  have hsup_L : (⨆ s : ℤ, L s) = ⊤ := by
    rw [eq_top_iff]
    intro z hz_top
    clear hz_top
    have hsurjC : Function.Surjective
        (LinearMap.baseChange ℂ (smoothProjective_kunnethMap (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) k)) :=
      LinearMap.lTensor_surjective ℂ
        (smoothProjective_kunneth_bijective (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) k).2
    obtain ⟨w, rfl⟩ := hsurjC z
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | tmul c u =>
      rw [LinearMap.baseChange_tmul, smoothProjective_kunnethMap_apply]
      have htm_sum : c ⊗ₜ[ℚ] (∑ a : Fin (k + 1),
          cohomCast (by omega : a.val + (k - a.val) = k)
            (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)) (u a))) =
          ∑ a : Fin (k + 1), c ⊗ₜ[ℚ]
            (cohomCast (by omega : a.val + (k - a.val) = k)
              (TensorProduct.lift (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val)) (u a))) := by
        rw [TensorProduct.tmul_sum]
      rw [htm_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      induction u a using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, TensorProduct.tmul_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul α β =>
        rw [TensorProduct.lift.tmul]
        have heq_ext : (c ⊗ₜ[ℚ] (cohomCast (by omega : a.val + (k - a.val) = k)
            (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) α β)) :
              Complexification HXY.carrier) =
            extCast a (c ⊗ₜ[ℚ] α) ((1 : ℂ) ⊗ₜ[ℚ] β) := by
          dsimp only [extCast, smoothProjective_complexExternalProd, smoothProjective_externalProd]
          simp only [LinearMap.flip_apply, LinearMap.comp_apply]
          change c ⊗ₜ[ℚ] _ = LinearMap.baseChange ℂ (cohomCast _) ((c * 1) ⊗ₜ[ℚ] _)
          rw [LinearMap.baseChange_tmul, mul_one]
        change (c ⊗ₜ[ℚ] (cohomCast (by omega : a.val + (k - a.val) = k)
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k - a.val) α β)) :
            Complexification HXY.carrier) ∈ ⨆ s : ℤ, L s
        rw [heq_ext]
        have hx_mem : (c ⊗ₜ[ℚ] α : Complexification (HX a.val).carrier) ∈
            ⨆ r₁ : ℤ, (HX a.val).hodgePiece r₁ := by
          rw [(HX a.val).isInternal.submodule_iSup_eq_top]; trivial
        have hy_mem : ((1 : ℂ) ⊗ₜ[ℚ] β : Complexification (HY (k - a.val)).carrier) ∈
            ⨆ r₂ : ℤ, (HY (k - a.val)).hodgePiece r₂ := by
          rw [(HY (k - a.val)).isInternal.submodule_iSup_eq_top]; trivial
        refine Submodule.iSup_induction (motive := fun x ↦
          extCast a x ((1 : ℂ) ⊗ₜ[ℚ] β) ∈ ⨆ s : ℤ, L s) _ hx_mem ?_ ?_ ?_
        · intro r₁ x hx₁
          refine Submodule.iSup_induction (motive := fun y ↦
            extCast a x y ∈ ⨆ s : ℤ, L s) _ hy_mem ?_ ?_ ?_
          · intro r₂ y hy₂
            refine Submodule.mem_iSup_of_mem (r₁ + r₂) ?_
            refine Submodule.mem_iSup_of_mem a ?_
            refine Submodule.mem_iSup_of_mem r₁ ?_
            refine Submodule.subset_span ⟨x, hx₁, y, ?_, rfl⟩
            simpa only [add_sub_cancel_left] using hy₂
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro y₁ y₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
        · intro x₁ x₂ h₁ h₂
          rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
  -- Step 3: Direct-sum squeeze via `HXY.isInternal.1` (injectivity of `DirectSum.coeLinearMap`)!
  refine le_antisymm ?_ (hle r)
  intro z hz
  have hz_top : z ∈ ⨆ s : ℤ, L s := by rw [hsup_L]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hz_top
  obtain ⟨f, hfL, hfz⟩ := hz_top
  have hfg : ∀ s, f s ∈ HXY.hodgePiece s := fun s ↦ hle s (hfL s)
  let df : DirectSum ℤ (fun s ↦ HXY.hodgePiece s) :=
    ∑ s ∈ f.support, DirectSum.of (fun s ↦ HXY.hodgePiece s) s ⟨f s, hfg s⟩
  let dz : DirectSum ℤ (fun s ↦ HXY.hodgePiece s) :=
    DirectSum.of (fun s ↦ HXY.hodgePiece s) r ⟨z, hz⟩
  have hcoe_eq : DirectSum.coeLinearMap HXY.hodgePiece df =
      DirectSum.coeLinearMap HXY.hodgePiece dz := by
    dsimp only [df, dz]
    rw [map_sum, DirectSum.coeLinearMap_of]
    simp_rw [DirectSum.coeLinearMap_of]
    exact hfz
  have hdf_eq : df = dz := HXY.isInternal.1 hcoe_eq
  let compR := DirectSum.component ℂ ℤ (fun s ↦ HXY.hodgePiece s) r
  have hcomp_r : (compR df).val = (compR dz).val := congrArg (fun d ↦ (compR d).val) hdf_eq
  have hdz_r : (compR dz).val = z := by
    change (DirectSum.of (fun s ↦ HXY.hodgePiece s) r ⟨z, hz⟩ r).val = z
    rw [DirectSum.of_eq_same]
  have hdf_r : (compR df).val = f r := by
    dsimp only [compR, df]
    rw [map_sum, Submodule.coe_sum]
    by_cases hr_supp : r ∈ f.support
    · rw [Finset.sum_eq_single r]
      · change (DirectSum.of (fun s ↦ HXY.hodgePiece s) r ⟨f r, hfg r⟩ r).val = f r
        rw [DirectSum.of_eq_same]
      · intro s _ hsr
        change (DirectSum.of (fun s ↦ HXY.hodgePiece s) s ⟨f s, hfg s⟩ r).val = 0
        rw [DirectSum.of_eq_of_ne s r _ hsr.symm]; rfl
      · intro h; exact (h hr_supp).elim
    · have hfr0 : f r = 0 := Finsupp.notMem_support_iff.mp hr_supp
      rw [hfr0]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsr : s ≠ r := fun h ↦ hr_supp (h ▸ hs)
      change (DirectSum.of (fun s ↦ HXY.hodgePiece s) s ⟨f s, hfg s⟩ r).val = 0
      rw [DirectSum.of_eq_of_ne s r _ hsr.symm]; rfl
  rw [hdf_r, hdz_r] at hcomp_r
  rw [← hcomp_r]
  exact hfL r

end UniversalRationalKunneth

-- === SECTION 2A: Nullstellensatz Integrality and Z₁ ×_ℂ Z₂ Codimension / Smooth Locus Theory ===

section SubvarietyProductGeometry

/-- **NULLSTELLENSATZ TENSOR PRODUCT INTEGRAL DOMAIN THEOREM
(`tensorProduct_isDomain_of_finiteType_isAlgClosed`)**:
For any two finitely generated `K`-integral domains `A, B` over an algebraically closed field `K`,
the tensor product `A ⊗[K] B` is an integral domain (`IsDomain`)! -/
theorem tensorProduct_isDomain_of_finiteType_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K]
    {A B : Type u} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B] :
    IsDomain (A ⊗[K] B) := by
  classical
  let bA := Module.Basis.ofVectorSpace K A
  let bB := Module.Basis.ofVectorSpace K B
  let bAB := bA.tensorProduct bB
  let coeff (j : Module.Basis.ofVectorSpaceIndex K B) : (A ⊗[K] B) →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap.comp (LinearMap.lTensor A (bB.coord j))
  have hcoeff_tmul : ∀ j (a : A) (b : B), coeff j (a ⊗ₜ[K] b) = (bB.coord j b) • a := fun j a b ↦ by
    dsimp only [coeff]
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul]
  have hcoord_eq : ∀ i j (z : A ⊗[K] B), bA.coord i (coeff j z) = bAB.repr z (i, j) := by
    intro i j z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hcoeff_tmul, map_smul, smul_eq_mul,
        Module.Basis.tensorProduct_repr_tmul_apply bA bB a b i j, smul_eq_mul]
      rfl
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hne_exists_coeff : ∀ {z : A ⊗[K] B}, z ≠ 0 → ∃ j, coeff j z ≠ 0 := by
    intro z hz
    have hrep : bAB.repr z ≠ 0 := fun h0 ↦ hz (bAB.repr.injective (h0.trans (map_zero _).symm))
    have hex : ∃ p, bAB.repr z p ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrep (Finsupp.ext fun p ↦ hall p)
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    refine ⟨j, fun h0 ↦ hij ?_⟩
    rw [← hcoord_eq i j z, h0, map_zero]
  have hnt : Nontrivial (A ⊗[K] B) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have ha1 : (1 : A) ≠ 0 := one_ne_zero
    have hb1 : (1 : B) ≠ 0 := one_ne_zero
    obtain ⟨i, hi⟩ : ∃ i, bA.repr (1 : A) i ≠ 0 := by
      by_contra h; push Not at h
      exact ha1 (bA.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
    obtain ⟨j, hj⟩ : ∃ j, bB.repr (1 : B) j ≠ 0 := by
      by_contra h; push Not at h
      exact hb1 (bB.repr.injective (Finsupp.ext fun j ↦ by simpa using h j))
    have h1 : bAB.repr (1 ⊗ₜ[K] 1 : A ⊗[K] B) (i, j) = 0 := by
      change bAB.repr (1 : A ⊗[K] B) (i, j) = 0
      rw [h10, map_zero, Finsupp.zero_apply]
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h1
    exact mul_ne_zero hj hi h1
  have hnz : NoZeroDivisors (A ⊗[K] B) := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨j₁, hj₁⟩ := hne_exists_coeff hboth.1
    obtain ⟨j₂, hj₂⟩ := hne_exists_coeff hboth.2
    let a₁ := coeff j₁ x
    let a₂ := coeff j₂ y
    have ha12 : a₁ * a₂ ≠ 0 := mul_ne_zero hj₁ hj₂
    have _ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
    have hbot_jac : (⊥ : Ideal A).jacobson = ⊥ := by
      rw [← Ideal.radical_eq_jacobson, eq_bot_iff]
      intro r ⟨n, hn⟩
      rw [Ideal.mem_bot] at hn ⊢
      exact eq_zero_of_pow_eq_zero hn
    have hnot_jac : a₁ * a₂ ∉ (⊥ : Ideal A).jacobson := by
      rw [hbot_jac, Ideal.mem_bot]; exact ha12
    rw [Ideal.jacobson, Ideal.mem_sInf] at hnot_jac
    push Not at hnot_jac
    obtain ⟨𝔪, ⟨_, h𝔪_max⟩, ha12_not⟩ := hnot_jac
    have ha₁_not : a₁ ∉ 𝔪 := fun h ↦ ha12_not (𝔪.mul_mem_right a₂ h)
    have ha₂_not : a₂ ∉ 𝔪 := fun h ↦ ha12_not (𝔪.mul_mem_left a₁ h)
    have _ : 𝔪.IsMaximal := h𝔪_max
    let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have _ : Algebra.FiniteType K (A ⧸ 𝔪) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪) Ideal.Quotient.mk_surjective
    have _ : Module.Finite K (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ 𝔪)
    have _ : Algebra.IsIntegral K (A ⧸ 𝔪) := Algebra.IsIntegral.of_finite K (A ⧸ 𝔪)
    have hbij : Function.Bijective (algebraMap K (A ⧸ 𝔪)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let eK : K ≃ₐ[K] (A ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ 𝔪)) hbij
    let φ : A →ₐ[K] K := eK.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K 𝔪)
    have hφ₁ : φ a₁ ≠ 0 := fun h0 ↦ by
      have hmk : Ideal.Quotient.mk 𝔪 a₁ = 0 :=
        eK.symm.injective (h0.trans (map_zero _).symm)
      exact ha₁_not (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hφ₂ : φ a₂ ≠ 0 := fun h0 ↦ by
      have hmk : Ideal.Quotient.mk 𝔪 a₂ = 0 :=
        eK.symm.injective (h0.trans (map_zero _).symm)
      exact ha₂_not (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    let ψ : A ⊗[K] B →ₐ[K] B :=
      Algebra.TensorProduct.lift ((Algebra.ofId K B).comp φ) (AlgHom.id K B)
        (fun _ _ ↦ Commute.all _ _)
    have hψ_coord : ∀ j (z : A ⊗[K] B), bB.coord j (ψ z) = φ (coeff j z) := by
      intro j z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        rw [hcoeff_tmul, map_smul, smul_eq_mul]
        have htm : ψ (a ⊗ₜ[K] b) = φ a • b := by
          dsimp only [ψ]
          rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
            Algebra.ofId_apply, Algebra.smul_def]
        rw [htm, map_smul, smul_eq_mul, mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hψx : ψ x ≠ 0 := fun h0 ↦ hφ₁ (by rw [← hψ_coord j₁ x, h0, map_zero])
    have hψy : ψ y ≠ 0 := fun h0 ↦ hφ₂ (by rw [← hψ_coord j₂ y, h0, map_zero])
    have hψxy : ψ (x * y) = 0 := by rw [hxy, map_zero]
    rw [map_mul] at hψxy
    exact mul_ne_zero hψx hψy hψxy
  exact NoZeroDivisors.to_isDomain (A ⊗[K] B)

/-- Helper: `ULift.{u} ℂ` is algebraically closed. -/
private lemma isAlgClosed_uliftComplex : IsAlgClosed (ULift.{u} ℂ) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let e : ULift.{u} ℂ ≃+* ℂ := ULift.ringEquiv
  have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.injective]
    exact hp.degree_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) hdeg
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  have hev := Polynomial.eval_map_apply (f := e.toRingHom) (x := e.symm r) (p := p)
  change Polynomial.eval (e (e.symm r)) (p.map e.toRingHom) =
    e (Polynomial.eval (e.symm r) p) at hev
  rw [RingEquiv.apply_symm_apply] at hev
  rw [map_zero, ← hev]
  exact hr

/-- Helper: for any affine open `U` of `Z / Spec ℂ`, `hU.fromSpec ≫ f` equals `Spec.map` of the
ring homomorphism `ULift ℂ ⟶ Γ(Z, U)` induced by `f.appLE ⊤ U _`. -/
private lemma isAffineOpen_fromSpec_comp_toSpecC {Z : Scheme.{u}}
    (f : Z ⟶ SpecComplex.{u}) {U : Z.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
        f.appLE ⊤ U (fun _ _ ↦ trivial)) := by
  let φ : CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(Z, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ f.appLE ⊤ U (fun _ _ ↦ trivial)
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ (hU.fromSpec ≫ f).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ (Spec.map φ).appTop
  have hnat := Scheme.ΓSpecIso_inv_naturality φ
  have hspec_top : (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ (Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso Γ(Z, U)).inv := hnat.symm
  rw [hspec_top]
  have hcomp : (hU.fromSpec ≫ f).appTop =
      f.appLE ⊤ U (fun _ _ ↦ trivial) ≫ (Scheme.ΓSpecIso Γ(Z, U)).inv := by
    rw [IsAffineOpen.fromSpec, Category.assoc, Scheme.Hom.comp_appTop, hU.isoSpec_inv_appTop]
    rw [← Category.assoc]
    congr 1
    rw [Scheme.Hom.comp_appTop]
    have happ_eq : (U.ι.appTop ≫ U.topIso.hom : Γ(Z, ⊤) ⟶ Γ(Z, U)) =
        Z.presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Hom.appTop, Scheme.Opens.ι_app, Scheme.Opens.topIso_hom]
      have hmap : ∀ {A B C : Z.Opens} (h₁ : C ≤ B) (h₂ : B ≤ A),
          Z.presheaf.map (homOfLE h₂).op ≫ Z.presheaf.map (homOfLE h₁).op =
            Z.presheaf.map (homOfLE (h₁.trans h₂)).op := fun _ _ ↦ by
        rw [← Functor.map_comp]; rfl
      exact hmap (le_of_eq U.ι_image_top.symm) le_top
    rw [Category.assoc, happ_eq]
    rfl
  rw [hcomp, ← Category.assoc]

/-- Helper: product of two nonempty affine opens `U₁ ⊆ Z₁`, `U₂ ⊆ Z₂` inside `Z₁ ×_ℂ Z₂` is
isomorphic to `Spec (Γ(Z₁, U₁) ⊗_{ULift ℂ} Γ(Z₂, U₂))`, hence integral (`IsIntegral`)! -/
private lemma affineOpenProd_isIntegral {Z₁ Z₂ : Scheme.{u}}
    {f₁ : Z₁ ⟶ SpecComplex.{u}} {f₂ : Z₂ ⟶ SpecComplex.{u}}
    [IsIntegral Z₁] [IsIntegral Z₂]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂]
    {U₁ : Z₁.Opens} {U₂ : Z₂.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hne₁ : (U₁ : Set Z₁).Nonempty) (hne₂ : (U₂ : Set Z₂).Nonempty) :
    IsIntegral (fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂)) := by
  let _ : IsAlgClosed (ULift.{u} ℂ) := isAlgClosed_uliftComplex.{u}
  let φ₁ : CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(Z₁, U₁) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ f₁.appLE ⊤ U₁ (fun _ _ ↦ trivial)
  let φ₂ : CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(Z₂, U₂) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ f₂.appLE ⊤ U₂ (fun _ _ ↦ trivial)
  let _ : Algebra (ULift.{u} ℂ) Γ(Z₁, U₁) := φ₁.hom.toAlgebra
  let _ : Algebra (ULift.{u} ℂ) Γ(Z₂, U₂) := φ₂.hom.toAlgebra
  have hft₁ : Algebra.FiniteType (ULift.{u} ℂ) Γ(Z₁, U₁) := by
    have hf1_loc : (f₁.appLE ⊤ U₁ (fun _ _ ↦ trivial)).hom.FiniteType := by
      have hft := ‹LocallyOfFiniteType f₁›
      rw [HasRingHomProperty.eq_affineLocally @LocallyOfFiniteType,
        affineLocally_iff_forall_isAffineOpen] at hft
      exact hft (isAffineOpen_top SpecComplex.{u}) hU₁ (fun _ _ ↦ trivial)
    have hiso_ft : ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom).FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).symm.commRingCatIsoToRingEquiv.surjective
    exact RingHom.finiteType_algebraMap.mp (hf1_loc.comp hiso_ft)
  have hft₂ : Algebra.FiniteType (ULift.{u} ℂ) Γ(Z₂, U₂) := by
    have hf2_loc : (f₂.appLE ⊤ U₂ (fun _ _ ↦ trivial)).hom.FiniteType := by
      have hft := ‹LocallyOfFiniteType f₂›
      rw [HasRingHomProperty.eq_affineLocally @LocallyOfFiniteType,
        affineLocally_iff_forall_isAffineOpen] at hft
      exact hft (isAffineOpen_top SpecComplex.{u}) hU₂ (fun _ _ ↦ trivial)
    have hiso_ft : ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom).FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).symm.commRingCatIsoToRingEquiv.surjective
    exact RingHom.finiteType_algebraMap.mp (hf2_loc.comp hiso_ft)
  have hdom₁ : IsDomain Γ(Z₁, U₁) := by
    have : Nonempty U₁ := hne₁.to_subtype
    exact IsIntegral.component_integral U₁
  have hdom₂ : IsDomain Γ(Z₂, U₂) := by
    have : Nonempty U₂ := hne₂.to_subtype
    exact IsIntegral.component_integral U₂
  have hdom₁₂ : IsDomain (Γ(Z₁, U₁) ⊗[ULift.{u} ℂ] Γ(Z₂, U₂)) :=
    tensorProduct_isDomain_of_finiteType_isAlgClosed
  have _ : IsIntegral (Spec (CommRingCat.of (Γ(Z₁, U₁) ⊗[ULift.{u} ℂ] Γ(Z₂, U₂)))) :=
    inferInstance
  have heq₁ : hU₁.fromSpec ≫ f₁ =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) Γ(Z₁, U₁))) :=
    isAffineOpen_fromSpec_comp_toSpecC f₁ hU₁
  have heq₂ : hU₂.fromSpec ≫ f₂ =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) Γ(Z₂, U₂))) :=
    isAffineOpen_fromSpec_comp_toSpecC f₂ hU₂
  let eIso := (pullback.congrHom heq₁ heq₂).trans
    (pullbackSpecIso (ULift.{u} ℂ) Γ(Z₁, U₁) Γ(Z₂, U₂))
  exact IsIntegral.of_isIso eIso.inv

/-- **PRODUCT OF INTEGRAL `ℂ`-VARIETIES IS INTEGRAL (`fiberProd_isIntegral_of_isIntegral`)**:
For any two integral schemes `Z₁, Z₂` locally of finite type over `Spec ℂ`, the fiber product
`Z₁ ×_{Spec ℂ} Z₂` is irreducible, reduced, and integral (`IsIntegral`)! -/
theorem fiberProd_isIntegral_of_isIntegral {Z₁ Z₂ : Scheme.{u}}
    (f₁ : Z₁ ⟶ SpecComplex.{u}) (f₂ : Z₂ ⟶ SpecComplex.{u})
    [IsIntegral Z₁] [IsIntegral Z₂]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂] :
    IsIntegral (fiberProdSpecComplex f₁ f₂) := by
  let Z₁₂ := fiberProdSpecComplex f₁ f₂
  let prodMap (U₁ : Z₁.Opens) (U₂ : Z₂.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) :
      fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂) ⟶ Z₁₂ :=
    fiberProdMap hU₁.fromSpec hU₂.fromSpec rfl rfl
  have hprod_range : ∀ {U₁ : Z₁.Opens} {U₂ : Z₂.Opens} (hU₁ : IsAffineOpen U₁)
      (hU₂ : IsAffineOpen U₂),
      Set.range (prodMap U₁ U₂ hU₁ hU₂).base =
        (fiberProdFst f₁ f₂).base ⁻¹' (U₁ : Set Z₁) ∩
        (fiberProdSnd f₁ f₂).base ⁻¹' (U₂ : Set Z₂) := by
    intro U₁ U₂ hU₁ hU₂
    rw [fiberProdMap_range_of_openImmersion, hU₁.range_fromSpec, hU₂.range_fromSpec]
  have hprod_irr : ∀ {U₁ : Z₁.Opens} {U₂ : Z₂.Opens} (hU₁ : IsAffineOpen U₁)
      (hU₂ : IsAffineOpen U₂) (hne₁ : (U₁ : Set Z₁).Nonempty) (hne₂ : (U₂ : Set Z₂).Nonempty),
      IsIrreducible (Set.range (prodMap U₁ U₂ hU₁ hU₂).base) := by
    intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
    have _ : IsIntegral (fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂)) :=
      affineOpenProd_isIntegral hU₁ hU₂ hne₁ hne₂
    have h1 : IsIrreducible
        (Set.univ : Set (fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂))) :=
      IrreducibleSpace.isIrreducible_univ _
    have h2 := h1.image (prodMap U₁ U₂ hU₁ hU₂).base
      (prodMap U₁ U₂ hU₁ hU₂).continuous.continuousOn
    rwa [Set.image_univ] at h2
  -- Step 1: `IsReduced Z₁₂` via reducedness of stalks on product affine charts!
  have hred : IsReduced Z₁₂ := by
    refine @isReduced_of_isReduced_stalk Z₁₂ fun z ↦ ?_
    obtain ⟨_, ⟨U₁, hU₁_m, rfl⟩, hz₁, _⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdFst f₁ f₂).base z)) isOpen_univ
    obtain ⟨_, ⟨U₂, hU₂_m, rfl⟩, hz₂, _⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdSnd f₁ f₂).base z)) isOpen_univ
    have hU₁ : IsAffineOpen U₁ := hU₁_m
    have hU₂ : IsAffineOpen U₂ := hU₂_m
    have hz_rng : z ∈ Set.range (prodMap U₁ U₂ hU₁ hU₂).base := by
      rw [hprod_range]; exact ⟨hz₁, hz₂⟩
    obtain ⟨w, hw⟩ := hz_rng
    have _ : IsIntegral (fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂)) :=
      affineOpenProd_isIntegral hU₁ hU₂ ⟨_, hz₁⟩ ⟨_, hz₂⟩
    have hstalk : _root_.IsReduced
        ((fiberProdSpecComplex (hU₁.fromSpec ≫ f₁) (hU₂.fromSpec ≫ f₂)).presheaf.stalk w) :=
      @isReduced_stalk_of_isReduced _ inferInstance w
    have _ : IsOpenImmersion (prodMap U₁ U₂ hU₁ hU₂) := inferInstance
    have hiso : IsIso ((prodMap U₁ U₂ hU₁ hU₂).stalkMap w) := inferInstance
    have hinj : Function.Injective ((prodMap U₁ U₂ hU₁ hU₂).stalkMap w).hom :=
      ((ConcreteCategory.isIso_iff_bijective _).mp hiso).1
    rw [← hw]
    exact isReduced_of_injective ((prodMap U₁ U₂ hU₁ hU₂).stalkMap w).hom hinj
  -- Step 2: `IrreducibleSpace Z₁₂` via 3-step open-cover irreducibility!
  have hne : Nonempty Z₁₂ := by
    obtain ⟨x₁⟩ := ‹IsIntegral Z₁›.nonempty
    obtain ⟨x₂⟩ := ‹IsIntegral Z₂›.nonempty
    obtain ⟨_, ⟨U₁, hU₁_m, rfl⟩, hx₁, _⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₁) isOpen_univ
    obtain ⟨_, ⟨U₂, hU₂_m, rfl⟩, hx₂, _⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₂) isOpen_univ
    have hU₁ : IsAffineOpen U₁ := hU₁_m
    have hU₂ : IsAffineOpen U₂ := hU₂_m
    obtain ⟨z, _⟩ := (hprod_irr hU₁ hU₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).nonempty
    exact ⟨z⟩
  have hpre : IsPreirreducible (Set.univ : Set Z₁₂) := by
    intro V V' hV hV' hVne hV'ne
    obtain ⟨z, _, hzV⟩ := hVne
    obtain ⟨z', _, hz'V'⟩ := hV'ne
    obtain ⟨_, ⟨U₁, hU₁_m, rfl⟩, hz₁, _⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdFst f₁ f₂).base z)) isOpen_univ
    obtain ⟨_, ⟨U₂, hU₂_m, rfl⟩, hz₂, _⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdSnd f₁ f₂).base z)) isOpen_univ
    obtain ⟨_, ⟨U₁', hU₁'_m, rfl⟩, hz₁', _⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdFst f₁ f₂).base z')) isOpen_univ
    obtain ⟨_, ⟨U₂', hU₂'_m, rfl⟩, hz₂', _⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((fiberProdSnd f₁ f₂).base z')) isOpen_univ
    have hU₁ : IsAffineOpen U₁ := hU₁_m
    have hU₂ : IsAffineOpen U₂ := hU₂_m
    have hU₁' : IsAffineOpen U₁' := hU₁'_m
    have hU₂' : IsAffineOpen U₂' := hU₂'_m
    obtain ⟨x₁, hx₁⟩ := (IrreducibleSpace.isIrreducible_univ Z₁).isPreirreducible
      U₁ U₁' U₁.isOpen U₁'.isOpen ⟨_, trivial, hz₁⟩ ⟨_, trivial, hz₁'⟩
    obtain ⟨x₂, hx₂⟩ := (IrreducibleSpace.isIrreducible_univ Z₂).isPreirreducible
      U₂ U₂' U₂.isOpen U₂'.isOpen ⟨_, trivial, hz₂⟩ ⟨_, trivial, hz₂'⟩
    obtain ⟨_, ⟨U₁'', hU₁''_m, rfl⟩, hx₁'', hU₁''_sub⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open hx₁.2 (U₁.isOpen.inter U₁'.isOpen)
    obtain ⟨_, ⟨U₂'', hU₂''_m, rfl⟩, hx₂'', hU₂''_sub⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open hx₂.2 (U₂.isOpen.inter U₂'.isOpen)
    have hU₁'' : IsAffineOpen U₁'' := hU₁''_m
    have hU₂'' : IsAffineOpen U₂'' := hU₂''_m
    let W := Set.range (prodMap U₁ U₂ hU₁ hU₂).base
    let W' := Set.range (prodMap U₁' U₂' hU₁' hU₂').base
    let W'' := Set.range (prodMap U₁'' U₂'' hU₁'' hU₂'').base
    have hW_irr : IsIrreducible W := hprod_irr hU₁ hU₂ ⟨_, hz₁⟩ ⟨_, hz₂⟩
    have hW'_irr : IsIrreducible W' := hprod_irr hU₁' hU₂' ⟨_, hz₁'⟩ ⟨_, hz₂'⟩
    have hW''_irr : IsIrreducible W'' := hprod_irr hU₁'' hU₂'' ⟨_, hx₁''⟩ ⟨_, hx₂''⟩
    have hW''_open : IsOpen W'' := (prodMap U₁'' U₂'' hU₁'' hU₂'').isOpenEmbedding.isOpen_range
    have hW''_sub_W : W'' ⊆ W := by
      dsimp only [W'', W]; rw [hprod_range, hprod_range]
      intro p hp
      exact ⟨(hU₁''_sub hp.1).1, (hU₂''_sub hp.2).1⟩
    have hW''_sub_W' : W'' ⊆ W' := by
      dsimp only [W'', W']; rw [hprod_range, hprod_range]
      intro p hp
      exact ⟨(hU₁''_sub hp.1).2, (hU₂''_sub hp.2).2⟩
    have hzW : z ∈ W := by dsimp only [W]; rw [hprod_range]; exact ⟨hz₁, hz₂⟩
    have hz'W' : z' ∈ W' := by dsimp only [W']; rw [hprod_range]; exact ⟨hz₁', hz₂'⟩
    obtain ⟨w₁, hw₁W, hw₁V, hw₁W''⟩ := hW_irr.isPreirreducible V W'' hV hW''_open
      ⟨z, hzW, hzV⟩ (let ⟨p, hp⟩ := hW''_irr.nonempty; ⟨p, hW''_sub_W hp, hp⟩)
    obtain ⟨w₂, hw₂W', hw₂V', hw₂W''⟩ := hW'_irr.isPreirreducible V' W'' hV' hW''_open
      ⟨z', hz'W', hz'V'⟩ (let ⟨p, hp⟩ := hW''_irr.nonempty; ⟨p, hW''_sub_W' hp, hp⟩)
    obtain ⟨p, _, hpV, hpV'⟩ := hW''_irr.isPreirreducible V V' hV hV'
      ⟨w₁, hw₁W'', hw₁V⟩ ⟨w₂, hw₂W'', hw₂V'⟩
    exact ⟨p, trivial, hpV, hpV'⟩
  have _ : IrreducibleSpace Z₁₂ := { isPreirreducible_univ := hpre, toNonempty := hne }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z₁₂

/-- Generic point `η₁₂ ∈ X ×_{Spec ℂ} Y` of the irreducible product subvariety `Z₁ ×_ℂ Z₂`. -/
def subvarietyProdGenericPoint {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (η₁ : X) (η₂ : Y) : fiberProdSpecComplex toSpecX toSpecY :=
  letI : IsIntegral (fiberProdSpecComplex (subvarietyToSpecC toSpecX η₁)
      (subvarietyToSpecC toSpecY η₂)) :=
    fiberProd_isIntegral_of_isIntegral (subvarietyToSpecC toSpecX η₁)
      (subvarietyToSpecC toSpecY η₂)
  (fiberProdMap (subvarietyIncl η₁) (subvarietyIncl η₂) rfl rfl).base
    (genericPoint (fiberProdSpecComplex (subvarietyToSpecC toSpecX η₁)
      (subvarietyToSpecC toSpecY η₂)))

/-- Canonical scheme isomorphism `Z₁ ×_{Spec ℂ} Z₂ ≅ subvarietyScheme (η₁₂)` over `X ×_ℂ Y`! -/
private def subvarietyProd_iso_subvarietyScheme {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (η₁ : X) (η₂ : Y) :
    let Z₁₂ := fiberProdSpecComplex (subvarietyToSpecC toSpecX η₁) (subvarietyToSpecC toSpecY η₂)
    let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
    let ι₁₂ : Z₁₂ ⟶ fiberProdSpecComplex toSpecX toSpecY :=
      fiberProdMap (subvarietyIncl η₁) (subvarietyIncl η₂) rfl rfl
    { e : Z₁₂ ≅ subvarietyScheme η₁₂ //
      e.hom ≫ subvarietyIncl η₁₂ = ι₁₂ ∧ e.inv ≫ ι₁₂ = subvarietyIncl η₁₂ } := by
  let Z₁₂ := fiberProdSpecComplex (subvarietyToSpecC toSpecX η₁) (subvarietyToSpecC toSpecY η₂)
  let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
  let ι₁₂ : Z₁₂ ⟶ fiberProdSpecComplex toSpecX toSpecY :=
    fiberProdMap (subvarietyIncl η₁) (subvarietyIncl η₂) rfl rfl
  have _ : IsIntegral Z₁₂ :=
    fiberProd_isIntegral_of_isIntegral (subvarietyToSpecC toSpecX η₁)
      (subvarietyToSpecC toSpecY η₂)
  have _ : IsClosedImmersion ι₁₂ :=
    instIsClosedImmersion_fiberProdMap (subvarietyIncl η₁) (subvarietyIncl η₂) rfl rfl
  have hrange : Set.range ι₁₂.base =
      closure ({η₁₂} : Set (fiberProdSpecComplex toSpecX toSpecY)) := by
    have hcl := (genericPoint_spec Z₁₂).image ι₁₂.continuous
    rw [Set.image_univ, ι₁₂.isClosedEmbedding.isClosed_range.closure_eq] at hcl
    exact hcl.symm
  have hker₁ : (subvarietyIncl η₁₂).ker ≤ ι₁₂.ker := by
    rw [subvarietyIncl, Scheme.IdealSheafData.ker_subschemeι]
    intro U
    have hrad : (ι₁₂.ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced Γ(Z₁₂, ι₁₂ ⁻¹ᵁ U.val) := inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    rw [← hrad.radical]
    have hsup : ι₁₂.ker.support ≤ subvarietyClosed η₁₂ := by
      change (ι₁₂.ker.support : Set (fiberProdSpecComplex toSpecX toSpecY)) ⊆ closure {η₁₂}
      rw [Scheme.Hom.support_ker, hrange, closure_closure]
    have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
    exact hle U
  have hker₂ : ι₁₂.ker ≤ (subvarietyIncl η₁₂).ker := by
    intro U
    have hrad : ((subvarietyIncl η₁₂).ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced Γ(subvarietyScheme η₁₂, subvarietyIncl η₁₂ ⁻¹ᵁ U.val) := inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    have hsup : (subvarietyIncl η₁₂).ker.support ≤ ι₁₂.ker.support := by
      change ((subvarietyIncl η₁₂).ker.support : Set (fiberProdSpecComplex toSpecX toSpecY)) ⊆
        (ι₁₂.ker.support : Set (fiberProdSpecComplex toSpecX toSpecY))
      rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, range_subvarietyIncl η₁₂, hrange,
        closure_closure]
    have hrad_le := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support,
      Scheme.IdealSheafData.vanishingIdeal_support] at hrad_le
    exact Ideal.le_radical.trans ((hrad_le U).trans (le_of_eq hrad.radical))
  let φ : Z₁₂ ⟶ subvarietyScheme η₁₂ := IsClosedImmersion.lift (subvarietyIncl η₁₂) ι₁₂ hker₁
  let ψ : subvarietyScheme η₁₂ ⟶ Z₁₂ := IsClosedImmersion.lift ι₁₂ (subvarietyIncl η₁₂) hker₂
  have hφ : φ ≫ subvarietyIncl η₁₂ = ι₁₂ := IsClosedImmersion.lift_fac _ _ hker₁
  have hψ : ψ ≫ ι₁₂ = subvarietyIncl η₁₂ := IsClosedImmersion.lift_fac _ _ hker₂
  have hφψ : φ ≫ ψ = 𝟙 Z₁₂ := by
    apply (inferInstance : Mono ι₁₂).right_cancellation
    rw [Category.id_comp, Category.assoc, hψ, hφ]
  have hψφ : ψ ≫ φ = 𝟙 (subvarietyScheme η₁₂) := by
    apply (inferInstance : Mono (subvarietyIncl η₁₂)).right_cancellation
    rw [Category.id_comp, Category.assoc, hφ, hψ]
  exact ⟨{ hom := φ, inv := ψ, hom_inv_id := hφψ, inv_hom_id := hψφ }, hφ, hψ⟩

/-- Helper: functoriality of `Scheme.Hom.appLE` under composition. -/
private lemma sp_scheme_appLE_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ =
      (f ≫ g).appLE U W (e₂.trans (fun _ hx ↦ e₁ hx)) := by
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.comp_app]
  rw [f.naturality_assoc, ← Functor.map_comp]; rfl

/-- **EXACT CODIMENSION & SMOOTH LOCUS OF `Z₁ ×_ℂ Z₂` (`subvarietyProd_coheight_and_smoothLocus`)**:
For irreducible closed subvarieties `Z₁ = closure {η₁}` (codim `p`) in `X^{d₁}` and
`Z₂ = closure {η₂}` (codim `q`) in `Y^{d₂}`, the generic point `η₁₂` of `Z₁ ×_ℂ Z₂` satisfies:
1. `Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞)`,
2. Every complex point `z ∈ (X × Y)(ℂ)` with `Φ(z) = (x, y)` lies in `Z₁₂(ℂ)` iff
   `x ∈ Z₁(ℂ) ∧ y ∈ Z₂(ℂ)`, and lies in `(Z₁₂)_reg(ℂ)` when `x ∈ (Z₁)_reg(ℂ) ∧ y ∈ (Z₂)_reg(ℂ)`! -/
theorem subvarietyProd_coheight_and_smoothLocus {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (η₁ : X) (hη₁ : Order.coheight η₁ = (p : ℕ∞))
    (η₂ : Y) (hη₂ : Order.coheight η₂ = (q : ℕ∞)) :
    let toSpecXY := fiberProdToSpecC toSpecX toSpecY
    let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
    let Φ := complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY)
    Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞) ∧
    (∀ z : ComplexPoints toSpecXY,
      z ∈ subvarietyComplexPoints toSpecXY η₁₂ ↔
        (Φ z).1 ∈ subvarietyComplexPoints toSpecX η₁ ∧
        (Φ z).2 ∈ subvarietyComplexPoints toSpecY η₂) ∧
    (∀ z : ComplexPoints toSpecXY,
      (Φ z).1 ∈ subvarietySmoothComplexPoints (toSpecC := toSpecX) η₁ →
      (Φ z).2 ∈ subvarietySmoothComplexPoints (toSpecC := toSpecY) η₂ →
      z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂) := by
  intro toSpecXY η₁₂ Φ
  let Z₁ := subvarietyScheme η₁
  let Z₂ := subvarietyScheme η₂
  let toSpecZ₁ := subvarietyToSpecC toSpecX η₁
  let toSpecZ₂ := subvarietyToSpecC toSpecY η₂
  let Z₁₂ := fiberProdSpecComplex toSpecZ₁ toSpecZ₂
  let toSpecZ₁₂ := fiberProdToSpecC toSpecZ₁ toSpecZ₂
  let ι₁₂ : Z₁₂ ⟶ fiberProdSpecComplex toSpecX toSpecY :=
    fiberProdMap (subvarietyIncl η₁) (subvarietyIncl η₂) rfl rfl
  let isoData := subvarietyProd_iso_subvarietyScheme (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
  let e := isoData.val
  have he_incl : e.hom ≫ subvarietyIncl η₁₂ = ι₁₂ := isoData.prop.1
  have he_comm : e.hom ≫ subvarietyToSpecC toSpecXY η₁₂ = toSpecZ₁₂ := by
    change e.hom ≫ subvarietyIncl η₁₂ ≫ toSpecXY = toSpecZ₁₂
    rw [← Category.assoc, he_incl]
    dsimp only [toSpecZ₁₂, fiberProdToSpecC, toSpecXY, ι₁₂, fiberProdMap, fiberProdFst]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc]; rfl
  have _ : IsIntegral Z₁₂ := fiberProd_isIntegral_of_isIntegral toSpecZ₁ toSpecZ₂
  have _ : LocallyOfFinitePresentation toSpecZ₁₂ := by
    rw [← he_comm]; infer_instance
  have hpre_e : e.hom ⁻¹ᵁ (subvarietyToSpecC toSpecXY η₁₂).smoothLocus = toSpecZ₁₂.smoothLocus := by
    have hsmeq : ∀ {f g : Z₁₂ ⟶ SpecComplex.{u}} [LocallyOfFinitePresentation f]
        [LocallyOfFinitePresentation g], f = g → f.smoothLocus = g.smoothLocus := by
      rintro f _ _ _ rfl; rfl
    exact (Scheme.Hom.preimage_smoothLocus_eq e.hom _).trans (hsmeq he_comm)
  -- Open smooth subscheme `R₁ ×_ℂ R₂ ↪ Z₁ ×_ℂ Z₂`:
  let R₁ := subvarietySmoothLocus (toSpecC := toSpecX) η₁
  let R₂ := subvarietySmoothLocus (toSpecC := toSpecY) η₂
  have hdim₁ := subvariety_smoothLocus_relativeDimension (d := d₁) (toSpecC := toSpecX) η₁ hη₁
  have hdim₂ := subvariety_smoothLocus_relativeDimension (d := d₂) (toSpecC := toSpecY) η₂ hη₂
  have hp : p ≤ d₁ := hdim₁.1
  have hq : q ≤ d₂ := hdim₂.1
  have _ : SmoothOfRelativeDimension (d₁ - p) (R₁.ι ≫ toSpecZ₁) := hdim₁.2.1
  have _ : SmoothOfRelativeDimension (d₂ - q) (R₂.ι ≫ toSpecZ₂) := hdim₂.2.1
  let R₁₂ := fiberProdSpecComplex (R₁.ι ≫ toSpecZ₁) (R₂.ι ≫ toSpecZ₂)
  let toSpecR₁₂ := fiberProdToSpecC (R₁.ι ≫ toSpecZ₁) (R₂.ι ≫ toSpecZ₂)
  let j₁₂ : R₁₂ ⟶ Z₁₂ := fiberProdMap R₁.ι R₂.ι rfl rfl
  have _ : IsOpenImmersion j₁₂ := inferInstance
  have hj_comm : j₁₂ ≫ toSpecZ₁₂ = toSpecR₁₂ := by
    dsimp only [j₁₂, fiberProdMap, toSpecZ₁₂, toSpecR₁₂, fiberProdToSpecC, fiberProdFst]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc]
  have hrelR : SmoothOfRelativeDimension ((d₁ - p) + (d₂ - q)) toSpecR₁₂ := inferInstance
  have hj_smooth : ∀ w : R₁₂, j₁₂.base w ∈ toSpecZ₁₂.smoothLocus := by
    intro w
    have hsmR : Smooth toSpecR₁₂ :=
      SmoothOfRelativeDimension.smooth (n := (d₁ - p) + (d₂ - q)) toSpecR₁₂
    have hsm : Smooth (j₁₂ ≫ toSpecZ₁₂) := by rw [hj_comm]; exact hsmR
    have htop : (j₁₂ ≫ toSpecZ₁₂).smoothLocus = ⊤ :=
      (Scheme.Hom.smoothLocus_eq_top_iff (f := j₁₂ ≫ toSpecZ₁₂)).mpr hsm
    have hpre : j₁₂ ⁻¹ᵁ toSpecZ₁₂.smoothLocus = ⊤ := by
      rw [Scheme.Hom.preimage_smoothLocus_eq j₁₂ toSpecZ₁₂, htop]
    change w ∈ j₁₂ ⁻¹ᵁ toSpecZ₁₂.smoothLocus
    rw [hpre]; trivial
  have hR₁₂_ne : Nonempty R₁₂ := by
    have hg₁ : genericPoint Z₁ ∈ R₁ :=
      genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecX) η₁
    have hg₂ : genericPoint Z₂ ∈ R₂ :=
      genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η₂
    obtain ⟨_, ⟨U₁, hU₁_m, rfl⟩, hu₁, hU₁_sub⟩ :=
      Z₁.isBasis_affineOpens.exists_subset_of_mem_open hg₁ R₁.isOpen
    obtain ⟨_, ⟨U₂, hU₂_m, rfl⟩, hu₂, hU₂_sub⟩ :=
      Z₂.isBasis_affineOpens.exists_subset_of_mem_open hg₂ R₂.isOpen
    have hU₁ : IsAffineOpen U₁ := hU₁_m
    have hU₂ : IsAffineOpen U₂ := hU₂_m
    have _ : IsIntegral (fiberProdSpecComplex (hU₁.fromSpec ≫ toSpecZ₁)
        (hU₂.fromSpec ≫ toSpecZ₂)) :=
      affineOpenProd_isIntegral hU₁ hU₂ ⟨_, hu₁⟩ ⟨_, hu₂⟩
    obtain ⟨u⟩ := ‹IsIntegral (fiberProdSpecComplex (hU₁.fromSpec ≫ toSpecZ₁)
      (hU₂.fromSpec ≫ toSpecZ₂))›.nonempty
    let z := (fiberProdMap hU₁.fromSpec hU₂.fromSpec rfl rfl).base u
    have hz_rng : z ∈ Set.range j₁₂.base := by
      rw [fiberProdMap_range_of_openImmersion]
      have hz_u : z ∈ Set.range (fiberProdMap hU₁.fromSpec hU₂.fromSpec rfl rfl).base := ⟨u, rfl⟩
      rw [fiberProdMap_range_of_openImmersion, hU₁.range_fromSpec, hU₂.range_fromSpec] at hz_u
      exact ⟨⟨⟨_, hU₁_sub hz_u.1⟩, rfl⟩, ⟨⟨_, hU₂_sub hz_u.2⟩, rfl⟩⟩
    obtain ⟨w, _⟩ := hz_rng
    exact ⟨w⟩
  -- Compute `Order.coheight η₁₂ = p + q` via `rank_kaehlerDifferential` at `w₀ : R₁₂`!
  have hcoh_eq : Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞) := by
    have hcoh_le : Order.coheight η₁₂ ≤ ((d₁ + d₂ : ℕ) : ℕ∞) :=
      coheight_le_dim_of_smooth (d := d₁ + d₂) (toSpecC := toSpecXY) η₁₂
    obtain ⟨p₁₂, hp₁₂_raw⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hcoh_le)
    have hp₁₂ : Order.coheight η₁₂ = (p₁₂ : ℕ∞) := hp₁₂_raw.symm
    have hdim₁₂ :=
      subvariety_smoothLocus_relativeDimension (d := d₁ + d₂) (toSpecC := toSpecXY) η₁₂ hp₁₂
    have hrel₁₂ := hdim₁₂.2.1
    obtain ⟨w₀⟩ := hR₁₂_ne
    let w_Z : Z₁₂ := j₁₂.base w₀
    let w_S : subvarietySmoothLocus (toSpecC := toSpecXY) η₁₂ := ⟨e.hom.base w_Z, by
      change w_Z ∈ e.hom ⁻¹ᵁ (subvarietyToSpecC toSpecXY η₁₂).smoothLocus
      rw [hpre_e]; exact hj_smooth w₀⟩
    -- Standard smooth affine open `V₁` around `w_Z` of rel dim `(d₁ - p) + (d₂ - q)` from `R₁₂`:
    have hV₁ : ∃ (V₁ : Z₁₂.Opens) (_ : IsAffineOpen V₁) (_ : w_Z ∈ V₁),
        RingHom.IsStandardSmoothOfRelativeDimension ((d₁ - p) + (d₂ - q))
          (toSpecZ₁₂.appLE ⊤ V₁ (fun _ _ ↦ trivial)).hom := by
      obtain ⟨U, _, V, hV, hwV, hle, hsmV⟩ := hrelR.exists_isStandardSmoothOfRelativeDimension w₀
      have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
        rw [Subsingleton.elim pt (toSpecR₁₂.base w₀)]; exact hle hwV
      subst hU_top
      let V₁ : Z₁₂.Opens := j₁₂ ''ᵁ V
      have hV₁_aff : IsAffineOpen V₁ := hV.image_of_isOpenImmersion j₁₂
      have hwV₁ : w_Z ∈ V₁ := ⟨w₀, hwV, rfl⟩
      have hle_ran : V₁ ≤ j₁₂.opensRange := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
      have _ : IsIso (j₁₂.app V₁) := j₁₂.isIso_app V₁ hle_ran
      have hpre_eq : j₁₂ ⁻¹ᵁ V₁ = V := by
        ext z; constructor
        · rintro ⟨z', hz', hEq⟩; exact (j₁₂.isOpenEmbedding.injective hEq) ▸ hz'
        · intro hz; exact ⟨z, hz, rfl⟩
      have hiso : IsIso (j₁₂.appLE V₁ V hpre_eq.ge) := by
        have happ : j₁₂.appLE V₁ V hpre_eq.ge =
            j₁₂.app V₁ ≫ R₁₂.presheaf.map (eqToHom hpre_eq.symm).op := rfl
        rw [happ]; infer_instance
      let isoApp := asIso (j₁₂.appLE V₁ V hpre_eq.ge)
      have hfac : toSpecR₁₂.appLE ⊤ V (fun _ _ ↦ trivial) =
          toSpecZ₁₂.appLE ⊤ V₁ (fun _ _ ↦ trivial) ≫ isoApp.hom := by
        rw [← hj_comm]
        exact (sp_scheme_appLE_comp j₁₂ toSpecZ₁₂ ⊤ V₁ V (fun _ _ ↦ trivial) hpre_eq.ge).symm
      have hfac' : toSpecZ₁₂.appLE ⊤ V₁ (fun _ _ ↦ trivial) =
          toSpecR₁₂.appLE ⊤ V (fun _ _ ↦ trivial) ≫ isoApp.inv := by
        rw [hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      refine ⟨V₁, hV₁_aff, hwV₁, ?_⟩
      rw [hfac', CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
        isoApp.symm.commRingCatIsoToRingEquiv hsmV
    -- Standard smooth affine open `V₂` around `w_Z` of rel dim `(d₁ + d₂) - p₁₂` from `subvariety`:
    have hV₂ : ∃ (V₂ : Z₁₂.Opens) (_ : IsAffineOpen V₂) (_ : w_Z ∈ V₂),
        RingHom.IsStandardSmoothOfRelativeDimension ((d₁ + d₂) - p₁₂)
          (toSpecZ₁₂.appLE ⊤ V₂ (fun _ _ ↦ trivial)).hom := by
      let Sreg := subvarietySmoothLocus (toSpecC := toSpecXY) η₁₂
      obtain ⟨U, _, V, hV, hwV, hle, hsmV⟩ := hrel₁₂.exists_isStandardSmoothOfRelativeDimension w_S
      have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
        rw [Subsingleton.elim pt ((Sreg.ι ≫ subvarietyToSpecC toSpecXY η₁₂).base w_S)]
        exact hle hwV
      subst hU_top
      let V_S : (subvarietyScheme η₁₂).Opens := Sreg.ι ''ᵁ V
      have hVS_aff : IsAffineOpen V_S := hV.image_of_isOpenImmersion Sreg.ι
      have hwVS : w_S.val ∈ V_S := ⟨w_S, hwV, rfl⟩
      have hle_ran : V_S ≤ Sreg.ι.opensRange := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
      have _ : IsIso (Sreg.ι.app V_S) := Sreg.ι.isIso_app V_S hle_ran
      have hpre_eq : Sreg.ι ⁻¹ᵁ V_S = V := by
        ext z; constructor
        · rintro ⟨z', hz', hEq⟩; exact (Sreg.ι.isOpenEmbedding.injective hEq) ▸ hz'
        · intro hz; exact ⟨z, hz, rfl⟩
      have hiso : IsIso (Sreg.ι.appLE V_S V hpre_eq.ge) := by
        have happ : Sreg.ι.appLE V_S V hpre_eq.ge =
            Sreg.ι.app V_S ≫ Sreg.toScheme.presheaf.map (eqToHom hpre_eq.symm).op := rfl
        rw [happ]; infer_instance
      let isoApp := asIso (Sreg.ι.appLE V_S V hpre_eq.ge)
      have hfacS : (subvarietyToSpecC toSpecXY η₁₂).appLE ⊤ V_S (fun _ _ ↦ trivial) =
          (Sreg.ι ≫ subvarietyToSpecC toSpecXY η₁₂).appLE ⊤ V (fun _ _ ↦ trivial) ≫ isoApp.inv := by
        have hfac := (sp_scheme_appLE_comp Sreg.ι (subvarietyToSpecC toSpecXY η₁₂) ⊤ V_S V
          (fun _ _ ↦ trivial) hpre_eq.ge).symm
        rw [hfac, Category.assoc]
        change _ = _ ≫ isoApp.hom ≫ isoApp.inv
        rw [isoApp.hom_inv_id, Category.comp_id]
      have hsm_VS : RingHom.IsStandardSmoothOfRelativeDimension ((d₁ + d₂) - p₁₂)
          ((subvarietyToSpecC toSpecXY η₁₂).appLE ⊤ V_S (fun _ _ ↦ trivial)).hom := by
        rw [hfacS, CommRingCat.hom_comp]
        exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
          isoApp.symm.commRingCatIsoToRingEquiv hsmV
      let V₂ : Z₁₂.Opens := e.hom ⁻¹ᵁ V_S
      have hV₂_aff : IsAffineOpen V₂ := hVS_aff.preimage e.hom
      have hwV₂ : w_Z ∈ V₂ := hwVS
      have hfac2 : toSpecZ₁₂.appLE ⊤ V₂ (fun _ _ ↦ trivial) =
          (subvarietyToSpecC toSpecXY η₁₂).appLE ⊤ V_S (fun _ _ ↦ trivial) ≫ e.hom.app V_S := by
        rw [← he_comm, ← e.hom.appLE_eq_app]
        exact (sp_scheme_appLE_comp e.hom (subvarietyToSpecC toSpecXY η₁₂) ⊤ V_S V₂
          (fun _ _ ↦ trivial) le_rfl).symm
      refine ⟨V₂, hV₂_aff, hwV₂, ?_⟩
      rw [hfac2, CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
        (asIso (e.hom.app V_S)).commRingCatIsoToRingEquiv hsm_VS
    obtain ⟨V₁, hV₁_aff, hw₁, hsm₁⟩ := hV₁
    obtain ⟨V₂, hV₂_aff, hw₂, hsm₂⟩ := hV₂
    obtain ⟨f₁, f₂, hW_eq, hwW⟩ := exists_basicOpen_le_affine_inter hV₁_aff hV₂_aff w_Z ⟨hw₁, hw₂⟩
    let W : Z₁₂.Opens := Z₁₂.basicOpen f₁
    have hW_aff : IsAffineOpen W := hV₁_aff.basicOpen f₁
    have hW_nt : Nontrivial Γ(Z₁₂, W) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hW_aff.isoSpec.hom.base ⟨w_Z, hwW⟩⟩
    have hsmW : ∀ {r : ℕ} {V U : Z₁₂.Opens} (hV : IsAffineOpen V) (f : Γ(Z₁₂, V))
        (hVU : Z₁₂.basicOpen f = U),
        RingHom.IsStandardSmoothOfRelativeDimension r
          (toSpecZ₁₂.appLE ⊤ V (fun _ _ ↦ trivial)).hom →
        RingHom.IsStandardSmoothOfRelativeDimension r
          (toSpecZ₁₂.appLE ⊤ U (fun _ _ ↦ trivial)).hom := by
      intro r V U hV f hVU hsmV
      subst hVU
      have hfac : (toSpecZ₁₂.appLE ⊤ (Z₁₂.basicOpen f) (fun _ _ ↦ trivial)).hom =
          (Z₁₂.presheaf.map (homOfLE (Z₁₂.basicOpen_le f)).op).hom.comp
            (toSpecZ₁₂.appLE ⊤ V (fun _ _ ↦ trivial)).hom := by
        have hcat : toSpecZ₁₂.appLE ⊤ (Z₁₂.basicOpen f) (fun _ _ ↦ trivial) =
            toSpecZ₁₂.appLE ⊤ V (fun _ _ ↦ trivial) ≫
              Z₁₂.presheaf.map (homOfLE (Z₁₂.basicOpen_le f)).op := by
          dsimp only [Scheme.Hom.appLE]; rw [Category.assoc, ← Functor.map_comp]; rfl
        rw [hcat]; rfl
      rw [hfac]
      have _ : IsLocalization.Away f Γ(Z₁₂, Z₁₂.basicOpen f) := hV.isLocalization_basicOpen f
      let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, V) :=
        (toSpecZ₁₂.appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
      let _ : Algebra Γ(Z₁₂, V) Γ(Z₁₂, Z₁₂.basicOpen f) :=
        (Z₁₂.presheaf.map (homOfLE (Z₁₂.basicOpen_le f)).op).hom.toAlgebra
      let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, Z₁₂.basicOpen f) :=
        ((Z₁₂.presheaf.map (homOfLE (Z₁₂.basicOpen_le f)).op).hom.comp
          (toSpecZ₁₂.appLE ⊤ V (fun _ _ ↦ trivial)).hom).toAlgebra
      have _ : IsScalarTower Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, V) Γ(Z₁₂, Z₁₂.basicOpen f) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : Algebra.IsStandardSmoothOfRelativeDimension r Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, V) := hsmV
      have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(Z₁₂, V) Γ(Z₁₂, Z₁₂.basicOpen f) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away f
      have h0r : Algebra.IsStandardSmoothOfRelativeDimension (0 + r)
          Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, Z₁₂.basicOpen f) :=
        Algebra.IsStandardSmoothOfRelativeDimension.trans (n := r) (m := 0)
          (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z₁₂, V)) (T := Γ(Z₁₂, Z₁₂.basicOpen f))
      simpa [RingHom.IsStandardSmoothOfRelativeDimension] using h0r
    let _ : Algebra Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, W) :=
      (toSpecZ₁₂.appLE ⊤ W (fun _ _ ↦ trivial)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension ((d₁ - p) + (d₂ - q))
        Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, W) := hsmW hV₁_aff f₁ rfl hsm₁
    have _ : Algebra.IsStandardSmoothOfRelativeDimension ((d₁ + d₂) - p₁₂)
        Γ(SpecComplex.{u}, ⊤) Γ(Z₁₂, W) := hsmW hV₂_aff f₂ hW_eq.symm hsm₂
    have hrank₁ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z₁₂, W)) ((d₁ - p) + (d₂ - q))
    have hrank₂ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := Γ(SpecComplex.{u}, ⊤)) (S := Γ(Z₁₂, W)) ((d₁ + d₂) - p₁₂)
    have hdim_eq : (d₁ - p) + (d₂ - q) = (d₁ + d₂) - p₁₂ :=
      Nat.cast_injective (R := Cardinal) (hrank₁.symm.trans hrank₂)
    have hp₁₂_le : p₁₂ ≤ d₁ + d₂ := hdim₁₂.1
    have hpq_eq : p₁₂ = p + q := by omega
    rw [hp₁₂, hpq_eq]
  -- Complex-points characterization of `Z₁₂(ℂ)` and `(Z₁₂)_reg(ℂ)`:
  have hmem_iff : ∀ z : ComplexPoints toSpecXY,
      z ∈ subvarietyComplexPoints toSpecXY η₁₂ ↔
        (Φ z).1 ∈ subvarietyComplexPoints toSpecX η₁ ∧
        (Φ z).2 ∈ subvarietyComplexPoints toSpecY η₂ := by
    intro z
    constructor
    · rintro ⟨w, hw⟩
      let wZ : ComplexPoints toSpecZ₁₂ :=
        ⟨w.val ≫ e.inv, by rw [Category.assoc]; exact (by
          have hinv : e.inv ≫ toSpecZ₁₂ = subvarietyToSpecC toSpecXY η₁₂ := by
            rw [← he_comm, Iso.inv_hom_id_assoc]
          rw [hinv]; exact w.prop)⟩
      have hw_eq : ComplexPoints.map ι₁₂ (by
          dsimp only [ι₁₂, fiberProdMap, toSpecXY, toSpecZ₁₂, fiberProdToSpecC, fiberProdFst]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc]; rfl) wZ = z := by
        apply Subtype.ext
        change w.val ≫ e.inv ≫ ι₁₂ = z.val
        rw [isoData.prop.2]
        exact congrArg Subtype.val hw
      constructor
      · refine ⟨ComplexPoints.map (fiberProdFst toSpecZ₁ toSpecZ₂) rfl wZ, ?_⟩
        apply Subtype.ext
        change w.val ≫ e.inv ≫ fiberProdFst toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₁ =
          z.val ≫ fiberProdFst toSpecX toSpecY
        rw [← hw_eq]
        change w.val ≫ e.inv ≫ fiberProdFst toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₁ =
          (w.val ≫ e.inv ≫ ι₁₂) ≫ fiberProdFst toSpecX toSpecY
        simp only [Category.assoc, ι₁₂, fiberProdMap, fiberProdFst, pullback.lift_fst]
      · refine ⟨ComplexPoints.map (fiberProdSnd toSpecZ₁ toSpecZ₂)
            (fiberProdSnd_comm toSpecZ₁ toSpecZ₂) wZ, ?_⟩
        apply Subtype.ext
        change w.val ≫ e.inv ≫ fiberProdSnd toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₂ =
          z.val ≫ fiberProdSnd toSpecX toSpecY
        rw [← hw_eq]
        change w.val ≫ e.inv ≫ fiberProdSnd toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₂ =
          (w.val ≫ e.inv ≫ ι₁₂) ≫ fiberProdSnd toSpecX toSpecY
        simp only [Category.assoc, ι₁₂, fiberProdMap, fiberProdSnd, pullback.lift_snd]
    · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
      let wZ : SpecComplex.{u} ⟶ Z₁₂ :=
        pullback.lift w₁.val w₂.val (by
          dsimp only [toSpecZ₁, toSpecZ₂, subvarietyToSpecC]
          rw [w₁.prop, w₂.prop])
      have hwZ_comm : wZ ≫ toSpecZ₁₂ = 𝟙 SpecComplex.{u} := by
        dsimp only [wZ, toSpecZ₁₂, fiberProdToSpecC]
        rw [← Category.assoc, pullback.lift_fst]
        exact w₁.prop
      refine ⟨⟨wZ ≫ e.hom, by
        change wZ ≫ e.hom ≫ subvarietyToSpecC toSpecXY η₁₂ = 𝟙 SpecComplex.{u}
        rw [he_comm, hwZ_comm]⟩, ?_⟩
      apply Subtype.ext
      change (wZ ≫ e.hom) ≫ subvarietyIncl η₁₂ = z.val
      rw [Category.assoc, isoData.prop.1]
      apply pullback.hom_ext
      · rw [Category.assoc, show ι₁₂ ≫ pullback.fst toSpecX toSpecY =
            pullback.fst toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₁ from pullback.lift_fst _ _ _,
          ← Category.assoc, pullback.lift_fst]
        exact congrArg Subtype.val hw₁
      · rw [Category.assoc, show ι₁₂ ≫ pullback.snd toSpecX toSpecY =
            pullback.snd toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₂ from pullback.lift_snd _ _ _,
          ← Category.assoc, pullback.lift_snd]
        exact congrArg Subtype.val hw₂
  have hsmooth_mem : ∀ z : ComplexPoints toSpecXY,
      (Φ z).1 ∈ subvarietySmoothComplexPoints (toSpecC := toSpecX) η₁ →
      (Φ z).2 ∈ subvarietySmoothComplexPoints (toSpecC := toSpecY) η₂ →
      z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂ := by
    intro z h1 h2
    refine ⟨(hmem_iff z).mpr ⟨h1.1, h2.1⟩, ?_⟩
    obtain ⟨w₁, hw₁⟩ := h1.1
    obtain ⟨w₂, hw₂⟩ := h2.1
    let wZ : SpecComplex.{u} ⟶ Z₁₂ :=
      pullback.lift w₁.val w₂.val (by
        dsimp only [toSpecZ₁, toSpecZ₂, subvarietyToSpecC]
        rw [w₁.prop, w₂.prop])
    have hwZ_fac : wZ ≫ ι₁₂ = z.val := by
      apply pullback.hom_ext
      · rw [Category.assoc, show ι₁₂ ≫ pullback.fst toSpecX toSpecY =
            pullback.fst toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₁ from pullback.lift_fst _ _ _,
          ← Category.assoc, pullback.lift_fst]
        exact congrArg Subtype.val hw₁
      · rw [Category.assoc, show ι₁₂ ≫ pullback.snd toSpecX toSpecY =
            pullback.snd toSpecZ₁ toSpecZ₂ ≫ subvarietyIncl η₂ from pullback.lift_snd _ _ _,
          ← Category.assoc, pullback.lift_snd]
        exact congrArg Subtype.val hw₂
    have hw₁_sm : w₁.toSchemePoint ∈ R₁ := by
      by_contra hnot
      apply h1.2
      refine ⟨w₁.toSchemePoint, hnot, ?_⟩
      have := congrArg (fun p : ComplexPoints toSpecX ↦ p.toSchemePoint) hw₁
      simpa [ComplexPoints.toSchemePoint_map] using this
    have hw₂_sm : w₂.toSchemePoint ∈ R₂ := by
      by_contra hnot
      apply h2.2
      refine ⟨w₂.toSchemePoint, hnot, ?_⟩
      have := congrArg (fun p : ComplexPoints toSpecY ↦ p.toSchemePoint) hw₂
      simpa [ComplexPoints.toSchemePoint_map] using this
    let ptZ : Z₁₂ := wZ.base default
    have hptZ_rng : ptZ ∈ Set.range j₁₂.base := by
      rw [fiberProdMap_range_of_openImmersion]
      refine ⟨⟨⟨w₁.toSchemePoint, hw₁_sm⟩, ?_⟩, ⟨⟨w₂.toSchemePoint, hw₂_sm⟩, ?_⟩⟩
      · change w₁.val.base default = (wZ ≫ pullback.fst toSpecZ₁ toSpecZ₂).base default
        rw [pullback.lift_fst]
      · change w₂.val.base default = (wZ ≫ pullback.snd toSpecZ₁ toSpecZ₂).base default
        rw [pullback.lift_snd]
    obtain ⟨wR, hwR⟩ := hptZ_rng
    have hptZ_sm : ptZ ∈ toSpecZ₁₂.smoothLocus := hwR ▸ hj_smooth wR
    have he_sm : e.hom.base ptZ ∈ subvarietySmoothLocus (toSpecC := toSpecXY) η₁₂ := by
      change ptZ ∈ e.hom ⁻¹ᵁ (subvarietyToSpecC toSpecXY η₁₂).smoothLocus
      rw [hpre_e]; exact hptZ_sm
    rintro ⟨s, hs_not, hs_eq⟩
    have hs_eq2 : (subvarietyIncl η₁₂).base (e.hom.base ptZ) = z.toSchemePoint := by
      change (wZ ≫ e.hom ≫ subvarietyIncl η₁₂).base default = z.val.base default
      rw [isoData.prop.1, hwZ_fac]
    have hs_inj : s = e.hom.base ptZ :=
      (subvarietyIncl η₁₂).isClosedEmbedding.injective (hs_eq.trans hs_eq2.symm)
    exact hs_not (hs_inj ▸ he_sm)
  exact ⟨hcoh_eq, hmem_iff, hsmooth_mem⟩

end SubvarietyProductGeometry

-- === SECTION 2B: Compactly Supported Fubini, `[Z₁ × Z₂] = [Z₁] ⊠ [Z₂]`, and External Cycle Product ===

section ExternalCycleProduct

/-- Helper: `cinfWedge` and `realCInfWedge` agree under `cinfFormEquivReal`. -/
private lemma cinfFormEquivReal_wedge {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    letI := isManifold_real_infty n M
    cinfFormEquivReal n M (p + q) (cinfWedge n M p q α β) =
      realCInfWedge n M p q (cinfFormEquivReal n M p α) (cinfFormEquivReal n M q β) := by
  let _ := isManifold_real_infty n M
  apply RealCInfForm.ext; intro e he w; rfl

/-- Helper: `cinfFormCastDeg` and `realFormCastDeg` agree under `cinfFormEquivReal`. -/
private lemma cinfFormEquivReal_castDeg {n k₁ k₂ : ℕ} (hk : k₁ = k₂) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k₁) :
    letI := isManifold_real_infty n M
    cinfFormEquivReal n M k₂ (cinfFormCastDeg hk α) =
      realFormCastDeg hk (cinfFormEquivReal n M k₁ α) := by
  subst hk; rfl

/-- **COMPACTLY SUPPORTED PRODUCT MANIFOLD FUBINI THEOREM (`compactManifoldIntegral_prod_wedge`)**:
For any two (not necessarily compact) Hausdorff complex manifolds `M₁` (`m₁`), `M₂` (`m₂`) and
compactly supported top forms `α₁, α₂`:
`∫_{M₁ × M₂} π₁^* α₁ ∧ π₂^* α₂ = (∫_{M₁} α₁) * (∫_{M₂} α₂)`. -/
theorem compactManifoldIntegral_prod_wedge {m₁ m₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin m₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin m₁ → ℂ)) ω M₁]
    [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin m₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin m₂ → ℂ)) ω M₂]
    [T2Space M₂]
    (α₁ : letI := isManifold_real_infty m₁ M₁; CompactCInfForm (Fin m₁ → ℂ) M₁ (2 * m₁))
    (α₂ : letI := isManifold_real_infty m₂ M₂; CompactCInfForm (Fin m₂ → ℂ) M₂ (2 * m₂)) :
    letI := prodComplexChartedSpace m₁ m₂ M₁ M₂
    letI := prodComplexIsManifold m₁ m₂ M₁ M₂
    letI := isManifold_real_infty m₁ M₁
    letI := isManifold_real_infty m₂ M₂
    letI := isManifold_real_infty (m₁ + m₂) (M₁ × M₂)
    let π₁ := holomorphic_toRealSmoothMap (prodManifoldFstHolo m₁ m₂ M₁ M₂)
    let π₂ := holomorphic_toRealSmoothMap (prodManifoldSndHolo m₁ m₂ M₁ M₂)
    let ωProd : RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * (m₁ + m₂)) :=
      realCInfCastDeg (by omega : 2 * m₁ + 2 * m₂ = 2 * (m₁ + m₂))
        (realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂)
          (realCInfPullbackForm π₁ (2 * m₁) α₁.val)
          (realCInfPullbackForm π₂ (2 * m₂) α₂.val))
    ∀ (hω : ωProd ∈ CompactCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * (m₁ + m₂))),
      compactManifoldIntegral (m₁ + m₂) (M₁ × M₂) ⟨ωProd, hω⟩ =
        compactManifoldIntegral m₁ M₁ α₁ * compactManifoldIntegral m₂ M₂ α₂ := by
  let _ := prodComplexChartedSpace m₁ m₂ M₁ M₂
  let _ := prodComplexIsManifold m₁ m₂ M₁ M₂
  let _ := isManifold_real_infty m₁ M₁
  let _ := isManifold_real_infty m₂ M₂
  let _ := isManifold_real_infty (m₁ + m₂) (M₁ × M₂)
  intro π₁ π₂ ωProd hω
  obtain ⟨K₁, hK₁, hα₁_raw⟩ := α₁.prop
  obtain ⟨K₂, hK₂, hα₂_raw⟩ := α₂.prop
  obtain ⟨P₁⟩ := exists_compactChartPartitionOfUnity m₁ M₁ hK₁
  obtain ⟨P₂⟩ := exists_compactChartPartitionOfUnity m₂ M₂ hK₂
  let α₁C : CInfDifferentialForm m₁ M₁ (2 * m₁) := (cinfFormEquivReal m₁ M₁ (2 * m₁)).symm α₁.val
  let α₂C : CInfDifferentialForm m₂ M₂ (2 * m₂) := (cinfFormEquivReal m₂ M₂ (2 * m₂)).symm α₂.val
  have hα₁K : ∀ (e : OpenPartialHomeomorph M₁ (Fin m₁ → ℂ)) (he : e ∈ atlas (Fin m₁ → ℂ) M₁)
      (w : Fin m₁ → ℂ), w ∈ e.target → e.symm w ∉ K₁ → α₁C.inChart e he w = 0 :=
    fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hα₁_raw e he hw hnot
  have hα₂K : ∀ (e : OpenPartialHomeomorph M₂ (Fin m₂ → ℂ)) (he : e ∈ atlas (Fin m₂ → ℂ) M₂)
      (w : Fin m₂ → ℂ), w ∈ e.target → e.symm w ∉ K₂ → α₂C.inChart e he w = 0 :=
    fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hα₂_raw e he hw hnot
  rw [compactManifoldIntegral_eq_sum_of_partition hK₁ P₁ α₁ hα₁K,
    compactManifoldIntegral_eq_sum_of_partition hK₂ P₂ α₂ hα₂K]
  dsimp only [compactPartitionIntegral]
  rw [Finset.sum_mul_sum]
  let piece₁ (a : Fin P₁.count) : CInfDifferentialForm m₁ M₁ (2 * m₁) :=
    compactCInfSmul (P₁.func a) P₁.openHood K₁ P₁.isOpen_hood hK₁ P₁.subset_hood
      (P₁.contDiffOn_chart a) α₁C hα₁K
  let piece₂ (b : Fin P₂.count) : CInfDifferentialForm m₂ M₂ (2 * m₂) :=
    compactCInfSmul (P₂.func b) P₂.openHood K₂ P₂.isOpen_hood hK₂ P₂.subset_hood
      (P₂.contDiffOn_chart b) α₂C hα₂K
  have hα₁_sum : α₁C = ∑ a : Fin P₁.count, piece₁ a := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_sum]
      simp_rw [piece₁, compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ K₁
      · rw [P₁.sum_eq_one (e.symm w) (P₁.subset_hood hmem), Complex.ofReal_one, one_smul]
      · rw [hα₁K e he w hw hmem, smul_zero]
    · rw [CInfDifferentialForm.inChart_sum, α₁C.zero_outside e he w hw]
      symm; exact Finset.sum_eq_zero fun a _ ↦ (piece₁ a).zero_outside e he w hw
  have hα₂_sum : α₂C = ∑ b : Fin P₂.count, piece₂ b := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_sum]
      simp_rw [piece₂, compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ K₂
      · rw [P₂.sum_eq_one (e.symm w) (P₂.subset_hood hmem), Complex.ofReal_one, one_smul]
      · rw [hα₂K e he w hw hmem, smul_zero]
    · rw [CInfDifferentialForm.inChart_sum, α₂C.zero_outside e he w hw]
      symm; exact Finset.sum_eq_zero fun b _ ↦ (piece₂ b).zero_outside e he w hw
  let ω_ab (a : Fin P₁.count) (b : Fin P₂.count) :
      RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * (m₁ + m₂)) :=
    realCInfCastDeg (by omega : 2 * m₁ + 2 * m₂ = 2 * (m₁ + m₂))
      (Cohomology.realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂)
        (realCInfPullbackForm π₁ (2 * m₁) (cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a)))
        (realCInfPullbackForm π₂ (2 * m₂) (cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b))))
  have hω_ab_supp : ∀ a b,
      ∃ (K : Set (M₁ × M₂)), IsCompact K ∧
        K ⊆ (prodComplexChart (P₁.chart a) (P₂.chart b)).source ∧
        ∀ (e' : OpenPartialHomeomorph (M₁ × M₂) (Fin (m₁ + m₂) → ℂ))
          (he' : e' ∈ atlas (Fin (m₁ + m₂) → ℂ) (M₁ × M₂))
          (w : Fin (m₁ + m₂) → ℂ), w ∈ e'.target → e'.symm w ∉ K →
          (ω_ab a b).inChart e' he' w = 0 := by
    intro a b
    obtain ⟨L₁, hL₁_comp, hL₁_sub, hL₁_supp⟩ := P₁.supp_compact a
    obtain ⟨L₂, hL₂_comp, hL₂_sub, hL₂_supp⟩ := P₂.supp_compact b
    let K : Set (M₁ × M₂) := (K₁ ∩ L₁) ×ˢ (K₂ ∩ L₂)
    refine ⟨K, (hK₁.inter_right hL₁_comp.isClosed).prod (hK₂.inter_right hL₂_comp.isClosed), ?_, ?_⟩
    · rw [prodComplexChart_source]
      exact Set.prod_mono (Set.inter_subset_right.trans hL₁_sub)
        (Set.inter_subset_right.trans hL₂_sub)
    · intro e' he' w hwt hnotK
      have hcast0 : ∀ {r : ℕ} (hr : 2 * m₁ + 2 * m₂ = r)
          (η : RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₁ + 2 * m₂)),
          η.inChart e' he' w = 0 → (realCInfCastDeg hr η).inChart e' he' w = 0 := by
        rintro _ rfl η h0; exact h0
      refine hcast0 (by omega) _ ?_
      change altWedge
        ((realCInfPullbackForm π₁ (2 * m₁)
          (cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a))).inChart e' he' w)
        ((realCInfPullbackForm π₂ (2 * m₂)
          (cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b))).inChart e' he' w) = 0
      have hnot : (e'.symm w).1 ∉ K₁ ∩ L₁ ∨ (e'.symm w).2 ∉ K₂ ∩ L₂ := by
        by_contra h; push Not at h; exact hnotK ⟨h.1, h.2⟩
      rcases hnot with h1 | h2
      · let c₁ := chartAt (Fin m₁ → ℂ) (e'.symm w).1
        rw [realCInfPullbackForm_inChart_of_mem π₁ _ he' (chart_mem_atlas _ _) hwt
          (mem_chart_source _ _)]
        have hp10 : (piece₁ a).inChart c₁ (chart_mem_atlas _ _) (c₁ (e'.symm w).1) = 0 := by
          rw [compactCInfSmul_inChart_of_mem (c₁.map_source (mem_chart_source _ _)),
            c₁.left_inv (mem_chart_source _ _)]
          by_cases hk1 : (e'.symm w).1 ∈ K₁
          · have hl1 : (e'.symm w).1 ∉ L₁ := fun hl ↦ h1 ⟨hk1, hl⟩
            have h0 : P₁.func a (e'.symm w).1 = 0 := by by_contra hne; exact hl1 (hL₁_supp hne)
            rw [h0, Complex.ofReal_zero, zero_smul]
          · rw [hα₁K c₁ (chart_mem_atlas _ _) (c₁ (e'.symm w).1)
              (c₁.map_source (mem_chart_source _ _))
              (by rwa [c₁.left_inv (mem_chart_source _ _)]), smul_zero]
        have h0clm : (((cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a)).inChart c₁
            (chart_mem_atlas _ _) (c₁ (e'.symm w).1)).compContinuousLinearMap
            (fderiv ℝ (c₁ ∘ π₁.toFun ∘ e'.symm) w)) = 0 := by
          change ((piece₁ a).inChart c₁ (chart_mem_atlas _ _)
            (c₁ (e'.symm w).1)).compContinuousLinearMap _ = 0
          rw [hp10]; ext _; rfl
        change altWedge ((((cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a)).inChart c₁
            (chart_mem_atlas _ _) (c₁ (e'.symm w).1)).compContinuousLinearMap
            (fderiv ℝ (c₁ ∘ π₁.toFun ∘ e'.symm) w))) _ = 0
        rw [h0clm, altWedge_zero_left_form]
      · let c₂ := chartAt (Fin m₂ → ℂ) (e'.symm w).2
        rw [realCInfPullbackForm_inChart_of_mem π₂ _ he' (chart_mem_atlas _ _) hwt
          (mem_chart_source _ _)]
        have hp20 : (piece₂ b).inChart c₂ (chart_mem_atlas _ _) (c₂ (e'.symm w).2) = 0 := by
          rw [compactCInfSmul_inChart_of_mem (c₂.map_source (mem_chart_source _ _)),
            c₂.left_inv (mem_chart_source _ _)]
          by_cases hk2 : (e'.symm w).2 ∈ K₂
          · have hl2 : (e'.symm w).2 ∉ L₂ := fun hl ↦ h2 ⟨hk2, hl⟩
            have h0 : P₂.func b (e'.symm w).2 = 0 := by by_contra hne; exact hl2 (hL₂_supp hne)
            rw [h0, Complex.ofReal_zero, zero_smul]
          · rw [hα₂K c₂ (chart_mem_atlas _ _) (c₂ (e'.symm w).2)
              (c₂.map_source (mem_chart_source _ _))
              (by rwa [c₂.left_inv (mem_chart_source _ _)]), smul_zero]
        have h0clm : (((cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b)).inChart c₂
            (chart_mem_atlas _ _) (c₂ (e'.symm w).2)).compContinuousLinearMap
            (fderiv ℝ (c₂ ∘ π₂.toFun ∘ e'.symm) w)) = 0 := by
          change ((piece₂ b).inChart c₂ (chart_mem_atlas _ _)
            (c₂ (e'.symm w).2)).compContinuousLinearMap _ = 0
          rw [hp20]; ext _; rfl
        change altWedge _ ((((cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b)).inChart c₂
            (chart_mem_atlas _ _) (c₂ (e'.symm w).2)).compContinuousLinearMap
            (fderiv ℝ (c₂ ∘ π₂.toFun ∘ e'.symm) w))) = 0
        rw [h0clm, altWedge_zero_right_form]
  let ω_ab_c (a : Fin P₁.count) (b : Fin P₂.count) :
      CompactCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * (m₁ + m₂)) :=
    ⟨ω_ab a b, by
      obtain ⟨K, hK, _, hvan⟩ := hω_ab_supp a b
      refine ⟨K, hK, fun x hx e' he' hxe' ↦ ?_⟩
      exact hvan e' he' (e' x) (e'.map_source hxe') (by rwa [e'.left_inv hxe'])⟩
  have hsum_eq : (⟨ωProd, hω⟩ : CompactCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * (m₁ + m₂))) =
      ∑ a : Fin P₁.count, ∑ b : Fin P₂.count, ω_ab_c a b := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_sum]
    have hα₁_val : α₁.val = ∑ a : Fin P₁.count, cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a) := by
      have := congrArg (cinfFormEquivReal m₁ M₁ (2 * m₁)) hα₁_sum
      rw [LinearEquiv.apply_symm_apply, map_sum] at this
      exact this
    have hα₂_val : α₂.val = ∑ b : Fin P₂.count, cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b) := by
      have := congrArg (cinfFormEquivReal m₂ M₂ (2 * m₂)) hα₂_sum
      rw [LinearEquiv.apply_symm_apply, map_sum] at this
      exact this
    dsimp only [ωProd, ω_ab_c, ω_ab]
    rw [hα₁_val, hα₂_val, map_sum, map_sum]
    have hL : ∀ (s : Finset (Fin P₁.count))
        (F : Fin P₁.count → RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₁))
        (B : RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₂)),
        Cohomology.realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂) (∑ a ∈ s, F a) B =
          ∑ a ∈ s, Cohomology.realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂) (F a) B := by
      intro s F B
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        apply RealCInfForm.ext; intro e' he' w; exact altWedge_zero_left_form _
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        apply RealCInfForm.ext; intro e' he' w; exact altWedge_add_left _ _ _
    have hR : ∀ (s : Finset (Fin P₂.count))
        (A : RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₁))
        (G : Fin P₂.count → RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₂)),
        Cohomology.realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂) A (∑ b ∈ s, G b) =
          ∑ b ∈ s, Cohomology.realCInfWedge (m₁ + m₂) (M₁ × M₂) (2 * m₁) (2 * m₂) A (G b) := by
      intro s A G
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        apply RealCInfForm.ext; intro e' he' w; exact altWedge_zero_right_form _
      | cons b s hb ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        apply RealCInfForm.ext; intro e' he' w; exact altWedge_add_right _ _ _
    rw [hL, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hR, map_sum]
  rw [hsum_eq, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let e₁ := P₁.chart a
  let e₂ := P₂.chart b
  let eP := prodComplexChart e₁ e₂
  have heP : eP ∈ atlas (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) :=
    prodComplexChart_mem_atlas (P₁.chart_mem a) (P₂.chart_mem b)
  obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hω_ab_supp a b
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset heP (ω_ab_c a b)
    hK_comp hK_sub hK_van]
  dsimp only [chartIntegral]
  have hpt : ∀ w ∈ eP.target,
      ((cinfFormEquivReal (m₁ + m₂) (M₁ × M₂) (2 * (m₁ + m₂))).symm (ω_ab_c a b).val).inChart
        eP heP w (stdRealBasis (m₁ + m₂)) =
      (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE m₁ m₂).symm w).1 (stdRealBasis m₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b)
          ((finAppendCLE m₁ m₂).symm w).2 (stdRealBasis m₂) := by
    intro w hw
    have hw' := hw
    rw [prodComplexChart_target] at hw'
    have hw₁ : ((finAppendCLE m₁ m₂).symm w).1 ∈ e₁.target := hw'.1
    have hw₂ : ((finAppendCLE m₁ m₂).symm w).2 ∈ e₂.target := hw'.2
    have hpb₁ : (realCInfPullbackForm π₁ (2 * m₁)
        (cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a))).inChart eP heP w =
        ((piece₁ a).inChart e₁ (P₁.chart_mem a)
          ((finAppendCLE m₁ m₂).symm w).1).compContinuousLinearMap (finSplitProj₁ m₁ m₂) := by
      have hmem₁ : π₁.toFun (eP.symm w) ∈ e₁.source := e₁.map_target hw₁
      have h := realCInfPullbackForm_inChart_of_mem π₁
        (cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a)) heP (P₁.chart_mem a) hw hmem₁
      have hev : (e₁ ∘ π₁.toFun ∘ eP.symm) =ᶠ[𝓝 w] (finSplitProj₁ m₁ m₂) := by
        filter_upwards [eP.open_target.mem_nhds hw] with t ht
        rw [prodComplexChart_target] at ht
        change e₁ (e₁.symm ((finAppendCLE m₁ m₂).symm t).1) = ((finAppendCLE m₁ m₂).symm t).1
        exact e₁.right_inv ht.1
      have hfd : fderiv ℝ (e₁ ∘ π₁.toFun ∘ eP.symm) w = finSplitProj₁ m₁ m₂ := by
        rw [hev.fderiv_eq]; exact (finSplitProj₁ m₁ m₂).fderiv
      rw [h, hfd]
      have he1_eq : e₁ (π₁.toFun (eP.symm w)) = ((finAppendCLE m₁ m₂).symm w).1 :=
        e₁.right_inv hw₁
      rw [he1_eq]; rfl
    have hpb₂ : (realCInfPullbackForm π₂ (2 * m₂)
        (cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b))).inChart eP heP w =
        ((piece₂ b).inChart e₂ (P₂.chart_mem b)
          ((finAppendCLE m₁ m₂).symm w).2).compContinuousLinearMap (finSplitProj₂ m₁ m₂) := by
      have hmem₂ : π₂.toFun (eP.symm w) ∈ e₂.source := e₂.map_target hw₂
      have h := realCInfPullbackForm_inChart_of_mem π₂
        (cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b)) heP (P₂.chart_mem b) hw hmem₂
      have hev : (e₂ ∘ π₂.toFun ∘ eP.symm) =ᶠ[𝓝 w] (finSplitProj₂ m₁ m₂) := by
        filter_upwards [eP.open_target.mem_nhds hw] with t ht
        rw [prodComplexChart_target] at ht
        change e₂ (e₂.symm ((finAppendCLE m₁ m₂).symm t).2) = ((finAppendCLE m₁ m₂).symm t).2
        exact e₂.right_inv ht.2
      have hfd : fderiv ℝ (e₂ ∘ π₂.toFun ∘ eP.symm) w = finSplitProj₂ m₁ m₂ := by
        rw [hev.fderiv_eq]; exact (finSplitProj₂ m₁ m₂).fderiv
      rw [h, hfd]
      have he2_eq : e₂ (π₂.toFun (eP.symm w)) = ((finAppendCLE m₁ m₂).symm w).2 :=
        e₂.right_inv hw₂
      rw [he2_eq]; rfl
    have hcast_ev : ∀ {r : ℕ} (hr : 2 * m₁ + 2 * m₂ = r)
        (η : RealCInfForm (Fin (m₁ + m₂) → ℂ) (M₁ × M₂) (2 * m₁ + 2 * m₂))
        (u : Fin r → Fin (m₁ + m₂) → ℂ),
        (realCInfCastDeg hr η).inChart eP heP w u = η.inChart eP heP w (u ∘ finCongr hr) := by
      rintro _ rfl η u; rfl
    change (ω_ab a b).inChart eP heP w (stdRealBasis (m₁ + m₂)) = _
    dsimp only [ω_ab]
    rw [hcast_ev]
    change altWedge
      ((realCInfPullbackForm π₁ (2 * m₁)
        (cinfFormEquivReal m₁ M₁ (2 * m₁) (piece₁ a))).inChart eP heP w)
      ((realCInfPullbackForm π₂ (2 * m₂)
        (cinfFormEquivReal m₂ M₂ (2 * m₂) (piece₂ b))).inChart eP heP w)
      (stdRealBasis (m₁ + m₂) ∘ finCongr (by omega : 2 * m₁ + 2 * m₂ = 2 * (m₁ + m₂))) = _
    rw [hpb₁, hpb₂]
    exact altWedge_prod_stdRealBasis _ _
  rw [MeasureTheory.setIntegral_congr_fun eP.open_target.measurableSet hpt]
  have htgt : eP.target = (finAppendCLE m₁ m₂).symm ⁻¹' (e₁.target ×ˢ e₂.target) :=
    prodComplexChart_target e₁ e₂
  rw [htgt]
  have heq_img :
      (∫ w in (finAppendCLE m₁ m₂).symm ⁻¹' (e₁.target ×ˢ e₂.target),
        (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE m₁ m₂).symm w).1 (stdRealBasis m₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) ((finAppendCLE m₁ m₂).symm w).2 (stdRealBasis m₂)) =
      ∫ p in e₁.target ×ˢ e₂.target,
        (piece₁ a).inChart e₁ (P₁.chart_mem a) p.1 (stdRealBasis m₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) p.2 (stdRealBasis m₂) ∂(volume.prod volume) := by
    have hcomp := (measurePreserving_finAppendCLE m₁ m₂).setIntegral_preimage_emb
      (finAppendCLE m₁ m₂).toHomeomorph.measurableEmbedding
      (fun w ↦
        (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE m₁ m₂).symm w).1 (stdRealBasis m₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) ((finAppendCLE m₁ m₂).symm w).2 (stdRealBasis m₂))
      ((finAppendCLE m₁ m₂).symm ⁻¹' (e₁.target ×ˢ e₂.target))
    have hpre_eq : finAppendCLE m₁ m₂ ⁻¹' ((finAppendCLE m₁ m₂).symm ⁻¹' (e₁.target ×ˢ e₂.target)) =
        e₁.target ×ˢ e₂.target := by ext p; simp
    rw [hpre_eq] at hcomp
    simpa using hcomp.symm
  rw [heq_img]
  exact MeasureTheory.setIntegral_prod_mul
    (fun x ↦ (piece₁ a).inChart e₁ (P₁.chart_mem a) x (stdRealBasis m₁))
    (fun y ↦ (piece₂ b).inChart e₂ (P₂.chart_mem b) y (stdRealBasis m₂))
    e₁.target e₂.target

/-- Helper: dimension-cast wrapper for `compactManifoldIntegral_pullback_eq_of_biholomorphism`
when `n₁ = n₂` (e.g. `(d₁ - p) + (d₂ - q) = (d₁ + d₂) - (p + q)`). -/
private lemma compactManifoldIntegral_pullback_eq_of_biholomorphism_cast
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    [T2Space M₂] :
    letI := isManifold_real_infty n₁ M₁
    letI := isManifold_real_infty n₂ M₂
    ∀ (f : RealSmoothMap (Fin n₁ → ℂ) (Fin n₂ → ℂ) M₁ M₂)
      (f_inv : RealSmoothMap (Fin n₂ → ℂ) (Fin n₁ → ℂ) M₂ M₁)
      (_hleft : ∀ x, f_inv.toFun (f.toFun x) = x)
      (_hright : ∀ y, f.toFun (f_inv.toFun y) = y)
      (_hholo : ∀ (e₁ : OpenPartialHomeomorph M₁ (Fin n₁ → ℂ)) (_he₁ : e₁ ∈ atlas (Fin n₁ → ℂ) M₁)
        (e₂ : OpenPartialHomeomorph M₂ (Fin n₂ → ℂ)) (_he₂ : e₂ ∈ atlas (Fin n₂ → ℂ) M₂)
        (w : Fin n₁ → ℂ), w ∈ e₁.target → f.toFun (e₁.symm w) ∈ e₂.source →
          DifferentiableAt ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w)
      (α : CompactCInfForm (Fin n₂ → ℂ) M₂ (2 * n₂))
      (hmem : realFormCastDeg (by omega : 2 * n₂ = 2 * n₁) (realCInfPullbackForm f (2 * n₂) α.val) ∈
        CompactCInfForm (Fin n₁ → ℂ) M₁ (2 * n₁)),
      compactManifoldIntegral n₁ M₁
        ⟨realFormCastDeg (by omega : 2 * n₂ = 2 * n₁) (realCInfPullbackForm f (2 * n₂) α.val),
          hmem⟩ =
        compactManifoldIntegral n₂ M₂ α := by
  subst hn
  let _ := isManifold_real_infty n₁ M₁
  let _ := isManifold_real_infty n₁ M₂
  intro f f_inv hleft hright hholo α hmem
  exact compactManifoldIntegral_pullback_eq_of_biholomorphism f f_inv hleft hright hholo α

/-- Helper: `subvarietySmoothIntegral η hη 0 = 0`. -/
private lemma subvarietySmoothIntegral_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    subvarietySmoothIntegral (d := d) (toSpecC := toSpecC) η hη 0 = 0 := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  have h0 := subvarietySmoothIntegral_eq_compactManifoldIntegral (toSpecC := toSpecC) η hη
    (0 : CompactCInfForm (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (2 * (d - p)))
  rw [map_zero] at h0
  exact h0

/-- Helper: lifting a `CInfDeRhamCohomology` class off a Zariski-closed `Y` of codim `≥ c` yields
a closed global `C^∞` form `α_ext` whose class equals the original class AND which equals the
extension-by-zero of a compactly supported form `β` on `U = X(ℂ) \ Y(ℂ)`. -/
private lemma exists_closed_extZero_rep_compl_zariskiClosed
    {X : Scheme.{u}} {d c k : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY_closed : IsClosed Y) (hY_codim : ∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y)
    (U : Opens (ComplexPoints toSpecC))
    (hU : (U : Set (ComplexPoints toSpecC)) = {x | x.toSchemePoint ∉ Y})
    (hk : k ≤ 2 * d) (hkc : k < 2 * c)
    (cls : letI := smoothProjectiveChartedSpace d toSpecC
           letI := smoothProjectiveIsManifold d toSpecC
           CInfDeRhamCohomology d (ComplexPoints toSpecC) (2 * d - k)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∃ (β : CompactCInfForm (Fin d → ℂ) U (2 * d - k))
      (hext_cl : cinfExtDeriv d (ComplexPoints toSpecC) (2 * d - k)
        ((cinfFormEquivReal d (ComplexPoints toSpecC) (2 * d - k)).symm
          (compactCInfExtendByZeroForm (Fin d → ℂ) U (2 * d - k) β).val) = 0),
      cinfDeRhamClass ((cinfFormEquivReal d (ComplexPoints toSpecC) (2 * d - k)).symm
        (compactCInfExtendByZeroForm (Fin d → ℂ) U (2 * d - k) β).val) hext_cl = cls := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  obtain ⟨γ_coh, hγ_coh⟩ := exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
    (d := d) (c := c) (k := k) (toSpecC := toSpecC) Y hY_closed hY_codim U hU hk hkc cls
  obtain ⟨⟨β, hβ_cl⟩, hβ_mk⟩ := Submodule.Quotient.mk_surjective _ γ_coh
  have hext_r_cl : realCInfExtDeriv (Fin d → ℂ) M (2 * d - k)
      (compactCInfExtendByZeroForm (Fin d → ℂ) U (2 * d - k) β).val = 0 := by
    have h1 := congrArg Subtype.val
      (compactCInfExtDeriv_extendByZeroForm (E := Fin d → ℂ) U β)
    have h2 : (compactCInfExtDeriv (Fin d → ℂ) U (2 * d - k) β) = 0 := hβ_cl
    rw [h2, map_zero] at h1
    exact h1
  have hext_cl : cinfExtDeriv d M (2 * d - k)
      ((cinfFormEquivReal d M (2 * d - k)).symm
        (compactCInfExtendByZeroForm (Fin d → ℂ) U (2 * d - k) β).val) = 0 := by
    apply (cinfFormEquivReal d M (2 * d - k + 1)).injective
    rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply, map_zero]
    exact hext_r_cl
  refine ⟨β, hext_cl, ?_⟩
  apply (cinfDeRhamEquivReal d M (2 * d - k)).injective
  rw [← hγ_coh, ← hβ_mk]
  rfl

/-- Helper: every `CInfDeRhamCohomology` class has a closed `C^∞` form representative. -/
private lemma exists_cinfDeRhamClass_rep {d k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (x : CInfDeRhamCohomology d M k) :
    ∃ (γ : CInfDifferentialForm d M k) (hγ : cinfExtDeriv d M k γ = 0),
      cinfDeRhamClass γ hγ = x := by
  obtain ⟨⟨γ, hγ⟩, h⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨γ, hγ, h⟩

set_option maxHeartbeats 600000 in
-- Smooth-locus biholomorphism and compact-support Fubini proof uses rich charted-space coercions.
private lemma subvarietySmoothIntegral_prod_wedge_eq_mul {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (η₁ : X) (hη₁ : Order.coheight η₁ = (p : ℕ∞))
    (η₂ : Y) (hη₂ : Order.coheight η₂ = (q : ℕ∞))
    (hp : p ≤ d₁) (hq : q ≤ d₂) :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := isManifold_real_infty d₁ (ComplexPoints toSpecX)
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    letI := isManifold_real_infty d₂ (ComplexPoints toSpecY)
    let toSpecXY := fiberProdToSpecC toSpecX toSpecY
    letI := smoothProjectiveChartedSpace (d₁ + d₂) toSpecXY
    letI := smoothProjectiveIsManifold (d₁ + d₂) toSpecXY
    letI := isManifold_real_infty (d₁ + d₂) (ComplexPoints toSpecXY)
    let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
    let hη₁₂ : Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞) :=
      (subvarietyProd_coheight_and_smoothLocus (d₁ := d₁) (d₂ := d₂) η₁ hη₁ η₂ hη₂).1
    let U₁ := subvarietySmoothAmbientOpen (d := d₁) toSpecX η₁
    let U₂ := subvarietySmoothAmbientOpen (d := d₂) toSpecY η₂
    let pr₁H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
      (toSpecX := toSpecXY) (toSpecY := toSpecX) (fiberProdFst toSpecX toSpecY) rfl
    let pr₂H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
      (toSpecX := toSpecXY) (toSpecY := toSpecY) (fiberProdSnd toSpecX toSpecY)
      (fiberProdSnd_comm toSpecX toSpecY)
    ∀ (β₁ : CompactCInfForm (Fin d₁ → ℂ) U₁ (2 * d₁ - 2 * p))
      (β₂ : CompactCInfForm (Fin d₂ → ℂ) U₂ (2 * d₂ - 2 * q)),
    let γ₁ := (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p)).symm
      (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ (2 * d₁ - 2 * p) β₁).val
    let γ₂ := (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q)).symm
      (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ (2 * d₂ - 2 * q) β₂).val
    let γW := cinfFormCastDeg (by omega : (2 * d₁ - 2 * p) + (2 * d₂ - 2 * q) =
        2 * (d₁ + d₂) - 2 * (p + q))
      (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * d₁ - 2 * p) (2 * d₂ - 2 * q)
        (holomorphic_cinfPullbackForm pr₁H (2 * d₁ - 2 * p) γ₁)
        (holomorphic_cinfPullbackForm pr₂H (2 * d₂ - 2 * q) γ₂))
    subvarietySmoothIntegral η₁₂ hη₁₂
      (subvarietySmoothPullbackForm η₁₂ hη₁₂ (2 * ((d₁ + d₂) - (p + q)))
        (realCInfCastDeg (by omega : 2 * (d₁ + d₂) - 2 * (p + q) = 2 * ((d₁ + d₂) - (p + q)))
          (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY)
            (2 * (d₁ + d₂) - 2 * (p + q)) γW))) =
    subvarietySmoothIntegral η₁ hη₁
      (subvarietySmoothPullbackForm η₁ hη₁ (2 * (d₁ - p))
        (realCInfCastDeg (by omega : 2 * d₁ - 2 * p = 2 * (d₁ - p))
          (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p) γ₁))) *
    subvarietySmoothIntegral η₂ hη₂
      (subvarietySmoothPullbackForm η₂ hη₂ (2 * (d₂ - q))
        (realCInfCastDeg (by omega : 2 * d₂ - 2 * q = 2 * (d₂ - q))
          (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q) γ₂))) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
  intro toSpecXY η₁₂ hη₁₂ U₁ U₂ pr₁H pr₂H β₁ β₂ γ₁ γ₂ γW
  let k_rem : ℕ := 2 * (d₁ + d₂) - 2 * (p + q)
  have hgeom := subvarietyProd_coheight_and_smoothLocus (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ hη₁ η₂ hη₂
  -- Now match `∫_{(Z₁₂)_reg} ι₁₂^* γW = (∫_{(Z₁)_reg} ι₁^* γ₁) * (∫_{(Z₂)_reg} ι₂^* γ₂)`
  -- via `O ⊆ (Z₁₂)_reg(ℂ)` biholomorphic to `(Z₁)_reg(ℂ) × (Z₂)_reg(ℂ)` + compact Fubini!
  let _ := subvarietySmoothChartedSpace d₁ p toSpecX η₁ hη₁
  let _ := subvarietySmoothIsManifold d₁ p toSpecX η₁ hη₁
  let _ := isManifold_real_infty (d₁ - p)
    (subvarietySmoothComplexPoints (toSpecC := toSpecX) η₁)
  let _ := subvarietySmoothChartedSpace d₂ q toSpecY η₂ hη₂
  let _ := subvarietySmoothIsManifold d₂ q toSpecY η₂ hη₂
  let _ := isManifold_real_infty (d₂ - q)
    (subvarietySmoothComplexPoints (toSpecC := toSpecY) η₂)
  let _ := subvarietySmoothChartedSpace (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
  let _ := subvarietySmoothIsManifold (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
  let _ := isManifold_real_infty ((d₁ + d₂) - (p + q))
    (subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂)
  let Z₁reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) η₁
  let Z₂reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η₂
  let Z₁₂reg := subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂
  let _ := prodComplexChartedSpace (d₁ - p) (d₂ - q) Z₁reg Z₂reg
  let _ := prodComplexIsManifold (d₁ - p) (d₂ - q) Z₁reg Z₂reg
  let _ := isManifold_real_infty ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
  let Φ := complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
  -- Cast compact forms `β₁, β₂` to degrees `2(d₁ - p)` and `2(d₂ - q)`:
  let β₁c : CompactCInfForm (Fin d₁ → ℂ) U₁ (2 * (d₁ - p)) :=
    ⟨realFormCastDeg (by omega : 2 * d₁ - 2 * p = 2 * (d₁ - p)) β₁.val, by
      obtain ⟨K, hK, hvan⟩ := β₁.prop
      refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
      have h0 : ∀ {r : ℕ} (hr : 2 * d₁ - 2 * p = r)
          (η : RealCInfForm (Fin d₁ → ℂ) U₁ (2 * d₁ - 2 * p)),
          η.inChart e he (e x) = 0 → (realFormCastDeg hr η).inChart e he (e x) = 0 := by
        rintro _ rfl η h; exact h
      exact h0 _ _ (hvan x hx e he hxe)⟩
  let β₂c : CompactCInfForm (Fin d₂ → ℂ) U₂ (2 * (d₂ - q)) :=
    ⟨realFormCastDeg (by omega : 2 * d₂ - 2 * q = 2 * (d₂ - q)) β₂.val, by
      obtain ⟨K, hK, hvan⟩ := β₂.prop
      refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
      have h0 : ∀ {r : ℕ} (hr : 2 * d₂ - 2 * q = r)
          (η : RealCInfForm (Fin d₂ → ℂ) U₂ (2 * d₂ - 2 * q)),
          η.inChart e he (e x) = 0 → (realFormCastDeg hr η).inChart e he (e x) = 0 := by
        rintro _ rfl η h; exact h
      exact h0 _ _ (hvan x hx e he hxe)⟩
  let pb₁ : CompactCInfForm (Fin (d₁ - p) → ℂ) Z₁reg (2 * (d₁ - p)) :=
    subvarietySmoothPullbackCompactForm η₁ hη₁ (2 * (d₁ - p)) β₁c
  let pb₂ : CompactCInfForm (Fin (d₂ - q) → ℂ) Z₂reg (2 * (d₂ - q)) :=
    subvarietySmoothPullbackCompactForm η₂ hη₂ (2 * (d₂ - q)) β₂c
  have hpb₁_eq : subvarietySmoothPullbackForm η₁ hη₁ (2 * (d₁ - p))
      (realCInfCastDeg (by omega : 2 * d₁ - 2 * p = 2 * (d₁ - p))
        (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p) γ₁)) = pb₁.val := by
    dsimp only [pb₁, γ₁]
    rw [LinearEquiv.apply_symm_apply]
    have hext_cast : ∀ {a₁ a₂ : ℕ} (ha' : a₁ = a₂)
        (u : CompactCInfForm (Fin d₁ → ℂ) U₁ a₁)
        (hu : realFormCastDeg ha' u.val ∈ CompactCInfForm (Fin d₁ → ℂ) U₁ a₂),
        realCInfCastDeg ha' (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ a₁ u).val =
        (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ a₂
          ⟨realFormCastDeg ha' u.val, hu⟩).val := by
      rintro a₁ _ rfl u hu; rfl
    rw [hext_cast (by omega) β₁ β₁c.prop]
    exact subvarietySmoothPullbackForm_compactCInfExtendByZeroForm η₁ hη₁ (2 * (d₁ - p)) β₁c
  have hpb₂_eq : subvarietySmoothPullbackForm η₂ hη₂ (2 * (d₂ - q))
      (realCInfCastDeg (by omega : 2 * d₂ - 2 * q = 2 * (d₂ - q))
        (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q) γ₂)) = pb₂.val := by
    dsimp only [pb₂, γ₂]
    rw [LinearEquiv.apply_symm_apply]
    have hext_cast : ∀ {a₁ a₂ : ℕ} (ha' : a₁ = a₂)
        (u : CompactCInfForm (Fin d₂ → ℂ) U₂ a₁)
        (hu : realFormCastDeg ha' u.val ∈ CompactCInfForm (Fin d₂ → ℂ) U₂ a₂),
        realCInfCastDeg ha' (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ a₁ u).val =
        (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ a₂
          ⟨realFormCastDeg ha' u.val, hu⟩).val := by
      rintro a₁ _ rfl u hu; rfl
    rw [hext_cast (by omega) β₂ β₂c.prop]
    exact subvarietySmoothPullbackForm_compactCInfExtendByZeroForm η₂ hη₂ (2 * (d₂ - q)) β₂c
  rw [hpb₁_eq, hpb₂_eq,
    subvarietySmoothIntegral_eq_compactManifoldIntegral η₁ hη₁ pb₁,
    subvarietySmoothIntegral_eq_compactManifoldIntegral η₂ hη₂ pb₂]
  -- Open subset `O := {w ∈ Z₁₂reg | (Φ w).1 ∈ Z₁reg ∧ (Φ w).2 ∈ Z₂reg} ⊆ Z₁₂reg`:
  let Oset : Set Z₁₂reg :=
    Set.ofPred fun w : Z₁₂reg ↦ (Φ w.val).1 ∈ Z₁reg ∧ (Φ w.val).2 ∈ Z₂reg
  have hO_open : IsOpen Oset := by
    have hEq : Oset =
        (fun w : Z₁₂reg ↦ (Φ w.val).1) ⁻¹'
          (subvarietySingComplexPoints (toSpecC := toSpecX) η₁)ᶜ ∩
        (fun w : Z₁₂reg ↦ (Φ w.val).2) ⁻¹'
          (subvarietySingComplexPoints (toSpecC := toSpecY) η₂)ᶜ := by
      ext w; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.2, h2.2⟩
      · rintro ⟨h1, h2⟩
        have hmem := (hgeom.2.1 w.val).mp w.prop.1
        exact ⟨⟨hmem.1, h1⟩, ⟨hmem.2, h2⟩⟩
    rw [hEq]
    exact ((isClosed_subvarietySingComplexPoints (toSpecC := toSpecX) η₁).isOpen_compl.preimage
        (continuous_fst.comp (Φ.continuous.comp continuous_subtypeVal))).inter
      ((isClosed_subvarietySingComplexPoints (toSpecC := toSpecY) η₂).isOpen_compl.preimage
        (continuous_snd.comp (Φ.continuous.comp continuous_subtypeVal)))
  let O : Opens Z₁₂reg := ⟨Oset, hO_open⟩
  -- Build the biholomorphic `RealSmoothMap`s `ψ : Z₁reg × Z₂reg ≃ O`:
  let ψFun : Z₁reg × Z₂reg → O := fun p ↦
    ⟨⟨Φ.symm (p.1.val, p.2.val),
      hgeom.2.2 (Φ.symm (p.1.val, p.2.val))
        (by rw [Φ.apply_symm_apply]; exact p.1.prop)
        (by rw [Φ.apply_symm_apply]; exact p.2.prop)⟩,
      ⟨by rw [Φ.apply_symm_apply]; exact p.1.prop,
       by rw [Φ.apply_symm_apply]; exact p.2.prop⟩⟩
  let ψInvFun : O → Z₁reg × Z₂reg := fun w ↦
    (⟨(Φ w.val.val).1, w.prop.1⟩, ⟨(Φ w.val.val).2, w.prop.2⟩)
  have hψ_cont : Continuous ψFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (Φ.symm.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))) _) _
  have hψInv_cont : Continuous ψInvFun :=
    (Continuous.subtype_mk (continuous_fst.comp (Φ.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))) _).prodMk
    (Continuous.subtype_mk (continuous_snd.comp (Φ.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))) _)
  have hψ_holo : ∀ (eP : OpenPartialHomeomorph (Z₁reg × Z₂reg) (Fin ((d₁ - p) + (d₂ - q)) → ℂ))
      (_heP : eP ∈ atlas (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg))
      (eO : OpenPartialHomeomorph O (Fin ((d₁ + d₂) - (p + q)) → ℂ))
      (_heO : eO ∈ atlas (Fin ((d₁ + d₂) - (p + q)) → ℂ) O)
      (w : Fin ((d₁ - p) + (d₂ - q)) → ℂ),
      w ∈ eP.target → ψFun (eP.symm w) ∈ eO.source →
        ContDiffAt ℂ ω (eO ∘ ψFun ∘ eP.symm) w := by
    intro eP heP eO heO w hw hmemO
    rcases heP with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rcases heO with ⟨_, ⟨xO, rfl⟩, rfl⟩
    have heZ := chart_mem_atlas (Fin ((d₁ + d₂) - (p + q)) → ℂ) xO.val
    rcases heZ with ⟨z₀, Φ₁₂, hz₀_eq⟩
    rw [hz₀_eq] at hmemO ⊢
    have hw' := hw
    rw [prodComplexChart_target] at hw'
    let p₀ := (prodComplexChart e₁ e₂).symm w
    let z₁₂ := (ψFun p₀).val
    have hz₁₂_src : z₁₂.val ∈ Φ₁₂.toOpenPartialHomeomorph.source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hmemO
      exact hmemO
    let hι₁_hol := (subvarietySmoothHolomorphicInclusion (d := d₁) (p := p)
      (toSpecC := toSpecX) η₁ hη₁).toHolomorphicMap
    let hι₂_hol := (subvarietySmoothHolomorphicInclusion (d := d₂) (p := q)
      (toSpecC := toSpecY) η₂ hη₂).toHolomorphicMap
    let cX := chartAt (Fin d₁ → ℂ) p₀.1.val
    let cY := chartAt (Fin d₂ → ℂ) p₀.2.val
    let cXY := chartAt (Fin (d₁ + d₂) → ℂ) z₁₂.val
    have hcd₁ : ContDiffAt ℂ ω (cX ∘ hι₁_hol.toFun ∘ e₁.symm)
        ((finAppendCLE (d₁ - p) (d₂ - q)).symm w).1 := by
      have h1 := hι₁_hol.contDiffOn_inCharts he₁ (chart_mem_atlas (Fin d₁ → ℂ) p₀.1.val)
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (hι₁_hol.toFun ⁻¹' cX.source)) :=
        e₁.isOpen_inter_preimage_symm (cX.open_source.preimage hι₁_hol.contMDiff.continuous)
      exact h1.contDiffAt (hopen.mem_nhds ⟨hw'.1, mem_chart_source (Fin d₁ → ℂ) p₀.1.val⟩)
    have hcd₂ : ContDiffAt ℂ ω (cY ∘ hι₂_hol.toFun ∘ e₂.symm)
        ((finAppendCLE (d₁ - p) (d₂ - q)).symm w).2 := by
      have h2 := hι₂_hol.contDiffOn_inCharts he₂ (chart_mem_atlas (Fin d₂ → ℂ) p₀.2.val)
      have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (hι₂_hol.toFun ⁻¹' cY.source)) :=
        e₂.isOpen_inter_preimage_symm (cY.open_source.preimage hι₂_hol.contMDiff.continuous)
      exact h2.contDiffAt (hopen.mem_nhds ⟨hw'.2, mem_chart_source (Fin d₂ → ℂ) p₀.2.val⟩)
    have hcd_Φinv : ContDiffAt ℂ ω (cXY ∘ Φ.symm ∘ (prodComplexChart cX cY).symm)
        (finAppendCLE d₁ d₂ (cX p₀.1.val, cY p₀.2.val)) := by
      have h3 := complexPointsFiberProdHomeo_symm_contDiffOn (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (prodComplexChart cX cY)
        (prodComplexChart_mem_atlas (chart_mem_atlas _ _) (chart_mem_atlas _ _))
        cXY (chart_mem_atlas _ _)
      have hopen := (prodComplexChart cX cY).isOpen_inter_preimage_symm
        (cXY.open_source.preimage Φ.symm.continuous)
      have hmemP : finAppendCLE d₁ d₂ (cX p₀.1.val, cY p₀.2.val) ∈
          (prodComplexChart cX cY).target := by
        rw [prodComplexChart_target]
        simpa using ⟨cX.map_source (mem_chart_source _ _), cY.map_source (mem_chart_source _ _)⟩
      have hsymP : (prodComplexChart cX cY).symm
          (finAppendCLE d₁ d₂ (cX p₀.1.val, cY p₀.2.val)) =
          (p₀.1.val, p₀.2.val) := by
        rw [prodComplexChart_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
          cX.left_inv (mem_chart_source _ _), cY.left_inv (mem_chart_source _ _)]
      exact h3.contDiffAt (hopen.mem_nhds ⟨hmemP, by
        change Φ.symm _ ∈ cXY.source; rw [hsymP]; exact mem_chart_source _ _⟩)
    have hcd_Φ12 : ContDiffAt ℂ ω (Prod.fst ∘ Φ₁₂.toOpenPartialHomeomorph ∘ cXY.symm)
        (cXY z₁₂.val) := by
      have hmd := Φ₁₂.contMDiffOn_toFun.contMDiffAt
        (Φ₁₂.toOpenPartialHomeomorph.open_source.mem_nhds hz₁₂_src)
      have h4 := (contMDiffAt_iff.mp hmd).2
      have h4' : ContDiffAt ℂ ω (Φ₁₂.toOpenPartialHomeomorph ∘ cXY.symm) (cXY z₁₂.val) := by
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using h4
      exact contDiffAt_fst.comp (cXY z₁₂.val) h4'
    let g : (Fin ((d₁ - p) + (d₂ - q)) → ℂ) → (Fin (d₁ + d₂) → ℂ) := fun t ↦
      finAppendCLE d₁ d₂
        (cX (hι₁_hol.toFun (e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1)),
         cY (hι₂_hol.toFun (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2)))
    have hg_cd : ContDiffAt ℂ ω g w := by
      have hg₁ : ContDiffAt ℂ ω
          ((cX ∘ hι₁_hol.toFun ∘ e₁.symm) ∘
            (Prod.fst ∘ (finAppendCLE (d₁ - p) (d₂ - q)).symm)) w :=
        ContDiffAt.comp (g := cX ∘ hι₁_hol.toFun ∘ e₁.symm)
          (f := Prod.fst ∘ (finAppendCLE (d₁ - p) (d₂ - q)).symm) w hcd₁
          (contDiffAt_fst.comp w (finAppendCLE (d₁ - p) (d₂ - q)).symm.contDiff.contDiffAt)
      have hg₂ : ContDiffAt ℂ ω
          ((cY ∘ hι₂_hol.toFun ∘ e₂.symm) ∘
            (Prod.snd ∘ (finAppendCLE (d₁ - p) (d₂ - q)).symm)) w :=
        ContDiffAt.comp (g := cY ∘ hι₂_hol.toFun ∘ e₂.symm)
          (f := Prod.snd ∘ (finAppendCLE (d₁ - p) (d₂ - q)).symm) w hcd₂
          (contDiffAt_snd.comp w (finAppendCLE (d₁ - p) (d₂ - q)).symm.contDiff.contDiffAt)
      exact (finAppendCLE d₁ d₂).contDiff.contDiffAt.comp w (hg₁.prodMk hg₂)
    have hcomp_cd : ContDiffAt ℂ ω
        ((Prod.fst ∘ Φ₁₂.toOpenPartialHomeomorph ∘ cXY.symm) ∘
          (cXY ∘ Φ.symm ∘ (prodComplexChart cX cY).symm) ∘ g) w := by
      have hgw : (cXY ∘ Φ.symm ∘ (prodComplexChart cX cY).symm) (g w) = cXY z₁₂.val := by
        change cXY (Φ.symm ((prodComplexChart cX cY).symm
          (finAppendCLE d₁ d₂ (cX p₀.1.val, cY p₀.2.val)))) = cXY z₁₂.val
        rw [prodComplexChart_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
          cX.left_inv (mem_chart_source _ _), cY.left_inv (mem_chart_source _ _)]
      exact (ContDiffAt.comp (g := Prod.fst ∘ Φ₁₂.toOpenPartialHomeomorph ∘ cXY.symm)
        (f := cXY ∘ Φ.symm ∘ (prodComplexChart cX cY).symm) (g w) (hgw ▸ hcd_Φ12) hcd_Φinv).comp
        w hg_cd
    have hev : ((subvarietySmoothTangentialChart z₀.prop Φ₁₂).subtypeRestr ⟨xO⟩ ∘ ψFun ∘
          (prodComplexChart e₁ e₂).symm) =ᶠ[𝓝 w]
        ((Prod.fst ∘ Φ₁₂.toOpenPartialHomeomorph ∘ cXY.symm) ∘
          (cXY ∘ Φ.symm ∘ (prodComplexChart cX cY).symm) ∘ g) := by
      have hU_open : IsOpen ((prodComplexChart e₁ e₂).target ∩
          (prodComplexChart e₁ e₂).symm ⁻¹'
            ((fun p : Z₁reg × Z₂reg ↦ p.1.val) ⁻¹' cX.source ∩
             (fun p : Z₁reg × Z₂reg ↦ p.2.val) ⁻¹' cY.source ∩
             (fun p : Z₁reg × Z₂reg ↦ Φ.symm (p.1.val, p.2.val)) ⁻¹' cXY.source)) :=
        (prodComplexChart e₁ e₂).isOpen_inter_preimage_symm
          (((cX.open_source.preimage (continuous_subtypeVal.comp continuous_fst)).inter
            (cY.open_source.preimage (continuous_subtypeVal.comp continuous_snd))).inter
            (cXY.open_source.preimage (Φ.symm.continuous.comp
              ((continuous_subtypeVal.comp continuous_fst).prodMk
                (continuous_subtypeVal.comp continuous_snd)))))
      have hw_in : w ∈ (prodComplexChart e₁ e₂).target ∩
          (prodComplexChart e₁ e₂).symm ⁻¹'
            ((fun p : Z₁reg × Z₂reg ↦ p.1.val) ⁻¹' cX.source ∩
             (fun p : Z₁reg × Z₂reg ↦ p.2.val) ⁻¹' cY.source ∩
             (fun p : Z₁reg × Z₂reg ↦ Φ.symm (p.1.val, p.2.val)) ⁻¹' cXY.source) :=
        ⟨hw, ⟨⟨mem_chart_source (Fin d₁ → ℂ) p₀.1.val, mem_chart_source (Fin d₂ → ℂ) p₀.2.val⟩,
          mem_chart_source (Fin (d₁ + d₂) → ℂ) z₁₂.val⟩⟩
      filter_upwards [hU_open.mem_nhds hw_in] with t ht
      have ht1 : (e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1).val ∈ cX.source :=
        ht.2.1.1
      have ht2 : (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2).val ∈ cY.source :=
        ht.2.1.2
      have ht12 : Φ.symm ((e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1).val,
          (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2).val) ∈ cXY.source := ht.2.2
      have hsym_g : (prodComplexChart cX cY).symm (g t) =
          ((e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1).val,
           (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2).val) := by
        rw [prodComplexChart_symm_apply]
        dsimp only [g]
        rw [ContinuousLinearEquiv.symm_apply_apply]
        change (cX.symm (cX (e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1).val),
          cY.symm (cY (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2).val)) = _
        rw [cX.left_inv ht1, cY.left_inv ht2]
      change (Φ₁₂.toOpenPartialHomeomorph
        (Φ.symm ((e₁.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).1).val,
          (e₂.symm ((finAppendCLE (d₁ - p) (d₂ - q)).symm t).2).val))).1 =
        (Φ₁₂.toOpenPartialHomeomorph
          (cXY.symm (cXY (Φ.symm ((prodComplexChart cX cY).symm (g t)))))).1
      rw [hsym_g, cXY.left_inv ht12]
    exact hcomp_cd.congr_of_eventuallyEq hev
  have hψInv_holo : ∀ (eO : OpenPartialHomeomorph O (Fin ((d₁ + d₂) - (p + q)) → ℂ))
      (_heO : eO ∈ atlas (Fin ((d₁ + d₂) - (p + q)) → ℂ) O)
      (eP : OpenPartialHomeomorph (Z₁reg × Z₂reg) (Fin ((d₁ - p) + (d₂ - q)) → ℂ))
      (_heP : eP ∈ atlas (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg))
      (w : Fin ((d₁ + d₂) - (p + q)) → ℂ),
      w ∈ eO.target → ψInvFun (eO.symm w) ∈ eP.source →
        ContDiffAt ℂ ω (eP ∘ ψInvFun ∘ eO.symm) w := by
    intro eO heO eP heP w hw hmemP
    rcases heO with ⟨_, ⟨xO, rfl⟩, rfl⟩
    let eZ := chartAt (Fin ((d₁ + d₂) - (p + q)) → ℂ) xO.val
    have heZ : eZ ∈ atlas (Fin ((d₁ + d₂) - (p + q)) → ℂ) Z₁₂reg := chart_mem_atlas _ _
    rcases heP with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rcases he₁ with ⟨x₀, Φ₁, rfl⟩
    rcases he₂ with ⟨y₀, Φ₂, rfl⟩
    let w₀ := (eZ.subtypeRestr ⟨xO⟩).symm w
    have hw₀_val : w₀.val = eZ.symm w := eZ.subtypeRestr_symm_apply ⟨xO⟩ hw
    let hι₁₂_hol := (subvarietySmoothHolomorphicInclusion (d := d₁ + d₂) (p := p + q)
      (toSpecC := toSpecXY) η₁₂ hη₁₂).toHolomorphicMap
    let cXY := chartAt (Fin (d₁ + d₂) → ℂ) w₀.val.val
    let cX := chartAt (Fin d₁ → ℂ) (Φ w₀.val.val).1
    let cY := chartAt (Fin d₂ → ℂ) (Φ w₀.val.val).2
    have hcd_ι₁₂ : ContDiffAt ℂ ω (cXY ∘ hι₁₂_hol.toFun ∘ eZ.symm) w := by
      have h1 := hι₁₂_hol.contDiffOn_inCharts heZ (chart_mem_atlas (Fin (d₁ + d₂) → ℂ) w₀.val.val)
      have hopen := eZ.isOpen_inter_preimage_symm
        (cXY.open_source.preimage hι₁₂_hol.contMDiff.continuous)
      exact h1.contDiffAt (hopen.mem_nhds ⟨hw.1, by
        change (eZ.symm w).val ∈ cXY.source; rw [← hw₀_val]; exact mem_chart_source _ _⟩)
    have hcd_Φ : ContDiffAt ℂ ω ((prodComplexChart cX cY) ∘ Φ ∘ cXY.symm) (cXY w₀.val.val) := by
      have h2 := complexPointsFiberProdHomeo_contDiffOn (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) cXY (chart_mem_atlas _ _)
        (prodComplexChart cX cY)
        (prodComplexChart_mem_atlas (chart_mem_atlas _ _) (chart_mem_atlas _ _))
      have hopen := cXY.isOpen_inter_preimage_symm
        ((prodComplexChart cX cY).open_source.preimage Φ.continuous)
      have hmem : cXY w₀.val.val ∈
          cXY.target ∩ cXY.symm ⁻¹' (Φ ⁻¹' (prodComplexChart cX cY).source) := by
        refine ⟨cXY.map_source (mem_chart_source _ _), ?_⟩
        change Φ (cXY.symm (cXY w₀.val.val)) ∈ (prodComplexChart cX cY).source
        rw [cXY.left_inv (mem_chart_source _ _), prodComplexChart_source]
        exact ⟨mem_chart_source _ _, mem_chart_source _ _⟩
      exact h2.contDiffAt (hopen.mem_nhds hmem)
    have hmemP' := hmemP
    rw [prodComplexChart_source] at hmemP'
    have hcd_Φ1 : ContDiffAt ℂ ω (Prod.fst ∘ Φ₁.toOpenPartialHomeomorph ∘ cX.symm)
        (cX (Φ w₀.val.val).1) := by
      have hmd := Φ₁.contMDiffOn_toFun.contMDiffAt
        (Φ₁.toOpenPartialHomeomorph.open_source.mem_nhds hmemP'.1)
      have h3 : ContDiffAt ℂ ω (Φ₁.toOpenPartialHomeomorph ∘ cX.symm)
          (cX (Φ w₀.val.val).1) := by
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hmd).2
      exact contDiffAt_fst.comp _ h3
    have hcd_Φ2 : ContDiffAt ℂ ω (Prod.fst ∘ Φ₂.toOpenPartialHomeomorph ∘ cY.symm)
        (cY (Φ w₀.val.val).2) := by
      have hmd := Φ₂.contMDiffOn_toFun.contMDiffAt
        (Φ₂.toOpenPartialHomeomorph.open_source.mem_nhds hmemP'.2)
      have h4 : ContDiffAt ℂ ω (Φ₂.toOpenPartialHomeomorph ∘ cY.symm)
          (cY (Φ w₀.val.val).2) := by
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hmd).2
      exact contDiffAt_fst.comp _ h4
    let h : (Fin ((d₁ + d₂) - (p + q)) → ℂ) → (Fin (d₁ + d₂) → ℂ) :=
      ((prodComplexChart cX cY) ∘ Φ ∘ cXY.symm) ∘ (cXY ∘ hι₁₂_hol.toFun ∘ eZ.symm)
    have hh_w : h w = finAppendCLE d₁ d₂ (cX (Φ w₀.val.val).1, cY (Φ w₀.val.val).2) := by
      change finAppendCLE d₁ d₂ (cX (Φ (cXY.symm (cXY (eZ.symm w).val))).1,
        cY (Φ (cXY.symm (cXY (eZ.symm w).val))).2) = _
      rw [← hw₀_val, cXY.left_inv (mem_chart_source _ _)]
    have hh_cd : ContDiffAt ℂ ω h w := by
      have hw_val : (cXY ∘ hι₁₂_hol.toFun ∘ eZ.symm) w = cXY w₀.val.val := by
        change cXY (eZ.symm w).val = cXY w₀.val.val; rw [← hw₀_val]
      exact (hw_val ▸ hcd_Φ).comp w hcd_ι₁₂
    have hcomp_cd : ContDiffAt ℂ ω
        (fun t ↦ finAppendCLE (d₁ - p) (d₂ - q)
          ((Prod.fst ∘ Φ₁.toOpenPartialHomeomorph ∘ cX.symm)
              ((finAppendCLE d₁ d₂).symm (h t)).1,
           (Prod.fst ∘ Φ₂.toOpenPartialHomeomorph ∘ cY.symm)
              ((finAppendCLE d₁ d₂).symm (h t)).2)) w := by
      have h1 : (Prod.fst ∘ (finAppendCLE d₁ d₂).symm ∘ h) w = cX (Φ w₀.val.val).1 := by
        change ((finAppendCLE d₁ d₂).symm (h w)).1 = _
        rw [hh_w, ContinuousLinearEquiv.symm_apply_apply]
      have h2 : (Prod.snd ∘ (finAppendCLE d₁ d₂).symm ∘ h) w = cY (Φ w₀.val.val).2 := by
        change ((finAppendCLE d₁ d₂).symm (h w)).2 = _
        rw [hh_w, ContinuousLinearEquiv.symm_apply_apply]
      have hf₁ : ContDiffAt ℂ ω
          ((Prod.fst ∘ Φ₁.toOpenPartialHomeomorph ∘ cX.symm) ∘
            (Prod.fst ∘ (finAppendCLE d₁ d₂).symm ∘ h)) w :=
        ContDiffAt.comp (g := Prod.fst ∘ Φ₁.toOpenPartialHomeomorph ∘ cX.symm)
          (f := Prod.fst ∘ (finAppendCLE d₁ d₂).symm ∘ h) w (h1 ▸ hcd_Φ1)
          (contDiffAt_fst.comp w ((finAppendCLE d₁ d₂).symm.contDiff.contDiffAt.comp w hh_cd))
      have hf₂ : ContDiffAt ℂ ω
          ((Prod.fst ∘ Φ₂.toOpenPartialHomeomorph ∘ cY.symm) ∘
            (Prod.snd ∘ (finAppendCLE d₁ d₂).symm ∘ h)) w :=
        ContDiffAt.comp (g := Prod.fst ∘ Φ₂.toOpenPartialHomeomorph ∘ cY.symm)
          (f := Prod.snd ∘ (finAppendCLE d₁ d₂).symm ∘ h) w (h2 ▸ hcd_Φ2)
          (contDiffAt_snd.comp w ((finAppendCLE d₁ d₂).symm.contDiff.contDiffAt.comp w hh_cd))
      exact (finAppendCLE (d₁ - p) (d₂ - q)).contDiff.contDiffAt.comp w (hf₁.prodMk hf₂)
    have hev : (prodComplexChart (subvarietySmoothTangentialChart x₀.prop Φ₁)
          (subvarietySmoothTangentialChart y₀.prop Φ₂) ∘ ψInvFun ∘
          (eZ.subtypeRestr ⟨xO⟩).symm) =ᶠ[𝓝 w]
        (fun t ↦ finAppendCLE (d₁ - p) (d₂ - q)
          ((Prod.fst ∘ Φ₁.toOpenPartialHomeomorph ∘ cX.symm)
              ((finAppendCLE d₁ d₂).symm (h t)).1,
           (Prod.fst ∘ Φ₂.toOpenPartialHomeomorph ∘ cY.symm)
              ((finAppendCLE d₁ d₂).symm (h t)).2)) := by
      have hU_open : IsOpen ((eZ.subtypeRestr ⟨xO⟩).target ∩
          (eZ.subtypeRestr ⟨xO⟩).symm ⁻¹'
            ((fun u : O ↦ u.val.val) ⁻¹' cXY.source ∩
             (fun u : O ↦ (Φ u.val.val).1) ⁻¹' cX.source ∩
             (fun u : O ↦ (Φ u.val.val).2) ⁻¹' cY.source)) :=
        (eZ.subtypeRestr ⟨xO⟩).isOpen_inter_preimage_symm
          (((cXY.open_source.preimage (continuous_subtypeVal.comp continuous_subtypeVal)).inter
            (cX.open_source.preimage (continuous_fst.comp (Φ.continuous.comp
              (continuous_subtypeVal.comp continuous_subtypeVal))))).inter
            (cY.open_source.preimage (continuous_snd.comp (Φ.continuous.comp
              (continuous_subtypeVal.comp continuous_subtypeVal)))))
      have hw_in : w ∈ (eZ.subtypeRestr ⟨xO⟩).target ∩
          (eZ.subtypeRestr ⟨xO⟩).symm ⁻¹'
            ((fun u : O ↦ u.val.val) ⁻¹' cXY.source ∩
             (fun u : O ↦ (Φ u.val.val).1) ⁻¹' cX.source ∩
             (fun u : O ↦ (Φ u.val.val).2) ⁻¹' cY.source) :=
        ⟨hw, ⟨⟨mem_chart_source (Fin (d₁ + d₂) → ℂ) w₀.val.val,
          mem_chart_source (Fin d₁ → ℂ) (Φ w₀.val.val).1⟩,
          mem_chart_source (Fin d₂ → ℂ) (Φ w₀.val.val).2⟩⟩
      filter_upwards [hU_open.mem_nhds hw_in] with t ht
      have ht_val : ((eZ.subtypeRestr ⟨xO⟩).symm t).val = eZ.symm t :=
        eZ.subtypeRestr_symm_apply ⟨xO⟩ ht.1
      have htXY : (eZ.symm t).val ∈ cXY.source := ht_val ▸ ht.2.1.1
      have htX : (Φ (eZ.symm t).val).1 ∈ cX.source := ht_val ▸ ht.2.1.2
      have htY : (Φ (eZ.symm t).val).2 ∈ cY.source := ht_val ▸ ht.2.2
      have hh_t : (finAppendCLE d₁ d₂).symm (h t) =
          (cX (Φ (eZ.symm t).val).1, cY (Φ (eZ.symm t).val).2) := by
        change (finAppendCLE d₁ d₂).symm (finAppendCLE d₁ d₂
          (cX (Φ (cXY.symm (cXY (eZ.symm t).val))).1,
           cY (Φ (cXY.symm (cXY (eZ.symm t).val))).2)) = _
        rw [ContinuousLinearEquiv.symm_apply_apply, cXY.left_inv htXY]
      change finAppendCLE (d₁ - p) (d₂ - q)
        ((Φ₁.toOpenPartialHomeomorph (Φ ((eZ.subtypeRestr ⟨xO⟩).symm t).val.val).1).1,
         (Φ₂.toOpenPartialHomeomorph (Φ ((eZ.subtypeRestr ⟨xO⟩).symm t).val.val).2).1) = _
      rw [hh_t, ht_val]
      dsimp only [Function.comp_apply]
      rw [cX.left_inv htX, cY.left_inv htY]
    exact hcomp_cd.congr_of_eventuallyEq hev
  let ψMap : RealSmoothMap (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Fin ((d₁ + d₂) - (p + q)) → ℂ)
      (Z₁reg × Z₂reg) O :=
    RealSmoothMap.ofLocalChart ψFun hψ_cont fun p ↦
      ⟨chartAt _ p, chart_mem_atlas _ _, chartAt _ (ψFun p), chart_mem_atlas _ _,
        mem_chart_source _ _, mem_chart_source _ _,
        ((hψ_holo _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _) _
          ((chartAt _ p).map_source (mem_chart_source _ _))
          (by rw [(chartAt _ p).left_inv (mem_chart_source _ _)]
              exact mem_chart_source _ _)).restrict_scalars ℝ).of_le (by simp)⟩
  let ψInvMap : RealSmoothMap (Fin ((d₁ + d₂) - (p + q)) → ℂ) (Fin ((d₁ - p) + (d₂ - q)) → ℂ)
      O (Z₁reg × Z₂reg) :=
    RealSmoothMap.ofLocalChart ψInvFun hψInv_cont fun w ↦
      ⟨chartAt _ w, chart_mem_atlas _ _, chartAt _ (ψInvFun w), chart_mem_atlas _ _,
        mem_chart_source _ _, mem_chart_source _ _,
        ((hψInv_holo _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _) _
          ((chartAt _ w).map_source (mem_chart_source _ _))
          (by rw [(chartAt _ w).left_inv (mem_chart_source _ _)]
              exact mem_chart_source _ _)).restrict_scalars ℝ).of_le (by simp)⟩
  have hψ_left : ∀ x, ψInvMap.toFun (ψMap.toFun x) = x := fun ⟨x, y⟩ ↦ by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (Φ (Φ.symm (x.val, y.val))).1 = x.val; rw [Φ.apply_symm_apply]
    · change (Φ (Φ.symm (x.val, y.val))).2 = y.val; rw [Φ.apply_symm_apply]
  have hψ_right : ∀ y, ψMap.toFun (ψInvMap.toFun y) = y := fun w ↦ by
    apply Subtype.ext; apply Subtype.ext
    change Φ.symm ((Φ w.val.val).1, (Φ w.val.val).2) = w.val.val
    exact Φ.symm_apply_apply w.val.val
  -- Restrict `ι₁₂^* γW` to `O`, show compact support in `O`, and chain 4 integral identities:
  let ω_Z12 : RealCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) Z₁₂reg (2 * ((d₁ + d₂) - (p + q))) :=
    subvarietySmoothPullbackForm η₁₂ hη₁₂ (2 * ((d₁ + d₂) - (p + q)))
      (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
        (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW))
  let inclO : RealSmoothMap (Fin ((d₁ + d₂) - (p + q)) → ℂ) (Fin ((d₁ + d₂) - (p + q)) → ℂ)
      O Z₁₂reg := RealSmoothMap.opensSubtypeVal (E := Fin ((d₁ + d₂) - (p + q)) → ℂ) O
  let ω_O_raw : RealCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O (2 * ((d₁ + d₂) - (p + q))) :=
    realCInfPullbackForm inclO (2 * ((d₁ + d₂) - (p + q))) ω_Z12
  -- Pull `ω_O_raw` back along `ψMap`: equals `π₁^* pb₁ ∧ π₂^* pb₂`!
  let π₁Z := holomorphic_toRealSmoothMap (prodManifoldFstHolo (d₁ - p) (d₂ - q) Z₁reg Z₂reg)
  let π₂Z := holomorphic_toRealSmoothMap (prodManifoldSndHolo (d₁ - p) (d₂ - q) Z₁reg Z₂reg)
  have hpull_eq :
      realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) = 2 * ((d₁ - p) + (d₂ - q)))
      (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O_raw) =
      realFormCastDeg (by omega : 2 * (d₁ - p) + 2 * (d₂ - q) = 2 * ((d₁ - p) + (d₂ - q)))
        (realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg) (2 * (d₁ - p)) (2 * (d₂ - q))
          (realCInfPullbackForm π₁Z (2 * (d₁ - p)) pb₁.val)
          (realCInfPullbackForm π₂Z (2 * (d₂ - q)) pb₂.val)) := by
    let ι₁₂G := subvarietySmoothGlobalInclusion (d := d₁ + d₂) (p := p + q)
      (toSpecC := toSpecXY) η₁₂ hη₁₂
    let ι₁G := subvarietySmoothGlobalInclusion (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁
    let ι₂G := subvarietySmoothGlobalInclusion (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂
    have hcomp1 : ((holomorphic_toRealSmoothMap pr₁H).comp (ι₁₂G.comp (inclO.comp ψMap))) =
        ι₁G.comp π₁Z := by
      apply RealSmoothMap.ext; rintro ⟨x, y⟩
      change (Φ (Φ.symm (x.val, y.val))).1 = x.val
      rw [Φ.apply_symm_apply]
    have hcomp2 : ((holomorphic_toRealSmoothMap pr₂H).comp (ι₁₂G.comp (inclO.comp ψMap))) =
        ι₂G.comp π₂Z := by
      apply RealSmoothMap.ext; rintro ⟨x, y⟩
      change (Φ (Φ.symm (x.val, y.val))).2 = y.val
      rw [Φ.apply_symm_apply]
    dsimp only [ω_O_raw, ω_Z12, subvarietySmoothPullbackForm, γW]
    rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp,
      cinfFormEquivReal_castDeg, cinfFormEquivReal_wedge]
    have hcast_pb : ∀ {a₁ a₂ b₁ b₂ : ℕ} (h1 : a₁ = a₂) (h2 : a₂ = b₁) (h3 : b₁ = b₂)
        (f : RealSmoothMap (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Fin (d₁ + d₂) → ℂ)
          (Z₁reg × Z₂reg) (ComplexPoints toSpecXY))
        (η : RealCInfForm (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecXY) a₁),
        realFormCastDeg h3 (realCInfPullbackForm f b₁
          (realCInfCastDeg h2 (realFormCastDeg h1 η))) =
        realFormCastDeg (h1.trans (h2.trans h3)) (realCInfPullbackForm f a₁ η) := by
      rintro a₁ _ _ _ rfl rfl rfl f η; rfl
    rw [hcast_pb (by omega) (by omega) (by omega), realCInfPullbackForm_wedge]
    have hpb1 : realCInfPullbackForm (ι₁₂G.comp (inclO.comp ψMap)) (2 * d₁ - 2 * p)
        (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) (2 * d₁ - 2 * p)
          (holomorphic_cinfPullbackForm pr₁H (2 * d₁ - 2 * p) γ₁)) =
        realCInfPullbackForm π₁Z (2 * d₁ - 2 * p)
          (realCInfPullbackForm ι₁G (2 * d₁ - 2 * p)
            (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p) γ₁)) := by
      change realCInfPullbackForm (ι₁₂G.comp (inclO.comp ψMap)) (2 * d₁ - 2 * p)
        (realCInfPullbackForm (holomorphic_toRealSmoothMap pr₁H) (2 * d₁ - 2 * p)
          (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p) γ₁)) = _
      rw [← realCInfPullbackForm_comp, hcomp1, realCInfPullbackForm_comp]
    have hpb2 : realCInfPullbackForm (ι₁₂G.comp (inclO.comp ψMap)) (2 * d₂ - 2 * q)
        (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) (2 * d₂ - 2 * q)
          (holomorphic_cinfPullbackForm pr₂H (2 * d₂ - 2 * q) γ₂)) =
        realCInfPullbackForm π₂Z (2 * d₂ - 2 * q)
          (realCInfPullbackForm ι₂G (2 * d₂ - 2 * q)
            (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q) γ₂)) := by
      change realCInfPullbackForm (ι₁₂G.comp (inclO.comp ψMap)) (2 * d₂ - 2 * q)
        (realCInfPullbackForm (holomorphic_toRealSmoothMap pr₂H) (2 * d₂ - 2 * q)
          (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q) γ₂)) = _
      rw [← realCInfPullbackForm_comp, hcomp2, realCInfPullbackForm_comp]
    rw [hpb1, hpb2, ← hpb₁_eq, ← hpb₂_eq]
    dsimp only [subvarietySmoothPullbackForm]
    have hfinal : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha' : a₁ = a₂) (hb' : b₁ = b₂)
        (h1 : a₁ + b₁ = 2 * ((d₁ - p) + (d₂ - q)))
        (h2 : a₂ + b₂ = 2 * ((d₁ - p) + (d₂ - q)))
        (u : RealCInfForm (Fin d₁ → ℂ) (ComplexPoints toSpecX) a₁)
        (v : RealCInfForm (Fin d₂ → ℂ) (ComplexPoints toSpecY) b₁),
        realFormCastDeg h1 (realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg) a₁ b₁
          (realCInfPullbackForm π₁Z a₁ (realCInfPullbackForm ι₁G a₁ u))
          (realCInfPullbackForm π₂Z b₁ (realCInfPullbackForm ι₂G b₁ v))) =
        realFormCastDeg h2 (realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg) a₂ b₂
          (realCInfPullbackForm π₁Z a₂ (realCInfPullbackForm ι₁G a₂ (realCInfCastDeg ha' u)))
          (realCInfPullbackForm π₂Z b₂
            (realCInfPullbackForm ι₂G b₂ (realCInfCastDeg hb' v)))) := by
      rintro a₁ _ b₁ _ rfl rfl _ _ u v; rfl
    exact hfinal (by omega) (by omega) _ _ _ _
  -- Compact support of `ω_O_raw` in `O` (image under `ψFun` of `K₁_Z × K₂_Z`):
  obtain ⟨K₁_Z, hK₁_Z, hpb₁_van⟩ := pb₁.prop
  obtain ⟨K₂_Z, hK₂_Z, hpb₂_van⟩ := pb₂.prop
  have hωO_mem : ω_O_raw ∈ CompactCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O
      (2 * ((d₁ + d₂) - (p + q))) := by
    refine ⟨ψFun '' (K₁_Z ×ˢ K₂_Z), (hK₁_Z.prod hK₂_Z).image hψ_cont, fun w hw eO heO hweO ↦ ?_⟩
    have hnotP : ψInvFun w ∉ K₁_Z ×ˢ K₂_Z := fun hmem ↦ hw ⟨ψInvFun w, hmem, hψ_right w⟩
    have hcast_back : ω_O_raw = realFormCastDeg (by omega : 2 * ((d₁ - p) + (d₂ - q)) =
        2 * ((d₁ + d₂) - (p + q)))
        (realCInfPullbackForm ψInvMap (2 * ((d₁ - p) + (d₂ - q)))
          (realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) = 2 * ((d₁ - p) + (d₂ - q)))
            (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O_raw))) := by
      have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (η : RealCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O m₁),
          realFormCastDeg hm.symm (realCInfPullbackForm ψInvMap m₂
            (realFormCastDeg hm (realCInfPullbackForm ψMap m₁ η))) =
          realCInfPullbackForm (ψMap.comp ψInvMap) m₁ η := by
        rintro m₁ _ rfl η; rw [realCInfPullbackForm_comp]; rfl
      rw [h1 (by omega)]
      have hid : ψMap.comp ψInvMap = RealSmoothMap.id _ O := RealSmoothMap.ext hψ_right
      rw [hid, realCInfPullbackForm_id]
    rw [hcast_back, hpull_eq]
    have hcast0 : ∀ {r : ℕ} (hr : 2 * ((d₁ - p) + (d₂ - q)) = r)
        (η : RealCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O (2 * ((d₁ - p) + (d₂ - q)))),
        η.inChart eO heO (eO w) = 0 → (realFormCastDeg hr η).inChart eO heO (eO w) = 0 := by
      rintro _ rfl η h0; exact h0
    refine hcast0 (by omega) _ ?_
    let cP := chartAt (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (ψInvMap.toFun w)
    rw [realCInfPullbackForm_inChart_of_mem ψInvMap _ heO (chart_mem_atlas _ _)
      (eO.map_source hweO) (by rw [eO.left_inv hweO]; exact mem_chart_source _ _)]
    have hP0 :
        (realFormCastDeg (by omega : 2 * (d₁ - p) + 2 * (d₂ - q) = 2 * ((d₁ - p) + (d₂ - q)))
        (realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg) (2 * (d₁ - p)) (2 * (d₂ - q))
          (realCInfPullbackForm π₁Z (2 * (d₁ - p)) pb₁.val)
          (realCInfPullbackForm π₂Z (2 * (d₂ - q)) pb₂.val))).inChart cP (chart_mem_atlas _ _)
            (cP (ψInvMap.toFun (eO.symm (eO w)))) = 0 := by
      rw [eO.left_inv hweO]
      have hcast0' : ∀ {r : ℕ} (hr : 2 * (d₁ - p) + 2 * (d₂ - q) = r)
          (η : RealCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg)
            (2 * (d₁ - p) + 2 * (d₂ - q))),
          η.inChart cP (chart_mem_atlas _ _) (cP (ψInvMap.toFun w)) = 0 →
          (realFormCastDeg hr η).inChart cP (chart_mem_atlas _ _) (cP (ψInvMap.toFun w)) = 0 :=
        by rintro _ rfl η h0; exact h0
      refine hcast0' (by omega) _ ?_
      change altWedge _ _ = 0
      have hor : (ψInvFun w).1 ∉ K₁_Z ∨ (ψInvFun w).2 ∉ K₂_Z := by
        by_contra h; push Not at h; exact hnotP ⟨h.1, h.2⟩
      rcases hor with h1 | h2
      · let c₁ := chartAt (Fin (d₁ - p) → ℂ) (ψInvFun w).1
        rw [realCInfPullbackForm_inChart_of_mem π₁Z pb₁.val (chart_mem_atlas _ _)
          (chart_mem_atlas _ _) (cP.map_source (mem_chart_source _ _))
          (by rw [cP.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
          cP.left_inv (mem_chart_source _ _)]
        have hz := hpb₁_van (ψInvFun w).1 h1 c₁ (chart_mem_atlas _ _) (mem_chart_source _ _)
        have h0clm : (pb₁.val.inChart c₁ (chart_mem_atlas _ _)
            (c₁ (ψInvFun w).1)).compContinuousLinearMap
            (fderiv ℝ (c₁ ∘ π₁Z.toFun ∘ cP.symm) (cP (ψInvFun w))) = 0 := by
          rw [hz]; ext _; rfl
        change altWedge ((pb₁.val.inChart c₁ (chart_mem_atlas _ _)
            (c₁ (ψInvFun w).1)).compContinuousLinearMap
            (fderiv ℝ (c₁ ∘ π₁Z.toFun ∘ cP.symm) (cP (ψInvFun w)))) _ = 0
        rw [h0clm, altWedge_zero_left_form]
      · let c₂ := chartAt (Fin (d₂ - q) → ℂ) (ψInvFun w).2
        rw [realCInfPullbackForm_inChart_of_mem π₂Z pb₂.val (chart_mem_atlas _ _)
          (chart_mem_atlas _ _) (cP.map_source (mem_chart_source _ _))
          (by rw [cP.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
          cP.left_inv (mem_chart_source _ _)]
        have hz := hpb₂_van (ψInvFun w).2 h2 c₂ (chart_mem_atlas _ _) (mem_chart_source _ _)
        have h0clm : (pb₂.val.inChart c₂ (chart_mem_atlas _ _)
            (c₂ (ψInvFun w).2)).compContinuousLinearMap
            (fderiv ℝ (c₂ ∘ π₂Z.toFun ∘ cP.symm) (cP (ψInvFun w))) = 0 := by
          rw [hz]; ext _; rfl
        change altWedge _ ((pb₂.val.inChart c₂ (chart_mem_atlas _ _)
            (c₂ (ψInvFun w).2)).compContinuousLinearMap
            (fderiv ℝ (c₂ ∘ π₂Z.toFun ∘ cP.symm) (cP (ψInvFun w)))) = 0
        rw [h0clm, altWedge_zero_right_form]
    rw [hP0]; ext _; rfl
  let ω_O : CompactCInfForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O (2 * ((d₁ + d₂) - (p + q))) :=
    ⟨ω_O_raw, hωO_mem⟩
  -- Extension-by-zero of `ω_O` from `O` to `Z₁₂reg` equals `ω_Z12`!
  have hext_eq : (compactCInfExtendByZeroForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O
      (2 * ((d₁ + d₂) - (p + q))) ω_O).val = ω_Z12 := by
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · by_cases hmemO : e.symm w ∈ (O : Set Z₁₂reg)
      · rw [compactCInfExtendByZeroForm_inChart_of_mem O ω_O he hw hmemO]
        let zO : O := ⟨e.symm w, hmemO⟩
        let cZ := chartAt (Fin ((d₁ + d₂) - (p + q)) → ℂ) (e.symm w)
        let cO := cZ.subtypeRestr ⟨zO⟩
        have hcO_atlas : cO ∈ atlas (Fin ((d₁ + d₂) - (p + q)) → ℂ) O := chart_mem_atlas _ zO
        dsimp only [ω_O, ω_O_raw]
        rw [realCInfPullbackForm_inChart_of_mem inclO ω_Z12 hcO_atlas
          (chart_mem_atlas _ (e.symm w)) (cO.map_source (mem_chart_source _ zO))
          (by rw [cO.left_inv (mem_chart_source _ zO)]; exact mem_chart_source _ (e.symm w)),
          cO.left_inv (mem_chart_source _ zO)]
        have hev_id : (cZ ∘ inclO.toFun ∘ cO.symm) =ᶠ[𝓝 (cO zO)] id := by
          filter_upwards
            [cO.open_target.mem_nhds (cO.map_source (mem_chart_source _ zO))] with t ht
          have hval : (cO.symm t).val = cZ.symm t := cZ.subtypeRestr_symm_apply ⟨zO⟩ ht
          change cZ ((cO.symm t).val) = t
          rw [hval]; exact cZ.right_inv ht.1
        have hfd_id : fderiv ℝ (cZ ∘ inclO.toFun ∘ cO.symm) (cO zO) =
            ContinuousLinearMap.id ℝ _ := by rw [hev_id.fderiv_eq, fderiv_id]
        rw [hfd_id]
        have hcomp_id : ∀ v, (ω_Z12.inChart cZ (chart_mem_atlas _ (e.symm w))
            v).compContinuousLinearMap (ContinuousLinearMap.id ℝ _) =
            ω_Z12.inChart cZ (chart_mem_atlas _ (e.symm w)) v := fun _ ↦ by ext _; rfl
        rw [hcomp_id]
        exact ω_Z12.pullback_compat e he cZ (chart_mem_atlas _ (e.symm w)) w
          ⟨hw, show e.symm w ∈ cZ.source from
            mem_chart_source (Fin ((d₁ + d₂) - (p + q)) → ℂ) (e.symm w)⟩
      · rw [compactCInfExtendByZeroForm_inChart_of_notMem O ω_O he hmemO]
        -- Outside `O`, `(Φ (e.symm w).val).1 ∈ Z₁_sing` or `(Φ (e.symm w).val).2 ∈ Z₂_sing`:
        -- So `γ₁` or `γ₂` (both extended by zero from `U₁, U₂`) vanishes at `e.symm w`!
        symm
        let ι₁₂G := subvarietySmoothGlobalInclusion (d := d₁ + d₂) (p := p + q)
          (toSpecC := toSpecXY) η₁₂ hη₁₂
        let cXY := chartAt (Fin (d₁ + d₂) → ℂ) (e.symm w).val
        dsimp only [ω_Z12, subvarietySmoothPullbackForm]
        rw [realCInfPullbackForm_inChart_of_mem ι₁₂G _ he (chart_mem_atlas _ _) hw
          (mem_chart_source _ _)]
        have hγW0 : (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
            (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW)).inChart
            cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
          have hcast0 : ∀ {r₁ r₂ : ℕ} (h1 : (2 * d₁ - 2 * p) + (2 * d₂ - 2 * q) = r₁)
              (h2 : r₁ = r₂)
              (η : RealCInfForm (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecXY)
                ((2 * d₁ - 2 * p) + (2 * d₂ - 2 * q))),
              η.inChart cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 →
              (realCInfCastDeg h2 (realFormCastDeg h1 η)).inChart
                cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
            rintro _ _ rfl rfl η h0; exact h0
          dsimp only [γW]
          rw [cinfFormEquivReal_castDeg, cinfFormEquivReal_wedge]
          refine hcast0 (by omega) (by omega) _ ?_
          change altWedge _ _ = 0
          have hmem := (hgeom.2.1 (e.symm w).val).mp (e.symm w).prop.1
          have hnot_sm : (Φ (e.symm w).val).1 ∉ (U₁ : Set (ComplexPoints toSpecX)) ∨
              (Φ (e.symm w).val).2 ∉ (U₂ : Set (ComplexPoints toSpecY)) := by
            by_contra hboth; push Not at hboth
            exact hmemO ⟨⟨hmem.1, hboth.1⟩, ⟨hmem.2, hboth.2⟩⟩
          rcases hnot_sm with h1 | h2
          · let cX := chartAt (Fin d₁ → ℂ)
              ((holomorphic_toRealSmoothMap pr₁H).toFun (e.symm w).val)
            change altWedge ((realCInfPullbackForm (holomorphic_toRealSmoothMap pr₁H)
              (2 * d₁ - 2 * p) (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ _ β₁).val).inChart
              cXY (chart_mem_atlas _ _) (cXY (e.symm w).val)) _ = 0
            rw [realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap pr₁H) _
              (chart_mem_atlas _ _) (chart_mem_atlas _ _)
              (cXY.map_source (mem_chart_source _ _))
              (by rw [cXY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
              cXY.left_inv (mem_chart_source _ _),
              compactCInfExtendByZeroForm_inChart_of_notMem U₁ β₁ (chart_mem_atlas _ _)
                (by rw [cX.left_inv (mem_chart_source _ _)]; exact h1)]
            have h0clm :
                (0 : (Fin d₁ → ℂ) [⋀^Fin (2 * d₁ - 2 * p)]→L[ℝ] ℂ).compContinuousLinearMap
                (fderiv ℝ (cX ∘ (holomorphic_toRealSmoothMap pr₁H).toFun ∘ cXY.symm)
                  (cXY (e.symm w).val)) = 0 := by ext _; rfl
            rw [h0clm, altWedge_zero_left_form]
          · let cY := chartAt (Fin d₂ → ℂ)
              ((holomorphic_toRealSmoothMap pr₂H).toFun (e.symm w).val)
            change altWedge _ ((realCInfPullbackForm (holomorphic_toRealSmoothMap pr₂H)
              (2 * d₂ - 2 * q) (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ _ β₂).val).inChart
              cXY (chart_mem_atlas _ _) (cXY (e.symm w).val)) = 0
            rw [realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap pr₂H) _
              (chart_mem_atlas _ _) (chart_mem_atlas _ _)
              (cXY.map_source (mem_chart_source _ _))
              (by rw [cXY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
              cXY.left_inv (mem_chart_source _ _),
              compactCInfExtendByZeroForm_inChart_of_notMem U₂ β₂ (chart_mem_atlas _ _)
                (by rw [cY.left_inv (mem_chart_source _ _)]; exact h2)]
            have h0clm :
                (0 : (Fin d₂ → ℂ) [⋀^Fin (2 * d₂ - 2 * q)]→L[ℝ] ℂ).compContinuousLinearMap
                (fderiv ℝ (cY ∘ (holomorphic_toRealSmoothMap pr₂H).toFun ∘ cXY.symm)
                  (cXY (e.symm w).val)) = 0 := by ext _; rfl
            rw [h0clm, altWedge_zero_right_form]
        change ((realCInfCastDeg _ _).inChart cXY (chart_mem_atlas _ _)
          (cXY (e.symm w).val)).compContinuousLinearMap _ = _
        rw [hγW0]; ext _; rfl
    · rw [(compactCInfExtendByZeroForm _ O _ ω_O).val.zero_outside e he w hw,
        ω_Z12.zero_outside e he w hw]
  -- Chain the 4 integral identities!
  have hω_prod_mem : realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) =
      2 * ((d₁ - p) + (d₂ - q)))
      (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O.val) ∈
      CompactCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg)
        (2 * ((d₁ - p) + (d₂ - q))) := by
    obtain ⟨K, hK, hvan⟩ := ω_O.prop
    refine ⟨ψInvFun '' K, hK.image hψInv_cont, fun xy hxy eP heP hxyP ↦ ?_⟩
    have hnotK : ψFun xy ∉ K := fun hm ↦ hxy ⟨ψFun xy, hm, hψ_left xy⟩
    have hcast0 : ∀ {r : ℕ} (hr : 2 * ((d₁ + d₂) - (p + q)) = r)
        (η : RealCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg)
          (2 * ((d₁ + d₂) - (p + q)))),
        η.inChart eP heP (eP xy) = 0 → (realFormCastDeg hr η).inChart eP heP (eP xy) = 0 := by
      rintro _ rfl η h0; exact h0
    refine hcast0 (by omega) _ ?_
    let cO := chartAt (Fin ((d₁ + d₂) - (p + q)) → ℂ) (ψMap.toFun xy)
    rw [realCInfPullbackForm_inChart_of_mem ψMap ω_O.val heP (chart_mem_atlas _ _)
      (eP.map_source hxyP) (by rw [eP.left_inv hxyP]; exact mem_chart_source _ _),
      eP.left_inv hxyP, hvan (ψMap.toFun xy) hnotK cO (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl
  calc
    subvarietySmoothIntegral η₁₂ hη₁₂ ω_Z12
      = subvarietySmoothIntegral η₁₂ hη₁₂
          (compactCInfExtendByZeroForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O
            (2 * ((d₁ + d₂) - (p + q))) ω_O).val := by rw [hext_eq]
    _ = compactManifoldIntegral ((d₁ + d₂) - (p + q)) Z₁₂reg
          (compactCInfExtendByZeroForm (Fin ((d₁ + d₂) - (p + q)) → ℂ) O
            (2 * ((d₁ + d₂) - (p + q))) ω_O) :=
        subvarietySmoothIntegral_eq_compactManifoldIntegral η₁₂ hη₁₂ _
    _ = compactManifoldIntegral ((d₁ + d₂) - (p + q)) O ω_O :=
        compactManifoldIntegral_extendByZero O ω_O
    _ = compactManifoldIntegral ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
          ⟨realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) =
            2 * ((d₁ - p) + (d₂ - q)))
            (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O.val), hω_prod_mem⟩ :=
        (compactManifoldIntegral_pullback_eq_of_biholomorphism_cast
          (by omega : (d₁ - p) + (d₂ - q) = (d₁ + d₂) - (p + q)) ψMap ψInvMap
          hψ_left hψ_right (fun eP heP eO heO w hw hmemO ↦
            (hψ_holo eP heP eO heO w hw hmemO).differentiableAt (by simp))
          ω_O hω_prod_mem).symm
    _ = compactManifoldIntegral (d₁ - p) Z₁reg pb₁ *
          compactManifoldIntegral (d₂ - q) Z₂reg pb₂ := by
        have hpull_eq' : realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) =
              2 * ((d₁ - p) + (d₂ - q)))
              (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O.val) =
            realCInfCastDeg (by omega : 2 * (d₁ - p) + 2 * (d₂ - q) =
              2 * ((d₁ - p) + (d₂ - q)))
              (Cohomology.realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
                (2 * (d₁ - p)) (2 * (d₂ - q))
                (realCInfPullbackForm π₁Z (2 * (d₁ - p)) pb₁.val)
                (realCInfPullbackForm π₂Z (2 * (d₂ - q)) pb₂.val)) := by
          rw [hpull_eq]
          have hcw : ∀ {r : ℕ} (hr : 2 * (d₁ - p) + 2 * (d₂ - q) = r)
              (a : RealCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg) (2 * (d₁ - p)))
              (b : RealCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg) (2 * (d₂ - q))),
              realFormCastDeg hr
                (realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
                  (2 * (d₁ - p)) (2 * (d₂ - q)) a b) =
              realCInfCastDeg hr
                (Cohomology.realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
                  (2 * (d₁ - p)) (2 * (d₂ - q)) a b) := by
            rintro _ rfl a b; apply RealCInfForm.ext; intro e he w; rfl
          exact hcw (by omega) _ _
        have hsub_eq : (⟨realFormCastDeg (by omega : 2 * ((d₁ + d₂) - (p + q)) =
              2 * ((d₁ - p) + (d₂ - q)))
              (realCInfPullbackForm ψMap (2 * ((d₁ + d₂) - (p + q))) ω_O.val), hω_prod_mem⟩ :
              CompactCInfForm (Fin ((d₁ - p) + (d₂ - q)) → ℂ) (Z₁reg × Z₂reg)
                (2 * ((d₁ - p) + (d₂ - q)))) =
            ⟨realCInfCastDeg (by omega : 2 * (d₁ - p) + 2 * (d₂ - q) =
              2 * ((d₁ - p) + (d₂ - q)))
              (Cohomology.realCInfWedge ((d₁ - p) + (d₂ - q)) (Z₁reg × Z₂reg)
                (2 * (d₁ - p)) (2 * (d₂ - q))
                (realCInfPullbackForm π₁Z (2 * (d₁ - p)) pb₁.val)
                (realCInfPullbackForm π₂Z (2 * (d₂ - q)) pb₂.val)), hpull_eq' ▸ hω_prod_mem⟩ :=
          Subtype.ext hpull_eq'
        rw [hsub_eq]
        exact compactManifoldIntegral_prod_wedge pb₁ pb₂ (hpull_eq' ▸ hω_prod_mem)

set_option maxHeartbeats 600000 in
-- Three-case Künneth pairing proof combining de Rham comparison and off-singular compact lifting.
/-- **UNCONDITIONAL EXTERNAL CYCLE PRODUCT IDENTITY (`irreducibleCycleClass_prod_eq_externalProd`)**:
For **EVERY** smooth complex projective `X^{d₁}`, `Y^{d₂}` and **EVERY** irreducible closed subvariety
`Z₁ = closure {η₁}` (codimension `p`), `Z₂ = closure {η₂}` (codimension `q`):
$$\mathrm{cl}_{p + q}([Z_1 \times_{\mathbb{C}} Z_2])
  = \mathrm{pr}_1^*(\mathrm{cl}_p([Z_1])) \smile \mathrm{pr}_2^*(\mathrm{cl}_q([Z_2]))!$$ -/
theorem irreducibleCycleClass_prod_eq_externalProd {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (η₁ : X) (hη₁ : Order.coheight η₁ = (p : ℕ∞))
    (η₂ : Y) (hη₂ : Order.coheight η₂ = (q : ℕ∞)) :
    let toSpecXY := fiberProdToSpecC toSpecX toSpecY
    let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
    let hη₁₂ : Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞) :=
      (subvarietyProd_coheight_and_smoothLocus (d₁ := d₁) (d₂ := d₂) η₁ hη₁ η₂ hη₂).1
    irreducibleCycleClass (d := d₁ + d₂) (p := p + q) (toSpecC := toSpecXY) η₁₂ hη₁₂ =
      cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
          (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
          (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂)) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
  intro toSpecXY η₁₂ hη₁₂
  have hdim₁ := subvariety_smoothLocus_relativeDimension (d := d₁) (toSpecC := toSpecX) η₁ hη₁
  have hdim₂ := subvariety_smoothLocus_relativeDimension (d := d₂) (toSpecC := toSpecY) η₂ hη₂
  have hp : p ≤ d₁ := hdim₁.1
  have hq : q ≤ d₂ := hdim₂.1
  have hpq : 2 * (p + q) ≤ 2 * (d₁ + d₂) := by omega
  let LHS := irreducibleCycleClass (d := d₁ + d₂) (p := p + q) (toSpecC := toSpecXY) η₁₂ hη₁₂
  let RHS := cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
      (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
      (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂))
  -- Test `LHS = RHS` via rational Poincaré duality + Künneth spanning external products!
  have hnondeg := smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁ + d₂)
    (toSpecC := toSpecXY) (k := 2 * (p + q)) hpq
  apply hnondeg
  ext w
  let k_rem := 2 * (d₁ + d₂) - 2 * (p + q)
  have hk_rem : k_rem = 2 * (d₁ + d₂) - 2 * (p + q) := rfl
  -- Express `w ∈ H^{k_rem}(X × Y, ℚ)` via Künneth surjectivity:
  obtain ⟨u, hu⟩ := (smoothProjective_kunneth_bijective (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) k_rem).2 w
  rw [← hu, smoothProjective_kunnethMap_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  induction u a using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul α₁ α₂ =>
    rw [TensorProduct.lift.tmul]
    -- Compare rational pairings by embedding `ℚ → ℂ` via `Rat.cast_injective`:
    apply Rat.cast_injective (α := ℂ)
    let w₀ := cohomCast (by omega : a.val + (k_rem - a.val) = k_rem)
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (k_rem - a.val) α₁ α₂)
    have hLHS_pair :
        ((smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hpq LHS w₀ :
          ℚ) : ℂ) =
        deRhamPoincarePairing (d₁ + d₂) (ComplexPoints toSpecXY) hpq
          ((smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) (2 * (p + q))).symm
            (complexificationMap _ LHS))
          ((smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).symm
            (complexificationMap _ w₀)) := by
      have htr := sp_traceTopC_of_deRhamIso (d := d₁ + d₂) (toSpecZ := toSpecXY)
        (cohomCast (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY)) (2 * (p + q)) k_rem
            LHS w₀))
      -- Match `smoothProjective_rationalPoincarePairing` with `deRhamPoincarePairing`:
      dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
        deRhamPoincarePairing, LinearMap.comp_apply, LinearMap.flip_apply]
      obtain ⟨γL, hγL, hL_eq⟩ := exists_cinfDeRhamClass_rep (d := d₁ + d₂)
        (M := ComplexPoints toSpecXY)
        ((smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) (2 * (p + q))).symm
          (complexificationMap _ LHS))
      obtain ⟨γW, hγW, hW_eq⟩ := exists_cinfDeRhamClass_rep (d := d₁ + d₂)
        (M := ComplexPoints toSpecXY)
        ((smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).symm
          (complexificationMap _ w₀))
      rw [← hL_eq, ← hW_eq]
      have hL_iso : complexificationMap _ LHS =
          smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) (2 * (p + q))
            (cinfDeRhamClass γL hγL) := by
        rw [hL_eq, LinearEquiv.apply_symm_apply]
      have hW_iso : complexificationMap _ w₀ =
          smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem
            (cinfDeRhamClass γW hγW) := by
        rw [hW_eq, LinearEquiv.apply_symm_apply]
      have hcup := sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
        LHS w₀ γL hγL γW hγW hL_iso hW_iso
      have hcast := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
        (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂)) _ _ _ hcup
      have h1 := htr _ _ hcast
      have hlhs : ((smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
          (cohomCast (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY)) (2 * (p + q)) k_rem
              LHS w₀)) : ℚ) : ℂ) =
          smoothProjective_canonicalTraceTopC (d := d₁ + d₂) (toSpecC := toSpecXY)
            (complexificationMap _ (cohomCast (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY)) (2 * (p + q)) k_rem
                LHS w₀))) :=
        (smoothProjective_canonicalTraceTopC_mem_rat (d := d₁ + d₂)
          (toSpecC := toSpecXY) _).choose_spec.symm
      rw [LinearEquiv.coe_toLinearMap, cinfDeRhamWedge_cinfDeRhamClass,
        cinfDeRhamCastDeg_cinfDeRhamClass, cinfDeRhamTraceTop_cinfDeRhamClass]
      have hcd : CInfDifferentialForm.castDeg (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂))
          (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) k_rem γL γW) =
          cinfFormCastDeg (by omega : 2 * (p + q) + k_rem = 2 * (d₁ + d₂))
            (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) k_rem γL γW) := by
        have haux : ∀ {a b : ℕ} (hab : a = b)
            (η : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY) a),
            CInfDifferentialForm.castDeg hab η = cinfFormCastDeg hab η := by
          rintro a _ rfl η; rfl
        exact haux (by omega) _
      rw [hcd]
      exact hlhs.trans h1
    -- Evaluate `RHS` pairing cleanly via `smoothProjective_traceTop_externalProd_pairing`!
    have hRHS_val :
        smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hpq RHS w₀ =
        if h : a.val = 2 * (d₁ - p) then
          smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * p + a.val = 2 * d₁)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * p) a.val
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) α₁)) *
          smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega : 2 * q + (k_rem - a.val) = 2 * d₂)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * q)
                (k_rem - a.val)
                (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) α₂))
        else 0 := by
      let a₀ : Fin (2 * (p + q) + 1) := ⟨2 * p, by omega⟩
      have ha₀_val : a₀.val = 2 * p := rfl
      have ha₀ : a₀.val ≤ 2 * d₁ := by omega
      have hb₀ : 2 * (p + q) - a₀.val ≤ 2 * d₂ := by omega
      have hsign_ev : ((-1 : ℚ) ^ ((2 * (p + q) - a₀.val) * (2 * d₁ - a₀.val))) = 1 := by
        have h2q : 2 * (p + q) - a₀.val = 2 * q := by omega
        have h2d : 2 * d₁ - a₀.val = 2 * d₁ - 2 * p := by omega
        have hev : Even ((2 * (p + q) - a₀.val) * (2 * d₁ - a₀.val)) :=
          ⟨q * (2 * d₁ - 2 * p), by rw [h2q, h2d]; ring⟩
        exact hev.neg_one_pow
      by_cases ha : a.val = 2 * (d₁ - p)
      · simp only [ha, ↓reduceDIte]
        have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (k := 2 * (p + q)) a₀ a₀ ha₀ hb₀
          (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
          (cohomCast (by omega : 2 * q = 2 * (p + q) - a₀.val)
            (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂))
          (cohomCast (by omega : a.val = 2 * d₁ - a₀.val) α₁)
          (cohomCast (by omega : k_rem - a.val = 2 * d₂ - (2 * (p + q) - a₀.val)) α₂)
        simp only [↓reduceDIte, hsign_ev, one_mul] at htr
        have hcast_lr : ∀ {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
            (hm_top : 2 * p + m₁ = 2 * d₁) (hm_top2 : 2 * p + m₂ = 2 * d₁)
            (hn_top : 2 * q + n₁ = 2 * d₂) (hn_top2 : 2 * q + n₂ = 2 * d₂)
            (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m₁)
            (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) n₁),
            smoothProjective_rationalPoincarePairing (d := d₁ + d₂) (toSpecC := toSpecXY) hpq RHS
              (cohomCast (by omega : m₁ + n₁ = k_rem)
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) m₁ n₁ x₁ x₂)) =
            smoothProjective_canonicalTraceTop (d := d₁ + d₂) (toSpecC := toSpecXY)
              (cohomCast (by omega : 2 * (p + q) + (m₂ + n₂) = 2 * (d₁ + d₂))
                (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  (2 * (p + q)) (m₂ + n₂)
                  (cohomCast (by omega : 2 * p + (2 * (p + q) - 2 * p) = 2 * (p + q))
                    (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                      (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * (p + q) - 2 * p)
                      (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
                      (cohomCast (by omega : 2 * q = 2 * (p + q) - 2 * p)
                        (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂))))
                  (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                    (toSpecX := toSpecX) (toSpecY := toSpecY) m₂ n₂
                    (cohomCast hm x₁) (cohomCast hn x₂)))) ∧
            (smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
              (cohomCast hm_top2 (rationalSingularCupProduct _ (2 * p) m₂
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
                (cohomCast hm x₁))) *
             smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
              (cohomCast hn_top2 (rationalSingularCupProduct _ (2 * q) n₂
                (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂)
                (cohomCast hn x₂))) =
             smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
              (cohomCast hm_top (rationalSingularCupProduct _ (2 * p) m₁
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) x₁)) *
             smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
              (cohomCast hn_top (rationalSingularCupProduct _ (2 * q) n₁
                (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) x₂))) := by
          rintro m₁ _ n₁ _ rfl rfl _ _ _ _ x₁ x₂
          have hq_eq : 2 * (p + q) - 2 * p = 2 * q := by omega
          have haux_q : ∀ {r : ℕ} (hr : 2 * q = r) (hsum : 2 * p + r = 2 * (p + q))
              (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)),
              cohomCast hsum (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) r
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁)
                (cohomCast hr u)) =
              cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
                (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
                  (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) u) := by
            rintro _ rfl _ u; rfl
          refine ⟨?_, rfl⟩
          rw [haux_q (by omega) _ _]
          have hcup_c : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : 2 * (p + q) + k₁ = 2 * (d₁ + d₂))
              (h2 : 2 * (p + q) + k₂ = 2 * (d₁ + d₂))
              (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) k₁),
              cohomCast h2 (rationalSingularCupProduct _ (2 * (p + q)) k₂ RHS (cohomCast hk z)) =
              cohomCast h1 (rationalSingularCupProduct _ (2 * (p + q)) k₁ RHS z) := by
            rintro _ _ rfl _ _ z; rfl
          dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply]
          rw [hcup_c (by omega : m₁ + n₁ = k_rem) (by omega) (by omega)]; rfl
        have hpair := hcast_lr (by omega : a.val = 2 * d₁ - a₀.val)
          (by omega : k_rem - a.val = 2 * d₂ - (2 * (p + q) - a₀.val))
          (by omega) (by omega) (by omega) (by omega) α₁ α₂
        rw [hpair.1, htr]
        have hq2 : ∀ {r : ℕ} (hr : 2 * q = r) (hsum : r + (2 * d₂ - r) = 2 * d₂)
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q))
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂ - r)),
            smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
              (cohomCast hsum (rationalSingularCupProduct _ r (2 * d₂ - r) (cohomCast hr u) v)) =
            smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
              (cohomCast (by omega : 2 * q + (2 * d₂ - r) = 2 * d₂)
                (rationalSingularCupProduct _ (2 * q) (2 * d₂ - r) u v)) := by
          rintro _ rfl _ u v; rfl
        rw [hq2 (by omega) _ _ _]
        exact hpair.2
      · simp only [ha, ↓reduceDIte]
        -- Either `2 * p + a.val > 2 * d₁` or `2 * q + (k_rem - a.val) > 2 * d₂`:
        by_cases hgt₁ : 2 * d₁ < 2 * p + a.val
        · -- Vanishes because `H^{2p + a}(X) = 0`:
          have hzero : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
              (2 * (p + q)) k_rem RHS w₀ = 0 := by
            have h0c : complexificationMap _
                (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  (2 * (p + q)) k_rem RHS w₀) = 0 := by
              obtain ⟨γ₁, hγ₁, h1⟩ := exists_cinfDeRhamClass_rep (d := d₁)
                (M := ComplexPoints toSpecX)
                ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)).symm
                  (complexificationMap _ (irreducibleCycleClass (d := d₁) (p := p)
                    (toSpecC := toSpecX) η₁ hη₁)))
              obtain ⟨γ₂, hγ₂, h2⟩ := exists_cinfDeRhamClass_rep (d := d₂)
                (M := ComplexPoints toSpecY)
                ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)).symm
                  (complexificationMap _ (irreducibleCycleClass (d := d₂) (p := q)
                    (toSpecC := toSpecY) η₂ hη₂)))
              obtain ⟨δ₁, hδ₁, hd1⟩ := exists_cinfDeRhamClass_rep (d := d₁)
                (M := ComplexPoints toSpecX)
                ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val).symm
                  (complexificationMap _ α₁))
              obtain ⟨δ₂, hδ₂, hd2⟩ := exists_cinfDeRhamClass_rep (d := d₂)
                (M := ComplexPoints toSpecY)
                ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)).symm
                  (complexificationMap _ α₂))
              have hiso1 : complexificationMap _
                  (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) =
                  smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)
                    (cinfDeRhamClass γ₁ hγ₁) := by
                rw [h1, LinearEquiv.apply_symm_apply]
              have hiso2 : complexificationMap _
                  (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) =
                  smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)
                    (cinfDeRhamClass γ₂ hγ₂) := by
                rw [h2, LinearEquiv.apply_symm_apply]
              have hisod1 : complexificationMap _ α₁ =
                  smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val
                    (cinfDeRhamClass δ₁ hδ₁) := by
                rw [hd1, LinearEquiv.apply_symm_apply]
              have hisod2 : complexificationMap _ α₂ =
                  smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)
                    (cinfDeRhamClass δ₂ hδ₂) := by
                rw [hd2, LinearEquiv.apply_symm_apply]
              have hpb_x1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
                (fiberProdFst toSpecX toSpecY) rfl _ γ₁ hγ₁ hiso1
              have hpb_x2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
                (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ γ₂ hγ₂ hiso2
              have hpb_y1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
                (fiberProdFst toSpecX toSpecY) rfl _ δ₁ hδ₁ hisod1
              have hpb_y2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
                (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ δ₂ hδ₂ hisod2
              let pr₁H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
                (toSpecX := toSpecXY) (toSpecY := toSpecX) (fiberProdFst toSpecX toSpecY) rfl
              let pr₂H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
                (toSpecX := toSpecXY) (toSpecY := toSpecY) (fiberProdSnd toSpecX toSpecY)
                (fiberProdSnd_comm toSpecX toSpecY)
              have hRHS_iso := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
                (by omega : 2 * p + 2 * q = 2 * (p + q)) _ _ _
                (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
                  _ _ _ _ _ _ hpb_x1 hpb_x2)
              have hw0_iso := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
                (by omega : a.val + (k_rem - a.val) = k_rem) _ _ _
                (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
                  _ _ _ _ _ _ hpb_y1 hpb_y2)
              have hγδ0 : cinfWedge d₁ (ComplexPoints toSpecX) (2 * p) a.val γ₁ δ₁ = 0 := by
                have hsub := realCInfForm_subsingleton_of_gt (d := d₁)
                  (M := ComplexPoints toSpecX) hgt₁
                apply (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * p + a.val)).injective
                rw [map_zero]; exact hsub.elim _ _
              have hwedge0 : cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) k_rem
                  (cinfFormCastDeg (by omega) (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY)
                    (2 * p) (2 * q) (holomorphic_cinfPullbackForm pr₁H (2 * p) γ₁)
                    (holomorphic_cinfPullbackForm pr₂H (2 * q) γ₂)))
                  (cinfFormCastDeg (by omega) (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY)
                    a.val (k_rem - a.val) (holomorphic_cinfPullbackForm pr₁H a.val δ₁)
                    (holomorphic_cinfPullbackForm pr₂H (k_rem - a.val) δ₂))) = 0 := by
                have hsw := sp_fourfold_wedge_swap pr₁H pr₂H
                  (by omega : 2 * p + 2 * q = 2 * (p + q))
                  (by omega : 2 * (p + q) + (a.val + (k_rem - a.val)) = 2 * (d₁ + d₂))
                  γ₁ γ₂ δ₁ δ₂
                rw [hγδ0, map_zero, cinfWedge_zero_left, map_zero, smul_zero] at hsw
                have h0' := (cinfFormCastDeg (by omega :
                    2 * (p + q) + (a.val + (k_rem - a.val)) = 2 * (d₁ + d₂))).injective
                  (hsw.trans (map_zero _).symm)
                have hcast_r : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂)
                    (A : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)))
                    (B : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY) r₁),
                    cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) r₁ A B = 0 →
                    cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) r₂ A
                      (cinfFormCastDeg hr B) = 0 := by
                  rintro _ _ rfl A B h; exact h
                exact hcast_r (by omega : a.val + (k_rem - a.val) = k_rem) _ _ h0'
              have hcup := sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
                RHS w₀ _ _ _ _ hRHS_iso hw0_iso
              rw [hcup]
              have haux : ∀ (η : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY)
                  (2 * (p + q) + k_rem)) (hη : cinfExtDeriv _ _ _ η = 0),
                  η = 0 → cinfDeRhamClass η hη = 0 := by
                rintro _ _ rfl; rfl
              rw [haux _ _ hwedge0, LinearEquiv.map_zero]
            exact complexificationMap_injective _ (h0c.trans (map_zero _).symm)
          dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply]
          rw [hzero, map_zero, map_zero]
        · have hgt₂ : 2 * d₂ < 2 * q + (k_rem - a.val) := by omega
          have hzero : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
              (2 * (p + q)) k_rem RHS w₀ = 0 := by
            obtain ⟨γ₁, hγ₁, h1⟩ := exists_cinfDeRhamClass_rep (d := d₁)
              (M := ComplexPoints toSpecX)
              ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)).symm
                (complexificationMap _ (irreducibleCycleClass (d := d₁) (p := p)
                  (toSpecC := toSpecX) η₁ hη₁)))
            obtain ⟨γ₂, hγ₂, h2⟩ := exists_cinfDeRhamClass_rep (d := d₂)
              (M := ComplexPoints toSpecY)
              ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)).symm
                (complexificationMap _ (irreducibleCycleClass (d := d₂) (p := q)
                  (toSpecC := toSpecY) η₂ hη₂)))
            obtain ⟨δ₁, hδ₁, hd1⟩ := exists_cinfDeRhamClass_rep (d := d₁)
              (M := ComplexPoints toSpecX)
              ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val).symm
                (complexificationMap _ α₁))
            obtain ⟨δ₂, hδ₂, hd2⟩ := exists_cinfDeRhamClass_rep (d := d₂)
              (M := ComplexPoints toSpecY)
              ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)).symm
                (complexificationMap _ α₂))
            have hiso1 : complexificationMap _
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) =
                smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)
                  (cinfDeRhamClass γ₁ hγ₁) := by
              rw [h1, LinearEquiv.apply_symm_apply]
            have hiso2 : complexificationMap _
                (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) =
                smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)
                  (cinfDeRhamClass γ₂ hγ₂) := by
              rw [h2, LinearEquiv.apply_symm_apply]
            have hisod1 : complexificationMap _ α₁ =
                smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val
                  (cinfDeRhamClass δ₁ hδ₁) := by
              rw [hd1, LinearEquiv.apply_symm_apply]
            have hisod2 : complexificationMap _ α₂ =
                smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)
                  (cinfDeRhamClass δ₂ hδ₂) := by
              rw [hd2, LinearEquiv.apply_symm_apply]
            have hpb_x1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
              (fiberProdFst toSpecX toSpecY) rfl _ γ₁ hγ₁ hiso1
            have hpb_x2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ γ₂ hγ₂ hiso2
            have hpb_y1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
              (fiberProdFst toSpecX toSpecY) rfl _ δ₁ hδ₁ hisod1
            have hpb_y2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ δ₂ hδ₂ hisod2
            let pr₁H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
              (toSpecX := toSpecXY) (toSpecY := toSpecX) (fiberProdFst toSpecX toSpecY) rfl
            let pr₂H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
              (toSpecX := toSpecXY) (toSpecY := toSpecY) (fiberProdSnd toSpecX toSpecY)
              (fiberProdSnd_comm toSpecX toSpecY)
            have hRHS_iso := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
              (by omega : 2 * p + 2 * q = 2 * (p + q)) _ _ _
              (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
                _ _ _ _ _ _ hpb_x1 hpb_x2)
            have hw0_iso := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
              (by omega : a.val + (k_rem - a.val) = k_rem) _ _ _
              (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
                _ _ _ _ _ _ hpb_y1 hpb_y2)
            have hγδ0 : cinfWedge d₂ (ComplexPoints toSpecY) (2 * q) (k_rem - a.val) γ₂ δ₂ = 0 := by
              have hsub := realCInfForm_subsingleton_of_gt (d := d₂)
                (M := ComplexPoints toSpecY) hgt₂
              apply (cinfFormEquivReal d₂ (ComplexPoints toSpecY)
                (2 * q + (k_rem - a.val))).injective
              rw [map_zero]; exact hsub.elim _ _
            have hwedge0 : cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) k_rem
                (cinfFormCastDeg (by omega) (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY)
                  (2 * p) (2 * q) (holomorphic_cinfPullbackForm pr₁H (2 * p) γ₁)
                  (holomorphic_cinfPullbackForm pr₂H (2 * q) γ₂)))
                (cinfFormCastDeg (by omega) (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY)
                  a.val (k_rem - a.val) (holomorphic_cinfPullbackForm pr₁H a.val δ₁)
                  (holomorphic_cinfPullbackForm pr₂H (k_rem - a.val) δ₂))) = 0 := by
              have hsw := sp_fourfold_wedge_swap pr₁H pr₂H
                (by omega : 2 * p + 2 * q = 2 * (p + q))
                (by omega : 2 * (p + q) + (a.val + (k_rem - a.val)) = 2 * (d₁ + d₂))
                γ₁ γ₂ δ₁ δ₂
              rw [hγδ0, map_zero, cinfWedge_zero_right, map_zero, smul_zero] at hsw
              have h0' := (cinfFormCastDeg (by omega :
                  2 * (p + q) + (a.val + (k_rem - a.val)) = 2 * (d₁ + d₂))).injective
                (hsw.trans (map_zero _).symm)
              have hcast_r : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂)
                  (A : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)))
                  (B : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY) r₁),
                  cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) r₁ A B = 0 →
                  cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * (p + q)) r₂ A
                    (cinfFormCastDeg hr B) = 0 := by
                rintro _ _ rfl A B h; exact h
              exact hcast_r (by omega : a.val + (k_rem - a.val) = k_rem) _ _ h0'
            have hcup := sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY)
              RHS w₀ _ _ _ _ hRHS_iso hw0_iso
            have haux : ∀ (η : CInfDifferentialForm (d₁ + d₂) (ComplexPoints toSpecXY)
                (2 * (p + q) + k_rem)) (hη : cinfExtDeriv _ _ _ η = 0),
                η = 0 → cinfDeRhamClass η hη = 0 := by rintro _ _ rfl; rfl
            rw [haux _ _ hwedge0, LinearEquiv.map_zero] at hcup
            exact complexificationMap_injective _ (hcup.trans (map_zero _).symm)
          dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply]
          rw [hzero, map_zero, map_zero]
    rw [hLHS_pair, hRHS_val]
    let pr₁H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
      (toSpecX := toSpecXY) (toSpecY := toSpecX) (fiberProdFst toSpecX toSpecY) rfl
    let pr₂H := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
      (toSpecX := toSpecXY) (toSpecY := toSpecY) (fiberProdSnd toSpecX toSpecY)
      (fiberProdSnd_comm toSpecX toSpecY)
    have hgeom := subvarietyProd_coheight_and_smoothLocus (d₁ := d₁) (d₂ := d₂)
      (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ hη₁ η₂ hη₂
    -- Split into the 3 exact cases on `a.val`:
    by_cases ha : a.val = 2 * (d₁ - p)
    · -- **CASE 3 (`a = 2(d₁ - p), b = 2(d₂ - q)`)**: lift off `Z₁_sing` & `Z₂_sing` + Fubini!
      simp only [ha, ↓reduceDIte]
      let U₁ := subvarietySmoothAmbientOpen (d := d₁) toSpecX η₁
      let U₂ := subvarietySmoothAmbientOpen (d := d₂) toSpecY η₂
      have hsing₁ : ∀ y ∈ subvarietySingSet (toSpecC := toSpecX) η₁,
          ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight y := hdim₁.2.2
      have hsing₂ : ∀ y ∈ subvarietySingSet (toSpecC := toSpecY) η₂,
          ((q + 1 : ℕ) : ℕ∞) ≤ Order.coheight y := hdim₂.2.2
      have hcls₁_eq : 2 * d₁ - 2 * p = a.val := by omega
      have hcls₂_eq : 2 * d₂ - 2 * q = k_rem - a.val := by omega
      let cls₁ := (smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)).symm
        (complexificationMap _ (cohomCast hcls₁_eq.symm α₁))
      let cls₂ := (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)).symm
        (complexificationMap _ (cohomCast hcls₂_eq.symm α₂))
      obtain ⟨β₁, hα₁_cl, hα₁_cls⟩ := exists_closed_extZero_rep_compl_zariskiClosed
        (d := d₁) (c := p + 1) (k := 2 * p) (toSpecC := toSpecX)
        (subvarietySingSet (toSpecC := toSpecX) η₁)
        (isClosed_subvarietySingSet (toSpecC := toSpecX) η₁) hsing₁ U₁ rfl
        (by omega) (by omega) cls₁
      obtain ⟨β₂, hα₂_cl, hα₂_cls⟩ := exists_closed_extZero_rep_compl_zariskiClosed
        (d := d₂) (c := q + 1) (k := 2 * q) (toSpecC := toSpecY)
        (subvarietySingSet (toSpecC := toSpecY) η₂)
        (isClosed_subvarietySingSet (toSpecC := toSpecY) η₂) hsing₂ U₂ rfl
        (by omega) (by omega) cls₂
      let γ₁ := (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p)).symm
        (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ (2 * d₁ - 2 * p) β₁).val
      let γ₂ := (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q)).symm
        (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ (2 * d₂ - 2 * q) β₂).val
      let γW := cinfFormCastDeg (by omega : (2 * d₁ - 2 * p) + (2 * d₂ - 2 * q) = k_rem)
        (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * d₁ - 2 * p) (2 * d₂ - 2 * q)
          (holomorphic_cinfPullbackForm pr₁H (2 * d₁ - 2 * p) γ₁)
          (holomorphic_cinfPullbackForm pr₂H (2 * d₂ - 2 * q) γ₂))
      have hγW_cl : cinfExtDeriv (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW = 0 := by
        dsimp only [γW]
        exact sp_cinfExtDeriv_cast_zero (by omega)
          (sp_cinfExtDeriv_wedge_zero
            (by rw [holomorphic_cinfPullbackForm_extDeriv, hα₁_cl, map_zero])
            (by rw [holomorphic_cinfPullbackForm_extDeriv, hα₂_cl, map_zero]))
      have hγW_rep : (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).symm
          (complexificationMap _ w₀) = cinfDeRhamClass γW hγW_cl := by
        apply (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).injective
        rw [LinearEquiv.apply_symm_apply]
        have h1 : complexificationMap _ (cohomCast hcls₁_eq.symm α₁) =
            smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)
              (cinfDeRhamClass γ₁ hα₁_cl) := by
          rw [hα₁_cls]; dsimp only [cls₁]; rw [LinearEquiv.apply_symm_apply]
        have h2 : complexificationMap _ (cohomCast hcls₂_eq.symm α₂) =
            smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)
              (cinfDeRhamClass γ₂ hα₂_cl) := by
          rw [hα₂_cls]; dsimp only [cls₂]; rw [LinearEquiv.apply_symm_apply]
        have hpb1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
          (fiberProdFst toSpecX toSpecY) rfl _ γ₁ hα₁_cl h1
        have hpb2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ γ₂ hα₂_cl h2
        have hres := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
          (by omega : (2 * d₁ - 2 * p) + (2 * d₂ - 2 * q) = k_rem) _ _ _
          (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY) _ _ _ _ _ _ hpb1 hpb2)
        have hw0_eq : w₀ = cohomCast (by omega : (2 * d₁ - 2 * p) + (2 * d₂ - 2 * q) = k_rem)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
              (2 * d₁ - 2 * p) (2 * d₂ - 2 * q)
              (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                (fiberProdFst toSpecX toSpecY) rfl (2 * d₁ - 2 * p) (cohomCast hcls₁_eq.symm α₁))
              (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                (2 * d₂ - 2 * q) (cohomCast hcls₂_eq.symm α₂))) := by
          have haux : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha' : a₁ = a₂) (hb' : b₁ = b₂)
              (h1 : a₁ + b₁ = k_rem) (h2 : a₂ + b₂ = k_rem)
              (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₂)
              (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₂),
              cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ x y) =
              cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY)) a₁ b₁
                (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                  (fiberProdFst toSpecX toSpecY) rfl a₁ (cohomCast ha'.symm x))
                (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                  (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁
                  (cohomCast hb'.symm y))) := by
            rintro a₁ _ b₁ _ rfl rfl _ _ x y; rfl
          exact haux hcls₁_eq hcls₂_eq _ _ α₁ α₂
        rw [hw0_eq]; exact hres
      rw [hγW_rep]
      -- Rewrite LHS via `irreducibleCycleClass_pairing_eq_integral` on `X × Y`:
      have hLHS_int := irreducibleCycleClass_pairing_eq_integral (d := d₁ + d₂) (p := p + q)
        (toSpecC := toSpecXY) η₁₂ hη₁₂ γW hγW_cl
      rw [hLHS_int]
      -- Rewrite RHS factors via `irreducibleCycleClass_pairing_eq_integral` on `X` and `Y`:
      have hpair_X : ((smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * p + a.val = 2 * d₁)
              (rationalSingularCupProduct _ (2 * p) a.val
                (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) α₁)) :
            ℚ) : ℂ) =
          subvarietySmoothIntegral η₁ hη₁
            (subvarietySmoothPullbackForm η₁ hη₁ (2 * (d₁ - p))
              (realCInfCastDeg (by omega : 2 * d₁ - 2 * p = 2 * (d₁ - p))
                (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - 2 * p) γ₁))) := by
        rw [← irreducibleCycleClass_pairing_eq_integral (d := d₁) (p := p) (toSpecC := toSpecX)
          η₁ hη₁ γ₁ hα₁_cl, hα₁_cls]
        dsimp only [cls₁]
        have hcast_tr : ∀ {m : ℕ} (hm : 2 * d₁ - 2 * p = m)
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) m),
            ((smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
              (cohomCast (by omega : 2 * p + m = 2 * d₁)
                (rationalSingularCupProduct _ (2 * p) m
                  (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) u)) :
              ℚ) : ℂ) =
            deRhamPoincarePairing d₁ (ComplexPoints toSpecX) (by omega : 2 * p ≤ 2 * d₁)
              ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)).symm
                (complexificationMap _ (irreducibleCycleClass (d := d₁) (p := p)
                  (toSpecC := toSpecX) η₁ hη₁)))
              ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)).symm
                (complexificationMap _ (cohomCast hm.symm u))) := by
          rintro _ rfl u
          change _ = deRhamPoincarePairing d₁ (ComplexPoints toSpecX) (by omega : 2 * p ≤ 2 * d₁)
            ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)).symm
              (complexificationMap _ (irreducibleCycleClass (d := d₁) (p := p)
                (toSpecC := toSpecX) η₁ hη₁)))
            ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)).symm
              (complexificationMap _ u))
          obtain ⟨ηL, hηL, hL⟩ := exists_cinfDeRhamClass_rep (d := d₁) (M := ComplexPoints toSpecX)
            ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)).symm
              (complexificationMap _ (irreducibleCycleClass (d := d₁) (p := p)
                (toSpecC := toSpecX) η₁ hη₁)))
          obtain ⟨ηR, hηR, hR⟩ := exists_cinfDeRhamClass_rep (d := d₁) (M := ComplexPoints toSpecX)
            ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)).symm
              (complexificationMap _ u))
          rw [← hL, ← hR]
          have hLi : complexificationMap _
              (irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁) =
              smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * p)
                (cinfDeRhamClass ηL hηL) := by
            rw [hL, LinearEquiv.apply_symm_apply]
          have hRi : complexificationMap _ u =
              smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - 2 * p)
                (cinfDeRhamClass ηR hηR) := by
            rw [hR, LinearEquiv.apply_symm_apply]
          have hcup := sp_deRhamIso_cup (d := d₁) (toSpecZ := toSpecX)
            _ u ηL hηL ηR hηR hLi hRi
          have hca := sp_deRhamIso_cast (d := d₁) (toSpecZ := toSpecX)
            (by omega : 2 * p + (2 * d₁ - 2 * p) = 2 * d₁) _ _ _ hcup
          dsimp only [deRhamPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, LinearMap.flip_apply]
          rw [LinearEquiv.coe_toLinearMap, cinfDeRhamWedge_cinfDeRhamClass,
            cinfDeRhamCastDeg_cinfDeRhamClass, cinfDeRhamTraceTop_cinfDeRhamClass]
          have hcd : CInfDifferentialForm.castDeg (by omega : 2 * p + (2 * d₁ - 2 * p) = 2 * d₁)
              (cinfWedge d₁ (ComplexPoints toSpecX) (2 * p) (2 * d₁ - 2 * p) ηL ηR) =
              cinfFormCastDeg (by omega : 2 * p + (2 * d₁ - 2 * p) = 2 * d₁)
                (cinfWedge d₁ (ComplexPoints toSpecX) (2 * p) (2 * d₁ - 2 * p) ηL ηR) := by
            have haux : ∀ {a b : ℕ} (hab : a = b)
                (η : CInfDifferentialForm d₁ (ComplexPoints toSpecX) a),
                CInfDifferentialForm.castDeg hab η = cinfFormCastDeg hab η := by
              rintro a _ rfl η; rfl
            exact haux (by omega) _
          rw [hcd]
          exact (smoothProjective_canonicalTraceTopC_mem_rat (d := d₁)
            (toSpecC := toSpecX) _).choose_spec.symm.trans
            (sp_traceTopC_of_deRhamIso (d := d₁) (toSpecZ := toSpecX) _ _ _ hca)
        exact hcast_tr hcls₁_eq α₁
      have hpair_Y : ((smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
            (cohomCast (by omega : 2 * q + (k_rem - a.val) = 2 * d₂)
              (rationalSingularCupProduct _ (2 * q) (k_rem - a.val)
                (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) α₂)) :
            ℚ) : ℂ) =
          subvarietySmoothIntegral η₂ hη₂
            (subvarietySmoothPullbackForm η₂ hη₂ (2 * (d₂ - q))
              (realCInfCastDeg (by omega : 2 * d₂ - 2 * q = 2 * (d₂ - q))
                (cinfFormEquivReal d₂ (ComplexPoints toSpecY) (2 * d₂ - 2 * q) γ₂))) := by
        rw [← irreducibleCycleClass_pairing_eq_integral (d := d₂) (p := q) (toSpecC := toSpecY)
          η₂ hη₂ γ₂ hα₂_cl, hα₂_cls]
        dsimp only [cls₂]
        have hcast_tr : ∀ {m : ℕ} (hm : 2 * d₂ - 2 * q = m)
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) m),
            ((smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
              (cohomCast (by omega : 2 * q + m = 2 * d₂)
                (rationalSingularCupProduct _ (2 * q) m
                  (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) u)) :
              ℚ) : ℂ) =
            deRhamPoincarePairing d₂ (ComplexPoints toSpecY) (by omega : 2 * q ≤ 2 * d₂)
              ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)).symm
                (complexificationMap _ (irreducibleCycleClass (d := d₂) (p := q)
                  (toSpecC := toSpecY) η₂ hη₂)))
              ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)).symm
                (complexificationMap _ (cohomCast hm.symm u))) := by
          rintro _ rfl u
          change _ = deRhamPoincarePairing d₂ (ComplexPoints toSpecY) (by omega : 2 * q ≤ 2 * d₂)
            ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)).symm
              (complexificationMap _ (irreducibleCycleClass (d := d₂) (p := q)
                (toSpecC := toSpecY) η₂ hη₂)))
            ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)).symm
              (complexificationMap _ u))
          obtain ⟨ηL, hηL, hL⟩ := exists_cinfDeRhamClass_rep (d := d₂) (M := ComplexPoints toSpecY)
            ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)).symm
              (complexificationMap _ (irreducibleCycleClass (d := d₂) (p := q)
                (toSpecC := toSpecY) η₂ hη₂)))
          obtain ⟨ηR, hηR, hR⟩ := exists_cinfDeRhamClass_rep (d := d₂) (M := ComplexPoints toSpecY)
            ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)).symm
              (complexificationMap _ u))
          rw [← hL, ← hR]
          have hLi : complexificationMap _
              (irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂) =
              smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * q)
                (cinfDeRhamClass ηL hηL) := by
            rw [hL, LinearEquiv.apply_symm_apply]
          have hRi : complexificationMap _ u =
              smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂ - 2 * q)
                (cinfDeRhamClass ηR hηR) := by
            rw [hR, LinearEquiv.apply_symm_apply]
          have hcup := sp_deRhamIso_cup (d := d₂) (toSpecZ := toSpecY)
            _ u ηL hηL ηR hηR hLi hRi
          have hca := sp_deRhamIso_cast (d := d₂) (toSpecZ := toSpecY)
            (by omega : 2 * q + (2 * d₂ - 2 * q) = 2 * d₂) _ _ _ hcup
          dsimp only [deRhamPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, LinearMap.flip_apply]
          rw [LinearEquiv.coe_toLinearMap, cinfDeRhamWedge_cinfDeRhamClass,
            cinfDeRhamCastDeg_cinfDeRhamClass, cinfDeRhamTraceTop_cinfDeRhamClass]
          have hcd : CInfDifferentialForm.castDeg (by omega : 2 * q + (2 * d₂ - 2 * q) = 2 * d₂)
              (cinfWedge d₂ (ComplexPoints toSpecY) (2 * q) (2 * d₂ - 2 * q) ηL ηR) =
              cinfFormCastDeg (by omega : 2 * q + (2 * d₂ - 2 * q) = 2 * d₂)
                (cinfWedge d₂ (ComplexPoints toSpecY) (2 * q) (2 * d₂ - 2 * q) ηL ηR) := by
            have haux : ∀ {a b : ℕ} (hab : a = b)
                (η : CInfDifferentialForm d₂ (ComplexPoints toSpecY) a),
                CInfDifferentialForm.castDeg hab η = cinfFormCastDeg hab η := by
              rintro a _ rfl η; rfl
            exact haux (by omega) _
          rw [hcd]
          exact (smoothProjective_canonicalTraceTopC_mem_rat (d := d₂)
            (toSpecC := toSpecY) _).choose_spec.symm.trans
            (sp_traceTopC_of_deRhamIso (d := d₂) (toSpecZ := toSpecY) _ _ _ hca)
        exact hcast_tr hcls₂_eq α₂
      rw [Rat.cast_mul, hpair_X, hpair_Y]
      exact subvarietySmoothIntegral_prod_wedge_eq_mul (d₁ := d₁) (d₂ := d₂) (p := p) (q := q)
        (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ hη₁ η₂ hη₂ hp hq β₁ β₂
    · -- **CASES 1 & 2 (`a ≠ 2(d₁ - p)`)**: lift off `Z₁` (`a > 2(d₁-p)`) or `Z₂` (`a < 2(d₁-p)`):
      simp only [ha, ↓reduceDIte, Rat.cast_zero]
      by_cases hgt₁ : 2 * d₁ < a.val
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt
          (d := d₁) (toSpecC := toSpecX) hgt₁
        have h0 : w₀ = 0 := by
          dsimp only [w₀]; rw [hsub.elim α₁ 0, LinearMap.map_zero, LinearMap.zero_apply,
            LinearMap.map_zero]
        rw [h0, LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
      by_cases hgt₂ : 2 * d₂ < k_rem - a.val
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt
          (d := d₂) (toSpecC := toSpecY) hgt₂
        have h0 : w₀ = 0 := by
          dsimp only [w₀]; rw [hsub.elim α₂ 0, LinearMap.map_zero, LinearMap.map_zero]
        rw [h0, LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
      by_cases hcase1 : 2 * (d₁ - p) < a.val
      · -- Case 1: `2 * d₁ - a.val < 2 * p`, lift `α₁` off `Z₁ = closure {η₁}` (`c = p`)!
        let U₁ : Opens (ComplexPoints toSpecX) :=
          ⟨{x | x.toSchemePoint ∉ closure ({η₁} : Set X)},
            isClosed_closure.isOpen_compl.preimage
              (continuous_toSchemePoint_of_isProjective toSpecX)⟩
        have hcod₁ : ∀ y ∈ closure ({η₁} : Set X), (p : ℕ∞) ≤ Order.coheight y := fun y hy ↦ by
          rw [← hη₁]
          by_cases hyeq : y = η₁
          · rw [hyeq]
          · have hsp : η₁ ⤳ y := specializes_iff_mem_closure.mpr hy
            have hlt : y < η₁ :=
              lt_iff_le_not_ge.mpr ⟨hsp, fun h ↦ hyeq (hsp.antisymm h).eq.symm⟩
            exact le_trans le_self_add (Order.coheight_add_one_le hlt)
        have hdeg₁ : 2 * d₁ - (2 * d₁ - a.val) = a.val := by omega
        let cls₁ := (smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX)
          (2 * d₁ - (2 * d₁ - a.val))).symm (complexificationMap _ (cohomCast hdeg₁.symm α₁))
        obtain ⟨β₁, hγ₁_cl, hγ₁_cls⟩ := exists_closed_extZero_rep_compl_zariskiClosed
          (d := d₁) (c := p) (k := 2 * d₁ - a.val) (toSpecC := toSpecX)
          (closure ({η₁} : Set X)) isClosed_closure hcod₁ U₁ rfl
          (by omega) (by omega) cls₁
        obtain ⟨γ₂, hγ₂_cl, hγ₂_cls⟩ := exists_cinfDeRhamClass_rep (d := d₂)
          (M := ComplexPoints toSpecY)
          ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)).symm
            (complexificationMap _ α₂))
        let γ₁ := (cinfFormEquivReal d₁ (ComplexPoints toSpecX) (2 * d₁ - (2 * d₁ - a.val))).symm
          (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ (2 * d₁ - (2 * d₁ - a.val)) β₁).val
        let γW := cinfFormCastDeg (by omega : (2 * d₁ - (2 * d₁ - a.val)) + (k_rem - a.val) = k_rem)
          (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) (2 * d₁ - (2 * d₁ - a.val)) (k_rem - a.val)
            (holomorphic_cinfPullbackForm pr₁H (2 * d₁ - (2 * d₁ - a.val)) γ₁)
            (holomorphic_cinfPullbackForm pr₂H (k_rem - a.val) γ₂))
        have hγW_cl : cinfExtDeriv (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW = 0 := by
          dsimp only [γW]
          exact sp_cinfExtDeriv_cast_zero (by omega)
            (sp_cinfExtDeriv_wedge_zero
              (by rw [holomorphic_cinfPullbackForm_extDeriv, hγ₁_cl, map_zero])
              (by rw [holomorphic_cinfPullbackForm_extDeriv, hγ₂_cl, map_zero]))
        have hγW_rep : (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).symm
            (complexificationMap _ w₀) = cinfDeRhamClass γW hγW_cl := by
          apply (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).injective
          rw [LinearEquiv.apply_symm_apply]
          have h1 : complexificationMap _ (cohomCast hdeg₁.symm α₁) =
              smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁ - (2 * d₁ - a.val))
                (cinfDeRhamClass γ₁ hγ₁_cl) := by
            rw [hγ₁_cls]; dsimp only [cls₁]; rw [LinearEquiv.apply_symm_apply]
          have h2 : complexificationMap _ α₂ =
              smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (k_rem - a.val)
                (cinfDeRhamClass γ₂ hγ₂_cl) := by
            rw [hγ₂_cls, LinearEquiv.apply_symm_apply]
          have hpb1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
            (fiberProdFst toSpecX toSpecY) rfl _ γ₁ hγ₁_cl h1
          have hpb2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ γ₂ hγ₂_cl h2
          have hres := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
            (by omega : (2 * d₁ - (2 * d₁ - a.val)) + (k_rem - a.val) = k_rem) _ _ _
            (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY) _ _ _ _ _ _ hpb1 hpb2)
          have hw0_eq : w₀ =
              cohomCast (by omega : (2 * d₁ - (2 * d₁ - a.val)) + (k_rem - a.val) = k_rem)
                (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  (2 * d₁ - (2 * d₁ - a.val)) (k_rem - a.val)
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                    (fiberProdFst toSpecX toSpecY) rfl (2 * d₁ - (2 * d₁ - a.val))
                    (cohomCast hdeg₁.symm α₁))
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                    (k_rem - a.val) α₂)) := by
            have haux : ∀ {a₁ a₂ : ℕ} (ha' : a₁ = a₂) (h1 : a₁ + (k_rem - a.val) = k_rem)
                (h2 : a₂ + (k_rem - a.val) = k_rem)
                (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₂),
                cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ (k_rem - a.val) x α₂) =
                cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  a₁ (k_rem - a.val)
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                    (fiberProdFst toSpecX toSpecY) rfl a₁ (cohomCast ha'.symm x))
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                    (k_rem - a.val) α₂)) := by
              rintro a₁ _ rfl _ _ x; rfl
            exact haux hdeg₁ _ _ α₁
          rw [hw0_eq]; exact hres
        rw [hγW_rep, irreducibleCycleClass_pairing_eq_integral (d := d₁ + d₂) (p := p + q)
          (toSpecC := toSpecXY) η₁₂ hη₁₂ γW hγW_cl]
        have hpb0 : subvarietySmoothPullbackForm η₁₂ hη₁₂ (2 * ((d₁ + d₂) - (p + q)))
            (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
              (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW)) = 0 := by
          let _ := subvarietySmoothChartedSpace (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
          let _ := subvarietySmoothIsManifold (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
          let _ := isManifold_real_infty ((d₁ + d₂) - (p + q))
            (subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂)
          apply RealCInfForm.ext; intro e he w
          by_cases hw : w ∈ e.target
          · let ι₁₂G := subvarietySmoothGlobalInclusion (d := d₁ + d₂) (p := p + q)
              (toSpecC := toSpecXY) η₁₂ hη₁₂
            let cXY := chartAt (Fin (d₁ + d₂) → ℂ) (e.symm w).val
            dsimp only [subvarietySmoothPullbackForm]
            rw [realCInfPullbackForm_inChart_of_mem ι₁₂G _ he (chart_mem_atlas _ _) hw
              (mem_chart_source _ _)]
            have hγW0 : (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
                (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW)).inChart
                cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
              have hcast0 : ∀ {r₁ r₂ : ℕ}
                  (h1 : (2 * d₁ - (2 * d₁ - a.val)) + (k_rem - a.val) = r₁) (h2 : r₁ = r₂)
                  (η : RealCInfForm (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecXY)
                    ((2 * d₁ - (2 * d₁ - a.val)) + (k_rem - a.val))),
                  η.inChart cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 →
                  (realCInfCastDeg h2 (realFormCastDeg h1 η)).inChart
                    cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
                rintro _ _ rfl rfl η h0; exact h0
              dsimp only [γW]
              rw [cinfFormEquivReal_castDeg, cinfFormEquivReal_wedge]
              refine hcast0 (by omega) (by omega) _ ?_
              let cX := chartAt (Fin d₁ → ℂ)
                ((holomorphic_toRealSmoothMap pr₁H).toFun (e.symm w).val)
              have hnotU₁ : (holomorphic_toRealSmoothMap pr₁H).toFun (e.symm w).val ∉
                  (U₁ : Set (ComplexPoints toSpecX)) := by
                have hmem := (hgeom.2.1 (e.symm w).val).mp (e.symm w).prop.1
                rw [subvarietyComplexPoints_eq_preimage] at hmem
                intro hU; exact hU hmem.1
              change altWedge ((realCInfPullbackForm (holomorphic_toRealSmoothMap pr₁H)
                (2 * d₁ - (2 * d₁ - a.val))
                (compactCInfExtendByZeroForm (Fin d₁ → ℂ) U₁ _ β₁).val).inChart
                cXY (chart_mem_atlas _ _) (cXY (e.symm w).val)) _ = 0
              rw [realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap pr₁H) _
                (chart_mem_atlas _ _) (chart_mem_atlas _ _)
                (cXY.map_source (mem_chart_source _ _))
                (by rw [cXY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
                cXY.left_inv (mem_chart_source _ _),
                compactCInfExtendByZeroForm_inChart_of_notMem U₁ β₁ (chart_mem_atlas _ _)
                  (by rw [cX.left_inv (mem_chart_source _ _)]; exact hnotU₁)]
              have h0clm :
                  (0 : (Fin d₁ → ℂ) [⋀^Fin (2 * d₁ - (2 * d₁ - a.val))]→L[ℝ]
                    ℂ).compContinuousLinearMap
                  (fderiv ℝ (cX ∘ (holomorphic_toRealSmoothMap pr₁H).toFun ∘ cXY.symm)
                    (cXY (e.symm w).val)) = 0 := by ext _; rfl
              rw [h0clm, altWedge_zero_left_form]
            change ((realCInfCastDeg _ _).inChart cXY (chart_mem_atlas _ _)
              (cXY (e.symm w).val)).compContinuousLinearMap _ = _
            rw [hγW0]; ext _; rfl
          · rw [(subvarietySmoothPullbackForm _ _ _ _).zero_outside e he w hw]; rfl
        rw [hpb0]
        exact subvarietySmoothIntegral_zero η₁₂ hη₁₂
      · -- Case 2: `2 * d₂ - (k_rem - a.val) < 2 * q`, lift `α₂` off `Z₂ = closure {η₂}` (`c = q`)!
        have hcase2 : 2 * (d₂ - q) < k_rem - a.val := by omega
        let U₂ : Opens (ComplexPoints toSpecY) :=
          ⟨{y | y.toSchemePoint ∉ closure ({η₂} : Set Y)},
            isClosed_closure.isOpen_compl.preimage
              (continuous_toSchemePoint_of_isProjective toSpecY)⟩
        have hcod₂ : ∀ y ∈ closure ({η₂} : Set Y), (q : ℕ∞) ≤ Order.coheight y := fun y hy ↦ by
          rw [← hη₂]
          by_cases hyeq : y = η₂
          · rw [hyeq]
          · have hsp : η₂ ⤳ y := specializes_iff_mem_closure.mpr hy
            have hlt : y < η₂ :=
              lt_iff_le_not_ge.mpr ⟨hsp, fun h ↦ hyeq (hsp.antisymm h).eq.symm⟩
            exact le_trans le_self_add (Order.coheight_add_one_le hlt)
        have hdeg₂ : 2 * d₂ - (2 * d₂ - (k_rem - a.val)) = k_rem - a.val := by omega
        let cls₂ := (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY)
          (2 * d₂ - (2 * d₂ - (k_rem - a.val)))).symm
          (complexificationMap _ (cohomCast hdeg₂.symm α₂))
        obtain ⟨β₂, hγ₂_cl, hγ₂_cls⟩ := exists_closed_extZero_rep_compl_zariskiClosed
          (d := d₂) (c := q) (k := 2 * d₂ - (k_rem - a.val)) (toSpecC := toSpecY)
          (closure ({η₂} : Set Y)) isClosed_closure hcod₂ U₂ rfl
          (by omega) (by omega) cls₂
        obtain ⟨γ₁, hγ₁_cl, hγ₁_cls⟩ := exists_cinfDeRhamClass_rep (d := d₁)
          (M := ComplexPoints toSpecX)
          ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val).symm
            (complexificationMap _ α₁))
        let γ₂ := (cinfFormEquivReal d₂ (ComplexPoints toSpecY)
          (2 * d₂ - (2 * d₂ - (k_rem - a.val)))).symm
          (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂
            (2 * d₂ - (2 * d₂ - (k_rem - a.val))) β₂).val
        let γW := cinfFormCastDeg (by omega : a.val + (2 * d₂ - (2 * d₂ - (k_rem - a.val))) = k_rem)
          (cinfWedge (d₁ + d₂) (ComplexPoints toSpecXY) a.val (2 * d₂ - (2 * d₂ - (k_rem - a.val)))
            (holomorphic_cinfPullbackForm pr₁H a.val γ₁)
            (holomorphic_cinfPullbackForm pr₂H (2 * d₂ - (2 * d₂ - (k_rem - a.val))) γ₂))
        have hγW_cl : cinfExtDeriv (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW = 0 := by
          dsimp only [γW]
          exact sp_cinfExtDeriv_cast_zero (by omega)
            (sp_cinfExtDeriv_wedge_zero
              (by rw [holomorphic_cinfPullbackForm_extDeriv, hγ₁_cl, map_zero])
              (by rw [holomorphic_cinfPullbackForm_extDeriv, hγ₂_cl, map_zero]))
        have hγW_rep : (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).symm
            (complexificationMap _ w₀) = cinfDeRhamClass γW hγW_cl := by
          apply (smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := toSpecXY) k_rem).injective
          rw [LinearEquiv.apply_symm_apply]
          have h1 : complexificationMap _ α₁ =
              smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) a.val
                (cinfDeRhamClass γ₁ hγ₁_cl) := by
            rw [hγ₁_cls, LinearEquiv.apply_symm_apply]
          have h2 : complexificationMap _ (cohomCast hdeg₂.symm α₂) =
              smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY)
                (2 * d₂ - (2 * d₂ - (k_rem - a.val))) (cinfDeRhamClass γ₂ hγ₂_cl) := by
            rw [hγ₂_cls]; dsimp only [cls₂]; rw [LinearEquiv.apply_symm_apply]
          have hpb1 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₁)
            (fiberProdFst toSpecX toSpecY) rfl _ γ₁ hγ₁_cl h1
          have hpb2 := sp_deRhamIso_pullback (dZ := d₁ + d₂) (dW := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) _ γ₂ hγ₂_cl h2
          have hres := sp_deRhamIso_cast (d := d₁ + d₂) (toSpecZ := toSpecXY)
            (by omega : a.val + (2 * d₂ - (2 * d₂ - (k_rem - a.val))) = k_rem) _ _ _
            (sp_deRhamIso_cup (d := d₁ + d₂) (toSpecZ := toSpecXY) _ _ _ _ _ _ hpb1 hpb2)
          have hw0_eq : w₀ =
              cohomCast (by omega : a.val + (2 * d₂ - (2 * d₂ - (k_rem - a.val))) = k_rem)
                (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  a.val (2 * d₂ - (2 * d₂ - (k_rem - a.val)))
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                    (fiberProdFst toSpecX toSpecY) rfl a.val α₁)
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                    (2 * d₂ - (2 * d₂ - (k_rem - a.val))) (cohomCast hdeg₂.symm α₂))) := by
            have haux : ∀ {b₁ b₂ : ℕ} (hb' : b₁ = b₂) (h1 : a.val + b₁ = k_rem)
                (h2 : a.val + b₂ = k_rem)
                (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₂),
                cohomCast h2 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
                  (toSpecX := toSpecX) (toSpecY := toSpecY) a.val b₂ α₁ y) =
                cohomCast h1 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
                  a.val b₁
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
                    (fiberProdFst toSpecX toSpecY) rfl a.val α₁)
                  (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
                    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
                    b₁ (cohomCast hb'.symm y))) := by
              rintro b₁ _ rfl _ _ y; rfl
            exact haux hdeg₂ _ _ α₂
          rw [hw0_eq]; exact hres
        rw [hγW_rep, irreducibleCycleClass_pairing_eq_integral (d := d₁ + d₂) (p := p + q)
          (toSpecC := toSpecXY) η₁₂ hη₁₂ γW hγW_cl]
        have hpb0 : subvarietySmoothPullbackForm η₁₂ hη₁₂ (2 * ((d₁ + d₂) - (p + q)))
            (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
              (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW)) = 0 := by
          let _ := subvarietySmoothChartedSpace (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
          let _ := subvarietySmoothIsManifold (d₁ + d₂) (p + q) toSpecXY η₁₂ hη₁₂
          let _ := isManifold_real_infty ((d₁ + d₂) - (p + q))
            (subvarietySmoothComplexPoints (toSpecC := toSpecXY) η₁₂)
          apply RealCInfForm.ext; intro e he w
          by_cases hw : w ∈ e.target
          · let ι₁₂G := subvarietySmoothGlobalInclusion (d := d₁ + d₂) (p := p + q)
              (toSpecC := toSpecXY) η₁₂ hη₁₂
            let cXY := chartAt (Fin (d₁ + d₂) → ℂ) (e.symm w).val
            dsimp only [subvarietySmoothPullbackForm]
            rw [realCInfPullbackForm_inChart_of_mem ι₁₂G _ he (chart_mem_atlas _ _) hw
              (mem_chart_source _ _)]
            have hγW0 : (realCInfCastDeg (by omega : k_rem = 2 * ((d₁ + d₂) - (p + q)))
                (cinfFormEquivReal (d₁ + d₂) (ComplexPoints toSpecXY) k_rem γW)).inChart
                cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
              have hcast0 : ∀ {r₁ r₂ : ℕ}
                  (h1 : a.val + (2 * d₂ - (2 * d₂ - (k_rem - a.val))) = r₁) (h2 : r₁ = r₂)
                  (η : RealCInfForm (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecXY)
                    (a.val + (2 * d₂ - (2 * d₂ - (k_rem - a.val))))),
                  η.inChart cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 →
                  (realCInfCastDeg h2 (realFormCastDeg h1 η)).inChart
                    cXY (chart_mem_atlas _ _) (cXY (e.symm w).val) = 0 := by
                rintro _ _ rfl rfl η h0; exact h0
              dsimp only [γW]
              rw [cinfFormEquivReal_castDeg, cinfFormEquivReal_wedge]
              refine hcast0 (by omega) (by omega) _ ?_
              let cY := chartAt (Fin d₂ → ℂ)
                ((holomorphic_toRealSmoothMap pr₂H).toFun (e.symm w).val)
              have hnotU₂ : (holomorphic_toRealSmoothMap pr₂H).toFun (e.symm w).val ∉
                  (U₂ : Set (ComplexPoints toSpecY)) := by
                have hmem := (hgeom.2.1 (e.symm w).val).mp (e.symm w).prop.1
                simp only [subvarietyComplexPoints_eq_preimage] at hmem
                intro hU; exact hU hmem.2
              change altWedge _ ((realCInfPullbackForm (holomorphic_toRealSmoothMap pr₂H)
                (2 * d₂ - (2 * d₂ - (k_rem - a.val)))
                (compactCInfExtendByZeroForm (Fin d₂ → ℂ) U₂ _ β₂).val).inChart
                cXY (chart_mem_atlas _ _) (cXY (e.symm w).val)) = 0
              rw [realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap pr₂H) _
                (chart_mem_atlas _ _) (chart_mem_atlas _ _)
                (cXY.map_source (mem_chart_source _ _))
                (by rw [cXY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
                cXY.left_inv (mem_chart_source _ _),
                compactCInfExtendByZeroForm_inChart_of_notMem U₂ β₂ (chart_mem_atlas _ _)
                  (by rw [cY.left_inv (mem_chart_source _ _)]; exact hnotU₂)]
              have h0clm :
                  (0 : (Fin d₂ → ℂ) [⋀^Fin (2 * d₂ - (2 * d₂ - (k_rem - a.val)))]→L[ℝ]
                    ℂ).compContinuousLinearMap
                  (fderiv ℝ (cY ∘ (holomorphic_toRealSmoothMap pr₂H).toFun ∘ cXY.symm)
                    (cXY (e.symm w).val)) = 0 := by ext _; rfl
              rw [h0clm, altWedge_zero_right_form]
            change ((realCInfCastDeg _ _).inChart cXY (chart_mem_atlas _ _)
              (cXY (e.symm w).val)).compContinuousLinearMap _ = _
            rw [hγW0]; ext _; rfl
          · rw [(subvarietySmoothPullbackForm _ _ _ _).zero_outside e he w hw]; rfl
        rw [hpb0]
        exact subvarietySmoothIntegral_zero η₁₂ hη₁₂

/-- **CLOSURE UNDER EXTERNAL ALGEBRAIC CYCLE PRODUCT (`externalProd_mem_canonicalAlgebraicClasses`)**:
For every `X^{d₁}, Y^{d₂}` and every `α ∈ Alg^p(X)`, `β ∈ Alg^q(Y)`:
`cohomCast _ (pr₁^* α ⌣ pr₂^* β) ∈ Alg^{p + q}(X × Y)`! -/
theorem externalProd_mem_canonicalAlgebraicClasses {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hα : α ∈ canonicalAlgebraicClasses d₁ toSpecX p)
    (hβ : β ∈ canonicalAlgebraicClasses d₂ toSpecY q) :
    cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) α β) ∈
      canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) (p + q) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  obtain ⟨z₁, hz₁⟩ := hα
  obtain ⟨z₂, hz₂⟩ := hβ
  rw [← hz₁, ← hz₂]
  have hfin₁ : (Function.support fun η₁ : X ↦
      if hη₁ : Order.coheight η₁ = (p : ℕ∞) then
        (z₁.val η₁) • irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁
      else 0).Finite := by
    have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecX
    refine (algebraicCycle_support_finite_of_compact z₁.val).subset fun η hηs h0 ↦ ?_
    rw [Function.mem_support] at hηs
    apply hηs
    by_cases hη : Order.coheight η = (p : ℕ∞)
    · simp [hη, h0]
    · simp [hη]
  have hfin₂ : (Function.support fun η₂ : Y ↦
      if hη₂ : Order.coheight η₂ = (q : ℕ∞) then
        (z₂.val η₂) • irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂
      else 0).Finite := by
    have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
    refine (algebraicCycle_support_finite_of_compact z₂.val).subset fun η hηs h0 ↦ ?_
    rw [Function.mem_support] at hηs
    apply hηs
    by_cases hη : Order.coheight η = (q : ℕ∞)
    · simp [hη, h0]
    · simp [hη]
  change cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q)
        (∑ᶠ η₁ : X, if hη₁ : Order.coheight η₁ = (p : ℕ∞) then
          (z₁.val η₁) • irreducibleCycleClass (d := d₁) (p := p) (toSpecC := toSpecX) η₁ hη₁
        else 0)
        (∑ᶠ η₂ : Y, if hη₂ : Order.coheight η₂ = (q : ℕ∞) then
          (z₂.val η₂) • irreducibleCycleClass (d := d₂) (p := q) (toSpecC := toSpecY) η₂ hη₂
        else 0)) ∈ canonicalAlgebraicClasses (d₁ + d₂) toSpecXY (p + q)
  rw [finsum_eq_sum _ hfin₁, finsum_eq_sum _ hfin₂]
  simp only [map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun η₂ _ ↦ Submodule.sum_mem _ fun η₁ _ ↦ ?_
  by_cases hη₁ : Order.coheight η₁ = (p : ℕ∞)
  · by_cases hη₂ : Order.coheight η₂ = (q : ℕ∞)
    · rw [dite_eq_left_of_eq_true (eq_true hη₁), dite_eq_left_of_eq_true (eq_true hη₂)]
      simp only [map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      let η₁₂ := subvarietyProdGenericPoint (toSpecX := toSpecX) (toSpecY := toSpecY) η₁ η₂
      have hη₁₂ : Order.coheight η₁₂ = ((p + q : ℕ) : ℕ∞) :=
        (subvarietyProd_coheight_and_smoothLocus (d₁ := d₁) (d₂ := d₂) η₁ hη₁ η₂ hη₂).1
      rw [← irreducibleCycleClass_prod_eq_externalProd (d₁ := d₁) (d₂ := d₂) η₁ hη₁ η₂ hη₂]
      exact ⟨singleCodimCycle η₁₂ hη₁₂ 1, by
        rw [smoothProjective_canonicalCycleClassMap_single, one_smul]⟩
    · rw [dite_eq_right_of_eq_false (eq_false hη₂), map_zero, map_zero]
      exact Submodule.zero_mem _
  · rw [dite_eq_right_of_eq_false (eq_false hη₁), map_zero, LinearMap.zero_apply, map_zero]
    exact Submodule.zero_mem _

/-- **ALGEBRAICITY OF THE FIRST PROJECTION PULLBACK**
(`prodFst_pullback_mem_canonicalAlgebraicClasses`):
For every `X^{d₁}, Y^{d₂}`, every `p : ℕ`, and every `α ∈ Alg^p(X)`, `pr₁^* α ∈ Alg^p(X × Y)`! -/
theorem prodFst_pullback_mem_canonicalAlgebraicClasses {X Y : Scheme.{u}} {d₁ d₂ p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ canonicalAlgebraicClasses d₁ toSpecX p) :
    smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) rfl (2 * p) α ∈
      canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) p := by
  have hmem := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂) (p := p) (q := 0)
    (toSpecX := toSpecX) (toSpecY := toSpecY) hα
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d₂) (toSpecC := toSpecY))
  have heq : cohomCast (by omega : 2 * p + 2 * 0 = 2 * (p + 0))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * 0) α
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))) =
      smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) rfl (2 * p) α := by
    dsimp only [smoothProjective_externalProd, LinearMap.comp_apply, LinearMap.flip_apply]
    have hpb1 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) 0
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
        rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) :=
      singularCohomologyPullback_cupUnit _
    rw [hpb1]
    exact rationalSingularCupProduct_one_right _ (2 * p) _
  rwa [heq] at hmem

/-- **ALGEBRAICITY OF THE SECOND PROJECTION PULLBACK (`prodSnd_pullback_mem_canonicalAlgebraicClasses`)**:
For every `X^{d₁}, Y^{d₂}`, every `q : ℕ`, and every `β ∈ Alg^q(Y)`, `pr₂^* β ∈ Alg^q(X × Y)`! -/
theorem prodSnd_pullback_mem_canonicalAlgebraicClasses {X Y : Scheme.{u}} {d₁ d₂ q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d₂ toSpecY q) :
    smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * q) β ∈
      canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) q := by
  have hmem := externalProd_mem_canonicalAlgebraicClasses (d₁ := d₁) (d₂ := d₂) (p := 0) (q := q)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d₁) (toSpecC := toSpecX)) hβ
  have hcast_alg : ∀ {a b : ℕ} (hab : a = b)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
        (2 * a)),
      x ∈ canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) a →
      cohomCast (by omega : 2 * a = 2 * b) x ∈
        canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) b := by
    rintro a _ rfl x hx; exact hx
  have hmem' := hcast_alg (Nat.zero_add q) _ hmem
  have heq : cohomCast (by omega : 2 * (0 + q) = 2 * q)
      (cohomCast (by omega : 2 * 0 + 2 * q = 2 * (0 + q))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * 0) (2 * q)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) β)) =
      smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * q) β := by
    rw [cohomCast_comp]
    dsimp only [smoothProjective_externalProd, LinearMap.comp_apply, LinearMap.flip_apply]
    have hpb1 : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) rfl 0
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) =
        rationalSingularCupUnit (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) :=
      singularCohomologyPullback_cupUnit _
    rw [hpb1]
    exact rationalSingularCupProduct_one_left _ (2 * q) _
  rwa [heq] at hmem'

end ExternalCycleProduct

end HodgeConjecture.Research
