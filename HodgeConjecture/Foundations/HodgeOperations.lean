/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.PolarizedHodge

/-!
# Operations on Pure Rational Hodge Structures (`V ⊕ W` and Internal Hom)

This file develops functorial algebraic operations on pure `ℚ`-Hodge structures:
1. **Direct Sum** `PureHodgeStructure.directSum V W` of two weight-`k` pure Hodge structures,
   with exact characterization of Hodge classes:
   `(v, w) ∈ (V.directSum W).hodgeClasses ↔ v ∈ V.hodgeClasses ∧ w ∈ W.hodgeClasses`.
2. **Internal Hom Hodge Filtration / Bidegree `(0, 0)` Characterization** (`hodgeHomPiece`):
   for two weight-`k` pure Hodge structures `V, W`, a rational linear map `f : V →ₗ[ℚ] W` lies
   in the `(0, 0)`-component of `ℂ ⊗[ℚ] (V →ₗ[ℚ] W)` **if and only if** `f` is a
   `HodgeMorphism V W` (`mem_hodgeHomPiece_zero_iff_isHodgeMorphism`).
3. **Bijectivity & Inverse Closure of Hodge Morphisms** (`HodgeMorphism.inv_of_bijective`):
   if a `HodgeMorphism f : V → W` is bijective on underlying `ℚ`-vector spaces, then its
   inverse `f⁻¹ : W → V` is **automatically** a `HodgeMorphism W V`! (Crucial for proving
   that `End_HS(T(S)_ℚ)` of a K3 surface is a division algebra.)
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture

-- === SECTION 1: Direct Sum of Pure ℚ-Hodge Structures (V ⊕ W) ===

/-- Canonical `ℂ`-linear first projection `ℂ ⊗[ℚ] (V × W) →ₗ[ℂ] ℂ ⊗[ℚ] V`. -/
def complexifyFst {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    Complexification (V × W) →ₗ[ℂ] Complexification V :=
  (LinearMap.fst ℚ V W).baseChange ℂ

/-- Canonical `ℂ`-linear second projection `ℂ ⊗[ℚ] (V × W) →ₗ[ℂ] ℂ ⊗[ℚ] W`. -/
def complexifySnd {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    Complexification (V × W) →ₗ[ℂ] Complexification W :=
  (LinearMap.snd ℚ V W).baseChange ℂ

/-- Canonical `ℂ`-linear left inclusion `ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ ⊗[ℚ] (V × W)`. -/
def complexifyInl {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    Complexification V →ₗ[ℂ] Complexification (V × W) :=
  (LinearMap.inl ℚ V W).baseChange ℂ

/-- Canonical `ℂ`-linear right inclusion `ℂ ⊗[ℚ] W →ₗ[ℂ] ℂ ⊗[ℚ] (V × W)`. -/
def complexifyInr {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    Complexification W →ₗ[ℂ] Complexification (V × W) :=
  (LinearMap.inr ℚ V W).baseChange ℂ

lemma complexifyInl_fst_add_inr_snd {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (x : Complexification (V × W)) :
    complexifyInl (complexifyFst x) + complexifyInr (complexifySnd x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z p =>
    rcases p with ⟨v, w⟩
    change z ⊗ₜ[ℚ] (v, (0 : W)) + z ⊗ₜ[ℚ] ((0 : V), w) = z ⊗ₜ[ℚ] (v, w)
    rw [← TensorProduct.tmul_add]
    simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add]
    calc
      complexifyInl (complexifyFst a) + complexifyInl (complexifyFst b) +
          (complexifyInr (complexifySnd a) + complexifyInr (complexifySnd b))
          = (complexifyInl (complexifyFst a) + complexifyInr (complexifySnd a)) +
            (complexifyInl (complexifyFst b) + complexifyInr (complexifySnd b)) := by abel
      _   = a + b := by rw [ha, hb]

lemma complexifyFst_inl {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (x : Complexification V) : complexifyFst (W := W) (complexifyInl x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma complexifySnd_inl {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (x : Complexification V) : complexifySnd (W := W) (complexifyInl x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp [complexifySnd, complexifyInl]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

lemma complexifyFst_inr {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (y : Complexification W) : complexifyFst (V := V) (complexifyInr y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul z w => simp [complexifyFst, complexifyInr]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

lemma complexifySnd_inr {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (y : Complexification W) : complexifySnd (V := V) (complexifyInr y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul z w => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma complexifyFst_conj {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (x : Complexification (V × W)) :
    complexifyFst (complexificationConj (V × W) x) = complexificationConj V (complexifyFst x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z p => rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

lemma complexifySnd_conj {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (x : Complexification (V × W)) :
    complexifySnd (complexificationConj (V × W) x) = complexificationConj W (complexifySnd x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z p => rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The **direct sum** `V ⊕ W` of two pure `ℚ`-Hodge structures of the same weight `k`. -/
def PureHodgeStructure.directSum {k : ℤ} (V W : PureHodgeStructure k) :
    PureHodgeStructure k where
  carrier := V.carrier × W.carrier
  hodgePiece p :=
    (V.hodgePiece p).comap complexifyFst ⊓ (W.hodgePiece p).comap complexifySnd
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hV := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal
    have hW := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp W.isInternal
    constructor
    · intro p
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hfst1 : complexifyFst x ∈ V.hodgePiece p := hx1.1
      have hsnd1 : complexifySnd x ∈ W.hodgePiece p := hx1.2
      have hfst2 : complexifyFst x ∈ ⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q := by
        have hle :
            (⨆ (q : ℤ) (_ : q ≠ p),
              (V.hodgePiece q).comap complexifyFst ⊓ (W.hodgePiece q).comap complexifySnd) ≤
              (⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q).comap complexifyFst := by
          refine iSup₂_le fun q hq ↦ ?_
          intro z hz
          exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hz.1)
        exact hle hx2
      have hsnd2 : complexifySnd x ∈ ⨆ (q : ℤ) (_ : q ≠ p), W.hodgePiece q := by
        have hle :
            (⨆ (q : ℤ) (_ : q ≠ p),
              (V.hodgePiece q).comap complexifyFst ⊓ (W.hodgePiece q).comap complexifySnd) ≤
              (⨆ (q : ℤ) (_ : q ≠ p), W.hodgePiece q).comap complexifySnd := by
          refine iSup₂_le fun q hq ↦ ?_
          intro z hz
          exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hz.2)
        exact hle hx2
      have hf0 : complexifyFst x = 0 := (Submodule.disjoint_def.mp (hV.1 p)) _ hfst1 hfst2
      have hs0 : complexifySnd x = 0 := (Submodule.disjoint_def.mp (hW.1 p)) _ hsnd1 hsnd2
      rw [← complexifyInl_fst_add_inr_snd x, hf0, hs0, map_zero, map_zero, add_zero]
    · refine le_antisymm le_top ?_
      intro x _
      rw [← complexifyInl_fst_add_inr_snd x]
      refine Submodule.add_mem _ ?_ ?_
      · let dV := DirectSum.decompose V.hodgePiece (complexifyFst x)
        have hsumV : complexifyFst x = ∑ p ∈ dV.support, (dV p : Complexification V.carrier) :=
          (DirectSum.sum_support_decompose V.hodgePiece (complexifyFst x)).symm
        rw [hsumV, map_sum]
        refine Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p ?_
        refine ⟨?_, ?_⟩
        · change complexifyFst (complexifyInl (dV p : Complexification V.carrier)) ∈ V.hodgePiece p
          rw [complexifyFst_inl]
          exact (dV p).property
        · change complexifySnd (complexifyInl (dV p : Complexification V.carrier)) ∈ W.hodgePiece p
          rw [complexifySnd_inl]
          exact (W.hodgePiece p).zero_mem
      · let dW := DirectSum.decompose W.hodgePiece (complexifySnd x)
        have hsumW : complexifySnd x = ∑ p ∈ dW.support, (dW p : Complexification W.carrier) :=
          (DirectSum.sum_support_decompose W.hodgePiece (complexifySnd x)).symm
        rw [hsumW, map_sum]
        refine Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p ?_
        refine ⟨?_, ?_⟩
        · change complexifyFst (complexifyInr (dW p : Complexification W.carrier)) ∈ V.hodgePiece p
          rw [complexifyFst_inr]
          exact (V.hodgePiece p).zero_mem
        · change complexifySnd (complexifyInr (dW p : Complexification W.carrier)) ∈ W.hodgePiece p
          rw [complexifySnd_inr]
          exact (dW p).property
  hodgeSymmetry := by
    intro p x hx
    refine ⟨?_, ?_⟩
    · change complexifyFst (complexificationConj (V.carrier × W.carrier) x) ∈ V.hodgePiece (k - p)
      rw [complexifyFst_conj]
      exact V.hodgeSymmetry p _ hx.1
    · change complexifySnd (complexificationConj (V.carrier × W.carrier) x) ∈ W.hodgePiece (k - p)
      rw [complexifySnd_conj]
      exact W.hodgeSymmetry p _ hx.2

/-- Exact splitting of Hodge classes on a direct sum:
`(v, w) ∈ Hdg^p(V ⊕ W) ↔ v ∈ Hdg^p(V) ∧ w ∈ Hdg^p(W)`. -/
theorem mem_hodgeClasses_directSum_iff {p : ℤ} (V W : PureHodgeStructure (2 * p))
    (v : V.carrier) (w : W.carrier) :
    ((v, w) : (V.directSum W).carrier) ∈ (V.directSum W).hodgeClasses ↔
      v ∈ V.hodgeClasses ∧ w ∈ W.hodgeClasses :=
  Iff.rfl

-- === SECTION 2: Internal Hom (V →ₗ[ℚ] W) and Bidegree (0, 0) ↔ HodgeMorphism Equivalence ===

/-- Natural `ℂ`-linear evaluation map from `ℂ ⊗[ℚ] (V →ₗ[ℚ] W)` into
`(ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W)`, sending `z ⊗ f ↦ z • f_ℂ`. -/
def evalComplexifiedHom {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    Complexification (V →ₗ[ℚ] W) →ₗ[ℂ] (Complexification V →ₗ[ℂ] Complexification W) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z ↦
        { toFun := fun f ↦ z • f.baseChange ℂ
          map_add' := fun f g ↦ by
            apply LinearMap.ext
            intro x
            induction x using TensorProduct.inductionOn with
            | tmul c v => simp [smul_add]
            | add a b ha hb =>
              simp only [LinearMap.smul_apply, LinearMap.add_apply, map_add] at ha hb ⊢
              rw [ha, hb]
          map_smul' := fun q f ↦ by
            apply LinearMap.ext
            intro x
            induction x using TensorProduct.inductionOn with
            | tmul c v =>
              simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, RingHom.id_apply,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def]
              ring
            | add a b ha hb =>
              simp only [LinearMap.smul_apply, map_add] at ha hb ⊢
              rw [ha, hb] }
      map_add' := fun z₁ z₂ ↦ by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro x
        simp [add_smul]
      map_smul' := fun c z ↦ by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro x
        simp [smul_smul] }

/-- The `(r, -r)` Hodge component inside `ℂ ⊗[ℚ] (V →ₗ[ℚ] W)`: elements shifting every
`H^{p, k - p}(V)` into `H^{p + r, k - p - r}(W)`. -/
def hodgeHomPiece {k : ℤ} (V W : PureHodgeStructure k) (r : ℤ) :
    Submodule ℂ (Complexification (V.carrier →ₗ[ℚ] W.carrier)) where
  carrier := {Φ | ∀ (p : ℤ) (x : Complexification V.carrier),
    x ∈ V.hodgePiece p →
      evalComplexifiedHom (V := V.carrier) (W := W.carrier) Φ x ∈ W.hodgePiece (p + r)}
  add_mem' {a b} ha hb p x hx := by
    change evalComplexifiedHom (V := V.carrier) (W := W.carrier) (a + b) x ∈ W.hodgePiece (p + r)
    rw [map_add, LinearMap.add_apply]
    exact (W.hodgePiece (p + r)).add_mem (ha p x hx) (hb p x hx)
  zero_mem' p x _ := by
    change evalComplexifiedHom (V := V.carrier) (W := W.carrier) 0 x ∈ W.hodgePiece (p + r)
    rw [map_zero, LinearMap.zero_apply]
    exact (W.hodgePiece (p + r)).zero_mem
  smul_mem' c a ha p x hx := by
    change evalComplexifiedHom (V := V.carrier) (W := W.carrier) (c • a) x ∈ W.hodgePiece (p + r)
    rw [map_smul, LinearMap.smul_apply]
    exact (W.hodgePiece (p + r)).smul_mem c (ha p x hx)

/-- **Internal Hom `(0, 0)` Characterization**: A rational linear map `f : V_ℚ →ₗ[ℚ] W_ℚ` lies in
the `(0, 0)` Hodge piece of `Hom(V, W)` if and only if `f` is the underlying linear map of a
`HodgeMorphism V W`! -/
theorem mem_hodgeHomPiece_zero_iff_exists_hodgeMorphism {k : ℤ}
    (V W : PureHodgeStructure k) (f : V.carrier →ₗ[ℚ] W.carrier) :
    complexificationMap (V.carrier →ₗ[ℚ] W.carrier) f ∈ hodgeHomPiece V W 0 ↔
      ∃ φ : HodgeMorphism V W, φ.toLinearMap = f := by
  have heval : ∀ x : Complexification V.carrier,
      evalComplexifiedHom (V := V.carrier) (W := W.carrier)
        (complexificationMap (V.carrier →ₗ[ℚ] W.carrier) f) x =
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [complexificationMap, evalComplexifiedHom]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  constructor
  · intro hf
    refine ⟨{
      toLinearMap := f
      map_hodgePiece := fun p x hx ↦ by
        rw [← heval x]
        have h0 := hf p x hx
        simpa using h0
    }, rfl⟩
  · rintro ⟨φ, rfl⟩ p x hx
    change evalComplexifiedHom (V := V.carrier) (W := W.carrier)
      (complexificationMap (V.carrier →ₗ[ℚ] W.carrier) φ.toLinearMap) x ∈ W.hodgePiece (p + 0)
    rw [heval x, add_zero]
    exact φ.map_hodgePiece p x hx

-- === SECTION 3: The Inverse of a Bijective Hodge Morphism Is Automatically a Hodge Morphism ===

/-- **Inverse Closure of Bijective Hodge Morphisms**: If `f : HodgeMorphism V W` is bijective on
underlying `ℚ`-vector spaces, then its inverse `f⁻¹ : W_ℚ →ₗ[ℚ] V_ℚ` is automatically a
`HodgeMorphism W V`! -/
def HodgeMorphism.invOfBijective {k : ℤ} {V W : PureHodgeStructure k}
    (f : HodgeMorphism V W) (hbij : Function.Bijective f.toLinearMap) :
    HodgeMorphism W V where
  toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hbij).symm.toLinearMap
  map_hodgePiece := by
    classical
    let e : V.carrier ≃ₗ[ℚ] W.carrier := LinearEquiv.ofBijective f.toLinearMap hbij
    let eC : Complexification V.carrier ≃ₗ[ℂ] Complexification W.carrier :=
      LinearEquiv.baseChange ℚ ℂ V.carrier W.carrier e
    have heC_apply : ∀ z : Complexification V.carrier,
        eC z = TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f.toLinearMap z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have heC_symm_apply : ∀ y : Complexification W.carrier,
        eC.symm y = TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) e.symm.toLinearMap y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul c w => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    intro p y hy
    rw [← heC_symm_apply y]
    set x : Complexification V.carrier := eC.symm y
    have hfx : eC x = y := eC.apply_symm_apply y
    let d := DirectSum.decompose V.hodgePiece x
    have hxsum : x = ∑ r ∈ d.support, (d r : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece x).symm
    have hysum : y = ∑ r ∈ d.support, eC (d r : Complexification V.carrier) := by
      rw [← hfx, hxsum, map_sum]
    have hmem_W : ∀ r, eC (d r : Complexification V.carrier) ∈ W.hodgePiece r := by
      intro r
      rw [heC_apply]
      exact f.map_hodgePiece r (d r) (d r).property
    -- For every `r ≠ p`, the `r`-component of `x` must vanish by direct-sum independence in `W`
    have hzero_ne : ∀ r ∈ d.support, r ≠ p → (d r : Complexification V.carrier) = 0 := by
      intro r hr hrp
      apply eC.injective
      rw [map_zero]
      have hintW := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp W.isInternal
      have hsplit := Finset.add_sum_erase d.support
        (fun q ↦ eC (d q : Complexification V.carrier)) hr
      rw [← hysum] at hsplit
      have heq : eC (d r : Complexification V.carrier) =
          y - ∑ q ∈ d.support.erase r, eC (d q : Complexification V.carrier) :=
        eq_sub_of_add_eq hsplit
      have hrest :
          y - ∑ q ∈ d.support.erase r, eC (d q : Complexification V.carrier) ∈
            ⨆ (q : ℤ) (_ : q ≠ r), W.hodgePiece q := by
        refine Submodule.sub_mem _
          (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hrp.symm hy)) ?_
        refine Submodule.sum_mem _ fun q hq ↦ ?_
        have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
        exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hqr (hmem_W q))
      have hmem_sup : eC (d r : Complexification V.carrier) ∈
          ⨆ (q : ℤ) (_ : q ≠ r), W.hodgePiece q := by
        rw [heq]
        exact hrest
      exact (Submodule.disjoint_def.mp (hintW.1 r)) _ (hmem_W r) hmem_sup
    rw [hxsum]
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    by_cases hrp : r = p
    · subst hrp
      exact (d r).property
    · rw [hzero_ne r hr hrp]
      exact (V.hodgePiece p).zero_mem

end HodgeConjecture
