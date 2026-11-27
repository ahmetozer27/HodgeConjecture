/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cycles.SingularCohomologyBase
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.LinearCombination

/-!
# Sub-phase 4B-1: Alexander–Whitney Cup Product & Universal Coefficient Isomorphism over `ℚ`

This module implements **Sub-phase 4B-1** of the Zero-Interface-Trap Roadmap (Item 4 — Canonical
Cohomology Ring & Lefschetz Operator directly on Mathlib's `AlgebraicTopology.SingularSet`):

1. **Simplicial Alexander–Whitney Front/Back Face Morphisms (`awFrontFace`, `awBackFace`)**:
   - Constructs `awFrontFace p q : ⦋p⦌ ⟶ ⦋p + q⦌` and `awBackFace p q : ⦋q⦌ ⟶ ⦋p + q⦌` in
     Mathlib's `SimplexCategory` and proves all exact simplicial face-commutation and
     middle-vertex cancellation identities.
2. **Rational Singular Cochains, Coboundary, Cup Product & Graded Leibniz Rule**:
   - Defines `SingularCochain T p := (TopCat.toSSet.obj T) _⦋p⦌ → ℚ` and `singularCoboundary T p`,
     proving `d^{p+1} ∘ d^p = 0` (`singularCoboundary_sq`) directly via `SSet.ιChainComplex_d`
     and `HomologicalComplex.d_comp_d`.
   - Defines the **Alexander–Whitney cochain cup product** `singularCochainCup T p q`, proves
     unit laws (`singularCochainCup_one_left`, `singularCochainCup_one_right`), functorial
     naturality (`singularCochainPullback_cup`), and **THE GRADED LEIBNIZ RULE**
     (`singularCoboundary_cup`):
     `d(α ⌣ β) = (d α) ⌣ β + (-1)^p • (α ⌣ (d β))`!
3. **Universal Coefficient Isomorphism over `ℚ` (`singularCohomologyEquivRational`)**:
   - Defines `SingularCohomologyGroup T p := singularCocycles T p ⧸ singularCoboundaries T p`
     and proves the canonical `ℚ`-linear equivalence
     `singularCohomologyEquivRational T p :`
     `SingularCohomologyGroup T p ≃ₗ[ℚ] RationalSingularCohomology T p`,
     linking Alexander–Whitney singular cohomology directly to `SmoothProjectiveHodgePackage`!
4. **Canonical Cup Product & Lefschetz Operator on `RationalSingularCohomology T`**:
   - Transfers the Alexander–Whitney cup product across `singularCohomologyEquivRational` to define
     `rationalSingularCupProduct T p q` directly on `RationalSingularCohomology T` (with unit laws
     and pullback naturality `rationalSingularCupProduct_pullback`), and defines the canonical
     Lefschetz cup-product operator `canonicalLefschetzOp T h p` (`α ↦ α ⌣ h`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

universe u

-- === BÖLÜM 1: SimplexCategory İçinde Alexander–Whitney Ön/Arka Yüz Morfizmaları ===

/-- The Alexander–Whitney **front `p`-face** inclusion `⦋p⦌ ⟶ ⦋p + q⦌` (`i ↦ i`). -/
def awFrontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ hab ↦ hab⟩

/-- The Alexander–Whitney **back `q`-face** inclusion `⦋q⦌ ⟶ ⦋p + q⦌` (`j ↦ p + j`). -/
def awBackFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom
    ⟨fun j ↦ ⟨p + j.val, by omega⟩, fun _ _ hab ↦ Nat.add_le_add_left hab p⟩

@[simp]
lemma awFrontFace_toOrderHom_apply (p q : ℕ) (i : Fin (p + 1)) :
    ((awFrontFace p q).toOrderHom i).val = i.val :=
  rfl

@[simp]
lemma awBackFace_toOrderHom_apply (p q : ℕ) (j : Fin (q + 1)) :
    ((awBackFace p q).toOrderHom j).val = p + j.val :=
  rfl

@[simp]
lemma awFrontFace_zero_right (p : ℕ) : awFrontFace p 0 = 𝟙 ⦋p⦌ := by
  ext i
  rfl

@[simp]
lemma awBackFace_zero_left (q : ℕ) :
    awBackFace 0 q = eqToHom (by simp) := by
  ext j
  simp [awBackFace]

/-- Simplicial identity (Case 1a, `0 ≤ r ≤ p`):
`awFrontFace p q ≫ δ r = δ r ≫ awFrontFace (p + 1) q`. -/
lemma awFrontFace_comp_δ_le (p q : ℕ) (r : Fin (p + 1)) :
    awFrontFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩ =
      SimplexCategory.δ r.castSucc ≫ awFrontFace (p + 1) q ≫
        eqToHom (by congr 1; omega) := by
  ext ⟨k, hk⟩
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp

/-- Simplicial identity (Case 1b, `0 ≤ r ≤ p`):
`awBackFace p q ≫ δ r = awBackFace (p + 1) q`. -/
lemma awBackFace_comp_δ_le (p q : ℕ) (r : Fin (p + 1)) :
    awBackFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩ =
      awBackFace (p + 1) q ≫ eqToHom (by congr 1; omega) := by
  ext ⟨j, hj⟩
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp <;> omega

/-- Simplicial identity (Case 2a, `i = p + 1 + s`):
`awFrontFace p q ≫ δ (p + 1 + s) = awFrontFace p (q + 1)`. -/
lemma awFrontFace_comp_δ_gt (p q : ℕ) (s : Fin (q + 1)) :
    awFrontFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩ =
      awFrontFace p (q + 1) := by
  ext ⟨k, hk⟩
  change k < p + 1 at hk
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp
  omega

/-- Simplicial identity (Case 2b, `i = p + 1 + s`):
`awBackFace p q ≫ δ (p + 1 + s) = δ (s + 1) ≫ awBackFace p (q + 1)`. -/
lemma awBackFace_comp_δ_gt (p q : ℕ) (s : Fin (q + 1)) :
    awBackFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩ =
      SimplexCategory.δ s.succ ≫ awBackFace p (q + 1) := by
  ext ⟨j, hj⟩
  simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp <;> omega

/-- Middle-vertex cancellation identity (front side):
`δ (p + 1) ≫ awFrontFace (p + 1) q = awFrontFace p (q + 1)`. -/
lemma awMiddle_front (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ awFrontFace (p + 1) q ≫
        eqToHom (by congr 1; omega) =
      awFrontFace p (q + 1) := by
  ext ⟨k, hk⟩
  simp [SimplexCategory.δ, Fin.succAbove_last]

/-- Middle-vertex cancellation identity (back side):
`δ 0 ≫ awBackFace p (q + 1) = awBackFace (p + 1) q`. -/
lemma awMiddle_back (p q : ℕ) :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ awBackFace p (q + 1) =
      awBackFace (p + 1) q ≫ eqToHom (by congr 1; omega) := by
  ext ⟨j, hj⟩
  simp [SimplexCategory.δ, Fin.succAbove_zero]
  omega

-- === BÖLÜM 2: Rasyonel Tekil Eş-Zincirler, Eş-Sınır (d² = 0) ve Zincir-İkili Köprüsü ===

/-- Rational singular `p`-cochains on a topological space `T : TopCat.{u}`:
functions from Mathlib's singular `p`-simplices `(TopCat.toSSet.obj T) _⦋p⦌` to `ℚ`. -/
abbrev SingularCochain (T : TopCat.{u}) (p : ℕ) : Type u :=
  (TopCat.toSSet.obj T) _⦋p⦌ → ℚ

/-- Contravariant pullback `f^* : C^p(T₂, ℚ) →ₗ[ℚ] C^p(T₁, ℚ)` on singular cochains induced by a
continuous map `f : T₁ ⟶ T₂`. -/
def singularCochainPullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ) :
    SingularCochain T₂ p →ₗ[ℚ] SingularCochain T₁ p where
  toFun α σ := α ((TopCat.toSSet.map f).app (op ⦋p⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The singular coboundary operator `d^p : C^p(T, ℚ) →ₗ[ℚ] C^{p+1}(T, ℚ)`:
`(d α)(σ) = ∑_{i=0}^{p+1} (-1)^i · α(δ_i σ)`. -/
def singularCoboundary (T : TopCat.{u}) (p : ℕ) :
    SingularCochain T p →ₗ[ℚ] SingularCochain T (p + 1) where
  toFun α σ := ∑ i : Fin (p + 2), ((-1 : ℚ) ^ i.val) * α ((TopCat.toSSet.obj T).δ i σ)
  map_add' α β := by
    ext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' q α := by
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Naturality of the singular coboundary under continuous maps `f : T₁ ⟶ T₂`. -/
lemma singularCoboundary_pullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ)
    (α : SingularCochain T₂ p) :
    singularCoboundary T₁ p (singularCochainPullback f p α) =
      singularCochainPullback f (p + 1) (singularCoboundary T₂ p α) := by
  ext σ
  dsimp [singularCoboundary, singularCochainPullback]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : (TopCat.toSSet.map f).app (op ⦋p⦌) ((TopCat.toSSet.obj T₁).δ i σ) =
      (TopCat.toSSet.obj T₂).δ i ((TopCat.toSSet.map f).app (op ⦋p + 1⦌) σ) :=
    congrArg (fun m ↦ m σ) ((TopCat.toSSet.map f).naturality (SimplexCategory.δ i).op).symm
  rw [hnat]

/-- The singular chain complex of `T : TopCat.{u}` with coefficients in `RatCoeffObj.{u}`. -/
abbrev singularChainComplexObj (T : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (TopCat.toSSet.obj T).chainComplex RatCoeffObj.{u}

/-- Promote a `ℚ`-cochain `α : SingularCochain T p` to a morphism
`C_p(T, ℚ) ⟶ RatCoeffObj.{u}` in `ModuleCat.{u} ℚ` via the coproduct universal property. -/
def cochainToChainHom (T : TopCat.{u}) (p : ℕ) (α : SingularCochain T p) :
    (singularChainComplexObj T).X p ⟶ RatCoeffObj.{u} :=
  Sigma.desc fun σ ↦ (α σ) • 𝟙 RatCoeffObj.{u}

@[simp]
lemma ιChainComplex_cochainToChainHom (T : TopCat.{u}) (p : ℕ)
    (α : SingularCochain T p) (σ : (TopCat.toSSet.obj T) _⦋p⦌) :
    (TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ ≫ cochainToChainHom T p α =
      (α σ) • 𝟙 RatCoeffObj.{u} :=
  Sigma.ι_comp_desc (fun τ ↦ (α τ) • 𝟙 RatCoeffObj.{u}) σ

/-- Canonical `ℚ`-linear equivalence between singular `p`-cochains and the `ℚ`-linear dual of
Mathlib's singular `p`-chain module `C_p(T, ℚ)`. -/
def cochainEquivChainDual (T : TopCat.{u}) (p : ℕ) :
    SingularCochain T p ≃ₗ[ℚ] (((singularChainComplexObj T).X p : Type u) →ₗ[ℚ] ℚ) where
  toFun α := uliftRatEquiv.{u}.toLinearMap.comp (cochainToChainHom T p α).hom
  invFun φ σ := φ (((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ).hom (ULift.up 1))
  map_add' α β := by
    have hadd : cochainToChainHom T p (α + β) =
        cochainToChainHom T p α + cochainToChainHom T p β := by
      apply (TopCat.toSSet.obj T).chainComplex_hom_ext
      intro σ
      rw [Preadditive.comp_add, ιChainComplex_cochainToChainHom, ιChainComplex_cochainToChainHom,
        ιChainComplex_cochainToChainHom, Pi.add_apply, add_smul]
    ext x
    change (cochainToChainHom T p (α + β) x).down =
      (cochainToChainHom T p α x).down + (cochainToChainHom T p β x).down
    rw [hadd]
    rfl
  map_smul' q α := by
    have hsmul : cochainToChainHom T p (q • α) = q • cochainToChainHom T p α := by
      apply (TopCat.toSSet.obj T).chainComplex_hom_ext
      intro σ
      rw [Linear.comp_smul, ιChainComplex_cochainToChainHom, ιChainComplex_cochainToChainHom,
        Pi.smul_apply, smul_eq_mul, mul_smul]
    ext x
    change (cochainToChainHom T p (q • α) x).down = q * (cochainToChainHom T p α x).down
    rw [hsmul]
    rfl
  left_inv α := by
    ext σ
    have h := congrArg (fun m : RatCoeffObj.{u} ⟶ RatCoeffObj.{u} ↦ (m (ULift.up 1)).down)
      (ιChainComplex_cochainToChainHom T p α σ)
    exact h.trans (mul_one (α σ))
  right_inv φ := by
    let ψ : (singularChainComplexObj T).X p ⟶ RatCoeffObj.{u} :=
      ModuleCat.ofHom (uliftRatEquiv.{u}.symm.toLinearMap.comp φ)
    have hEq : cochainToChainHom T p
        (fun σ ↦ φ (((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ).hom
          (ULift.up 1))) = ψ := by
      apply (TopCat.toSSet.obj T).chainComplex_hom_ext
      intro σ
      rw [ιChainComplex_cochainToChainHom]
      apply ModuleCat.hom_ext
      ext ⟨q⟩
      change φ (((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ) (ULift.up 1)) * q =
        φ (((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ) (ULift.up q))
      have hq : (ULift.up q : ULift.{u} ℚ) = q • ULift.up (1 : ℚ) := by
        change ULift.up q = ULift.up (q * 1)
        rw [mul_one]
      rw [hq, map_smul, map_smul, smul_eq_mul, mul_comm]
    ext x
    change (cochainToChainHom T p _ x).down = φ x
    rw [hEq]
    rfl

/-- **Exact Coboundary–Boundary Adjointness**:
`cochainToChainHom (d α) = (C.d (p + 1) p) ≫ cochainToChainHom α`. -/
theorem cochainToChainHom_coboundary (T : TopCat.{u}) (p : ℕ) (α : SingularCochain T p) :
    cochainToChainHom T (p + 1) (singularCoboundary T p α) =
      (singularChainComplexObj T).d (p + 1) p ≫ cochainToChainHom T p α := by
  apply (TopCat.toSSet.obj T).chainComplex_hom_ext
  intro σ
  rw [ιChainComplex_cochainToChainHom, ← Category.assoc, SSet.ιChainComplex_d,
    Preadditive.sum_comp]
  have hterm : ∀ i : Fin (p + 2),
      ((-1 : ℤ) ^ i.val •
          (TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u})
            ((TopCat.toSSet.obj T).δ i σ)) ≫
        cochainToChainHom T p α =
      (((-1 : ℚ) ^ i.val) * α ((TopCat.toSSet.obj T).δ i σ)) • 𝟙 RatCoeffObj.{u} := by
    intro i
    rw [Preadditive.zsmul_comp, ιChainComplex_cochainToChainHom]
    apply ModuleCat.hom_ext
    ext ⟨q⟩
    change ((-1 : ℤ) ^ i.val : ℤ) • (α ((TopCat.toSSet.obj T).δ i σ) * q) =
      (((-1 : ℚ) ^ i.val) * α ((TopCat.toSSet.obj T).δ i σ)) * q
    rw [zsmul_eq_mul]
    push_cast
    ring
  simp_rw [hterm]
  apply ModuleCat.hom_ext
  ext ⟨q⟩
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_id, LinearMap.id_apply, singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  change (∑ i : Fin (p + 2), (-1 : ℚ) ^ i.val * α ((TopCat.toSSet.obj T).δ i σ)) * q =
    uliftRatEquiv.{u} (∑ i : Fin (p + 2),
      ((-1 : ℚ) ^ i.val * α ((TopCat.toSSet.obj T).δ i σ)) • (ULift.up q : ULift.{u} ℚ))
  rw [map_sum, Finset.sum_mul]
  rfl

/-- **Coboundary Square Vanishing (`d^{p+1} ∘ d^p = 0`)**:
Derived directly from `HomologicalComplex.d_comp_d` on Mathlib's singular chain complex! -/
theorem singularCoboundary_sq (T : TopCat.{u}) (p : ℕ) (α : SingularCochain T p) :
    singularCoboundary T (p + 1) (singularCoboundary T p α) = 0 := by
  apply (cochainEquivChainDual T (p + 2)).injective
  rw [map_zero]
  ext x
  change (cochainToChainHom T (p + 2)
    (singularCoboundary T (p + 1) (singularCoboundary T p α)) x).down = 0
  rw [cochainToChainHom_coboundary, cochainToChainHom_coboundary, ← Category.assoc,
    HomologicalComplex.d_comp_d, Limits.zero_comp]
  rfl

-- === BÖLÜM 3: Alexander–Whitney Cup Product ve Dereceli Leibniz Kuralı ===

/-- **Alexander–Whitney Singular Cochain Cup Product**:
`(α ⌣ β)(σ) = α(σ|_{front p}) · β(σ|_{back q})`. -/
def singularCochainCup (T : TopCat.{u}) (p q : ℕ) :
    SingularCochain T p →ₗ[ℚ] SingularCochain T q →ₗ[ℚ] SingularCochain T (p + q) where
  toFun α :=
    { toFun := fun β σ ↦
        α ((TopCat.toSSet.obj T).map (awFrontFace p q).op σ) *
        β ((TopCat.toSSet.obj T).map (awBackFace p q).op σ)
      map_add' := fun β₁ β₂ ↦ by
        ext σ
        simp only [Pi.add_apply, mul_add]
      map_smul' := fun c β ↦ by
        ext σ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' α₁ α₂ := by
    ext β σ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul]
  map_smul' c α := by
    ext β σ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- The canonical unit `0`-cochain `1 ∈ C⁰(T, ℚ)` evaluating to `1` on every `0`-simplex. -/
def singularCochainOne (T : TopCat.{u}) : SingularCochain T 0 :=
  fun _ ↦ 1

/-- The unit `0`-cochain `1` is a cocycle (`d 1 = 0`). -/
theorem singularCoboundary_one (T : TopCat.{u}) :
    singularCoboundary T 0 (singularCochainOne T) = 0 := by
  ext σ
  change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * (1 : ℚ) = 0
  rw [Fin.sum_univ_two]
  norm_num

/-- Right unit law on cochains: `α ⌣ 1 = α`. -/
theorem singularCochainCup_one_right (T : TopCat.{u}) (p : ℕ) (α : SingularCochain T p) :
    singularCochainCup T p 0 α (singularCochainOne T) = α := by
  ext σ
  change α ((TopCat.toSSet.obj T).map (awFrontFace p 0).op σ) * 1 = α σ
  rw [awFrontFace_zero_right, op_id, mul_one]
  simp

/-- Left unit law on cochains: `1 ⌣ β = β` (modulo `0 + q = q`). -/
theorem singularCochainCup_one_left (T : TopCat.{u}) (q : ℕ) (β : SingularCochain T q)
    (σ : (TopCat.toSSet.obj T) _⦋0 + q⦌) :
    singularCochainCup T 0 q (singularCochainOne T) β σ =
      β ((TopCat.toSSet.obj T).map (eqToHom (by simp)).op σ) := by
  change 1 * β ((TopCat.toSSet.obj T).map (awBackFace 0 q).op σ) = _
  rw [one_mul, awBackFace_zero_left]

/-- **Functorial Pullback Compatibility of Cochain Cup Product**:
`f^*(α ⌣ β) = f^*(α) ⌣ f^*(β)` for every continuous map `f : T₁ ⟶ T₂`. -/
theorem singularCochainPullback_cup {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p q : ℕ)
    (α : SingularCochain T₂ p) (β : SingularCochain T₂ q) :
    singularCochainPullback f (p + q) (singularCochainCup T₂ p q α β) =
      singularCochainCup T₁ p q
        (singularCochainPullback f p α) (singularCochainPullback f q β) := by
  ext σ
  dsimp [singularCochainPullback, singularCochainCup]
  have hf1 :
      (TopCat.toSSet.map f).app (op ⦋p⦌) ((TopCat.toSSet.obj T₁).map (awFrontFace p q).op σ) =
        (TopCat.toSSet.obj T₂).map (awFrontFace p q).op
          ((TopCat.toSSet.map f).app (op ⦋p + q⦌) σ) :=
    congrArg (fun m ↦ m σ) ((TopCat.toSSet.map f).naturality (awFrontFace p q).op).symm
  have hf2 :
      (TopCat.toSSet.map f).app (op ⦋q⦌) ((TopCat.toSSet.obj T₁).map (awBackFace p q).op σ) =
        (TopCat.toSSet.obj T₂).map (awBackFace p q).op
          ((TopCat.toSSet.map f).app (op ⦋p + q⦌) σ) :=
    congrArg (fun m ↦ m σ) ((TopCat.toSSet.map f).naturality (awBackFace p q).op).symm
  rw [hf1, hf2]

/-- Auxiliary reindexing cast for `(p + 1) + q = p + q + 1`. -/
def castSuccAdd (p q : ℕ) : ⦋p + 1 + q⦌ ⟶ ⦋p + q + 1⦌ :=
  eqToHom (by congr 1; omega)

/-- **THE GRADED LEIBNIZ RULE FOR THE ALEXANDER–WHITNEY CUP PRODUCT**:
For every `T : TopCat.{u}`, `p q : ℕ`, `α : SingularCochain T p`, `β : SingularCochain T q`, and
`σ : (TopCat.toSSet.obj T) _⦋p + q + 1⦌`:
`d(α ⌣ β)(σ) = (d α ⌣ β)(σ') + (-1)^p · (α ⌣ d β)(σ)`,
where `σ' = (TopCat.toSSet.obj T).map (castSuccAdd p q).op σ` reindexes
`(p + 1) + q = p + q + 1`. -/
theorem singularCoboundary_cup (T : TopCat.{u}) (p q : ℕ)
    (α : SingularCochain T p) (β : SingularCochain T q)
    (σ : (TopCat.toSSet.obj T) _⦋p + q + 1⦌) :
    singularCoboundary T (p + q) (singularCochainCup T p q α β) σ =
      singularCochainCup T (p + 1) q (singularCoboundary T p α) β
        ((TopCat.toSSet.obj T).map (castSuccAdd p q).op σ) +
      ((-1 : ℚ) ^ p) * singularCochainCup T p (q + 1) α (singularCoboundary T q β) σ := by
  let S := TopCat.toSSet.obj T
  let σ' : S _⦋p + 1 + q⦌ := S.map (castSuccAdd p q).op σ
  have hL :
      singularCoboundary T (p + q) (singularCochainCup T p q α β) σ =
        (∑ r : Fin (p + 1),
          ((-1 : ℚ) ^ r.val) *
            singularCochainCup T p q α β (S.δ ⟨r.val, by omega⟩ σ)) +
        (∑ s : Fin (q + 1),
          ((-1 : ℚ) ^ (p + 1 + s.val)) *
            singularCochainCup T p q α β (S.δ ⟨p + 1 + s.val, by omega⟩ σ)) := by
    change ∑ i : Fin (p + q + 2),
      ((-1 : ℚ) ^ i.val) * singularCochainCup T p q α β (S.δ i σ) = _
    let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (p + q + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
  have h1 :
      singularCochainCup T (p + 1) q (singularCoboundary T p α) β σ' =
        (∑ r : Fin (p + 1),
          ((-1 : ℚ) ^ r.val) *
            singularCochainCup T p q α β (S.δ ⟨r.val, by omega⟩ σ)) +
        ((-1 : ℚ) ^ (p + 1)) *
          (α (S.map (awFrontFace p (q + 1)).op σ) * β (S.map (awBackFace (p + 1) q).op σ')) := by
    dsimp [singularCochainCup, singularCoboundary]
    rw [Finset.sum_mul, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hF :
          S.δ r.castSucc (S.map (awFrontFace (p + 1) q).op σ') =
            S.map (awFrontFace p q).op (S.δ ⟨r.val, by omega⟩ σ) := by
        change S.map (SimplexCategory.δ r.castSucc).op
            (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
          S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ)
        have hcomp :
            S.map (SimplexCategory.δ r.castSucc).op
              (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
            S.map (SimplexCategory.δ r.castSucc ≫
              awFrontFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hcomp2 :
            S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ) =
            S.map (awFrontFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hcomp, hcomp2, awFrontFace_comp_δ_le p q r]
        rfl
      have hB :
          S.map (awBackFace (p + 1) q).op σ' =
            S.map (awBackFace p q).op (S.δ ⟨r.val, by omega⟩ σ) := by
        change S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
          S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ)
        have hcomp :
            S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
            S.map (awBackFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hcomp2 :
            S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨r.val, by omega⟩).op σ) =
            S.map (awBackFace p q ≫ SimplexCategory.δ ⟨r.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hcomp, hcomp2, awBackFace_comp_δ_le p q r]
        rfl
      rw [hF, hB]
      simp only [Fin.val_castSucc]
      ring
    · have hM :
          S.δ (Fin.last (p + 1)) (S.map (awFrontFace (p + 1) q).op σ') =
            S.map (awFrontFace p (q + 1)).op σ := by
        change S.map (SimplexCategory.δ (Fin.last (p + 1))).op
            (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
          S.map (awFrontFace p (q + 1)).op σ
        have hcomp :
            S.map (SimplexCategory.δ (Fin.last (p + 1))).op
              (S.map (awFrontFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)) =
            S.map (SimplexCategory.δ (Fin.last (p + 1)) ≫
              awFrontFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        dsimp only [castSuccAdd] at hcomp ⊢
        rw [hcomp, awMiddle_front p q]
      rw [hM, Fin.val_last]
      ring
  have h2 :
      ((-1 : ℚ) ^ p) * singularCochainCup T p (q + 1) α (singularCoboundary T q β) σ =
        ((-1 : ℚ) ^ p) *
          (α (S.map (awFrontFace p (q + 1)).op σ) * β (S.map (awBackFace (p + 1) q).op σ')) +
        (∑ s : Fin (q + 1),
          ((-1 : ℚ) ^ (p + 1 + s.val)) *
            singularCochainCup T p q α β (S.δ ⟨p + 1 + s.val, by omega⟩ σ)) := by
    dsimp [singularCochainCup, singularCoboundary]
    rw [Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_succ]
    congr 1
    · have hMB :
          S.δ (0 : Fin (q + 2)) (S.map (awBackFace p (q + 1)).op σ) =
            S.map (awBackFace (p + 1) q).op σ' := by
        change S.map (SimplexCategory.δ (0 : Fin (q + 2))).op
            (S.map (awBackFace p (q + 1)).op σ) =
          S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ)
        have hcomp :
            S.map (SimplexCategory.δ (0 : Fin (q + 2))).op (S.map (awBackFace p (q + 1)).op σ) =
            S.map (SimplexCategory.δ (0 : Fin (q + 2)) ≫ awBackFace p (q + 1)).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hcomp2 :
            S.map (awBackFace (p + 1) q).op (S.map (castSuccAdd p q).op σ) =
            S.map (awBackFace (p + 1) q ≫ castSuccAdd p q).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hcomp, hcomp2, awMiddle_back p q]
        rfl
      rw [hMB]
      dsimp only [S]
      simp only [Fin.val_zero, pow_zero, one_mul]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hF :
          S.map (awFrontFace p (q + 1)).op σ =
            S.map (awFrontFace p q).op (S.δ ⟨p + 1 + s.val, by omega⟩ σ) := by
        change S.map (awFrontFace p (q + 1)).op σ =
          S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ)
        have hcomp2 :
            S.map (awFrontFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ) =
            S.map (awFrontFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hcomp2, awFrontFace_comp_δ_gt p q s]
      have hB :
          S.δ s.succ (S.map (awBackFace p (q + 1)).op σ) =
            S.map (awBackFace p q).op (S.δ ⟨p + 1 + s.val, by omega⟩ σ) := by
        change S.map (SimplexCategory.δ s.succ).op (S.map (awBackFace p (q + 1)).op σ) =
          S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ)
        have hcomp :
            S.map (SimplexCategory.δ s.succ).op (S.map (awBackFace p (q + 1)).op σ) =
            S.map (SimplexCategory.δ s.succ ≫ awBackFace p (q + 1)).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        have hcomp2 :
            S.map (awBackFace p q).op (S.map (SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ) =
            S.map (awBackFace p q ≫ SimplexCategory.δ ⟨p + 1 + s.val, by omega⟩).op σ := by
          simp [CategoryTheory.Functor.map_comp]
        rw [hcomp, hcomp2, awBackFace_comp_δ_gt p q s]
      rw [hF, hB, Fin.val_succ, pow_add, pow_add, pow_one]
      ring
  rw [hL, h1, h2]
  have hcancel : ((-1 : ℚ) ^ (p + 1)) + ((-1 : ℚ) ^ p) = 0 := by
    rw [pow_succ]
    ring
  linear_combination
    -(α (S.map (awFrontFace p (q + 1)).op σ) * β (S.map (awBackFace (p + 1) q).op σ')) * hcancel

-- === BÖLÜM 4: Tekil Kohomoloji Z^p / B^p, Evrensel Katsayı & RationalSingularCohomology ===

/-- Rational singular `p`-cocycles `Z^p(T, ℚ) = ker(d^p)`. -/
def singularCocycles (T : TopCat.{u}) (p : ℕ) : Submodule ℚ (SingularCochain T p) :=
  LinearMap.ker (singularCoboundary T p)

/-- Rational singular `p`-coboundaries `B^p(T, ℚ) ≤ Z^p(T, ℚ)`. -/
def singularCoboundaries (T : TopCat.{u}) (p : ℕ) : Submodule ℚ (singularCocycles T p) :=
  match p with
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (singularCoboundary T k)).comap (singularCocycles T (k + 1)).subtype

/-- Rational singular cohomology group `H^p_AW(T, ℚ) := Z^p(T, ℚ) ⧸ B^p(T, ℚ)`. -/
abbrev SingularCohomologyGroup (T : TopCat.{u}) (p : ℕ) : Type u :=
  singularCocycles T p ⧸ singularCoboundaries T p

/-- Cup product of two cocycles is a cocycle (`dα = 0 ∧ dβ = 0 → d(α ⌣ β) = 0`). -/
theorem cocycle_cup_cocycle {T : TopCat.{u}} {p q : ℕ}
    {α : SingularCochain T p} {β : SingularCochain T q}
    (hα : α ∈ singularCocycles T p) (hβ : β ∈ singularCocycles T q) :
    singularCochainCup T p q α β ∈ singularCocycles T (p + q) := by
  rw [singularCocycles, LinearMap.mem_ker] at hα hβ ⊢
  ext σ
  rw [singularCoboundary_cup T p q α β σ, hα, hβ]
  simp

/-- Cup product of a coboundary with a cocycle is a coboundary. -/
theorem coboundary_cup_cocycle {T : TopCat.{u}} {p q : ℕ}
    (γ : SingularCochain T p) {β : SingularCochain T q}
    (hβ : β ∈ singularCocycles T q) :
    ∃ η : SingularCochain T (p + q),
      singularCoboundary T (p + q) η =
        fun σ ↦ singularCochainCup T (p + 1) q (singularCoboundary T p γ) β
          ((TopCat.toSSet.obj T).map (castSuccAdd p q).op σ) := by
  rw [singularCocycles, LinearMap.mem_ker] at hβ
  refine ⟨singularCochainCup T p q γ β, ?_⟩
  ext σ
  rw [singularCoboundary_cup T p q γ β σ, hβ]
  simp

/-- Cup product of a cocycle with a coboundary is a coboundary. -/
theorem cocycle_cup_coboundary {T : TopCat.{u}} {p q : ℕ}
    {α : SingularCochain T p} (hα : α ∈ singularCocycles T p) (γ : SingularCochain T q) :
    singularCoboundary T (p + q) (((-1 : ℚ) ^ p) • singularCochainCup T p q α γ) =
      singularCochainCup T p (q + 1) α (singularCoboundary T q γ) := by
  rw [singularCocycles, LinearMap.mem_ker] at hα
  ext σ
  rw [map_smul, Pi.smul_apply, smul_eq_mul, singularCoboundary_cup T p q α γ σ, hα]
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Exact Identification of `singularHomologyObj T p` with `ker(d_p) ⧸ im(d_{p+1})`**,
via Mathlib's `ShortComplex.moduleCatHomologyIso`. -/
def singularHomologyConcreteIso (T : TopCat.{u}) (p : ℕ) :
    singularHomologyObj.{u} T p ≅
      ((singularChainComplexObj T).sc p).moduleCatLeftHomologyData.H :=
  ((singularChainComplexObj T).sc p).moduleCatHomologyIso

/-- Under `cochainEquivChainDual`, a cochain `α` is a cocycle (`d α = 0`) iff its chain functional
vanishes on `im(SC.f) = im(C.d (p + 1) p)`. -/
lemma mem_singularCocycles_iff_comp_sc_f (T : TopCat.{u}) (p : ℕ) (α : SingularCochain T p) :
    α ∈ singularCocycles T p ↔
      (cochainEquivChainDual T p α).comp ((singularChainComplexObj T).sc p).f.hom = 0 := by
  have hprev : (ComplexShape.down ℕ).prev p = p + 1 :=
    ComplexShape.prev_eq' (ComplexShape.down ℕ) rfl
  let SC := (singularChainComplexObj T).sc p
  have hf_eq : SC.f =
      ((singularChainComplexObj T).XIsoOfEq hprev).hom ≫
        (singularChainComplexObj T).d (p + 1) p := by
    dsimp [SC]
    simp [HomologicalComplex.XIsoOfEq]
  constructor
  · intro hα
    rw [singularCocycles, LinearMap.mem_ker] at hα
    have hzero : (singularChainComplexObj T).d (p + 1) p ≫ cochainToChainHom T p α = 0 := by
      rw [← cochainToChainHom_coboundary, hα]
      apply (TopCat.toSSet.obj T).chainComplex_hom_ext
      intro σ
      rw [ιChainComplex_cochainToChainHom, Limits.comp_zero, Pi.zero_apply, zero_smul]
    ext x
    have hcomp : SC.f ≫ cochainToChainHom T p α = 0 := by
      rw [hf_eq, Category.assoc, hzero, Limits.comp_zero]
    have h0 := congrArg (fun m : _ ⟶ RatCoeffObj.{u} ↦ (m x).down) hcomp
    dsimp only [SC] at h0
    simpa [cochainEquivChainDual, uliftRatEquiv] using h0
  · intro hcomp
    rw [singularCocycles, LinearMap.mem_ker]
    apply (cochainEquivChainDual T (p + 1)).injective
    rw [map_zero]
    ext y
    change (cochainToChainHom T (p + 1) (singularCoboundary T p α) y).down = 0
    rw [cochainToChainHom_coboundary]
    let y' : SC.X₁ := ((singularChainComplexObj T).XIsoOfEq hprev).inv y
    have hy : SC.f y' = (singularChainComplexObj T).d (p + 1) p y := by
      dsimp [y']
      have hmor : ((singularChainComplexObj T).XIsoOfEq hprev).inv ≫ SC.f =
          (singularChainComplexObj T).d (p + 1) p := by
        rw [hf_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact congrArg (fun m ↦ m y) hmor
    have h0 := LinearMap.congr_fun hcomp y'
    have h0' : (cochainToChainHom T p α (SC.f y')).down = 0 := by
      dsimp only [SC]
      simpa [cochainEquivChainDual, uliftRatEquiv] using h0
    have hEq : (((singularChainComplexObj T).d (p + 1) p ≫ cochainToChainHom T p α) y).down =
        (cochainToChainHom T p α (SC.f y')).down := by
      rw [hy]
      rfl
    exact hEq.trans h0'

/-- The canonical Kronecker evaluation map from singular `p`-cocycles to
`RationalSingularCohomology T p`. -/
def cocycleToRationalCohomology (T : TopCat.{u}) (p : ℕ) :
    singularCocycles T p →ₗ[ℚ] RationalSingularCohomology T p where
  toFun α :=
    let SC := (singularChainComplexObj T).sc p
    let φ : ((SC.X₂ : Type u) →ₗ[ℚ] ℚ) := cochainEquivChainDual T p α.val
    let φK : LinearMap.ker SC.g.hom →ₗ[ℚ] ℚ := φ.comp (LinearMap.ker SC.g.hom).subtype
    have hvan : LinearMap.range SC.moduleCatToCycles ≤ LinearMap.ker φK := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have h0 := (mem_singularCocycles_iff_comp_sc_f T p α.val).mp α.property
      exact LinearMap.congr_fun h0 x
    let φH : (LinearMap.ker SC.g.hom ⧸ LinearMap.range SC.moduleCatToCycles) →ₗ[ℚ] ℚ :=
      Submodule.liftQ _ φK hvan
    φH.comp (singularHomologyConcreteIso T p).hom.hom
  map_add' α β := by
    ext h
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      ((singularHomologyConcreteIso T p).hom.hom h)
    dsimp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [← hz]
    simp [Submodule.liftQ_apply]
  map_smul' q α := by
    ext h
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      ((singularHomologyConcreteIso T p).hom.hom h)
    dsimp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← hz]
    simp [Submodule.liftQ_apply]

/-- Exact kernel characterization: a cocycle `α ∈ Z^p(T, ℚ)` maps to `0` in
`RationalSingularCohomology T p` iff `α ∈ B^p(T, ℚ)` (is a coboundary)! -/
lemma ker_cocycleToRationalCohomology (T : TopCat.{u}) (p : ℕ) :
    LinearMap.ker (cocycleToRationalCohomology T p) = singularCoboundaries T p := by
  let SC := (singularChainComplexObj T).sc p
  ext α
  rw [LinearMap.mem_ker]
  have hker_iff :
      cocycleToRationalCohomology T p α = 0 ↔
        ∀ z ∈ LinearMap.ker SC.g.hom, cochainEquivChainDual T p α.val z = 0 := by
    constructor
    · intro h0 z hz
      let qz : SC.moduleCatLeftHomologyData.H := Submodule.Quotient.mk ⟨z, hz⟩
      have h := LinearMap.congr_fun h0 ((singularHomologyConcreteIso T p).inv.hom qz)
      have hcancel :
          (singularHomologyConcreteIso T p).hom.hom
            ((singularHomologyConcreteIso T p).inv.hom qz) = qz := by
        simp
      dsimp [cocycleToRationalCohomology] at h
      rw [hcancel] at h
      exact h
    · intro hvan
      ext h
      obtain ⟨⟨z, hz⟩, hq⟩ :=
        Submodule.Quotient.mk_surjective _ ((singularHomologyConcreteIso T p).hom.hom h)
      dsimp [cocycleToRationalCohomology]
      rw [← hq]
      exact hvan z hz
  rw [hker_iff]
  rcases p with _ | k
  · -- Degree `p = 0`: `SC.g = 0`, so `ker SC.g = ⊤`, hence `α = 0`!
    have hg0 : SC.g = 0 := by
      dsimp [SC]
      exact (singularChainComplexObj T).shape 0 ((ComplexShape.down ℕ).next 0) (by
        intro hrel
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at hrel
        omega)
    change (∀ z ∈ LinearMap.ker SC.g.hom, cochainEquivChainDual T 0 α.val z = 0) ↔
      α ∈ (⊥ : Submodule ℚ (singularCocycles T 0))
    rw [Submodule.mem_bot]
    constructor
    · intro hvan
      apply Subtype.ext
      apply (cochainEquivChainDual T 0).injective
      rw [Submodule.coe_zero, map_zero]
      ext z
      apply hvan z
      rw [LinearMap.mem_ker, hg0]
      rfl
    · rintro rfl z _
      simp
  · -- Degree `p = k + 1`: `SC.g` identifies with `C.d (k + 1) k`!
    have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
      ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
    have hg_eq : SC.g =
        (singularChainComplexObj T).d (k + 1) k ≫
          ((singularChainComplexObj T).XIsoOfEq hnext).inv := by
      dsimp [SC]
      simp [HomologicalComplex.XIsoOfEq]
    have hker_g :
        LinearMap.ker SC.g.hom = LinearMap.ker ((singularChainComplexObj T).d (k + 1) k).hom := by
      ext z
      simp only [LinearMap.mem_ker, hg_eq]
      constructor
      · intro h
        have h1 : (((singularChainComplexObj T).XIsoOfEq hnext).inv.hom
            (((singularChainComplexObj T).d (k + 1) k).hom z)) = 0 := h
        have h2 := congrArg (((singularChainComplexObj T).XIsoOfEq hnext).hom.hom) h1
        rw [map_zero] at h2
        have hcancel := congrArg (fun m ↦ m (((singularChainComplexObj T).d (k + 1) k).hom z))
          ((singularChainComplexObj T).XIsoOfEq hnext).inv_hom_id
        simpa using hcancel.symm.trans h2
      · intro h
        change (((singularChainComplexObj T).XIsoOfEq hnext).inv.hom
          (((singularChainComplexObj T).d (k + 1) k).hom z)) = 0
        rw [h, map_zero]
    rw [hker_g]
    change (∀ z ∈ LinearMap.ker ((singularChainComplexObj T).d (k + 1) k).hom,
        cochainEquivChainDual T (k + 1) α.val z = 0) ↔
      α.val ∈ LinearMap.range (singularCoboundary T k)
    let dLin := ((singularChainComplexObj T).d (k + 1) k).hom
    constructor
    · intro hvan
      have hle : LinearMap.ker dLin ≤ LinearMap.ker (cochainEquivChainDual T (k + 1) α.val) :=
        fun z hz ↦ LinearMap.mem_ker.mpr (hvan z hz)
      let φQ : ((singularChainComplexObj T).X (k + 1) ⧸ LinearMap.ker dLin) →ₗ[ℚ] ℚ :=
        Submodule.liftQ (LinearMap.ker dLin) (cochainEquivChainDual T (k + 1) α.val) hle
      let φR : LinearMap.range dLin →ₗ[ℚ] ℚ :=
        φQ.comp (LinearMap.quotKerEquivRange dLin).symm.toLinearMap
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range dLin)
      let proj : ((singularChainComplexObj T).X k : Type u) →ₗ[ℚ] LinearMap.range dLin :=
        Submodule.projectionOnto (LinearMap.range dLin) W hW
      let ψ : ((singularChainComplexObj T).X k : Type u) →ₗ[ℚ] ℚ := φR.comp proj
      let β : SingularCochain T k := (cochainEquivChainDual T k).symm ψ
      refine ⟨β, ?_⟩
      apply (cochainEquivChainDual T (k + 1)).injective
      ext z
      change (cochainToChainHom T (k + 1) (singularCoboundary T k β) z).down =
        cochainEquivChainDual T (k + 1) α.val z
      rw [cochainToChainHom_coboundary]
      have hψβ : cochainEquivChainDual T k β = ψ := (cochainEquivChainDual T k).apply_symm_apply ψ
      have h1 : (cochainToChainHom T k β (dLin z)).down = ψ (dLin z) := by
        simpa [cochainEquivChainDual, uliftRatEquiv] using LinearMap.congr_fun hψβ (dLin z)
      have hcomp :
          (((singularChainComplexObj T).d (k + 1) k ≫ cochainToChainHom T k β) z).down =
            (cochainToChainHom T k β (dLin z)).down := rfl
      rw [hcomp, h1]
      dsimp [ψ, φR, proj]
      have hmem : dLin z ∈ LinearMap.range dLin := LinearMap.mem_range_self dLin z
      have hproj :
          Submodule.projectionOnto (LinearMap.range dLin) W hW (dLin z) = ⟨dLin z, hmem⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨dLin z, hmem⟩
      rw [hproj]
      have hquot :
          (LinearMap.quotKerEquivRange dLin).symm ⟨dLin z, hmem⟩ = Submodule.Quotient.mk z := by
        apply (LinearMap.quotKerEquivRange dLin).injective
        rw [(LinearMap.quotKerEquivRange dLin).apply_symm_apply]
        rfl
      rw [hquot]
      rfl
    · rintro ⟨β, hβ⟩ z hz
      rw [← hβ]
      change (cochainToChainHom T (k + 1) (singularCoboundary T k β) z).down = 0
      rw [cochainToChainHom_coboundary]
      have hcomp :
          (((singularChainComplexObj T).d (k + 1) k ≫ cochainToChainHom T k β) z).down =
            (cochainToChainHom T k β (dLin z)).down := rfl
      rw [hcomp, LinearMap.mem_ker.mp hz, map_zero]
      rfl

/-- Surjectivity of `cocycleToRationalCohomology` over the field `ℚ` (splitting `ker d_p ≤ C_p`). -/
lemma surjective_cocycleToRationalCohomology (T : TopCat.{u}) (p : ℕ) :
    Function.Surjective (cocycleToRationalCohomology T p) := by
  intro ψ
  let SC := (singularChainComplexObj T).sc p
  let φH : (LinearMap.ker SC.g.hom ⧸ LinearMap.range SC.moduleCatToCycles) →ₗ[ℚ] ℚ :=
    ψ.comp (singularHomologyConcreteIso T p).inv.hom
  let φK : LinearMap.ker SC.g.hom →ₗ[ℚ] ℚ :=
    φH.comp (LinearMap.range SC.moduleCatToCycles).mkQ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker SC.g.hom)
  let proj : (SC.X₂ : Type u) →ₗ[ℚ] LinearMap.ker SC.g.hom :=
    Submodule.projectionOnto (LinearMap.ker SC.g.hom) W hW
  let φ : (SC.X₂ : Type u) →ₗ[ℚ] ℚ := φK.comp proj
  let α : SingularCochain T p := (cochainEquivChainDual T p).symm φ
  have hα_dual : cochainEquivChainDual T p α = φ :=
    (cochainEquivChainDual T p).apply_symm_apply φ
  have hα_cyc : α ∈ singularCocycles T p := by
    rw [mem_singularCocycles_iff_comp_sc_f, hα_dual]
    ext x
    dsimp [φ, φK, proj]
    have hxK : SC.f.hom x ∈ LinearMap.ker SC.g.hom := by
      rw [LinearMap.mem_ker]
      exact SC.moduleCat_zero_apply x
    have hproj : proj (SC.f.hom x) = SC.moduleCatToCycles x := by
      exact Submodule.projectionOnto_apply_left hW ⟨SC.f.hom x, hxK⟩
    change φH ((LinearMap.range SC.moduleCatToCycles).mkQ (proj (SC.f.hom x))) = 0
    rw [hproj]
    have hmk : (LinearMap.range SC.moduleCatToCycles).mkQ (SC.moduleCatToCycles x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ x)
    rw [hmk, map_zero]
  refine ⟨⟨α, hα_cyc⟩, ?_⟩
  ext h
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    ((singularHomologyConcreteIso T p).hom.hom h)
  dsimp [cocycleToRationalCohomology]
  rw [← hz]
  change cochainEquivChainDual T p α z.val = ψ h
  rw [hα_dual]
  dsimp [φ, φK, φH, proj]
  have hproj :
      Submodule.projectionOnto (LinearMap.ker SC.g.hom) W hW z.val = z :=
    Submodule.projectionOnto_apply_left hW z
  rw [hproj]
  change ψ ((singularHomologyConcreteIso T p).inv.hom (Submodule.Quotient.mk z)) = ψ h
  rw [hz]
  simp

/-- **Universal Coefficient Isomorphism over `ℚ` (`singularCohomologyEquivRational`)**:
Canonical `ℚ`-linear equivalence between Alexander–Whitney singular cohomology
`SingularCohomologyGroup T p = Z^p(T, ℚ) ⧸ B^p(T, ℚ)` and Mathlib's `singularHomologyFunctor`-dual
`RationalSingularCohomology T p`! -/
def singularCohomologyEquivRational (T : TopCat.{u}) (p : ℕ) :
    SingularCohomologyGroup T p ≃ₗ[ℚ] RationalSingularCohomology T p :=
  let liftMap : SingularCohomologyGroup T p →ₗ[ℚ] RationalSingularCohomology T p :=
    Submodule.liftQ (singularCoboundaries T p) (cocycleToRationalCohomology T p)
      (by rw [ker_cocycleToRationalCohomology])
  have hinj : Function.Injective liftMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, ← ker_cocycleToRationalCohomology]
    exact hx
  have hsurj : Function.Surjective liftMap := fun ψ ↦ by
    obtain ⟨α, hα⟩ := surjective_cocycleToRationalCohomology T p ψ
    exact ⟨Submodule.Quotient.mk α, hα⟩
  LinearEquiv.ofBijective liftMap ⟨hinj, hsurj⟩

@[simp]
lemma singularCohomologyEquivRational_mk (T : TopCat.{u}) (p : ℕ) (α : singularCocycles T p) :
    singularCohomologyEquivRational T p (Submodule.Quotient.mk α) =
      cocycleToRationalCohomology T p α :=
  rfl

-- === BÖLÜM 5: Kanonik Cup Product & Kanonik Lefschetz Operatörü (RationalSingularCohomology) ===

/-- Left coboundary cup product vanishes in cohomology (`(d γ) ⌣ β ∈ B^{p+1+q}`). -/
private lemma coboundary_left_vanishes_on_homology {T : TopCat.{u}} {p q : ℕ}
    (γ : SingularCochain T p) {β : SingularCochain T q}
    (hβ : β ∈ singularCocycles T q) :
    (⟨singularCochainCup T (p + 1) q (singularCoboundary T p γ) β,
      cocycle_cup_cocycle (by
        rw [singularCocycles, LinearMap.mem_ker]
        exact singularCoboundary_sq T p γ) hβ⟩ : singularCocycles T (p + 1 + q)) ∈
      singularCoboundaries T (p + 1 + q) := by
  have hmem :
      ∃ η : SingularCochain T (p + q),
        singularCoboundary T (p + q) η =
          fun σ ↦ singularCochainCup T (p + 1) q (singularCoboundary T p γ) β
            ((TopCat.toSSet.obj T).map (castSuccAdd p q).op σ) :=
    coboundary_cup_cocycle γ hβ
  obtain ⟨η, hη⟩ := hmem
  -- Transport `p + 1 + q = p + q + 1`
  have hEq : p + 1 + q = p + q + 1 := by omega
  -- Prove directly via `ker_cocycleToRationalCohomology`? Even cleaner: cast `η` along `hEq`!
  let c : SingularCochain T (p + 1 + q) :=
    singularCochainCup T (p + 1) q (singularCoboundary T p γ) β
  have hc_cyc : c ∈ singularCocycles T (p + 1 + q) :=
    cocycle_cup_cocycle (by
      rw [singularCocycles, LinearMap.mem_ker]
      exact singularCoboundary_sq T p γ) hβ
  -- Notice `singularCoboundaries T (p + 1 + q)` reduces by `Nat.add_right_comm` on `p + q + 1`
  -- Use `Nat` cast on `p + 1 + q`!
  have haux : ∀ (m : ℕ) (hm : m = p + q) (e : ⦋m + 1⦌ ⟶ ⦋p + q + 1⦌)
      (c' : SingularCochain T (m + 1)) (hc' : c' ∈ singularCocycles T (m + 1)),
      (∀ τ : (TopCat.toSSet.obj T) _⦋p + q + 1⦌,
        singularCoboundary T (p + q) η τ = c' ((TopCat.toSSet.obj T).map e.op τ)) →
      e = eqToHom (by rw [hm]) →
      (⟨c', hc'⟩ : singularCocycles T (m + 1)) ∈ singularCoboundaries T (m + 1) := by
    rintro m rfl e c' hc' hτ rfl
    change c' ∈ LinearMap.range (singularCoboundary T (p + q))
    refine ⟨η, ?_⟩
    ext τ
    have h1 := hτ τ
    have hid : (TopCat.toSSet.obj T).map (eqToHom rfl).op τ = τ := by
      change (TopCat.toSSet.obj T).map (𝟙 (op ⦋p + q + 1⦌)) τ = τ
      rw [CategoryTheory.Functor.map_id]
      rfl
    rwa [hid] at h1
  -- Apply `haux` with `m = p + q` via `cast` on `p + 1 + q = (p + q) + 1`
  cases q with
  | zero =>
    exact haux p rfl (castSuccAdd p 0) c hc_cyc (fun τ ↦ congrFun hη τ) rfl
  | succ q' =>
    change c ∈ LinearMap.range (singularCoboundary T (p + 1 + q'))
    let eQ : ⦋p + (q' + 1)⦌ ⟶ ⦋p + 1 + q'⦌ := eqToHom (by congr 1; omega)
    let η' : SingularCochain T (p + 1 + q') := fun τ ↦ η ((TopCat.toSSet.obj T).map eQ.op τ)
    refine ⟨η', ?_⟩
    ext τ
    let eTop : ⦋p + 1 + q' + 1⦌ ⟶ ⦋p + (q' + 1) + 1⦌ := castSuccAdd p (q' + 1)
    let eTopInv : ⦋p + (q' + 1) + 1⦌ ⟶ ⦋p + 1 + q' + 1⦌ :=
      eqToHom (by congr 1; omega)
    have hinv : eTop ≫ eTopInv = 𝟙 _ := by
      dsimp [eTop, eTopInv, castSuccAdd]
      simp
    have h1 := congrFun hη ((TopCat.toSSet.obj T).map eTopInv.op τ)
    have hRHS :
        (TopCat.toSSet.obj T).map (castSuccAdd p (q' + 1)).op
          ((TopCat.toSSet.obj T).map eTopInv.op τ) = τ := by
      have hcomp :
          (TopCat.toSSet.obj T).map eTop.op ((TopCat.toSSet.obj T).map eTopInv.op τ) =
            (TopCat.toSSet.obj T).map (eTop ≫ eTopInv).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      change (TopCat.toSSet.obj T).map eTop.op ((TopCat.toSSet.obj T).map eTopInv.op τ) = τ
      rw [hcomp, hinv, op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hRHS] at h1
    dsimp only [c]
    rw [← h1]
    dsimp [singularCoboundary, η']
    rw [← Equiv.sum_comp (finCongr (show p + (q' + 1) + 2 = p + 1 + q' + 2 by omega))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 2
    have hδ' :
        eQ ≫ SimplexCategory.δ (Fin.cast (by omega) i) = SimplexCategory.δ i ≫ eTopInv := by
      ext ⟨k, hk⟩
      dsimp only [eQ, eTopInv]
      simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
      split_ifs <;> omega
    have hcomp1 :
        (TopCat.toSSet.obj T).map eQ.op ((TopCat.toSSet.obj T).δ (Fin.cast (by omega) i) τ) =
          (TopCat.toSSet.obj T).map (eQ ≫ SimplexCategory.δ (Fin.cast (by omega) i)).op τ := by
      simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
    have hcomp2 :
        (TopCat.toSSet.obj T).δ i ((TopCat.toSSet.obj T).map eTopInv.op τ) =
          (TopCat.toSSet.obj T).map (SimplexCategory.δ i ≫ eTopInv).op τ := by
      simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
    change (TopCat.toSSet.obj T).map eQ.op ((TopCat.toSSet.obj T).δ (Fin.cast (by omega) i) τ) =
      (TopCat.toSSet.obj T).δ i ((TopCat.toSSet.obj T).map eTopInv.op τ)
    rw [hcomp1, hcomp2, hδ']

/-- **Descended Alexander–Whitney Cup Product on `SingularCohomologyGroup`**:
`H^p_AW(T, ℚ) →ₗ[ℚ] H^q_AW(T, ℚ) →ₗ[ℚ] H^{p+q}_AW(T, ℚ)`. -/
def singularCohomologyGroupCup (T : TopCat.{u}) (p q : ℕ) :
    SingularCohomologyGroup T p →ₗ[ℚ]
      SingularCohomologyGroup T q →ₗ[ℚ] SingularCohomologyGroup T (p + q) := by
  let onCocycles : singularCocycles T p →ₗ[ℚ] singularCocycles T q →ₗ[ℚ]
      SingularCohomologyGroup T (p + q) :=
    { toFun := fun α ↦
        { toFun := fun β ↦
            Submodule.Quotient.mk ⟨singularCochainCup T p q α.val β.val,
              cocycle_cup_cocycle α.property β.property⟩
          map_add' := fun β₁ β₂ ↦ by
            rw [← Submodule.Quotient.mk_add]
            congr 1
            apply Subtype.ext
            exact map_add (singularCochainCup T p q α.val) β₁.val β₂.val
          map_smul' := fun c β ↦ by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
            congr 1
            apply Subtype.ext
            exact map_smul (singularCochainCup T p q α.val) c β.val }
      map_add' := fun α₁ α₂ ↦ by
        ext β
        change (Submodule.Quotient.mk (p := singularCoboundaries T (p + q))
            ⟨singularCochainCup T p q (α₁ + α₂).val β.val,
              cocycle_cup_cocycle (α₁ + α₂).property β.property⟩) =
          (Submodule.Quotient.mk (p := singularCoboundaries T (p + q))
            ⟨singularCochainCup T p q α₁.val β.val,
              cocycle_cup_cocycle α₁.property β.property⟩) +
          (Submodule.Quotient.mk (p := singularCoboundaries T (p + q))
            ⟨singularCochainCup T p q α₂.val β.val,
              cocycle_cup_cocycle α₂.property β.property⟩)
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        exact LinearMap.congr_fun (map_add (singularCochainCup T p q) α₁.val α₂.val) β.val
      map_smul' := fun c α ↦ by
        ext β
        simp only [RingHom.id_apply]
        change (Submodule.Quotient.mk (p := singularCoboundaries T (p + q))
            ⟨singularCochainCup T p q (c • α).val β.val,
              cocycle_cup_cocycle (c • α).property β.property⟩) =
          c • (Submodule.Quotient.mk (p := singularCoboundaries T (p + q))
            ⟨singularCochainCup T p q α.val β.val,
              cocycle_cup_cocycle α.property β.property⟩)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        exact LinearMap.congr_fun (map_smul (singularCochainCup T p q) c α.val) β.val }
  let liftRight : singularCocycles T p →ₗ[ℚ]
      SingularCohomologyGroup T q →ₗ[ℚ] SingularCohomologyGroup T (p + q) :=
    { toFun := fun α ↦
        Submodule.liftQ (singularCoboundaries T q) (onCocycles α) (by
          intro β hβ
          rw [LinearMap.mem_ker]
          cases q with
          | zero =>
            rw [singularCoboundaries, Submodule.mem_bot] at hβ
            subst hβ
            exact map_zero (onCocycles α)
          | succ q' =>
            rcases hβ with ⟨γ, hγ⟩
            change Submodule.Quotient.mk
              (⟨singularCochainCup T p (q' + 1) α.val β.val,
                cocycle_cup_cocycle α.property β.property⟩ : singularCocycles T (p + (q' + 1))) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            change singularCochainCup T p (q' + 1) α.val β.val ∈
              LinearMap.range (singularCoboundary T (p + q'))
            refine ⟨((-1 : ℚ) ^ p) • singularCochainCup T p q' α.val γ, ?_⟩
            rw [cocycle_cup_coboundary α.property γ, hγ]
            rfl)
      map_add' := fun α₁ α₂ ↦ by
        ext β
        change onCocycles (α₁ + α₂) β = onCocycles α₁ β + onCocycles α₂ β
        exact LinearMap.congr_fun (map_add onCocycles α₁ α₂) β
      map_smul' := fun c α ↦ by
        ext β
        change onCocycles (c • α) β = c • onCocycles α β
        exact LinearMap.congr_fun (map_smul onCocycles c α) β }
  exact Submodule.liftQ (singularCoboundaries T p) liftRight (by
    intro α hα
    rw [LinearMap.mem_ker]
    ext β
    change onCocycles α β = 0
    cases p with
    | zero =>
      rw [singularCoboundaries, Submodule.mem_bot] at hα
      subst hα
      exact LinearMap.congr_fun (map_zero onCocycles) β
    | succ p' =>
      rcases hα with ⟨γ, hγ⟩
      change singularCoboundary T p' γ = α.val at hγ
      change Submodule.Quotient.mk
        (⟨singularCochainCup T (p' + 1) q α.val β.val,
          cocycle_cup_cocycle α.property β.property⟩ : singularCocycles T (p' + 1 + q)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hEq :
          (⟨singularCochainCup T (p' + 1) q α.val β.val,
            cocycle_cup_cocycle α.property β.property⟩ : singularCocycles T (p' + 1 + q)) =
          ⟨singularCochainCup T (p' + 1) q (singularCoboundary T p' γ) β.val,
            cocycle_cup_cocycle (by
              rw [singularCocycles, LinearMap.mem_ker]
              exact singularCoboundary_sq T p' γ) β.property⟩ := by
        apply Subtype.ext
        dsimp only
        rw [hγ]
      rw [hEq]
      exact coboundary_left_vanishes_on_homology γ β.property)

@[simp]
lemma singularCohomologyGroupCup_mk (T : TopCat.{u}) (p q : ℕ)
    (α : singularCocycles T p) (β : singularCocycles T q) :
    singularCohomologyGroupCup T p q (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
      Submodule.Quotient.mk
        ⟨singularCochainCup T p q α.val β.val, cocycle_cup_cocycle α.property β.property⟩ :=
  rfl

/-- **THE CANONICAL ALEXANDER–WHITNEY CUP PRODUCT ON `RationalSingularCohomology T`**:
`H^p_sing(T, ℚ) →ₗ[ℚ] H^q_sing(T, ℚ) →ₗ[ℚ] H^{p+q}_sing(T, ℚ)`,
acting directly on the exact carrier of `SmoothProjectiveHodgePackage.cohomology`! -/
def rationalSingularCupProduct (T : TopCat.{u}) (p q : ℕ) :
    RationalSingularCohomology T p →ₗ[ℚ]
      RationalSingularCohomology T q →ₗ[ℚ] RationalSingularCohomology T (p + q) where
  toFun α :=
    (singularCohomologyEquivRational T (p + q)).toLinearMap.comp
      ((singularCohomologyGroupCup T p q ((singularCohomologyEquivRational T p).symm α)).comp
        (singularCohomologyEquivRational T q).symm.toLinearMap)
  map_add' α₁ α₂ := by
    ext β
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c α := by
    ext β
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- The canonical unit class `1 ∈ H⁰_sing(T, ℚ) = RationalSingularCohomology T 0`. -/
def rationalSingularCupUnit (T : TopCat.{u}) : RationalSingularCohomology T 0 :=
  singularCohomologyEquivRational T 0
    (Submodule.Quotient.mk ⟨singularCochainOne T, by
      rw [singularCocycles, LinearMap.mem_ker]
      exact singularCoboundary_one T⟩)

/-- **Right Unit Law on `RationalSingularCohomology`**: `α ⌣ 1 = α`. -/
theorem rationalSingularCupProduct_one_right (T : TopCat.{u}) (p : ℕ)
    (α : RationalSingularCohomology T p) :
    rationalSingularCupProduct T p 0 α (rationalSingularCupUnit T) = α := by
  dsimp only [rationalSingularCupProduct, rationalSingularCupUnit, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(singularCohomologyEquivRational T 0).symm_apply_apply]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T p)
    ((singularCohomologyEquivRational T p).symm α)
  rw [← hc]
  have hcup :
      singularCohomologyGroupCup T p 0 (Submodule.Quotient.mk c)
        (Submodule.Quotient.mk ⟨singularCochainOne T, by
          rw [singularCocycles, LinearMap.mem_ker]
          exact singularCoboundary_one T⟩) =
      Submodule.Quotient.mk c := by
    rw [singularCohomologyGroupCup_mk]
    congr 1
    apply Subtype.ext
    exact singularCochainCup_one_right T p c.val
  rw [hcup, hc]
  exact (singularCohomologyEquivRational T p).apply_symm_apply α

/-- **Canonical Lefschetz Cup-Product Operator on `RationalSingularCohomology`**:
Given ANY degree-2 cohomology class `h ∈ H²_sing(T, ℚ)` (such as the hyperplane class
`c₁(𝒪(1)) = [ω_FS]`), defines the step-by-step Lefschetz operator
`L_h : H^{2p}_sing(T, ℚ) →ₗ[ℚ] H^{2(p+1)}_sing(T, ℚ)` directly as `α ↦ α ⌣ h`! -/
def canonicalLefschetzOp (T : TopCat.{u}) (h : RationalSingularCohomology T 2) (p : ℕ) :
    RationalSingularCohomology T (2 * p) →ₗ[ℚ] RationalSingularCohomology T (2 * (p + 1)) :=
  (rationalSingularCupProduct T (2 * p) 2).flip h

-- === BÖLÜM 6: Cup Product ve Lefschetz Operatörünün Sürekli Haritalarda Funktoriyelliği ===

/-- Cochain pullback is adjoint to the chain-complex pushforward `SSet.chainComplexMap`. -/
lemma cochainToChainHom_pullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ)
    (α : SingularCochain T₂ p) :
    cochainToChainHom T₁ p (singularCochainPullback f p α) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) RatCoeffObj.{u}).f p ≫
        cochainToChainHom T₂ p α := by
  apply (TopCat.toSSet.obj T₁).chainComplex_hom_ext
  intro σ
  rw [ιChainComplex_cochainToChainHom, ← Category.assoc, SSet.ι_chainComplexMap_f,
    ιChainComplex_cochainToChainHom]
  rfl

/-- Pullback of a cocycle along a continuous map `f : T₁ ⟶ T₂` is a cocycle. -/
lemma singularCochainPullback_mem_cocycles {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ)
    {α : SingularCochain T₂ p} (hα : α ∈ singularCocycles T₂ p) :
    singularCochainPullback f p α ∈ singularCocycles T₁ p := by
  rw [singularCocycles, LinearMap.mem_ker] at hα ⊢
  rw [singularCoboundary_pullback, hα, map_zero]

/-- Induced pullback `f^* : H^p_AW(T₂, ℚ) →ₗ[ℚ] H^p_AW(T₁, ℚ)` on Alexander–Whitney cohomology. -/
def singularCohomologyGroupPullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ) :
    SingularCohomologyGroup T₂ p →ₗ[ℚ] SingularCohomologyGroup T₁ p :=
  let onCocycles : singularCocycles T₂ p →ₗ[ℚ] SingularCohomologyGroup T₁ p :=
    { toFun := fun α ↦
        Submodule.Quotient.mk ⟨singularCochainPullback f p α.val,
          singularCochainPullback_mem_cocycles f p α.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ (singularCoboundaries T₂ p) onCocycles (by
    intro α hα
    rw [LinearMap.mem_ker]
    cases p with
    | zero =>
      rw [singularCoboundaries, Submodule.mem_bot] at hα
      subst hα
      exact map_zero onCocycles
    | succ k =>
      rcases hα with ⟨γ, hγ⟩
      change singularCoboundary T₂ k γ = α.val at hγ
      change Submodule.Quotient.mk
        (⟨singularCochainPullback f (k + 1) α.val,
          singularCochainPullback_mem_cocycles f (k + 1) α.property⟩ :
          singularCocycles T₁ (k + 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change singularCochainPullback f (k + 1) α.val ∈ LinearMap.range (singularCoboundary T₁ k)
      refine ⟨singularCochainPullback f k γ, ?_⟩
      rw [singularCoboundary_pullback, hγ])

@[simp]
lemma singularCohomologyGroupPullback_mk {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ)
    (α : singularCocycles T₂ p) :
    singularCohomologyGroupPullback f p (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk ⟨singularCochainPullback f p α.val,
        singularCochainPullback_mem_cocycles f p α.property⟩ :=
  rfl

/-- Pullback preserves the Alexander–Whitney cup product on `SingularCohomologyGroup`. -/
lemma singularCohomologyGroupPullback_cup {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p q : ℕ)
    (x : SingularCohomologyGroup T₂ p) (y : SingularCohomologyGroup T₂ q) :
    singularCohomologyGroupPullback f (p + q) (singularCohomologyGroupCup T₂ p q x y) =
      singularCohomologyGroupCup T₁ p q
        (singularCohomologyGroupPullback f p x) (singularCohomologyGroupPullback f q y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T₂ p) x
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T₂ q) y
  rw [singularCohomologyGroupCup_mk, singularCohomologyGroupPullback_mk,
    singularCohomologyGroupPullback_mk, singularCohomologyGroupPullback_mk,
    singularCohomologyGroupCup_mk]
  rfl

/-- **Naturality of the Universal Coefficient Isomorphism over `ℚ`**:
`singularCohomologyEquivRational` commutes strictly with continuous pullbacks `f : T₁ ⟶ T₂`. -/
theorem singularCohomologyEquivRational_pullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p : ℕ)
    (x : SingularCohomologyGroup T₂ p) :
    singularCohomologyEquivRational T₁ p (singularCohomologyGroupPullback f p x) =
      singularCohomologyPullback f p (singularCohomologyEquivRational T₂ p x) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries T₂ p) x
  rw [singularCohomologyGroupPullback_mk, singularCohomologyEquivRational_mk,
    singularCohomologyEquivRational_mk]
  let Cmap := SSet.chainComplexMap (TopCat.toSSet.map f) RatCoeffObj.{u}
  let SC₁ := (singularChainComplexObj T₁).sc p
  let SC₂ := (singularChainComplexObj T₂).sc p
  let φ : SC₁ ⟶ SC₂ :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) p).map Cmap
  have hdiag :
      SC₁.moduleCatLeftHomologyData.π ≫
          (singularHomologyConcreteIso T₁ p).inv ≫
          singularHomologyMap f p ≫
          (singularHomologyConcreteIso T₂ p).hom =
        SC₁.moduleCatCyclesIso.inv ≫
          ShortComplex.cyclesMap φ ≫
          SC₂.moduleCatCyclesIso.hom ≫
          SC₂.moduleCatLeftHomologyData.π := by
    calc
      SC₁.moduleCatLeftHomologyData.π ≫
          (singularHomologyConcreteIso T₁ p).inv ≫
          singularHomologyMap f p ≫
          (singularHomologyConcreteIso T₂ p).hom
        = (SC₁.moduleCatLeftHomologyData.π ≫ SC₁.moduleCatHomologyIso.inv) ≫
            ShortComplex.homologyMap φ ≫ SC₂.moduleCatHomologyIso.hom := by
              simp only [singularHomologyConcreteIso, Category.assoc]
              rfl
      _ = (SC₁.moduleCatCyclesIso.inv ≫ SC₁.homologyπ) ≫
            ShortComplex.homologyMap φ ≫ SC₂.moduleCatHomologyIso.hom := by
              rw [← ShortComplex.moduleCatCyclesIso_inv_π]
      _ = SC₁.moduleCatCyclesIso.inv ≫
            (SC₁.homologyπ ≫ ShortComplex.homologyMap φ) ≫
            SC₂.moduleCatHomologyIso.hom := by
              simp only [Category.assoc]
      _ = SC₁.moduleCatCyclesIso.inv ≫
            (ShortComplex.cyclesMap φ ≫ SC₂.homologyπ) ≫
            SC₂.moduleCatHomologyIso.hom := by
              rw [ShortComplex.homologyπ_naturality]
      _ = SC₁.moduleCatCyclesIso.inv ≫
            ShortComplex.cyclesMap φ ≫
            (SC₂.homologyπ ≫ SC₂.moduleCatHomologyIso.hom) := by
              simp only [Category.assoc]
      _ = SC₁.moduleCatCyclesIso.inv ≫
            ShortComplex.cyclesMap φ ≫
            SC₂.moduleCatCyclesIso.hom ≫
            SC₂.moduleCatLeftHomologyData.π := by
              rw [ShortComplex.π_moduleCatCyclesIso_hom]
  have hval_mor :
      SC₁.moduleCatCyclesIso.inv ≫
          ShortComplex.cyclesMap φ ≫
          SC₂.moduleCatCyclesIso.hom ≫
          SC₂.moduleCatLeftHomologyData.i =
        SC₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
    rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      ← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  ext h
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (LinearMap.range SC₁.moduleCatToCycles)
    ((singularHomologyConcreteIso T₁ p).hom.hom h)
  have hh : h = (singularHomologyConcreteIso T₁ p).inv.hom (Submodule.Quotient.mk z) := by
    rw [hz]
    simp
  let z' : LinearMap.ker SC₂.g.hom :=
    (SC₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ SC₂.moduleCatCyclesIso.hom) z
  have hz'_val : z'.val = (Cmap.f p).hom z.val := by
    have hv := congrArg (fun m ↦ m z) hval_mor
    simpa [z', SC₁, SC₂, φ, ShortComplex.moduleCatLeftHomologyData] using hv
  have hpush :
      (singularHomologyConcreteIso T₂ p).hom.hom ((singularHomologyMap f p).hom h) =
        Submodule.Quotient.mk z' := by
    rw [hh]
    have hd := congrArg (fun m ↦ m z) hdiag
    simpa [z', ShortComplex.moduleCatLeftHomologyData] using hd
  change cocycleToRationalCohomology T₁ p
      ⟨singularCochainPullback f p α.val,
        singularCochainPullback_mem_cocycles f p α.property⟩ h =
    cocycleToRationalCohomology T₂ p α ((singularHomologyMap f p).hom h)
  dsimp [cocycleToRationalCohomology]
  rw [← hz, hpush]
  change (cochainToChainHom T₁ p (singularCochainPullback f p α.val) z.val).down =
    (cochainToChainHom T₂ p α.val z'.val).down
  rw [cochainToChainHom_pullback, hz'_val]
  rfl

/-- **Functoriality of the Canonical Cup Product (`f^*(α ⌣ β) = f^*(α) ⌣ f^*(β)`)**:
Every continuous map `f : T₁ ⟶ T₂` induces a graded `ℚ`-algebra homomorphism on
`RationalSingularCohomology`! -/
theorem rationalSingularCupProduct_pullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (p q : ℕ)
    (α : RationalSingularCohomology T₂ p) (β : RationalSingularCohomology T₂ q) :
    singularCohomologyPullback f (p + q) (rationalSingularCupProduct T₂ p q α β) =
      rationalSingularCupProduct T₁ p q
        (singularCohomologyPullback f p α) (singularCohomologyPullback f q β) := by
  let x := (singularCohomologyEquivRational T₂ p).symm α
  let y := (singularCohomologyEquivRational T₂ q).symm β
  have hα : α = singularCohomologyEquivRational T₂ p x :=
    ((singularCohomologyEquivRational T₂ p).apply_symm_apply α).symm
  have hβ : β = singularCohomologyEquivRational T₂ q y :=
    ((singularCohomologyEquivRational T₂ q).apply_symm_apply β).symm
  rw [hα, hβ]
  dsimp only [rationalSingularCupProduct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(singularCohomologyEquivRational T₂ p).symm_apply_apply,
    (singularCohomologyEquivRational T₂ q).symm_apply_apply,
    ← singularCohomologyEquivRational_pullback f p x,
    ← singularCohomologyEquivRational_pullback f q y,
    (singularCohomologyEquivRational T₁ p).symm_apply_apply,
    (singularCohomologyEquivRational T₁ q).symm_apply_apply,
    ← singularCohomologyEquivRational_pullback f (p + q),
    singularCohomologyGroupPullback_cup]

/-- **Functoriality of the Canonical Lefschetz Operator**:
Pulling back a Lefschetz-multiplied class along any continuous map `f : T₁ ⟶ T₂` (such as a
projective embedding `X(ℂ) ↪ ℙ^N_ℂ(ℂ)`) equals applying the pulled-back hyperplane class `f^* h`! -/
theorem canonicalLefschetzOp_pullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂)
    (h : RationalSingularCohomology T₂ 2) (p : ℕ)
    (α : RationalSingularCohomology T₂ (2 * p)) :
    singularCohomologyPullback f (2 * (p + 1)) (canonicalLefschetzOp T₂ h p α) =
      canonicalLefschetzOp T₁ (singularCohomologyPullback f 2 h) p
        (singularCohomologyPullback f (2 * p) α) :=
  rationalSingularCupProduct_pullback f (2 * p) 2 α h

end HodgeConjecture.Cohomology
