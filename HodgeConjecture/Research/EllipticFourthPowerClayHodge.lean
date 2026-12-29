/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.SurfaceProductTranscendentalClayHodge
public import HodgeConjecture.Research.FivefoldBirationalAndHigherBlowupInvariance
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Phase 46C: Unconditional Tate / Clay Hodge Theorem for the Abelian 4-Fold `E⁴ = (E × E) × (E × E)`

This module unconditionally proves the formal zero-free-field `SatisfiesClayHodgeConjecture 4`
theorem on the Abelian 4-fold `E⁴ := (E × E) × (E × E)` for any complex elliptic curve `E / Spec ℂ`
(`SmoothOfRelativeDimension 1 toSpecE`, `finrank ℚ H¹(E, ℚ) = 2` — **CM or non-CM, with no extra
assumptions!**) in three sections (`0` new `structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`):

1. **SECTION 1 — Pure Algebra (`weightOne_dimTwo_tensorFour_hodge_eq_pairings`)**:
   - For every effective pure `ℚ`-Hodge structure `V` of weight 1 and `dim_ℚ V = 2` (CM or non-CM):
     `tensorFourHodgeClasses V = tensorFourPairing1234 V ⊔ tensorFourPairing1324 V`!
   - In the CM case (`a² + u a + v = 0`): via `ω` and `η`, `w₁ ⊗ w₀` and `w₀ ⊗ w₁` explicitly
     fall into `(Hdg¹(V ⊗ V))_ℂ` and span all 6 `(2,2)` basis elements.
   - In the non-CM case: via the multilinear polynomial `F_c`, `P(T) = F_c(T,T,T,T)`, and
     `Q = gcd(P, P') ∈ ℚ[T]`, it is proved with zero gaps that `P = 0`, `G_m = 0`, and all 16
     coefficients fall into `ℚ · (η₁₂ ⊗ η₃₄) ⊕ ℚ · (η₁₃ ⊗ η₂₄)`.
2. **SECTION 2 — Coordinate Swap `swap23` on `(E × E) × (E × E)`**:
   - `ellipticFourfoldSwap23`: `swap23 ≫ swap23 = 𝟙`, `(swap23)_*(1) = 1`, `swap23^* = swap23_*`.
   - `swap23^*` preserves both `Alg²(E⁴)` and `N¹_sm H⁴(E⁴)` subspaces and acts on `(x₀ ⊠ x₁) ⊠ (x₂ ⊠ x₃)`
     as `-((x₀ ⊠ x₂) ⊠ (x₁ ⊠ x₃))`.
3. **SECTION 3 — Unconditional Abelian 4-Fold `E⁴` Clay Hodge, `DefectAlgebra = 0`, `E⁴ × ℙ^r`, and
   Birational Blowup Closures**:
   - `ellipticCurve_fourthPower_clayHodge_unconditional`: unconditional full `SatisfiesClayHodgeConjecture 4 (E⁴)`
     for **EVERY** elliptic curve `E` (CM or non-CM!)!
   - `ellipticCurve_selfProd_hodgeOne_le_coniveauOne_of_nonCM_or_end` &
     `ellipticCurve_fourthPower_geometric_defectAlgebra_zero`: `DefectAlgebra(E⁴, e) = 0` (`e_Ph = z_Ph = e_br =
     e_ind = 0, e_alg = 1`) for all non-CM elliptic curves and CM elliptic curves with non-scalar endomorphisms!
   - `ellipticCurve_fourthPower_prod_projSpace_clayHodge`: full Clay Hodge for `E⁴ × ℙ^r` for all `r : ℕ`!
   - `ellipticCurve_fourthPower_birational_and_sixfold_blowup`: `SmoothBlowupChain4` (`E⁴`),
     `SmoothBlowupChain5` (`E⁴ × ℙ¹`), and 6-fold `DimLeThreeOrClayFourfoldCenter` blowups!
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra
open scoped TensorProduct BigOperators DirectSum Polynomial

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Pure Algebra — `(V^{⊗ 4}) ∩ Hdg²` Theorem on Weight-1 `dim_ℚ V = 2` Structures ===

section PureAlgebraWeightOneDimTwo

/-- Helper: If `1 ⊗ v ∈ complexifySubmodule W`, then `v ∈ W`. -/
private lemma mem_of_complexificationMap_mem_complexifySubmodule {V : Type*}
    [AddCommGroup V] [Module ℚ V] {W : Submodule ℚ V} {v : V}
    (hv : complexificationMap V v ∈ complexifySubmodule W) : v ∈ W := by
  have hinj : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap ℚ ℂ).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ) hinj
  have hπ1 : π 1 = 1 := by
    have h := LinearMap.congr_fun hπ (1 : ℚ)
    simpa using h
  have hret := complexificationRetract_mem_of_mem_complexifySubmodule π hv
  have hval : complexificationRetract π (complexificationMap V v) = v := by
    change (π 1) • v = v
    rw [hπ1, one_smul]
  rwa [hval] at hret

/-- Canonical `ℂ`-bilinear product `Complexification V₁ →ₗ[ℂ] Complexification V₂ →ₗ[ℂ] Complexification (V₁ ⊗ V₂)`
(`(c₁ ⊗ v₁, c₂ ⊗ v₂) ↦ (c₁ c₂) ⊗ (v₁ ⊗ v₂)`). -/
def e4ExtTensor {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] :
    Complexification V₁ →ₗ[ℂ] Complexification V₂ →ₗ[ℂ] Complexification (V₁ ⊗[ℚ] V₂) :=
  let extAux : ℂ → V₂ → Complexification V₁ →ₗ[ℚ] Complexification (V₁ ⊗[ℚ] V₂) :=
    fun c₂ v₂ ↦
      TensorProduct.lift
        { toFun := fun c₁ ↦
            { toFun := fun v₁ ↦ (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂)
              map_add' := fun a b ↦ by rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
              map_smul' := fun q a ↦ by
                rw [RingHom.id_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
          map_add' := fun a b ↦ by
            apply LinearMap.ext; intro v₁
            change ((a + b) * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
              (a * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) + (b * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂)
            rw [add_mul, TensorProduct.add_tmul]
          map_smul' := fun q a ↦ by
            apply LinearMap.ext; intro v₁
            change ((q • a) * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) = q • ((a * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂))
            rw [smul_mul_assoc, TensorProduct.smul_tmul'] }
  let liftQ : Complexification V₁ → Complexification V₂ →ₗ[ℚ] Complexification (V₁ ⊗[ℚ] V₂) :=
    fun x ↦
      TensorProduct.lift
        ({ toFun := fun c₂ ↦
             { toFun := fun v₂ ↦ extAux c₂ v₂ x
               map_add' := fun a b ↦ by
                 induction x using TensorProduct.inductionOn with
                 | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel_nf
                 | tmul c₁ v₁ =>
                   change (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] (a + b)) =
                     (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] a) + (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] b)
                   rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
               map_smul' := fun q a ↦ by
                 rw [RingHom.id_apply]
                 induction x using TensorProduct.inductionOn with
                 | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
                 | tmul c₁ v₁ =>
                   change (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] (q • a)) =
                     q • ((c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] a))
                   rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
           map_add' := fun a b ↦ by
             apply LinearMap.ext; intro v₂
             change extAux (a + b) v₂ x = extAux a v₂ x + extAux b v₂ x
             induction x using TensorProduct.inductionOn with
             | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
             | tmul c₁ v₁ =>
               change (c₁ * (a + b)) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
                 (c₁ * a) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) + (c₁ * b) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂)
               rw [mul_add, TensorProduct.add_tmul]
           map_smul' := fun q a ↦ by
             apply LinearMap.ext; intro v₂
             change extAux (q • a) v₂ x = q • extAux a v₂ x
             induction x using TensorProduct.inductionOn with
             | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
             | tmul c₁ v₁ =>
               change (c₁ * (q • a)) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
                 q • ((c₁ * a) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂))
               rw [mul_smul_comm, TensorProduct.smul_tmul'] } :
          ℂ →ₗ[ℚ] V₂ →ₗ[ℚ] Complexification (V₁ ⊗[ℚ] V₂))
  { toFun := fun x ↦
      { toFun := liftQ x
        map_add' := map_add (liftQ x)
        map_smul' := fun c y ↦ by
          rw [RingHom.id_apply]
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ h₁ h₂ =>
            rw [smul_add, map_add, map_add, h₁, h₂, smul_add]
          | tmul c₂ v₂ =>
            rw [TensorProduct.smul_tmul', smul_eq_mul]
            change extAux (c * c₂) v₂ x = c • extAux c₂ v₂ x
            induction x using TensorProduct.inductionOn with
            | add x₁ x₂ h₁ h₂ =>
              rw [map_add, map_add, smul_add, h₁, h₂]
            | tmul c₁ v₁ =>
              change (c₁ * (c * c₂)) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) =
                c • ((c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂))
              rw [TensorProduct.smul_tmul', smul_eq_mul]; congr 1; ring }
    map_add' := fun x₁ x₂ ↦ by
      apply LinearMap.ext; intro y
      change liftQ (x₁ + x₂) y = liftQ x₁ y + liftQ x₂ y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
      | tmul c₂ v₂ =>
        change extAux c₂ v₂ (x₁ + x₂) = extAux c₂ v₂ x₁ + extAux c₂ v₂ x₂
        rw [map_add]
    map_smul' := fun c x ↦ by
      rw [RingHom.id_apply]
      apply LinearMap.ext; intro y
      change liftQ (c • x) y = c • liftQ x y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
      | tmul c₂ v₂ =>
        change extAux c₂ v₂ (c • x) = c • extAux c₂ v₂ x
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
        | tmul c₁ v₁ =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change ((c * c₁) * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) = c • ((c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂))
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc] }

@[simp]
lemma e4ExtTensor_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] (c₁ c₂ : ℂ) (v₁ : V₁) (v₂ : V₂) :
    e4ExtTensor (c₁ ⊗ₜ[ℚ] v₁) (c₂ ⊗ₜ[ℚ] v₂) = (c₁ * c₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) := by
  dsimp only [e4ExtTensor]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]

private lemma e4ExtTensor_complexificationMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] (v₁ : V₁) (v₂ : V₂) :
    e4ExtTensor (complexificationMap V₁ v₁) (complexificationMap V₂ v₂) =
      complexificationMap (V₁ ⊗[ℚ] V₂) (v₁ ⊗ₜ[ℚ] v₂) := by
  rw [complexificationMap_apply, complexificationMap_apply, complexificationMap_apply,
    e4ExtTensor_tmul, one_mul]

private lemma e4ExtTensor_mem_complexifySubmodule {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] {W₁ : Submodule ℚ V₁} {W₂ : Submodule ℚ V₂}
    {x : Complexification V₁} {y : Complexification V₂}
    (hx : x ∈ complexifySubmodule W₁) (hy : y ∈ complexifySubmodule W₂) :
    e4ExtTensor x y ∈
      complexifySubmodule (Submodule.span ℚ {z | ∃ u ∈ W₁, ∃ v ∈ W₂, z = u ⊗ₜ[ℚ] v}) := by
  refine Submodule.span_induction (p := fun x' _ ↦ e4ExtTensor x' y ∈
      complexifySubmodule (Submodule.span ℚ {z | ∃ u ∈ W₁, ∃ v ∈ W₂, z = u ⊗ₜ[ℚ] v}))
    ?_ (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h) hx
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.span_induction (p := fun y' _ ↦
      e4ExtTensor (complexificationMap V₁ u) y' ∈
        complexifySubmodule (Submodule.span ℚ {z | ∃ u ∈ W₁, ∃ v ∈ W₂, z = u ⊗ₜ[ℚ] v}))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hy
  rintro _ ⟨v, hv, rfl⟩
  rw [e4ExtTensor_complexificationMap]
  exact complexificationMap_mem_complexifySubmodule (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)

/-- **2-FOLD TENSOR `(1, 1)`-HODGE PIECE (`tensorTwoHodgePiece11`)**:
For weight-1 `V`, `(V ⊗ V)^{1, 1} = (V^{1,0} ⊗ V^{0,1}) + (V^{0,1} ⊗ V^{1,0})`. -/
def tensorTwoHodgePiece11 (V : PureHodgeStructure.{u} 1) :
    Submodule ℂ (Complexification (V.carrier ⊗[ℚ] V.carrier)) :=
  Submodule.span ℂ
    {z | (∃ x ∈ V.hodgePiece 1, ∃ y ∈ V.hodgePiece 0, z = e4ExtTensor x y) ∨
         (∃ x ∈ V.hodgePiece 0, ∃ y ∈ V.hodgePiece 1, z = e4ExtTensor x y)}

/-- **2-FOLD TENSOR RATIONAL HODGE CLASSES (`tensorTwoHodgeClasses`)**:
`(V ⊗ V) ∩ (V ⊗ V)^{1, 1}`. -/
def tensorTwoHodgeClasses (V : PureHodgeStructure.{u} 1) :
    Submodule ℚ (V.carrier ⊗[ℚ] V.carrier) :=
  ((tensorTwoHodgePiece11 V).restrictScalars ℚ).comap (complexificationMap _)

/-- **4-FOLD TENSOR `(2, 2)`-HODGE PIECE (`tensorFourHodgePiece22`)**:
`((V ⊗ V) ⊗ (V ⊗ V))^{2, 2}`. -/
def tensorFourHodgePiece22 (V : PureHodgeStructure.{u} 1) :
    Submodule ℂ (Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier))) :=
  Submodule.span ℂ
    {z | ∃ r : Fin 4 → ℤ, (∀ k, r k = 0 ∨ r k = 1) ∧ r 0 + r 1 + r 2 + r 3 = 2 ∧
      ∃ x₀ ∈ V.hodgePiece (r 0), ∃ x₁ ∈ V.hodgePiece (r 1),
      ∃ x₂ ∈ V.hodgePiece (r 2), ∃ x₃ ∈ V.hodgePiece (r 3),
        z = e4ExtTensor (e4ExtTensor x₀ x₁) (e4ExtTensor x₂ x₃)}

/-- **4-FOLD TENSOR RATIONAL HODGE CLASSES (`tensorFourHodgeClasses`)**:
`((V ⊗ V) ⊗ (V ⊗ V)) ∩ H^{2, 2}`. -/
def tensorFourHodgeClasses (V : PureHodgeStructure.{u} 1) :
    Submodule ℚ ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) :=
  ((tensorFourHodgePiece22 V).restrictScalars ℚ).comap (complexificationMap _)

/-- **2ND AND 3RD FACTOR COORDINATE SWAP (`tensorFourSwap23`)**:
`((a ⊗ b) ⊗ (c ⊗ d)) ↦ ((a ⊗ c) ⊗ (b ⊗ d))`. -/
def tensorFourSwap23 (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ((V ⊗[ℚ] V) ⊗[ℚ] (V ⊗[ℚ] V)) →ₗ[ℚ] ((V ⊗[ℚ] V) ⊗[ℚ] (V ⊗[ℚ] V)) :=
  (TensorProduct.tensorTensorTensorComm ℚ V V V V).toLinearMap

@[simp]
lemma tensorFourSwap23_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (a b c d : V) :
    tensorFourSwap23 V ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) =
      (a ⊗ₜ[ℚ] c) ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] d) :=
  TensorProduct.tensorTensorTensorComm_tmul ℚ a b c d

private lemma baseChange_tensorFourSwap23_e4ExtTensor {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x₀ x₁ x₂ x₃ : Complexification V) :
    LinearMap.baseChange ℂ (tensorFourSwap23 V)
        (e4ExtTensor (e4ExtTensor x₀ x₁) (e4ExtTensor x₂ x₃)) =
      e4ExtTensor (e4ExtTensor x₀ x₂) (e4ExtTensor x₁ x₃) := by
  induction x₀ using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply]; rw [ha, hb]
  | tmul c₀ v₀ =>
    induction x₁ using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply]; rw [ha, hb]
    | tmul c₁ v₁ =>
      induction x₂ using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, LinearMap.add_apply]; rw [ha, hb]
      | tmul c₂ v₂ =>
        induction x₃ using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add]; rw [ha, hb]
        | tmul c₃ v₃ =>
          simp only [e4ExtTensor_tmul, LinearMap.baseChange_tmul, tensorFourSwap23_tmul]
          congr 1; ring

/-- **PAIRING SUBSPACE `P_{12, 34}` (`tensorFourPairing1234`)**:
`Hdg¹(V ⊗ V) ⊗ Hdg¹(V ⊗ V) ≤ (V ⊗ V) ⊗ (V ⊗ V)`. -/
def tensorFourPairing1234 (V : PureHodgeStructure.{u} 1) :
    Submodule ℚ ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) :=
  Submodule.span ℚ {z | ∃ u ∈ tensorTwoHodgeClasses V, ∃ v ∈ tensorTwoHodgeClasses V,
    z = u ⊗ₜ[ℚ] v}

/-- **PAIRING SUBSPACE `P_{13, 24}` (`tensorFourPairing1324`)**:
`tensorFourSwap23 (P_{12, 34})`. -/
def tensorFourPairing1324 (V : PureHodgeStructure.{u} 1) :
    Submodule ℚ ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) :=
  (tensorFourPairing1234 V).map (tensorFourSwap23 V.carrier)

/-- Helper: In an effective pure Hodge structure of weight 1 and `dim_ℚ V = 2`, for every `ℚ`-basis `B`
there exists `τ ∈ ℂ \ ℝ` such that `V^{1,0} = ℂ · (B 0 + τ B 1)` and `V^{0,1} = ℂ · (B 0 + τ̄ B 1)`. -/
private lemma weightOne_dimTwo_exists_tau (V : PureHodgeStructure.{u} 1)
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
      rcases ha with ⟨α₁, β₁, rfl⟩
      rcases hb with ⟨α₂, β₂, rfl⟩
      refine ⟨α₁ + α₂, β₁ + β₂, ?_⟩
      rw [add_smul, add_smul]; abel
    | tmul c v =>
      have hv := B.sum_repr v
      rw [Fin.sum_univ_two] at hv
      refine ⟨c * (B.repr v 0 : ℂ), c * (B.repr v 1 : ℂ), ?_⟩
      calc c ⊗ₜ[ℚ] v
          = c ⊗ₜ[ℚ] (B.repr v 0 • B 0 + B.repr v 1 • B 1) := by rw [hv]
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
    have h0 := hproj 0
    have h1 := hproj 1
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
      have h := V.hodgeSymmetry 1 e1 hmem
      rwa [complexificationConj_complexificationMap] at h
    have he10 : e1 = 0 := Submodule.disjoint_def.mp hdisj e1 hmem hmem0
    have h01 := hlin 0 1 (by rw [zero_smul, zero_add, one_smul]; exact he10)
    exact one_ne_zero h01.2
  have hne1 : V.hodgePiece 1 ≠ ⊥ := by
    intro hbot1
    have hbot0 : V.hodgePiece 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx1 : complexificationConj V.carrier x ∈ V.hodgePiece 1 := V.hodgeSymmetry 0 x hx
      rw [hbot1, Submodule.mem_bot] at hx1
      have h := congrArg (complexificationConj V.carrier) hx1
      rwa [complexificationConj_involutive, map_zero] at h
    rw [hbot1, hbot0, bot_sup_eq] at hsup
    have he10 : e1 = 0 := by
      have : e1 ∈ (⊥ : Submodule ℂ _) := hsup.symm ▸ Submodule.mem_top
      exact (Submodule.mem_bot ℂ).mp this
    have h01 := hlin 0 1 (by rw [zero_smul, zero_add, one_smul]; exact he10)
    exact one_ne_zero h01.2
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  rcases hcoord v₁ with ⟨α, β, rfl⟩
  have hα_ne : α ≠ 0 := by
    intro hα0
    subst hα0
    rw [zero_smul, zero_add] at hv₁_mem hv₁_ne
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
      have h := V.hodgeSymmetry 1 w₁ hw₁_mem
      rwa [hconj_w, ← heq] at h
    have hw₁_zero : w₁ = 0 := Submodule.disjoint_def.mp hdisj w₁ hw₁_mem hw₁_0
    have h10 := hlin 1 τ (by rw [one_smul]; exact hw₁_zero)
    exact one_ne_zero h10.1
  have hspan1 : V.hodgePiece 1 = Submodule.span ℂ {w₁} := by
    apply le_antisymm
    · intro u hu
      rcases hcoord u with ⟨γ, δ, rfl⟩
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
      have hδ_eq : δ = γ * τ := sub_eq_zero.mp hδ
      rw [Submodule.mem_span_singleton]
      refine ⟨γ, ?_⟩
      dsimp only [w₁]; rw [smul_add, smul_smul, ← hδ_eq]
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem)
  have hspan0 : V.hodgePiece 0 = Submodule.span ℂ {e0 + (starRingEnd ℂ τ) • e1} := by
    apply le_antisymm
    · intro u hu
      have hu1 : complexificationConj V.carrier u ∈ V.hodgePiece 1 := V.hodgeSymmetry 0 u hu
      rw [hspan1, Submodule.mem_span_singleton] at hu1
      rcases hu1 with ⟨c, hc⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨starRingEnd ℂ c, ?_⟩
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
      rw [hsm w₁, hconj_w] at h1
      exact h1
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have h := V.hodgeSymmetry 1 w₁ hw₁_mem
      rwa [hconj_w] at h
  exact ⟨τ, hτ_ne, hspan1, hspan0⟩

/-- Helper: Multilinear polynomial for 4-fold tensor coefficients `c : (Fin 4 → Fin 2) → ℚ`:
`F_c(X₀, X₁, X₂, X₃) = ∑_i c(i) ∏_k (if i k = 0 then X k else 1)`. -/
private def evalPoly4 (c : (Fin 4 → Fin 2) → ℚ) (X : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4 → Fin 2, (c i : ℂ) * ∏ k : Fin 4, if i k = 0 then X k else 1

/-- Helper: For the coefficients `c` of a class `x ∈ tensorFourHodgeClasses V` in the basis `B`,
`F_c(-τ, -τ, -τ, -τ) = 0` and for every `m : Fin 4`, `F_c(update (-τ) m (-τ̄)) = 0`. -/
private lemma tensorFourHodge_evalPoly4_eq_zero (V : PureHodgeStructure.{u} 1)
    (B : Module.Basis (Fin 2) ℚ V.carrier) (τ : ℂ)
    (h1 : V.hodgePiece 1 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)})
    (c : (Fin 4 → Fin 2) → ℚ)
    (hx : (∑ i : Fin 4 → Fin 2, c i •
        ((B (i 0) ⊗ₜ[ℚ] B (i 1)) ⊗ₜ[ℚ] (B (i 2) ⊗ₜ[ℚ] B (i 3)))) ∈
      tensorFourHodgeClasses V) :
    evalPoly4 c (fun _ ↦ -τ) = 0 ∧
    ∀ m : Fin 4, evalPoly4 c (Function.update (fun _ ↦ -τ) m (-(starRingEnd ℂ τ))) = 0 := by
  let φ : ℂ → Complexification V.carrier →ₗ[ℂ] ℂ := fun z ↦
    let f : Complexification V.carrier →ₗ[ℚ] ℂ :=
      TensorProduct.lift
        ({ toFun := fun c₀ ↦
             { toFun := fun v ↦ c₀ * ((B.repr v 0 : ℂ) * z + (B.repr v 1 : ℂ))
               map_add' := fun u₁ u₂ ↦ by
                 simp only [map_add, Finsupp.add_apply, Rat.cast_add]; ring
               map_smul' := fun q u ↦ by
                 simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul,
                   RingHom.id_apply, Rat.smul_def]; ring }
           map_add' := fun c₁ c₂ ↦ by
             apply LinearMap.ext; intro v; change (c₁ + c₂) * _ = c₁ * _ + c₂ * _; ring
           map_smul' := fun q c₀ ↦ by
             apply LinearMap.ext; intro v
             change (q • c₀) * _ = q • (c₀ * _); rw [Rat.smul_def, Rat.smul_def]; ring } :
          ℂ →ₗ[ℚ] V.carrier →ₗ[ℚ] ℂ)
    { toFun := f
      map_add' := map_add f
      map_smul' := fun s x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
        | tmul c₀ v =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (s * c₀) * ((B.repr v 0 : ℂ) * z + (B.repr v 1 : ℂ)) =
            s * (c₀ * ((B.repr v 0 : ℂ) * z + (B.repr v 1 : ℂ)))
          ring }
  have hφ_tmul : ∀ (z c₀ : ℂ) (v : V.carrier),
      φ z (c₀ ⊗ₜ[ℚ] v) = c₀ * ((B.repr v 0 : ℂ) * z + (B.repr v 1 : ℂ)) := fun _ _ _ ↦ rfl
  have hφ_B : ∀ (z : ℂ) (j : Fin 2),
      φ z (complexificationMap V.carrier (B j)) = if j = 0 then z else 1 := by
    intro z j
    rw [complexificationMap_apply, hφ_tmul, one_mul]
    fin_cases j <;> simp
  have hφ_kill : ∀ y ∈ V.hodgePiece 1, φ (-τ) y = 0 := by
    intro y hy
    rw [h1, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨s, rfl⟩
    rw [map_smul, map_add, map_smul, hφ_B (-τ) 0, hφ_B (-τ) 1]
    simp
  let ψ2 : ℂ → ℂ → Complexification (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℂ] ℂ := fun z₀ z₁ ↦
    let f : Complexification (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ] ℂ :=
      TensorProduct.lift
        ({ toFun := fun c₀ ↦
             TensorProduct.lift
               ({ toFun := fun v₀ ↦
                    { toFun := fun v₁ ↦ c₀ * (φ z₀ (complexificationMap _ v₀) *
                        φ z₁ (complexificationMap _ v₁))
                      map_add' := fun a b ↦ by rw [map_add, map_add]; ring
                      map_smul' := fun q a ↦ by
                        rw [map_smul, LinearMap.map_smul_of_tower, RingHom.id_apply,
                          Rat.smul_def, Rat.smul_def]; ring }
                  map_add' := fun a b ↦ by
                    apply LinearMap.ext; intro v₁; change c₀ * _ = c₀ * _ + c₀ * _
                    rw [map_add, map_add]; ring
                  map_smul' := fun q a ↦ by
                    apply LinearMap.ext; intro v₁
                    change c₀ * _ = q • (c₀ * _)
                    rw [map_smul, LinearMap.map_smul_of_tower, Rat.smul_def, Rat.smul_def]; ring } :
                 V.carrier →ₗ[ℚ] V.carrier →ₗ[ℚ] ℂ)
           map_add' := fun c₁ c₂ ↦ by
             apply TensorProduct.ext'; intro v₀ v₁
             change (c₁ + c₂) * _ = c₁ * _ + c₂ * _; ring
           map_smul' := fun q c₀ ↦ by
             apply TensorProduct.ext'; intro v₀ v₁
             change (q • c₀) * _ = q • (c₀ * _); rw [Rat.smul_def, Rat.smul_def]; ring } :
          ℂ →ₗ[ℚ] (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ] ℂ)
    { toFun := f
      map_add' := map_add f
      map_smul' := fun s x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
        | tmul c₀ u =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, smul_add, h₁, h₂]
          | tmul v₀ v₁ =>
            change (s * c₀) * _ = s * (c₀ * _); ring }
  have hψ2_ext : ∀ (z₀ z₁ : ℂ) (x₀ x₁ : Complexification V.carrier),
      ψ2 z₀ z₁ (e4ExtTensor x₀ x₁) = φ z₀ x₀ * φ z₁ x₁ := by
    intro z₀ z₁ x₀ x₁
    induction x₀ using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
    | tmul c₀ v₀ =>
      induction x₁ using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul c₁ v₁ =>
        rw [e4ExtTensor_tmul]
        change (c₀ * c₁) * (φ z₀ (complexificationMap _ v₀) * φ z₁ (complexificationMap _ v₁)) =
          φ z₀ (c₀ ⊗ₜ[ℚ] v₀) * φ z₁ (c₁ ⊗ₜ[ℚ] v₁)
        have h0 : c₀ ⊗ₜ[ℚ] v₀ = c₀ • complexificationMap V.carrier v₀ := by
          change c₀ ⊗ₜ[ℚ] v₀ = c₀ • ((1 : ℂ) ⊗ₜ[ℚ] v₀)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h1' : c₁ ⊗ₜ[ℚ] v₁ = c₁ • complexificationMap V.carrier v₁ := by
          change c₁ ⊗ₜ[ℚ] v₁ = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] v₁)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h0, h1', map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  let ψ4 : (Fin 4 → ℂ) →
      Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) →ₗ[ℂ] ℂ :=
    fun X ↦
      let f : Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) →ₗ[ℚ]
          ℂ :=
        TensorProduct.lift
          ({ toFun := fun c₀ ↦
               TensorProduct.lift
                 ({ toFun := fun u₀ ↦
                      { toFun := fun u₁ ↦ c₀ * (ψ2 (X 0) (X 1) (complexificationMap _ u₀) *
                          ψ2 (X 2) (X 3) (complexificationMap _ u₁))
                        map_add' := fun a b ↦ by rw [map_add, map_add]; ring
                        map_smul' := fun q a ↦ by
                          rw [map_smul, LinearMap.map_smul_of_tower, RingHom.id_apply,
                            Rat.smul_def, Rat.smul_def]; ring }
                    map_add' := fun a b ↦ by
                      apply LinearMap.ext; intro u₁; change c₀ * _ = c₀ * _ + c₀ * _
                      rw [map_add, map_add]; ring
                    map_smul' := fun q a ↦ by
                      apply LinearMap.ext; intro u₁; change c₀ * _ = q • (c₀ * _)
                      rw [map_smul, LinearMap.map_smul_of_tower, Rat.smul_def, Rat.smul_def]
                      ring } :
                   (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ] (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ] ℂ)
             map_add' := fun c₁ c₂ ↦ by
               apply TensorProduct.ext'; intro u₀ u₁
               change (c₁ + c₂) * _ = c₁ * _ + c₂ * _; ring
             map_smul' := fun q c₀ ↦ by
               apply TensorProduct.ext'; intro u₀ u₁
               change (q • c₀) * _ = q • (c₀ * _); rw [Rat.smul_def, Rat.smul_def]; ring } :
            ℂ →ₗ[ℚ] ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) →ₗ[ℚ] ℂ)
      { toFun := f
        map_add' := map_add f
        map_smul' := fun s x ↦ by
          rw [RingHom.id_apply]
          induction x using TensorProduct.inductionOn with
          | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
          | tmul c₀ u =>
            rw [TensorProduct.smul_tmul', smul_eq_mul]
            induction u using TensorProduct.inductionOn with
            | add u₁ u₂ h₁ h₂ =>
              rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add,
                smul_add, h₁, h₂]
            | tmul a b =>
              change (s * c₀) * _ = s * (c₀ * _); ring }
  have hψ4_ext : ∀ (X : Fin 4 → ℂ) (x₀ x₁ x₂ x₃ : Complexification V.carrier),
      ψ4 X (e4ExtTensor (e4ExtTensor x₀ x₁) (e4ExtTensor x₂ x₃)) =
        φ (X 0) x₀ * φ (X 1) x₁ * φ (X 2) x₂ * φ (X 3) x₃ := by
    intro X x₀ x₁ x₂ x₃
    have hstep : ∀ (u v : Complexification (V.carrier ⊗[ℚ] V.carrier)),
        ψ4 X (e4ExtTensor u v) = ψ2 (X 0) (X 1) u * ψ2 (X 2) (X 3) v := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
      | tmul c₀ w₀ =>
        induction v using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add, mul_add, ha, hb]
        | tmul c₁ w₁ =>
          rw [e4ExtTensor_tmul]
          change (c₀ * c₁) * (ψ2 (X 0) (X 1) (complexificationMap _ w₀) *
              ψ2 (X 2) (X 3) (complexificationMap _ w₁)) =
            ψ2 (X 0) (X 1) (c₀ ⊗ₜ[ℚ] w₀) * ψ2 (X 2) (X 3) (c₁ ⊗ₜ[ℚ] w₁)
          have h0 : c₀ ⊗ₜ[ℚ] w₀ = c₀ • complexificationMap _ w₀ := by
            change c₀ ⊗ₜ[ℚ] w₀ = c₀ • ((1 : ℂ) ⊗ₜ[ℚ] w₀)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have h1' : c₁ ⊗ₜ[ℚ] w₁ = c₁ • complexificationMap _ w₁ := by
            change c₁ ⊗ₜ[ℚ] w₁ = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] w₁)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h0, h1', map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hstep, hψ2_ext, hψ2_ext]; ring
  have hψ4_eval : ∀ X : Fin 4 → ℂ,
      ψ4 X (complexificationMap _ (∑ i : Fin 4 → Fin 2, c i •
        ((B (i 0) ⊗ₜ[ℚ] B (i 1)) ⊗ₜ[ℚ] (B (i 2) ⊗ₜ[ℚ] B (i 3))))) = evalPoly4 c X := by
    intro X
    rw [map_sum, map_sum]
    dsimp only [evalPoly4]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.map_smul_of_tower, ← e4ExtTensor_complexificationMap,
      ← e4ExtTensor_complexificationMap, ← e4ExtTensor_complexificationMap, hψ4_ext,
      hφ_B, hφ_B, hφ_B, hφ_B, Fin.prod_univ_four, Rat.smul_def]
  have hkill_of : ∀ (X : Fin 4 → ℂ),
      (∀ (r : Fin 4 → ℤ), (∀ k, r k = 0 ∨ r k = 1) → r 0 + r 1 + r 2 + r 3 = 2 →
        ∃ k : Fin 4, r k = 1 ∧ X k = -τ) →
      evalPoly4 c X = 0 := by
    intro X hX
    rw [← hψ4_eval X]
    have hmem : complexificationMap _ (∑ i : Fin 4 → Fin 2, c i •
        ((B (i 0) ⊗ₜ[ℚ] B (i 1)) ⊗ₜ[ℚ] (B (i 2) ⊗ₜ[ℚ] B (i 3)))) ∈
        tensorFourHodgePiece22 V := hx
    refine Submodule.span_induction (p := fun z _ ↦ ψ4 X z = 0) ?_ (map_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun s _ _ h ↦ by rw [map_smul, h, smul_zero]) hmem
    rintro _ ⟨r, hr01, hrsum, x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
    rw [hψ4_ext]
    rcases hX r hr01 hrsum with ⟨k, hrk, hXk⟩
    match k, hrk, hXk with
    | 0, hrk, hXk => rw [hXk, hφ_kill x₀ (by rw [hrk] at hx₀; exact hx₀)]; ring
    | 1, hrk, hXk => rw [hXk, hφ_kill x₁ (by rw [hrk] at hx₁; exact hx₁)]; ring
    | 2, hrk, hXk => rw [hXk, hφ_kill x₂ (by rw [hrk] at hx₂; exact hx₂)]; ring
    | 3, hrk, hXk => rw [hXk, hφ_kill x₃ (by rw [hrk] at hx₃; exact hx₃)]; ring
  refine ⟨hkill_of (fun _ ↦ -τ) (fun r hr01 hrsum ↦ ?_), fun m ↦ hkill_of _ (fun r hr01 hrsum ↦ ?_)⟩
  · by_contra hno
    push Not at hno
    have h0 : ∀ k : Fin 4, r k = 0 := fun k ↦ (hr01 k).resolve_right (fun hk ↦ hno k hk rfl)
    rw [h0 0, h0 1, h0 2, h0 3] at hrsum; omega
  · by_contra hno
    push Not at hno
    have hne : ∀ k : Fin 4, k ≠ m → r k = 0 := fun k hkm ↦
      (hr01 k).resolve_right (fun hk ↦ hno k hk (by simp [Function.update, hkm]))
    have hm1 : r m ≤ 1 := by rcases hr01 m with h | h <;> omega
    match m, hne, hm1 with
    | 0, hne, hm1 =>
      rw [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)] at hrsum; omega
    | 1, hne, hm1 =>
      rw [hne 0 (by decide), hne 2 (by decide), hne 3 (by decide)] at hrsum; omega
    | 2, hne, hm1 =>
      rw [hne 0 (by decide), hne 1 (by decide), hne 3 (by decide)] at hrsum; omega
    | 3, hne, hm1 =>
      rw [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide)] at hrsum; omega

/-- Helper: Expansion of `e4ExtTensor (e0 + z₁ • e1) (e0 + z₂ • e1)`. -/
private lemma e4ExtTensor_lin_expand {V : Type*} [AddCommGroup V] [Module ℚ V]
    (e0 e1 : Complexification V) (z₁ z₂ : ℂ) :
    e4ExtTensor (e0 + z₁ • e1) (e0 + z₂ • e1) =
      e4ExtTensor e0 e0 + z₂ • e4ExtTensor e0 e1 +
        z₁ • e4ExtTensor e1 e0 + (z₁ * z₂) • e4ExtTensor e1 e1 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    mul_comm z₂ z₁]
  abel

/-- Helper: `η := B 0 ⊗ B 1 - B 1 ⊗ B 0` always lies in `tensorTwoHodgeClasses V`. -/
private lemma weightOne_dimTwo_eta_mem_tensorTwoHodge (V : PureHodgeStructure.{u} 1)
    (B : Module.Basis (Fin 2) ℚ V.carrier) (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : V.hodgePiece 1 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)})
    (h0 : V.hodgePiece 0 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) +
        (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)}) :
    B 0 ⊗ₜ[ℚ] B 1 - B 1 ⊗ₜ[ℚ] B 0 ∈ tensorTwoHodgeClasses V := by
  let e0 := complexificationMap V.carrier (B 0)
  let e1 := complexificationMap V.carrier (B 1)
  let w₁ := e0 + τ • e1
  let w₀ := e0 + (starRingEnd ℂ τ) • e1
  have hw₁ : w₁ ∈ V.hodgePiece 1 := by rw [h1]; exact Submodule.subset_span rfl
  have hw₀ : w₀ ∈ V.hodgePiece 0 := by rw [h0]; exact Submodule.subset_span rfl
  have h10 : e4ExtTensor w₁ w₀ ∈ tensorTwoHodgePiece11 V :=
    Submodule.subset_span (Or.inl ⟨w₁, hw₁, w₀, hw₀, rfl⟩)
  have h01 : e4ExtTensor w₀ w₁ ∈ tensorTwoHodgePiece11 V :=
    Submodule.subset_span (Or.inr ⟨w₀, hw₀, w₁, hw₁, rfl⟩)
  have hdiff : e4ExtTensor w₁ w₀ - e4ExtTensor w₀ w₁ =
      (starRingEnd ℂ τ - τ) • complexificationMap _ (B 0 ⊗ₜ[ℚ] B 1 - B 1 ⊗ₜ[ℚ] B 0) := by
    rw [e4ExtTensor_lin_expand, e4ExtTensor_lin_expand, mul_comm (starRingEnd ℂ τ) τ, map_sub,
      ← e4ExtTensor_complexificationMap, ← e4ExtTensor_complexificationMap]
    change _ = (starRingEnd ℂ τ - τ) • (e4ExtTensor e0 e1 - e4ExtTensor e1 e0)
    rw [smul_sub, sub_smul, sub_smul]; abel
  have hne : starRingEnd ℂ τ - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
  have hmem := Submodule.smul_mem (tensorTwoHodgePiece11 V) (starRingEnd ℂ τ - τ)⁻¹
    (Submodule.sub_mem _ h10 h01)
  rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem
  exact hmem

/-- Helper: In the CM case (`p a² + q a + r = 0`, `a = -τ`),
`tensorFourHodgeClasses V ≤ tensorFourPairing1234 V ⊔ tensorFourPairing1324 V`. -/
private lemma weightOne_dimTwo_tensorFour_hodge_CM (V : PureHodgeStructure.{u} 1)
    (B : Module.Basis (Fin 2) ℚ V.carrier) (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : V.hodgePiece 1 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)})
    (h0 : V.hodgePiece 0 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) +
        (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)})
    (p q r : ℚ) (hnz : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (hquad : (p : ℂ) * (-τ) ^ 2 + (q : ℂ) * (-τ) + (r : ℂ) = 0) :
    tensorFourHodgeClasses V ≤ tensorFourPairing1234 V ⊔ tensorFourPairing1324 V := by
  let a : ℂ := -τ
  let b : ℂ := -(starRingEnd ℂ τ)
  have hab : a ≠ b := fun h ↦ hτ (neg_inj.mp h)
  have hconj_rat : ∀ t : ℚ, starRingEnd ℂ (t : ℂ) = (t : ℂ) := fun t ↦ by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  have hp_ne : p ≠ 0 := by
    intro hp0; subst hp0
    simp only [Rat.cast_zero, zero_mul, zero_add] at hquad
    have hq0 : q = 0 := by
      by_contra hq
      have hconj := congrArg (starRingEnd ℂ) hquad
      rw [map_add, map_mul, hconj_rat q, hconj_rat r, map_neg, map_zero] at hconj
      have hdiff : (q : ℂ) * (a - b) = 0 := by
        have h1' : (q : ℂ) * a + (r : ℂ) = 0 := hquad
        have h2' : (q : ℂ) * b + (r : ℂ) = 0 := hconj
        linear_combination h1' - h2'
      rcases mul_eq_zero.mp hdiff with hqC | hab0
      · exact hq (Rat.cast_eq_zero.mp hqC)
      · exact hab (sub_eq_zero.mp hab0)
    subst hq0
    simp only [Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hquad
    rcases hnz with h | h | h <;> exact h (by first | rfl | exact hquad)
  let u : ℚ := q / p
  let v : ℚ := r / p
  have ha_quad : a ^ 2 + (u : ℂ) * a + (v : ℂ) = 0 := by
    have hpC : (p : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hp_ne
    have hmul : (p : ℂ) * (a ^ 2 + (u : ℂ) * a + (v : ℂ)) = 0 := by
      dsimp only [u, v]; push_cast
      have h1' : (p : ℂ) * ((q : ℂ) / (p : ℂ)) = (q : ℂ) := mul_div_cancel₀ _ hpC
      have h2' : (p : ℂ) * ((r : ℂ) / (p : ℂ)) = (r : ℂ) := mul_div_cancel₀ _ hpC
      linear_combination hquad + a * h1' + h2'
    exact (mul_eq_zero.mp hmul).resolve_left hpC
  have hb_quad : b ^ 2 + (u : ℂ) * b + (v : ℂ) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) ha_quad
    rw [map_add, map_add, map_pow, map_mul, hconj_rat u, hconj_rat v, map_zero] at hconj
    have hb_eq : starRingEnd ℂ a = b := by simp [a, b]
    rwa [hb_eq] at hconj
  have hsum_τ : τ + starRingEnd ℂ τ = (u : ℂ) := by
    have hdiff : (a - b) * (a + b + (u : ℂ)) = 0 := by linear_combination ha_quad - hb_quad
    have hab0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab)
    dsimp only [a, b] at hab0
    linear_combination -hab0
  have hprod_τ : τ * starRingEnd ℂ τ = (v : ℂ) := by
    have h1' : a + b = -(u : ℂ) := by dsimp only [a, b]; linear_combination -hsum_τ
    dsimp only [a, b] at h1' ha_quad ⊢
    linear_combination -ha_quad - τ * h1'
  let e0 := complexificationMap V.carrier (B 0)
  let e1 := complexificationMap V.carrier (B 1)
  let w₁ := e0 + τ • e1
  let w₀ := e0 + (starRingEnd ℂ τ) • e1
  have hw₁ : w₁ ∈ V.hodgePiece 1 := by rw [h1]; exact Submodule.subset_span rfl
  have hw₀ : w₀ ∈ V.hodgePiece 0 := by rw [h0]; exact Submodule.subset_span rfl
  let η : V.carrier ⊗[ℚ] V.carrier := B 0 ⊗ₜ[ℚ] B 1 - B 1 ⊗ₜ[ℚ] B 0
  let ω : V.carrier ⊗[ℚ] V.carrier :=
    (2 : ℚ) • (B 0 ⊗ₜ[ℚ] B 0) + u • (B 0 ⊗ₜ[ℚ] B 1 + B 1 ⊗ₜ[ℚ] B 0) +
      (2 * v) • (B 1 ⊗ₜ[ℚ] B 1)
  have hη_mem : η ∈ tensorTwoHodgeClasses V :=
    weightOne_dimTwo_eta_mem_tensorTwoHodge V B τ hτ h1 h0
  have hqC : ∀ (t : ℚ) (z : Complexification (V.carrier ⊗[ℚ] V.carrier)),
      t • z = (t : ℂ) • z := fun t z ↦ by
    change t • z = (algebraMap ℚ ℂ t) • z
    rw [algebraMap_smul]
  have hω_eq : complexificationMap _ ω = e4ExtTensor w₁ w₀ + e4ExtTensor w₀ w₁ := by
    rw [e4ExtTensor_lin_expand, e4ExtTensor_lin_expand, mul_comm (starRingEnd ℂ τ) τ, hprod_τ]
    dsimp only [ω]
    simp only [map_add, map_smul, ← e4ExtTensor_complexificationMap]
    change (2 : ℚ) • e4ExtTensor e0 e0 + u • (e4ExtTensor e0 e1 + e4ExtTensor e1 e0) +
        (2 * v) • e4ExtTensor e1 e1 = _
    rw [hqC 2, hqC u, hqC (2 * v), smul_add, ← hsum_τ]
    push_cast
    rw [add_smul, add_smul, two_smul, mul_smul, two_smul]
    abel
  have hω_mem : ω ∈ tensorTwoHodgeClasses V := by
    change complexificationMap _ ω ∈ tensorTwoHodgePiece11 V
    rw [hω_eq]
    exact Submodule.add_mem _
      (Submodule.subset_span (Or.inl ⟨w₁, hw₁, w₀, hw₀, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨w₀, hw₀, w₁, hw₁, rfl⟩))
  have hdiff_η : e4ExtTensor w₁ w₀ - e4ExtTensor w₀ w₁ =
      (starRingEnd ℂ τ - τ) • complexificationMap _ η := by
    rw [e4ExtTensor_lin_expand, e4ExtTensor_lin_expand, mul_comm (starRingEnd ℂ τ) τ]
    dsimp only [η]
    rw [map_sub, ← e4ExtTensor_complexificationMap, ← e4ExtTensor_complexificationMap]
    change _ = (starRingEnd ℂ τ - τ) • (e4ExtTensor e0 e1 - e4ExtTensor e1 e0)
    rw [smul_sub, sub_smul, sub_smul]; abel
  have hw10_mem : e4ExtTensor w₁ w₀ ∈ complexifySubmodule (tensorTwoHodgeClasses V) := by
    have heq : e4ExtTensor w₁ w₀ = (2 : ℂ)⁻¹ •
        (complexificationMap _ ω + (starRingEnd ℂ τ - τ) • complexificationMap _ η) := by
      rw [hω_eq, ← hdiff_η]
      have h2 : e4ExtTensor w₁ w₀ + e4ExtTensor w₀ w₁ +
          (e4ExtTensor w₁ w₀ - e4ExtTensor w₀ w₁) = (2 : ℂ) • e4ExtTensor w₁ w₀ := by
        rw [two_smul]; abel
      rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (complexificationMap_mem_complexifySubmodule hω_mem)
      (Submodule.smul_mem _ _ (complexificationMap_mem_complexifySubmodule hη_mem)))
  have hw01_mem : e4ExtTensor w₀ w₁ ∈ complexifySubmodule (tensorTwoHodgeClasses V) := by
    have heq : e4ExtTensor w₀ w₁ = (2 : ℂ)⁻¹ •
        (complexificationMap _ ω - (starRingEnd ℂ τ - τ) • complexificationMap _ η) := by
      rw [hω_eq, ← hdiff_η]
      have h2 : e4ExtTensor w₁ w₀ + e4ExtTensor w₀ w₁ -
          (e4ExtTensor w₁ w₀ - e4ExtTensor w₀ w₁) = (2 : ℂ) • e4ExtTensor w₀ w₁ := by
        rw [two_smul]; abel
      rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (complexificationMap_mem_complexifySubmodule hω_mem)
      (Submodule.smul_mem _ _ (complexificationMap_mem_complexifySubmodule hη_mem)))
  have hpiece_le : tensorFourHodgePiece22 V ≤
      complexifySubmodule (tensorFourPairing1234 V ⊔ tensorFourPairing1324 V) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr01, hrsum, x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
    have hcoeff : ∀ (k : Fin 4) (x : Complexification V.carrier), x ∈ V.hodgePiece (r k) →
        ∃ c : ℂ, x = c • (if r k = 1 then w₁ else w₀) := fun k x hx ↦ by
      rcases hr01 k with h0' | h1'
      · rw [h0', h0, Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, by simp only [h0', show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]; rfl⟩
      · rw [h1', h1, Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, by simp only [h1', ↓reduceIte]; rfl⟩
    obtain ⟨c₀, rfl⟩ := hcoeff 0 x₀ hx₀
    obtain ⟨c₁, rfl⟩ := hcoeff 1 x₁ hx₁
    obtain ⟨c₂, rfl⟩ := hcoeff 2 x₂ hx₂
    obtain ⟨c₃, rfl⟩ := hcoeff 3 x₃ hx₃
    simp only [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)))
    have h1234_mem : ∀ u v : Complexification (V.carrier ⊗[ℚ] V.carrier),
        u ∈ complexifySubmodule (tensorTwoHodgeClasses V) →
        v ∈ complexifySubmodule (tensorTwoHodgeClasses V) →
        e4ExtTensor u v ∈
          complexifySubmodule (tensorFourPairing1234 V ⊔ tensorFourPairing1324 V) := fun u v hu hv ↦
      complexifySubmodule_mono le_sup_left (e4ExtTensor_mem_complexifySubmodule hu hv)
    have h1324_mem : ∀ a₀ a₁ a₂ a₃ : Complexification V.carrier,
        e4ExtTensor a₀ a₂ ∈ complexifySubmodule (tensorTwoHodgeClasses V) →
        e4ExtTensor a₁ a₃ ∈ complexifySubmodule (tensorTwoHodgeClasses V) →
        e4ExtTensor (e4ExtTensor a₀ a₁) (e4ExtTensor a₂ a₃) ∈
          complexifySubmodule (tensorFourPairing1234 V ⊔ tensorFourPairing1324 V) := by
      intro a₀ a₁ a₂ a₃ h02 h13
      have hswap : LinearMap.baseChange ℂ (tensorFourSwap23 V.carrier)
          (e4ExtTensor (e4ExtTensor a₀ a₂) (e4ExtTensor a₁ a₃)) =
          e4ExtTensor (e4ExtTensor a₀ a₁) (e4ExtTensor a₂ a₃) :=
        baseChange_tensorFourSwap23_e4ExtTensor a₀ a₂ a₁ a₃
      rw [← hswap]
      have hpre := e4ExtTensor_mem_complexifySubmodule h02 h13
      refine complexifySubmodule_mono le_sup_right ?_
      refine Submodule.span_induction (p := fun z _ ↦
          LinearMap.baseChange ℂ (tensorFourSwap23 V.carrier) z ∈
            complexifySubmodule (tensorFourPairing1324 V)) ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun s _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ s h) hpre
      rintro _ ⟨t, ht, rfl⟩
      change (1 : ℂ) ⊗ₜ[ℚ] (tensorFourSwap23 V.carrier t) ∈
        complexifySubmodule (tensorFourPairing1324 V)
      exact complexificationMap_mem_complexifySubmodule (Submodule.mem_map_of_mem ht)
    rcases hr01 0 with h0' | h0' <;> rcases hr01 1 with h1' | h1' <;>
      rcases hr01 2 with h2' | h2' <;> rcases hr01 3 with h3' | h3' <;>
      simp only [h0', h1', h2', h3', ↓reduceIte,
        show (0 : ℤ) ≠ 1 by decide] at hrsum ⊢ <;>
      try omega
    · exact h1324_mem _ _ _ _ hw01_mem hw01_mem
    · exact h1234_mem _ _ hw01_mem hw01_mem
    · exact h1234_mem _ _ hw01_mem hw10_mem
    · exact h1234_mem _ _ hw10_mem hw01_mem
    · exact h1234_mem _ _ hw10_mem hw10_mem
    · exact h1324_mem _ _ _ _ hw10_mem hw10_mem
  intro x hx
  exact mem_of_complexificationMap_mem_complexifySubmodule (hpiece_le hx)

/-- Helper: In characteristic 0, for `P ∈ ℚ[X]` with `P.natDegree = n ≥ 1`, the derivative has degree `n - 1`
and leading coefficient `n * P.leadingCoeff`. -/
private lemma ratPoly_deriv_natDegree_and_leadingCoeff (P : ℚ[X]) (hpos : 0 < P.natDegree) :
    (Polynomial.derivative P).natDegree = P.natDegree - 1 ∧
    (Polynomial.derivative P).leadingCoeff = (P.natDegree : ℚ) * P.leadingCoeff ∧
    Polynomial.derivative P ≠ 0 := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hpos; omega
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff_top : (Polynomial.derivative P).coeff (P.natDegree - 1) =
      (P.natDegree : ℚ) * P.leadingCoeff := by
    rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega]
    have hnat : ((P.natDegree - 1 : ℕ) : ℚ) + 1 = (P.natDegree : ℚ) := by
      exact_mod_cast (show P.natDegree - 1 + 1 = P.natDegree by omega)
    rw [Polynomial.leadingCoeff, mul_comm, hnat]
  have hcoeff_ne : (Polynomial.derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc_ne
  have hP'0 : Polynomial.derivative P ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hge : P.natDegree - 1 ≤ (Polynomial.derivative P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  have hle : (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 :=
    Polynomial.natDegree_derivative_le P
  have hdeg : (Polynomial.derivative P).natDegree = P.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_, hP'0⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

/-- Helper: In characteristic 0, when `deg P = 4` and `P' ∣ P`, there cannot exist an irrational
`a ∈ ℂ \ ℚ` satisfying `P'(a) = 0`. -/
private lemma poly_degFour_deriv_dvd_no_irrational_root (P : ℚ[X]) (hdeg : P.natDegree = 4)
    (hdvd : Polynomial.derivative P ∣ P) (a : ℂ) (ha_irr : ∀ r : ℚ, a ≠ (r : ℂ))
    (hPa' : Polynomial.aeval a (Polynomial.derivative P) = 0) : False := by
  rcases hdvd with ⟨L, hPL⟩
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  rcases ratPoly_deriv_natDegree_and_leadingCoeff P (by omega) with ⟨hP'_deg', hP'_lc, hP'0⟩
  have hP'_deg : (Polynomial.derivative P).natDegree = 3 := by omega
  have hL0 : L ≠ 0 := by intro h; rw [h, mul_zero] at hPL; exact hP0 hPL
  have hL_deg : L.natDegree = 1 := by
    have h := Polynomial.natDegree_mul hP'0 hL0
    rw [← hPL, hdeg, hP'_deg] at h; omega
  have hL_eq : L = Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hL_lc : L.coeff 1 = (1 : ℚ) / 4 := by
    have hlc := congrArg Polynomial.leadingCoeff hPL
    rw [Polynomial.leadingCoeff_mul, hP'_lc, hdeg] at hlc
    have hL1 : L.leadingCoeff = L.coeff 1 := by rw [Polynomial.leadingCoeff, hL_deg]
    rw [hL1] at hlc
    have hP4 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hmul : P.leadingCoeff * ((4 : ℚ) * L.coeff 1 - 1) = 0 := by
      have h4 : ((4 : ℕ) : ℚ) = 4 := by norm_num
      rw [h4] at hlc
      linear_combination hlc.symm
    have h0 := (mul_eq_zero.mp hmul).resolve_left hP4
    linarith
  let r : ℚ := -(4 * L.coeff 0)
  have h4P : Polynomial.C (4 : ℚ) * P =
      (Polynomial.X - Polynomial.C r) * Polynomial.derivative P := by
    have h4L : Polynomial.C (4 : ℚ) * L = Polynomial.X - Polynomial.C r := by
      rw [hL_eq, hL_lc, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
      have h1 : (4 : ℚ) * ((1 : ℚ) / 4) = 1 := by norm_num
      have h2 : (4 : ℚ) * L.coeff 0 = -r := by dsimp only [r]; ring
      rw [h1, map_one, one_mul, h2, map_neg, sub_eq_add_neg]
    calc Polynomial.C (4 : ℚ) * P
        = Polynomial.C (4 : ℚ) * (Polynomial.derivative P * L) := by conv_lhs => rw [hPL]
      _ = (Polynomial.C (4 : ℚ) * L) * Polynomial.derivative P := by ring
      _ = (Polynomial.X - Polynomial.C r) * Polynomial.derivative P := by rw [h4L]
  have hstep : ∀ (n : ℕ) (f : ℚ[X]),
      Polynomial.C ((n + 1 : ℕ) : ℚ) * f =
        (Polynomial.X - Polynomial.C r) * Polynomial.derivative f →
      Polynomial.C (n : ℚ) * Polynomial.derivative f =
        (Polynomial.X - Polynomial.C r) * Polynomial.derivative (Polynomial.derivative f) := by
    intro n f hf
    have hd := congrArg Polynomial.derivative hf
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hC : Polynomial.C ((n + 1 : ℕ) : ℚ) = Polynomial.C (n : ℚ) + 1 := by
      push_cast; rw [map_add, map_one]
    rw [hC, add_mul, one_mul] at hd
    have hcancel : Polynomial.C (n : ℚ) * Polynomial.derivative f + Polynomial.derivative f =
        (Polynomial.X - Polynomial.C r) * Polynomial.derivative (Polynomial.derivative f) +
          Polynomial.derivative f := by linear_combination hd
    exact add_right_cancel hcancel
  have h3P' := hstep 3 P (by simpa using h4P)
  have h2P'' := hstep 2 (Polynomial.derivative P) h3P'
  have h1P''' := hstep 1 (Polynomial.derivative (Polynomial.derivative P)) h2P''
  have hP4_eq : Polynomial.derivative^[4] P = Polynomial.C (24 * P.coeff 4) := by
    ext k
    have hiter : ∀ (m : ℕ) (f : ℚ[X]) (j : ℕ),
        (Polynomial.derivative^[m] f).coeff j =
          ((j + m).descFactorial m : ℚ) * f.coeff (j + m) := by
      intro m
      induction m with
      | zero => intro f j; simp
      | succ m ih =>
        intro f j
        rw [Function.iterate_succ', Function.comp_apply, Polynomial.coeff_derivative, ih]
        rw [show j + 1 + m = j + (m + 1) by omega, Nat.descFactorial_succ,
          show j + (m + 1) - m = j + 1 by omega]
        push_cast; ring
    rw [hiter 4 P k, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, zero_add]; norm_num
    · simp only [hk, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hne_ar : a - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (ha_irr r)
  have hP4_a : Polynomial.aeval a (Polynomial.derivative^[4] P) ≠ 0 := by
    rw [hP4_eq, Polynomial.aeval_C]
    have hP4 : P.coeff 4 ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hmul : (24 * P.coeff 4 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hP4
    intro h
    exact hmul ((algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm))
  have hP''_a : Polynomial.aeval a (Polynomial.derivative (Polynomial.derivative P)) = 0 := by
    have hev := congrArg (Polynomial.aeval a) h3P'
    simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, hPa', mul_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hne_ar
  have hP'''_a : Polynomial.aeval a
      (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))) = 0 := by
    have hev := congrArg (Polynomial.aeval a) h2P''
    simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, hP''_a, mul_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hne_ar
  have hP4_a0 : Polynomial.aeval a (Polynomial.derivative^[4] P) = 0 := by
    have hev := congrArg (Polynomial.aeval a) h1P'''
    simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, hP'''_a, mul_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hne_ar
  exact hP4_a hP4_a0

/-- Helper: In the non-CM case (`∀ p q r : ℚ, p a² + q a + r = 0 → p = q = r = 0`, `a = -τ`),
`tensorFourHodgeClasses V ≤ tensorFourPairing1234 V ⊔ tensorFourPairing1324 V`. -/
private lemma weightOne_dimTwo_tensorFour_hodge_nonCM (V : PureHodgeStructure.{u} 1)
    (B : Module.Basis (Fin 2) ℚ V.carrier) (τ : ℂ) (hτ : τ ≠ starRingEnd ℂ τ)
    (h1 : V.hodgePiece 1 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)})
    (h0 : V.hodgePiece 0 = Submodule.span ℂ
      {complexificationMap V.carrier (B 0) +
        (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)})
    (hNonCM : ∀ p q r : ℚ, (p : ℂ) * (-τ) ^ 2 + (q : ℂ) * (-τ) + (r : ℂ) = 0 →
      p = 0 ∧ q = 0 ∧ r = 0) :
    tensorFourHodgeClasses V ≤ tensorFourPairing1234 V ⊔ tensorFourPairing1324 V := by
  let a : ℂ := -τ
  let b : ℂ := -(starRingEnd ℂ τ)
  have hab : a ≠ b := fun h ↦ hτ (neg_inj.mp h)
  have ha_irr : ∀ r : ℚ, a ≠ (r : ℂ) := by
    intro r hr
    have hq : ((0 : ℚ) : ℂ) * (-τ) ^ 2 + ((1 : ℚ) : ℂ) * (-τ) + ((-r : ℚ) : ℂ) = 0 := by
      simp only [Rat.cast_zero, zero_mul, zero_add, Rat.cast_one, one_mul, Rat.cast_neg]
      change a + -(r : ℂ) = 0
      rw [hr, add_neg_cancel]
    exact one_ne_zero (hNonCM 0 1 (-r) hq).2.1
  have hdeg2_zero : ∀ Q : ℚ[X], Q.natDegree ≤ 2 → Polynomial.aeval a Q = 0 → Q = 0 := by
    intro Q hQd hQa
    have hQeq : Q = Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | _ | k'
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [hQeq] at hQa ⊢
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one] at hQa
    have hq0 : (Q.coeff 2 : ℂ) * a ^ 2 + (Q.coeff 1 : ℂ) * a + (Q.coeff 0 : ℂ) = 0 := by
      simpa [Rat.smul_def] using hQa
    rcases hNonCM (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) hq0 with ⟨hc2, hc1, hc0⟩
    rw [hc2, hc1, hc0]; simp
  intro x hx
  let B2 := B.tensorProduct B
  let B4 := B2.tensorProduct B2
  let idxEquiv : (Fin 4 → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
    { toFun := fun i ↦ ((i 0, i 1), (i 2, i 3))
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun i ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let c : (Fin 4 → Fin 2) → ℚ := fun i ↦ B4.repr x (idxEquiv i)
  have hx_eq : x = ∑ i : Fin 4 → Fin 2, c i •
      ((B (i 0) ⊗ₜ[ℚ] B (i 1)) ⊗ₜ[ℚ] (B (i 2) ⊗ₜ[ℚ] B (i 3))) := by
    have hsum := (B4.sum_repr x).symm
    rw [hsum]
    exact (Fintype.sum_equiv idxEquiv
      (fun i : Fin 4 → Fin 2 ↦
        c i • ((B (i 0) ⊗ₜ[ℚ] B (i 1)) ⊗ₜ[ℚ] (B (i 2) ⊗ₜ[ℚ] B (i 3))))
      (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ B4.repr x p • B4 p)
      fun i ↦ by
        dsimp only [c, B4, B2, idxEquiv]
        simp only [Equiv.coe_fn_mk, Module.Basis.tensorProduct_apply]).symm
  have heval := tensorFourHodge_evalPoly4_eq_zero V B τ h1 c (hx_eq ▸ hx)
  let wt (i : Fin 4 → Fin 2) : ℕ := (Finset.univ.filter fun k : Fin 4 ↦ i k = 0).card
  let P : ℚ[X] := ∑ i : Fin 4 → Fin 2, Polynomial.C (c i) * Polynomial.X ^ (wt i)
  let G (m : Fin 4) : ℚ[X] := ∑ i : Fin 4 → Fin 2,
    if i m = 0 then Polynomial.C (c i) * Polynomial.X ^ (wt i - 1) else 0
  have hwt_le : ∀ i : Fin 4 → Fin 2, wt i ≤ 4 := fun i ↦
    le_trans (Finset.card_filter_le _ _) (by decide)
  have hsum_deg_le : ∀ (s : Finset (Fin 4 → Fin 2)) (f : (Fin 4 → Fin 2) → ℚ[X]) (n : ℕ),
      (∀ i ∈ s, (f i).natDegree ≤ n) → (∑ i ∈ s, f i).natDegree ≤ n := by
    intro s f n
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, Polynomial.natDegree_zero]; exact Nat.zero_le n
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
  have hP_deg : P.natDegree ≤ 4 :=
    hsum_deg_le Finset.univ _ 4 fun i _ ↦
      le_trans (Polynomial.natDegree_C_mul_X_pow_le (c i) (wt i)) (hwt_le i)
  have hPa : Polynomial.aeval a P = 0 := by
    rw [← heval.1]
    dsimp only [P, evalPoly4]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    congr 1
    have hprod : (∏ k : Fin 4, if i k = 0 then a else 1) = a ^ wt i := by
      rw [← Finset.prod_filter (p := fun k : Fin 4 ↦ i k = 0), Finset.prod_const]
    rw [hprod]
  have hGma : ∀ m : Fin 4, Polynomial.aeval a (G m) = 0 := by
    intro m
    have hdiff : evalPoly4 c (Function.update (fun _ ↦ a) m b) - evalPoly4 c (fun _ ↦ a) =
        (b - a) * Polynomial.aeval a (G m) := by
      dsimp only [evalPoly4, G]
      rw [← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : ∀ z : ℂ, (∏ k : Fin 4,
            if i k = 0 then Function.update (fun _ ↦ a) m z k else 1) =
          (if i m = 0 then z else 1) *
            (∏ k ∈ Finset.univ.erase m, if i k = 0 then a else 1) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hsplit_a : (∏ k : Fin 4, if i k = 0 then a else 1) =
          (if i m = 0 then a else 1) *
            (∏ k ∈ Finset.univ.erase m, if i k = 0 then a else 1) := by
        simpa [Function.update] using hsplit a
      rw [hsplit b, hsplit_a]
      by_cases him : i m = 0
      · simp only [him, ↓reduceIte, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        have hcard : (Finset.univ.filter fun k : Fin 4 ↦ i k = 0).card - 1 =
            ((Finset.univ.erase m).filter fun k : Fin 4 ↦ i k = 0).card := by
          have hmem : m ∈ Finset.univ.filter (fun k : Fin 4 ↦ i k = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, him⟩
          have her : (Finset.univ.erase m).filter (fun k : Fin 4 ↦ i k = 0) =
              (Finset.univ.filter (fun k : Fin 4 ↦ i k = 0)).erase m := by
            ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            tauto
          rw [her, Finset.card_erase_of_mem hmem]
        have hprod_er : (∏ k ∈ Finset.univ.erase m, if i k = 0 then a else 1) = a ^ (wt i - 1) := by
          dsimp only [wt]; rw [hcard, ← Finset.prod_filter, Finset.prod_const]
        rw [hprod_er]
        simp only [eq_ratCast]
        ring
      · simp only [him, ↓reduceIte, map_zero, mul_zero, sub_self]
    rw [heval.2 m, heval.1, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (sub_ne_zero.mpr hab.symm)
  have hsumG : ∑ m : Fin 4, G m = Polynomial.derivative P := by
    dsimp only [G, P]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, ← map_natCast Polynomial.C, ← map_mul, mul_comm ((wt i : ℕ) : ℚ)]
  have hPa' : Polynomial.aeval a (Polynomial.derivative P) = 0 := by
    rw [← hsumG, map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ hGma m
  have hP_zero : P = 0 := by
    by_contra hPne
    let Q := EuclideanDomain.gcd P (Polynomial.derivative P)
    have hQa : Polynomial.aeval a Q = 0 := by
      dsimp only [Q]
      rw [EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul, hPa, hPa', zero_mul,
        zero_mul, add_zero]
    have hQdvdP : Q ∣ P := EuclideanDomain.gcd_dvd_left P (Polynomial.derivative P)
    have hQdvdP' : Q ∣ Polynomial.derivative P :=
      EuclideanDomain.gcd_dvd_right P (Polynomial.derivative P)
    have hQne : Q ≠ 0 := by
      intro hQ0; rw [hQ0, zero_dvd_iff] at hQdvdP; exact hPne hQdvdP
    have hQdeg_le : Q.natDegree ≤ 3 := by
      have hP'deg : (Polynomial.derivative P).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_derivative_le P) (by omega)
      by_cases hP'0 : Polynomial.derivative P = 0
      · have hPdeg0 : P.natDegree = 0 := by
          by_contra hpos
          exact (ratPoly_deriv_natDegree_and_leadingCoeff P (Nat.pos_of_ne_zero hpos)).2.2 hP'0
        have hle := Polynomial.natDegree_le_of_dvd hQdvdP hPne
        omega
      · exact le_trans (Polynomial.natDegree_le_of_dvd hQdvdP' hP'0) hP'deg
    by_cases hQ3 : Q.natDegree = 3
    · have hP'0 : Polynomial.derivative P ≠ 0 := by
        intro h0
        have hPdeg0 : P.natDegree = 0 := by
          by_contra hpos
          exact (ratPoly_deriv_natDegree_and_leadingCoeff P (Nat.pos_of_ne_zero hpos)).2.2 h0
        have hle := Polynomial.natDegree_le_of_dvd hQdvdP hPne; omega
      have hP'deg_ge : 3 ≤ (Polynomial.derivative P).natDegree := by
        rw [← hQ3]; exact Polynomial.natDegree_le_of_dvd hQdvdP' hP'0
      have hP'deg_le := Polynomial.natDegree_derivative_le (p := P)
      have hPdeg4 : P.natDegree = 4 := by omega
      have hP'deg3 : (Polynomial.derivative P).natDegree = 3 := by
        have h := (ratPoly_deriv_natDegree_and_leadingCoeff P (by omega)).1; omega
      rcases hQdvdP' with ⟨R, hP'QR⟩
      have hR0 : R ≠ 0 := by intro h; rw [h, mul_zero] at hP'QR; exact hP'0 hP'QR
      have hRdeg0 : R.natDegree = 0 := by
        have h := Polynomial.natDegree_mul hQne hR0
        rw [← hP'QR, hP'deg3, hQ3] at h; omega
      let r₀ : ℚ := R.coeff 0
      have hReq : R = Polynomial.C r₀ := Polynomial.eq_C_of_natDegree_eq_zero hRdeg0
      have hR0_ne : r₀ ≠ 0 := by intro h; rw [h, map_zero] at hReq; exact hR0 hReq
      have hP'dvdQ : Polynomial.derivative P ∣ Q :=
        ⟨Polynomial.C r₀⁻¹, by
          rw [hP'QR, hReq, mul_assoc, ← map_mul, mul_inv_cancel₀ hR0_ne, map_one, mul_one]⟩
      exact poly_degFour_deriv_dvd_no_irrational_root P hPdeg4 (dvd_trans hP'dvdQ hQdvdP) a
        ha_irr hPa'
    · exact hQne (hdeg2_zero Q (by omega) hQa)
  have hP_coeff : ∀ k : ℕ, P.coeff k = 0 := fun k ↦ by rw [hP_zero, Polynomial.coeff_zero]
  have hc0000 : c (![0, 0, 0, 0]) = 0 := by
    have h4 : (Polynomial.lcoeff ℚ 4) P = 0 := hP_coeff 4
    dsimp only [P] at h4
    rw [map_sum, Finset.sum_eq_single (![0, 0, 0, 0] : Fin 4 → Fin 2)] at h4
    · have hwt0 : wt (![0, 0, 0, 0]) = 4 := by decide
      rw [Polynomial.lcoeff_apply, hwt0, Polynomial.coeff_C_mul_X_pow] at h4
      simpa only [↓reduceIte] using h4
    · intro i _ hi
      have hlt : wt i < 4 := by
        by_contra hge
        have h4' : wt i = 4 := by have := hwt_le i; omega
        have hall : ∀ k : Fin 4, i k = 0 := by
          have heq : Finset.univ.filter (fun k : Fin 4 ↦ i k = 0) = Finset.univ :=
            Finset.eq_univ_of_card _ h4'
          intro k
          have hk : k ∈ Finset.univ.filter (fun k : Fin 4 ↦ i k = 0) := by
            rw [heq]; exact Finset.mem_univ k
          exact (Finset.mem_filter.mp hk).2
        apply hi; funext k; fin_cases k <;> exact hall _
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      simp only [show (4 : ℕ) ≠ wt i by omega, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hGm_zero : ∀ m : Fin 4, G m = 0 := by
    intro m
    refine hdeg2_zero (G m) ?_ (hGma m)
    refine hsum_deg_le Finset.univ _ 2 fun i _ ↦ ?_
    by_cases him : i m = 0
    · simp only [him, ↓reduceIte]
      by_cases hi0 : i = ![0, 0, 0, 0]
      · subst hi0; rw [hc0000, map_zero, zero_mul, Polynomial.natDegree_zero]; omega
      · have hlt : wt i < 4 := by
          by_contra hge
          have h4' : wt i = 4 := by have := hwt_le i; omega
          have hall : ∀ k : Fin 4, i k = 0 := by
            have heq : Finset.univ.filter (fun k : Fin 4 ↦ i k = 0) = Finset.univ :=
              Finset.eq_univ_of_card _ h4'
            intro k
            have hk : k ∈ Finset.univ.filter (fun k : Fin 4 ↦ i k = 0) := by
              rw [heq]; exact Finset.mem_univ k
            exact (Finset.mem_filter.mp hk).2
          apply hi0; funext k; fin_cases k <;> exact hall _
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    · simp only [him, ↓reduceIte, Polynomial.natDegree_zero]; omega
  have hP_sum_eq : ∀ k : ℕ,
      (∑ i : Fin 4 → Fin 2, if wt i = k then c i else 0) = 0 := fun k ↦ by
    have hk : (Polynomial.lcoeff ℚ k) P = 0 := hP_coeff k
    dsimp only [P] at hk
    rw [map_sum] at hk
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, eq_comm] using hk
  have hG_sum_eq : ∀ (m : Fin 4) (k : ℕ),
      (∑ i : Fin 4 → Fin 2, if i m = 0 then (if wt i - 1 = k then c i else 0) else 0) = 0 := by
    intro m k
    have hk : (Polynomial.lcoeff ℚ k) (G m) = 0 := by
      rw [hGm_zero m, map_zero]
    dsimp only [G] at hk
    rw [map_sum] at hk
    refine Eq.trans ?_ hk
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases him : i m = 0
    · simp only [him, ↓reduceIte, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, eq_comm]
    · simp only [him, ↓reduceIte, map_zero]
  -- Evaluate the finite sums on `Fin 4 → Fin 2` (16 elements) explicitly:
  have hsum16 : ∀ (f : (Fin 4 → Fin 2) → ℚ),
      ∑ i : Fin 4 → Fin 2, f i =
        f ![0,0,0,0] + f ![0,0,0,1] + f ![0,0,1,0] + f ![0,0,1,1] +
        f ![0,1,0,0] + f ![0,1,0,1] + f ![0,1,1,0] + f ![0,1,1,1] +
        f ![1,0,0,0] + f ![1,0,0,1] + f ![1,0,1,0] + f ![1,0,1,1] +
        f ![1,1,0,0] + f ![1,1,0,1] + f ![1,1,1,0] + f ![1,1,1,1] := by
    intro f
    rw [Fintype.sum_equiv idxEquiv f (fun p ↦ f (idxEquiv.symm p))
      (fun i ↦ by rw [Equiv.symm_apply_apply])]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, idxEquiv, Equiv.coe_fn_symm_mk]
    ring
  have hsum16V : ∀ (f : (Fin 4 → Fin 2) →
        (V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)),
      ∑ i : Fin 4 → Fin 2, f i =
        f ![0,0,0,0] + f ![0,0,0,1] + f ![0,0,1,0] + f ![0,0,1,1] +
        f ![0,1,0,0] + f ![0,1,0,1] + f ![0,1,1,0] + f ![0,1,1,1] +
        f ![1,0,0,0] + f ![1,0,0,1] + f ![1,0,1,0] + f ![1,0,1,1] +
        f ![1,1,0,0] + f ![1,1,0,1] + f ![1,1,1,0] + f ![1,1,1,1] := by
    intro f
    rw [Fintype.sum_equiv idxEquiv f (fun p ↦ f (idxEquiv.symm p))
      (fun i ↦ by rw [Equiv.symm_apply_apply])]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, idxEquiv, Equiv.coe_fn_symm_mk]
    abel
  have hP0 := hP_sum_eq 0; rw [hsum16] at hP0
  have hP3 := hP_sum_eq 3; rw [hsum16] at hP3
  have hG00 := hG_sum_eq 0 0; rw [hsum16] at hG00
  have hG10 := hG_sum_eq 1 0; rw [hsum16] at hG10
  have hG20 := hG_sum_eq 2 0; rw [hsum16] at hG20
  have hG30 := hG_sum_eq 3 0; rw [hsum16] at hG30
  have hG01 := hG_sum_eq 0 1; rw [hsum16] at hG01
  have hG11 := hG_sum_eq 1 1; rw [hsum16] at hG11
  have hG21 := hG_sum_eq 2 1; rw [hsum16] at hG21
  have hG31 := hG_sum_eq 3 1; rw [hsum16] at hG31
  have hG02 := hG_sum_eq 0 2; rw [hsum16] at hG02
  have hG12 := hG_sum_eq 1 2; rw [hsum16] at hG12
  have hG22 := hG_sum_eq 2 2; rw [hsum16] at hG22
  have hG32 := hG_sum_eq 3 2; rw [hsum16] at hG32
  simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show ∀ (a₀ a₁ a₂ a₃ : Fin 2),
      (Finset.univ.filter fun k : Fin 4 ↦ (![a₀, a₁, a₂, a₃] : Fin 4 → Fin 2) k = 0).card =
        (if a₀ = 0 then 1 else 0) + (if a₁ = 0 then 1 else 0) +
        (if a₂ = 0 then 1 else 0) + (if a₃ = 0 then 1 else 0) by decide]
    at hP0 hP3 hG00 hG10 hG20 hG30 hG01 hG11 hG21 hG31 hG02 hG12 hG22 hG32
  norm_num at hP0 hP3 hG00 hG10 hG20 hG30 hG01 hG11 hG21 hG31 hG02 hG12 hG22 hG32
  let η : V.carrier ⊗[ℚ] V.carrier := B 0 ⊗ₜ[ℚ] B 1 - B 1 ⊗ₜ[ℚ] B 0
  have hη_mem : η ∈ tensorTwoHodgeClasses V :=
    weightOne_dimTwo_eta_mem_tensorTwoHodge V B τ hτ h1 h0
  let α : ℚ := c ![0, 1, 0, 1]
  let β : ℚ := c ![0, 0, 1, 1]
  have hx_comb : x = α • (η ⊗ₜ[ℚ] η) + β • tensorFourSwap23 V.carrier (η ⊗ₜ[ℚ] η) := by
    rw [hx_eq, hsum16V]
    dsimp only [η, α, β]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, tensorFourSwap23_tmul, smul_sub]
    have h1111 : c ![1, 1, 1, 1] = 0 := by linarith
    have h0111 : c ![0, 1, 1, 1] = 0 := by linarith
    have h1011 : c ![1, 0, 1, 1] = 0 := by linarith
    have h1101 : c ![1, 1, 0, 1] = 0 := by linarith
    have h1110 : c ![1, 1, 1, 0] = 0 := by linarith
    have h1000 : c ![1, 0, 0, 0] = 0 := by linarith
    have h0100 : c ![0, 1, 0, 0] = 0 := by linarith
    have h0010 : c ![0, 0, 1, 0] = 0 := by linarith
    have h0001 : c ![0, 0, 0, 1] = 0 := by linarith
    have h1100 : c ![1, 1, 0, 0] = c ![0, 0, 1, 1] := by linarith
    have h1010 : c ![1, 0, 1, 0] = c ![0, 1, 0, 1] := by linarith
    have h0110 : c ![0, 1, 1, 0] = -(c ![0, 1, 0, 1] + c ![0, 0, 1, 1]) := by linarith
    have h1001 : c ![1, 0, 0, 1] = -(c ![0, 1, 0, 1] + c ![0, 0, 1, 1]) := by linarith
    rw [hc0000, h0001, h0010, h0100, h0111, h1000, h1011, h1101, h1110, h1111,
      h1100, h1010, h0110, h1001]
    simp only [zero_smul, add_zero, zero_add, neg_smul, add_smul]
    abel
  rw [hx_comb]
  have hηη : η ⊗ₜ[ℚ] η ∈ tensorFourPairing1234 V :=
    Submodule.subset_span ⟨η, hη_mem, η, hη_mem, rfl⟩
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ α hηη))
    (Submodule.mem_sup_right (Submodule.smul_mem _ β (Submodule.mem_map_of_mem hηη)))

/-- **4-FOLD HODGE CLASS THEOREM ON WEIGHT-1 `dim_ℚ V = 2` PURE HODGE STRUCTURES
(`weightOne_dimTwo_tensorFour_hodge_eq_pairings`)**:
For every effective weight-1, 2-dimensional pure `ℚ`-Hodge structure `V` (**CM OR NON-CM**):
$$\mathrm{Hdg}^2\bigl((V \otimes V) \otimes (V \otimes V)\bigr)
  = P_{12, 34}(V) \sqcup P_{13, 24}(V)!!$$ -/
theorem weightOne_dimTwo_tensorFour_hodge_eq_pairings (V : PureHodgeStructure.{u} 1)
    (hdim : Module.finrank ℚ V.carrier = 2)
    (heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥) :
    tensorFourHodgeClasses V = tensorFourPairing1234 V ⊔ tensorFourPairing1324 V := by
  apply le_antisymm
  · let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
    obtain ⟨τ, hτ, h1, h0⟩ := weightOne_dimTwo_exists_tau V heff B
    by_cases hCM : ∃ p q r : ℚ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
        (p : ℂ) * (-τ) ^ 2 + (q : ℂ) * (-τ) + (r : ℂ) = 0
    · rcases hCM with ⟨p, q, r, hnz, hquad⟩
      exact weightOne_dimTwo_tensorFour_hodge_CM V B τ hτ h1 h0 p q r hnz hquad
    · push Not at hCM
      refine weightOne_dimTwo_tensorFour_hodge_nonCM V B τ hτ h1 h0 (fun p q r hq ↦ ?_)
      by_contra hne
      have hnz : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 := by tauto
      exact hCM p q r hnz hq
  · have h1234_le : tensorFourPairing1234 V ≤ tensorFourHodgeClasses V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change complexificationMap _ (u ⊗ₜ[ℚ] v) ∈ tensorFourHodgePiece22 V
      rw [← e4ExtTensor_complexificationMap]
      have hu' : complexificationMap _ u ∈ tensorTwoHodgePiece11 V := hu
      have hv' : complexificationMap _ v ∈ tensorTwoHodgePiece11 V := hv
      refine Submodule.span_induction (p := fun a _ ↦
          e4ExtTensor a (complexificationMap _ v) ∈ tensorFourHodgePiece22 V)
        ?_ (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h) hu'
      intro a ha
      refine Submodule.span_induction (p := fun b _ ↦ e4ExtTensor a b ∈ tensorFourHodgePiece22 V)
        ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hv'
      intro b hb
      rcases ha with ⟨x₀, hx₀, x₁, hx₁, rfl⟩ | ⟨x₀, hx₀, x₁, hx₁, rfl⟩ <;>
        rcases hb with ⟨x₂, hx₂, x₃, hx₃, rfl⟩ | ⟨x₂, hx₂, x₃, hx₃, rfl⟩
      · exact Submodule.subset_span ⟨![1, 0, 1, 0], by intro k; fin_cases k <;> simp, by decide,
          x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
      · exact Submodule.subset_span ⟨![1, 0, 0, 1], by intro k; fin_cases k <;> simp, by decide,
          x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
      · exact Submodule.subset_span ⟨![0, 1, 1, 0], by intro k; fin_cases k <;> simp, by decide,
          x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
      · exact Submodule.subset_span ⟨![0, 1, 0, 1], by intro k; fin_cases k <;> simp, by decide,
          x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
    have h1324_le : tensorFourPairing1324 V ≤ tensorFourHodgeClasses V := by
      rintro _ ⟨t, ht, rfl⟩
      have ht_mem : complexificationMap _ t ∈ tensorFourHodgePiece22 V := h1234_le ht
      change complexificationMap _ (tensorFourSwap23 V.carrier t) ∈ tensorFourHodgePiece22 V
      have hbc : LinearMap.baseChange ℂ (tensorFourSwap23 V.carrier) (complexificationMap _ t) =
          complexificationMap _ (tensorFourSwap23 V.carrier t) := rfl
      rw [← hbc]
      refine Submodule.span_induction (p := fun z _ ↦
          LinearMap.baseChange ℂ (tensorFourSwap23 V.carrier) z ∈ tensorFourHodgePiece22 V)
        ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) ht_mem
      rintro _ ⟨r, hr01, hrsum, x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩
      rw [baseChange_tensorFourSwap23_e4ExtTensor (V := V.carrier)]
      refine Submodule.subset_span ⟨![r 0, r 2, r 1, r 3], ?_, ?_,
        x₀, hx₀, x₂, hx₂, x₁, hx₁, x₃, hx₃, rfl⟩
      · intro k; fin_cases k <;> [exact hr01 0; exact hr01 2; exact hr01 1; exact hr01 3]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    exact sup_le h1234_le h1324_le

end PureAlgebraWeightOneDimTwo

-- === SECTION 2: Coordinate Swap `swap23` on `(E × E) × (E × E)` ===

section EllipticFourfoldSwap

/-- Helper: In the canonical pure Hodge structure, `hodgePiece r = ⊥` for `r < 0` or `k < r`. -/
private lemma e4_hodgePiece_eq_bot_of_out {X : Scheme.{u}} {d k : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] {r : ℤ} (hr : r < 0 ∨ (k : ℤ) < r) :
    (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) k).hodgePiece r =
      ⊥ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) k
  have hneg : ∀ s : ℤ, s < 0 → V.hodgePiece s = ⊥ := fun s hs ↦ by
    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]
    rfl
  rcases hr with hlt | hgt
  · exact hneg r hlt
  · rw [Submodule.eq_bot_iff]
    intro z hz
    have hzc : complexificationConj V.carrier z ∈ V.hodgePiece ((k : ℤ) - r) :=
      V.hodgeSymmetry r z hz
    rw [hneg ((k : ℤ) - r) (by omega), Submodule.mem_bot] at hzc
    have h1 := congrArg (complexificationConj V.carrier) hzc
    rwa [complexificationConj_involutive, map_zero] at h1

/-- Helper: Cup product of exterior products
`(u₁ ⊠ v₁) ⌣ (u₂ ⊠ v₂) = (-1)^{b₁ a₂} (u₁ ⌣ u₂) ⊠ (v₁ ⌣ v₂)`. -/
private lemma e4_externalProd_cup_externalProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (a₁ b₁ a₂ b₂ : ℕ)
    (u₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₁)
    (v₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₁)
    (u₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a₂)
    (v₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) b₂) :
    cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂))
      (rationalSingularCupProduct
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
        (a₁ + b₁) (a₂ + b₂)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₁ b₁ u₁ v₁)
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) a₂ b₂ u₂ v₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (a₁ + a₂) (b₁ + b₂)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a₁ a₂ u₁ u₂)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) b₁ b₂ v₁ v₂) := by
  let toSpecXY := fiberProdToSpecC toSpecX toSpecY
  let cup := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXY))
  let p₁ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
  let p₂ := smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
  rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
    smoothProjective_externalProd_apply,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a₁ a₂ u₁ u₂,
    smoothProjective_pullback_cup (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b₁ b₂ v₁ v₂]
  let x₁ := p₁ a₁ u₁
  let y₁ := p₂ b₁ v₁
  let x₂ := p₁ a₂ u₂
  let y₂ := p₂ b₂ v₂
  have hA1 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    x₁ y₁ (cup a₂ b₂ x₂ y₂)
  have hA2 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) y₁ x₂ y₂
  have hC := smoothProjective_cup_comm (d := d₁ + d₂) (toSpecC := toSpecXY) (p := a₂) (q := b₁)
    x₂ y₁
  have hA3 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY) x₂ y₁ y₂
  have hA4 := smoothProjective_cup_assoc (d := d₁ + d₂) (toSpecC := toSpecXY)
    x₁ x₂ (cup b₁ b₂ y₁ y₂)
  have hmid : cohomCast (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂))
      (cup b₁ (a₂ + b₂) y₁ (cup a₂ b₂ x₂ y₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) • cup a₂ (b₁ + b₂) x₂ (cup b₁ b₂ y₁ y₂) := by
    have h1 := congrArg (cohomCast (by omega : b₁ + (a₂ + b₂) = (a₂ + b₁) + b₂)) hA2.symm
    have hstep1 : cohomCast (by omega : (b₁ + a₂) + b₂ = (a₂ + b₁) + b₂)
        (cup (b₁ + a₂) b₂ (cup b₁ a₂ y₁ x₂) y₂) =
        ((-1 : ℚ) ^ (b₁ * a₂)) • cup (a₂ + b₁) b₂ (cup a₂ b₁ x₂ y₁) y₂ := by
      have haux : ∀ {m : ℕ} (hm : b₁ + a₂ = m) (h1' : (b₁ + a₂) + b₂ = m + b₂)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + a₂)),
          cohomCast h1' (cup (b₁ + a₂) b₂ z y₂) = cup m b₂ (cohomCast hm z) y₂ := by
        rintro _ rfl _ z; rfl
      rw [haux (by omega : b₁ + a₂ = a₂ + b₁) _]
      dsimp only [cup]
      rw [hC, mul_comm a₂ b₁, map_smul, LinearMap.smul_apply]
    rw [cohomCast_comp] at h1
    have h2 := congrArg (cohomCast (by omega : (a₂ + b₁) + b₂ = a₂ + (b₁ + b₂)))
      (h1.trans hstep1)
    rw [cohomCast_comp, map_smul, hA3] at h2
    exact h2
  have hL : cohomCast (by omega : (a₁ + b₁) + (a₂ + b₂) = a₁ + (a₂ + (b₁ + b₂)))
      (cup (a₁ + b₁) (a₂ + b₂) (cup a₁ b₁ x₁ y₁) (cup a₂ b₂ x₂ y₂)) =
      ((-1 : ℚ) ^ (b₁ * a₂)) •
        cup a₁ (a₂ + (b₁ + b₂)) x₁ (cup a₂ (b₁ + b₂) x₂ (cup b₁ b₂ y₁ y₂)) := by
    have h1 := congrArg (cohomCast (by omega : a₁ + (b₁ + (a₂ + b₂)) = a₁ + (a₂ + (b₁ + b₂)))) hA1
    rw [cohomCast_comp] at h1
    refine h1.trans ?_
    have haux : ∀ {m : ℕ} (hm : b₁ + (a₂ + b₂) = m) (h1' : a₁ + (b₁ + (a₂ + b₂)) = a₁ + m)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXY)) (b₁ + (a₂ + b₂))),
        cohomCast h1' (cup a₁ (b₁ + (a₂ + b₂)) x₁ z) = cup a₁ m x₁ (cohomCast hm z) := by
      rintro _ rfl _ z; rfl
    rw [haux (by omega : b₁ + (a₂ + b₂) = a₂ + (b₁ + b₂)) _, hmid, map_smul]
  have hfin := congrArg (cohomCast (by omega : a₁ + (a₂ + (b₁ + b₂)) = (a₁ + a₂) + (b₁ + b₂))) hL
  rw [cohomCast_comp, map_smul] at hfin
  refine hfin.trans ?_
  congr 1
  have h4 := congrArg (cohomCast (by omega : a₁ + (a₂ + (b₁ + b₂)) = (a₁ + a₂) + (b₁ + b₂)))
    hA4.symm
  rw [cohomCast_comp] at h4
  exact h4

/-- **2ND–3RD COORDINATE SWAP IN THE 4-FOLD CURVE PRODUCT (`ellipticFourfoldSwap23`)**:
`Spec ℂ`-involution on `((x₁, x₂), (x₃, x₄)) ↦ ((x₁, x₃), (x₂, x₄))`. -/
def ellipticFourfoldSwap23 {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) ⟶
    fiberProdSpecComplex (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) :=
  let toSpecEE := fiberProdToSpecC toSpecE toSpecE
  let p₁ := fiberProdFst toSpecEE toSpecEE ≫ fiberProdFst toSpecE toSpecE
  let p₂ := fiberProdFst toSpecEE toSpecEE ≫ fiberProdSnd toSpecE toSpecE
  let p₃ := fiberProdSnd toSpecEE toSpecEE ≫ fiberProdFst toSpecE toSpecE
  let p₄ := fiberProdSnd toSpecEE toSpecEE ≫ fiberProdSnd toSpecE toSpecE
  let h1 : p₁ ≫ toSpecE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [p₁, toSpecEE]; rw [Category.assoc, fiberProdFst_comm]
  let h2 : p₂ ≫ toSpecE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [p₂, toSpecEE]; rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  let h3 : p₃ ≫ toSpecE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [p₃, toSpecEE]; rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  let h4 : p₄ ≫ toSpecE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [p₄, toSpecEE]; rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  let L := pullback.lift p₁ p₃ (h1.trans h3.symm)
  let R := pullback.lift p₂ p₄ (h2.trans h4.symm)
  have hL : L ≫ toSpecEE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [L, toSpecEE, fiberProdToSpecC]; rw [pullback.lift_fst_assoc]; exact h1
  have hR : R ≫ toSpecEE = fiberProdToSpecC toSpecEE toSpecEE := by
    dsimp only [R, toSpecEE, fiberProdToSpecC]; rw [pullback.lift_fst_assoc]; exact h2
  pullback.lift L R (hL.trans hR.symm)

lemma ellipticFourfoldSwap23_comm {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) :
    ellipticFourfoldSwap23 toSpecE ≫
        fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) =
      fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) := by
  dsimp only [ellipticFourfoldSwap23, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, fiberProdFst_comm]

lemma ellipticFourfoldSwap23_comp_self {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u}) :
    ellipticFourfoldSwap23 toSpecE ≫ ellipticFourfoldSwap23 toSpecE = 𝟙 _ := by
  dsimp only [ellipticFourfoldSwap23, fiberProdSpecComplex, fiberProdFst, fiberProdSnd]
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]

/-- Helper: Pullback of the 4-fold exterior product under `ellipticFourfoldSwap23`:
`swap23^*((x₀ ⊠ x₁) ⊠ (x₂ ⊠ x₃)) = (-1)^{k₁ k₂} ((x₀ ⊠ x₂) ⊠ (x₁ ⊠ x₃))`. -/
private lemma ellipticFourfoldSwap23_pullback_quadExt {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (k₀ k₁ k₂ k₃ : ℕ)
    (x₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₀)
    (x₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₁)
    (x₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₂)
    (x₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k₃) :
    cohomCast (by omega : (k₀ + k₁) + (k₂ + k₃) = (k₀ + k₂) + (k₁ + k₃))
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE)
        ((k₀ + k₁) + (k₂ + k₃))
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) (k₀ + k₁) (k₂ + k₃)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) k₀ k₁ x₀ x₁)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) k₂ k₃ x₂ x₃))) =
      ((-1 : ℚ) ^ (k₁ * k₂)) •
        smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) (k₀ + k₂) (k₁ + k₃)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) k₀ k₂ x₀ x₂)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) k₁ k₃ x₁ x₃) := by
  let toSpecEE := fiberProdToSpecC toSpecE toSpecE
  let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
  let sw := ellipticFourfoldSwap23 toSpecE
  have hsw := ellipticFourfoldSwap23_comm toSpecE
  let π₁ := fiberProdFst toSpecEE toSpecEE
  let π₂ := fiberProdSnd toSpecEE toSpecEE
  let q₁ := fiberProdFst toSpecE toSpecE
  let q₂ := fiberProdSnd toSpecE toSpecE
  let p₁ := π₁ ≫ q₁
  let p₂ := π₁ ≫ q₂
  let p₃ := π₂ ≫ q₁
  let p₄ := π₂ ≫ q₂
  have hp₁ : p₁ ≫ toSpecE = toSpecE4 := by
    dsimp only [p₁, π₁, q₁, toSpecEE, toSpecE4]
    rw [Category.assoc, fiberProdFst_comm]
  have hp₂ : p₂ ≫ toSpecE = toSpecE4 := by
    dsimp only [p₂, π₁, q₂, toSpecEE, toSpecE4]
    rw [Category.assoc, fiberProdSnd_comm, fiberProdFst_comm]
  have hp₃ : p₃ ≫ toSpecE = toSpecE4 := by
    dsimp only [p₃, π₂, q₁, toSpecEE, toSpecE4]
    rw [Category.assoc, fiberProdFst_comm, fiberProdSnd_comm]
  have hp₄ : p₄ ≫ toSpecE = toSpecE4 := by
    dsimp only [p₄, π₂, q₂, toSpecEE, toSpecE4]
    rw [Category.assoc, fiberProdSnd_comm, fiberProdSnd_comm]
  have hsw1 : sw ≫ p₁ = p₁ := by
    dsimp only [sw, ellipticFourfoldSwap23, p₁, π₁, q₁, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hsw2 : sw ≫ p₂ = p₃ := by
    dsimp only [sw, ellipticFourfoldSwap23, p₂, p₃, π₁, π₂, q₁, q₂, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hsw3 : sw ≫ p₃ = p₂ := by
    dsimp only [sw, ellipticFourfoldSwap23, p₂, p₃, π₁, π₂, q₁, q₂, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hsw4 : sw ≫ p₄ = p₄ := by
    dsimp only [sw, ellipticFourfoldSwap23, p₄, π₂, q₂, fiberProdFst, fiberProdSnd]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hquad_exp : ∀ (a₀ a₁ a₂ a₃ : ℕ)
      (u₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀)
      (u₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁)
      (u₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₂)
      (u₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₃),
      smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecEE) (toSpecY := toSpecEE) (a₀ + a₁) (a₂ + a₃)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) a₀ a₁ u₀ u₁)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) a₂ a₃ u₂ u₃) =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecE4)) (a₀ + a₁) (a₂ + a₃)
        (rationalSingularCupProduct _ a₀ a₁
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₁ hp₁ a₀ u₀)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₂ hp₂ a₁ u₁))
        (rationalSingularCupProduct _ a₂ a₃
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₃ hp₃ a₂ u₂)
          (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₄ hp₄ a₃ u₃)) := by
    intro a₀ a₁ a₂ a₃ u₀ u₁ u₂ u₃
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
      smoothProjective_externalProd_apply,
      smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2) π₁ (fiberProdFst_comm _ _) a₀ a₁,
      smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2) π₂ (fiberProdSnd_comm _ _) a₂ a₃,
      ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2) (d₃ := 1) π₁ _ q₁ _ hp₁,
      ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2) (d₃ := 1) π₁ _ q₂ _ hp₂,
      ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2) (d₃ := 1) π₂ _ q₁ _ hp₃,
      ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2) (d₃ := 1) π₂ _ q₂ _ hp₄]
  rw [hquad_exp k₀ k₁ k₂ k₃ x₀ x₁ x₂ x₃, hquad_exp k₀ k₂ k₁ k₃ x₀ x₂ x₁ x₃]
  rw [smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw hsw (k₀ + k₁) (k₂ + k₃),
    smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw hsw k₀ k₁,
    smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) sw hsw k₂ k₃,
    ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 1) sw hsw p₁ hp₁
      (by rw [Category.assoc, hp₁, hsw]),
    smoothProjective_pullback_congr hsw1 _ hp₁ k₀,
    ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 1) sw hsw p₂ hp₂
      (by rw [Category.assoc, hp₂, hsw]),
    smoothProjective_pullback_congr hsw2 _ hp₃ k₁,
    ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 1) sw hsw p₃ hp₃
      (by rw [Category.assoc, hp₃, hsw]),
    smoothProjective_pullback_congr hsw3 _ hp₂ k₂,
    ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 1) sw hsw p₄ hp₄
      (by rw [Category.assoc, hp₄, hsw]),
    smoothProjective_pullback_congr hsw4 _ hp₄ k₃]
  let y₀ := smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₁ hp₁ k₀ x₀
  let y₁ := smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₃ hp₃ k₁ x₁
  let y₂ := smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₂ hp₂ k₂ x₂
  let y₃ := smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 1) p₄ hp₄ k₃ x₃
  let cup := rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecE4))
  have hA1 := smoothProjective_cup_assoc (d := 2 + 2) (toSpecC := toSpecE4) y₀ y₁ (cup k₂ k₃ y₂ y₃)
  have hA2 := smoothProjective_cup_assoc (d := 2 + 2) (toSpecC := toSpecE4) y₁ y₂ y₃
  have hC := smoothProjective_cup_comm (d := 2 + 2) (toSpecC := toSpecE4) (p := k₂) (q := k₁) y₂ y₁
  have hA3 := smoothProjective_cup_assoc (d := 2 + 2) (toSpecC := toSpecE4) y₂ y₁ y₃
  have hA4 := smoothProjective_cup_assoc (d := 2 + 2) (toSpecC := toSpecE4) y₀ y₂ (cup k₁ k₃ y₁ y₃)
  have hmid : cohomCast (by omega : k₁ + (k₂ + k₃) = k₂ + (k₁ + k₃))
      (cup k₁ (k₂ + k₃) y₁ (cup k₂ k₃ y₂ y₃)) =
      ((-1 : ℚ) ^ (k₁ * k₂)) • cup k₂ (k₁ + k₃) y₂ (cup k₁ k₃ y₁ y₃) := by
    have hA2_inv : cup k₁ (k₂ + k₃) y₁ (cup k₂ k₃ y₂ y₃) =
        cohomCast (by omega : (k₁ + k₂) + k₃ = k₁ + (k₂ + k₃))
          (cup (k₁ + k₂) k₃ (cup k₁ k₂ y₁ y₂) y₃) := hA2.symm
    have h1 := congrArg (cohomCast (by omega : k₁ + (k₂ + k₃) = (k₂ + k₁) + k₃)) hA2_inv
    rw [cohomCast_comp] at h1
    have hstep1 : cohomCast (by omega : (k₁ + k₂) + k₃ = (k₂ + k₁) + k₃)
        (cup (k₁ + k₂) k₃ (cup k₁ k₂ y₁ y₂) y₃) =
        ((-1 : ℚ) ^ (k₁ * k₂)) • cup (k₂ + k₁) k₃ (cup k₂ k₁ y₂ y₁) y₃ := by
      have haux : ∀ {m : ℕ} (hm : k₁ + k₂ = m) (h1' : (k₁ + k₂) + k₃ = m + k₃)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE4)) (k₁ + k₂)),
          cohomCast h1' (cup (k₁ + k₂) k₃ z y₃) = cup m k₃ (cohomCast hm z) y₃ := by
        rintro _ rfl _ z; rfl
      rw [haux (by omega : k₁ + k₂ = k₂ + k₁) _]
      dsimp only [cup]
      rw [hC, mul_comm k₂ k₁, map_smul, LinearMap.smul_apply]
    have h2 := congrArg (cohomCast (by omega : (k₂ + k₁) + k₃ = k₂ + (k₁ + k₃)))
      (h1.trans hstep1)
    rw [cohomCast_comp, map_smul, hA3] at h2
    exact h2
  have hL : cohomCast (by omega : (k₀ + k₁) + (k₂ + k₃) = k₀ + (k₂ + (k₁ + k₃)))
      (cup (k₀ + k₁) (k₂ + k₃) (cup k₀ k₁ y₀ y₁) (cup k₂ k₃ y₂ y₃)) =
      ((-1 : ℚ) ^ (k₁ * k₂)) •
        cup k₀ (k₂ + (k₁ + k₃)) y₀ (cup k₂ (k₁ + k₃) y₂ (cup k₁ k₃ y₁ y₃)) := by
    have h1 := congrArg (cohomCast (by omega : k₀ + (k₁ + (k₂ + k₃)) = k₀ + (k₂ + (k₁ + k₃)))) hA1
    rw [cohomCast_comp] at h1
    refine h1.trans ?_
    have haux : ∀ {m : ℕ} (hm : k₁ + (k₂ + k₃) = m) (h1' : k₀ + (k₁ + (k₂ + k₃)) = k₀ + m)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE4)) (k₁ + (k₂ + k₃))),
        cohomCast h1' (cup k₀ (k₁ + (k₂ + k₃)) y₀ z) = cup k₀ m y₀ (cohomCast hm z) := by
      rintro _ rfl _ z; rfl
    rw [haux (by omega : k₁ + (k₂ + k₃) = k₂ + (k₁ + k₃)) _, hmid, map_smul]
  have hfin := congrArg (cohomCast (by omega : k₀ + (k₂ + (k₁ + k₃)) = (k₀ + k₂) + (k₁ + k₃))) hL
  rw [cohomCast_comp, map_smul] at hfin
  refine hfin.trans ?_
  congr 1
  have h4 := congrArg (cohomCast (by omega : k₀ + (k₂ + (k₁ + k₃)) = (k₀ + k₂) + (k₁ + k₃)))
    hA4.symm
  rw [cohomCast_comp] at h4
  exact h4

/-- Helper: The top-degree trace is preserved under `ellipticFourfoldSwap23`
(`traceTop (sw^* β) = traceTop β`). -/
private lemma ellipticFourfoldSwap23_traceTop_pullback {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (β : RationalSingularCohomology
      (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) 8) :
    smoothProjective_canonicalTraceTop (d := 2 + 2)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
          (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE))
          (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE))
          (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE) 8 β) =
      smoothProjective_canonicalTraceTop (d := 2 + 2)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) β := by
  let toSpecEE := fiberProdToSpecC toSpecE toSpecE
  let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
  let sw := ellipticFourfoldSwap23 toSpecE
  have hsw := ellipticFourfoldSwap23_comm toSpecE
  rw [kunneth_decomp_sum (d₁ := 2) (d₂ := 2) toSpecEE toSpecEE 8 β, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  generalize (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecEE) (toSpecY := toSpecEE) 8).symm β a = t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul u v =>
    by_cases ha4 : a.val = 4
    · have hu_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE a.val u
      have hv_sum := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE (8 - a.val) v
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap]
      rw [cohomCastEquiv_apply, hu_sum, hv_sum]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) a.val).symm u b = s₁
      generalize (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) (8 - a.val)).symm v c = s₂
      induction s₁ using TensorProduct.inductionOn with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, LinearMap.add_apply]; rw [hp₁, hp₂]
      | tmul x₀ x₁ =>
        induction s₂ using TensorProduct.inductionOn with
        | add q₁ q₂ hq₁ hq₂ => simp only [map_add]; rw [hq₁, hq₂]
        | tmul x₂ x₃ =>
          by_cases hb2 : b.val = 2
          · by_cases hc2 : c.val = 2
            · have hx_cast : ∀ {m₀ m₁ m₂ m₃ : ℕ}
                  (h0 : m₀ = 2) (h1 : m₁ = 2) (h2 : m₂ = 2) (h3 : m₃ = 2)
                  (hsum : (m₀ + m₁) + (m₂ + m₃) = 8)
                  (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₀)
                  (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₁)
                  (y₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₂)
                  (y₃ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) m₃),
                  smoothProjective_canonicalTraceTop (d := 2 + 2) (toSpecC := toSpecE4)
                      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
                        (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw 8
                        (cohomCast hsum (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                          (toSpecX := toSpecEE) (toSpecY := toSpecEE) (m₀ + m₁) (m₂ + m₃)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpecE) (toSpecY := toSpecE) m₀ m₁ y₀ y₁)
                          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                            (toSpecX := toSpecE) (toSpecY := toSpecE) m₂ m₃ y₂ y₃)))) =
                    smoothProjective_canonicalTraceTop (d := 2 + 2) (toSpecC := toSpecE4)
                      (cohomCast hsum (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                        (toSpecX := toSpecEE) (toSpecY := toSpecEE) (m₀ + m₁) (m₂ + m₃)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpecE) (toSpecY := toSpecE) m₀ m₁ y₀ y₁)
                        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                          (toSpecX := toSpecE) (toSpecY := toSpecE) m₂ m₃ y₂ y₃))) := by
                rintro _ _ _ _ rfl rfl rfl rfl _ y₀ y₁ y₂ y₃
                have hq := ellipticFourfoldSwap23_pullback_quadExt toSpecE 2 2 2 2 y₀ y₁ y₂ y₃
                have hsign : ((-1 : ℚ) ^ (2 * 2)) = 1 := by norm_num
                rw [hsign, one_smul] at hq
                have hcast_id : ∀ z : RationalSingularCohomology
                      (TopCat.of (ComplexPoints toSpecE4)) 8,
                    cohomCast (rfl : (2 + 2) + (2 + 2) = (2 + 2) + (2 + 2)) z = z := fun _ ↦ rfl
                rw [hcast_id] at hq
                have hcast8 : ∀ (h8 : (2 + 2) + (2 + 2) = 8)
                    (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE4))
                      ((2 + 2) + (2 + 2))),
                    cohomCast h8 z = z := fun _ _ ↦ rfl
                rw [hcast8]
                dsimp only [sw, hsw]
                rw [hq]
                have htr_prod2 : ∀ (w₁ w₂ : RationalSingularCohomology
                      (TopCat.of (ComplexPoints toSpecEE)) 4),
                    smoothProjective_canonicalTraceTop (d := 2 + 2) (toSpecC := toSpecE4)
                      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                        (toSpecX := toSpecEE) (toSpecY := toSpecEE) 4 4 w₁ w₂) =
                    smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecEE) w₁ *
                    smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecEE) w₂ :=
                  fun w₁ w₂ ↦ smoothProjective_traceTop_prod_cup (d₁ := 2) (d₂ := 2)
                    (toSpecX := toSpecEE) (toSpecY := toSpecEE) w₁ w₂
                have htr_prod1 : ∀ (u₁ u₂ : RationalSingularCohomology
                      (TopCat.of (ComplexPoints toSpecE)) 2),
                    smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecEE)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpecE) (toSpecY := toSpecE) 2 2 u₁ u₂) =
                    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) u₁ *
                    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) u₂ := by
                  intro u₁ u₂
                  have h := smoothProjective_traceTop_prod_cup (d₁ := 1) (d₂ := 1)
                    (toSpecX := toSpecE) (toSpecY := toSpecE) u₁ u₂
                  exact h
                rw [htr_prod2, htr_prod2, htr_prod1, htr_prod1, htr_prod1, htr_prod1]
                ring
              have hinner :
                  cohomCast (by omega : a.val + (8 - a.val) = 8)
                    (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                      (toSpecX := toSpecEE) (toSpecY := toSpecEE) a.val (8 - a.val)
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE a.val b
                        (x₀ ⊗ₜ[ℚ] x₁))
                      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE (8 - a.val) c
                        (x₂ ⊗ₜ[ℚ] x₃))) =
                  cohomCast (by omega : (b.val + (a.val - b.val)) +
                      (c.val + (8 - a.val - c.val)) = 8)
                    (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                      (toSpecX := toSpecEE) (toSpecY := toSpecEE)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val))
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpecE) (toSpecY := toSpecE) b.val (a.val - b.val) x₀ x₁)
                      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                        (toSpecX := toSpecE) (toSpecY := toSpecE) c.val (8 - a.val - c.val)
                        x₂ x₃)) := by
                dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
                  LinearEquiv.coe_toLinearMap]
                rw [cohomCastEquiv_apply, cohomCastEquiv_apply]
                have haux : ∀ {s₁ s₂ : ℕ} (hs₁ : b.val + (a.val - b.val) = s₁)
                    (hs₂ : c.val + (8 - a.val - c.val) = s₂)
                    (h1 : s₁ + s₂ = 8)
                    (h2 : (b.val + (a.val - b.val)) + (c.val + (8 - a.val - c.val)) = 8)
                    (z₁ : RationalSingularCohomology _ (b.val + (a.val - b.val)))
                    (z₂ : RationalSingularCohomology _ (c.val + (8 - a.val - c.val))),
                    cohomCast h1 (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                      (toSpecX := toSpecEE) (toSpecY := toSpecEE) s₁ s₂
                      (cohomCast hs₁ z₁) (cohomCast hs₂ z₂)) =
                    cohomCast h2 (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                      (toSpecX := toSpecEE) (toSpecY := toSpecEE)
                      (b.val + (a.val - b.val)) (c.val + (8 - a.val - c.val)) z₁ z₂) := by
                  rintro _ _ rfl rfl _ _ z₁ z₂; rfl
                exact haux (by omega) (by omega) _ _ _ _
              rw [hinner]
              exact hx_cast hb2 (by omega) hc2 (by omega) _ x₀ x₁ x₂ x₃
            · rcases lt_or_gt_of_ne hc2 with hlt | hgt
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpecE) (m := 8 - a.val - c.val) (by omega)
                rw [hsub.elim x₃ 0, TensorProduct.tmul_zero, map_zero, map_zero, map_zero,
                  map_zero, map_zero]
              · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                  (toSpecC := toSpecE) (m := c.val) (by omega)
                rw [hsub.elim x₂ 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero,
                  map_zero, map_zero]
          · rcases lt_or_gt_of_ne hb2 with hlt | hgt
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpecE) (m := a.val - b.val) (by omega)
              rw [hsub.elim x₁ 0, TensorProduct.tmul_zero, map_zero, map_zero,
                LinearMap.zero_apply, map_zero, map_zero, map_zero]
            · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
                (toSpecC := toSpecE) (m := b.val) (by omega)
              rw [hsub.elim x₀ 0, TensorProduct.zero_tmul, map_zero, map_zero,
                LinearMap.zero_apply, map_zero, map_zero, map_zero]
    · rcases lt_or_gt_of_ne ha4 with hlt | hgt
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecEE) (m := 8 - a.val) (by omega)
        rw [hsub.elim v 0, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 2)
          (toSpecC := toSpecEE) (m := a.val) (by omega)
        rw [hsub.elim u 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- **DEGREE-1 PROPERTY OF THE COORDINATE SWAP (`ellipticFourfoldSwap23_gysinPushforward_unit`)**:
`(ellipticFourfoldSwap23 toSpecE)_*(1) = 1`! -/
theorem ellipticFourfoldSwap23_gysinPushforward_unit {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)] :
    smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2)
      (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE))
      (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE))
      (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE)
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))))) =
      rationalSingularCupUnit (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) := by
  let toSpecE4 := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
    (fiberProdToSpecC toSpecE toSpecE)
  let sw := ellipticFourfoldSwap23 toSpecE
  have hsw := ellipticFourfoldSwap23_comm toSpecE
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 + 2) (toSpecC := toSpecE4)
    (k := 0) (Nat.zero_le _)
  ext β
  rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 + 2) (d₂ := 2 + 2)
    (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw (Nat.zero_le _) (Nat.zero_le _) rfl]
  dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]
  rw [rationalSingularCupProduct_one_left, rationalSingularCupProduct_one_left]
  exact ellipticFourfoldSwap23_traceTop_pullback toSpecE β

/-- **COORDINATE SWAP PULLBACK = GYSIN PUSHFORWARD**
(`ellipticFourfoldSwap23_pullback_preserves_alg_and_coniveau`):
`swap23^* α = swap23_* α`, hence `swap23^*` preserves both `Alg²(E⁴)` and `N¹_sm H⁴(E⁴)`
subspaces! -/
theorem ellipticFourfoldSwap23_pullback_preserves_alg_and_coniveau {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) 4} :
    (α ∈ canonicalAlgebraicClasses (2 + 2)
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) 2 →
      smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE) 4 α ∈
        canonicalAlgebraicClasses (2 + 2)
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE)) 2) ∧
    (α ∈ smoothConiveauSubspace 1 (2 + 2) 2
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) →
      smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE) 4 α ∈
        smoothConiveauSubspace 1 (2 + 2) 2
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE))) := by
  let toSpecE4 := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
    (fiberProdToSpecC toSpecE toSpecE)
  let sw := ellipticFourfoldSwap23 toSpecE
  have hsw := ellipticFourfoldSwap23_comm toSpecE
  have hpb_eq_push : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
      (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw 4 α =
      smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw
        (by omega : 4 ≤ 2 * (2 + 2)) (by omega : 4 ≤ 2 * (2 + 2)) rfl α := by
    have hproj := smoothProjective_gysinPushforward_projection_evenLeft
      (d₁ := 2 + 2) (d₂ := 2 + 2) (m := 4) (k₁ := 0) (k₂ := 0)
      (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw
      ⟨0, rfl⟩ ⟨0, rfl⟩ (by omega : 4 + 0 ≤ 2 * (2 + 2)) (by omega : 4 + 0 ≤ 2 * (2 + 2)) rfl
      (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw 4 α)
      (rationalSingularCupUnit _)
    rw [rationalSingularCupProduct_one_right,
      ellipticFourfoldSwap23_gysinPushforward_unit toSpecE,
      rationalSingularCupProduct_one_right] at hproj
    have hinv : smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw 4
        (smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
          (toSpecX := toSpecE4) (toSpecY := toSpecE4) sw hsw 4 α) = α := by
      rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2 + 2)
        sw hsw sw hsw (by rw [Category.assoc, hsw, hsw]),
        smoothProjective_pullback_congr (ellipticFourfoldSwap23_comp_self toSpecE) _
          (Category.id_comp _) 4,
        smoothProjective_pullback_id]
    rw [hinv] at hproj
    exact hproj.symm
  rw [hpb_eq_push]
  refine ⟨fun hAlg ↦ ?_, fun hCon ↦ ?_⟩
  · exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
      (d_Y := 2 + 2) (d_X := 2 + 2) (q := 2) (toSpecY := toSpecE4) (toSpecX := toSpecE4)
      sw hsw le_rfl (by omega) hAlg
  · exact smoothConiveauSubspace_pushforward_le (c := 1) (d := 2 + 2) (p := 2) (by omega)
      sw hsw hCon

end EllipticFourfoldSwap

-- === SECTION 3: Unconditional Abelian 4-Fold `E⁴` Clay Hodge, `DefectAlgebra = 0` & Blowups ===

section EllipticFourthPowerClayHodge

/-- Helper: Transport of `hodgeClasses`, `canonicalAlgebraicClasses`, and `smoothConiveauSubspace`
across equal dimensions, codimensions, and `SmoothOfRelativeDimension` instances. -/
private lemma e4_cast_hdg_con_eq {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ p₁ p₂ : ℕ} (hd : d₁ = d₂) (hp : p₁ = p₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p₁)} :
    (α ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ d₁ toSpecX h1 _ p₁).hodgeClasses ↔
      cohomCast (by omega : 2 * p₁ = 2 * p₂) α ∈
        (@smoothProjective_canonicalPureHodgeStructureEven _ d₂ toSpecX h2 _ p₂).hodgeClasses) ∧
    (α ∈ @canonicalAlgebraicClasses _ d₁ toSpecX h1 _ p₁ ↔
      cohomCast (by omega : 2 * p₁ = 2 * p₂) α ∈
        @canonicalAlgebraicClasses _ d₂ toSpecX h2 _ p₂) ∧
    (α ∈ @smoothConiveauSubspace _ 1 d₁ p₁ toSpecX h1 _ ↔
      cohomCast (by omega : 2 * p₁ = 2 * p₂) α ∈
        @smoothConiveauSubspace _ 1 d₂ p₂ toSpecX h2 _) := by
  subst hd; subst hp
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Helper: Transport of `hodgePiece` across equal dimensions (`d₁ = d₂`). -/
private lemma e4_cast_hodgePiece {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX) (k : ℕ) (q : ℤ)
    {z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)} :
    z ∈ (@smoothProjective_canonicalPureHodgeStructure _ d₁ toSpecX h1 _ k).hodgePiece q ↔
      z ∈ (@smoothProjective_canonicalPureHodgeStructure _ d₂ toSpecX h2 _ k).hodgePiece q := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  exact Iff.rfl

/-- Helper: Transport of `SatisfiesClayHodgeConjecture` across equal dimensions (`d₁ = d₂`). -/
private lemma e4_cast_clayHodge {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [IsProjectiveOverSpecC toSpecX] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : SmoothOfRelativeDimension d₁ toSpecX)
    (h2 : SmoothOfRelativeDimension d₂ toSpecX) :
    @SatisfiesClayHodgeConjecture _ d₁ toSpecX h1 _ ↔
      @SatisfiesClayHodgeConjecture _ d₂ toSpecX h2 _ := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  exact Iff.rfl

/-- Helper: For any smooth projective curve `E`, `H⁰(E) ⊠ H²(E)` and `H²(E) ⊠ H⁰(E)`
lie in both `Hdg¹(E × E)` and `N¹_sm H²(E × E)`. -/
private lemma curve_selfProd_H0_H2_and_H2_H0_mem {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [hsmEE : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (t₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 0 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 2)
    (t₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 2 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 0) :
    (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (0 : Fin 3) t₀ ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ∧
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (0 : Fin 3) t₀ ∈
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) ∧
    (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (2 : Fin 3) t₂ ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ∧
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (2 : Fin 3) t₂ ∈
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE)) := by
  have hConTop : smoothConiveauSubspace 1 1 1 toSpecE = ⊤ :=
    topCohom_eq_smoothConiveauOne_unconditional (d := 1) (by omega) toSpecE
  have hHC_E : SatisfiesClayHodgeConjecture 1 toSpecE :=
    clayHodgeConjecture_of_dim_le_three_unconditional 1 toSpecE (by omega)
  have hH0_top : (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
      (toSpecC := toSpecE) 0).hodgeClasses = ⊤ := by
    rw [eq_top_iff]; intro x _
    let H0 := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 0
    have htop : H0.hodgePiece 0 = ⊤ := by
      have h := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        H0.isInternal).2
      rw [eq_top_iff, ← h]
      refine iSup_le fun r ↦ ?_
      by_cases hr : r = 0
      · subst hr; exact le_rfl
      · rw [e4_hodgePiece_eq_bot_of_out (d := 1) (k := 0) toSpecE (by omega)]; exact bot_le
    change complexificationMap H0.carrier x ∈ H0.hodgePiece 0
    rw [htop]; trivial
  have hH2_top : (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
      (toSpecC := toSpecE) 1).hodgeClasses = ⊤ := by
    rw [eq_top_iff]; intro x _
    let H2 := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 2
    have htop : H2.hodgePiece 1 = ⊤ := by
      have h := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        H2.isInternal).2
      rw [eq_top_iff, ← h]
      refine iSup_le fun r ↦ ?_
      by_cases hr : r = 1
      · subst hr; exact le_rfl
      · by_cases hout : r < 0 ∨ (2 : ℤ) < r
        · rw [e4_hodgePiece_eq_bot_of_out (d := 1) (k := 2) toSpecE hout]; exact bot_le
        · have h20 : H2.hodgePiece 2 = ⊥ :=
            smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 1) (k := 2) (toSpecZ := toSpecE)
              (r := 2) (Or.inl (by omega))
          by_cases hr2 : r = 2
          · subst hr2; rw [h20]; exact bot_le
          · have hr0 : r = 0 := by omega
            subst hr0
            suffices h0 : H2.hodgePiece 0 = ⊥ by rw [h0]; exact bot_le
            rw [Submodule.eq_bot_iff]; intro z hz
            have hzc : complexificationConj H2.carrier z ∈ H2.hodgePiece 2 :=
              H2.hodgeSymmetry 0 z hz
            rw [h20, Submodule.mem_bot] at hzc
            have h1 := congrArg (complexificationConj H2.carrier) hzc
            rwa [complexificationConj_involutive, map_zero] at h1
    change complexificationMap H2.carrier x ∈ H2.hodgePiece 1
    rw [htop]; trivial
  have hcohom_ext : ∀ {a b a' b' m n : ℕ} (ha : a = a') (hb : b = b')
      (h1 : a + b = m) (h2 : a' + b' = n) (h3 : n = m)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a)
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b),
      cohomCast h1 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) a b x y) =
      cohomCast h3 (cohomCast h2 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) a' b' (cohomCast ha x) (cohomCast hb y))) := by
    rintro _ _ _ _ _ _ rfl rfl _ _ rfl _ _; rw [cohomCast_comp]; rfl
  constructor
  · induction t₀ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]; exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
    | tmul x y =>
      have hx_alg : x ∈ canonicalAlgebraicClasses 1 toSpecE 0 :=
        hHC_E 0 x (by rw [hH0_top]; trivial)
      have hy_alg : y ∈ canonicalAlgebraicClasses 1 toSpecE 1 :=
        hHC_E 1 y (by rw [hH2_top]; trivial)
      have hy_con : y ∈ smoothConiveauSubspace 1 1 1 toSpecE := by rw [hConTop]; trivial
      have halg := externalProd_mem_canonicalAlgebraicClasses (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) (p := 0) (q := 1) hx_alg hy_alg
      have hcon := externalProd_mem_smoothConiveau_right (c := 1) (d₁ := 1) (d₂ := 1)
        (p := 0) (q := 1) (by omega) x hy_con
      have hhdg := @canonicalAlgebraicClasses_le_hodgeClasses _ (1 + 1)
        (fiberProdToSpecC toSpecE toSpecE)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ (0 + 1) _ halg
      have hcast01 := e4_cast_hdg_con_eq (fiberProdToSpecC toSpecE toSpecE)
        (by omega : 1 + 1 = 2) (by omega : 0 + 1 = 1)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE
        (α := cohomCast (by omega : 2 * 0 + 2 * 1 = 2 * (0 + 1))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) (2 * 0) (2 * 1) x y))
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]
      rw [hcohom_ext (a := (0 : Fin 3).val) (b := 2 - (0 : Fin 3).val)
        (a' := 2 * 0) (b' := 2 * 1) (m := 2) (n := 2 * (0 + 1))
        rfl rfl (by omega) (by omega) (by omega) x y]
      exact ⟨hcast01.1.mp hhdg, hcast01.2.2.mp hcon⟩
  · induction t₂ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]; exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
    | tmul x y =>
      have hx_alg : x ∈ canonicalAlgebraicClasses 1 toSpecE 1 :=
        hHC_E 1 x (by rw [hH2_top]; trivial)
      have hy_alg : y ∈ canonicalAlgebraicClasses 1 toSpecE 0 :=
        hHC_E 0 y (by rw [hH0_top]; trivial)
      have hx_con : x ∈ smoothConiveauSubspace 1 1 1 toSpecE := by rw [hConTop]; trivial
      have halg := externalProd_mem_canonicalAlgebraicClasses (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) (p := 1) (q := 0) hx_alg hy_alg
      have hcon := externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 1) (d₂ := 1)
        (p := 1) (q := 0) (by omega) hx_con y
      have hhdg := @canonicalAlgebraicClasses_le_hodgeClasses _ (1 + 1)
        (fiberProdToSpecC toSpecE toSpecE)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ (1 + 0) _ halg
      have hcast10 := e4_cast_hdg_con_eq (fiberProdToSpecC toSpecE toSpecE)
        (by omega : 1 + 1 = 2) (by omega : 1 + 0 = 1)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE
        (α := cohomCast (by omega : 2 * 1 + 2 * 0 = 2 * (1 + 0))
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) (2 * 1) (2 * 0) x y))
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]
      rw [hcohom_ext (a := (2 : Fin 3).val) (b := 2 - (2 : Fin 3).val)
        (a' := 2 * 1) (b' := 2 * 0) (m := 2) (n := 2 * (1 + 0))
        rfl rfl (by omega) (by omega) (by omega) x y]
      exact ⟨hcast10.1.mp hhdg, hcast10.2.2.mp hcon⟩

/-- Helper: Graded symmetry of the Poincaré pairing (`⟨x, y⟩ = (-1)^{k(2d-k)} ⟨y, x⟩`). -/
private lemma e4_poincarePairing_symm {X : Scheme.{u}} {d k : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d - k)) :
    smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX) (k := k) hk x y =
      ((-1 : ℚ) ^ (k * (2 * d - k))) *
        smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecX)
          (k := 2 * d - k) (by omega) y (cohomCast (by omega : k = 2 * d - (2 * d - k)) x) := by
  dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]
  have hcomm := smoothProjective_cup_comm (d := d) (toSpecC := toSpecX)
    (p := 2 * d - k) (q := k) y x
  have h1 := congrArg (cohomCast (by omega : (2 * d - k) + k = 2 * d)) hcomm
  rw [cohomCast_comp, map_smul, mul_comm (2 * d - k) k] at h1
  rw [h1, map_smul, smul_eq_mul]
  congr 2
  have haux : ∀ {m : ℕ} (hm : k = m) (h1' : (2 * d - k) + k = 2 * d)
      (h2' : (2 * d - k) + m = 2 * d)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k),
      cohomCast h1' (rationalSingularCupProduct _ (2 * d - k) k y z) =
      cohomCast h2' (rationalSingularCupProduct _ (2 * d - k) m y (cohomCast hm z)) := by
    rintro _ rfl _ _ z; rfl
  exact haux (by omega) _ _ x

/-- Helper: On curve cohomology, the Poincaré pairing is non-degenerate on the tensor product. -/
private lemma e4_curve_poincare_kill_tensor {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (a₀ a₁ : ℕ) (ha₀ : a₀ ≤ 2) (ha₁ : a₁ ≤ 2)
    (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀ ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁)
    (hzero : ∀ (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - a₀))
        (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - a₁)),
      (TensorProduct.lift
        ({ toFun := fun u ↦
             { toFun := fun v ↦
                 smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
                   (k := a₀) ha₀ u y₀ *
                 smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
                   (k := a₁) ha₁ v y₁
               map_add' := fun v₁ v₂ ↦ by rw [map_add, LinearMap.add_apply, mul_add]
               map_smul' := fun q v ↦ by
                 rw [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
                 ring }
           map_add' := fun u₁ u₂ ↦ by
             apply LinearMap.ext; intro v
             simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
           map_smul' := fun q u ↦ by
             apply LinearMap.ext; intro v
             simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
               smul_eq_mul, RingHom.id_apply]
             ring } :
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀ →ₗ[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁ →ₗ[ℚ] ℚ)) t = 0) :
    t = 0 := by
  have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) a₀
  have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) a₁
  have hsurj : ∀ (k : ℕ) (hk : k ≤ 2)
      (φ : Module.Dual ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k)),
      ∃ y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - k),
        (smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := k) hk).flip y = φ := by
    intro k hk φ
    have _ := smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) k
    have _ := smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE)
      (2 * 1 - k)
    have hinj1 := smoothProjective_rationalPoincarePairing_nondegenerate (d := 1)
      (toSpecC := toSpecE) (k := k) hk
    have hinj2 : Function.Injective (smoothProjective_rationalPoincarePairing (d := 1)
        (toSpecC := toSpecE) (k := k) hk).flip := by
      intro y₁ y₂ h
      apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 1) (toSpecC := toSpecE)
        (k := 2 - k) (by omega)
      ext z
      have h1 := LinearMap.congr_fun h (cohomCast (by omega : 2 - (2 - k) = k) z)
      dsimp only [LinearMap.flip_apply] at h1
      have hcast_eq : ∀ y, smoothProjective_rationalPoincarePairing (d := 1)
          (toSpecC := toSpecE) (k := 2 - k) (by omega) y z =
          ((-1 : ℚ) ^ ((2 - k) * k)) * smoothProjective_rationalPoincarePairing (d := 1)
            (toSpecC := toSpecE) (k := k) hk (cohomCast (by omega : 2 - (2 - k) = k) z) y := by
        intro y
        have h3 := e4_poincarePairing_symm (d := 1) (k := 2 - k) toSpecE (by omega) y z
        have h4 : ∀ {m : ℕ} (hm : 2 - (2 - k) = m) (h1' : m ≤ 2) (h2' : 2 - k = 2 - m)
            (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - (2 - k))),
            smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
              (k := 2 - (2 - k)) (by omega) w (cohomCast (by omega) y) =
            smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE) (k := m) h1'
              (cohomCast hm w) (cohomCast h2' y) := by
          rintro _ rfl _ _ w; rfl
        rw [h3, h4 (by omega : 2 - (2 - k) = k) hk rfl z]
        have hpow : (-1 : ℚ) ^ ((2 - k) * (2 - (2 - k))) = (-1 : ℚ) ^ ((2 - k) * k) := by
          congr 2; omega
        rw [hpow]; rfl
      rw [hcast_eq y₁, hcast_eq y₂, h1]
    have hdim_eq : Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * 1 - k)) =
        Module.finrank ℚ
          (Module.Dual ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k)) := by
      have hle1 : Module.finrank ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k) ≤
          Module.finrank ℚ (Module.Dual ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * 1 - k))) :=
        LinearMap.finrank_le_finrank_of_injective hinj1
      have hle2 : Module.finrank ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 * 1 - k)) ≤
          Module.finrank ℚ (Module.Dual ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k)) :=
        LinearMap.finrank_le_finrank_of_injective hinj2
      rw [Subspace.dual_finrank_eq (V := RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecE)) (2 * 1 - k))] at hle1
      rw [Subspace.dual_finrank_eq (V := RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecE)) k)] at hle2 ⊢
      exact le_antisymm hle2 hle1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj2 φ
  let b0 := Module.finBasis ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀)
  let b1 := Module.finBasis ℚ
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁)
  let b01 := b0.tensorProduct b1
  rw [← b01.sum_repr t]
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  rcases ij with ⟨i, j⟩
  obtain ⟨y₀, hy₀⟩ := hsurj a₀ ha₀ (b0.coord i)
  obtain ⟨y₁, hy₁⟩ := hsurj a₁ ha₁ (b1.coord j)
  have hval := hzero y₀ y₁
  have hcoeff : b01.repr t (i, j) = 0 := by
    rw [← b01.sum_repr t, map_sum, Finset.sum_eq_single (i, j)] at hval
    · dsimp only [b01] at hval
      rw [map_smul, smul_eq_mul, Module.Basis.tensorProduct_apply,
        TensorProduct.lift.tmul] at hval
      change b01.repr t (i, j) * (smoothProjective_rationalPoincarePairing (d := 1)
          (toSpecC := toSpecE) (k := a₀) ha₀ (b0 i) y₀ *
        smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₁) ha₁ (b1 j) y₁) = 0 at hval
      have h0 : smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₀) ha₀ (b0 i) y₀ = 1 := by
        have h := LinearMap.congr_fun hy₀ (b0 i)
        simpa [Module.Basis.coord_apply] using h
      have h1 : smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₁) ha₁ (b1 j) y₁ = 1 := by
        have h := LinearMap.congr_fun hy₁ (b1 j)
        simpa [Module.Basis.coord_apply] using h
      rw [h0, h1, mul_one, mul_one] at hval
      exact hval
    · rintro ⟨k', l'⟩ _ hne
      dsimp only [b01]
      rw [map_smul, smul_eq_mul, Module.Basis.tensorProduct_apply, TensorProduct.lift.tmul]
      change b01.repr t (k', l') * (smoothProjective_rationalPoincarePairing (d := 1)
          (toSpecC := toSpecE) (k := a₀) ha₀ (b0 k') y₀ *
        smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₁) ha₁ (b1 l') y₁) = 0
      have h0 : smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₀) ha₀ (b0 k') y₀ = if k' = i then 1 else 0 := by
        have h := LinearMap.congr_fun hy₀ (b0 k')
        simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
          using h
      have h1 : smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE)
          (k := a₁) ha₁ (b1 l') y₁ = if l' = j then 1 else 0 := by
        have h := LinearMap.congr_fun hy₁ (b1 l')
        simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
          using h
      rw [h0, h1]
      by_cases h1' : k' = i
      · have h2' : l' ≠ j := fun h2' ↦ hne (Prod.ext h1' h2')
        simp [h1', h2']
      · simp [h1']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcoeff, zero_smul]

/-- Helper: Poincaré pairing of exterior products on the curve product `E × E` (orthogonality
and diagonal factorization). -/
private lemma e4_curve_selfProd_externalProd_pairing {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)] :
    (∀ (a : Fin 3)
      (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a.val ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - a.val))
      (b₀ b₁ : ℕ) (hb : b₀ + b₁ = 2)
      (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₀)
      (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
      a.val + b₀ ≠ 2 →
      smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 a t)
        (cohomCast hb (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) b₀ b₁ y₀ y₁)) = 0) ∧
    (∀ (a₀ a₁ b₀ b₁ : ℕ) (ha : a₀ + a₁ = 2) (hb : b₀ + b₁ = 2)
      (h0 : a₀ + b₀ = 2) (_ : a₁ + b₁ = 2) (_ : a₁ * b₀ % 2 = 0)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₀)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a₁)
      (y₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₀)
      (y₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) b₁),
      smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (cohomCast ha (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) a₀ a₁ u v))
        (cohomCast hb (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) b₀ b₁ y₀ y₁)) =
        smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE) (k := a₀)
          (by omega) u (cohomCast (by omega : b₀ = 2 - a₀) y₀) *
        smoothProjective_rationalPoincarePairing (d := 1) (toSpecC := toSpecE) (k := a₁)
          (by omega) v (cohomCast (by omega : b₁ = 2 - a₁) y₁)) := by
  constructor
  · intro a t b₀ b₁ hb y₀ y₁ hne
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | tmul u v =>
      dsimp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap, smoothProjective_rationalPoincarePairing, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [cohomCastEquiv_apply]
      have hcup0 : cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct _ 2 (2 * 2 - 2)
            (cohomCast (by omega : a.val + (2 - a.val) = 2)
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) a.val (2 - a.val) u v))
            (cohomCast hb (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) b₀ b₁ y₀ y₁))) = 0 := by
        have hre := e4_externalProd_cup_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) a.val (2 - a.val) b₀ b₁ u v y₀ y₁
        have haux : ∀ {s₁ s₂ : ℕ} (hs₁ : a.val + (2 - a.val) = s₁) (hs₂ : b₀ + b₁ = s₂)
            (h1 : s₁ + s₂ = 4)
            (h2 : (a.val + (2 - a.val)) + (b₀ + b₁) = (a.val + b₀) + ((2 - a.val) + b₁))
            (h3 : (a.val + b₀) + ((2 - a.val) + b₁) = 4)
            (z₁ : RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) (a.val + (2 - a.val)))
            (z₂ : RationalSingularCohomology
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) (b₀ + b₁)),
            cohomCast h1 (rationalSingularCupProduct
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) s₁ s₂
                (cohomCast hs₁ z₁) (cohomCast hs₂ z₂)) =
              cohomCast h3 (cohomCast h2
                (rationalSingularCupProduct
                  (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE)))
                  (a.val + (2 - a.val)) (b₀ + b₁) z₁ z₂)) := by
          rintro _ _ rfl rfl _ _ _ z₁ z₂; rw [cohomCast_comp]; rfl
        rw [haux (by omega) hb _ (by omega) (by omega), hre]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
            (toSpecC := toSpecE) (m := (2 - a.val) + b₁) (by omega)
          rw [hsub.elim (rationalSingularCupProduct _ (2 - a.val) b₁ v y₁) 0, map_zero,
            smul_zero, map_zero]
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
            (toSpecC := toSpecE) (m := a.val + b₀) (by omega)
          rw [hsub.elim (rationalSingularCupProduct _ a.val b₀ u y₀) 0, map_zero,
            LinearMap.zero_apply, smul_zero, map_zero]
      rw [hcup0, map_zero]
  · intro a₀ a₁ b₀ b₁ ha hb h0 h1 heven u v y₀ y₁
    dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    have htr_prod1 : ∀ (z₀ z₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 2),
        smoothProjective_canonicalTraceTop (d := 2)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE)
          (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 2 2 z₀ z₁) =
        smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) z₀ *
        smoothProjective_canonicalTraceTop (d := 1) (toSpecC := toSpecE) z₁ :=
      fun z₀ z₁ ↦ smoothProjective_traceTop_prod_cup (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) z₀ z₁
    rw [← htr_prod1]
    congr 1
    have hre := e4_externalProd_cup_externalProd (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) a₀ a₁ b₀ b₁ u v y₀ y₁
    have hsign : ((-1 : ℚ) ^ (a₁ * b₀)) = 1 := by
      rcases Nat.even_iff.mpr heven with ⟨k, hk⟩
      rw [hk, ← two_mul, pow_mul]; norm_num
    rw [hsign, one_smul] at hre
    have haux : ∀ {s₁ s₂ : ℕ} (hs₁ : a₀ + a₁ = s₁) (hs₂ : b₀ + b₁ = s₂) (hsum : s₁ + s₂ = 4)
        (hc : (a₀ + a₁) + (b₀ + b₁) = (a₀ + b₀) + (a₁ + b₁))
        (h4 : (a₀ + b₀) + (a₁ + b₁) = 4)
        (z₁ : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) (a₀ + a₁))
        (z₂ : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) (b₀ + b₁)),
        cohomCast hsum (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) s₁ s₂
            (cohomCast hs₁ z₁) (cohomCast hs₂ z₂)) =
        cohomCast h4 (cohomCast hc (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE)))
          (a₀ + a₁) (b₀ + b₁) z₁ z₂)) := by
      rintro _ _ rfl rfl _ _ _ z₁ z₂; rw [cohomCast_comp]; rfl
    rw [haux ha hb _ (by omega) (by omega), hre]
    have hfin : ∀ {p₀ p₁ : ℕ} (hp₀ : a₀ + b₀ = p₀) (hp₁ : a₁ + b₁ = p₁)
        (hL : (a₀ + b₀) + (a₁ + b₁) = 4) (hR : p₀ + p₁ = 4)
        (w₀ : RationalSingularCohomology _ (a₀ + b₀))
        (w₁ : RationalSingularCohomology _ (a₁ + b₁)),
        cohomCast hL (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) (a₀ + b₀) (a₁ + b₁) w₀ w₁) =
        cohomCast hR (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) p₀ p₁
          (cohomCast hp₀ w₀) (cohomCast hp₁ w₁)) := by
      rintro _ _ rfl rfl _ _ w₀ w₁; rfl
    rw [hfin h0 h1 _ rfl]
    have hcast_cup : ∀ {n m : ℕ} (hnm : n = m)
        (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) n)
        (a : ℕ) (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a)
        (h1' : a + n = 2) (h2' : a + m = 2),
        cohomCast h1' (rationalSingularCupProduct _ a n z y) =
        cohomCast h2' (rationalSingularCupProduct _ a m z (cohomCast hnm y)) := by
      rintro _ _ rfl _ _ _ _ _; rfl
    rw [hcast_cup (by omega : b₀ = 2 - a₀) y₀ a₀ u h0 (by omega),
      hcast_cup (by omega : b₁ = 2 - a₁) y₁ a₁ v h1 (by omega)]
    rfl

/-- Helper: The transcendental subspace `T(E × E)` lies completely inside the `H¹(E) ⊠ H¹(E)` Künneth summand! -/
private lemma curve_selfProd_transcendental_le_kunneth1 {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)] :
    surfaceTranscendentalSubspace (fiberProdToSpecC toSpecE toSpecE) ≤
      LinearMap.range (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)) := by
  intro x hx
  let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE) (toSpecY := toSpecE) 2
  let κ (a : Fin 3) := kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 a
  have hsum : x = κ 0 (e2.symm x 0) + κ 1 (e2.symm x 1) + κ 2 (e2.symm x 2) := by
    have h := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 x
    rwa [Fin.sum_univ_three] at h
  have hpair_prod := (e4_curve_selfProd_externalProd_pairing toSpecE).1
  have hdiag_pair := (e4_curve_selfProd_externalProd_pairing toSpecE).2
  have hκ_tmul : ∀ (a : Fin 3)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a.val)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - a.val)),
      κ a (u ⊗ₜ[ℚ] v) = cohomCast (by omega : a.val + (2 - a.val) = 2)
        (smoothProjective_externalProd (d₁ := 1) (d₂ := 1) (toSpecX := toSpecE) (toSpecY := toSpecE)
          a.val (2 - a.val) u v) := fun a u v ↦ by
    dsimp only [κ, kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]
  have hκ0 : ∀ u v, κ 0 (u ⊗ₜ[ℚ] v) = cohomCast (by omega : 0 + 2 = 2)
      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 0 2 u v) := fun u v ↦ hκ_tmul 0 u v
  have hκ2 : ∀ u v, κ 2 (u ⊗ₜ[ℚ] v) = cohomCast (by omega : 2 + 0 = 2)
      (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 2 0 u v) := fun u v ↦ hκ_tmul 2 u v
  have hcast_id : ∀ {k : ℕ} (h : k = k)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) k),
      cohomCast h z = z := fun _ _ ↦ rfl
  have hu0 : e2.symm x (0 : Fin 3) = 0 := by
    refine e4_curve_poincare_kill_tensor toSpecE 0 2 (by omega) (by omega)
      (e2.symm x (0 : Fin 3)) (fun y₀ y₁ ↦ ?_)
    have hy_hdg := (curve_selfProd_H0_H2_and_H2_H0_mem toSpecE 0 (y₀ ⊗ₜ[ℚ] y₁)).2.1
    have hxy := hx _ hy_hdg
    rw [hsum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at hxy
    have hk10 : smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (κ 1 (e2.symm x 1)) (κ 2 (y₀ ⊗ₜ[ℚ] y₁)) = 0 := by
      rw [hκ2 y₀ y₁]
      exact hpair_prod 1 _ 2 0 (by omega) y₀ y₁ (by decide)
    have hk20 : smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (κ 2 (e2.symm x 2)) (κ 2 (y₀ ⊗ₜ[ℚ] y₁)) = 0 := by
      rw [hκ2 y₀ y₁]
      exact hpair_prod 2 _ 2 0 (by omega) y₀ y₁ (by decide)
    rw [hk10, hk20, add_zero, add_zero] at hxy
    refine Eq.trans ?_ hxy
    generalize e2.symm x (0 : Fin 3) = t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v =>
      rw [hκ0 u v, hκ2 y₀ y₁, TensorProduct.lift.tmul]
      have hdp := hdiag_pair 0 2 2 0 (by omega) (by omega) (by omega) (by omega)
        (by decide) u v y₀ y₁
      rw [hcast_id, hcast_id] at hdp
      exact hdp.symm
  have hu2 : e2.symm x (2 : Fin 3) = 0 := by
    refine e4_curve_poincare_kill_tensor toSpecE 2 0 (by omega) (by omega)
      (e2.symm x (2 : Fin 3)) (fun y₀ y₁ ↦ ?_)
    have hy_hdg := (curve_selfProd_H0_H2_and_H2_H0_mem toSpecE (y₀ ⊗ₜ[ℚ] y₁) 0).1.1
    have hxy := hx _ hy_hdg
    rw [hsum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at hxy
    have hk00 : smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (κ 0 (e2.symm x 0)) (κ 0 (y₀ ⊗ₜ[ℚ] y₁)) = 0 := by
      rw [hκ0 y₀ y₁]
      exact hpair_prod 0 _ 0 2 (by omega) y₀ y₁ (by decide)
    have hk10 : smoothProjective_rationalPoincarePairing (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) (k := 2) (by omega)
        (κ 1 (e2.symm x 1)) (κ 0 (y₀ ⊗ₜ[ℚ] y₁)) = 0 := by
      rw [hκ0 y₀ y₁]
      exact hpair_prod 1 _ 0 2 (by omega) y₀ y₁ (by decide)
    rw [hk00, hk10, zero_add, zero_add] at hxy
    refine Eq.trans ?_ hxy
    generalize e2.symm x (2 : Fin 3) = t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v =>
      rw [hκ2 u v, hκ0 y₀ y₁, TensorProduct.lift.tmul]
      have hdp := hdiag_pair 2 0 0 2 (by omega) (by omega) (by omega) (by omega)
        (by decide) u v y₀ y₁
      rw [hcast_id, hcast_id] at hdp
      exact hdp.symm
  refine ⟨e2.symm x 1, ?_⟩
  conv_rhs => rw [hsum, hu0, hu2, map_zero, map_zero, zero_add, add_zero]

/-- Helper: The Künneth embedding `κ1 : H¹(E) ⊗ H¹(E) ⟶ H²(E × E)` and its complexification
are injective and transport Hodge pieces additively. -/
private lemma e4_kunneth1_inj_and_hodgePiece {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE] :
    let κ1 : (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) →ₗ[ℚ]
        RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
      kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
    Function.Injective (LinearMap.baseChange ℂ κ1) ∧
    (∀ (p₁ p₂ : ℤ)
      (x y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)),
      x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece p₁ →
      y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece p₂ →
      LinearMap.baseChange ℂ κ1 (e4ExtTensor x y) ∈
        (@smoothProjective_canonicalPureHodgeStructure _ (1 + 1)
          (fiberProdToSpecC toSpecE toSpecE)
          (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2).hodgePiece
          (p₁ + p₂)) := by
  intro κ1
  have hκ1_inj : Function.Injective κ1 := by
    intro u₁ u₂ h
    let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2
    have heq : e2 (Pi.single (1 : Fin 3) u₁) = e2 (Pi.single (1 : Fin 3) u₂) := by
      have hsingle : ∀ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1,
          e2 (Pi.single (1 : Fin 3) u) = κ1 u := fun u ↦ by
        change smoothProjective_kunnethMap (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 2 (Pi.single (1 : Fin 3) u) = _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (1 : Fin 3)]
        · rw [Pi.single_eq_same]; rfl
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hsingle u₁, hsingle u₂]; exact h
    simpa only [Pi.single_eq_same] using congrFun (e2.injective heq) (1 : Fin 3)
  constructor
  · obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective κ1
      (LinearMap.ker_eq_bot.mpr hκ1_inj)
    intro x y hxy
    have h := congrArg (LinearMap.baseChange ℂ g) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
      LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
      LinearMap.baseChange_id, LinearMap.id_apply] at h
    exact h
  · intro p₁ p₂ x y hx hy
    have hκ1_ext : ∀ x' y' : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1),
        LinearMap.baseChange ℂ κ1 (e4ExtTensor x' y') =
        LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
          (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x' y') := by
      intro x' y'
      induction x' using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, LinearMap.add_apply, map_add, ha, hb,
          ← map_add, ← LinearMap.add_apply, ← map_add]
      | tmul c₁ v₁ =>
        induction y' using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
        | tmul c₂ v₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (c₁ ⊗ₜ[ℚ] v₁) (c₂ ⊗ₜ[ℚ] v₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 v₁ v₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          rw [e4ExtTensor_tmul, LinearMap.baseChange_tmul, hce, LinearMap.baseChange_tmul]
          dsimp only [κ1, kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]
          rfl
    have hmem_span_ij : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ = 1) (hk₂ : k₂ = 1)
        (h1 : 1 + 1 = 2) (h2 : k₁ + k₂ = 2),
        LinearMap.baseChange ℂ (cohomCast h1)
          (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
            (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x y) ∈
          Submodule.span ℂ
            {z | ∃ u ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                  (toSpecC := toSpecE) k₁).hodgePiece p₁,
                 ∃ v ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                  (toSpecC := toSpecE) k₂).hodgePiece p₂,
                 z = LinearMap.baseChange ℂ (cohomCast h2)
                   (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
                     (toSpecX := toSpecE) (toSpecY := toSpecE) k₁ k₂ u v)} := by
      rintro _ _ rfl rfl _ _
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    rw [hκ1_ext, smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2 (p₁ + p₂)]
    refine Submodule.mem_iSup_of_mem (1 : Fin 3) (Submodule.mem_iSup_of_mem p₁ ?_)
    have hsub : (p₁ + p₂) - p₁ = p₂ := by ring
    rw [hsub]
    exact hmem_span_ij (k₁ := (1 : Fin 3).val) (k₂ := 2 - (1 : Fin 3).val)
      rfl rfl (by omega) (by omega)

/-- Helper: The Künneth embedding `H¹(E) ⊗ H¹(E) ⟶ H²(E × E)` carries classes in
`tensorTwoHodgeClasses (H¹(E))` into `Hdg¹(E × E)`. -/
private lemma curve_selfProd_kunneth1_mem_hodgeClasses {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    {u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1}
    (hu : u ∈ tensorTwoHodgeClasses
      (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1)) :
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE (2 * 1) (1 : Fin (2 * 1 + 1)) u ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 1 + 1)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  let κ1 : (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
  have hbc : LinearMap.baseChange ℂ κ1 (complexificationMap (V.carrier ⊗[ℚ] V.carrier) u) =
      complexificationMap _ (κ1 u) := rfl
  change complexificationMap _ (κ1 u) ∈
    (@smoothProjective_canonicalPureHodgeStructure _ (1 + 1)
      (fiberProdToSpecC toSpecE toSpecE)
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2).hodgePiece 1
  rw [← hbc]
  have hu' : complexificationMap (V.carrier ⊗[ℚ] V.carrier) u ∈ tensorTwoHodgePiece11 V := hu
  refine Submodule.span_induction (p := fun w _ ↦
      LinearMap.baseChange ℂ κ1 w ∈
        (@smoothProjective_canonicalPureHodgeStructure _ (1 + 1)
          (fiberProdToSpecC toSpecE toSpecE)
          (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2).hodgePiece 1) ?_
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hu'
  rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · exact (e4_kunneth1_inj_and_hodgePiece toSpecE).2 1 0 x y hx hy
  · exact (e4_kunneth1_inj_and_hodgePiece toSpecE).2 0 1 x y hx hy

/-- Helper: Composite Künneth embedding `H¹(E)⊗⁴ ⟶ H⁴(E⁴)` (`κ₂ ∘ (κ₁ ⊗ κ₁)`). -/
private def e4KunnethPhi {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)] :
    ((RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) ⊗[ℚ]
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) 4 :=
  (kunnethSummandMap (d₁ := 2) (d₂ := 2)
    (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) 4 (2 : Fin 5)).comp
    (TensorProduct.map
      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3))
      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)))

/-- Helper: `e4KunnethPhi` reduces to the exterior product on pure tensors. -/
private lemma e4_phi_tmul {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) :
    e4KunnethPhi toSpecE (u ⊗ₜ[ℚ] v) =
      cohomCast (by omega : 2 * 1 + 2 * 1 = 2 * (1 + 1))
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) (2 * 1) (2 * 1)
          (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3) u)
          (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3) v)) := by
  dsimp only [e4KunnethPhi, kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, cohomCastEquiv_apply]
  rfl

/-- Helper: `e4KunnethPhi` and its complexification `baseChange ℂ e4KunnethPhi` are injective. -/
private lemma e4_phi_injective {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)] :
    Function.Injective (e4KunnethPhi toSpecE) ∧
    Function.Injective (LinearMap.baseChange ℂ (e4KunnethPhi toSpecE)) := by
  let κ1 : (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
  let κ2 := kunnethSummandMap (d₁ := 2) (d₂ := 2)
    (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) 4 (2 : Fin 5)
  have hκ1_inj : Function.Injective κ1 := by
    intro u₁ u₂ h
    let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2
    have heq : e2 (Pi.single (1 : Fin 3) u₁) = e2 (Pi.single (1 : Fin 3) u₂) := by
      have hsingle : ∀ u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1 ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1,
          e2 (Pi.single (1 : Fin 3) u) = κ1 u := fun u ↦ by
        change smoothProjective_kunnethMap (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 2 (Pi.single (1 : Fin 3) u) = _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (1 : Fin 3)]
        · rw [Pi.single_eq_same]; rfl
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hsingle u₁, hsingle u₂]; exact h
    have hpi := congrFun (e2.injective heq) (1 : Fin 3)
    simpa only [Pi.single_eq_same] using hpi
  have hκ2_inj : Function.Injective κ2 := by
    intro u₁ u₂ h
    let e4 := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
      (toSpecX := fiberProdToSpecC toSpecE toSpecE)
      (toSpecY := fiberProdToSpecC toSpecE toSpecE) 4
    have heq : e4 (Pi.single (2 : Fin 5) u₁) = e4 (Pi.single (2 : Fin 5) u₂) := by
      have hsingle : ∀ u, e4 (Pi.single (2 : Fin 5) u) = κ2 u := fun u ↦ by
        change smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) 4 (Pi.single (2 : Fin 5) u) = _
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
        · rw [Pi.single_eq_same]; rfl
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hsingle u₁, hsingle u₂]; exact h
    have hpi := congrFun (e4.injective heq) (2 : Fin 5)
    simpa only [Pi.single_eq_same] using hpi
  have hΦ_inj : Function.Injective (e4KunnethPhi toSpecE) := by
    refine hκ2_inj.comp ?_
    obtain ⟨g1, hg1⟩ := LinearMap.exists_leftInverse_of_injective κ1
      (LinearMap.ker_eq_bot.mpr hκ1_inj)
    intro a b hab
    have h := congrArg (TensorProduct.map g1 g1) hab
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hg1, TensorProduct.map_id,
      LinearMap.id_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hg1,
      TensorProduct.map_id, LinearMap.id_apply] at h
    exact h
  refine ⟨hΦ_inj, ?_⟩
  have hker : LinearMap.ker (e4KunnethPhi toSpecE) = ⊥ := LinearMap.ker_eq_bot.mpr hΦ_inj
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (e4KunnethPhi toSpecE) hker
  intro x y hxy
  have h1 := congrArg (LinearMap.baseChange ℂ g) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
    LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg,
    LinearMap.baseChange_id, LinearMap.id_apply] at h1
  exact h1

/-- Helper: Explicit formula for `e4KunnethPhi` on complex exterior products. -/
private lemma e4_phi_baseChange_ext {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (x₀ x₁ x₂ x₃ : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) :
    LinearMap.baseChange ℂ (e4KunnethPhi toSpecE)
        (e4ExtTensor (e4ExtTensor x₀ x₁) (e4ExtTensor x₂ x₃)) =
      LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) 2 2
          (LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
            (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x₀ x₁))
          (LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
            (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x₂ x₃))) := by
  induction x₀ using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, ha, hb,
      map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, map_add]
  | tmul c₀ v₀ =>
    induction x₁ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb,
        map_add, map_add, map_add, LinearMap.add_apply, map_add]
    | tmul c₁ v₁ =>
      induction x₂ using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb,
          map_add, LinearMap.add_apply, map_add, map_add, map_add]
      | tmul c₂ v₂ =>
        induction x₃ using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [map_add, map_add, map_add, ha, hb, map_add, map_add, map_add, map_add]
        | tmul c₃ v₃ =>
          have hce1 : ∀ (a b : ℂ)
              (u w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1),
              smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] w) =
              (a * b) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 u w := fun _ _ _ _ ↦ by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          have hce2 : ∀ (a b : ℂ)
              (u w : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2),
              smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := fiberProdToSpecC toSpecE toSpecE)
                (toSpecY := fiberProdToSpecC toSpecE toSpecE) 2 2 (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] w) =
              (a * b) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := fiberProdToSpecC toSpecE toSpecE)
                (toSpecY := fiberProdToSpecC toSpecE toSpecE) 2 2 u w := fun _ _ _ _ ↦ by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          rw [e4ExtTensor_tmul, e4ExtTensor_tmul, e4ExtTensor_tmul, LinearMap.baseChange_tmul,
            hce1, hce1, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hce2,
            LinearMap.baseChange_tmul]
          simp only [e4KunnethPhi, kunnethSummandMap, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul, TensorProduct.lift.tmul,
            cohomCastEquiv_apply]
          rfl

/-- Helper: `e4KunnethPhi` sends the exterior product of four `H¹(E)` Hodge pieces into the total Hodge piece. -/
private lemma e4_phi_hodgePiece {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [hsmEE : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (r : Fin 4 → ℤ)
    (x₀ x₁ x₂ x₃ : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
    (hx₀ : x₀ ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
      (toSpecC := toSpecE) 1).hodgePiece (r 0))
    (hx₁ : x₁ ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
      (toSpecC := toSpecE) 1).hodgePiece (r 1))
    (hx₂ : x₂ ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
      (toSpecC := toSpecE) 1).hodgePiece (r 2))
    (hx₃ : x₃ ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
      (toSpecC := toSpecE) 1).hodgePiece (r 3)) :
    LinearMap.baseChange ℂ (e4KunnethPhi toSpecE)
        (e4ExtTensor (e4ExtTensor x₀ x₁) (e4ExtTensor x₂ x₃)) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
        (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) 4).hodgePiece
        (r 0 + r 1 + r 2 + r 3) := by
  have hpiece_11_2 : ∀ (q : ℤ) (z : Complexification
        (RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2)),
      z ∈ (@smoothProjective_canonicalPureHodgeStructure _ (1 + 1)
        (fiberProdToSpecC toSpecE toSpecE)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2).hodgePiece q →
      z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2).hodgePiece q := fun q _ hz ↦
    (e4_cast_hodgePiece (fiberProdToSpecC toSpecE toSpecE) (by omega : 1 + 1 = 2)
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE 2 q).mp hz
  have hmem_span1 : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ = 1) (hk₂ : k₂ = 1)
      (h1 : 1 + 1 = 2) (h2 : k₁ + k₂ = 2) (p₁ p₂ : ℤ)
      (x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1))
      (y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)),
      x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece p₁ →
      y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
        (toSpecC := toSpecE) 1).hodgePiece p₂ →
      LinearMap.baseChange ℂ (cohomCast h1)
        (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x y) ∈
        Submodule.span ℂ
          {z | ∃ u ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                (toSpecC := toSpecE) k₁).hodgePiece p₁,
               ∃ v ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1)
                (toSpecC := toSpecE) k₂).hodgePiece p₂,
               z = LinearMap.baseChange ℂ (cohomCast h2)
                 (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
                   (toSpecX := toSpecE) (toSpecY := toSpecE) k₁ k₂ u v)} := by
    rintro _ _ rfl rfl _ _ _ _ x y hx hy
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  have hmem_span2 : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ = 2) (hk₂ : k₂ = 2)
      (h1 : 2 + 2 = 4) (h2 : k₁ + k₂ = 4) (p₁ p₂ : ℤ)
      (x : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2))
      (y : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2)),
      x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2).hodgePiece p₁ →
      y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2).hodgePiece p₂ →
      LinearMap.baseChange ℂ (cohomCast h1)
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) 2 2 x y) ∈
        Submodule.span ℂ
          {z | ∃ u ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
                (toSpecC := fiberProdToSpecC toSpecE toSpecE) k₁).hodgePiece p₁,
               ∃ v ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
                (toSpecC := fiberProdToSpecC toSpecE toSpecE) k₂).hodgePiece p₂,
               z = LinearMap.baseChange ℂ (cohomCast h2)
                 (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                   (toSpecX := fiberProdToSpecC toSpecE toSpecE)
                   (toSpecY := fiberProdToSpecC toSpecE toSpecE) k₁ k₂ u v)} := by
    rintro _ _ rfl rfl _ _ _ _ x y hx hy
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  rw [e4_phi_baseChange_ext, smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
    (toSpecX := fiberProdToSpecC toSpecE toSpecE)
    (toSpecY := fiberProdToSpecC toSpecE toSpecE) 4 (r 0 + r 1 + r 2 + r 3)]
  refine Submodule.mem_iSup_of_mem (2 : Fin 5) (Submodule.mem_iSup_of_mem (r 0 + r 1) ?_)
  have h01 : LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x₀ x₁) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2).hodgePiece (r 0 + r 1) := by
    refine hpiece_11_2 (r 0 + r 1) _ ?_
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2 (r 0 + r 1)]
    refine Submodule.mem_iSup_of_mem (1 : Fin 3) (Submodule.mem_iSup_of_mem (r 0) ?_)
    have hidx : (r 0 + r 1) - r 0 = r 1 := by ring
    rw [hidx]
    exact hmem_span1 (k₁ := (1 : Fin 3).val) (k₂ := 2 - (1 : Fin 3).val)
      rfl rfl (by omega) (by omega) (r 0) (r 1) x₀ x₁ hx₀ hx₁
  have h23 : LinearMap.baseChange ℂ (cohomCast (by omega : 1 + 1 = 2))
      (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
        (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x₂ x₃) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2).hodgePiece
        ((r 0 + r 1 + r 2 + r 3) - (r 0 + r 1)) := by
    have hidx : (r 0 + r 1 + r 2 + r 3) - (r 0 + r 1) = r 2 + r 3 := by ring
    rw [hidx]
    refine hpiece_11_2 (r 2 + r 3) _ ?_
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2 (r 2 + r 3)]
    refine Submodule.mem_iSup_of_mem (1 : Fin 3) (Submodule.mem_iSup_of_mem (r 2) ?_)
    have hidx2 : (r 2 + r 3) - r 2 = r 3 := by ring
    rw [hidx2]
    exact hmem_span1 (k₁ := (1 : Fin 3).val) (k₂ := 2 - (1 : Fin 3).val)
      rfl rfl (by omega) (by omega) (r 2) (r 3) x₂ x₃ hx₂ hx₃
  exact hmem_span2 (k₁ := (2 : Fin 5).val) (k₂ := 4 - (2 : Fin 5).val)
    rfl rfl (by omega) (by omega) (r 0 + r 1) ((r 0 + r 1 + r 2 + r 3) - (r 0 + r 1))
    _ _ h01 h23

/-- Helper: Every class in `surfaceProdTranscendentalHodge (E × E) (E × E)` has a preimage in
`tensorFourHodgeClasses (H¹(E))`. -/
private lemma e4_transcendentalHodge_preimage {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE)))) 4}
    (hα : α ∈ surfaceProdTranscendentalHodge
      (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE)) :
    ∃ t ∈ tensorFourHodgeClasses
        (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1),
      e4KunnethPhi toSpecE t = α := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  let Φ : ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) 4 := e4KunnethPhi toSpecE
  have hΦC_inj : Function.Injective (LinearMap.baseChange ℂ Φ) := (e4_phi_injective toSpecE).2
  have heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥ := fun r hr ↦
    e4_hodgePiece_eq_bot_of_out (d := 1) (k := 1) toSpecE hr
  have hα_range : α ∈ LinearMap.range Φ := by
    refine Submodule.span_induction (p := fun z _ ↦ z ∈ LinearMap.range Φ) ?_
      (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ Submodule.smul_mem _ q h) hα.1
    rintro _ ⟨x, hxT, y, hyT, rfl⟩
    obtain ⟨u, rfl⟩ := curve_selfProd_transcendental_le_kunneth1 toSpecE hxT
    obtain ⟨v, rfl⟩ := curve_selfProd_transcendental_le_kunneth1 toSpecE hyT
    exact ⟨u ⊗ₜ[ℚ] v, rfl⟩
  obtain ⟨t, ht_eq⟩ := hα_range
  refine ⟨t, ?_, ht_eq⟩
  let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
  obtain ⟨τ, _, h1, h0⟩ := weightOne_dimTwo_exists_tau V heff B
  let w : Fin 2 → Complexification V.carrier := fun j ↦
    if j = 0 then complexificationMap V.carrier (B 0) +
      (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)
    else complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)
  have hw_mem : ∀ j : Fin 2, w j ∈ V.hodgePiece (j.val : ℤ) := fun j ↦ by
    match j with
    | 0 => change w 0 ∈ V.hodgePiece 0; rw [h0]; exact Submodule.subset_span rfl
    | 1 => change w 1 ∈ V.hodgePiece 1; rw [h1]; exact Submodule.subset_span rfl
  have hspan_w : ∀ z : Complexification V.carrier, ∃ c₀ c₁ : ℂ, z = c₀ • w 0 + c₁ • w 1 := by
    intro z
    have hsup : V.hodgePiece 0 ⊔ V.hodgePiece 1 = ⊤ := by
      rw [eq_top_iff, ← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        V.isInternal).2]
      refine iSup_le fun r ↦ ?_
      by_cases h0' : r = 0
      · subst h0'; exact le_sup_left
      by_cases h1' : r = 1
      · subst h1'; exact le_sup_right
      · rw [heff r (by omega)]; exact bot_le
    have hmem : z ∈ V.hodgePiece 0 ⊔ V.hodgePiece 1 := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨z₀, hz₀, z₁, hz₁, rfl⟩
    rw [h0, Submodule.mem_span_singleton] at hz₀
    rw [h1, Submodule.mem_span_singleton] at hz₁
    rcases hz₀ with ⟨c₀, rfl⟩
    rcases hz₁ with ⟨c₁, rfl⟩
    exact ⟨c₀, c₁, rfl⟩
  let w4 (s : Fin 4 → Fin 2) :
      Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) :=
    e4ExtTensor (e4ExtTensor (w (s 0)) (w (s 1))) (e4ExtTensor (w (s 2)) (w (s 3)))
  have hspan2 : ∀ u : V.carrier ⊗[ℚ] V.carrier,
      ∃ g : Fin 2 → Fin 2 → ℂ,
        complexificationMap _ u =
          ∑ i : Fin 2, ∑ j : Fin 2, g i j • e4ExtTensor (w i) (w j) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add a b ha hb =>
      rcases ha with ⟨g₁, hg₁⟩; rcases hb with ⟨g₂, hg₂⟩
      refine ⟨fun i j ↦ g₁ i j + g₂ i j, ?_⟩
      rw [map_add, hg₁, hg₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm
    | tmul v₀ v₁ =>
      rcases hspan_w (complexificationMap _ v₀) with ⟨a₀, b₀, h₀⟩
      rcases hspan_w (complexificationMap _ v₁) with ⟨a₁, b₁, h₁⟩
      let f0 : Fin 2 → ℂ := ![a₀, b₀]
      let f1 : Fin 2 → ℂ := ![a₁, b₁]
      refine ⟨fun i j ↦ f0 i * f1 j, ?_⟩
      have h0s : complexificationMap _ v₀ = ∑ i : Fin 2, f0 i • w i := by
        rw [Fin.sum_univ_two]; exact h₀
      have h1s : complexificationMap _ v₁ = ∑ j : Fin 2, f1 j • w j := by
        rw [Fin.sum_univ_two]; exact h₁
      rw [← e4ExtTensor_complexificationMap, h0s, h1s,
        map_sum e4ExtTensor, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_smul]
  have hdecomp_t : ∃ lam : (Fin 4 → Fin 2) → ℂ,
      complexificationMap _ t = ∑ s : Fin 4 → Fin 2, lam s • w4 s := by
    have hsum4 : ∀ (g : (Fin 4 → Fin 2) →
        Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier))),
        ∑ s : Fin 4 → Fin 2, g s =
          ∑ i₀ : Fin 2, ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2,
            g ![i₀, i₁, i₂, i₃] := by
      intro g
      let eqv : (Fin 4 → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
        { toFun := fun s ↦ ((s 0, s 1), (s 2, s 3))
          invFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]
          left_inv := fun s ↦ by funext k; fin_cases k <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.sum_equiv eqv g (fun p ↦ g (eqv.symm p))
        (fun s ↦ by rw [Equiv.symm_apply_apply])]
      simp only [Fintype.sum_prod_type, eqv, Equiv.coe_fn_symm_mk]
    have hall : ∀ t' : (V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier),
        ∃ lam : (Fin 4 → Fin 2) → ℂ,
          complexificationMap _ t' = ∑ s : Fin 4 → Fin 2, lam s • w4 s := fun t' ↦ by
      induction t' using TensorProduct.inductionOn with
      | add a b ha hb =>
        rcases ha with ⟨l₁, hl₁⟩; rcases hb with ⟨l₂, hl₂⟩
        refine ⟨fun s ↦ l₁ s + l₂ s, ?_⟩
        rw [map_add, hl₁, hl₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ (add_smul _ _ _).symm
      | tmul u v =>
        rcases hspan2 u with ⟨g₁, hg₁⟩
        rcases hspan2 v with ⟨g₂, hg₂⟩
        refine ⟨fun s ↦ g₁ (s 0) (s 1) * g₂ (s 2) (s 3), ?_⟩
        rw [← e4ExtTensor_complexificationMap, hg₁, hg₂, hsum4]
        rw [map_sum e4ExtTensor, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        rw [map_sum e4ExtTensor, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
        rw [map_smul, smul_smul]; rfl
    exact hall t
  rcases hdecomp_t with ⟨lam, hlam⟩
  let degS (s : Fin 4 → Fin 2) : ℤ :=
    ((s 0).val : ℤ) + ((s 1).val : ℤ) + ((s 2).val : ℤ) + ((s 3).val : ℤ)
  let G (q : ℤ) :
      Complexification ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Fin 2 ↦ degS s = q), lam s • w4 s
  have ht_group : complexificationMap _ t = ∑ q ∈ ({0, 1, 2, 3, 4} : Finset ℤ), G q := by
    rw [hlam]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := ({0, 1, 2, 3, 4} : Finset ℤ)) (g := degS)
      (fun s _ ↦ by
        have h0' := (s 0).isLt; have h1' := (s 1).isLt
        have h2' := (s 2).isLt; have h3' := (s 3).isLt
        dsimp only [degS]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (fun s ↦ lam s • w4 s)).symm
  have hGq_piece : ∀ q : ℤ,
      LinearMap.baseChange ℂ Φ (G q) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
          (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE)) 4).hodgePiece q := by
    intro q
    change LinearMap.baseChange ℂ Φ
        (∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Fin 2 ↦ degS s = q), lam s • w4 s) ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ (lam s) ?_
    have hdeg := (Finset.mem_filter.mp hs).2
    rw [← hdeg]
    exact e4_phi_hodgePiece toSpecE (fun k ↦ ((s k).val : ℤ))
      (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3))
      (hw_mem (s 0)) (hw_mem (s 1)) (hw_mem (s 2)) (hw_mem (s 3))
  have hGq_zero : ∀ q ∈ ({0, 1, 2, 3, 4} : Finset ℤ), q ≠ 2 → G q = 0 := by
    intro q hq hne2
    apply hΦC_inj
    rw [map_zero]
    let H4 := smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE)) 4
    have hα_hdg : complexificationMap H4.carrier α ∈ H4.hodgePiece 2 :=
      surfaceProdTranscendentalHodge_mem_hodgeClasses
        (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) hα
    have hsum_Φ : complexificationMap H4.carrier α =
        ∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℤ), LinearMap.baseChange ℂ Φ (G j) := by
      have h1' : LinearMap.baseChange ℂ Φ (complexificationMap _ t) =
          complexificationMap H4.carrier α := by
        change (1 : ℂ) ⊗ₜ[ℚ] (Φ t) = (1 : ℂ) ⊗ₜ[ℚ] α; rw [ht_eq]
      rw [← h1', ht_group, map_sum]
    have hdec_eq : DirectSum.of (fun j ↦ H4.hodgePiece j) 2
          ⟨complexificationMap H4.carrier α, hα_hdg⟩ =
        ∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
          DirectSum.of (fun i ↦ H4.hodgePiece i) j
            ⟨LinearMap.baseChange ℂ Φ (G j), hGq_piece j⟩ := by
      apply H4.isInternal.injective
      rw [map_sum, DirectSum.coeAddMonoidHom_of]
      simp only [DirectSum.coeAddMonoidHom_of]
      exact hsum_Φ
    have heval_q := congrArg (fun f ↦ (DFinsupp.evalAddMonoidHom q f).val) hdec_eq
    rw [map_sum] at heval_q
    change ((DirectSum.of (fun j ↦ H4.hodgePiece j) 2
        ⟨complexificationMap H4.carrier α, hα_hdg⟩) q).val =
      (∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
        (DirectSum.of (fun i ↦ H4.hodgePiece i) j
          ⟨LinearMap.baseChange ℂ Φ (G j), hGq_piece j⟩) q).val at heval_q
    rw [DirectSum.of_eq_of_ne 2 q _ hne2, Finset.sum_eq_single q] at heval_q
    · simp only [DirectSum.of_eq_same] at heval_q
      exact heval_q.symm
    · intro j _ hjq; rw [DirectSum.of_eq_of_ne j q _ hjq.symm]
    · intro hnot; exact (hnot hq).elim
  have ht_eq_G2 : complexificationMap _ t = G 2 := by
    rw [ht_group, Finset.sum_eq_single (2 : ℤ)]
    · intro j hj hj2; exact hGq_zero j hj hj2
    · intro hnot; exact (hnot (by decide)).elim
  change complexificationMap _ t ∈ tensorFourHodgePiece22 V
  rw [ht_eq_G2]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ (lam s) ?_
  have hdeg := (Finset.mem_filter.mp hs).2
  refine Submodule.subset_span ⟨fun k ↦ ((s k).val : ℤ), fun k ↦ ?_, hdeg,
    w (s 0), hw_mem (s 0), w (s 1), hw_mem (s 1), w (s 2), hw_mem (s 2),
    w (s 3), hw_mem (s 3), rfl⟩
  dsimp only; have hlt := (s k).isLt; omega

/-- Helper: On the elliptic 4-fold `E⁴`, every transcendental Hodge class in `surfaceProdTranscendentalHodge (E × E) (E × E)`
lies in `Alg²(E⁴)` (and under `Hdg¹(E × E) ≤ N¹_sm H²(E × E)`, lies in `N¹_sm H⁴(E⁴)`)! -/
private lemma ellipticCurve_fourthPower_transcendentalHodge_mem {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [hsmEE : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2) :
    surfaceProdTranscendentalHodge (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE) ≤
      canonicalAlgebraicClasses (2 + 2)
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) 2 ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) →
      surfaceProdTranscendentalHodge (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE) ≤
        smoothConiveauSubspace 1 (2 + 2) 2
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE))) := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  let κ1 : (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
  let Φ : ((V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier)) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)))) 4 := e4KunnethPhi toSpecE
  have heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥ := fun r hr ↦
    e4_hodgePiece_eq_bot_of_out (d := 1) (k := 1) toSpecE hr
  have hΦ_swap : ∀ t : (V.carrier ⊗[ℚ] V.carrier) ⊗[ℚ] (V.carrier ⊗[ℚ] V.carrier),
      Φ (tensorFourSwap23 V.carrier t) =
      -(smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2)
        (toSpecX := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (toSpecY := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE))
        (ellipticFourfoldSwap23 toSpecE) (ellipticFourfoldSwap23_comm toSpecE) 4 (Φ t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
    | tmul u v =>
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h₁, h₂, neg_add]
      | tmul x₀ x₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂, neg_add]
        | tmul x₂ x₃ =>
          rw [tensorFourSwap23_tmul]
          have hq := ellipticFourfoldSwap23_pullback_quadExt toSpecE 1 1 1 1 x₀ x₁ x₂ x₃
          have hsign : ((-1 : ℚ) ^ (1 * 1)) = -1 := by norm_num
          rw [hsign, neg_one_smul] at hq
          have hcast_id : ∀ z : RationalSingularCohomology
                (TopCat.of (ComplexPoints (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
                  (fiberProdToSpecC toSpecE toSpecE)))) 4,
              cohomCast (rfl : (1 + 1) + (1 + 1) = (1 + 1) + (1 + 1)) z = z := fun _ ↦ rfl
          rw [hcast_id] at hq
          have hΦ_tmul : ∀ a b c d : V.carrier,
              Φ ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) =
                smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := fiberProdToSpecC toSpecE toSpecE)
                  (toSpecY := fiberProdToSpecC toSpecE toSpecE) (1 + 1) (1 + 1)
                  (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                    (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 a b)
                  (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                    (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 c d) := fun a b c d ↦ by
            have h1 := e4_phi_tmul toSpecE (a ⊗ₜ[ℚ] b) (c ⊗ₜ[ℚ] d)
            have hκ : ∀ x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1,
                kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3) (x ⊗ₜ[ℚ] y) =
                smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                  (toSpecX := toSpecE) (toSpecY := toSpecE) 1 1 x y := fun x y ↦ by
              dsimp only [kunnethSummandMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
              rw [TensorProduct.lift.tmul, cohomCastEquiv_apply]; rfl
            change e4KunnethPhi toSpecE ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) = _
            rw [h1, hκ a b, hκ c d]; rfl
          rw [hΦ_tmul x₀ x₂ x₁ x₃, hΦ_tmul x₀ x₁ x₂ x₃]
          exact neg_eq_iff_eq_neg.mp hq.symm
  have hκ1_hdg : ∀ u ∈ tensorTwoHodgeClasses V,
      κ1 u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses := by
    intro u hu
    have h11 := curve_selfProd_kunneth1_mem_hodgeClasses toSpecE hu
    have hcast := e4_cast_hdg_con_eq (fiberProdToSpecC toSpecE toSpecE)
      (by omega : 1 + 1 = 2) (p₁ := 1) (p₂ := 1) rfl
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE
      (α := κ1 u)
    exact hcast.1.mp h11
  have hΦ_uv : ∀ u v : V.carrier ⊗[ℚ] V.carrier,
      Φ (u ⊗ₜ[ℚ] v) = cohomCast (by omega : 2 * 1 + 2 * 1 = 2 * (1 + 1))
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := fiberProdToSpecC toSpecE toSpecE)
          (toSpecY := fiberProdToSpecC toSpecE toSpecE) (2 * 1) (2 * 1) (κ1 u) (κ1 v)) :=
    fun u v ↦ e4_phi_tmul toSpecE u v
  have h1234_alg : ∀ t ∈ tensorFourPairing1234 V,
      Φ t ∈ canonicalAlgebraicClasses (2 + 2)
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) 2 := by
    intro t ht
    refine Submodule.span_induction (p := fun t' _ ↦
        Φ t' ∈ canonicalAlgebraicClasses (2 + 2)
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE)) 2) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) ht
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu_alg : κ1 u ∈ canonicalAlgebraicClasses 2 (fiberProdToSpecC toSpecE toSpecE) 1 :=
      clay_lefschetz_one_one_unconditional 2 (fiberProdToSpecC toSpecE toSpecE)
        (κ1 u) (hκ1_hdg u hu)
    have hv_alg : κ1 v ∈ canonicalAlgebraicClasses 2 (fiberProdToSpecC toSpecE toSpecE) 1 :=
      clay_lefschetz_one_one_unconditional 2 (fiberProdToSpecC toSpecE toSpecE)
        (κ1 v) (hκ1_hdg v hv)
    have hex := externalProd_mem_canonicalAlgebraicClasses (d₁ := 2) (d₂ := 2)
      (toSpecX := fiberProdToSpecC toSpecE toSpecE)
      (toSpecY := fiberProdToSpecC toSpecE toSpecE) (p := 1) (q := 1) hu_alg hv_alg
    rw [hΦ_uv u v]; exact hex
  have h1234_con : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) →
      ∀ t ∈ tensorFourPairing1234 V,
        Φ t ∈ smoothConiveauSubspace 1 (2 + 2) 2
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE)) := by
    intro hCon1 t ht
    refine Submodule.span_induction (p := fun t' _ ↦
        Φ t' ∈ smoothConiveauSubspace 1 (2 + 2) 2
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE))) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ q h) ht
    rintro _ ⟨u, hu, v, _, rfl⟩
    have hu_con : κ1 u ∈ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) :=
      hCon1 (hκ1_hdg u hu)
    have hex := externalProd_mem_smoothConiveau_left (c := 1) (d₁ := 2) (d₂ := 2)
      (p := 1) (q := 1) (by omega) hu_con (κ1 v)
    rw [hΦ_uv u v]; exact hex
  have hMain := weightOne_dimTwo_tensorFour_hodge_eq_pairings V hdim heff
  refine ⟨fun α hα ↦ ?_, fun hCon1 α hα ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := e4_transcendentalHodge_preimage toSpecE hdim hα
    rw [hMain, Submodule.mem_sup] at ht
    rcases ht with ⟨t₁, ht₁, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
    change Φ (t₁ + tensorFourSwap23 V.carrier t₂) ∈ _
    rw [map_add, hΦ_swap]
    exact Submodule.add_mem _ (h1234_alg t₁ ht₁)
      (Submodule.neg_mem _
        ((ellipticFourfoldSwap23_pullback_preserves_alg_and_coniveau toSpecE).1
          (h1234_alg t₂ ht₂)))
  · obtain ⟨t, ht, rfl⟩ := e4_transcendentalHodge_preimage toSpecE hdim hα
    rw [hMain, Submodule.mem_sup] at ht
    rcases ht with ⟨t₁, ht₁, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
    change Φ (t₁ + tensorFourSwap23 V.carrier t₂) ∈ _
    rw [map_add, hΦ_swap]
    exact Submodule.add_mem _ (h1234_con hCon1 t₁ ht₁)
      (Submodule.neg_mem _
        ((ellipticFourfoldSwap23_pullback_preserves_alg_and_coniveau toSpecE).2
          (h1234_con hCon1 t₂ ht₂)))

/-- **UNCONDITIONAL FULL CLAY HODGE THEOREM FOR THE ABELIAN 4-FOLD `E⁴`
(`ellipticCurve_fourthPower_clayHodge_unconditional`)**:
For **EVERY** smooth projective complex elliptic curve `E / Spec ℂ` satisfying `finrank ℚ H¹(E, ℚ) = 2`,
**CM OR NON-CM** (ZERO extra assumptions, `h^{4,0}(E⁴) = 1`, `b₁(E⁴) = 8`, non-uniruled,
with non-zero transcendental Hodge classes!):
`E⁴ := (E × E) × (E × E)` unconditionally satisfies the formal zero-free-field
**`SatisfiesClayHodgeConjecture 4`** conjecture!! -/
theorem ellipticCurve_fourthPower_clayHodge_unconditional {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2) :
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
    letI : SmoothOfRelativeDimension 4 toSpecE4 :=
      letI : SmoothOfRelativeDimension 2 toSpecEE :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 toSpecE4 := by
  intro toSpecEE toSpecE4
  dsimp only [toSpecEE, toSpecE4]
  let _ : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  have h4 := (surface_prod_clayHodge_iff_transcendental_algebraic
      (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE)).mpr
    (ellipticCurve_fourthPower_transcendentalHodge_mem toSpecE hdim).1
  exact (e4_cast_clayHodge
    (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE))
    (by omega : 2 + 2 = 4) _ _).mp h4

/-- Helper: The `H¹(E) ⊗ H¹(E)` Künneth component of every class in `Hdg¹(E × E)`
falls into `tensorTwoHodgeClasses (H¹(E))`. -/
private lemma e4_selfProd_hodgeOne_kunneth1_mem {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [hsmEE : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses) :
    (smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE) (toSpecY := toSpecE) 2).symm α (1 : Fin 3) ∈
      tensorTwoHodgeClasses
        (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1) := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE) (toSpecY := toSpecE) 2
  let κ1 : (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
  have hκ1C_inj : Function.Injective (LinearMap.baseChange ℂ κ1) :=
    (e4_kunneth1_inj_and_hodgePiece toSpecE).1
  have heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥ := fun r hr ↦
    e4_hodgePiece_eq_bot_of_out (d := 1) (k := 1) toSpecE hr
  have hcast := e4_cast_hdg_con_eq (fiberProdToSpecC toSpecE toSpecE)
    (by omega : 1 + 1 = 2) (p₁ := 1) (p₂ := 1) rfl
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE (α := α)
  let u : V.carrier ⊗[ℚ] V.carrier := e2.symm α (1 : Fin 3)
  have hu_hdg : κ1 u ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ (1 + 1)
      (fiberProdToSpecC toSpecE toSpecE)
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 1).hodgeClasses :=
    @kunneth_component_mem_hodgeClasses _ _ 1 1 1 toSpecE toSpecE _ _ _ _
      α (hcast.1.mpr hα) (1 : Fin 3)
  let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
  obtain ⟨τ, _, h1, h0⟩ := weightOne_dimTwo_exists_tau V heff B
  let w : Fin 2 → Complexification V.carrier := fun j ↦
    if j = 0 then complexificationMap V.carrier (B 0) +
      (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)
    else complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)
  have hw_mem : ∀ j : Fin 2, w j ∈ V.hodgePiece (j.val : ℤ) := fun j ↦ by
    match j with
    | 0 => change w 0 ∈ V.hodgePiece 0; rw [h0]; exact Submodule.subset_span rfl
    | 1 => change w 1 ∈ V.hodgePiece 1; rw [h1]; exact Submodule.subset_span rfl
  have hspan_w : ∀ z : Complexification V.carrier, ∃ c₀ c₁ : ℂ, z = c₀ • w 0 + c₁ • w 1 := by
    intro z
    have hsup : V.hodgePiece 0 ⊔ V.hodgePiece 1 = ⊤ := by
      rw [eq_top_iff, ← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        V.isInternal).2]
      refine iSup_le fun r ↦ ?_
      by_cases h0' : r = 0
      · subst h0'; exact le_sup_left
      by_cases h1' : r = 1
      · subst h1'; exact le_sup_right
      · rw [heff r (by omega)]; exact bot_le
    have hmem : z ∈ V.hodgePiece 0 ⊔ V.hodgePiece 1 := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨z₀, hz₀, z₁, hz₁, rfl⟩
    rw [h0, Submodule.mem_span_singleton] at hz₀
    rw [h1, Submodule.mem_span_singleton] at hz₁
    rcases hz₀ with ⟨c₀, rfl⟩; rcases hz₁ with ⟨c₁, rfl⟩
    exact ⟨c₀, c₁, rfl⟩
  have hdec_u : ∃ lam : Fin 2 → Fin 2 → ℂ,
      complexificationMap _ u =
        lam 0 0 • e4ExtTensor (w 0) (w 0) + lam 0 1 • e4ExtTensor (w 0) (w 1) +
        lam 1 0 • e4ExtTensor (w 1) (w 0) + lam 1 1 • e4ExtTensor (w 1) (w 1) := by
    have hall : ∀ u' : V.carrier ⊗[ℚ] V.carrier, ∃ lam : Fin 2 → Fin 2 → ℂ,
        complexificationMap _ u' =
          lam 0 0 • e4ExtTensor (w 0) (w 0) + lam 0 1 • e4ExtTensor (w 0) (w 1) +
          lam 1 0 • e4ExtTensor (w 1) (w 0) + lam 1 1 • e4ExtTensor (w 1) (w 1) := fun u' ↦ by
      induction u' using TensorProduct.inductionOn with
      | add a b ha hb =>
        rcases ha with ⟨l₁, hl₁⟩; rcases hb with ⟨l₂, hl₂⟩
        refine ⟨fun i j ↦ l₁ i j + l₂ i j, ?_⟩
        rw [map_add, hl₁, hl₂, add_smul, add_smul, add_smul, add_smul]; abel
      | tmul v₀ v₁ =>
        rcases hspan_w (complexificationMap V.carrier v₀) with ⟨a₀, b₀, h₀⟩
        rcases hspan_w (complexificationMap V.carrier v₁) with ⟨a₁, b₁, h₁⟩
        let f0 : Fin 2 → ℂ := ![a₀, b₀]
        let f1 : Fin 2 → ℂ := ![a₁, b₁]
        refine ⟨fun i j ↦ f0 i * f1 j, ?_⟩
        rw [← e4ExtTensor_complexificationMap, h₀, h₁]
        simp only [f0, f1, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
          LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
          mul_comm a₁, mul_comm b₁]
        abel
    exact hall u
  rcases hdec_u with ⟨lam, hlam⟩
  let H2 := @smoothProjective_canonicalPureHodgeStructure _ (1 + 1)
    (fiberProdToSpecC toSpecE toSpecE)
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2
  have hpiece : ∀ i j : Fin 2, LinearMap.baseChange ℂ κ1 (e4ExtTensor (w i) (w j)) ∈
      H2.hodgePiece ((i.val : ℤ) + (j.val : ℤ)) := fun i j ↦
    (e4_kunneth1_inj_and_hodgePiece toSpecE).2 (i.val : ℤ) (j.val : ℤ)
      (w i) (w j) (hw_mem i) (hw_mem j)
  let z0 : Complexification (V.carrier ⊗[ℚ] V.carrier) := lam 0 0 • e4ExtTensor (w 0) (w 0)
  let z1 : Complexification (V.carrier ⊗[ℚ] V.carrier) :=
    lam 0 1 • e4ExtTensor (w 0) (w 1) + lam 1 0 • e4ExtTensor (w 1) (w 0)
  let z2 : Complexification (V.carrier ⊗[ℚ] V.carrier) := lam 1 1 • e4ExtTensor (w 1) (w 1)
  have hz0p : LinearMap.baseChange ℂ κ1 z0 ∈ H2.hodgePiece 0 := by
    rw [map_smul]; exact Submodule.smul_mem _ _ (hpiece 0 0)
  have hz1p : LinearMap.baseChange ℂ κ1 z1 ∈ H2.hodgePiece 1 := by
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hpiece 0 1))
      (Submodule.smul_mem _ _ (hpiece 1 0))
  have hz2p : LinearMap.baseChange ℂ κ1 z2 ∈ H2.hodgePiece 2 := by
    rw [map_smul]; exact Submodule.smul_mem _ _ (hpiece 1 1)
  have hdec_eq : DirectSum.of (fun r ↦ H2.hodgePiece r) 1
        ⟨complexificationMap H2.carrier (κ1 u), hu_hdg⟩ =
      DirectSum.of (fun r ↦ H2.hodgePiece r) 0 ⟨LinearMap.baseChange ℂ κ1 z0, hz0p⟩ +
      DirectSum.of (fun r ↦ H2.hodgePiece r) 1 ⟨LinearMap.baseChange ℂ κ1 z1, hz1p⟩ +
      DirectSum.of (fun r ↦ H2.hodgePiece r) 2 ⟨LinearMap.baseChange ℂ κ1 z2, hz2p⟩ := by
    apply H2.isInternal.injective
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    have h1' : LinearMap.baseChange ℂ κ1 (complexificationMap _ u) =
        complexificationMap H2.carrier (κ1 u) := rfl
    rw [← h1', hlam]
    have hzsum : lam 0 0 • e4ExtTensor (w 0) (w 0) + lam 0 1 • e4ExtTensor (w 0) (w 1) +
        lam 1 0 • e4ExtTensor (w 1) (w 0) + lam 1 1 • e4ExtTensor (w 1) (w 1) =
        z0 + z1 + z2 := by dsimp only [z0, z1, z2]; abel
    rw [hzsum, map_add, map_add]
    rfl
  have hz00 : z0 = 0 := by
    apply hκ1C_inj; rw [map_zero]
    have h0' := congrArg (fun f ↦ (f (0 : ℤ)).val) hdec_eq
    dsimp only [DirectSum.add_apply] at h0'
    rw [DirectSum.of_eq_of_ne 1 0 _ (by decide), DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne 1 0 _ (by decide), DirectSum.of_eq_of_ne 2 0 _ (by decide),
      add_zero, add_zero] at h0'
    exact h0'.symm
  have hz20 : z2 = 0 := by
    apply hκ1C_inj; rw [map_zero]
    have h2' := congrArg (fun f ↦ (f (2 : ℤ)).val) hdec_eq
    dsimp only [DirectSum.add_apply] at h2'
    rw [DirectSum.of_eq_of_ne 1 2 _ (by decide), DirectSum.of_eq_of_ne 0 2 _ (by decide),
      DirectSum.of_eq_of_ne 1 2 _ (by decide), DirectSum.of_eq_same,
      add_zero, zero_add] at h2'
    exact h2'.symm
  change complexificationMap _ u ∈ tensorTwoHodgePiece11 V
  have hu_eq : complexificationMap _ u = z1 := by
    have hzsum : lam 0 0 • e4ExtTensor (w 0) (w 0) + lam 0 1 • e4ExtTensor (w 0) (w 1) +
        lam 1 0 • e4ExtTensor (w 1) (w 0) + lam 1 1 • e4ExtTensor (w 1) (w 1) =
        z0 + z1 + z2 := by dsimp only [z0, z1, z2]; abel
    rw [hlam, hzsum, hz00, hz20, zero_add, add_zero]
  rw [hu_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨w 0, hw_mem 0, w 1, hw_mem 1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨w 1, hw_mem 1, w 0, hw_mem 0, rfl⟩)))

/-- Helper: The correspondence action of the `H⁰(E) ⊠ H²(E)` and `H²(E) ⊠ H⁰(E)` Künneth pieces on `H¹(E)`
is zero; hence the action of a correspondence class on `H¹(E)` depends only on
its `H¹(E) ⊠ H¹(E)` component. -/
private lemma e4_selfProd_correspondence_proj1_act {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) :
    correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1) (by omega)
      (kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
        ((smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 2).symm Γ (1 : Fin 3))) v =
    correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1) (by omega) Γ v := by
  let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE) (toSpecY := toSpecE) 2
  let κ (a : Fin 3) := kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 a
  have hne1_act : ∀ (a : Fin 3), a.val ≠ 1 →
      ∀ (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) a.val ⊗[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) (2 - a.val)),
        correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1) (by omega) (κ a t) v = 0 := by
    intro a ha1 t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, correspondenceAction_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | tmul x y =>
      apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 1) (toSpecC := toSpecE)
        (k := 1) (by omega)
      ext w
      rw [map_zero, LinearMap.zero_apply,
        correspondenceAction_poincare_pairing (d := 1) (toSpecX := toSpecE) (k := 1) (by omega)]
      have hcup0 : cohomCast (by omega : (1 + 2 * 1) + (2 * 1 - 1) = 2 * (1 + 1))
          (rationalSingularCupProduct _ (1 + 2 * 1) (2 * 1 - 1)
            (rationalSingularCupProduct _ 1 (2 * 1)
              (smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
                (fiberProdFst toSpecE toSpecE) (fiberProdFst_comm toSpecE toSpecE) 1 v)
              (κ a (x ⊗ₜ[ℚ] y)))
            (smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
              (fiberProdSnd toSpecE toSpecE) (fiberProdSnd_comm toSpecE toSpecE) (2 * 1 - 1) w)) =
          0 := by
        have hv_ext : smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
            (fiberProdFst toSpecE toSpecE) (fiberProdFst_comm toSpecE toSpecE) 1 v =
            smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 1 0 v (rationalSingularCupUnit _) := by
          rw [smoothProjective_externalProd_apply]
          have h1 : smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
              (fiberProdSnd toSpecE toSpecE) (fiberProdSnd_comm toSpecE toSpecE) 0
              (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
            singularCohomologyPullback_cupUnit _
          rw [h1, rationalSingularCupProduct_one_right]
        have hw_ext : smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
            (fiberProdSnd toSpecE toSpecE) (fiberProdSnd_comm toSpecE toSpecE) 1 w =
            smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) 0 1 (rationalSingularCupUnit _) w := by
          rw [smoothProjective_externalProd_apply]
          have h1 : smoothProjective_pullback (d₁ := 1 + 1) (d₂ := 1)
              (fiberProdFst toSpecE toSpecE) (fiberProdFst_comm toSpecE toSpecE) 0
              (rationalSingularCupUnit _) = rationalSingularCupUnit _ :=
            singularCohomologyPullback_cupUnit _
          rw [h1]
          exact (rationalSingularCupProduct_one_left _ _ _).symm
        rw [hv_ext, hw_ext]
        have hstep1 := e4_externalProd_cup_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) 1 0 a.val (2 - a.val) v
          (rationalSingularCupUnit _) x y
        have hstep2 := e4_externalProd_cup_externalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE) (toSpecY := toSpecE) (1 + a.val) (0 + (2 - a.val)) 0 1
          (rationalSingularCupProduct _ 1 a.val v x)
          (rationalSingularCupProduct _ 0 (2 - a.val) (rationalSingularCupUnit _) y)
          (rationalSingularCupUnit _) w
        have haux1 : ∀ {m : ℕ} (hm : a.val + (2 - a.val) = m)
            (h1 : 1 + m = 3) (h2 : (1 + 0) + (a.val + (2 - a.val)) = 3)
            (z : RationalSingularCohomology _ (a.val + (2 - a.val))),
            cohomCast h1 (rationalSingularCupProduct _ 1 m
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 0 v (rationalSingularCupUnit _))
              (cohomCast hm z)) =
            cohomCast h2 (rationalSingularCupProduct _ (1 + 0) (a.val + (2 - a.val))
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 0 v
                (rationalSingularCupUnit _)) z) := by
          rintro _ rfl _ _ z; rfl
        have haux2 : ∀ {s : ℕ} (hs : s = (1 + a.val) + (0 + (2 - a.val)))
            (h1 : s + 1 = 4) (h2 : ((1 + a.val) + (0 + (2 - a.val))) + (0 + 1) = 4)
            (z : RationalSingularCohomology _ s),
            cohomCast h1 (rationalSingularCupProduct _ s 1 z
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 0 1 (rationalSingularCupUnit _) w)) =
            cohomCast h2 (rationalSingularCupProduct _ ((1 + a.val) + (0 + (2 - a.val))) (0 + 1)
              (cohomCast hs z)
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 0 1 (rationalSingularCupUnit _) w)) := by
          rintro _ rfl _ _ z; rfl
        have hstep1' : cohomCast (by omega : 1 + 2 * 1 = (1 + a.val) + (0 + (2 - a.val)))
            (rationalSingularCupProduct _ 1 (2 * 1)
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 1 0 v (rationalSingularCupUnit _))
              (κ a (x ⊗ₜ[ℚ] y))) =
            ((-1 : ℚ) ^ (0 * a.val)) • smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE) (toSpecY := toSpecE) (1 + a.val) (0 + (2 - a.val))
              (rationalSingularCupProduct _ 1 a.val v x)
              (rationalSingularCupProduct _ 0 (2 - a.val) (rationalSingularCupUnit _) y) := by
          dsimp only [κ, kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
            LinearEquiv.coe_toLinearMap]
          rw [cohomCastEquiv_apply]
          have h1' := congrArg (cohomCast (by omega : 3 = (1 + a.val) + (0 + (2 - a.val))))
            (haux1 (by omega : a.val + (2 - a.val) = 2 * 1) rfl (by omega)
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) a.val (2 - a.val) x y))
          rw [cohomCast_comp, cohomCast_comp] at h1'
          exact h1'.trans hstep1
        rw [haux2 (by omega) _ (by omega), hstep1', map_smul, LinearMap.smul_apply, map_smul]
        have haux3 : cohomCast (by omega : ((1 + a.val) + (0 + (2 - a.val))) + (0 + 1) = 4)
            (rationalSingularCupProduct _ ((1 + a.val) + (0 + (2 - a.val))) (0 + 1)
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) (1 + a.val) (0 + (2 - a.val))
                (rationalSingularCupProduct _ 1 a.val v x)
                (rationalSingularCupProduct _ 0 (2 - a.val) (rationalSingularCupUnit _) y))
              (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE) (toSpecY := toSpecE) 0 1 (rationalSingularCupUnit _) w)) =
            cohomCast (by omega : ((1 + a.val) + 0) + ((0 + (2 - a.val)) + 1) = 4)
              (cohomCast (by omega : ((1 + a.val) + (0 + (2 - a.val))) + (0 + 1) =
                  ((1 + a.val) + 0) + ((0 + (2 - a.val)) + 1))
                (rationalSingularCupProduct _ ((1 + a.val) + (0 + (2 - a.val))) (0 + 1)
                  (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                    (toSpecX := toSpecE) (toSpecY := toSpecE) (1 + a.val) (0 + (2 - a.val))
                    (rationalSingularCupProduct _ 1 a.val v x)
                    (rationalSingularCupProduct _ 0 (2 - a.val) (rationalSingularCupUnit _) y))
                  (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                    (toSpecX := toSpecE) (toSpecY := toSpecE) 0 1
                    (rationalSingularCupUnit _) w))) := by
          rw [cohomCast_comp]
        rw [haux3, hstep2]
        rcases lt_or_gt_of_ne ha1 with hlt | hgt
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
            (toSpecC := toSpecE) (m := (0 + (2 - a.val)) + 1) (by omega)
          rw [hsub.elim (rationalSingularCupProduct _ (0 + (2 - a.val)) 1 _ w) 0,
            map_zero, smul_zero, map_zero, smul_zero]
        · have hsub := smoothProjective_cohomology_subsingleton_of_gt (d := 1)
            (toSpecC := toSpecE) (m := (1 + a.val) + 0) (by omega)
          rw [hsub.elim (rationalSingularCupProduct _ (1 + a.val) 0 _ _) 0,
            map_zero, LinearMap.zero_apply, smul_zero, map_zero, smul_zero]
      rw [hcup0, map_zero]
  have hsum : Γ = κ 0 (e2.symm Γ 0) + κ 1 (e2.symm Γ 1) + κ 2 (e2.symm Γ 2) := by
    have h := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 Γ
    rwa [Fin.sum_univ_three] at h
  conv_rhs => rw [hsum]
  rw [correspondenceAction_add, correspondenceAction_add, LinearMap.add_apply,
    LinearMap.add_apply, hne1_act 0 (by decide), hne1_act 2 (by decide), zero_add, add_zero]

/-- **ELLIPTIC SURFACE `E × E` CONIVEAU-1 CLOSURE
(`ellipticCurve_selfProd_hodgeOne_le_coniveauOne_of_nonCM_or_end`)**:
For every elliptic curve `E`:
- IF `E` is non-CM (`finrank ℚ (tensorTwoHodgeClasses H¹(E)) ≤ 1`), OR
- there exists a non-scalar endomorphism `φ : E ⟶ E` on `H¹(E)` (a CM endomorphism!):
`Hdg¹(E × E) ≤ smoothConiveauSubspace 1 2 1 (E × E)` holds **UNCONDITIONALLY**! -/
theorem ellipticCurve_selfProd_hodgeOne_le_coniveauOne_of_nonCM_or_end {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [hsmEE : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCase :
      Module.finrank ℚ (tensorTwoHodgeClasses
        (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1)) ≤ 1 ∨
      ∃ (φ : E ⟶ E) (hφ : φ ≫ toSpecE = toSpecE),
        ¬ ∃ q : ℚ, ∀ v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1,
          smoothProjective_pullback (d₁ := 1) (d₂ := 1) φ hφ 1 v = q • v) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
      smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
  have _ : Module.Finite ℚ V.carrier :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) 1
  let e2 := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE) (toSpecY := toSpecE) 2
  let κ (a : Fin 3) := kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 a
  let κ1 : (V.carrier ⊗[ℚ] V.carrier) →ₗ[ℚ]
      RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2 :=
    kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 (1 : Fin 3)
  let W1 : Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2) :=
    (tensorTwoHodgeClasses V).map κ1
  have heff : ∀ r : ℤ, r < 0 ∨ 1 < r → V.hodgePiece r = ⊥ := fun r hr ↦
    e4_hodgePiece_eq_bot_of_out (d := 1) (k := 1) toSpecE hr
  have hcast := fun (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2) ↦
    e4_cast_hdg_con_eq (fiberProdToSpecC toSpecE toSpecE)
      (by omega : 1 + 1 = 2) (p₁ := 1) (p₂ := 1) rfl
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hsmEE (α := α)
  have hcomp1_mem : ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses,
      κ1 (e2.symm α 1) ∈ W1 :=
    fun α hα ↦ ⟨e2.symm α 1, e4_selfProd_hodgeOne_kunneth1_mem toSpecE hdim hα, rfl⟩
  have hproj1_con : ∀ Γ ∈ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE),
      κ1 (e2.symm Γ 1) ∈ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) := by
    intro Γ hΓ
    have hsum : Γ = κ 0 (e2.symm Γ 0) + κ1 (e2.symm Γ 1) + κ 2 (e2.symm Γ 2) := by
      have h := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 Γ
      rwa [Fin.sum_univ_three] at h
    have h02 := curve_selfProd_H0_H2_and_H2_H0_mem toSpecE (e2.symm Γ 0) (e2.symm Γ 2)
    have heq : κ1 (e2.symm Γ 1) = Γ - κ 0 (e2.symm Γ 0) - κ 2 (e2.symm Γ 2) := by
      generalize e2.symm Γ 0 = t0 at hsum ⊢
      generalize e2.symm Γ 1 = t1 at hsum ⊢
      generalize e2.symm Γ 2 = t2 at hsum ⊢
      rw [hsum]; abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hΓ h02.1.2) h02.2.2
  have hW1_le : W1 ≤ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) := by
    have hdiag_raw := morphismGraphClass_mem_algebraic_and_coniveauOne (d := 1) (by omega)
      toSpecE toSpecE (𝟙 E) (Category.id_comp toSpecE)
    have hdiag_mem : morphismGraphClass (d := 1) toSpecE toSpecE (𝟙 E) (Category.id_comp toSpecE) ∈
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) :=
      (hcast _).2.2.mp hdiag_raw.2
    have hdiag_hdg : morphismGraphClass (d := 1) toSpecE toSpecE (𝟙 E) (Category.id_comp toSpecE) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses :=
      (hcast _).1.mp (@canonicalAlgebraicClasses_le_hodgeClasses _ (1 + 1)
        (fiberProdToSpecC toSpecE toSpecE)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 1 _ hdiag_raw.1)
    let δ := κ1 (e2.symm (diagonalClass (d := 1) toSpecE) 1)
    have hδ_W1 : δ ∈ W1 := hcomp1_mem _ hdiag_hdg
    have hδ_con : δ ∈ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) :=
      hproj1_con _ hdiag_mem
    have hδ_act : ∀ v, correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1) (by omega)
        δ v = v := fun v ↦
      (e4_selfProd_correspondence_proj1_act toSpecE (diagonalClass (d := 1) toSpecE) v).trans
        (diagonalClass_correspondenceAction_eq_id (d := 1) (toSpecX := toSpecE) (k := 1)
          (by omega) v)
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hne_V : (⊤ : Submodule ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) ≠ ⊥ := by
        intro hbot
        have := congrArg (fun M : Submodule ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) ↦
          Module.finrank ℚ M) hbot
        rw [finrank_top, finrank_bot, hdim] at this; omega
      obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_V
      have hact := hδ_act v
      rw [h0, correspondenceAction_zero, LinearMap.zero_apply] at hact
      exact hv0 hact.symm
    have _ : Module.Finite ℚ (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE toSpecE))) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 2
    rcases hCase with hDim1 | ⟨φ, hφ, hNonScalar⟩
    · have hdimW1 : Module.finrank ℚ W1 ≤ 1 := by
        have h := Submodule.finrank_map_le κ1 (tensorTwoHodgeClasses V)
        dsimp only [W1, V] at h ⊢
        omega
      have hspan : Submodule.span ℚ {δ} = W1 :=
        Submodule.eq_of_le_of_finrank_le
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hδ_W1))
          (by rw [finrank_span_singleton hδ_ne]; exact hdimW1)
      rw [← hspan]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hδ_con)
    · have hφ_mem := morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 1) (by omega)
        toSpecE toSpecE φ hφ
      let γ := κ1 (e2.symm (morphismTransposeGraphClass (d := 1) toSpecE toSpecE φ hφ) 1)
      have hγ_W1 : γ ∈ W1 := hcomp1_mem _
        ((hcast _).1.mp (@canonicalAlgebraicClasses_le_hodgeClasses _ (1 + 1)
          (fiberProdToSpecC toSpecE toSpecE)
          (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 1 _ hφ_mem.1))
      have hγ_con : γ ∈ smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE) :=
        hproj1_con _ ((hcast _).2.2.mp hφ_mem.2)
      have hγ_act : ∀ v, correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1) (by omega)
          γ v = smoothProjective_pullback (d₁ := 1) (d₂ := 1) φ hφ 1 v := fun v ↦
        (e4_selfProd_correspondence_proj1_act toSpecE
          (morphismTransposeGraphClass (d := 1) toSpecE toSpecE φ hφ) v).trans
          (morphismTransposeGraphClass_correspondenceAction_eq_pullback (d := 1) (k := 1)
            toSpecE (by omega) φ hφ v)
      have hlin : LinearIndependent ℚ ![δ, γ] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_two] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hact0 : ∀ v, c 0 • v +
            c 1 • smoothProjective_pullback (d₁ := 1) (d₂ := 1) φ hφ 1 v = 0 := fun v ↦ by
          have h := congrArg (fun Γ ↦ correspondenceAction (d := 1) (toSpecX := toSpecE) (k := 1)
            (by omega) Γ v) hc
          rw [correspondenceAction_add, correspondenceAction_smul, correspondenceAction_smul,
            correspondenceAction_zero, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, LinearMap.zero_apply, hδ_act, hγ_act] at h
          exact h
        have hc1 : c 1 = 0 := by
          by_contra hc1ne
          apply hNonScalar
          refine ⟨-(c 1)⁻¹ * c 0, fun v ↦ ?_⟩
          have h1 := congrArg ((c 1)⁻¹ • ·) (hact0 v)
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc1ne, one_smul, smul_zero] at h1
          rw [neg_mul, neg_smul]
          exact eq_neg_of_add_eq_zero_right h1
        have hc0 : c 0 = 0 := by
          by_contra hc0ne
          have hne_V : (⊤ : Submodule ℚ
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1)) ≠ ⊥ := by
            intro hbot
            have := congrArg (fun M : Submodule ℚ
                (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) ↦
              Module.finrank ℚ M) hbot
            rw [finrank_top, finrank_bot, hdim] at this; omega
          obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_V
          have h := hact0 v
          rw [hc1, zero_smul, add_zero] at h
          exact hv0 ((smul_eq_zero.mp h).resolve_left hc0ne)
        intro i; fin_cases i <;> assumption
      have hdimW1 : Module.finrank ℚ W1 ≤ 2 := by
        refine le_trans (Submodule.finrank_map_le κ1 (tensorTwoHodgeClasses V)) ?_
        let B := Module.finBasisOfFinrankEq ℚ V.carrier hdim
        obtain ⟨τ, _, h1, h0⟩ := weightOne_dimTwo_exists_tau V heff B
        let w₁ := complexificationMap V.carrier (B 0) + τ • complexificationMap V.carrier (B 1)
        let w₀ := complexificationMap V.carrier (B 0) +
          (starRingEnd ℂ τ) • complexificationMap V.carrier (B 1)
        have hle2 : complexifySubmodule (tensorTwoHodgeClasses V) ≤
            Submodule.span ℂ {e4ExtTensor w₁ w₀, e4ExtTensor w₀ w₁} := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨u, hu, rfl⟩
          have hu' : complexificationMap _ u ∈ tensorTwoHodgePiece11 V := hu
          refine Submodule.span_induction (p := fun z _ ↦
              z ∈ Submodule.span ℂ {e4ExtTensor w₁ w₀, e4ExtTensor w₀ w₁}) ?_
            (Submodule.zero_mem _) (fun _ _ _ _ a b ↦ Submodule.add_mem _ a b)
            (fun s _ _ a ↦ Submodule.smul_mem _ s a) hu'
          rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
          · rw [h1, Submodule.mem_span_singleton] at hx
            rw [h0, Submodule.mem_span_singleton] at hy
            rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
            simp only [map_smul, LinearMap.smul_apply]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert _ _)))
          · rw [h0, Submodule.mem_span_singleton] at hx
            rw [h1, Submodule.mem_span_singleton] at hy
            rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
            simp only [map_smul, LinearMap.smul_apply]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        have : Module.Finite ℚ (V.carrier ⊗[ℚ] V.carrier) := inferInstance
        have hCdim : Module.finrank ℂ (complexifySubmodule (tensorTwoHodgeClasses V)) ≤ 2 := by
          refine le_trans (Submodule.finrank_mono hle2) ?_
          refine le_trans (finrank_span_le_card ({e4ExtTensor w₁ w₀, e4ExtTensor w₀ w₁} : Set _)) ?_
          have hc : ({e4ExtTensor w₁ w₀, e4ExtTensor w₀ w₁} : Finset _).card ≤ 2 :=
            Finset.card_le_two
          simpa using hc
        let U := tensorTwoHodgeClasses V
        let bU := Module.finBasis ℚ U
        have hlinC : LinearIndependent ℂ (fun i ↦ complexificationMap _ (bU i).val) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hretr : ∀ π : ℂ →ₗ[ℚ] ℚ, ∑ i, (π (c i)) • (bU i).val = 0 := fun π ↦ by
            have h := congrArg (complexificationRetract π) hc
            rw [map_sum, map_zero] at h
            refine Eq.trans ?_ h
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsm : c i • complexificationMap _ (bU i).val = c i ⊗ₜ[ℚ] (bU i).val := by
              change c i • ((1 : ℂ) ⊗ₜ[ℚ] _) = _
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hsm]; rfl
          have hπ0 : ∀ (π : ℂ →ₗ[ℚ] ℚ) (i : Fin (Module.finrank ℚ U)), π (c i) = 0 := by
            intro π
            have hsub : ∑ i, (π (c i)) • bU i = 0 := Subtype.ext (by simpa using hretr π)
            exact Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsub
          intro i
          by_contra hci
          have hinj : LinearMap.ker (LinearMap.toSpanSingleton ℚ ℂ (c i)) = ⊥ := by
            rw [LinearMap.ker_eq_bot]
            intro q₁ q₂ hq
            have h1' : (q₁ : ℂ) * c i = (q₂ : ℂ) * c i := by simpa [Rat.smul_def] using hq
            exact Rat.cast_injective (mul_right_cancel₀ hci h1')
          obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
          have h1' : π (c i) = 1 := by
            have h := LinearMap.congr_fun hπ (1 : ℚ)
            simpa using h
          exact one_ne_zero (h1'.symm.trans (hπ0 π i))
        have hle_fin : Module.finrank ℚ U ≤ Module.finrank ℂ (complexifySubmodule U) := by
          have hlinSub : LinearIndependent ℂ (fun i : Fin (Module.finrank ℚ U) ↦
              (⟨complexificationMap _ (bU i).val,
                complexificationMap_mem_complexifySubmodule (bU i).prop⟩ :
                complexifySubmodule U)) := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            have hval : ∑ i, c i • complexificationMap _ (bU i).val = 0 := by
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using
                congrArg Subtype.val hc
            exact Fintype.linearIndependent_iff.mp hlinC c hval
          have hcard := hlinSub.fintype_card_le_finrank
          simpa using hcard
        exact le_trans hle_fin hCdim
      have hspan_le : Submodule.span ℚ (Set.range ![δ, γ]) ≤ W1 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      have hspan_eq : Submodule.span ℚ (Set.range ![δ, γ]) = W1 :=
        Submodule.eq_of_le_of_finrank_le hspan_le
          (by rw [finrank_span_eq_card hlin, Fintype.card_fin]; exact hdimW1)
      rw [← hspan_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  intro α hα
  have hsum : α = κ 0 (e2.symm α 0) + κ1 (e2.symm α 1) + κ 2 (e2.symm α 2) := by
    have h := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE toSpecE 2 α
    rwa [Fin.sum_univ_three] at h
  have h02 := curve_selfProd_H0_H2_and_H2_H0_mem toSpecE (e2.symm α 0) (e2.symm α 2)
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _ h02.1.2 (hW1_le (hcomp1_mem α hα))) h02.2.2

/-- Helper: Transporting `Hdg^p ≤ N^c_sm` along a dimension equality `a = b`. -/
private lemma e4_hodge_le_coniveau_cast_dim {X : Scheme.{u}} {a b c p : ℕ} (hab : a = b)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension a toSpecX] [SmoothOfRelativeDimension b toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (h : (smoothProjective_canonicalPureHodgeStructureEven (d := a)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c a p toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := b)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c b p toSpecX := by
  subst hab; exact h

/-- **COLLAPSE `DefectAlgebra(E⁴, e) = 0` ON THE ABELIAN 4-FOLD `E⁴`
(`ellipticCurve_fourthPower_geometric_defectAlgebra_zero`)**:
For every non-CM elliptic curve `E` and every CM elliptic curve `E` with a non-scalar endomorphism (in
general, every `E` satisfying `Hdg¹(E × E) ≤ N¹_sm H²(E × E)`), on **EVERY** embedding `e`
the 2-layer `DefectAlgebra(E⁴, e)` collapses completely:
`e_Ph = 0`, `z_Ph = 0`, `e_br = 0`, `P = ⊥`, `tr(e_Ph) = 0`, `R = ⊤`, `e_ind = 0`, `e_alg = 1`! -/
theorem ellipticCurve_fourthPower_geometric_defectAlgebra_zero {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
      smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (e : ProjectiveEmbedding
      (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE))) :
    letI : SmoothOfRelativeDimension (2 * 2)
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    let A := geometricConiveauStarAlgebra (m := 2) e
    let I_alg := primConiveauAlgRightIdeal (m := 2) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
    let eInd := A.coniveauIdempotent - eAlg
    A.phantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent = 0 ∧
    A.phantomSector = ⊥ ∧
    A.hdgTr A.phantomIdempotent = 0 ∧
    A.rightIdeal = ⊤ ∧
    eInd = 0 ∧
    eAlg = 1 := by
  intro A I_alg eAlg eInd
  have hCon4' : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE)) 2).hodgeClasses ≤
      smoothConiveauSubspace 1 (2 + 2) 2
        (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE)) := by
    intro (α : RationalSingularCohomology (TopCat.of (ComplexPoints
      (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE)))) 4) hα
    have hd := surface_prod_hodge_decomp_transcendental
      (fiberProdToSpecC toSpecE toSpecE) (fiberProdToSpecC toSpecE toSpecE) hα
    have htr_con := (ellipticCurve_fourthPower_transcendentalHodge_mem toSpecE hdim).2 hCon1 hd.1
    have hsum : α = (α - surfaceProdTranscendentalProj (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE) α) +
        surfaceProdTranscendentalProj (fiberProdToSpecC toSpecE toSpecE)
          (fiberProdToSpecC toSpecE toSpecE) α := by abel
    rw [hsum]
    exact Submodule.add_mem _ (hd.2.2 hCon1) htr_con
  have hCon4 := @e4_hodge_le_coniveau_cast_dim _ (2 + 2) (2 * 2) 1 2 rfl _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ hCon4'
  have h0 := @geometric_defectAlgebra_zero_of_hodge_le_coniveauOne _ 2 _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e hCon4
  have h2 := @geometric_twoLayer_fourfold_ind_eq_zero _ _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e
  have heAlg1 : eAlg = 1 := by
    have hsum := h2.2.2.2
    rwa [h0.1, add_zero] at hsum
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, h2.2.1, heAlg1⟩

/-- **UNCONDITIONAL FULL CLAY HODGE FOR `E⁴ × ℙ^r` IN ALL DIMENSIONS
(`ellipticCurve_fourthPower_prod_projSpace_clayHodge`)**:
For every elliptic curve `E` (CM or non-CM!) and every `r : ℕ`, the `(4 + r)`-dimensional `E⁴ × ℙ^r`
(`d = 4, 5, 6, 7, ...`) unconditionally satisfies full `SatisfiesClayHodgeConjecture (4 + r)`! -/
theorem ellipticCurve_fourthPower_prod_projSpace_clayHodge {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (r : ℕ) :
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
    letI : SmoothOfRelativeDimension 4 toSpecE4 :=
      letI : SmoothOfRelativeDimension 2 toSpecEE :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture (4 + r)
      (fiberProdToSpecC toSpecE4 (projSpaceToSpecC.{u} r)) := by
  intro toSpecEE toSpecE4
  let _ : SmoothOfRelativeDimension 2 toSpecEE :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 4 toSpecE4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  exact prod_projSpace_clayHodge_of_base (d_B := 4) toSpecE4 r
    (ellipticCurve_fourthPower_clayHodge_unconditional toSpecE hdim)

/-- **BIRATIONAL `E⁴` / `E⁴ × ℙ¹` BLOWUP CHAINS AND 6-FOLD `E⁴`-CENTER BLOWUP
(`ellipticCurve_fourthPower_birational_and_sixfold_blowup`)**:
For every elliptic curve `E` (CM or non-CM!):
1. **EVERY** 4-fold birationally connected to `E⁴` via a finite `SmoothBlowupChain4` satisfies full Clay Hodge,
2. **EVERY** 5-fold birationally connected to `E⁴ × ℙ¹` via a finite `SmoothBlowupChain5` satisfies
   full Clay Hodge,
3. `E⁴` is unconditionally a 6-fold `DimLeThreeOrClayFourfoldCenter` blowup center! -/
theorem ellipticCurve_fourthPower_birational_and_sixfold_blowup {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2) :
    let toSpecEE := fiberProdToSpecC toSpecE toSpecE
    let toSpecE4 := fiberProdToSpecC toSpecEE toSpecEE
    letI : SmoothOfRelativeDimension 4 toSpecE4 :=
      letI : SmoothOfRelativeDimension 2 toSpecEE :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChain4 X toSpecX _ toSpecE4 →
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX],
      letI : SmoothOfRelativeDimension 5 (fiberProdToSpecC toSpecE4 (projSpaceToSpecC.{u} 1)) :=
        inferInstanceAs (SmoothOfRelativeDimension (4 + 1) _)
      SmoothBlowupChain5 X toSpecX _ (fiberProdToSpecC toSpecE4 (projSpaceToSpecC.{u} 1)) →
      SatisfiesClayHodgeConjecture 5 toSpecX) ∧
    DimLeThreeOrClayFourfoldCenter _ 4 toSpecE4 := by
  intro toSpecEE toSpecE4
  let _ : SmoothOfRelativeDimension 2 toSpecEE :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
  let _ : SmoothOfRelativeDimension 4 toSpecE4 :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hE4 := ellipticCurve_fourthPower_clayHodge_unconditional toSpecE hdim
  refine ⟨fun X toSpecX _ _ hChain4 ↦ fourfold_clayHodge_of_smoothBlowupChain4 hChain4 hE4,
    fun X toSpecX _ _ hChain5 ↦ ?_, Or.inr ⟨rfl, hE4⟩⟩
  let _ : SmoothOfRelativeDimension 5 (fiberProdToSpecC toSpecE4 (projSpaceToSpecC.{u} 1)) :=
    inferInstanceAs (SmoothOfRelativeDimension (4 + 1) _)
  exact fivefold_clayHodge_of_smoothBlowupChain5 hChain5
    (ellipticCurve_fourthPower_prod_projSpace_clayHodge toSpecE hdim 1)

end EllipticFourthPowerClayHodge

end HodgeConjecture.Research
