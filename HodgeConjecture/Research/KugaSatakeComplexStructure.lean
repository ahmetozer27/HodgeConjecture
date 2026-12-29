/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.KugaSatakeBridge
public import HodgeConjecture.Foundations.LinearKahler
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Track 1: Even Clifford Functoriality (`Cl⁺`) & Kuga–Satake Weight-1 Complex Structure (`J_KS`)

This file builds the heart of the **Kuga–Satake construction** inside Lean 4:
1. **Even Clifford Subalgebra Functoriality (`cliffordMap_mem_even`, `evenCliffordMapOfIsometry`,
   `evenCliffordEquivOfHodgeIsometry`)**:
   Every Hodge isometry `f : (V, Q) → (W, Q')` preserves the even Clifford subalgebra `Cl⁺`
   (proved via `CliffordAlgebra.even_induction`), inducing canonical `ℚ`-algebra homomorphisms
   `Cl⁺(V) →ₐ[ℚ] Cl⁺(W)` and automorphisms `Cl⁺(V) ≃ₐ[ℚ] Cl⁺(V)` — transporting our Track 3
   arbitrary-degree RM doubling isometries `U(φ)` directly onto `Cl⁺(V ⊕ V)`!
2. **Explicit Kuga–Satake Complex Structure `J_KS` (`KugaSatakePlane`, `kugaSatakeJ`,
   `kugaSatakeJ_sq_neg_one`, `kugaSatakeAlmostComplex`)**:
   Given an orthogonal unit 2-plane `(e₁, e₂)` in a polarized weight-2 Hodge structure `(V, Q)`
   (`Q(e₁, e₂) = 0`, `Q(e₁, e₁) * Q(e₂, e₂) = 1`), the bivector `J_KS := ι(e₁) * ι(e₂) ∈ Cl⁺(V)`
   satisfies **`J_KS² = -1`**, making left multiplication `L_{J_KS}` an explicit
   **`AlmostComplexStructure` on `Cl⁺(V)`** (hence splitting `Cl⁺(V)_ℂ = H^{1,0} ⊕ H^{0,1}`!).
3. **Satake–Deligne Right-Action Commutation (`kugaSatakeJ_comm_rightMul`)**:
   Every right multiplication `R_a(x) = x * a` (`a ∈ Cl⁺(V)`) commutes with `L_{J_KS}`, proving
   that `(Cl⁺(V))ᵒᵖ` acts by complex-linear endomorphisms of the Kuga–Satake weight-1 structure!
4. **Isometry Compatibility (`evenCliffordEquiv_comm_kugaSatakeJ`)**:
   Any Hodge isometry `f` fixing the bivector `ι(e₁) * ι(e₂)` induces an automorphism `Cl⁺(f)`
   commuting with `L_{J_KS}` (hence preserving the Kuga–Satake weight-1 Hodge decomposition!).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.ComplexGeometry

-- === SECTION 1: Hodge Isometry Functoriality on the Even Clifford Subalgebra (Cl⁺) ===

/-- Every Hodge isometry `f : V → W` maps the even Clifford subalgebra `Cl⁺(V)` into `Cl⁺(W)`. -/
theorem cliffordMap_mem_even {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) {x : PolarizedClifford V}
    (hx : x ∈ PolarizedEvenClifford V) :
    cliffordMapOfHodgeIsometry f hf x ∈ PolarizedEvenClifford W := by
  change x ∈ CliffordAlgebra.evenOdd (polarizedQuadraticForm V) 0 at hx
  change cliffordMapOfHodgeIsometry f hf x ∈
    CliffordAlgebra.evenOdd (polarizedQuadraticForm W) 0
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (PolarizedEvenClifford W).algebraMap_mem r
  | add x y _hx _hy ihx ihy =>
    rw [map_add]
    exact (PolarizedEvenClifford W).add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _hx ihx =>
    rw [map_mul, map_mul, cliffordMapOfHodgeIsometry_ι, cliffordMapOfHodgeIsometry_ι]
    have hpair :
        CliffordAlgebra.ι (polarizedQuadraticForm W) (f.toLinearMap m₁) *
          CliffordAlgebra.ι (polarizedQuadraticForm W) (f.toLinearMap m₂) ∈
            CliffordAlgebra.evenOdd (polarizedQuadraticForm W) 0 :=
      CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _
    exact (PolarizedEvenClifford W).mul_mem hpair ihx

/-- Restriction of `Cl(f)` to the **even Clifford algebra** `Cl⁺(f) : Cl⁺(V) →ₐ[ℚ] Cl⁺(W)`. -/
def evenCliffordMapOfHodgeIsometry {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    PolarizedEvenClifford V →ₐ[ℚ] PolarizedEvenClifford W where
  toFun x := ⟨cliffordMapOfHodgeIsometry f hf x.val, cliffordMap_mem_even f hf x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  commutes' r := Subtype.ext ((cliffordMapOfHodgeIsometry f hf).commutes r)

/-- Every finite-dimensional self Hodge isometry `f : V → V` induces a `ℚ`-algebra
**automorphism** of the even Clifford subalgebra `Cl⁺(f) : Cl⁺(V) ≃ₐ[ℚ] Cl⁺(V)`! -/
def evenCliffordEquivOfHodgeIsometry {k : ℤ} {V : PolarizedHodgeStructure k}
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    PolarizedEvenClifford V ≃ₐ[ℚ] PolarizedEvenClifford V := by
  have hbij := isHodgeIsometry_bijective f hf
  let fInv : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure := f.invOfBijective hbij
  have hfInv_iso : IsHodgeIsometry (V := V) (W := V) fInv := by
    intro u v
    have hu : f.toLinearMap (fInv.toLinearMap u) = u :=
      (LinearEquiv.ofBijective f.toLinearMap hbij).apply_symm_apply u
    have hv : f.toLinearMap (fInv.toLinearMap v) = v :=
      (LinearEquiv.ofBijective f.toLinearMap hbij).apply_symm_apply v
    have h := hf (fInv.toLinearMap u) (fInv.toLinearMap v)
    rw [hu, hv] at h
    exact h.symm
  refine AlgEquiv.ofAlgHom
    (evenCliffordMapOfHodgeIsometry f hf)
    (evenCliffordMapOfHodgeIsometry fInv hfInv_iso) ?_ ?_
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    change (cliffordMapOfHodgeIsometry f hf) ((cliffordMapOfHodgeIsometry fInv hfInv_iso) x.val) =
      x.val
    rw [← AlgHom.comp_apply, cliffordMapOfHodgeIsometry, cliffordMapOfHodgeIsometry,
      CliffordAlgebra.map_comp_map]
    have hid : (hodgeIsometryToQuadIsometry f hf).comp
        (hodgeIsometryToQuadIsometry fInv hfInv_iso) =
        QuadraticMap.Isometry.id (polarizedQuadraticForm V) := by
      ext v
      exact (LinearEquiv.ofBijective f.toLinearMap hbij).apply_symm_apply v
    rw [hid, CliffordAlgebra.map_id, AlgHom.id_apply]
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    change (cliffordMapOfHodgeIsometry fInv hfInv_iso) ((cliffordMapOfHodgeIsometry f hf) x.val) =
      x.val
    rw [← AlgHom.comp_apply, cliffordMapOfHodgeIsometry, cliffordMapOfHodgeIsometry,
      CliffordAlgebra.map_comp_map]
    have hid : (hodgeIsometryToQuadIsometry fInv hfInv_iso).comp
        (hodgeIsometryToQuadIsometry f hf) =
        QuadraticMap.Isometry.id (polarizedQuadraticForm V) := by
      ext v
      exact (LinearEquiv.ofBijective f.toLinearMap hbij).symm_apply_apply v
    rw [hid, CliffordAlgebra.map_id, AlgHom.id_apply]

/-- **Track 1 × Track 3 Transport onto `Cl⁺(V ⊕ V)`**:
Every Hodge endomorphism `φ ∈ End_HS(V)` (for ANY degree-`m` RM K3 surface!) lifts to a canonical
`ℚ`-algebra **automorphism of the even Clifford algebra** `Cl⁺(V ⊕ V) ≃ₐ[ℚ] Cl⁺(V ⊕ V)`! -/
theorem hodgeEnd_lifts_to_evenClifford_aut {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    ∃ (U : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure)
      (Ψ : PolarizedEvenClifford (polarizedDirectSum V V) ≃ₐ[ℚ]
        PolarizedEvenClifford (polarizedDirectSum V V)),
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism U) ∧
      (1 + U) * (1 + skewDouble V φ) =
        (2 : ℚ) • (1 : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure) ∧
      ∀ (x y : (polarizedDirectSum V V).toPureHodgeStructure.carrier),
        (Ψ ⟨CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) x *
            CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) y,
            CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ x y⟩).val =
          CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) (U.val x) *
          CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) (U.val y) := by
  obtain ⟨U, hUiso, hUeq, _⟩ := universal_doubling_isometry_lift V φ
  let Ψ := evenCliffordEquivOfHodgeIsometry (hodgeEndToMorphism U) hUiso
  refine ⟨U, Ψ, hUiso, hUeq, fun x y ↦ ?_⟩
  change cliffordMapOfHodgeIsometry (hodgeEndToMorphism U) hUiso
    (CliffordAlgebra.ι _ x * CliffordAlgebra.ι _ y) = _
  rw [map_mul, cliffordMapOfHodgeIsometry_ι, cliffordMapOfHodgeIsometry_ι]
  rfl

-- === SECTION 2: Kuga–Satake Complex Structure (J_KS² = -1) and Weight-1 Decomposition ===

/-- An oriented **Kuga–Satake orthogonal 2-plane** `(e₁, e₂)` inside a symmetric polarized pure
Hodge structure `(V, Q)` (modeling the `2`-plane `H^{2,0} ⊕ H^{0,2}` of a K3 surface):
`Q(e₁, e₂) = 0`, `Q(e₂, e₁) = 0`, and `Q(e₁, e₁) * Q(e₂, e₂) = 1`. -/
structure KugaSatakePlane {k : ℤ} (V : PolarizedHodgeStructure k) where
  /-- First orthogonal basis vector `e₁`. -/
  e₁ : V.toPureHodgeStructure.carrier
  /-- Second orthogonal basis vector `e₂`. -/
  e₂ : V.toPureHodgeStructure.carrier
  /-- Orthogonality `Q(e₁, e₂) = 0`. -/
  ortho₁₂ : V.polarization.form e₁ e₂ = 0
  /-- Orthogonality `Q(e₂, e₁) = 0`. -/
  ortho₂₁ : V.polarization.form e₂ e₁ = 0
  /-- Unit norm product `Q(e₁, e₁) * Q(e₂, e₂) = 1` (covers both `(+, +)` and `(-, -)` signs!). -/
  norm_prod : V.polarization.form e₁ e₁ * V.polarization.form e₂ e₂ = 1

/-- The **Kuga–Satake bivector** `J_KS := ι(e₁) * ι(e₂) ∈ Cl⁺(V, q_V)`. -/
def kugaSatakeBivector {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) : PolarizedEvenClifford V :=
  ⟨CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
    CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂,
   CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ P.e₁ P.e₂⟩

/-- **Fundamental Kuga–Satake Identity (`J_KS² = -1`)**:
In the even Clifford algebra `Cl⁺(V, q_V)`, the bivector `J_KS = ι(e₁) * ι(e₂)` of any orthogonal
unit 2-plane satisfies `J_KS * J_KS = -1`! -/
theorem kugaSatakeBivector_sq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    kugaSatakeBivector P * kugaSatakeBivector P = -1 := by
  apply Subtype.ext
  change (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
      CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂) *
    (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
      CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂) = -1
  have hanti :
      CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂ *
        CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ =
      -(CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂) := by
    have hpolar :=
      CliffordAlgebra.ι_mul_ι_add_swap (Q := polarizedQuadraticForm V) P.e₁ P.e₂
    have hzero : QuadraticMap.polar (polarizedQuadraticForm V) P.e₁ P.e₂ = 0 := by
      change V.polarization.form (P.e₁ + P.e₂) (P.e₁ + P.e₂) -
          V.polarization.form P.e₁ P.e₁ - V.polarization.form P.e₂ P.e₂ = 0
      simp only [map_add, LinearMap.add_apply, P.ortho₁₂, P.ortho₂₁]
      ring
    rw [hzero, map_zero] at hpolar
    exact eq_neg_of_add_eq_zero_right hpolar
  calc
    (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂) *
      (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂)
        = CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
          (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂ *
            CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁) *
          CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂ := by simp [mul_assoc]
    _ = CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
          (-(CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
            CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂)) *
          CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂ := by rw [hanti]
    _ = -((CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁ *
            CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₁) *
          (CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂ *
            CliffordAlgebra.ι (polarizedQuadraticForm V) P.e₂)) := by
          rw [mul_neg, neg_mul]
          congr 1
          simp only [mul_assoc]
    _ = -(algebraMap ℚ (PolarizedClifford V) (polarizedQuadraticForm V P.e₁) *
          algebraMap ℚ (PolarizedClifford V) (polarizedQuadraticForm V P.e₂)) := by
          rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar]
    _ = -algebraMap ℚ (PolarizedClifford V)
          (V.polarization.form P.e₁ P.e₁ * V.polarization.form P.e₂ P.e₂) := by
          rw [← map_mul]
          rfl
    _ = -1 := by rw [P.norm_prod, map_one]

/-- Left multiplication by `J_KS` as a `ℚ`-linear endomorphism of `Cl⁺(V)`. -/
def kugaSatakeLeftJ {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) : Module.End ℚ (PolarizedEvenClifford V) where
  toFun x := kugaSatakeBivector P * x
  map_add' x y := mul_add _ x y
  map_smul' q x := Algebra.mul_smul_comm q _ x

/-- Exact rational square law `(L_{J_KS})² = -id` on `Cl⁺(V)`. -/
theorem kugaSatakeLeftJ_sq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    (kugaSatakeLeftJ P).comp (kugaSatakeLeftJ P) = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  change kugaSatakeBivector P * (kugaSatakeBivector P * x) = -x
  rw [← mul_assoc, kugaSatakeBivector_sq P, neg_one_mul]

/-- **Kuga–Satake Almost Complex Structure** on the realification `ℝ ⊗[ℚ] Cl⁺(V)` (modeling
`H¹(A_KS, ℝ)`): base-changing `L_{J_KS}` to `ℝ` yields an exact `AlmostComplexStructure`
(`J² = -id`), hence automatically induces `Cl⁺(V)_ℂ = H^{1,0}(A_KS) ⊕ H^{0,1}(A_KS)`! -/
def kugaSatakeAlmostComplex {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    AlmostComplexStructure (TensorProduct ℚ ℝ (PolarizedEvenClifford V)) where
  J := (kugaSatakeLeftJ P).baseChange ℝ
  J_sq := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.neg_apply,
        LinearMap.id_apply]
      have hsq := LinearMap.congr_fun (kugaSatakeLeftJ_sq P) a
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
      rw [hsq, TensorProduct.tmul_neg]
    | add u v hu hv =>
      simp only [map_add, LinearMap.neg_apply, LinearMap.id_apply] at hu hv ⊢
      rw [hu, hv]

-- === SECTION 3: Satake–Deligne Right Multiplication Commutation and Isometry Compatibility ===

/-- **Satake–Deligne Commutation Lemma**: Right multiplication `x ↦ x * a` by ANY element
`a ∈ Cl⁺(V)` commutes with the Kuga–Satake complex structure `L_{J_KS}`, giving the canonical
embedding `(Cl⁺(V))ᵒᵖ ↪ End_ℂ(Cl⁺(V), J_KS)`! -/
theorem kugaSatakeLeftJ_comm_rightMul {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (a x : PolarizedEvenClifford V) :
    kugaSatakeLeftJ P (x * a) = (kugaSatakeLeftJ P x) * a := by
  change kugaSatakeBivector P * (x * a) = (kugaSatakeBivector P * x) * a
  rw [mul_assoc]

/-- **Kuga–Satake Isometry Compatibility**: Any Hodge isometry `f` whose even Clifford map fixes
the Kuga–Satake bivector `J_KS` automatically commutes with `L_{J_KS}` (preserving the weight-1
complex structure on `Cl⁺(V)`)! -/
theorem evenCliffordMap_comm_kugaSatakeLeftJ {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V)
    (f : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure)
    (hf : IsHodgeIsometry f)
    (hfix : evenCliffordMapOfHodgeIsometry f hf (kugaSatakeBivector P) = kugaSatakeBivector P)
    (x : PolarizedEvenClifford V) :
    evenCliffordMapOfHodgeIsometry f hf (kugaSatakeLeftJ P x) =
      kugaSatakeLeftJ P (evenCliffordMapOfHodgeIsometry f hf x) := by
  change evenCliffordMapOfHodgeIsometry f hf (kugaSatakeBivector P * x) =
    kugaSatakeBivector P * evenCliffordMapOfHodgeIsometry f hf x
  rw [map_mul, hfix]

end HodgeConjecture.Research
