/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.KugaSatakeComplexStructure

/-!
# Track 1: Cartan–Dieudonné Reflections, Even Spin Group & Kuga–Satake Inner Automorphisms

This file constructs the explicit **Cartan–Dieudonné reflection lift** and **Even Spin Group**
inside `Cl⁺(V, q_V)` for even-weight (symmetric) polarized pure `ℚ`-Hodge structures `(V, Q)`
(such as K3 transcendental lattices `T(S)_ℚ`):

1. **Householder Orthogonal Reflection** (`householderReflection`,
   `householderReflection_preserves_form`):
   For any non-isotropic vector `v ∈ V` (`Q(v, v) ≠ 0`) in a symmetric polarized space, the
   reflection `ρ_v(x) = x - (2 Q(v, x) / Q(v, v)) • v` preserves the bilinear form `Q`.
2. **Cartan–Dieudonné Clifford Reflection Identity (`clifford_twisted_conj_eq_reflection`)**:
   Inside `Cl(V, q_V)`, `ι(v)` is invertible with inverse `q(v)⁻¹ • ι(v)` and satisfies the exact
   twisted conjugation formula `-ι(v) * ι(x) * ι(v)⁻¹ = ι(ρ_v(x))`!
3. **Two-Reflection Even Spin Unit (`evenSpinPair_conj_ι`)**:
   For ANY two non-isotropic vectors `v₁, v₂ ∈ V`, `s = ι(v₁) * ι(v₂) ∈ Cl⁺(V)` is an invertible
   element of `Cl⁺(V)` whose untwisted inner conjugation realizes the composition of two
   reflections: `s * ι(x) * s⁻¹ = ι(ρ_{v₁}(ρ_{v₂}(x)))`!
4. **General `EvenSpinElement` & Kuga–Satake Algebraicity Bridge** (`EvenSpinElement`,
   `evenSpin_conj_eq_evenCliffordMap`, `evenSpin_leftMul_comm_kugaSatakeJ`):
   Every `EvenSpinElement s` lifting a Hodge isometry `g ∈ SO_HS(V)` acts on ALL of `Cl⁺(V)` by
   inner conjugation `Cl⁺(g)(a) = s * a * s⁻¹`. Whenever `s` commutes with `J_KS`, left
   multiplication `L_s` commutes with BOTH `L_{J_KS}` and all Satake–Deligne right multiplications
   — showing that `Cl⁺(g) = L_s ∘ R_{s⁻¹}` factors into two weight-1 complex-linear endomorphisms
   of the Kuga–Satake abelian variety `A_KS`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Householder Reflection and Cartan–Dieudonné Clifford Identity ===

/-- Householder orthogonal reflection across `v^⊥` on a symmetric polarized pure Hodge structure
`V` (even weight `2m`, so `Q(x, y) = Q(y, x)`), for any non-isotropic `v` (`Q(v, v) ≠ 0`). -/
def householderReflection {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    (v : V.toPureHodgeStructure.carrier) :
    Module.End ℚ V.toPureHodgeStructure.carrier where
  toFun x := x - ((2 * V.polarization.form v x) / V.polarization.form v v) • v
  map_add' x y := by
    simp only [map_add, mul_add, add_div, add_smul]
    abel
  map_smul' q x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

/-- Symmetry of the polarization form in even weight `2m`: `Q(x, y) = Q(y, x)`. -/
lemma evenWeight_form_symm {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    (x y : V.toPureHodgeStructure.carrier) :
    V.polarization.form x y = V.polarization.form y x := by
  have h := V.polarization.parity_symm x y
  have heven : (-1 : ℚ) ^ (2 * m) = 1 := by
    rw [zpow_mul]
    norm_num
  rw [heven, one_mul] at h
  exact h

/-- `householderReflection` preserves the polarization bilinear form `Q`. -/
theorem householderReflection_preserves_form {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    {v : V.toPureHodgeStructure.carrier} (hv : V.polarization.form v v ≠ 0)
    (x y : V.toPureHodgeStructure.carrier) :
    V.polarization.form (householderReflection V v x) (householderReflection V v y) =
      V.polarization.form x y := by
  simp only [householderReflection, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [evenWeight_form_symm V x v]
  field_simp [hv]
  ring

/-- **Clifford Polar Anticommutator Formula** in even weight `2m`:
`ι(v) * ι(x) + ι(x) * ι(v) = algebraMap (2 * Q(v, x))`. -/
lemma evenWeight_clifford_anticomm {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    (v x : V.toPureHodgeStructure.carrier) :
    CliffordAlgebra.ι (polarizedQuadraticForm V) v *
        CliffordAlgebra.ι (polarizedQuadraticForm V) x +
      CliffordAlgebra.ι (polarizedQuadraticForm V) x *
        CliffordAlgebra.ι (polarizedQuadraticForm V) v =
      algebraMap ℚ (PolarizedClifford V) (2 * V.polarization.form v x) := by
  have hpolar := CliffordAlgebra.ι_mul_ι_add_swap (Q := polarizedQuadraticForm V) v x
  have hval : QuadraticMap.polar (polarizedQuadraticForm V) v x = 2 * V.polarization.form v x := by
    change V.polarization.form (v + x) (v + x) - V.polarization.form v v -
        V.polarization.form x x = 2 * V.polarization.form v x
    simp only [map_add, LinearMap.add_apply]
    rw [evenWeight_form_symm V x v]
    ring
  rw [hval] at hpolar
  exact hpolar

/-- **Cartan–Dieudonné Twisted Conjugation Theorem**:
For ANY non-isotropic vector `v ∈ V` (`Q(v, v) ≠ 0`) in an even-weight polarized Hodge structure,
`-ι(v) * ι(x) * (Q(v, v)⁻¹ • ι(v)) = ι(ρ_v(x))` for every `x ∈ V`! -/
theorem clifford_twisted_conj_eq_reflection {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    {v : V.toPureHodgeStructure.carrier} (hv : V.polarization.form v v ≠ 0)
    (x : V.toPureHodgeStructure.carrier) :
    -(CliffordAlgebra.ι (polarizedQuadraticForm V) v *
        CliffordAlgebra.ι (polarizedQuadraticForm V) x *
        ((V.polarization.form v v)⁻¹ • CliffordAlgebra.ι (polarizedQuadraticForm V) v)) =
      CliffordAlgebra.ι (polarizedQuadraticForm V) (householderReflection V v x) := by
  let iv := CliffordAlgebra.ι (polarizedQuadraticForm V) v
  let ix := CliffordAlgebra.ι (polarizedQuadraticForm V) x
  have hanti : iv * ix =
      algebraMap ℚ (PolarizedClifford V) (2 * V.polarization.form v x) - ix * iv :=
    eq_sub_of_add_eq (evenWeight_clifford_anticomm V v x)
  have hiv_sq : iv * iv = algebraMap ℚ (PolarizedClifford V) (V.polarization.form v v) :=
    CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm V) v
  have hiv_inv : iv * ((V.polarization.form v v)⁻¹ • iv) = 1 := by
    rw [Algebra.mul_smul_comm, hiv_sq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]
  change -(iv * ix * ((V.polarization.form v v)⁻¹ • iv)) =
    CliffordAlgebra.ι (polarizedQuadraticForm V)
      (x - ((2 * V.polarization.form v x) / V.polarization.form v v) • v)
  rw [map_sub, map_smul, hanti, sub_mul, neg_sub]
  have h1 : ix * iv * ((V.polarization.form v v)⁻¹ • iv) = ix := by
    rw [mul_assoc, hiv_inv, mul_one]
  have h2 : algebraMap ℚ (PolarizedClifford V) (2 * V.polarization.form v x) *
      ((V.polarization.form v v)⁻¹ • iv) =
      ((2 * V.polarization.form v x) / V.polarization.form v v) • iv := by
    rw [Algebra.mul_smul_comm, ← Algebra.smul_def, smul_smul]
    congr 1
    ring
  rw [h1, h2]

-- === SECTION 2: Two Reflections → Even Spin Unit (s ∈ (Cl⁺)ˣ) and Inner Conjugation Action ===

/-- **Two-Reflection Even Spin Identity**:
For ANY two non-isotropic vectors `v₁, v₂ ∈ V`, the even Clifford element
`s := ι(v₁) * ι(v₂) ∈ Cl⁺(V)` has explicit inverse `s⁻¹ = (Q(v₁,v₁)Q(v₂,v₂))⁻¹ • (ι(v₂)*ι(v₁))`
in `Cl⁺(V)` and acts by UNTWISTED inner conjugation as `ρ_{v₁} ∘ ρ_{v₂}`! -/
theorem evenSpinPair_conj_ι {m : ℤ} (V : PolarizedHodgeStructure (2 * m))
    {v₁ v₂ : V.toPureHodgeStructure.carrier}
    (hv₁ : V.polarization.form v₁ v₁ ≠ 0) (hv₂ : V.polarization.form v₂ v₂ ≠ 0)
    (x : V.toPureHodgeStructure.carrier) :
    let s : PolarizedClifford V :=
      CliffordAlgebra.ι (polarizedQuadraticForm V) v₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm V) v₂
    let sInv : PolarizedClifford V :=
      ((V.polarization.form v₁ v₁ * V.polarization.form v₂ v₂)⁻¹) •
        (CliffordAlgebra.ι (polarizedQuadraticForm V) v₂ *
          CliffordAlgebra.ι (polarizedQuadraticForm V) v₁)
    s * sInv = 1 ∧ sInv * s = 1 ∧
      s * CliffordAlgebra.ι (polarizedQuadraticForm V) x * sInv =
        CliffordAlgebra.ι (polarizedQuadraticForm V)
          (householderReflection V v₁ (householderReflection V v₂ x)) := by
  intro s sInv
  let iv₁ := CliffordAlgebra.ι (polarizedQuadraticForm V) v₁
  let iv₂ := CliffordAlgebra.ι (polarizedQuadraticForm V) v₂
  let inv₁ := (V.polarization.form v₁ v₁)⁻¹ • iv₁
  let inv₂ := (V.polarization.form v₂ v₂)⁻¹ • iv₂
  have hiv₁_sq : iv₁ * iv₁ = algebraMap ℚ (PolarizedClifford V) (V.polarization.form v₁ v₁) :=
    CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm V) v₁
  have hiv₂_sq : iv₂ * iv₂ = algebraMap ℚ (PolarizedClifford V) (V.polarization.form v₂ v₂) :=
    CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm V) v₂
  have hsq₁ : iv₁ * inv₁ = 1 := by
    dsimp [inv₁]
    rw [Algebra.mul_smul_comm, hiv₁_sq, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv₁, map_one]
  have hsq₁' : inv₁ * iv₁ = 1 := by
    dsimp [inv₁]
    rw [Algebra.smul_mul_assoc, hiv₁_sq, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv₁, map_one]
  have hsq₂ : iv₂ * inv₂ = 1 := by
    dsimp [inv₂]
    rw [Algebra.mul_smul_comm, hiv₂_sq, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv₂, map_one]
  have hsq₂' : inv₂ * iv₂ = 1 := by
    dsimp [inv₂]
    rw [Algebra.smul_mul_assoc, hiv₂_sq, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv₂, map_one]
  have hsInv_eq : sInv = inv₂ * inv₁ := by
    dsimp [sInv, inv₁, inv₂, iv₁, iv₂]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    congr 1
    rw [mul_inv]
    ring
  have hR : s * sInv = 1 := by
    rw [hsInv_eq]
    dsimp [s]
    calc
      (iv₁ * iv₂) * (inv₂ * inv₁) = iv₁ * (iv₂ * inv₂) * inv₁ := by simp only [mul_assoc]
      _ = iv₁ * 1 * inv₁ := by rw [hsq₂]
      _ = iv₁ * inv₁ := by rw [mul_one]
      _ = 1 := hsq₁
  have hL : sInv * s = 1 := by
    rw [hsInv_eq]
    dsimp [s]
    calc
      (inv₂ * inv₁) * (iv₁ * iv₂) = inv₂ * (inv₁ * iv₁) * iv₂ := by simp only [mul_assoc]
      _ = inv₂ * 1 * iv₂ := by rw [hsq₁']
      _ = inv₂ * iv₂ := by rw [mul_one]
      _ = 1 := hsq₂'
  refine ⟨hR, hL, ?_⟩
  rw [hsInv_eq]
  have hr2 := clifford_twisted_conj_eq_reflection V hv₂ x
  have hr1 := clifford_twisted_conj_eq_reflection V hv₁ (householderReflection V v₂ x)
  calc
    s * CliffordAlgebra.ι (polarizedQuadraticForm V) x * (inv₂ * inv₁)
        = iv₁ * (iv₂ * CliffordAlgebra.ι (polarizedQuadraticForm V) x * inv₂) * inv₁ := by
            dsimp [s, iv₁, iv₂]
            simp only [mul_assoc]
    _ = -(iv₁ * (-(iv₂ * CliffordAlgebra.ι (polarizedQuadraticForm V) x * inv₂)) * inv₁) := by
            simp only [mul_neg, neg_mul, neg_neg]
    _ = -(iv₁ * CliffordAlgebra.ι (polarizedQuadraticForm V) (householderReflection V v₂ x) *
          inv₁) := by rw [hr2]
    _ = CliffordAlgebra.ι (polarizedQuadraticForm V)
          (householderReflection V v₁ (householderReflection V v₂ x)) := hr1

-- === SECTION 3: General Even Spin Element and Kuga–Satake Inner Automorphism Decomposition ===

/-- An **Even Spin Lift** (`EvenSpinElement V`) of a self Hodge isometry `g : V → V`: an
invertible element `s ∈ Cl⁺(V)` with two-sided inverse `sInv ∈ Cl⁺(V)` realizing `g` by inner
conjugation `s * ι(x) * sInv = ι(g x)` for every `x ∈ V`! -/
structure EvenSpinElement {k : ℤ} (V : PolarizedHodgeStructure k) where
  /-- Underlying Hodge isometry `g ∈ SO_HS(V)`. -/
  iso : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure
  /-- Proof that `g` is a Hodge isometry. -/
  isIsometry : IsHodgeIsometry (V := V) (W := V) iso
  /-- Even Clifford Spin representative `s ∈ Cl⁺(V)`. -/
  spin : PolarizedEvenClifford V
  /-- Two-sided inverse `s⁻¹ ∈ Cl⁺(V)`. -/
  spinInv : PolarizedEvenClifford V
  /-- Right inverse law `s * s⁻¹ = 1`. -/
  mul_inv : spin * spinInv = 1
  /-- Left inverse law `s⁻¹ * s = 1`. -/
  inv_mul : spinInv * spin = 1
  /-- Spin conjugation action on degree-1 vectors: `s * ι(x) * s⁻¹ = ι(g x)`. -/
  conj_ι : ∀ x : V.toPureHodgeStructure.carrier,
    spin.val * CliffordAlgebra.ι (polarizedQuadraticForm V) x * spinInv.val =
      CliffordAlgebra.ι (polarizedQuadraticForm V) (iso.toLinearMap x)

/-- **Spin Inner Conjugation Theorem**: For EVERY `EvenSpinElement S` lifting a Hodge isometry
`g : V → V`, the induced even Clifford automorphism `Cl⁺(g)` equals **inner conjugation**
`a ↦ s * a * s⁻¹` on the ENTIRE algebra `Cl⁺(V)`! -/
theorem evenSpin_conj_eq_evenCliffordMap {k : ℤ} {V : PolarizedHodgeStructure k}
    (S : EvenSpinElement V) (a : PolarizedEvenClifford V) :
    evenCliffordMapOfHodgeIsometry S.iso S.isIsometry a = S.spin * a * S.spinInv := by
  apply Subtype.ext
  change cliffordMapOfHodgeIsometry S.iso S.isIsometry a.val =
    S.spin.val * a.val * S.spinInv.val
  have hmul : S.spin.val * S.spinInv.val = 1 := congrArg Subtype.val S.mul_inv
  have hinv : S.spinInv.val * S.spin.val = 1 := congrArg Subtype.val S.inv_mul
  have hall : ∀ y : PolarizedClifford V,
      cliffordMapOfHodgeIsometry S.iso S.isIsometry y = S.spin.val * y * S.spinInv.val := by
    intro y
    refine CliffordAlgebra.induction
      (fun r ↦ ?_)
      (fun x ↦ ?_)
      (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
      (fun y₁ y₂ hy₁ hy₂ ↦ ?_) y
    · rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, hmul, mul_one]
    · rw [cliffordMapOfHodgeIsometry_ι, S.conj_ι x]
    · rw [map_mul, hy₁, hy₂]
      calc
        (S.spin.val * y₁ * S.spinInv.val) * (S.spin.val * y₂ * S.spinInv.val)
            = S.spin.val * y₁ * (S.spinInv.val * S.spin.val) * y₂ * S.spinInv.val := by
                simp only [mul_assoc]
        _ = S.spin.val * y₁ * 1 * y₂ * S.spinInv.val := by rw [hinv]
        _ = S.spin.val * (y₁ * y₂) * S.spinInv.val := by simp only [mul_one, mul_assoc]
    · rw [map_add, hy₁, hy₂, mul_add, add_mul]
  exact hall a.val

/-- **Kuga–Satake Weight-1 Factorization Lemma**:
If an `EvenSpinElement S` has `s` commuting with the Kuga–Satake bivector `J_KS`, then:
1. Left multiplication `L_s` commutes with `L_{J_KS}` (hence is a weight-1 Hodge endomorphism of
   `A_KS`, automatically algebraic by Lefschetz `(1, 1)`!),
2. Right multiplication `R_{s⁻¹}` commutes with `L_{J_KS}` (Satake–Deligne), AND
3. `Cl⁺(g)` factors as `L_s ∘ R_{s⁻¹}`! -/
theorem evenSpin_kugaSatake_factorization {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (S : EvenSpinElement V)
    (hcommJ : S.spin * kugaSatakeBivector P = kugaSatakeBivector P * S.spin)
    (a : PolarizedEvenClifford V) :
    kugaSatakeLeftJ P (S.spin * a) = S.spin * kugaSatakeLeftJ P a ∧
    kugaSatakeLeftJ P (a * S.spinInv) = kugaSatakeLeftJ P a * S.spinInv ∧
    evenCliffordMapOfHodgeIsometry S.iso S.isIsometry a = (S.spin * a) * S.spinInv := by
  refine ⟨?_, kugaSatakeLeftJ_comm_rightMul P S.spinInv a, evenSpin_conj_eq_evenCliffordMap S a⟩
  change kugaSatakeBivector P * (S.spin * a) = S.spin * (kugaSatakeBivector P * a)
  rw [← mul_assoc, ← hcommJ, mul_assoc]

end HodgeConjecture.Research
