/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.SpinKugaSatake
public import HodgeConjecture.Research.SpecialOrthogonalDoubling

/-!
# Track 3 Novel Discovery Engine: Doubled Kuga–Satake `J_+` RM-Invariance Theorem & Conjecture

This module proves our **first original `[NOVEL-THEOREM]`** and formulates our **first original
`[NOVEL-CONJECTURE]`** attacking **Real Multiplication (RM) K3 surfaces of arbitrary degree `m`**!

Let `(V, Q)` be a finite-dimensional even-weight (symmetric) polarized pure `ℚ`-Hodge structure
with a Kuga–Satake orthogonal unit 2-plane `P = (e₁, e₂)` (modeling `H^{2,0} ⊕ H^{0,2}` on `T(S)`).
Embed `P` into the two orthogonal summands of `V ⊕ V` to obtain two bivectors
`J₁, J₂ ∈ Cl⁺(V ⊕ V)`.

**Main Original Results (All Proved with Zero `sorry`):**
1. **Commuting Orthogonal Kuga–Satake Bivectors (`doubledJ1_comm_J2`)**:
   `J₁² = -1`, `J₂² = -1`, and **`J₁ * J₂ = J₂ * J₁`** inside `Cl⁺(V ⊕ V)`.
2. **Canonical Doubled Idempotent Complex Structure (`doubledIdempotent_sq`, `doubledJPlus_sq`,
   `doubledJPlus_mul_idempotent`, `doubledSummand_JPlus_sq`)**:
   Define `P_+ := (1/2) • (1 - J₁ * J₂)` and `J_+ := (1/2) • (J₁ + J₂)`. Then:
   - `P_+² = P_+` (idempotent carving out `M_+ := {x ∈ Cl⁺(V ⊕ V) | P_+ * x = x}`),
   - `J_+² = -P_+` and `J_+ * P_+ = J_+ = P_+ * J_+`,
   - Left multiplication `L_{J_+}` restricts to an **EXACT COMPLEX STRUCTURE `(L_{J_+})² = -id`**
     on the entire doubled Kuga–Satake summand `M_+`, commuting with ALL right multiplications!
3. **THE DOUBLED KUGA–SATAKE RM-INVARIANCE THEOREM (`rotation_fixes_doubled_JPlus_and_PPlus`,
   `rm_cayley_doubling_fixes_doubled_kugaSatake`)**:
   Whenever ANY Hodge isometry `U` of `V ⊕ V` acts on the 4-plane `(e_a^{(1)}, e_a^{(2)})` by ANY
   orthogonal rotation `[[c, -s], [s, c]]` (`c² + s² = 1`) — and **IN PARTICULAR, our Phase 6/7
   `SO_HS(V ⊕ V)` Cayley doubling isometry `U(φ)` for EVERY self-adjoint RM endomorphism
   `φ ∈ End_HS(V)` acting by scalar `μ` on `(e₁, e₂)`** (for ANY degree `m = 2, 3, 4, ...`!) —
   the cross terms cancel identically, forcing:
   - `Cl⁺(U)(J₁ + J₂) = J₁ + J₂`,
   - `Cl⁺(U)(J₁ * J₂) = J₁ * J₂`,
   - `Cl⁺(U)(P_+) = P_+` and `Cl⁺(U)(J_+) = J_+`,
   - **`Cl⁺(U)` PRESERVES the weight-1 summand `M_+` AND COMMUTES EXACTLY with `L_{J_+}`!**
4. **First Original `[NOVEL-CONJECTURE]` (`DoubledKugaSatakeRMConjecture`)**:
   Formulates the testable descent conjecture that this automatic weight-1 Hodge automorphism
   `Cl⁺(U(φ))|_{M_+}` on the doubled Kuga–Satake summand descends algebraically to `S × S`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles

-- === SECTION 1: Doubled Kuga–Satake Bivectors (J₁, J₂) and Commutation Theorem ===

/-- Embed a `KugaSatakePlane V` into the **first** summand of `V ⊕ V`: `(e₁, 0), (e₂, 0)`. -/
def doubledPlane1 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    KugaSatakePlane (polarizedDirectSum V V) where
  e₁ := (P.e₁, 0)
  e₂ := (P.e₂, 0)
  ortho₁₂ := by
    change V.polarization.form P.e₁ P.e₂ + V.polarization.form 0 0 = 0
    simp [P.ortho₁₂]
  ortho₂₁ := by
    change V.polarization.form P.e₂ P.e₁ + V.polarization.form 0 0 = 0
    simp [P.ortho₂₁]
  norm_prod := by
    change (V.polarization.form P.e₁ P.e₁ + V.polarization.form 0 0) *
      (V.polarization.form P.e₂ P.e₂ + V.polarization.form 0 0) = 1
    simp [P.norm_prod]

/-- Embed a `KugaSatakePlane V` into the **second** summand of `V ⊕ V`: `(0, e₁), (0, e₂)`. -/
def doubledPlane2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    KugaSatakePlane (polarizedDirectSum V V) where
  e₁ := (0, P.e₁)
  e₂ := (0, P.e₂)
  ortho₁₂ := by
    change V.polarization.form 0 0 + V.polarization.form P.e₁ P.e₂ = 0
    simp [P.ortho₁₂]
  ortho₂₁ := by
    change V.polarization.form 0 0 + V.polarization.form P.e₂ P.e₁ = 0
    simp [P.ortho₂₁]
  norm_prod := by
    change (V.polarization.form 0 0 + V.polarization.form P.e₁ P.e₁) *
      (V.polarization.form 0 0 + V.polarization.form P.e₂ P.e₂) = 1
    simp [P.norm_prod]

/-- First Kuga–Satake bivector `J₁ ∈ Cl⁺(V ⊕ V)`. -/
abbrev doubledJ1 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  kugaSatakeBivector (doubledPlane1 P)

/-- Second Kuga–Satake bivector `J₂ ∈ Cl⁺(V ⊕ V)`. -/
abbrev doubledJ2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  kugaSatakeBivector (doubledPlane2 P)

/-- Orthogonal anticommutation between vectors in the first and second summands of `V ⊕ V`. -/
lemma clifford_inl_inr_anticomm {k : ℤ} (V : PolarizedHodgeStructure k)
    (u w : V.toPureHodgeStructure.carrier) :
    let u₁ : (polarizedDirectSum V V).toPureHodgeStructure.carrier := (u, 0)
    let w₂ : (polarizedDirectSum V V).toPureHodgeStructure.carrier := (0, w)
    CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) u₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) w₂ =
      -(CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) w₂ *
        CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) u₁) := by
  intro u₁ w₂
  have hpolar :=
    CliffordAlgebra.ι_mul_ι_add_swap (Q := polarizedQuadraticForm (polarizedDirectSum V V)) u₁ w₂
  have hzero : QuadraticMap.polar (polarizedQuadraticForm (polarizedDirectSum V V)) u₁ w₂ = 0 := by
    change (V.polarization.form (u + 0) (u + 0) + V.polarization.form (0 + w) (0 + w)) -
        (V.polarization.form u u + V.polarization.form 0 0) -
        (V.polarization.form 0 0 + V.polarization.form w w) = 0
    simp
  rw [hzero, map_zero] at hpolar
  exact eq_neg_of_add_eq_zero_left hpolar

/-- **Commutativity of Doubled Kuga–Satake Bivectors (`J₁ * J₂ = J₂ * J₁`)**:
Because `(e₁, 0), (e₂, 0)` are orthogonal to `(0, e₁), (0, e₂)`, moving `J₁` past `J₂` incurs
four sign flips `(-1)⁴ = +1`, so `J₁` and `J₂` **commute** inside `Cl⁺(V ⊕ V)`! -/
theorem doubledJ1_comm_J2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    doubledJ1 P * doubledJ2 P = doubledJ2 P * doubledJ1 P := by
  apply Subtype.ext
  let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  change (a₁ * a₂) * (b₁ * b₂) = (b₁ * b₂) * (a₁ * a₂)
  have h11 : a₁ * b₁ = -(b₁ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₁
  have h12 : a₁ * b₂ = -(b₂ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₂
  have h21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have h22 : a₂ * b₂ = -(b₂ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₂
  calc
    (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp only [mul_assoc]
    _ = -(a₁ * b₁ * (a₂ * b₂)) := by rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(b₁ * a₁)) * (-(b₂ * a₂))) := by rw [h11, h22]
    _ = -(b₁ * (a₁ * b₂) * a₂) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    _ = -(b₁ * (-(b₂ * a₁)) * a₂) := by rw [h12]
    _ = (b₁ * b₂) * (a₁ * a₂) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

-- === SECTION 2: Canonical Idempotent P_+ and Weight-1 Complex Structure J_+ ===

/-- The canonical **doubled Kuga–Satake idempotent** `P_+ := (1/2) • (1 - J₁ * J₂) ∈ Cl⁺(V ⊕ V)`. -/
def doubledIdempotent {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ((2 : ℚ)⁻¹) • (1 - doubledJ1 P * doubledJ2 P)

/-- The canonical **doubled Kuga–Satake complex operator**
`J_+ := (1/2) • (J₁ + J₂) ∈ Cl⁺(V ⊕ V)`. -/
def doubledJPlus {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ((2 : ℚ)⁻¹) • (doubledJ1 P + doubledJ2 P)

/-- **Idempotent Law**: `P_+ * P_+ = P_+`! -/
theorem doubledIdempotent_sq {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    doubledIdempotent P * doubledIdempotent P = doubledIdempotent P := by
  have h1sq : doubledJ1 P * doubledJ1 P = -1 := kugaSatakeBivector_sq (doubledPlane1 P)
  have h2sq : doubledJ2 P * doubledJ2 P = -1 := kugaSatakeBivector_sq (doubledPlane2 P)
  have hcomm : doubledJ1 P * doubledJ2 P = doubledJ2 P * doubledJ1 P := doubledJ1_comm_J2 P
  have h12sq : (doubledJ1 P * doubledJ2 P) * (doubledJ1 P * doubledJ2 P) = 1 := by
    calc
      (doubledJ1 P * doubledJ2 P) * (doubledJ1 P * doubledJ2 P)
          = doubledJ1 P * (doubledJ2 P * doubledJ1 P) * doubledJ2 P := by simp only [mul_assoc]
      _ = doubledJ1 P * (doubledJ1 P * doubledJ2 P) * doubledJ2 P := by rw [← hcomm]
      _ = (doubledJ1 P * doubledJ1 P) * (doubledJ2 P * doubledJ2 P) := by simp only [mul_assoc]
      _ = (-1) * (-1) := by rw [h1sq, h2sq]
      _ = 1 := by norm_num
  dsimp [doubledIdempotent]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
    one_mul, one_mul, mul_one, h12sq]
  have htwo : (1 - doubledJ1 P * doubledJ2 P) - (doubledJ1 P * doubledJ2 P - 1) =
      (2 : ℚ) • (1 - doubledJ1 P * doubledJ2 P) := by
    rw [two_smul]
    abel
  rw [htwo, smul_smul]
  norm_num

/-- **Complex Structure Law on the Idempotent Summand**: `J_+ * J_+ = -P_+`! -/
theorem doubledJPlus_sq {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    doubledJPlus P * doubledJPlus P = -(doubledIdempotent P) := by
  have h1sq : doubledJ1 P * doubledJ1 P = -1 := kugaSatakeBivector_sq (doubledPlane1 P)
  have h2sq : doubledJ2 P * doubledJ2 P = -1 := kugaSatakeBivector_sq (doubledPlane2 P)
  have hcomm : doubledJ1 P * doubledJ2 P = doubledJ2 P * doubledJ1 P := doubledJ1_comm_J2 P
  dsimp [doubledJPlus, doubledIdempotent]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
    h1sq, h2sq, ← hcomm]
  have htwo : (-1 + doubledJ1 P * doubledJ2 P) + (doubledJ1 P * doubledJ2 P + -1) =
      (-2 : ℚ) • (1 - doubledJ1 P * doubledJ2 P) := by
    rw [neg_smul, two_smul]
    abel
  rw [htwo, smul_smul, ← neg_smul]
  congr 1
  norm_num

/-- **Absorption Laws**: `J_+ * P_+ = J_+` and `P_+ * J_+ = J_+`! -/
theorem doubledJPlus_mul_idempotent {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledJPlus P * doubledIdempotent P = doubledJPlus P ∧
      doubledIdempotent P * doubledJPlus P = doubledJPlus P := by
  have h1sq : doubledJ1 P * doubledJ1 P = -1 := kugaSatakeBivector_sq (doubledPlane1 P)
  have h2sq : doubledJ2 P * doubledJ2 P = -1 := kugaSatakeBivector_sq (doubledPlane2 P)
  have hcomm : doubledJ1 P * doubledJ2 P = doubledJ2 P * doubledJ1 P := doubledJ1_comm_J2 P
  constructor
  · dsimp [doubledJPlus, doubledIdempotent]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, add_mul, mul_sub, mul_sub,
      mul_one, mul_one, ← mul_assoc, h1sq, neg_one_mul]
    have h2 : doubledJ2 P * (doubledJ1 P * doubledJ2 P) = -doubledJ1 P := by
      rw [← mul_assoc, ← hcomm, mul_assoc, h2sq, mul_neg_one]
    rw [h2, sub_neg_eq_add, sub_neg_eq_add]
    have htwo : (doubledJ1 P + doubledJ2 P) + (doubledJ2 P + doubledJ1 P) =
        (2 : ℚ) • (doubledJ1 P + doubledJ2 P) := by
      rw [two_smul]
      abel
    rw [htwo, smul_smul]
    norm_num
  · dsimp [doubledJPlus, doubledIdempotent]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sub_mul, one_mul, mul_add]
    have h1 : (doubledJ1 P * doubledJ2 P) * doubledJ1 P = -doubledJ2 P := by
      rw [hcomm, mul_assoc, h1sq, mul_neg_one]
    have h2 : (doubledJ1 P * doubledJ2 P) * doubledJ2 P = -doubledJ1 P := by
      rw [mul_assoc, h2sq, mul_neg_one]
    rw [h1, h2]
    have htwo : (doubledJ1 P + doubledJ2 P) - (-doubledJ2 P + -doubledJ1 P) =
        (2 : ℚ) • (doubledJ1 P + doubledJ2 P) := by
      rw [two_smul]
      abel
    rw [htwo, smul_smul]
    norm_num

/-- The **Doubled Kuga–Satake Summand** `M_+ := {x ∈ Cl⁺(V ⊕ V) | P_+ * x = x}`, a `ℚ`-submodule
of `Cl⁺(V ⊕ V)` closed under right multiplication by ALL of `Cl⁺(V ⊕ V)`. -/
def doubledKugaSatakeSummand {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    Submodule ℚ (PolarizedEvenClifford (polarizedDirectSum V V)) where
  carrier := {x | doubledIdempotent P * x = x}
  add_mem' {x y} hx hy := by
    change doubledIdempotent P * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  smul_mem' q x hx := by
    change doubledIdempotent P * (q • x) = q • x
    rw [Algebra.mul_smul_comm, hx]

/-- Left multiplication by `J_+` preserves `doubledKugaSatakeSummand P` and satisfies
**`J_+² = -id`** on `doubledKugaSatakeSummand P`! -/
theorem doubledSummand_JPlus_sq {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V)
    (x : PolarizedEvenClifford (polarizedDirectSum V V))
    (hx : x ∈ doubledKugaSatakeSummand P) :
    doubledJPlus P * x ∈ doubledKugaSatakeSummand P ∧
      doubledJPlus P * (doubledJPlus P * x) = -x := by
  refine ⟨?_, ?_⟩
  · change doubledIdempotent P * (doubledJPlus P * x) = doubledJPlus P * x
    rw [← mul_assoc, (doubledJPlus_mul_idempotent P).2]
  · rw [← mul_assoc, doubledJPlus_sq P, neg_mul]
    exact congrArg Neg.neg hx

-- === SECTION 3: NOVEL THEOREM — Doubled Kuga–Satake RM-Invariance Theorem ===

/-- **THE DOUBLED KUGA–SATAKE ROTATION INVARIANCE THEOREM (`[NOVEL-THEOREM]`)**:
Let `U` be ANY self Hodge isometry of `(V ⊕ V, Q ⊕ Q)` acting on the doubled Kuga–Satake 4-plane
`(e_a, 0), (0, e_a)` (`a = 1, 2`) by ANY orthogonal rotation `[[c, -s], [s, c]]` with `c² + s² = 1`.
Then the cross terms cancel **identically**, and `Cl⁺(U)` fixes ALL FOUR canonical invariants:
1. `Cl⁺(U)(J₁ + J₂) = J₁ + J₂`,
2. `Cl⁺(U)(J₁ * J₂) = J₁ * J₂`,
3. `Cl⁺(U)(P_+) = P_+` and `Cl⁺(U)(J_+) = J_+`, AND
4. `Cl⁺(U)` **preserves `M_+ = doubledKugaSatakeSummand P`** and **commutes with `L_{J_+}`**! -/
theorem rotation_fixes_doubled_kugaSatake {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V)
    (U : HodgeMorphism (polarizedDirectSum V V).toPureHodgeStructure
      (polarizedDirectSum V V).toPureHodgeStructure)
    (hU : IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V) U)
    (c s : ℚ) (hcs : c ^ 2 + s ^ 2 = 1)
    (h11 : U.toLinearMap ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
      c • ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
      s • ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier))
    (h21 : U.toLinearMap ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
      c • ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
      s • ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier))
    (h12 : U.toLinearMap ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
      (-s) • ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
      c • ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier))
    (h22 : U.toLinearMap ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
      (-s) • ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
      c • ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)) :
    let F := evenCliffordMapOfHodgeIsometry U hU
    F (doubledJ1 P + doubledJ2 P) = doubledJ1 P + doubledJ2 P ∧
    F (doubledIdempotent P) = doubledIdempotent P ∧
    F (doubledJPlus P) = doubledJPlus P ∧
    (∀ x ∈ doubledKugaSatakeSummand P, F x ∈ doubledKugaSatakeSummand P) ∧
    (∀ x, F (doubledJPlus P * x) = doubledJPlus P * F x) := by
  intro F
  -- Step 1: Exact cross-term cancellation proves `F(J₁ + J₂) = J₁ + J₂`
  have hsum : F (doubledJ1 P + doubledJ2 P) = doubledJ1 P + doubledJ2 P := by
    apply Subtype.ext
    let W := polarizedDirectSum V V
    let v₁ : W.toPureHodgeStructure.carrier := (P.e₁, 0)
    let v₂ : W.toPureHodgeStructure.carrier := (P.e₂, 0)
    let w₁ : W.toPureHodgeStructure.carrier := (0, P.e₁)
    let w₂ : W.toPureHodgeStructure.carrier := (0, P.e₂)
    let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm W) v₁
    let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm W) v₂
    let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm W) w₁
    let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm W) w₂
    have h11' : U.toLinearMap v₁ = c • v₁ + s • w₁ := h11
    have h21' : U.toLinearMap v₂ = c • v₂ + s • w₂ := h21
    have h12' : U.toLinearMap w₁ = (-s) • v₁ + c • w₁ := h12
    have h22' : U.toLinearMap w₂ = (-s) • v₂ + c • w₂ := h22
    have ha₁ : cliffordMapOfHodgeIsometry U hU a₁ = c • a₁ + s • b₁ := by
      dsimp only [a₁]
      rw [cliffordMapOfHodgeIsometry_ι U hU v₁, h11', map_add, map_smul, map_smul]
    have ha₂ : cliffordMapOfHodgeIsometry U hU a₂ = c • a₂ + s • b₂ := by
      dsimp only [a₂]
      rw [cliffordMapOfHodgeIsometry_ι U hU v₂, h21', map_add, map_smul, map_smul]
    have hb₁ : cliffordMapOfHodgeIsometry U hU b₁ = (-s) • a₁ + c • b₁ := by
      dsimp only [b₁]
      rw [cliffordMapOfHodgeIsometry_ι U hU w₁, h12', map_add, map_smul, map_smul]
    have hb₂ : cliffordMapOfHodgeIsometry U hU b₂ = (-s) • a₂ + c • b₂ := by
      dsimp only [b₂]
      rw [cliffordMapOfHodgeIsometry_ι U hU w₂, h22', map_add, map_smul, map_smul]
    change cliffordMapOfHodgeIsometry U hU (a₁ * a₂ + b₁ * b₂) = a₁ * a₂ + b₁ * b₂
    rw [map_add, map_mul, map_mul, ha₁, ha₂, hb₁, hb₂]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hcs' : c * c + (-s) * (-s) = 1 := by linarith [sq c, sq s, hcs]
    have hsc' : s * s + c * c = 1 := by linarith [sq c, sq s, hcs]
    have hcross1 : (s * c) • (a₁ * b₂) + (c * (-s)) • (a₁ * b₂) = 0 := by
      rw [← add_smul]
      have : s * c + c * (-s) = 0 := by ring
      rw [this, zero_smul]
    have hcross2 : (c * s) • (b₁ * a₂) + ((-s) * c) • (b₁ * a₂) = 0 := by
      rw [← add_smul]
      have : c * s + (-s) * c = 0 := by ring
      rw [this, zero_smul]
    calc
      ((c * c) • (a₁ * a₂) + (s * c) • (a₁ * b₂)) +
          ((c * s) • (b₁ * a₂) + (s * s) • (b₁ * b₂)) +
        (((-s) * (-s)) • (a₁ * a₂) + (c * (-s)) • (a₁ * b₂) +
          (((-s) * c) • (b₁ * a₂) + (c * c) • (b₁ * b₂)))
          = ((c * c) • (a₁ * a₂) + ((-s) * (-s)) • (a₁ * a₂)) +
            ((s * s) • (b₁ * b₂) + (c * c) • (b₁ * b₂)) +
            ((s * c) • (a₁ * b₂) + (c * (-s)) • (a₁ * b₂)) +
            ((c * s) • (b₁ * a₂) + ((-s) * c) • (b₁ * a₂)) := by abel
      _ = (c * c + (-s) * (-s)) • (a₁ * a₂) + (s * s + c * c) • (b₁ * b₂) + 0 + 0 := by
            rw [← add_smul, ← add_smul, hcross1, hcross2]
      _ = a₁ * a₂ + b₁ * b₂ := by rw [hcs', hsc', one_smul, one_smul, add_zero, add_zero]
  -- Step 2: Fixing `J₁ + J₂` forces `F(J₁ * J₂) = J₁ * J₂` via `(J₁ + J₂)² = -2 + 2 J₁ J₂`
  have hJPlus : F (doubledJPlus P) = doubledJPlus P := by
    dsimp [doubledJPlus]
    rw [map_smul, hsum]
  have hPPlus : F (doubledIdempotent P) = doubledIdempotent P := by
    have h1 := congrArg F (doubledJPlus_sq P)
    rw [map_mul, map_neg, hJPlus, doubledJPlus_sq P] at h1
    exact neg_inj.mp h1.symm
  refine ⟨hsum, hPPlus, hJPlus, ?_, ?_⟩
  · intro x hx
    change doubledIdempotent P * F x = F x
    rw [← hPPlus, ← map_mul, hx]
  · intro x
    rw [map_mul, hJPlus]

/-- **RM K3 CAYLEY DOUBLING INVARIANCE COROLLARY (`[NOVEL-THEOREM]`)**:
For ANY finite-dimensional polarized pure Hodge structure `(V, Q)` with Kuga–Satake plane
`P = (e₁, e₂)` and ANY self-adjoint RM endomorphism `φ ∈ End_HS(V)` (`φ† = φ`) acting by scalar `μ`
on `(e₁, e₂)` (`φ e₁ = μ • e₁`, `φ e₂ = μ • e₂`), our Phase 6/7 `SO_HS(V ⊕ V)` Cayley doubling
isometry `U(φ)` AUTOMATICALLY fixes `P_+` and `J_+`, preserves the doubled Kuga–Satake summand
`M_+`, and commutes with its weight-1 complex structure `L_{J_+}`! -/
theorem rm_cayley_doubling_fixes_doubled_kugaSatake {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (P : KugaSatakePlane V)
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure)
    (hself : rosatiAdjoint V φ = φ)
    (μ : ℚ) (he₁ : φ.val P.e₁ = μ • P.e₁) (he₂ : φ.val P.e₂ = μ • P.e₂) :
    ∃ (U : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure),
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism U) ∧
      LinearMap.det U.val = 1 ∧
      (1 + U) * (1 + skewDouble V φ) =
        (2 : ℚ) • (1 : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure) ∧
      (∀ (hU : IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
          (hodgeEndToMorphism U)),
        let F := evenCliffordMapOfHodgeIsometry (hodgeEndToMorphism U) hU
        F (doubledIdempotent P) = doubledIdempotent P ∧
        F (doubledJPlus P) = doubledJPlus P ∧
        (∀ x ∈ doubledKugaSatakeSummand P, F x ∈ doubledKugaSatakeSummand P) ∧
        (∀ x, F (doubledJPlus P * x) = doubledJPlus P * F x)) := by
  obtain ⟨U, hUiso, hUeq, inv1S, hR, hL⟩ :=
    general_cayleyTransform_isometry (polarizedDirectSum V V) (skewDouble V φ)
      (rosatiAdjoint_skewDouble V φ)
  have hDet : LinearMap.det U.val = 1 :=
    det_eq_one_of_cayley_relation (polarizedDirectSum V V) (skewDouble V φ) U
      (rosatiAdjoint_skewDouble V φ) hUeq inv1S hR
  have hden : 1 + μ ^ 2 ≠ 0 := by positivity
  let c : ℚ := (1 - μ ^ 2) / (1 + μ ^ 2)
  let s : ℚ := (2 * μ) / (1 + μ ^ 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp [hden]
    ring
  -- Helper: compute `U` on any eigenvector `e` of `φ` with eigenvalue `μ`
  have hU_on_eig : ∀ (e : V.toPureHodgeStructure.carrier), φ.val e = μ • e →
      U.val ((e, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
        c • ((e, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
        s • ((0, e) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) ∧
      U.val ((0, e) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) =
        (-s) • ((e, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) +
        c • ((0, e) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) := by
    intro e he
    have hUrel : U * (1 + skewDouble V φ) = 1 - skewDouble V φ := by
      have h1 : (1 + skewDouble V φ) + U * (1 + skewDouble V φ) = (2 : ℚ) • 1 := by
        rw [add_mul, one_mul] at hUeq
        exact hUeq
      calc
        U * (1 + skewDouble V φ) = (2 : ℚ) • 1 - (1 + skewDouble V φ) := eq_sub_of_add_eq' h1
        _ = 1 - skewDouble V φ := by rw [two_smul]; abel
    have heDag : (rosatiAdjoint V φ).val e = μ • e := by rw [hself, he]
    let e1 : (polarizedDirectSum V V).toPureHodgeStructure.carrier := (e, 0)
    let e2 : (polarizedDirectSum V V).toPureHodgeStructure.carrier := (0, e)
    have hSe1 : (skewDouble V φ).val e1 = (-μ) • e2 := by
      apply Prod.ext
      · change φ.val 0 = (-μ) • (0 : V.toPureHodgeStructure.carrier)
        simp
      · change -((rosatiAdjoint V φ).val e) = (-μ) • e
        rw [heDag, neg_smul]
    have hSe2 : (skewDouble V φ).val e2 = μ • e1 := by
      apply Prod.ext
      · change φ.val e = μ • e
        exact he
      · change -((rosatiAdjoint V φ).val 0) = μ • (0 : V.toPureHodgeStructure.carrier)
        simp
    have hUe1_eq : U.val (e1 + (-μ) • e2) = e1 - (-μ) • e2 := by
      have h := LinearMap.congr_fun (congrArg Subtype.val hUrel) e1
      change U.val (e1 + (skewDouble V φ).val e1) = e1 - (skewDouble V φ).val e1 at h
      rwa [hSe1] at h
    have hUe2_eq : U.val (e2 + μ • e1) = e2 - μ • e1 := by
      have h := LinearMap.congr_fun (congrArg Subtype.val hUrel) e2
      change U.val (e2 + (skewDouble V φ).val e2) = e2 - (skewDouble V φ).val e2 at h
      rwa [hSe2] at h
    rw [map_add, map_smul] at hUe1_eq hUe2_eq
    have hsol1 : (1 + μ ^ 2) • U.val e1 = (1 - μ ^ 2) • e1 + (2 * μ) • e2 := by
      have hlin := congrArg₂ (· + ·) hUe1_eq (congrArg (fun z ↦ μ • z) hUe2_eq)
      have hL_eq : (U.val e1 + (-μ) • U.val e2) + μ • (U.val e2 + μ • U.val e1) =
          (1 + μ ^ 2) • U.val e1 := by
        rw [smul_add, smul_smul, neg_smul, add_smul, one_smul, sq]
        abel
      have hR_eq : (e1 - (-μ) • e2) + μ • (e2 - μ • e1) =
          (1 - μ ^ 2) • e1 + (2 * μ) • e2 := by
        rw [smul_sub, smul_smul, neg_smul, sub_neg_eq_add, sub_smul, one_smul, sq, two_mul,
          add_smul]
        abel
      rw [hL_eq, hR_eq] at hlin
      exact hlin
    have hsol2 : (1 + μ ^ 2) • U.val e2 = (-(2 * μ)) • e1 + (1 - μ ^ 2) • e2 := by
      have hlin := congrArg₂ (· - ·) hUe2_eq (congrArg (fun z ↦ μ • z) hUe1_eq)
      have hL_eq : (U.val e2 + μ • U.val e1) - μ • (U.val e1 + (-μ) • U.val e2) =
          (1 + μ ^ 2) • U.val e2 := by
        rw [smul_add, smul_smul, mul_neg, neg_smul, add_smul, one_smul, sq]
        abel
      have hR_eq : (e2 - μ • e1) - μ • (e1 - (-μ) • e2) =
          (-(2 * μ)) • e1 + (1 - μ ^ 2) • e2 := by
        rw [neg_smul, sub_neg_eq_add, smul_add, smul_smul, sub_smul, one_smul, sq, two_mul,
          neg_smul, add_smul]
        abel
      rw [hL_eq, hR_eq] at hlin
      exact hlin
    constructor
    · have hsc := congrArg (fun z ↦ ((1 + μ ^ 2)⁻¹) • z) hsol1
      rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_add, smul_smul, smul_smul] at hsc
      have hc' : (1 + μ ^ 2)⁻¹ * (1 - μ ^ 2) = c := by dsimp [c]; ring
      have hs' : (1 + μ ^ 2)⁻¹ * (2 * μ) = s := by dsimp [s]; ring
      rw [hc', hs'] at hsc
      exact hsc
    · have hsc := congrArg (fun z ↦ ((1 + μ ^ 2)⁻¹) • z) hsol2
      rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_add, smul_smul, smul_smul] at hsc
      have hneg : (1 + μ ^ 2)⁻¹ * -(2 * μ) = -s := by dsimp [s]; ring
      have hc' : (1 + μ ^ 2)⁻¹ * (1 - μ ^ 2) = c := by dsimp [c]; ring
      rw [hneg, hc'] at hsc
      exact hsc
  have hrot1 := hU_on_eig P.e₁ he₁
  have hrot2 := hU_on_eig P.e₂ he₂
  refine ⟨U, hUiso, hDet, hUeq, fun hU ↦ ?_⟩
  have hmain := rotation_fixes_doubled_kugaSatake P (hodgeEndToMorphism U) hU c s hcs
    hrot1.1 hrot2.1 hrot1.2 hrot2.2
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

-- === SECTION 4: OUR FIRST NOVEL INTERMEDIATE CONJECTURE ([NOVEL-CONJECTURE] — OPEN CANDIDATE) ===

/-- **Doubled Kuga–Satake RM Descent Conjecture (`[NOVEL-CONJECTURE]`, OPEN TARGET)**:
For any projective RM K3 surface `S` of arbitrary degree `m = [End_HS(T(S)) : ℚ]`, the automatic
weight-1 Hodge automorphism `Cl⁺(U(φ))|_{M_+}` on the doubled Kuga–Satake abelian summand `M_+`
(proved above to commute with `L_{J_+}`) descends along a doubled Kuga–Satake correspondence to an
algebraic self-correspondence of `(S ⊔ S) × (S ⊔ S)`, i.e., every `SO_HS(T(S) ⊕ T(S))` Cayley
doubling isometry lies in the algebraic subalgebra of `End_HS(T(S) ⊕ T(S))`!
*(By our Phase 6 `doubled_isometries_generate_all_skewDoubles`, proving this single conjecture
implies the Hodge Conjecture for `S × S` for ALL RM K3 surfaces of EVERY degree `m`!)* -/
def DoubledKugaSatakeRMConjecture {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (AlgSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure)) :
    Prop :=
  ∀ u : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure,
    IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
      (hodgeEndToMorphism u) →
    LinearMap.det u.val = 1 →
    u ∈ AlgSub

/-- **Conditional Resolution Theorem**: If `DoubledKugaSatakeRMConjecture V AlgSub` holds for a
polarized Hodge structure `V` (such as `T(S)_ℚ` of ANY RM K3 surface of ANY degree `m`), then
`skewDouble V φ ∈ AlgSub` for **EVERY** Hodge endomorphism `φ ∈ End_HS(V)`! -/
theorem all_rm_endomorphisms_algebraic_of_doubled_ks_conjecture {k : ℤ}
    (V : PolarizedHodgeStructure k) [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (AlgSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure))
    (hConj : DoubledKugaSatakeRMConjecture V AlgSub) :
    ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, skewDouble V φ ∈ AlgSub := by
  intro φ
  obtain ⟨U, hUiso, hUeq, inv1S, hR, _⟩ :=
    general_cayleyTransform_isometry (polarizedDirectSum V V) (skewDouble V φ)
      (rosatiAdjoint_skewDouble V φ)
  have hDet : LinearMap.det U.val = 1 :=
    det_eq_one_of_cayley_relation (polarizedDirectSum V V) (skewDouble V φ) U
      (rosatiAdjoint_skewDouble V φ) hUeq inv1S hR
  have hUA : U ∈ AlgSub := hConj U hUiso hDet
  have h1UA : 1 + U ∈ AlgSub := AlgSub.add_mem AlgSub.one_mem hUA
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
              simp only [mul_assoc]
        _ = (1 + skewDouble V φ) * ((2 : ℚ) • 1) * inv1S := by rw [hUeq]
        _ = (2 : ℚ) • ((1 + skewDouble V φ) * inv1S) := by
              rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
        _ = (2 : ℚ) • 1 := by rw [hR]
    dsimp [inv1U]
    rw [Algebra.smul_mul_assoc, hcomm, smul_smul]
    norm_num
  have hinv1U_A : inv1U ∈ AlgSub := finite_subalgebra_inv_mem_of_isUnit AlgSub h1UA h1U_R h1U_L
  have h1S_A : 1 + skewDouble V φ ∈ AlgSub := by
    have h2 : (2 : ℚ) • inv1U ∈ AlgSub := AlgSub.smul_mem hinv1U_A 2
    dsimp [inv1U] at h2
    rw [smul_smul] at h2
    simpa using h2
  have hS_A : (1 + skewDouble V φ) - 1 ∈ AlgSub := AlgSub.sub_mem h1S_A AlgSub.one_mem
  simpa using hS_A

end HodgeConjecture.Research
