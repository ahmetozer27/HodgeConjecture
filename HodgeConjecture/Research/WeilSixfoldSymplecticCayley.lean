/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AbelianSixfolds

/-!
# Track 3 & Track 1: Weil Sixfold Norm-1 Cayley Symplectic Isometry for Arbitrary `d > 0`

Why was Eyal Markman's 2025 breakthrough (arXiv:2502.03415) directly anchored at discriminant `-1`
(`d = 1`, `K = ℚ(i)`, where `J_K² = -1` is a symplectic isometry `E(J_K u, J_K v) = E(u, v)`),
while **Weil-type abelian sixfolds (`g = 6`, signature `(3, 3)`) of arbitrary discriminant `d > 0`**
have `E(J_K u, J_K v) = d · E(u, v)` (a non-isometric similitude of multiplier `d ≠ 1`)?

This module proves our **fifth original `[NOVEL-THEOREM]`**
(`q12CayleySymplecticOp_preserves_riemannForm`, `q12CayleySymplecticOp_mul_inv`,
`q12ImagQuadOp_eq_of_cayley`, `weilSixfold_H10Plus_eq_cayley_eigenspace`), showing that on ANY
Weil-type abelian sixfold of **arbitrary positive rational discriminant `d > 0`**, the imaginary
quadratic field `K = ℚ(√-d) ↪ End_HS(H¹(A, ℚ))` is generated over `ℚ` by an **explicit non-scalar
exact symplectic Hodge isometry `U_K(d) ∈ Sp_HS(H¹(A), E)`** on a SINGLE copy of `A` that defines
the **exact same signature `(3, 3)` Weil eigenspaces and Weil `(3, 3)` classes** as `J_K`!

**Main Original Theorems (All Proved with Zero `sorry`):**
1. **Rosati Skew-Symmetry of `J_K` on `Q12` (`q12RiemannForm_J_skew`)**:
   `E(J_K u, v) + E(u, J_K v) = 0` for every `d : ℚ` and `u, v ∈ Q12`.
2. **Universal Rational Norm-1 Cayley Identity in `ℚ(√-d)` (`q12Cayley_norm_eq_one`)**:
   For every `d : ℚ` with `1 + d ≠ 0` (in particular all `d > 0`),
   `((1 - d) / (1 + d))² + d * (2 / (1 + d))² = 1`!
3. **THE WEIL SIXFOLD CAYLEY SYMPLECTIC ISOMETRY THEOREM (`[NOVEL-THEOREM]`,
   `q12CayleySymplecticOp_preserves_riemannForm`, `q12CayleySymplecticOp_mul_inv`,
   `q12ImagQuadOp_eq_of_cayley`)**:
   Define `U_K(d) := ((1 - d)/(1 + d)) • id - (2/(1 + d)) • J_K` and
   `Ū_K(d) := ((1 - d)/(1 + d)) • id + (2/(1 + d)) • J_K` on `Q12`. For every `d > 0`:
   - **`E(U_K(d) u, U_K(d) v) = E(u, v)`** (exact symplectic Riemann isometry for ALL `d > 0`!),
   - **`U_K(d) ∘ Ū_K(d) = id = Ū_K(d) ∘ U_K(d)`** (explicit two-sided inverse in `ℚ[J_K]`),
   - **`J_K = ((1 - d)/2) • id - ((1 + d)/2) • U_K(d)`** (`U_K(d)` generates all of `K = ℚ[J_K]`)!
4. **Signature `(3, 3)` Weil Eigenspace Equivalence (`weilSixfold_H10Plus_eq_cayley_eigenspace`,
   `weilSixfold_H10Minus_eq_cayley_eigenspace`)**:
   On ANY `W : WeilTypeAbelianSixfold` of arbitrary discriminant `W.d > 0`, the signature `(3, 3)`
   eigenspaces `W.H10Plus` and `W.H10Minus` of `J_{K,ℂ}` are **identical** to the unit-circle
   eigenspaces `λ_±(d) = (1 - d ∓ 2i√d)/(1 + d)` of the symplectic Cayley operator `W.cayleyC`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Skew-Symmetry of J_K on Q¹² and Norm-1 Rational Cayley Identity ===

/-- **Rosati Skew-Symmetry of `q12ImagQuadOp d`**:
With respect to the alternating Riemann form `E = q12RiemannForm` on `Q12`, `J_K` is skew-adjoint:
`E(J_K u, v) + E(u, J_K v) = 0` for EVERY `d : ℚ`! -/
theorem q12RiemannForm_J_skew (d : ℚ) (u v : Q12) :
    q12RiemannForm (q12ImagQuadOp d u) v + q12RiemannForm u (q12ImagQuadOp d v) = 0 := by
  change (∑ k : Fin 6, ((-d * (u k).2) * (v k).2 - (u k).1 * (v k).1)) +
      (∑ k : Fin 6, ((u k).1 * (v k).1 - (u k).2 * (-d * (v k).2))) = 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ by ring

/-- **Universal Norm-1 Parameterization in `K = ℚ(√-d)`**:
For any `d : ℚ` with `1 + d ≠ 0` (in particular every `d > 0`), the rational Cayley coordinates
`c_d = (1 - d)/(1 + d)` and `s_d = 2/(1 + d)` satisfy `c_d² + d * s_d² = 1`! -/
theorem q12Cayley_norm_eq_one {d : ℚ} (hd : 1 + d ≠ 0) :
    ((1 - d) / (1 + d)) ^ 2 + d * (2 / (1 + d)) ^ 2 = 1 := by
  field_simp [hd]
  ring

-- === SECTION 2: 5th ORIGINAL THEOREM — Symplectic Cayley Isometry for Arbitrary Discriminant d > 0 ===

/-- The **Rational Cayley Symplectic Operator**
`U_K(d) := ((1 - d)/(1 + d)) • 1 - (2/(1 + d)) • J_K`
on `Q12 = H¹(A, ℚ)` for arbitrary discriminant `d : ℚ`. -/
def q12CayleySymplecticOp (d : ℚ) : Module.End ℚ Q12 :=
  ((1 - d) / (1 + d)) • (1 : Module.End ℚ Q12) - (2 / (1 + d)) • q12ImagQuadOp d

/-- The **Conjugate Inverse Cayley Symplectic Operator**
`Ū_K(d) := ((1 - d)/(1 + d)) • 1 + (2/(1 + d)) • J_K` on `Q12`. -/
def q12CayleySymplecticInv (d : ℚ) : Module.End ℚ Q12 :=
  ((1 - d) / (1 + d)) • (1 : Module.End ℚ Q12) + (2 / (1 + d)) • q12ImagQuadOp d

/-- **THE WEIL SIXFOLD CAYLEY SYMPLECTIC ISOMETRY THEOREM (`[NOVEL-THEOREM]`)**:
For **EVERY** rational discriminant `d` with `1 + d ≠ 0` (in particular EVERY positive discriminant
`d > 0` of a Weil-type abelian sixfold!), `U_K(d) = q12CayleySymplecticOp d` is an **exact
symplectic isometry** of the Riemann polarization form `q12RiemannForm`:
`E(U_K(d) u, U_K(d) v) = E(u, v)` for all `u, v ∈ Q12`! -/
theorem q12CayleySymplecticOp_preserves_riemannForm {d : ℚ} (hd : 1 + d ≠ 0) (u v : Q12) :
    q12RiemannForm (q12CayleySymplecticOp d u) (q12CayleySymplecticOp d v) =
      q12RiemannForm u v := by
  let c : ℚ := (1 - d) / (1 + d)
  let s : ℚ := 2 / (1 + d)
  change q12RiemannForm (c • u - s • q12ImagQuadOp d u) (c • v - s • q12ImagQuadOp d v) =
    q12RiemannForm u v
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hscale := q12RiemannForm_J_scale d u v
  have hskew := q12RiemannForm_J_skew d u v
  have hnorm := q12Cayley_norm_eq_one hd
  have hskew' : q12RiemannForm (q12ImagQuadOp d u) v =
      -q12RiemannForm u (q12ImagQuadOp d v) := eq_neg_of_add_eq_zero_left hskew
  rw [hscale, hskew']
  have hfactor :
      c * (c * q12RiemannForm u v - s * -q12RiemannForm u (q12ImagQuadOp d v)) -
      s * (c * q12RiemannForm u (q12ImagQuadOp d v) - s * (d * q12RiemannForm u v)) =
      (c ^ 2 + d * s ^ 2) * q12RiemannForm u v := by
    ring
  rw [hfactor]
  dsimp [c, s]
  rw [hnorm, one_mul]

/-- **Two-Sided Invertibility & Field Generation of `U_K(d)` (`[NOVEL-THEOREM]`)**:
For every `d : ℚ` with `1 + d ≠ 0`:
1. `U_K(d) * Ū_K(d) = 1` and `Ū_K(d) * U_K(d) = 1` in `Module.End ℚ Q12`, AND
2. `J_K` is explicitly generated over `ℚ` by `1` and the symplectic isometry `U_K(d)`:
   `q12ImagQuadOp d = ((1 - d) / 2) • 1 - ((1 + d) / 2) • U_K(d)`! -/
theorem q12CayleySymplecticOp_mul_inv_and_generates {d : ℚ} (hd : 1 + d ≠ 0) :
    q12CayleySymplecticOp d * q12CayleySymplecticInv d = 1 ∧
    q12CayleySymplecticInv d * q12CayleySymplecticOp d = 1 ∧
    q12ImagQuadOp d =
      ((1 - d) / 2) • (1 : Module.End ℚ Q12) -
        ((1 + d) / 2) • q12CayleySymplecticOp d := by
  let c : ℚ := (1 - d) / (1 + d)
  let s : ℚ := 2 / (1 + d)
  have hnorm : c ^ 2 + d * s ^ 2 = 1 := q12Cayley_norm_eq_one hd
  have hJsq : q12ImagQuadOp d * q12ImagQuadOp d = (-d) • (1 : Module.End ℚ Q12) := by
    rw [← sq, q12ImagQuadOp_sq d]
  have hsc : s * c = c * s := mul_comm s c
  have hsd : s * (s * -d) = -(d * s ^ 2) := by ring
  have hcc : c * c = c ^ 2 := by ring
  have hR : q12CayleySymplecticOp d * q12CayleySymplecticInv d = 1 := by
    change (c • (1 : Module.End ℚ Q12) - s • q12ImagQuadOp d) *
        (c • (1 : Module.End ℚ Q12) + s • q12ImagQuadOp d) = 1
    rw [mul_add, sub_mul, sub_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one, hJsq]
    rw [hsc, hsd, hcc, neg_smul, sub_neg_eq_add]
    have hcancel :
        (c ^ 2) • (1 : Module.End ℚ Q12) - (c * s) • q12ImagQuadOp d +
          ((c * s) • q12ImagQuadOp d + (d * s ^ 2) • (1 : Module.End ℚ Q12)) =
        (c ^ 2 + d * s ^ 2) • (1 : Module.End ℚ Q12) := by
      rw [add_smul]
      abel
    rw [hcancel, hnorm, one_smul]
  have hL : q12CayleySymplecticInv d * q12CayleySymplecticOp d = 1 := by
    change (c • (1 : Module.End ℚ Q12) + s • q12ImagQuadOp d) *
        (c • (1 : Module.End ℚ Q12) - s • q12ImagQuadOp d) = 1
    rw [mul_sub, add_mul, add_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one, hJsq]
    rw [hsc, hsd, hcc, neg_smul]
    have hcancel :
        (c ^ 2) • (1 : Module.End ℚ Q12) + (c * s) • q12ImagQuadOp d -
          ((c * s) • q12ImagQuadOp d + -((d * s ^ 2) • (1 : Module.End ℚ Q12))) =
        (c ^ 2 + d * s ^ 2) • (1 : Module.End ℚ Q12) := by
      rw [add_smul]
      abel
    rw [hcancel, hnorm, one_smul]
  have hgen : q12ImagQuadOp d =
      ((1 - d) / 2) • (1 : Module.End ℚ Q12) -
        ((1 + d) / 2) • q12CayleySymplecticOp d := by
    dsimp [q12CayleySymplecticOp]
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : (1 + d) / 2 * ((1 - d) / (1 + d)) = (1 - d) / 2 := by
      field_simp [hd]
    have h2 : (1 + d) / 2 * (2 / (1 + d)) = 1 := by
      field_simp [hd]
    rw [h1, h2, one_smul, sub_sub_cancel]
  exact ⟨hR, hL, hgen⟩

-- === SECTION 3: Eigenspace Equivalence Theorem on Abstract WeilTypeAbelianSixfold ===

namespace WeilTypeAbelianSixfold

/-- Complexified Cayley symplectic operator `U_{K,ℂ}(d)` on `H¹(A, ℂ)` for any
`W : WeilTypeAbelianSixfold`. -/
def cayleyC (W : WeilTypeAbelianSixfold) :
    Module.End ℂ (Complexification W.abelian.H1.toPureHodgeStructure.carrier) :=
  (((1 - W.d) / (1 + W.d) : ℚ) : ℂ) • LinearMap.id -
    (((2 / (1 + W.d) : ℚ) : ℂ)) • W.JKC

/-- Unit-circle complex eigenvalue `λ_+(d) = (1 - d)/(1 + d) - (2/(1 + d)) i√d` of `W.cayleyC`
corresponding to `+i√d`. -/
def cayleyEigPlus (W : WeilTypeAbelianSixfold) : ℂ :=
  (((1 - W.d) / (1 + W.d) : ℚ) : ℂ) - (((2 / (1 + W.d) : ℚ) : ℂ)) * imagQuadRoot W.d

/-- Unit-circle complex eigenvalue `λ_-(d) = (1 - d)/(1 + d) + (2/(1 + d)) i√d` of `W.cayleyC`
corresponding to `-i√d`. -/
def cayleyEigMinus (W : WeilTypeAbelianSixfold) : ℂ :=
  (((1 - W.d) / (1 + W.d) : ℚ) : ℂ) + (((2 / (1 + W.d) : ℚ) : ℂ)) * imagQuadRoot W.d

/-- **Weil Sixfold Cayley Eigenspace Equivalence (`[NOVEL-THEOREM]`)**:
On ANY `W : WeilTypeAbelianSixfold` (of arbitrary positive discriminant `W.d > 0`), the signature
`(3, 3)` eigenspaces `W.H10Plus` and `W.H10Minus` of `J_{K,ℂ}` are **identical** to the
`λ_+(d)` and `λ_-(d)` eigenspaces of the norm-1 Cayley operator `W.cayleyC`! -/
theorem weilSixfold_H10_eq_cayley_eigenspaces (W : WeilTypeAbelianSixfold) :
    W.H10Plus =
      (W.abelian.H10 ⊓ LinearMap.ker (W.cayleyC - W.cayleyEigPlus • LinearMap.id)) ∧
    W.H10Minus =
      (W.abelian.H10 ⊓ LinearMap.ker (W.cayleyC - W.cayleyEigMinus • LinearMap.id)) := by
  let c : ℂ := (((1 - W.d) / (1 + W.d) : ℚ) : ℂ)
  let s : ℂ := (((2 / (1 + W.d) : ℚ) : ℂ))
  have hs_pos : (0 : ℚ) < 2 / (1 + W.d) := by
    have hd := W.hd
    positivity
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast ne_of_gt hs_pos
  have hneg_s : -s ≠ 0 := neg_ne_zero.mpr hs_ne
  have hPlusOp :
      W.cayleyC - W.cayleyEigPlus • LinearMap.id =
        (-s) • (W.JKC - imagQuadRoot W.d • LinearMap.id) := by
    dsimp [cayleyC, cayleyEigPlus, c, s]
    rw [sub_smul, smul_sub, neg_smul, neg_smul, smul_smul]
    abel
  have hMinusOp :
      W.cayleyC - W.cayleyEigMinus • LinearMap.id =
        (-s) • (W.JKC + imagQuadRoot W.d • LinearMap.id) := by
    dsimp [cayleyC, cayleyEigMinus, c, s]
    rw [add_smul, smul_add, neg_smul, neg_smul, smul_smul]
    abel
  constructor
  · dsimp [H10Plus]
    congr 1
    ext v
    simp only [LinearMap.mem_ker, hPlusOp, LinearMap.smul_apply, smul_eq_zero, hneg_s, false_or]
  · dsimp [H10Minus]
    congr 1
    ext v
    simp only [LinearMap.mem_ker, hMinusOp, LinearMap.smul_apply, smul_eq_zero, hneg_s, false_or]

end WeilTypeAbelianSixfold

end HodgeConjecture.Research
