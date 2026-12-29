/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.PhantomPrimitivityAndSecantPinch
public import HodgeConjecture.DefectAlgebra.DeformationDefectAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing

/-!
# Phase 49A: Abelian 4-Fold All-Rank Semiregularity Wall & `SU(2,2)` Horizontal Window

This standalone module proves two original structural results **without even defining a single new
`structure`** (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`, `0 opaque`), by applying the Phase 48A
(`DeformationDefectAlgebra`) and Phase 41B–42A (Atiyah–Buchweitz–Flenner semiregularity) engines
to Abelian 4-folds `A_t` and their 6-fold lift `B_t = A_t × E²`:

1. **Section 1 — Universal `sl₂` Even-Degree Blindness & Abelian 4-Fold All-Rank Wall**:
   - `sl2_sq_eq_half_trace_smul_one` & `sl2_even_semireg_eq_zero`: Over any commutative `ℚ`-algebra
     `R`, for traceless `Δ, η ∈ sl₂(R)`, `Δ² = (1/2) tr(Δ²) · I₂` and for all `k : ℕ`,
     **`tr(η · Δ^{2k}) = 0`** (in particular `σ₂ ≡ 0` on a 4-fold!).
   - `abelianFourfold_allRank_semireg_not_injective` &
     `abelianFourfold_fullEnd_semireg_not_injective`: On any Abelian 4-fold
     (`h^{0,2} = 6, h^{1,3} = 16, h^{2,4} = 6`), for **ALL ranks `r ≥ 2`**, the Buchweitz–Flenner
     semiregularity map `σ_total` cannot be injective (`dim ker σ ≥ 2`, and `≥ 26` for `r ≥ 3`)!
   - `k3Prod_semireg_open_window_vs_abelianFourfold_wall`: Sharp contrast — on `K3 × K3`
     (`h^{0,2} = 2, h^{1,3} = 40, h^{2,4} = 2`), `r ∈ {2, 3, 4}` is completely open (`2(r²-1) ≤ 42`).
   - `sixfold_semireg_exact_window_three_to_five`: On the 6-fold `B_t = A_t × E²`, once `r = 2`
     (`sl₂` cubic blindness) and `r ≥ 6` (pigeonhole `525 > 480`) are eliminated, the **sole open
     vector bundle semiregularity window is precisely `r ∈ {3, 4, 5}`** (`120, 225, 360 ≤ 480`)!
   - `deformationDefect_abelianFourfold_semireg_obstruction_wall`: In the Phase 48A
     `DeformationDefectAlgebra` setting, necessity of `ker D.sigma ≠ ⊥` for an Abelian 4-fold.

2. **Section 2 — `B_t = A_t × E²` Horizontal `(1,1)`-Curvature Blindness & 42D `SU(2,2)`-Horizontal Subalgebra**:
   - `su22HorH11Subspace δ` & `su22HorH11Algebra δ`: The 5-dimensional `(1,1)`-space `ℚ · Ω_A ⊕ H^{1,1}(E²)`
     that remains horizontal as `A_t` varies in the 4-fold Weil family while `E²` stays fixed.
   - `horizontal_curvature_trace_mem_su22HorH11Algebra` & `horizontal_curvature_blind_to_weil`:
     For **ANY** `r × r` curvature matrix `Δ` with entries in the horizontal `(1,1)`-space, all traces
     `tr(Δ^k)` remain in pure Lefschetz (`lefschetzAlgA δ`) under `E²`-contraction, cannot reach any
     nonzero Weil class, and have `intB` pairing **0** with `weilFormB.1, weilFormB.2`!
   - `su22_weilFourfold_exact_identities`: On `A_t`, `Ω_A ∧ w_A = 0`, `w_re · w_im = 0`,
     `w_re² = w_im² = (1/3) Ω_A⁴`, `(1,1)`-pair expansion `a_im b_im - a_re b_re = w_re`, and the
     6-square identity `∑ x_i² = -Ω_A²`.
   - `su22_horizontal_strictly_larger_than_su33` &
     `su22_horizontal_weil_class_recovers_full_weilSpace`: The true horizontal subalgebra `SU(2,2)` of
     the 4-fold Weil family strictly contains Markman's `SU(3,3)` subalgebra (`pullA weilReA ∈ SU(2,2)
     \ SU(3,3)`), and any `SU(2,2)`-horizontal Weil class recovers all of `W_K(A_t)`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === SECTION 1: Universal sl₂ Even-Degree Blindness & Abelian 4-Fold All-Rank Wall ===

section AbelianFourfoldSemiregularityWall

/-- **UNIVERSAL `sl₂` SQUARE IDENTITY (`sl2_sq_eq_half_trace_smul_one`)**:
For every commutative `ℚ`-algebra `R` and traceless `Δ ∈ sl₂(R)` (`tr Δ = 0`),
`Δ² = ((1 / 2 : ℚ) • tr(Δ²)) • I₂` holds. -/
theorem sl2_sq_eq_half_trace_smul_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (Δ : Matrix (Fin 2) (Fin 2) R) (htr : Matrix.trace Δ = 0) :
    Δ ^ 2 = (((1 / 2 : ℚ) • Matrix.trace (Δ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  have htr' : Δ 0 0 + Δ 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have h11 : Δ 1 1 = -Δ 0 0 := eq_neg_of_add_eq_zero_right htr'
  have hhalf : ∀ x : R, (1 / 2 : ℚ) • (x + x) = x := fun x ↦ by
    rw [← two_smul ℚ x, smul_smul]; norm_num
  have htr2 : Matrix.trace (Δ ^ 2) =
      (Δ 0 0 * Δ 0 0 + Δ 0 1 * Δ 1 0) + (Δ 0 0 * Δ 0 0 + Δ 0 1 * Δ 1 0) := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h11]
    ring
  rw [htr2, hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, h11] <;>
    ring

/-- **UNIVERSAL `sl₂` EVEN-DEGREE SEMIREGULARITY BLINDNESS (`sl2_even_semireg_eq_zero`)**:
For every commutative `ℚ`-algebra `R`, every traceless `Δ, η ∈ sl₂(R)`, and **EVERY `k : ℕ`**,
`tr(η · Δ^{2k}) = 0` vanishes identically! In particular, `σ₂(η) = 0` for `k = 1` on 4-folds. -/
theorem sl2_even_semireg_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (Δ η : Matrix (Fin 2) (Fin 2) R) (hΔ : Matrix.trace Δ = 0) (hη : Matrix.trace η = 0)
    (k : ℕ) :
    Matrix.trace (η * Δ ^ (2 * k)) = 0 := by
  set c : R := (1 / 2 : ℚ) • Matrix.trace (Δ ^ 2)
  have hpow : ∀ n : ℕ, Δ ^ (2 * n) = (c ^ n) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih,
        sl2_sq_eq_half_trace_smul_one Δ hΔ]
      rw [pow_succ c m, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  rw [hpow k, mul_smul_comm, mul_one, Matrix.trace_smul, hη, smul_zero]

/-- **ABELIAN 4-FOLD ALL-RANK SEMIREGULARITY WALL
(`abelianFourfold_allRank_semireg_not_injective`)**:
On any Abelian 4-fold (`h^{0,2} = 6, h^{1,3} = 16, h^{2,4} = 6`), for **EVERY rank `r ≥ 2`**
and every semiregularity map `σ = (σ₁, σ₂) : sl_r ⊗ H^{0,2}(A) → H^{1,3}(A) × H^{2,4}(A)`
satisfying `σ₂ = 0` via `sl₂` even-degree blindness when `r = 2`:
1. `2 ≤ dim_ℚ(ker σ)` (i.e. `σ` can **NEVER be injective**!),
2. For `r ≥ 3`, `6(r² - 1) - 22 ≤ dim_ℚ(ker σ)` (in particular `≥ 26` for `r = 3`)! -/
theorem abelianFourfold_allRank_semireg_not_injective
    (r : ℕ) (hr : 2 ≤ r) {V W₁ W₂ : Type*}
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W₁] [Module ℚ W₁] [Module.Finite ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [Module.Finite ℚ W₂]
    (hV : Module.finrank ℚ V = 6 * (r ^ 2 - 1))
    (hW₁ : Module.finrank ℚ W₁ = 16)
    (hW₂ : Module.finrank ℚ W₂ = 6)
    (σ₁ : V →ₗ[ℚ] W₁) (σ₂ : V →ₗ[ℚ] W₂)
    (hr2 : r = 2 → σ₂ = 0) :
    2 ≤ Module.finrank ℚ (LinearMap.ker (σ₁.prod σ₂)) ∧
    (3 ≤ r → 6 * (r ^ 2 - 1) - 22 ≤ Module.finrank ℚ (LinearMap.ker (σ₁.prod σ₂))) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (σ₁.prod σ₂)
  have hrng_le : Module.finrank ℚ (LinearMap.range (σ₁.prod σ₂)) ≤ 22 := by
    have h1 := Submodule.finrank_le (LinearMap.range (σ₁.prod σ₂))
    rw [Module.finrank_prod, hW₁, hW₂] at h1
    exact h1
  have hge3 : 3 ≤ r → 6 * (r ^ 2 - 1) - 22 ≤ Module.finrank ℚ (LinearMap.ker (σ₁.prod σ₂)) := by
    intro h3
    rw [hV] at hrn
    omega
  refine ⟨?_, hge3⟩
  by_cases h2 : r = 2
  · have hσ2 : σ₂ = 0 := hr2 h2
    have hker_eq : LinearMap.ker (σ₁.prod σ₂) = LinearMap.ker σ₁ := by
      ext v
      simp [LinearMap.mem_ker, hσ2]
    rw [hker_eq]
    have hrn1 := LinearMap.finrank_range_add_finrank_ker σ₁
    have hle1 : Module.finrank ℚ (LinearMap.range σ₁) ≤ 16 := by
      have h1 := Submodule.finrank_le (LinearMap.range σ₁)
      rwa [hW₁] at h1
    rw [hV, h2] at hrn1
    omega
  · have h3 : 3 ≤ r := by omega
    have hker := hge3 h3
    have hsq : 9 ≤ r ^ 2 := by nlinarith
    omega

/-- **ALL-RANK WALL EVEN ON THE FULL `End(E) = ℚ·I_r ⊕ sl_r`
(`abelianFourfold_fullEnd_semireg_not_injective`)**:
Even when the trace piece (`σ₀ : T ⊕ V → W₀`, vanishing on `V`) is included, restricting to
`V = sl_r ⊗ H^{0,2}(A)` forces `2 ≤ dim_ℚ(ker σ_total)` for every `r ≥ 2`! -/
theorem abelianFourfold_fullEnd_semireg_not_injective
    (r : ℕ) (hr : 2 ≤ r) {T V W₀ W₁ W₂ : Type*}
    [AddCommGroup T] [Module ℚ T] [Module.Finite ℚ T]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W₀] [Module ℚ W₀] [Module.Finite ℚ W₀]
    [AddCommGroup W₁] [Module ℚ W₁] [Module.Finite ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [Module.Finite ℚ W₂]
    (hV : Module.finrank ℚ V = 6 * (r ^ 2 - 1))
    (hW₁ : Module.finrank ℚ W₁ = 16) (hW₂ : Module.finrank ℚ W₂ = 6)
    (σ₀ : (T × V) →ₗ[ℚ] W₀) (σ₁ : (T × V) →ₗ[ℚ] W₁) (σ₂ : (T × V) →ₗ[ℚ] W₂)
    (hσ₀_V : ∀ v : V, σ₀ (0, v) = 0)
    (hr2 : r = 2 → ∀ v : V, σ₂ (0, v) = 0) :
    2 ≤ Module.finrank ℚ (LinearMap.ker (σ₀.prod (σ₁.prod σ₂))) := by
  let inrV : V →ₗ[ℚ] T × V := LinearMap.inr ℚ T V
  let f₁ : V →ₗ[ℚ] W₁ := σ₁.comp inrV
  let f₂ : V →ₗ[ℚ] W₂ := σ₂.comp inrV
  have hf2 : r = 2 → f₂ = 0 := fun h2 ↦ by
    apply LinearMap.ext; intro v; exact hr2 h2 v
  have hbase := (abelianFourfold_allRank_semireg_not_injective r hr hV hW₁ hW₂ f₁ f₂ hf2).1
  let mapK : LinearMap.ker (f₁.prod f₂) →ₗ[ℚ] LinearMap.ker (σ₀.prod (σ₁.prod σ₂)) :=
    { toFun := fun v ↦ ⟨(0, v.val), by
        rw [LinearMap.mem_ker]
        have hv := v.prop
        rw [LinearMap.mem_ker] at hv
        have h1 : σ₁ (0, v.val) = 0 := congrArg Prod.fst hv
        have h2 : σ₂ (0, v.val) = 0 := congrArg Prod.snd hv
        exact Prod.ext (hσ₀_V v.val) (Prod.ext h1 h2)⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hinj : Function.Injective mapK := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker (σ₀.prod (σ₁.prod σ₂)) ↦ z.val.2) hab
  exact le_trans hbase (LinearMap.finrank_le_finrank_of_injective hinj)

/-- **`K3 × K3` OPEN WINDOW vs. ABELIAN 4-FOLD WALL
(`k3Prod_semireg_open_window_vs_abelianFourfold_wall`)**:
1. On `K3 × K3` (`h^{0,2} = 2, h^{1,3} = 40, h^{2,4} = 2`), all ranks `r ∈ {2, 3, 4}` bypass the
   pigeonhole obstruction (`6 ≤ 40`, `16 ≤ 42`, `30 ≤ 42`) — a quantitative explanation of why
   Buskin–Huybrechts Mukai bundles can work on `K3 × K3`!
2. In contrast, on Abelian 4-folds (`h^{0,2} = 6, h^{1,3} = 16, h^{2,4} = 6`), no `r ≥ 2` remains
   open (`r = 2`: `18 > 16`; `r ≥ 3`: `6(r² - 1) ≥ 48 > 22`)! -/
theorem k3Prod_semireg_open_window_vs_abelianFourfold_wall :
    (2 * (2 ^ 2 - 1) ≤ 40 ∧ 2 * (3 ^ 2 - 1) ≤ 40 + 2 ∧ 2 * (4 ^ 2 - 1) ≤ 40 + 2) ∧
    (40 + 2 < 2 * (5 ^ 2 - 1)) ∧
    (16 < 6 * (2 ^ 2 - 1) ∧ ∀ r : ℕ, 3 ≤ r → 16 + 6 < 6 * (r ^ 2 - 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun r hr ↦ ?_⟩
  have hsq : 9 ≤ r ^ 2 := by nlinarith
  omega

/-- **6-FOLD `B_t = A_t × E²` SOLE OPEN RANK WINDOW `r ∈ {3, 4, 5}`
(`sixfold_semireg_exact_window_three_to_five`)**:
On the Abelian 6-fold `B_t = A_t × E²` (`h^{0,2} = 15`, target total `120+225+120+15 = 480`):
1. `r = 2`: Over any commutative ring, the `sl₂` cubic trace vanishes (`tr(Δ³) = 0`), blind to Weil `(3,3)`!
2. `r ∈ {3, 4, 5}`: No pigeonhole obstruction (`120, 225, 360 ≤ 480`)!
3. `r ≥ 6`: `15(r² - 1) ≥ 525 > 480` pigeonhole wall forces a nontrivial kernel (`≥ 45`)! -/
theorem sixfold_semireg_exact_window_three_to_five :
    (∀ (Δ : Matrix (Fin 2) (Fin 2) EvenCohB), Matrix.trace Δ = 0 →
      Matrix.trace (Δ ^ 3) = 0) ∧
    (Nat.choose 6 2 = 15 ∧
      Nat.choose 6 1 * Nat.choose 6 3 + Nat.choose 6 2 * Nat.choose 6 4 +
      Nat.choose 6 3 * Nat.choose 6 5 + Nat.choose 6 4 * Nat.choose 6 6 = 480) ∧
    (∀ r : ℕ, 3 ≤ r → r ≤ 5 → 15 * (r ^ 2 - 1) ≤ 480) ∧
    (∀ r : ℕ, 6 ≤ r → 480 < 15 * (r ^ 2 - 1)) := by
  refine ⟨fun Δ hΔ ↦ @sl2_commRing_cube_trace_eq_zero EvenCohB (evenSubalgebraCommRing 12) Δ hΔ,
    by decide, fun r h3 h5 ↦ ?_, fun r h6 ↦ ?_⟩
  · interval_cases r <;> norm_num
  · have hsq : 36 ≤ r ^ 2 := by nlinarith
    omega

/-- **PHASE 48A `DeformationDefectAlgebra` CONNECTION
(`deformationDefect_abelianFourfold_semireg_obstruction_wall`)**:
In any `DeformationDefectAlgebra` whose obstruction space carries the traceless obstruction space
(`dim = 6(r²-1)`) of a rank `r ≥ 2` bundle on an Abelian 4-fold and whose semiregularity maps to
`H^{1,3} × H^{2,4}` (`16 + 6`, with `σ₂ = 0` for `r = 2`), `D.sigma` cannot be injective
(`LinearMap.ker D.sigma ≠ ⊥`, `2 ≤ dim_ℚ(ker D.sigma)`). -/
theorem deformationDefect_abelianFourfold_semireg_obstruction_wall
    (D : DeformationDefectAlgebra.{0}) (r : ℕ) (hr : 2 ≤ r)
    {W₁ W₂ : Type}
    [AddCommGroup W₁] [Module ℚ W₁] [Module.Finite ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [Module.Finite ℚ W₂]
    (hOb : Module.finrank ℚ D.obsSpace = 6 * (r ^ 2 - 1))
    (hW₁ : Module.finrank ℚ W₁ = 16) (hW₂ : Module.finrank ℚ W₂ = 6)
    (eTgt : D.semiSpace ≃ₗ[ℚ] W₁ × W₂)
    (hr2 : r = 2 → (LinearMap.snd ℚ W₁ W₂).comp (eTgt.toLinearMap.comp D.sigma) = 0) :
    2 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) ∧ LinearMap.ker D.sigma ≠ ⊥ := by
  let σ₁ : D.obsSpace →ₗ[ℚ] W₁ := (LinearMap.fst ℚ W₁ W₂).comp (eTgt.toLinearMap.comp D.sigma)
  let σ₂ : D.obsSpace →ₗ[ℚ] W₂ := (LinearMap.snd ℚ W₁ W₂).comp (eTgt.toLinearMap.comp D.sigma)
  have hker_eq : LinearMap.ker (σ₁.prod σ₂) = LinearMap.ker D.sigma := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have h1 : (eTgt (D.sigma x)).1 = 0 := congrArg Prod.fst hx
      have h2 : (eTgt (D.sigma x)).2 = 0 := congrArg Prod.snd hx
      exact eTgt.injective (by rw [map_zero]; exact Prod.ext h1 h2)
    · intro hx
      exact Prod.ext (by change (eTgt (D.sigma x)).1 = 0; rw [hx, map_zero]; rfl)
        (by change (eTgt (D.sigma x)).2 = 0; rw [hx, map_zero]; rfl)
  have hge := (abelianFourfold_allRank_semireg_not_injective r hr hOb hW₁ hW₂ σ₁ σ₂ hr2).1
  rw [hker_eq] at hge
  refine ⟨hge, fun hbot ↦ ?_⟩
  rw [hbot, finrank_bot] at hge
  omega

end AbelianFourfoldSemiregularityWall

-- === SECTION 2: B_t = A_t × E² Horizontal (1,1)-Curvature Blindness & 42D SU(2,2)-Horizontal Subalgebra ===

section SU22HorizontalCurvatureBlindness

lemma pullA_kahlerA_mem_even (δ : ℚ) : pullA (kahlerA δ) ∈ evenSubalgebra 12 := by
  dsimp only [kahlerA]
  simp only [map_add, map_smul, map_mul, pullA_eA]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) (Subalgebra.smul_mem _ ?_ _)
  all_goals exact eB_mul_mem_even _ _

lemma pullE_eE_mul_mem_even (a b : Fin 4) : pullE (eE a * eE b) ∈ evenSubalgebra 12 := by
  rw [map_mul, pullE_eE, pullE_eE]
  exact eB_mul_mem_even _ _

lemma pullE_reG25E_mem_even : pullE reG25E ∈ evenSubalgebra 12 := by
  dsimp only [reG25E]; rw [map_add]
  exact add_mem (pullE_eE_mul_mem_even 0 2) (pullE_eE_mul_mem_even 1 3)

lemma pullE_imG25E_mem_even : pullE imG25E ∈ evenSubalgebra 12 := by
  dsimp only [imG25E]; rw [map_sub]
  exact sub_mem (pullE_eE_mul_mem_even 1 2) (pullE_eE_mul_mem_even 0 3)

lemma pullA_eA_mul_mem_even (a b : Fin 8) : pullA (eA a * eA b) ∈ evenSubalgebra 12 := by
  rw [map_mul, pullA_eA, pullA_eA]
  exact eB_mul_mem_even _ _

lemma pullA_weilFormA_mem_even :
    pullA weilReA ∈ evenSubalgebra 12 ∧ pullA weilImA ∈ evenSubalgebra 12 := by
  have hpm : ∀ (x y : CohA × CohA),
      (pullA x.1 ∈ evenSubalgebra 12 ∧ pullA x.2 ∈ evenSubalgebra 12) →
      (pullA y.1 ∈ evenSubalgebra 12 ∧ pullA y.2 ∈ evenSubalgebra 12) →
      pullA (cmulA x y).1 ∈ evenSubalgebra 12 ∧ pullA (cmulA x y).2 ∈ evenSubalgebra 12 :=
    fun x y hx hy ↦ by
      dsimp only [cmulA]; simp only [map_sub, map_add, map_mul]
      exact ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem hx.2 hy.2),
        add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  have hpair : ∀ (i₁ j₁ i₂ j₂ : Fin 8) (s₁ s₂ : ℚ),
      pullA (cmulA (eA i₁, s₁ • eA j₁) (eA i₂, s₂ • eA j₂)).1 ∈ evenSubalgebra 12 ∧
      pullA (cmulA (eA i₁, s₁ • eA j₁) (eA i₂, s₂ • eA j₂)).2 ∈ evenSubalgebra 12 := by
    intro i₁ j₁ i₂ j₂ s₁ s₂
    dsimp only [cmulA]
    simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_add, map_smul]
    exact ⟨sub_mem (pullA_eA_mul_mem_even _ _)
        (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (pullA_eA_mul_mem_even _ _) _) _),
      add_mem (Subalgebra.smul_mem _ (pullA_eA_mul_mem_even _ _) _)
        (Subalgebra.smul_mem _ (pullA_eA_mul_mem_even _ _) _)⟩
  have heq : weilFormA =
      cmulA (cmulA (eA 0, (1 : ℚ) • eA 1) (eA 2, (1 : ℚ) • eA 3))
        (cmulA (eA 4, (-1 : ℚ) • eA 5) (eA 6, (-1 : ℚ) • eA 7)) := by
    dsimp only [weilFormA]
    ext <;> dsimp only [cmulA] <;> simp only [one_smul, neg_smul] <;> noncomm_ring
  dsimp only [weilReA, weilImA]
  rw [heq]
  exact hpm _ _ (hpair 0 1 2 3 1 1) (hpair 4 5 6 7 (-1) (-1))

/-- The 5-dimensional `(1,1)`-Hodge subspace `ℚ · Ω_A(δ) ⊕ H^{1,1}(E²) ≤ EvenCohB` on `B_t = A_t × E²`
that remains horizontal along the 4-fold Weil (`SU(2,2)`) family. -/
def su22HorH11Subspace (δ : ℚ) : Submodule ℚ EvenCohB :=
  Submodule.span ℚ
    { (⟨pullA (kahlerA δ), pullA_kahlerA_mem_even δ⟩ : EvenCohB),
      ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩,
      ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩,
      ⟨pullE reG25E, pullE_reG25E_mem_even⟩,
      ⟨pullE imG25E, pullE_imG25E_mem_even⟩ }

/-- The subalgebra generated in `EvenCohB` by the horizontal `(1,1)`-space (`Algebra.adjoin ℚ`). -/
def su22HorH11Algebra (δ : ℚ) : Subalgebra ℚ EvenCohB :=
  Algebra.adjoin ℚ (su22HorH11Subspace δ : Set EvenCohB)

/-- The pure Lefschetz subalgebra `K_A(δ) ≤ CohA` generated by `Ω_A(δ)` on `A_t`. -/
def lefschetzAlgA (δ : ℚ) : Subalgebra ℚ CohA :=
  Algebra.adjoin ℚ {kahlerA δ}

/-- **HORIZONTAL CURVATURE TRACE CLOSURE (`horizontal_curvature_trace_mem_su22HorH11Algebra`)**:
For **ANY** rank `r` curvature matrix `Δ : Matrix (Fin r) (Fin r) EvenCohB` with entries in the
5-dimensional `SU(2,2)`-horizontal `(1,1)`-space `su22HorH11Subspace δ`, the trace `tr(Δ^k)` of every
power `k : ℕ` always remains inside the subalgebra `su22HorH11Algebra δ`! -/
theorem horizontal_curvature_trace_mem_su22HorH11Algebra (δ : ℚ) {r : ℕ}
    (Δ : Matrix (Fin r) (Fin r) EvenCohB) (hΔ : ∀ i j, Δ i j ∈ su22HorH11Subspace δ) (k : ℕ) :
    Matrix.trace (Δ ^ k) ∈ su22HorH11Algebra δ := by
  have hentry : ∀ n : ℕ, ∀ i j : Fin r, (Δ ^ n) i j ∈ su22HorH11Algebra δ := by
    intro n
    induction n with
    | zero =>
      intro i j
      by_cases h : i = j
      · subst h; simp only [pow_zero, Matrix.one_apply_eq]; exact one_mem _
      · simp only [pow_zero, Matrix.one_apply_ne h]; exact zero_mem _
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      refine sum_mem fun t _ ↦ mul_mem (ih i t) (Algebra.subset_adjoin (hΔ t j))
  exact sum_mem fun i _ ↦ hentry k i i

private lemma pullA_even_comm_pullE {a : CohA} (ha : pullA a ∈ evenSubalgebra 12) (b : CohE) :
    pullA a * pullE b = pullE b * pullA a :=
  evenSubalgebra_central 12 ha (pullE b)

private lemma lefschetzAlgA_pullA_mem_even (δ : ℚ) {a : CohA} (ha : a ∈ lefschetzAlgA δ) :
    pullA a ∈ evenSubalgebra 12 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ rfl; exact pullA_kahlerA_mem_even δ
  · intro q; rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

/-- Helper Künneth submodule and subalgebra:
`Span { pullA a * pullE b | a ∈ lefschetzAlgA δ, b : CohE }`. -/
private def lefschetzAKunnethMod (δ : ℚ) : Submodule ℚ CohB :=
  Submodule.span ℚ { z : CohB | ∃ a ∈ lefschetzAlgA δ, ∃ b : CohE, z = pullA a * pullE b }

private def lefschetzAKunnethSubalg (δ : ℚ) : Subalgebra ℚ CohB where
  carrier := (lefschetzAKunnethMod δ : Set CohB)
  zero_mem' := (lefschetzAKunnethMod δ).zero_mem'
  add_mem' := (lefschetzAKunnethMod δ).add_mem'
  one_mem' := Submodule.subset_span ⟨1, one_mem _, 1, by simp⟩
  mul_mem' := by
    intro x y hx hy
    change x ∈ lefschetzAKunnethMod δ at hx
    change y ∈ lefschetzAKunnethMod δ at hy
    change x * y ∈ lefschetzAKunnethMod δ
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ lefschetzAKunnethMod δ) ?_
      (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun q u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu) hx
    rintro _ ⟨a₁, ha₁, b₁, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ pullA a₁ * pullE b₁ * v ∈ lefschetzAKunnethMod δ) ?_
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun q u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu) hy
    rintro _ ⟨a₂, ha₂, b₂, rfl⟩
    refine Submodule.subset_span ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, ?_⟩
    rw [map_mul, map_mul, mul_assoc (pullA a₁),
      ← mul_assoc (pullE b₁), ← pullA_even_comm_pullE (lefschetzAlgA_pullA_mem_even δ ha₂) b₁,
      mul_assoc (pullA a₂), ← mul_assoc (pullA a₁)]
  algebraMap_mem' := fun q ↦ by
    change algebraMap ℚ CohB q ∈ lefschetzAKunnethMod δ
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ q (Submodule.subset_span ⟨1, one_mem _, 1, by simp⟩)

private lemma su22HorH11Algebra_le_lefschetzAKunneth (δ : ℚ) {x : EvenCohB}
    (hx : x ∈ su22HorH11Algebra δ) :
    x.val ∈ lefschetzAKunnethSubalg δ := by
  have hgen : ∀ y ∈ su22HorH11Subspace δ, y.val ∈ lefschetzAKunnethSubalg δ := by
    intro y hy
    refine Submodule.span_induction ?_ (by exact zero_mem _)
      (fun u v _ _ hu hv ↦ add_mem hu hv)
      (fun q u _ hu ↦ Subalgebra.smul_mem _ hu q) hy
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨kahlerA δ, Algebra.subset_adjoin rfl, 1, by simp⟩
    · exact Submodule.subset_span ⟨1, one_mem _, eE 0 * eE 1, by simp⟩
    · exact Submodule.subset_span ⟨1, one_mem _, eE 2 * eE 3, by simp⟩
    · exact Submodule.subset_span ⟨1, one_mem _, reG25E, by simp⟩
    · exact Submodule.subset_span ⟨1, one_mem _, imG25E, by simp⟩
  refine Algebra.adjoin_induction hgen (fun q ↦ ?_)
    (fun _ _ _ _ hu hv ↦ add_mem hu hv) (fun _ _ _ _ hu hv ↦ mul_mem hu hv) hx
  change (algebraMap ℚ EvenCohB q).val ∈ lefschetzAKunnethSubalg δ
  rw [show (algebraMap ℚ EvenCohB q).val = algebraMap ℚ CohB q from rfl]
  exact algebraMap_mem _ q

private lemma contractE2_mem_lefschetzAlgA_of_mem_kunneth (δ : ℚ) {z : CohB}
    (hz : z ∈ lefschetzAKunnethSubalg δ) (ν : CohE) :
    contractE2 z ν ∈ lefschetzAlgA δ := by
  change z ∈ lefschetzAKunnethMod δ at hz
  refine Submodule.span_induction (p := fun w _ ↦ contractE2 w ν ∈ lefschetzAlgA δ) ?_
    (by dsimp only [contractE2]; rw [zero_mul, map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by dsimp only [contractE2]; rw [add_mul, map_add]; exact add_mem hu hv)
    (fun q u _ hu ↦ by
      dsimp only [contractE2]; rw [smul_mul_assoc, map_smul]; exact Subalgebra.smul_mem _ hu q) hz
  rintro _ ⟨a, ha, b, rfl⟩
  rw [contractE2_pullA_mul_pullE]
  exact Subalgebra.smul_mem _ ha _

/-- Projections of a `Finset (Fin 12)` subset onto `A_t` (`0..7`) and `E²` (`8..11`). -/
private def restrictFin8 (S : Finset (Fin 12)) : Finset (Fin 8) :=
  S.preimage (Fin.castAdd 4) (fun _ _ _ _ h ↦ Fin.castAdd_injective 8 4 h)

private def restrictFin4 (S : Finset (Fin 12)) : Finset (Fin 4) :=
  S.preimage (Fin.natAdd 8) (fun _ _ _ _ h ↦ Fin.natAdd_injective 4 8 h)

private def tensorExtFn (F : Finset (Fin 8) → ℚ) (G : Finset (Fin 4) → ℚ) :
    Finset (Fin 12) → ℚ :=
  fun S ↦ F (restrictFin8 S) * G (restrictFin4 S)

private lemma restrictFin8_mem {S : Finset (Fin 12)} {a : Fin 8} :
    a ∈ restrictFin8 S ↔ Fin.castAdd 4 a ∈ S :=
  Finset.mem_preimage

private lemma restrictFin4_mem {S : Finset (Fin 12)} {b : Fin 4} :
    b ∈ restrictFin4 S ↔ Fin.natAdd 8 b ∈ S :=
  Finset.mem_preimage

private lemma restrictFin8_erase_castAdd (S : Finset (Fin 12)) (a : Fin 8) :
    restrictFin8 (S.erase (Fin.castAdd 4 a)) = (restrictFin8 S).erase a := by
  ext x
  simp only [restrictFin8_mem, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg (Fin.castAdd 4) h), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Fin.castAdd_injective 8 4 h), h2⟩⟩

private lemma restrictFin4_erase_castAdd (S : Finset (Fin 12)) (a : Fin 8) :
    restrictFin4 (S.erase (Fin.castAdd 4 a)) = restrictFin4 S := by
  ext y
  simp only [restrictFin4_mem, Finset.mem_erase, ne_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

private lemma restrictFin8_erase_natAdd (S : Finset (Fin 12)) (b : Fin 4) :
    restrictFin8 (S.erase (Fin.natAdd 8 b)) = restrictFin8 S := by
  ext x
  simp only [restrictFin8_mem, Finset.mem_erase, ne_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

private lemma restrictFin4_erase_natAdd (S : Finset (Fin 12)) (b : Fin 4) :
    restrictFin4 (S.erase (Fin.natAdd 8 b)) = (restrictFin4 S).erase b := by
  ext y
  simp only [restrictFin4_mem, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg (Fin.natAdd 8) h), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Fin.natAdd_injective 4 8 h), h2⟩⟩

private lemma filter_lt_castAdd_card (S : Finset (Fin 12)) (a : Fin 8) :
    (S.filter (· < Fin.castAdd 4 a)).card = ((restrictFin8 S).filter (· < a)).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ Fin.castAdd 4 x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, restrictFin8_mem] at hx
    rw [Finset.mem_filter]
    exact ⟨hx.1, by change x.val < a.val; exact hx.2⟩
  · intro x₁ _ x₂ _ h; exact Fin.castAdd_injective 8 4 h
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hlt : y.val < 8 := by have := hy.2; change y.val < a.val at this; omega
    refine ⟨⟨y.val, hlt⟩, ?_, by ext; rfl⟩
    rw [Finset.mem_filter, restrictFin8_mem]
    exact ⟨by convert hy.1 using 1; ext; rfl, hy.2⟩

private lemma filter_lt_natAdd_card_of_empty (S : Finset (Fin 12)) (h0 : restrictFin8 S = ∅)
    (b : Fin 4) :
    (S.filter (· < Fin.natAdd 8 b)).card = ((restrictFin4 S).filter (· < b)).card := by
  symm
  refine Finset.card_bij (fun y _ ↦ Fin.natAdd 8 y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, restrictFin4_mem] at hy
    rw [Finset.mem_filter]
    exact ⟨hy.1, by change 8 + y.val < 8 + b.val; have := hy.2; omega⟩
  · intro y₁ _ y₂ _ h; exact Fin.natAdd_injective 4 8 h
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hge : 8 ≤ z.val := by
      by_contra hlt
      have hmem : (⟨z.val, by omega⟩ : Fin 8) ∈ restrictFin8 S := by
        rw [restrictFin8_mem]; convert hz.1 using 1; ext; rfl
      rw [h0] at hmem
      exact Finset.notMem_empty _ hmem
    refine ⟨⟨z.val - 8, by omega⟩, ?_, by ext; simp [Fin.natAdd]; omega⟩
    rw [Finset.mem_filter, restrictFin4_mem]
    refine ⟨by convert hz.1 using 1; ext; simp [Fin.natAdd]; omega, ?_⟩
    have := hz.2; change z.val < 8 + b.val at this; change z.val - 8 < b.val; omega

private lemma extMulOp_apply (n : ℕ) (k : Fin n) (F : Finset (Fin n) → ℚ) (s : Finset (Fin n)) :
    extMulOp n k F s =
      if k ∈ s then ((-1 : ℚ) ^ (s.filter (· < k)).card) * F (s.erase k) else 0 := rfl

private lemma extRep_ι_single (n : ℕ) (k : Fin n) :
    extRep n (ExteriorAlgebra.ι ℚ (Pi.single k 1)) = extMulOp n k := by
  dsimp only [extRep]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma extMulOp_castAdd_tensor (a : Fin 8) (F : Finset (Fin 8) → ℚ)
    (G : Finset (Fin 4) → ℚ) :
    extMulOp 12 (Fin.castAdd 4 a) (tensorExtFn F G) = tensorExtFn (extMulOp 8 a F) G := by
  funext S
  simp only [extMulOp_apply, tensorExtFn, restrictFin8_mem]
  by_cases ha : Fin.castAdd 4 a ∈ S
  · simp only [ha, ↓reduceIte, restrictFin8_erase_castAdd, restrictFin4_erase_castAdd,
      filter_lt_castAdd_card]
    ring
  · simp only [ha, ↓reduceIte, zero_mul]

private lemma extMulOp_natAdd_tensor_vac (b : Fin 4) (G : Finset (Fin 4) → ℚ) :
    extMulOp 12 (Fin.natAdd 8 b) (tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) G) =
      tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) (extMulOp 4 b G) := by
  funext S
  simp only [extMulOp_apply, tensorExtFn, restrictFin4_mem]
  by_cases hb : Fin.natAdd 8 b ∈ S
  · simp only [hb, ↓reduceIte, restrictFin8_erase_natAdd, restrictFin4_erase_natAdd]
    by_cases h0 : restrictFin8 S = ∅
    · simp only [h0, ↓reduceIte, one_mul, filter_lt_natAdd_card_of_empty S h0 b]
    · simp only [h0, ↓reduceIte, zero_mul, mul_zero]
  · simp only [hb, ↓reduceIte, mul_zero]

private lemma extRep_pullA_tensor (α : CohA) (F : Finset (Fin 8) → ℚ)
    (G : Finset (Fin 4) → ℚ) :
    extRep 12 (pullA α) (tensorExtFn F G) = tensorExtFn (extRep 8 α F) G := by
  induction α using ExteriorAlgebra.induction generalizing F with
  | algebraMap q =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply, one_apply_eq_self]
    funext S; dsimp only [tensorExtFn, Pi.smul_apply, smul_eq_mul]; ring
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    funext S; dsimp only [tensorExtFn, Pi.add_apply]; ring
  | mul x y hx hy =>
    simp only [map_mul, mul_apply_eq_comp, hy, hx]
  | ι v =>
    have hv : v = ∑ a : Fin 8, v a • Pi.single a (1 : ℚ) := by
      funext j; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    have hterm : ∀ a : Fin 8,
        extRep 12 (pullA (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)))) (tensorExtFn F G) =
          tensorExtFn (extRep 8 (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ))) F) G := fun a ↦ by
      have hp : pullA (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ))) =
          ExteriorAlgebra.ι ℚ (Pi.single (Fin.castAdd 4 a) (1 : ℚ)) := pullA_eA a
      rw [hp, extRep_ι_single, extRep_ι_single]
      exact extMulOp_castAdd_tensor a F G
    funext S
    simp only [Finset.sum_apply, Pi.smul_apply, hterm, tensorExtFn, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma extRep_pullE_vac (β : CohE) :
    extRep 12 (pullE β) (tensorExtFn (fun s ↦ if s = ∅ then 1 else 0)
        (fun s ↦ if s = ∅ then 1 else 0)) =
      tensorExtFn (fun s ↦ if s = ∅ then 1 else 0)
        (extRep 4 β (fun s ↦ if s = ∅ then 1 else 0)) := by
  have hgen : ∀ (γ : CohE) (G : Finset (Fin 4) → ℚ),
      extRep 12 (pullE γ) (tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) G) =
        tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) (extRep 4 γ G) := by
    intro γ
    induction γ using ExteriorAlgebra.induction with
    | algebraMap q =>
      intro G
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [LinearMap.smul_apply, one_apply_eq_self]
      funext S; dsimp only [tensorExtFn, Pi.smul_apply, smul_eq_mul]; ring
    | add x y hx hy =>
      intro G
      simp only [map_add, LinearMap.add_apply, hx, hy]
      funext S; dsimp only [tensorExtFn, Pi.add_apply]; ring
    | mul x y hx hy =>
      intro G
      simp only [map_mul, mul_apply_eq_comp, hy, hx]
    | ι v =>
      intro G
      have hv : v = ∑ b : Fin 4, v b • Pi.single b (1 : ℚ) := by
        funext j; simp [Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum, map_sum]
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      have hterm : ∀ b : Fin 4,
          extRep 12 (pullE (ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))))
              (tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) G) =
            tensorExtFn (fun s ↦ if s = ∅ then 1 else 0)
              (extRep 4 (ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))) G) := fun b ↦ by
        have hp : pullE (ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))) =
            ExteriorAlgebra.ι ℚ (Pi.single (Fin.natAdd 8 b) (1 : ℚ)) := pullE_eE b
        rw [hp, extRep_ι_single, extRep_ι_single]
        exact extMulOp_natAdd_tensor_vac b G
      funext S
      simp only [Finset.sum_apply, Pi.smul_apply, hterm, tensorExtFn, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  exact hgen β _

private lemma intB_pullA_mul_pullE (α : CohA) (β : CohE) :
    intB (pullA α * pullE β) = extCoord 8 α Finset.univ * intE2 β := by
  have hvac : (fun S : Finset (Fin 12) ↦ if S = ∅ then (1 : ℚ) else 0) =
      tensorExtFn (fun s ↦ if s = ∅ then 1 else 0) (fun s ↦ if s = ∅ then 1 else 0) := by
    funext S
    dsimp only [tensorExtFn]
    by_cases hS : S = ∅
    · subst hS
      have h8 : restrictFin8 ∅ = ∅ := by ext x; simp [restrictFin8_mem]
      have h4 : restrictFin4 ∅ = ∅ := by ext y; simp [restrictFin4_mem]
      simp [h8, h4]
    · simp only [hS, ↓reduceIte]
      rcases Finset.ne_empty_iff_nonempty.mp hS with ⟨z, hz⟩
      by_cases hz8 : z.val < 8
      · have hne : restrictFin8 S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨z.val, hz8⟩, by rw [restrictFin8_mem]; convert hz using 1; ext; rfl⟩
        simp [hne]
      · have hne : restrictFin4 S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨z.val - 8, by omega⟩, by
            rw [restrictFin4_mem]; convert hz using 1; ext; simp [Fin.natAdd]; omega⟩
        simp [hne]
  change extRep 12 (pullA α * pullE β) (fun S ↦ if S = ∅ then 1 else 0) Finset.univ = _
  rw [hvac, map_mul, mul_apply_eq_comp, extRep_pullE_vac, extRep_pullA_tensor]
  dsimp only [tensorExtFn]
  have hu8 : restrictFin8 Finset.univ = Finset.univ := by ext x; simp [restrictFin8_mem]
  have hu4 : restrictFin4 Finset.univ = Finset.univ := by ext y; simp [restrictFin4_mem]
  rw [hu8, hu4]; rfl

private lemma extCoord8_eA_mul_top (k : Fin 8) (x : CohA) (S : Finset (Fin 8)) :
    extCoord 8 (eA k * x) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 8 x (S.erase k) else 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, eA, extRep_ι_single, extMulOp_apply]

private lemma extCoord8_fourProd_univ (a b c d : Fin 8) :
    extCoord 8 (eA a * eA b * eA c * eA d) Finset.univ = 0 := by
  rw [mul_assoc (eA a), mul_assoc (eA a), mul_assoc (eA b), extCoord8_eA_mul_top]
  split_ifs with h1
  · rw [extCoord8_eA_mul_top]
    split_ifs with h2
    · rw [extCoord8_eA_mul_top]
      split_ifs with h3
      · rw [← mul_one (eA d), extCoord8_eA_mul_top]
        split_ifs with h4
        · have hne : ((((Finset.univ : Finset (Fin 8)).erase a).erase b).erase c).erase d ≠ ∅ := by
            intro hem
            have hc0 : (Finset.univ : Finset (Fin 8)).card = 8 := by simp
            have hc1 := Finset.pred_card_le_card_erase
              (s := (Finset.univ : Finset (Fin 8))) (a := a)
            have hc2 := Finset.pred_card_le_card_erase
              (s := (Finset.univ : Finset (Fin 8)).erase a) (a := b)
            have hc3 := Finset.pred_card_le_card_erase
              (s := ((Finset.univ : Finset (Fin 8)).erase a).erase b) (a := c)
            have hc4 := Finset.pred_card_le_card_erase
              (s := (((Finset.univ : Finset (Fin 8)).erase a).erase b).erase c) (a := d)
            rw [hem] at hc4; simp at hc4; omega
          have h1z : extCoord 8 (1 : CohA)
              (((((Finset.univ : Finset (Fin 8)).erase a).erase b).erase c).erase d) = 0 := by
            dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_one, one_apply_eq_self]; simp [hne]
          rw [h1z]; ring
        · ring
      · ring
    · ring
  · rfl

private lemma extCoord8_weilFormA_univ :
    extCoord 8 weilReA Finset.univ = 0 ∧ extCoord 8 weilImA Finset.univ = 0 := by
  have heq : weilFormA =
      cmulA (cmulA (eA 0, (1 : ℚ) • eA 1) (eA 2, (1 : ℚ) • eA 3))
        (cmulA (eA 4, (-1 : ℚ) • eA 5) (eA 6, (-1 : ℚ) • eA 7)) := by
    dsimp only [weilFormA]
    ext <;> dsimp only [cmulA] <;> simp only [one_smul, neg_smul] <;> noncomm_ring
  dsimp only [weilReA, weilImA]; rw [heq]
  dsimp only [cmulA]
  simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
    map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc,
    extCoord8_fourProd_univ]
  exact ⟨by ring, by ring⟩

private lemma pullA_kahlerA_mul_weilFormB (δ : ℚ) :
    pullA (kahlerA δ) * weilFormB.1 = 0 ∧ pullA (kahlerA δ) * weilFormB.2 = 0 := by
  have heB_sq : ∀ k : Fin 12, eB k * eB k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
  have heB_swap : ∀ i j : Fin 12, eB i * eB j = -(eB j * eB i) := fun i j ↦ ι_anticomm _ _
  have hwB_comm : ∀ k : Fin 6, ∀ y : CohB, wB k * y = y * wB k := fun k y ↦
    evenSubalgebra_central 12 (eB_mul_mem_even _ _) y
  have hw_e_even : ∀ k : Fin 6, wB k * eB ⟨2 * k.val, by omega⟩ = 0 := fun k ↦ by
    dsimp only [wB]
    calc eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val, by omega⟩
        = eB ⟨2 * k.val, by omega⟩ *
            (eB ⟨2 * k.val + 1, by omega⟩ * eB ⟨2 * k.val, by omega⟩) := mul_assoc _ _ _
      _ = -(eB ⟨2 * k.val, by omega⟩ * eB ⟨2 * k.val, by omega⟩ *
            eB ⟨2 * k.val + 1, by omega⟩) := by rw [heB_swap]; noncomm_ring
      _ = 0 := by rw [heB_sq, zero_mul, neg_zero]
  have hw_e_odd : ∀ k : Fin 6, wB k * eB ⟨2 * k.val + 1, by omega⟩ = 0 := fun k ↦ by
    dsimp only [wB]; rw [mul_assoc, heB_sq, mul_zero]
  have hg0 : wB 0 * (gVec 0).1 = 0 ∧ wB 0 * (gVec 0).2 = 0 := ⟨hw_e_even 0, hw_e_odd 0⟩
  have hg1 : wB 1 * (gVec 1).1 = 0 ∧ wB 1 * (gVec 1).2 = 0 := ⟨hw_e_even 1, hw_e_odd 1⟩
  have hg3 : wB 2 * (gVec 3).1 = 0 ∧ wB 2 * (gVec 3).2 = 0 :=
    ⟨hw_e_even 2, by
      change wB 2 * -eB ⟨2 * (2 : Fin 6).val + 1, by omega⟩ = 0
      rw [mul_neg, hw_e_odd 2, neg_zero]⟩
  have hg4 : wB 3 * (gVec 4).1 = 0 ∧ wB 3 * (gVec 4).2 = 0 :=
    ⟨hw_e_even 3, by
      change wB 3 * -eB ⟨2 * (3 : Fin 6).val + 1, by omega⟩ = 0
      rw [mul_neg, hw_e_odd 3, neg_zero]⟩
  have hcmul_l : ∀ (w : CohB) (x y : CohB × CohB),
      (w * x.1 = 0 ∧ w * x.2 = 0) →
      (w * (cmulB x y).1 = 0 ∧ w * (cmulB x y).2 = 0) := fun w x y ⟨h1, h2⟩ ↦ by
    dsimp only [cmulB]
    exact ⟨by rw [mul_sub, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, sub_self],
      by rw [mul_add, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, add_zero]⟩
  have hcmul_r : ∀ (w : CohB) (hw : ∀ y, w * y = y * w) (x y : CohB × CohB),
      (w * y.1 = 0 ∧ w * y.2 = 0) →
      (w * (cmulB x y).1 = 0 ∧ w * (cmulB x y).2 = 0) := fun w hw x y ⟨h1, h2⟩ ↦ by
    dsimp only [cmulB]
    refine ⟨?_, ?_⟩
    · rw [mul_sub, ← mul_assoc, hw x.1, mul_assoc, h1, mul_zero, ← mul_assoc, hw x.2,
        mul_assoc, h2, mul_zero, sub_self]
    · rw [mul_add, ← mul_assoc, hw x.1, mul_assoc, h2, mul_zero, ← mul_assoc, hw x.2,
        mul_assoc, h1, mul_zero, add_zero]
  have hw0 : wB 0 * weilFormB.1 = 0 ∧ wB 0 * weilFormB.2 = 0 :=
    hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_l _ _ _ hg0))))
  have hw1 : wB 1 * weilFormB.1 = 0 ∧ wB 1 * weilFormB.2 = 0 :=
    hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_l _ _ _
      (hcmul_r _ (hwB_comm 1) _ _ hg1))))
  have hw2 : wB 2 * weilFormB.1 = 0 ∧ wB 2 * weilFormB.2 = 0 :=
    hcmul_l _ _ _ (hcmul_l _ _ _ (hcmul_r _ (hwB_comm 2) _ _ hg3))
  have hw3 : wB 3 * weilFormB.1 = 0 ∧ wB 3 * weilFormB.2 = 0 :=
    hcmul_l _ _ _ (hcmul_r _ (hwB_comm 3) _ _ hg4)
  have hka : pullA (kahlerA δ) = wB 0 + wB 1 + wB 2 + δ⁻¹ • wB 3 := by
    dsimp only [kahlerA, wB]
    simp only [map_add, map_smul, map_mul, pullA_eA]; rfl
  rw [hka]
  constructor
  · simp only [add_mul, smul_mul_assoc, hw0.1, hw1.1, hw2.1, hw3.1, smul_zero, add_zero]
  · simp only [add_mul, smul_mul_assoc, hw0.2, hw1.2, hw2.2, hw3.2, smul_zero, add_zero]

private lemma intB_kunneth_mul_weilFormB (δ : ℚ) {z : CohB} (hz : z ∈ lefschetzAKunnethSubalg δ) :
    intB (z * weilFormB.1) = 0 ∧ intB (z * weilFormB.2) = 0 := by
  have h1_kill : ∀ b : CohE,
      intB (pullE b * weilFormB.1) = 0 ∧ intB (pullE b * weilFormB.2) = 0 := by
    intro b
    have hre : weilFormB.1 = pullA weilReA * pullE reG25E - pullA weilImA * pullE imG25E := by
      rw [weilFormB_eq_kunneth]; rfl
    have him : weilFormB.2 = pullA weilReA * pullE imG25E + pullA weilImA * pullE reG25E :=
      weilFormB_im_eq_kunneth
    have hcommRe := pullA_even_comm_pullE pullA_weilFormA_mem_even.1 b
    have hcommIm := pullA_even_comm_pullE pullA_weilFormA_mem_even.2 b
    constructor
    · rw [hre, mul_sub, ← mul_assoc, ← hcommRe, mul_assoc, ← map_mul,
        ← mul_assoc, ← hcommIm, mul_assoc, ← map_mul, map_sub,
        intB_pullA_mul_pullE, intB_pullA_mul_pullE, extCoord8_weilFormA_univ.1,
        extCoord8_weilFormA_univ.2, zero_mul, zero_mul, sub_self]
    · rw [him, mul_add, ← mul_assoc, ← hcommRe, mul_assoc, ← map_mul,
        ← mul_assoc, ← hcommIm, mul_assoc, ← map_mul, map_add,
        intB_pullA_mul_pullE, intB_pullA_mul_pullE, extCoord8_weilFormA_univ.1,
        extCoord8_weilFormA_univ.2, zero_mul, zero_mul, add_zero]
  have hka_kill : ∀ a ∈ lefschetzAlgA δ, ∀ b : CohE,
      intB (pullA a * pullE b * weilFormB.1) = 0 ∧ intB (pullA a * pullE b * weilFormB.2) = 0 := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ rfl b
      have hc := pullA_even_comm_pullE (pullA_kahlerA_mem_even δ) b
      have hkill := pullA_kahlerA_mul_weilFormB δ
      constructor
      · rw [hc, mul_assoc, hkill.1, mul_zero, map_zero]
      · rw [hc, mul_assoc, hkill.2, mul_zero, map_zero]
    · intro q b
      constructor
      · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul,
          smul_mul_assoc, map_smul, (h1_kill b).1, smul_zero]
      · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul,
          smul_mul_assoc, map_smul, (h1_kill b).2, smul_zero]
    · intro x y _ _ hx hy b
      constructor
      · rw [map_add, add_mul, add_mul, map_add, (hx b).1, (hy b).1, add_zero]
      · rw [map_add, add_mul, add_mul, map_add, (hx b).2, (hy b).2, add_zero]
    · intro x y hx hy ihx _ b
      -- If `y ∈ Algebra.adjoin ℚ {kahlerA δ}`, then `y` can be written in the form `y = q·1 + kahlerA δ * w`!
      have hy_split : ∀ u ∈ lefschetzAlgA δ, ∃ q : ℚ, ∃ w : CohA,
          u = q • (1 : CohA) + kahlerA δ * w := by
        intro u hu
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
        · rintro _ rfl; exact ⟨0, 1, by simp⟩
        · intro q; exact ⟨q, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
        · rintro u₁ u₂ _ _ ⟨q₁, w₁, rfl⟩ ⟨q₂, w₂, rfl⟩
          exact ⟨q₁ + q₂, w₁ + w₂, by rw [add_smul, mul_add]; abel⟩
        · rintro u₁ u₂ _ _ ⟨q₁, w₁, rfl⟩ ⟨q₂, w₂, rfl⟩
          refine ⟨q₁ * q₂, q₁ • w₂ + q₂ • w₁ + w₁ * (kahlerA δ * w₂), ?_⟩
          have hcA : kahlerA δ * w₁ = w₁ * kahlerA δ := by
            have hka8 : kahlerA δ ∈ evenSubalgebra 8 := by
              dsimp only [kahlerA]
              refine add_mem (add_mem (add_mem ?_ ?_) ?_) (Subalgebra.smul_mem _ ?_ _)
              all_goals exact Algebra.subset_adjoin ⟨_, _, rfl⟩
            exact evenSubalgebra_central 8 hka8 w₁
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_mul, mul_one,
            smul_smul, mul_assoc]
          rw [← mul_assoc w₁ (kahlerA δ) w₂, ← hcA, mul_assoc (kahlerA δ) w₁, mul_comm q₂ q₁]
          abel
      rcases hy_split y hy with ⟨q, w, rfl⟩
      have hcommK := pullA_even_comm_pullE (pullA_kahlerA_mem_even δ) b
      have hkill := pullA_kahlerA_mul_weilFormB δ
      have hzeroW : ∀ (u : CohB) (t : CohB), pullA (kahlerA δ) * t = 0 →
          u * pullA (kahlerA δ * w) * pullE b * t = 0 := by
        intro u t ht
        have hw_comm : pullA (kahlerA δ) * pullA w = pullA w * pullA (kahlerA δ) := by
          rw [← map_mul, ← map_mul]
          have hka8 : kahlerA δ ∈ evenSubalgebra 8 := by
            dsimp only [kahlerA]
            refine add_mem (add_mem (add_mem ?_ ?_) ?_) (Subalgebra.smul_mem _ ?_ _)
            all_goals exact Algebra.subset_adjoin ⟨_, _, rfl⟩
          rw [evenSubalgebra_central 8 hka8 w]
        rw [map_mul, hw_comm]
        calc u * (pullA w * pullA (kahlerA δ)) * pullE b * t
            = u * pullA w * (pullA (kahlerA δ) * pullE b) * t := by simp only [mul_assoc]
          _ = u * pullA w * (pullE b * pullA (kahlerA δ)) * t := by rw [hcommK]
          _ = u * pullA w * pullE b * (pullA (kahlerA δ) * t) := by simp only [mul_assoc]
          _ = 0 := by rw [ht, mul_zero]
      constructor
      · rw [mul_add, map_add, add_mul, add_mul, map_add, map_mul pullA x (kahlerA δ * w),
          hzeroW (pullA x) weilFormB.1 hkill.1, map_zero, add_zero,
          mul_smul_comm, mul_one, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul,
          (ihx b).1, smul_zero]
      · rw [mul_add, map_add, add_mul, add_mul, map_add, map_mul pullA x (kahlerA δ * w),
          hzeroW (pullA x) weilFormB.2 hkill.2, map_zero, add_zero,
          mul_smul_comm, mul_one, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul,
          (ihx b).2, smul_zero]
  change z ∈ lefschetzAKunnethMod δ at hz
  refine Submodule.span_induction
    (p := fun w _ ↦ intB (w * weilFormB.1) = 0 ∧ intB (w * weilFormB.2) = 0) ?_
    ⟨by rw [zero_mul, map_zero], by rw [zero_mul, map_zero]⟩
    (fun u v _ _ hu hv ↦
      ⟨by rw [add_mul, map_add, hu.1, hv.1, add_zero],
       by rw [add_mul, map_add, hu.2, hv.2, add_zero]⟩)
    (fun q u _ hu ↦
      ⟨by rw [smul_mul_assoc, map_smul, hu.1, smul_zero],
       by rw [smul_mul_assoc, map_smul, hu.2, smul_zero]⟩) hz
  rintro _ ⟨a, ha, b, rfl⟩
  exact hka_kill a ha b

/-- `A_t` üzerinde `wA k = e_{2k} ∧ e_{2k+1}` (`k : Fin 4`). -/
private def wA (k : Fin 4) : CohA :=
  eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩

private lemma wA_sq_zero (k : Fin 4) : wA k * wA k = 0 := by
  dsimp only [wA]
  have hswap : eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩ =
      -(eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩) :=
    ι_anticomm _ _
  have hsq : eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val, by omega⟩ = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  calc eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩ *
        (eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩)
      = eA ⟨2 * k.val, by omega⟩ *
          (eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩) *
          eA ⟨2 * k.val + 1, by omega⟩ := by simp only [mul_assoc]
    _ = -((eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val, by omega⟩) *
          (eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩)) := by
        rw [hswap]; noncomm_ring
    _ = 0 := by rw [hsq, zero_mul, neg_zero]

private lemma wA_comm (i j : Fin 4) : wA i * wA j = wA j * wA i :=
  evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨_, _, rfl⟩) (wA j)

private lemma kahlerA_pow_five (δ : ℚ) : (kahlerA δ) ^ 5 = 0 := by
  have hk : kahlerA δ = wA 0 + wA 1 + wA 2 + δ⁻¹ • wA 3 := rfl
  rw [hk]
  set a := wA 0; set b := wA 1; set c := wA 2; set d := δ⁻¹ • wA 3
  have ha2 : a * a = 0 := wA_sq_zero 0
  have hb2 : b * b = 0 := wA_sq_zero 1
  have hc2 : c * c = 0 := wA_sq_zero 2
  have hd2 : d * d = 0 := by
    dsimp only [d]; rw [smul_mul_assoc, mul_smul_comm, wA_sq_zero 3, smul_zero, smul_zero]
  have hab : a * b = b * a := wA_comm 0 1
  have hac : a * c = c * a := wA_comm 0 2
  have had : a * d = d * a := by
    dsimp only [d, a]; rw [mul_smul_comm, smul_mul_assoc, wA_comm 0 3]
  have hbc : b * c = c * b := wA_comm 1 2
  have hbd : b * d = d * b := by
    dsimp only [d, b]; rw [mul_smul_comm, smul_mul_assoc, wA_comm 1 3]
  have hcd : c * d = d * c := by
    dsimp only [d, c]; rw [mul_smul_comm, smul_mul_assoc, wA_comm 2 3]
  have h2ab : (a + b) ^ 3 = 0 := by
    have hsq : (a + b) * (a + b) = (2 : ℚ) • (a * b) := by
      rw [mul_add, add_mul, add_mul, ha2, hb2, zero_add, add_zero, ← hab, two_smul]
    calc (a + b) ^ 3 = (a + b) * ((a + b) * (a + b)) := by rw [pow_succ', sq]
      _ = (a + b) * ((2 : ℚ) • (a * b)) := by rw [hsq]
      _ = (2 : ℚ) • (a * (a * b) + b * (a * b)) := by rw [mul_smul_comm, add_mul]
      _ = 0 := by
        rw [← mul_assoc a a b, ha2, zero_mul, zero_add, ← mul_assoc b a b, ← hab, mul_assoc a b b,
          hb2, mul_zero, smul_zero]
  have h2cd : (c + d) ^ 3 = 0 := by
    have hsq : (c + d) * (c + d) = (2 : ℚ) • (c * d) := by
      rw [mul_add, add_mul, add_mul, hc2, hd2, zero_add, add_zero, ← hcd, two_smul]
    calc (c + d) ^ 3 = (c + d) * ((c + d) * (c + d)) := by rw [pow_succ', sq]
      _ = (c + d) * ((2 : ℚ) • (c * d)) := by rw [hsq]
      _ = (2 : ℚ) • (c * (c * d) + d * (c * d)) := by rw [mul_smul_comm, add_mul]
      _ = 0 := by
        rw [← mul_assoc c c d, hc2, zero_mul, zero_add, ← mul_assoc d c d, ← hcd, mul_assoc c d d,
          hd2, mul_zero, smul_zero]
  have hcomm : (a + b) * (c + d) = (c + d) * (a + b) := by
    simp only [add_mul, mul_add, hac, had, hbc, hbd]; abel
  have hsum : a + b + c + d = (a + b) + (c + d) := by abel
  rw [hsum]
  set u := a + b; set v := c + d
  have hcu : Commute u v := hcomm
  rw [hcu.add_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < 6 := Finset.mem_range.mp hk
  by_cases h3 : 3 ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [pow_add, h2ab, zero_mul, zero_mul, zero_mul]
  · have hv3 : 3 ≤ 5 - k := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hv3
    rw [hm, pow_add, h2cd, zero_mul, mul_zero, zero_mul]

/-- Helper: Every element in `lefschetzAlgA δ` has the form `c₀·1 + c₁·Ω + c₂·Ω² + c₃·Ω³ + c₄·Ω⁴`. -/
private lemma mem_lefschetzAlgA_iff (δ : ℚ) {x : CohA} (hx : x ∈ lefschetzAlgA δ) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℚ,
      x = c₀ • (1 : CohA) + c₁ • kahlerA δ + c₂ • (kahlerA δ) ^ 2 +
        c₃ • (kahlerA δ) ^ 3 + c₄ • (kahlerA δ) ^ 4 := by
  set Ω := kahlerA δ
  have h5 : Ω ^ 5 = 0 := kahlerA_pow_five δ
  have hge5 : ∀ n : ℕ, 5 ≤ n → Ω ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, h5, zero_mul]
  let S : Submodule ℚ CohA :=
    Submodule.span ℚ {(1 : CohA), Ω, Ω ^ 2, Ω ^ 3, Ω ^ 4}
  have hpow_mem : ∀ n : ℕ, Ω ^ n ∈ S := by
    intro n
    by_cases hn : n < 5
    · interval_cases n
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [hge5 n (by omega)]; exact Submodule.zero_mem _
  have hex_pow : ∀ z ∈ ({(1 : CohA), Ω, Ω ^ 2, Ω ^ 3, Ω ^ 4} : Set CohA),
      ∃ n : ℕ, z = Ω ^ n := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hle : lefschetzAlgA δ ≤ (S.toAddSubmonoid : Set CohA) := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ rfl; change Ω ∈ S; simpa only [pow_one] using hpow_mem 1
    · intro q; rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ q (Submodule.subset_span (by simp))
    · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
    · intro u v _ _ hu hv
      refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ha) hu
      intro a ha
      refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun b c _ _ hb hc ↦ by rw [mul_add]; exact Submodule.add_mem _ hb hc)
        (fun q b _ hb ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q hb) hv
      intro b hb
      obtain ⟨i, rfl⟩ := hex_pow a ha
      obtain ⟨j, rfl⟩ := hex_pow b hb
      rw [← pow_add]
      exact hpow_mem (i + j)
  have hxS : x ∈ S := hle hx
  rw [Submodule.mem_span_insert] at hxS
  rcases hxS with ⟨c₀, r₁, hr₁, rfl⟩
  rw [Submodule.mem_span_insert] at hr₁
  rcases hr₁ with ⟨c₁, r₂, hr₂, rfl⟩
  rw [Submodule.mem_span_insert] at hr₂
  rcases hr₂ with ⟨c₂, r₃, hr₃, rfl⟩
  rw [Submodule.mem_span_insert] at hr₃
  rcases hr₃ with ⟨c₃, r₄, hr₄, rfl⟩
  rw [Submodule.mem_span_singleton] at hr₄
  rcases hr₄ with ⟨c₄, rfl⟩
  exact ⟨c₀, c₁, c₂, c₃, c₄, by abel⟩

/-- Helper for degree-`2k` homogeneity: an `m`-fold product of `eA`'s gives zero coordinates outside
sets of size `m`. -/
private lemma extCoord8_eq_zero_of_card_ne {m : ℕ} (L : List (Fin 8)) (hL : L.length = m)
    (S : Finset (Fin 8)) (hS : S.card ≠ m) :
    extCoord 8 (L.map eA).prod S = 0 := by
  have hgen : ∀ (K : List (Fin 8)) (T : Finset (Fin 8)),
      T.card ≠ K.length → extCoord 8 (K.map eA).prod T = 0 := by
    intro K
    induction K with
    | nil =>
      intro T hT
      simp only [List.map_nil, List.prod_nil, List.length_nil] at hT ⊢
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]
      have hne : T ≠ ∅ := fun h ↦ hT (by simp [h])
      simp [hne]
    | cons a tl ih =>
      intro T hT
      simp only [List.map_cons, List.prod_cons, List.length_cons] at hT ⊢
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, mul_apply_eq_comp, eA, extRep_ι_single, extMulOp_apply]
      split_ifs with ha
      · have hc : (T.erase a).card ≠ tl.length := by
          have := Finset.card_erase_add_one ha; omega
        have hih := ih (T.erase a) hc
        dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk] at hih
        rw [hih, mul_zero]
      · rfl
  exact hgen L S (by omega)

private lemma extCoord8_eA_mul (k : Fin 8) (x : CohA) (S : Finset (Fin 8)) :
    extCoord 8 (eA k * x) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 8 x (S.erase k) else 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, eA, extRep_ι_single, extMulOp_apply]

private lemma extCoord8_fourProd_eq_zero_of_notMem (a b c d : Fin 8) (S : Finset (Fin 8))
    (h : a ∉ S ∨ b ∉ S ∨ c ∉ S ∨ d ∉ S) :
    extCoord 8 (eA a * eA b * eA c * eA d) S = 0 := by
  rw [mul_assoc (eA a), mul_assoc (eA a), mul_assoc (eA b)]
  rw [extCoord8_eA_mul]
  split_ifs with ha
  · rw [extCoord8_eA_mul]
    split_ifs with hb
    · rw [extCoord8_eA_mul]
      split_ifs with hc
      · rw [← mul_one (eA d), extCoord8_eA_mul]
        split_ifs with hd
        · exfalso
          rcases h with h1 | h2 | h3 | h4
          · exact h1 ha
          · exact h2 (Finset.mem_of_mem_erase hb)
          · exact h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
          · exact h4 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase hd)))
        · simp
      · simp
    · simp
  · rfl

/-- **THE WEIL SPACE IS DISJOINT FROM THE PURE LEFSCHETZ SUBALGEBRA (`weilSpaceA_disjoint_lefschetzAlgA`)**:
For every `δ ∈ ℚ` and `(c, d) ∈ ℚ²`, `c • weilReA + d • weilImA ∈ lefschetzAlgA δ → c = 0 ∧ d = 0`! -/
theorem weilSpaceA_disjoint_lefschetzAlgA (δ : ℚ) (c d : ℚ)
    (hmem : c • weilReA + d • weilImA ∈ lefschetzAlgA δ) :
    c = 0 ∧ d = 0 := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, heq⟩ := mem_lefschetzAlgA_iff δ hmem
  let degSub : ℕ → Submodule ℚ CohA := fun k ↦
    Submodule.span ℚ { z : CohA | ∃ L : List (Fin 8), L.length = k ∧ z = (L.map eA).prod }
  have hzero_coord : ∀ {k : ℕ} {z : CohA}, z ∈ degSub k →
      ∀ S : Finset (Fin 8), S.card ≠ k → extCoord 8 z S = 0 := by
    intro k z hz S hS
    refine Submodule.span_induction (p := fun w _ ↦ extCoord 8 w S = 0) ?_
      (by rw [map_zero]; rfl)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, Pi.add_apply, hu, hv, add_zero])
      (fun q _ _ hu ↦ by rw [map_smul, Pi.smul_apply, hu, smul_zero]) hz
    rintro _ ⟨L, hL, rfl⟩
    exact extCoord8_eq_zero_of_card_ne L hL S hS
  have hdeg_mul : ∀ {k₁ k₂ : ℕ} {x y : CohA}, x ∈ degSub k₁ → y ∈ degSub k₂ →
      x * y ∈ degSub (k₁ + k₂) := by
    intro k₁ k₂ x y hx hy
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun q _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu) hx
    rintro _ ⟨L₁, hL₁, rfl⟩
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun q _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu) hy
    rintro _ ⟨L₂, hL₂, rfl⟩
    refine Submodule.subset_span ⟨L₁ ++ L₂, by simp [hL₁, hL₂], by simp⟩
  have h1_deg : (1 : CohA) ∈ degSub 0 := Submodule.subset_span ⟨[], rfl, by simp⟩
  have heA_deg : ∀ i : Fin 8, eA i ∈ degSub 1 := fun i ↦
    Submodule.subset_span ⟨[i], rfl, by simp⟩
  have hwA_deg : ∀ k : Fin 4, wA k ∈ degSub 2 := fun k ↦ hdeg_mul (heA_deg _) (heA_deg _)
  have hK1 : kahlerA δ ∈ degSub 2 := by
    change wA 0 + wA 1 + wA 2 + δ⁻¹ • wA 3 ∈ degSub 2
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hwA_deg 0) (hwA_deg 1))
      (hwA_deg 2)) (Submodule.smul_mem _ _ (hwA_deg 3))
  have hKpow : ∀ n : ℕ, (kahlerA δ) ^ n ∈ degSub (2 * n) := by
    intro n
    induction n with
    | zero => simpa using h1_deg
    | succ m ih =>
      rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by omega]
      exact hdeg_mul ih hK1
  have hK3 : (kahlerA δ) ^ 3 ∈ degSub 6 := hKpow 3
  have hK4 : (kahlerA δ) ^ 4 ∈ degSub 8 := hKpow 4
  -- 1) Coordinate evaluation on degree-4 Finsets s1 = {0, 2, 4, 6} and s2 = {0, 2, 4, 7}:
  let s1 : Finset (Fin 8) := {0, 2, 4, 6}
  let s2 : Finset (Fin 8) := {0, 2, 4, 7}
  have hwA_prod_s : ∀ (i j : Fin 4),
      extCoord 8 (wA i * wA j) s1 = 0 ∧ extCoord 8 (wA i * wA j) s2 = 0 := by
    intro i j
    have h1 : extCoord 8 (wA i * wA j) s1 = 0 := by
      dsimp only [wA]
      rw [← mul_assoc]
      refine extCoord8_fourProd_eq_zero_of_notMem _ _ _ _ s1 (Or.inr (Or.inl ?_))
      fin_cases i <;> decide
    have h2 : extCoord 8 (wA i * wA j) s2 = 0 := by
      dsimp only [wA]
      rw [← mul_assoc]
      refine extCoord8_fourProd_eq_zero_of_notMem _ _ _ _ s2 ?_
      fin_cases i
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inl (by decide)
    exact ⟨h1, h2⟩
  have hK2_s : extCoord 8 ((kahlerA δ) ^ 2) s1 = 0 ∧ extCoord 8 ((kahlerA δ) ^ 2) s2 = 0 := by
    have hk : kahlerA δ = wA 0 + wA 1 + wA 2 + δ⁻¹ • wA 3 := rfl
    rw [hk, sq]
    constructor <;>
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        Pi.add_apply, Pi.smul_apply, (hwA_prod_s _ _).1, (hwA_prod_s _ _).2, smul_zero, add_zero]
  have h0246 : extCoord 8 (eA 0 * eA 2 * eA 4 * eA 6) s1 = 1 := by
    rw [mul_assoc (eA 0), mul_assoc (eA 0), mul_assoc (eA 2), extCoord8_eA_mul]
    simp only [show (0 : Fin 8) ∈ s1 by decide, ↓reduceIte, extCoord8_eA_mul,
      show (2 : Fin 8) ∈ s1.erase 0 by decide,
      show (4 : Fin 8) ∈ (s1.erase 0).erase 2 by decide]
    have hc0 : (s1.filter (· < 0)).card = 0 := by decide
    have hc2 : ((s1.erase 0).filter (· < 2)).card = 0 := by decide
    have hc4 : (((s1.erase 0).erase 2).filter (· < 4)).card = 0 := by decide
    have hc6 : ((((s1.erase 0).erase 2).erase 4).filter (· < 6)).card = 0 := by decide
    have he : (((s1.erase 0).erase 2).erase 4).erase 6 = ∅ := by decide
    have h1 : extCoord 8 (1 : CohA) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    have hlast : extCoord 8 (eA 6) (((s1.erase 0).erase 2).erase 4) = 1 := by
      rw [← mul_one (eA 6), extCoord8_eA_mul]
      simp only [show (6 : Fin 8) ∈ ((s1.erase 0).erase 2).erase 4 by decide, ↓reduceIte,
        hc6, he, h1]
      norm_num
    rw [hc0, hc2, hc4, hlast]; norm_num
  have h0247 : extCoord 8 (eA 0 * eA 2 * eA 4 * eA 7) s2 = 1 := by
    rw [mul_assoc (eA 0), mul_assoc (eA 0), mul_assoc (eA 2), extCoord8_eA_mul]
    simp only [show (0 : Fin 8) ∈ s2 by decide, ↓reduceIte, extCoord8_eA_mul,
      show (2 : Fin 8) ∈ s2.erase 0 by decide,
      show (4 : Fin 8) ∈ (s2.erase 0).erase 2 by decide]
    have hc0 : (s2.filter (· < 0)).card = 0 := by decide
    have hc2 : ((s2.erase 0).filter (· < 2)).card = 0 := by decide
    have hc4 : (((s2.erase 0).erase 2).filter (· < 4)).card = 0 := by decide
    have hc7 : ((((s2.erase 0).erase 2).erase 4).filter (· < 7)).card = 0 := by decide
    have he : (((s2.erase 0).erase 2).erase 4).erase 7 = ∅ := by decide
    have h1 : extCoord 8 (1 : CohA) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    have hlast : extCoord 8 (eA 7) (((s2.erase 0).erase 2).erase 4) = 1 := by
      rw [← mul_one (eA 7), extCoord8_eA_mul]
      simp only [show (7 : Fin 8) ∈ ((s2.erase 0).erase 2).erase 4 by decide, ↓reduceIte,
        hc7, he, h1]
      norm_num
    rw [hc0, hc2, hc4, hlast]; norm_num
  have hweq : weilFormA =
      cmulA (cmulA (eA 0, (1 : ℚ) • eA 1) (eA 2, (1 : ℚ) • eA 3))
        (cmulA (eA 4, (-1 : ℚ) • eA 5) (eA 6, (-1 : ℚ) • eA 7)) := by
    dsimp only [weilFormA]
    ext <;> dsimp only [cmulA] <;> simp only [one_smul, neg_smul] <;> noncomm_ring
  have hW_s :
      extCoord 8 weilReA s1 = 1 ∧ extCoord 8 weilImA s1 = 0 ∧
      extCoord 8 weilReA s2 = 0 ∧ extCoord 8 weilImA s2 = -1 := by
    have hzero4 : ∀ a b c d : Fin 8, (a ∉ s1 ∨ b ∉ s1 ∨ c ∉ s1 ∨ d ∉ s1) →
        extCoord 8 (eA a * eA b * eA c * eA d) s1 = 0 := fun a b c d h ↦
      extCoord8_fourProd_eq_zero_of_notMem a b c d s1 h
    have hzero4' : ∀ a b c d : Fin 8, (a ∉ s2 ∨ b ∉ s2 ∨ c ∉ s2 ∨ d ∉ s2) →
        extCoord 8 (eA a * eA b * eA c * eA d) s2 = 0 := fun a b c d h ↦
      extCoord8_fourProd_eq_zero_of_notMem a b c d s2 h
    dsimp only [weilReA, weilImA]; rw [hweq]; dsimp only [cmulA]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
        map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc]
      rw [h0246, hzero4 1 3 4 6 (by decide), hzero4 0 2 5 7 (by decide),
        hzero4 1 3 5 7 (by decide), hzero4 0 3 4 7 (by decide), hzero4 1 2 4 7 (by decide),
        hzero4 0 3 5 6 (by decide), hzero4 1 2 5 6 (by decide)]
      norm_num
    · simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
        map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc]
      rw [hzero4 0 2 4 7 (by decide), hzero4 1 3 4 7 (by decide), hzero4 0 2 5 6 (by decide),
        hzero4 1 3 5 6 (by decide), hzero4 0 3 4 6 (by decide), hzero4 1 2 4 6 (by decide),
        hzero4 0 3 5 7 (by decide), hzero4 1 2 5 7 (by decide)]
      norm_num
    · simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
        map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc]
      rw [hzero4' 0 2 4 6 (by decide), hzero4' 1 3 4 6 (by decide), hzero4' 0 2 5 7 (by decide),
        hzero4' 1 3 5 7 (by decide), hzero4' 0 3 4 7 (by decide), hzero4' 1 2 4 7 (by decide),
        hzero4' 0 3 5 6 (by decide), hzero4' 1 2 5 6 (by decide)]
      norm_num
    · simp only [one_smul, neg_smul, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, add_mul, mul_add,
        map_sub, map_add, map_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← mul_assoc]
      rw [h0247, hzero4' 1 3 4 7 (by decide), hzero4' 0 2 5 6 (by decide),
        hzero4' 1 3 5 6 (by decide), hzero4' 0 3 4 6 (by decide), hzero4' 1 2 4 6 (by decide),
        hzero4' 0 3 5 7 (by decide), hzero4' 1 2 5 7 (by decide)]
      norm_num
  have hc0 : c = 0 := by
    have h := congrArg (fun z ↦ extCoord 8 z s1) heq
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hW_s.1, hW_s.2.1, hK2_s.1,
      hzero_coord h1_deg s1 (by decide), hzero_coord hK1 s1 (by decide),
      hzero_coord hK3 s1 (by decide), hzero_coord hK4 s1 (by decide),
      smul_eq_mul, mul_one, mul_zero, add_zero] at h
    exact h
  have hd0 : d = 0 := by
    have h := congrArg (fun z ↦ extCoord 8 z s2) heq
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hW_s.2.2.1, hW_s.2.2.2, hK2_s.2,
      hzero_coord h1_deg s2 (by decide), hzero_coord hK1 s2 (by decide),
      hzero_coord hK3 s2 (by decide), hzero_coord hK4 s2 (by decide),
      smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, zero_add] at h
    linarith
  exact ⟨hc0, hd0⟩

/-- **HORIZONTAL CURVATURE BLINDNESS THEOREM (`horizontal_curvature_blind_to_weil`)**:
On `B_t = A_t × E²`, for **ANY** rank `r` curvature matrix `Δ` with entries in the 5-dimensional
`SU(2,2)`-horizontal `(1,1)`-space `su22HorH11Subspace δ` and every `k : ℕ`:
1. For every `ν : CohE`, `contractE2 (tr(Δ^k)) ν ∈ lefschetzAlgA δ` (pure Lefschetz — cannot
   coincide with any nonzero Weil class `c • weilReA + d • weilImA`!),
2. `intB (tr(Δ^k) * weilFormB.1) = 0` and `intB (tr(Δ^k) * weilFormB.2) = 0`!
Consequently, the Atiyah/curvature matrix `Δ` of a bundle capturing a Weil class must use
**non-horizontal `(1,1)`-classes** over the special fiber `B₀`! -/
theorem horizontal_curvature_blind_to_weil (δ : ℚ) {r : ℕ}
    (Δ : Matrix (Fin r) (Fin r) EvenCohB) (hΔ : ∀ i j, Δ i j ∈ su22HorH11Subspace δ) (k : ℕ) :
    (∀ ν : CohE, contractE2 (Matrix.trace (Δ ^ k)).val ν ∈ lefschetzAlgA δ) ∧
    (∀ (ν : CohE) (c d : ℚ),
      contractE2 (Matrix.trace (Δ ^ k)).val ν = c • weilReA + d • weilImA →
        c = 0 ∧ d = 0) ∧
    intB ((Matrix.trace (Δ ^ k)).val * weilFormB.1) = 0 ∧
    intB ((Matrix.trace (Δ ^ k)).val * weilFormB.2) = 0 := by
  have htr_mem := horizontal_curvature_trace_mem_su22HorH11Algebra δ Δ hΔ k
  have hkunn := su22HorH11Algebra_le_lefschetzAKunneth δ htr_mem
  have hcont : ∀ ν : CohE, contractE2 (Matrix.trace (Δ ^ k)).val ν ∈ lefschetzAlgA δ :=
    fun ν ↦ contractE2_mem_lefschetzAlgA_of_mem_kunneth δ hkunn ν
  have hint := intB_kunneth_mul_weilFormB δ hkunn
  refine ⟨hcont, fun ν c d heq ↦ ?_, hint.1, hint.2⟩
  exact weilSpaceA_disjoint_lefschetzAlgA δ c d (heq ▸ hcont ν)

/-- **4-FOLD WEIL QUADRATIC & 6-SQUARE IDENTITIES (`su22_weilFourfold_exact_identities`)**:
On `A_t`, for `w_K = (weilReA, weilImA)` and special-fiber `A₀` `(1,1)`-pairs
`a = g₀∧g₃, b = g₁∧g₄, c = Re(g₀∧g₄), d = Re(g₁∧g₃), e = Re(g₀∧ḡ₁), f = Re(g₃∧ḡ₄)`:
1. Kähler primitivity: for every `δ ∈ ℚ`, `kahlerA δ * weilReA = 0 ∧ kahlerA δ * weilImA = 0`,
2. Quadratic identities: `weilReA * weilImA = 0`, `weilReA² = weilImA² = (1/3) • (kahlerA 1)⁴`,
3. Special-fiber `(1,1)`-expansion: `a_im * b_im - a_re * b_re = weilReA` and
   `-(a_re * b_im + a_im * b_re) = weilImA`,
4. Six-square identity: `a_re² + b_re² + c_re² + d_re² + e_re² + f_re² = -((kahlerA 1)²)`. -/
theorem su22_weilFourfold_exact_identities :
    let a := cmulA (eA 0, eA 1) (eA 4, -eA 5)
    let b := cmulA (eA 2, eA 3) (eA 6, -eA 7)
    let c_re := (cmulA (eA 0, eA 1) (eA 6, -eA 7)).1
    let d_re := (cmulA (eA 2, eA 3) (eA 4, -eA 5)).1
    let e_re := (cmulA (eA 0, eA 1) (eA 2, -eA 3)).1
    let f_re := (cmulA (eA 4, -eA 5) (eA 6, eA 7)).1
    (∀ δ : ℚ, kahlerA δ * weilReA = 0 ∧ kahlerA δ * weilImA = 0) ∧
    (weilReA * weilImA = 0 ∧ weilReA * weilReA = weilImA * weilImA ∧
      weilReA * weilReA = (1 / 3 : ℚ) • (kahlerA 1) ^ 4) ∧
    (a.2 * b.2 - a.1 * b.1 = weilReA ∧ -(a.1 * b.2 + a.2 * b.1) = weilImA) ∧
    (a.1 ^ 2 + b.1 ^ 2 + c_re ^ 2 + d_re ^ 2 + e_re ^ 2 + f_re ^ 2 = -((kahlerA 1) ^ 2)) := by
  intro a b c_re d_re e_re f_re
  have heA_sq : ∀ k : Fin 8, eA k * eA k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
  have heA_swap : ∀ i j : Fin 8, eA i * eA j = -(eA j * eA i) := fun i j ↦ ι_anticomm _ _
  have hsq_pair : ∀ i j k l : Fin 8,
      (eA i * eA k + eA j * eA l) ^ 2 = (-2 : ℚ) • ((eA i * eA j) * (eA k * eA l)) := by
    intro i j k l
    have h1 : (eA i * eA k) * (eA i * eA k) = 0 := by
      calc eA i * eA k * (eA i * eA k) = eA i * (eA k * eA i) * eA k := by simp only [mul_assoc]
        _ = -((eA i * eA i) * (eA k * eA k)) := by rw [heA_swap k i]; noncomm_ring
        _ = 0 := by rw [heA_sq, zero_mul, neg_zero]
    have h2 : (eA j * eA l) * (eA j * eA l) = 0 := by
      calc eA j * eA l * (eA j * eA l) = eA j * (eA l * eA j) * eA l := by simp only [mul_assoc]
        _ = -((eA j * eA j) * (eA l * eA l)) := by rw [heA_swap l j]; noncomm_ring
        _ = 0 := by rw [heA_sq, zero_mul, neg_zero]
    have h3 : (eA i * eA k) * (eA j * eA l) = -((eA i * eA j) * (eA k * eA l)) := by
      calc eA i * eA k * (eA j * eA l) = eA i * (eA k * eA j) * eA l := by simp only [mul_assoc]
        _ = -((eA i * eA j) * (eA k * eA l)) := by rw [heA_swap k j]; noncomm_ring
    have h4 : (eA j * eA l) * (eA i * eA k) = -((eA i * eA j) * (eA k * eA l)) := by
      have hc : eA j * eA l * (eA i * eA k) = (eA i * eA k) * (eA j * eA l) :=
        evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨_, _, rfl⟩) _
      rw [hc, h3]
    rw [sq, add_mul, mul_add, mul_add, h1, h2, h3, h4, zero_add, add_zero, neg_smul, two_smul]
    abel
  -- 4) Six-square identity:
  have hsix : a.1 ^ 2 + b.1 ^ 2 + c_re ^ 2 + d_re ^ 2 + e_re ^ 2 + f_re ^ 2 =
      -((kahlerA 1) ^ 2) := by
    have ha1 : a.1 = eA 0 * eA 4 + eA 1 * eA 5 := by dsimp only [a, cmulA]; noncomm_ring
    have hb1 : b.1 = eA 2 * eA 6 + eA 3 * eA 7 := by dsimp only [b, cmulA]; noncomm_ring
    have hc1 : c_re = eA 0 * eA 6 + eA 1 * eA 7 := by dsimp only [c_re, cmulA]; noncomm_ring
    have hd1 : d_re = eA 2 * eA 4 + eA 3 * eA 5 := by dsimp only [d_re, cmulA]; noncomm_ring
    have he1 : e_re = eA 0 * eA 2 + eA 1 * eA 3 := by dsimp only [e_re, cmulA]; noncomm_ring
    have hf1 : f_re = eA 4 * eA 6 + eA 5 * eA 7 := by dsimp only [f_re, cmulA]; noncomm_ring
    rw [ha1, hb1, hc1, hd1, he1, hf1, hsq_pair, hsq_pair, hsq_pair, hsq_pair, hsq_pair, hsq_pair]
    change (-2 : ℚ) • (wA 0 * wA 2) + (-2 : ℚ) • (wA 1 * wA 3) + (-2 : ℚ) • (wA 0 * wA 3) +
        (-2 : ℚ) • (wA 1 * wA 2) + (-2 : ℚ) • (wA 0 * wA 1) + (-2 : ℚ) • (wA 2 * wA 3) =
      -((wA 0 + wA 1 + wA 2 + (1 : ℚ)⁻¹ • wA 3) ^ 2)
    rw [inv_one, one_smul, sq]
    simp only [add_mul, mul_add, wA_sq_zero, zero_add, add_zero]
    rw [wA_comm 1 0, wA_comm 2 0, wA_comm 3 0, wA_comm 2 1, wA_comm 3 1, wA_comm 3 2]
    simp only [neg_smul, two_smul]; abel
  -- 3) (1,1)-pair expansion: cmulA a b = -weilFormA!
  have hab_weil : cmulA a b = -weilFormA := by
    have hcmA_assoc : ∀ x y z : CohA × CohA, cmulA (cmulA x y) z = cmulA x (cmulA y z) := by
      intro x y z; ext <;> dsimp only [cmulA] <;> noncomm_ring
    have hdeg1_swap : ∀ (i₁ j₁ i₂ j₂ : Fin 8) (s₁ s₂ : ℚ),
        cmulA (eA i₁, s₁ • eA j₁) (eA i₂, s₂ • eA j₂) =
          -cmulA (eA i₂, s₂ • eA j₂) (eA i₁, s₁ • eA j₁) := by
      intro i₁ j₁ i₂ j₂ s₁ s₂
      ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;>
        simp only [smul_mul_assoc, mul_smul_comm]
      · rw [heA_swap i₁ i₂, heA_swap j₁ j₂]; module
      · rw [heA_swap i₁ j₂, heA_swap j₁ i₂]; module
    have h31 : cmulA (eA 4, -eA 5) (eA 2, eA 3) = -cmulA (eA 2, eA 3) (eA 4, -eA 5) := by
      simpa only [one_smul, neg_smul] using hdeg1_swap 4 5 2 3 (-1) 1
    dsimp only [a, b, weilFormA]
    have hnl : ∀ x y : CohA × CohA, cmulA (-x) y = -cmulA x y := by
      intro x y; ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring
    have hnr : ∀ x y : CohA × CohA, cmulA x (-y) = -cmulA x y := by
      intro x y; ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring
    calc cmulA (cmulA (eA 0, eA 1) (eA 4, -eA 5)) (cmulA (eA 2, eA 3) (eA 6, -eA 7))
        = cmulA (cmulA (eA 0, eA 1) (cmulA (eA 4, -eA 5) (eA 2, eA 3))) (eA 6, -eA 7) := by
            simp only [hcmA_assoc]
      _ = cmulA (cmulA (eA 0, eA 1) (-cmulA (eA 2, eA 3) (eA 4, -eA 5))) (eA 6, -eA 7) := by
            rw [h31]
      _ = -cmulA (cmulA (cmulA (eA 0, eA 1) (eA 2, eA 3)) (eA 4, -eA 5)) (eA 6, -eA 7) := by
            simp only [hnr, hnl, hcmA_assoc]
  have h3_re : a.2 * b.2 - a.1 * b.1 = weilReA := by
    have h := congrArg Prod.fst hab_weil
    dsimp only [cmulA, Prod.fst_neg, weilReA] at h
    calc a.2 * b.2 - a.1 * b.1 = -(a.1 * b.1 - a.2 * b.2) := by abel
      _ = -(-weilFormA.1) := by rw [h]
      _ = weilFormA.1 := neg_neg _
  have h3_im : -(a.1 * b.2 + a.2 * b.1) = weilImA := by
    have h := congrArg Prod.snd hab_weil
    dsimp only [cmulA, Prod.snd_neg] at h
    change -(a.1 * b.2 + a.2 * b.1) = weilFormA.2
    rw [h, neg_neg]
  -- 1) Kähler primitivity: `kahlerA δ * weilReA = 0 ∧ kahlerA δ * weilImA = 0`
  have hprim : ∀ δ : ℚ, kahlerA δ * weilReA = 0 ∧ kahlerA δ * weilImA = 0 := by
    intro δ
    have hwA_comm_all : ∀ k : Fin 4, ∀ y : CohA, wA k * y = y * wA k := fun k y ↦
      evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨_, _, rfl⟩) y
    have hw_ev : ∀ k : Fin 4, wA k * eA ⟨2 * k.val, by omega⟩ = 0 := fun k ↦ by
      dsimp only [wA]
      calc eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩
          = eA ⟨2 * k.val, by omega⟩ *
              (eA ⟨2 * k.val + 1, by omega⟩ * eA ⟨2 * k.val, by omega⟩) := mul_assoc _ _ _
        _ = -(eA ⟨2 * k.val, by omega⟩ * eA ⟨2 * k.val, by omega⟩ *
              eA ⟨2 * k.val + 1, by omega⟩) := by rw [heA_swap]; noncomm_ring
        _ = 0 := by rw [heA_sq, zero_mul, neg_zero]
    have hw_od : ∀ k : Fin 4, wA k * eA ⟨2 * k.val + 1, by omega⟩ = 0 := fun k ↦ by
      dsimp only [wA]; rw [mul_assoc, heA_sq, mul_zero]
    have hcl : ∀ (w : CohA) (x y : CohA × CohA),
        (w * x.1 = 0 ∧ w * x.2 = 0) → (w * (cmulA x y).1 = 0 ∧ w * (cmulA x y).2 = 0) :=
      fun w x y ⟨h1, h2⟩ ↦ by
        dsimp only [cmulA]
        exact ⟨by rw [mul_sub, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, sub_self],
          by rw [mul_add, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, add_zero]⟩
    have hcr : ∀ (w : CohA) (hw : ∀ y, w * y = y * w) (x y : CohA × CohA),
        (w * y.1 = 0 ∧ w * y.2 = 0) → (w * (cmulA x y).1 = 0 ∧ w * (cmulA x y).2 = 0) :=
      fun w hw x y ⟨h1, h2⟩ ↦ by
        dsimp only [cmulA]
        refine ⟨?_, ?_⟩
        · rw [mul_sub, ← mul_assoc, hw x.1, mul_assoc, h1, mul_zero, ← mul_assoc, hw x.2,
            mul_assoc, h2, mul_zero, sub_self]
        · rw [mul_add, ← mul_assoc, hw x.1, mul_assoc, h2, mul_zero, ← mul_assoc, hw x.2,
            mul_assoc, h1, mul_zero, add_zero]
    have hk0 : wA 0 * weilReA = 0 ∧ wA 0 * weilImA = 0 :=
      hcl _ _ _ (hcl _ _ _ (hcl _ _ _ ⟨hw_ev 0, hw_od 0⟩))
    have hk1 : wA 1 * weilReA = 0 ∧ wA 1 * weilImA = 0 :=
      hcl _ _ _ (hcl _ _ _ (hcr _ (hwA_comm_all 1) _ _ ⟨hw_ev 1, hw_od 1⟩))
    have hk2 : wA 2 * weilReA = 0 ∧ wA 2 * weilImA = 0 :=
      hcl _ _ _ (hcr _ (hwA_comm_all 2) _ _
        ⟨hw_ev 2, by
          change wA 2 * -eA ⟨2 * (2 : Fin 4).val + 1, by omega⟩ = 0
          rw [mul_neg, hw_od 2, neg_zero]⟩)
    have hk3 : wA 3 * weilReA = 0 ∧ wA 3 * weilImA = 0 :=
      hcr _ (hwA_comm_all 3) _ _
        ⟨hw_ev 3, by
          change wA 3 * -eA ⟨2 * (3 : Fin 4).val + 1, by omega⟩ = 0
          rw [mul_neg, hw_od 3, neg_zero]⟩
    change (wA 0 + wA 1 + wA 2 + δ⁻¹ • wA 3) * weilReA = 0 ∧
      (wA 0 + wA 1 + wA 2 + δ⁻¹ • wA 3) * weilImA = 0
    constructor
    · simp only [add_mul, smul_mul_assoc, hk0.1, hk1.1, hk2.1, hk3.1, smul_zero, add_zero]
    · simp only [add_mul, smul_mul_assoc, hk0.2, hk1.2, hk2.2, hk3.2, smul_zero, add_zero]
  -- 2) Quadratic identities: `cmulA weilFormA weilFormA = 0` and conjugate product `16 • volA`!
  have hquad : weilReA * weilImA = 0 ∧ weilReA * weilReA = weilImA * weilImA ∧
      weilReA * weilReA = (1 / 3 : ℚ) • (kahlerA 1) ^ 4 := by
    have hcmA_assoc : ∀ x y z : CohA × CohA, cmulA (cmulA x y) z = cmulA x (cmulA y z) := by
      intro x y z; ext <;> dsimp only [cmulA] <;> noncomm_ring
    have hnl : ∀ x y : CohA × CohA, cmulA (-x) y = -cmulA x y := by
      intro x y; ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring
    have hnr : ∀ x y : CohA × CohA, cmulA x (-y) = -cmulA x y := by
      intro x y; ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring
    have h0l : ∀ y : CohA × CohA, cmulA 0 y = 0 := by intro y; ext <;> simp [cmulA]
    have hdeg1_sw : ∀ (i₁ j₁ i₂ j₂ : Fin 8) (s₁ s₂ : ℚ),
        cmulA (eA i₁, s₁ • eA j₁) (eA i₂, s₂ • eA j₂) =
          -cmulA (eA i₂, s₂ • eA j₂) (eA i₁, s₁ • eA j₁) := by
      intro i₁ j₁ i₂ j₂ s₁ s₂
      ext <;> dsimp only [cmulA, Prod.fst_neg, Prod.snd_neg] <;>
        simp only [smul_mul_assoc, mul_smul_comm]
      · rw [heA_swap i₁ i₂, heA_swap j₁ j₂]; module
      · rw [heA_swap i₁ j₂, heA_swap j₁ i₂]; module
    have hself0 : cmulA (eA 0, eA 1) (eA 0, eA 1) = 0 := by
      ext <;> dsimp only [cmulA, Prod.fst_zero, Prod.snd_zero]
      · rw [heA_sq, heA_sq, sub_self]
      · rw [heA_swap 1 0]; abel
    have hsq0 : cmulA weilFormA weilFormA = 0 := by
      set g0 : CohA × CohA := (eA 0, eA 1)
      set g1 : CohA × CohA := (eA 2, eA 3)
      set g3 : CohA × CohA := (eA 4, -eA 5)
      set g4 : CohA × CohA := (eA 6, -eA 7)
      have h40 : cmulA g4 g0 = -cmulA g0 g4 := by
        simpa only [g4, g0, one_smul, neg_smul] using hdeg1_sw 6 7 0 1 (-1) 1
      have h30 : cmulA g3 g0 = -cmulA g0 g3 := by
        simpa only [g3, g0, one_smul, neg_smul] using hdeg1_sw 4 5 0 1 (-1) 1
      have h10 : cmulA g1 g0 = -cmulA g0 g1 := by
        simpa only [g1, g0, one_smul] using hdeg1_sw 2 3 0 1 1 1
      have hpull : ∀ x y z : CohA × CohA, cmulA x y = -cmulA y x →
          cmulA x (cmulA y z) = -cmulA y (cmulA x z) := fun x y z hxy ↦ by
        rw [← hcmA_assoc, hxy, hnl, hcmA_assoc]
      change cmulA (cmulA (cmulA (cmulA g0 g1) g3) g4) (cmulA (cmulA (cmulA g0 g1) g3) g4) = 0
      simp only [hcmA_assoc]
      rw [hpull g4 g0 _ h40]; simp only [hnr]
      rw [hpull g3 g0 _ h30]; simp only [hnr, neg_neg]
      rw [hpull g1 g0 _ h10]; simp only [hnr]
      rw [← hcmA_assoc g0 g0, hself0, h0l, neg_zero]
    have hre_eq : weilReA * weilReA = weilImA * weilImA :=
      sub_eq_zero.mp (congrArg Prod.fst hsq0)
    have hre_im : weilReA * weilImA = 0 := by
      have h2 := congrArg Prod.snd hsq0
      dsimp only [cmulA, Prod.snd_zero] at h2
      have hcommA : weilImA * weilReA = weilReA * weilImA := by
        have hmem : weilImA ∈ evenSubalgebra 8 := by
          -- Use `a.1, a.2, b.1, b.2 ∈ evenSubalgebra 8` directly instead of `pullA`!
          have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
            Algebra.subset_adjoin ⟨i, j, rfl⟩
          rw [← h3_im]
          have ha1m : a.1 ∈ evenSubalgebra 8 := by
            dsimp only [a, cmulA]; simp only [mul_neg, sub_neg_eq_add]
            exact add_mem (he2 0 4) (he2 1 5)
          have ha2m : a.2 ∈ evenSubalgebra 8 := by
            dsimp only [a, cmulA]; simp only [mul_neg]
            exact add_mem (neg_mem (he2 0 5)) (he2 1 4)
          have hb1m : b.1 ∈ evenSubalgebra 8 := by
            dsimp only [b, cmulA]; simp only [mul_neg, sub_neg_eq_add]
            exact add_mem (he2 2 6) (he2 3 7)
          have hb2m : b.2 ∈ evenSubalgebra 8 := by
            dsimp only [b, cmulA]; simp only [mul_neg]
            exact add_mem (neg_mem (he2 2 7)) (he2 3 6)
          exact neg_mem (add_mem (mul_mem ha1m hb2m) (mul_mem ha2m hb1m))
        exact evenSubalgebra_central 8 hmem weilReA
      dsimp only [weilReA, weilImA] at hcommA
      rw [hcommA] at h2
      have h2' : (2 : ℚ) • (weilReA * weilImA) = 0 := by rw [two_smul]; exact h2
      exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
    -- Conjugate product: `weilReA² + weilImA² = 16 • (wA 0 * wA 1 * wA 2 * wA 3)`!
    have hconj : weilReA * weilReA + weilImA * weilImA =
        (16 : ℚ) • (wA 0 * wA 1 * wA 2 * wA 3) := by
      set g0 : CohA × CohA := (eA 0, eA 1)
      set g1 : CohA × CohA := (eA 2, eA 3)
      set g3 : CohA × CohA := (eA 4, -eA 5)
      set g4 : CohA × CohA := (eA 6, -eA 7)
      set c0 : CohA × CohA := (eA 0, -eA 1)
      set c1 : CohA × CohA := (eA 2, -eA 3)
      set c3 : CohA × CohA := (eA 4, eA 5)
      set c4 : CohA × CohA := (eA 6, eA 7)
      have hcW : (weilReA, -weilImA) = cmulA (cmulA (cmulA c0 c1) c3) c4 := by
        dsimp only [weilReA, weilImA, weilFormA, c0, c1, c3, c4]
        ext <;> dsimp only [cmulA] <;> noncomm_ring
      have hgc : cmulA g0 c0 = (0, (-2 : ℚ) • wA 0) ∧
          cmulA g1 c1 = (0, (-2 : ℚ) • wA 1) ∧
          cmulA g3 c3 = (0, (2 : ℚ) • wA 2) ∧
          cmulA g4 c4 = (0, (2 : ℚ) • wA 3) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · ext <;> dsimp only [g0, g1, g3, g4, c0, c1, c3, c4, cmulA, wA]
          · simp only [mul_neg, neg_mul, heA_sq, neg_zero, sub_self]
          · simp only [mul_neg, neg_mul, neg_neg, heA_swap 1 0, heA_swap 3 2,
              heA_swap 5 4, heA_swap 7 6, neg_smul, two_smul]; abel
      have hpull : ∀ x y z : CohA × CohA, cmulA x y = -cmulA y x →
          cmulA x (cmulA y z) = -cmulA y (cmulA x z) := fun x y z hxy ↦ by
        rw [← hcmA_assoc, hxy, hnl, hcmA_assoc]
      have ha40 : cmulA g4 c0 = -cmulA c0 g4 := by
        simpa only [g4, c0, one_smul, neg_smul] using hdeg1_sw 6 7 0 1 (-1) (-1)
      have ha30 : cmulA g3 c0 = -cmulA c0 g3 := by
        simpa only [g3, c0, one_smul, neg_smul] using hdeg1_sw 4 5 0 1 (-1) (-1)
      have ha10 : cmulA g1 c0 = -cmulA c0 g1 := by
        simpa only [g1, c0, one_smul, neg_smul] using hdeg1_sw 2 3 0 1 1 (-1)
      have ha41 : cmulA g4 c1 = -cmulA c1 g4 := by
        simpa only [g4, c1, one_smul, neg_smul] using hdeg1_sw 6 7 2 3 (-1) (-1)
      have ha31 : cmulA g3 c1 = -cmulA c1 g3 := by
        simpa only [g3, c1, one_smul, neg_smul] using hdeg1_sw 4 5 2 3 (-1) (-1)
      have ha43 : cmulA g4 c3 = -cmulA c3 g4 := by
        simpa only [g4, c3, one_smul, neg_smul] using hdeg1_sw 6 7 4 5 (-1) 1
      have hprod : cmulA weilFormA (weilReA, -weilImA) =
          cmulA (cmulA (cmulA (cmulA g0 c0) (cmulA g1 c1)) (cmulA g3 c3)) (cmulA g4 c4) := by
        rw [hcW]
        change cmulA (cmulA (cmulA (cmulA g0 g1) g3) g4)
          (cmulA (cmulA (cmulA c0 c1) c3) c4) = _
        simp only [hcmA_assoc]
        rw [hpull g4 c0 _ ha40]; simp only [hnr]
        rw [hpull g3 c0 _ ha30]; simp only [hnr, neg_neg]
        rw [hpull g1 c0 _ ha10]; simp only [hnr]
        rw [hpull g4 c1 _ ha41]; simp only [hnr, neg_neg]
        rw [hpull g3 c1 _ ha31]; simp only [hnr]
        rw [hpull g4 c3 _ ha43]; simp only [hnr, neg_neg]
      have h1 := congrArg Prod.fst hprod
      rw [hgc.1, hgc.2.1, hgc.2.2.1, hgc.2.2.2] at h1
      dsimp only [cmulA, weilReA, weilImA] at h1 ⊢
      simp only [zero_mul, mul_zero, zero_sub, zero_add, add_zero, mul_neg, neg_mul,
        sub_neg_eq_add, smul_mul_assoc, mul_smul_comm, smul_neg, neg_neg, smul_smul,
        neg_smul, ← mul_assoc] at h1
      rw [h1]
      congr 1; norm_num
    have hK4 : (kahlerA 1) ^ 4 = (24 : ℚ) • (wA 0 * wA 1 * wA 2 * wA 3) := by
      let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
      let x : Fin 4 → evenSubalgebra 8 := fun k ↦
        ⟨wA k, Algebra.subset_adjoin ⟨_, _, rfl⟩⟩
      have hx2 : ∀ k : Fin 4, x k ^ 2 = 0 := fun k ↦ Subtype.ext (by
        rw [sq]; exact wA_sq_zero k)
      have hev : (x 0 + x 1 + x 2 + x 3) ^ 4 = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by
        have hsq : (x 0 + x 1 + x 2 + x 3) ^ 2 =
            2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) := by
          linear_combination hx2 0 + hx2 1 + hx2 2 + hx2 3
        calc (x 0 + x 1 + x 2 + x 3) ^ 4
            = ((x 0 + x 1 + x 2 + x 3) ^ 2) ^ 2 := by ring
          _ = (2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
                x 1 * x 2 + x 1 * x 3 + x 2 * x 3)) ^ 2 := by rw [hsq]
          _ = 24 * (x 0 * x 1 * x 2 * x 3) := by
              linear_combination
                4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 1 * x 2 + 2 * x 1 * x 3 +
                  2 * x 2 * x 3) * hx2 0 +
                4 * (x 2 ^ 2 + x 3 ^ 2 + 2 * x 2 * x 3 + 2 * x 0 * x 2 + 2 * x 0 * x 3) * hx2 1 +
                4 * (x 3 ^ 2 + 2 * x 0 * x 3 + 2 * x 1 * x 3 + 2 * x 0 * x 1) * hx2 2 +
                4 * (2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2) * hx2 3
          _ = (24 : ℚ) • (x 0 * x 1 * x 2 * x 3) := by
              rw [Algebra.smul_def, map_ofNat]
      have hv := congrArg Subtype.val hev
      change (wA 0 + wA 1 + wA 2 + (1 : ℚ)⁻¹ • wA 3) ^ 4 = _
      rw [inv_one, one_smul]
      exact hv
    refine ⟨hre_im, hre_eq, ?_⟩
    rw [← hre_eq, ← two_smul ℚ (weilReA * weilReA)] at hconj
    rw [hK4, smul_smul]
    have h8 : (1 / 3 : ℚ) * 24 = 8 := by norm_num
    rw [h8]
    have hdiv := congrArg (fun z : CohA ↦ (1 / 2 : ℚ) • z) hconj
    simp only [smul_smul] at hdiv
    norm_num at hdiv
    exact hdiv
  exact ⟨hprim, hquad, ⟨h3_re, h3_im⟩, hsix⟩

/-- Markman 6-fold `SU(3,3)`-horizontal even-degree subalgebra (`Ω_B(δ), weilFormB.1, weilFormB.2`). -/
def su33HorizontalAlgebra (δ : ℚ) : Subalgebra ℚ EvenCohB :=
  Algebra.adjoin ℚ
    { (⟨kahlerB δ, kahlerB_mem_even δ⟩ : EvenCohB),
      ⟨weilFormB.1, weilFormB_mem_even.1⟩,
      ⟨weilFormB.2, weilFormB_mem_even.2⟩ }

/-- Real `SU(2,2)`-horizontal even-degree subalgebra for the 4-fold Weil family (`su22HorH11Subspace δ`
plus `pullA weilReA, pullA weilImA`). -/
def su22FullHorizontalAlgebra (δ : ℚ) : Subalgebra ℚ EvenCohB :=
  Algebra.adjoin ℚ
    ((su22HorH11Subspace δ : Set EvenCohB) ∪
      { (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB),
        ⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ })

/-- **THE `SU(2,2)`-HORIZONTAL SUBALGEBRA STRICTLY CONTAINS THE `SU(3,3)`-HORIZONTAL SUBALGEBRA
(`su22_horizontal_strictly_larger_than_su33`)**:
For every `δ ∈ ℚ`, `su33HorizontalAlgebra δ < su22FullHorizontalAlgebra δ`!
In particular, the 4-fold Weil class `pullA weilReA` is directly a degree-2 element of the
`SU(2,2)`-horizontal subalgebra, whereas it does not lie in Markman's `SU(3,3)` subalgebra! -/
theorem su22_horizontal_strictly_larger_than_su33 (δ : ℚ) :
    su33HorizontalAlgebra δ ≤ su22FullHorizontalAlgebra δ ∧
    (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∈ su22FullHorizontalAlgebra δ ∧
    (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∉ su33HorizontalAlgebra δ ∧
    su33HorizontalAlgebra δ < su22FullHorizontalAlgebra δ := by
  have hmem_h11 : ∀ y ∈ su22HorH11Subspace δ, y ∈ su22FullHorizontalAlgebra δ := fun y hy ↦
    Algebra.subset_adjoin (Set.mem_union_left _ hy)
  have hwRe_mem : (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∈
      su22FullHorizontalAlgebra δ :=
    Algebra.subset_adjoin (Set.mem_union_right _ (by simp))
  have hwIm_mem : (⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ : EvenCohB) ∈
      su22FullHorizontalAlgebra δ :=
    Algebra.subset_adjoin (Set.mem_union_right _ (by simp))
  have hle : su33HorizontalAlgebra δ ≤ su22FullHorizontalAlgebra δ := by
    refine Algebra.adjoin_le ?_
    rintro x (rfl | rfl | rfl)
    · have hk_eq : (⟨kahlerB δ, kahlerB_mem_even δ⟩ : EvenCohB) =
          ⟨pullA (kahlerA δ), pullA_kahlerA_mem_even δ⟩ +
          ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ +
          δ⁻¹ • ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
        apply Subtype.ext; dsimp only [kahlerB, kahlerE]; simp [map_add, map_smul, add_assoc]
      rw [hk_eq]
      refine add_mem (add_mem (hmem_h11 _ (Submodule.subset_span (by simp)))
        (hmem_h11 _ (Submodule.subset_span (by simp))))
        (Subalgebra.smul_mem _ (hmem_h11 _ (Submodule.subset_span (by simp))) _)
    · have h1 : (⟨weilFormB.1, weilFormB_mem_even.1⟩ : EvenCohB) =
          ⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ *
            ⟨pullE reG25E, pullE_reG25E_mem_even⟩ -
          ⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ *
            ⟨pullE imG25E, pullE_imG25E_mem_even⟩ := by
        apply Subtype.ext
        change weilFormB.1 = pullA weilReA * pullE reG25E - pullA weilImA * pullE imG25E
        rw [weilFormB_eq_kunneth]; rfl
      rw [h1]
      exact sub_mem (mul_mem hwRe_mem (hmem_h11 _ (Submodule.subset_span (by simp))))
        (mul_mem hwIm_mem (hmem_h11 _ (Submodule.subset_span (by simp))))
    · have h2 : (⟨weilFormB.2, weilFormB_mem_even.2⟩ : EvenCohB) =
          ⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ *
            ⟨pullE imG25E, pullE_imG25E_mem_even⟩ +
          ⟨pullA weilImA, pullA_weilFormA_mem_even.2⟩ *
            ⟨pullE reG25E, pullE_reG25E_mem_even⟩ := by
        apply Subtype.ext; exact weilFormB_im_eq_kunneth
      rw [h2]
      exact add_mem (mul_mem hwRe_mem (hmem_h11 _ (Submodule.subset_span (by simp))))
        (mul_mem hwIm_mem (hmem_h11 _ (Submodule.subset_span (by simp))))
  -- Strict exclusion: the contraction `volE := eE 0 * eE 1 * eE 2 * eE 3` sends `su33` into `lefschetzAlgA`!
  let volE : CohE := eE 0 * eE 1 * eE 2 * eE 3
  have hE_vol : ∀ a : Fin 4, eE a * volE = 0 := by
    intro a
    have heE_sq : ∀ k : Fin 4, eE k * eE k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
    have heE_sw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
    dsimp only [volE]
    fin_cases a
    · change eE 0 * (eE 0 * eE 1 * eE 2 * eE 3) = 0
      simp only [← mul_assoc, heE_sq 0, zero_mul]
    · calc eE 1 * (eE 0 * eE 1 * eE 2 * eE 3)
          = (eE 1 * eE 0) * eE 1 * eE 2 * eE 3 := by simp only [mul_assoc]
        _ = -(eE 0 * (eE 1 * eE 1) * eE 2 * eE 3) := by rw [heE_sw 1 0]; noncomm_ring
        _ = 0 := by rw [heE_sq, mul_zero, zero_mul, zero_mul, neg_zero]
    · calc eE 2 * (eE 0 * eE 1 * eE 2 * eE 3)
          = (eE 2 * eE 0) * eE 1 * eE 2 * eE 3 := by simp only [mul_assoc]
        _ = -(eE 0 * (eE 2 * eE 1) * eE 2 * eE 3) := by rw [heE_sw 2 0]; noncomm_ring
        _ = eE 0 * eE 1 * (eE 2 * eE 2) * eE 3 := by rw [heE_sw 2 1]; noncomm_ring
        _ = 0 := by rw [heE_sq, mul_zero, zero_mul]
    · calc eE 3 * (eE 0 * eE 1 * eE 2 * eE 3)
          = (eE 3 * eE 0) * eE 1 * eE 2 * eE 3 := by simp only [mul_assoc]
        _ = -(eE 0 * (eE 3 * eE 1) * eE 2 * eE 3) := by rw [heE_sw 3 0]; noncomm_ring
        _ = eE 0 * eE 1 * (eE 3 * eE 2) * eE 3 := by rw [heE_sw 3 1]; noncomm_ring
        _ = -(eE 0 * eE 1 * eE 2 * (eE 3 * eE 3)) := by rw [heE_sw 3 2]; noncomm_ring
        _ = 0 := by rw [heE_sq, mul_zero, neg_zero]
  have hE2_vol : ∀ i j : Fin 4, (eE i * eE j) * volE = 0 := fun i j ↦ by
    rw [mul_assoc, hE_vol j, mul_zero]
  have hsu33_vol : ∀ x ∈ su33HorizontalAlgebra δ,
      ∃ a ∈ lefschetzAlgA δ, x.val * pullE volE = pullA a * pullE volE := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · refine ⟨kahlerA δ, Algebra.subset_adjoin rfl, ?_⟩
        change kahlerB δ * pullE volE = pullA (kahlerA δ) * pullE volE
        dsimp only [kahlerB, kahlerE]
        rw [add_mul, map_add, map_smul, add_mul, smul_mul_assoc, ← map_mul, ← map_mul,
          hE2_vol 0 1, hE2_vol 2 3, map_zero, smul_zero, add_zero, add_zero]
      · refine ⟨0, zero_mem _, ?_⟩
        change weilFormB.1 * pullE volE = pullA 0 * pullE volE
        rw [weilFormB_eq_kunneth]; dsimp only [cmulB, reG25E, imG25E]
        simp only [sub_mul, mul_assoc, ← map_mul, add_mul, hE2_vol, add_zero, sub_self,
          map_zero, mul_zero, zero_mul]
      · refine ⟨0, zero_mem _, ?_⟩
        change weilFormB.2 * pullE volE = pullA 0 * pullE volE
        rw [weilFormB_im_eq_kunneth]; dsimp only [reG25E, imG25E]
        simp only [add_mul, mul_assoc, ← map_mul, sub_mul, hE2_vol, add_zero, sub_self,
          map_zero, mul_zero, zero_mul]
    · intro q
      refine ⟨q • (1 : CohA), Subalgebra.smul_mem _ (one_mem _) q, ?_⟩
      rw [show (algebraMap ℚ EvenCohB q).val = q • (1 : CohB) from
          Algebra.algebraMap_eq_smul_one q, map_smul, map_one, smul_mul_assoc]
    · rintro u v _ _ ⟨a, ha, hu⟩ ⟨b, hb, hv⟩
      exact ⟨a + b, add_mem ha hb, by
        change (u.val + v.val) * pullE volE = _; rw [add_mul, hu, hv, map_add, add_mul]⟩
    · rintro u v _ _ ⟨a, ha, hu⟩ ⟨b, hb, hv⟩
      refine ⟨a * b, mul_mem ha hb, ?_⟩
      change (u.val * v.val) * pullE volE = _
      calc u.val * v.val * pullE volE
          = u.val * (v.val * pullE volE) := mul_assoc _ _ _
        _ = u.val * (pullA b * pullE volE) := by rw [hv]
        _ = (u.val * pullA b) * pullE volE := (mul_assoc _ _ _).symm
        _ = (pullA b * u.val) * pullE volE := by
            rw [evenSubalgebra_central 12 (lefschetzAlgA_pullA_mem_even δ hb) u.val]
        _ = pullA b * (u.val * pullE volE) := mul_assoc _ _ _
        _ = pullA b * (pullA a * pullE volE) := by rw [hu]
        _ = (pullA b * pullA a) * pullE volE := (mul_assoc _ _ _).symm
        _ = (pullA a * pullA b) * pullE volE := by
            rw [evenSubalgebra_central 12 (lefschetzAlgA_pullA_mem_even δ hb) (pullA a)]
        _ = pullA (a * b) * pullE volE := by rw [← map_mul pullA a b]
  have hvol1 : intE2 volE = 1 := by
    have heE_mul : ∀ (k : Fin 4) (y : CohE) (S : Finset (Fin 4)),
        extCoord 4 (eE k * y) S =
          if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 4 y (S.erase k) else 0 := by
      intro k y S
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, mul_apply_eq_comp, eE, extRep_ι_single, extMulOp_apply]
    change extCoord 4 (eE 0 * eE 1 * eE 2 * eE 3) Finset.univ = 1
    rw [mul_assoc (eE 0), mul_assoc (eE 0), mul_assoc (eE 1), heE_mul]
    simp only [show (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) by decide, ↓reduceIte, heE_mul,
      show (1 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 0 by decide,
      show (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 by decide]
    have hc0 : ((Finset.univ : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
    have hc1 : (((Finset.univ : Finset (Fin 4)).erase 0).filter (· < 1)).card = 0 := by decide
    have hc2 : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).filter (· < 2)).card = 0 := by
      decide
    have hc3 : (((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).filter
        (· < 3)).card = 0 := by decide
    have he : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).erase 3 = ∅ := by decide
    have h1 : extCoord 4 (1 : CohE) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    have hlast : extCoord 4 (eE 3) ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2) =
        1 := by
      rw [← mul_one (eE 3), heE_mul]
      simp only [show (3 : Fin 4) ∈ (((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2 by
        decide, ↓reduceIte, hc3, he, h1]
      norm_num
    rw [hc0, hc1, hc2, hlast]; norm_num
  have hnot : (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∉
      su33HorizontalAlgebra δ := by
    intro hmem
    obtain ⟨a, ha, heq⟩ := hsu33_vol _ hmem
    have hpf := congrArg pushforwardA heq
    rw [pushforwardA_pullA_mul_pullE, pushforwardA_pullA_mul_pullE, hvol1, one_smul, one_smul]
      at hpf
    have h0 := weilSpaceA_disjoint_lefschetzAlgA δ 1 0 (by simpa [hpf] using ha)
    exact one_ne_zero h0.1
  exact ⟨hle, hwRe_mem, hnot, lt_of_le_of_ne hle fun h ↦ hnot (h ▸ hwRe_mem)⟩

/-- **FULL `W_K(A_t)` RECOVERY FROM THE `SU(2,2)`-HORIZONTAL WEIL CLASS
(`su22_horizontal_weil_class_recovers_full_weilSpace`)**:
For any algebraic subspace `AlgB ≤ CohB` on `B_t = A_t × E²` (whose `E²`-contractions fall into
`AlgA`):
1. if it contains the `SU(2,2)`-horizontal classes `pullA weilReA` and `pullA weilImA` (via the `volE` contraction),
   OR
2. if it contains the class `weilFormB.2` (via the `imG25E, reG25E` contractions),
in either case `weilSpaceA ≤ AlgA` (the entire 2-dimensional Weil space is algebraic)! -/
theorem su22_horizontal_weil_class_recovers_full_weilSpace
    (AlgB : Submodule ℚ CohB) (AlgA : Submodule ℚ CohA)
    (hCont : ∀ γ ∈ AlgB, ∀ ν : CohE, contractE2 γ ν ∈ AlgA)
    (hWit : (pullA weilReA ∈ AlgB ∧ pullA weilImA ∈ AlgB) ∨ weilFormB.2 ∈ AlgB) :
    weilSpaceA ≤ AlgA := by
  let volE : CohE := eE 0 * eE 1 * eE 2 * eE 3
  have hvol1 : intE2 volE = 1 := by
    have heE_mul : ∀ (k : Fin 4) (y : CohE) (S : Finset (Fin 4)),
        extCoord 4 (eE k * y) S =
          if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 4 y (S.erase k) else 0 := by
      intro k y S
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, mul_apply_eq_comp, eE, extRep_ι_single, extMulOp_apply]
    change extCoord 4 (eE 0 * eE 1 * eE 2 * eE 3) Finset.univ = 1
    rw [mul_assoc (eE 0), mul_assoc (eE 0), mul_assoc (eE 1), heE_mul]
    simp only [show (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) by decide, ↓reduceIte, heE_mul,
      show (1 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 0 by decide,
      show (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 by decide]
    have hc0 : ((Finset.univ : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
    have hc1 : (((Finset.univ : Finset (Fin 4)).erase 0).filter (· < 1)).card = 0 := by decide
    have hc2 : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).filter (· < 2)).card = 0 := by
      decide
    have hc3 : (((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).filter
        (· < 3)).card = 0 := by decide
    have he : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).erase 3 = ∅ := by decide
    have h1 : extCoord 4 (1 : CohE) ∅ = 1 := by
      dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_one, one_apply_eq_self]; simp
    have hlast : extCoord 4 (eE 3) ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2) =
        1 := by
      rw [← mul_one (eE 3), heE_mul]
      simp only [show (3 : Fin 4) ∈ (((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2 by
        decide, ↓reduceIte, hc3, he, h1]
      norm_num
    rw [hc0, hc1, hc2, hlast]; norm_num
  have hboth : weilReA ∈ AlgA ∧ weilImA ∈ AlgA := by
    rcases hWit with ⟨hre, him⟩ | hw2
    · have h1 := hCont _ hre volE
      have h2 := hCont _ him volE
      have h1' : contractE2 (pullA weilReA) volE = weilReA := by
        simpa [hvol1] using contractE2_pullA_mul_pullE weilReA 1 volE
      have h2' : contractE2 (pullA weilImA) volE = weilImA := by
        simpa [hvol1] using contractE2_pullA_mul_pullE weilImA 1 volE
      exact ⟨h1' ▸ h1, h2' ▸ h2⟩
    · have h1 := hCont _ hw2 imG25E
      have h2 := hCont _ hw2 reG25E
      have hTr := transfer_secantCh3EO_eq 1 one_ne_zero 1 0 0 0 (by norm_num)
      have hCw := transferred_secantCh3_contractions_recover_weilA 1 one_ne_zero 1 0 0 0
        (by norm_num)
      have hc1 : contractE2 weilFormB.2 imG25E = (-2 : ℚ) • weilReA := by
        have hx := hCw.1; rw [hTr] at hx
        dsimp only [contractE2] at hx ⊢
        rw [smul_mul_assoc, map_smul] at hx
        have hy := congrArg (fun z : CohA ↦ (-16 : ℚ) • z) hx
        simp only [smul_smul] at hy
        norm_num at hy; rw [← neg_smul] at hy; exact hy
      have hc2 : contractE2 weilFormB.2 reG25E = (-2 : ℚ) • weilImA := by
        have hx := hCw.2.1; rw [hTr] at hx
        dsimp only [contractE2] at hx ⊢
        rw [smul_mul_assoc, map_smul] at hx
        have hy := congrArg (fun z : CohA ↦ (-16 : ℚ) • z) hx
        simp only [smul_smul] at hy
        norm_num at hy; rw [← neg_smul] at hy; exact hy
      rw [hc1] at h1; rw [hc2] at h2
      refine ⟨?_, ?_⟩
      · have := Submodule.smul_mem AlgA (-1 / 2 : ℚ) h1
        rw [smul_smul] at this; norm_num at this; exact this
      · have := Submodule.smul_mem AlgA (-1 / 2 : ℚ) h2
        rw [smul_smul] at this; norm_num at this; exact this
  refine Submodule.span_le.mpr ?_
  rintro x (rfl | rfl)
  · exact hboth.1
  · exact hboth.2

end SU22HorizontalCurvatureBlindness

end HodgeConjecture.Research

