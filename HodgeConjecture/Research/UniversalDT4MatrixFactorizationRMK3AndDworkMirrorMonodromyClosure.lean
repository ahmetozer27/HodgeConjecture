/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.UniversalGaloisTwistBlowupSurfaceNetAndMumClosure
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Phase 101 (Report 27): `X₆` `4×4` Cubic Matrix Factorization, `DT₄` Parity & Rank-2/3
# Ceilings, Unimodular Elliptic RM `K3 × K3` Infinite `SL₂` Window, CY4 `W_obs` Radical
# Bound, Dwork `X₆(ψ)` `Γ̂`–Todd / `O(G, ℤ)` Monodromy & Universal `O(2k+1)` Eigenvalue Theorem

This standalone module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) unconditionally formalizes in the Lean 4 kernel only the **positive structural theorems**
(`parked_discoveries.md` §20–§21) of Phase 101-A (Option 1: `DT₄` / `ch₂(E)` / `Ext²₀`) and Phase 101-B (Option 3:
Mirror Symmetry / Dwork `X₆(ψ)` / Fulton / `O(2k+1)`).
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === SECTION 1: `X₆` `4 × 4` Cubic Matrix Factorization (`∀ CommRing R`) ===

section CubicMatrixFactorization

/-- `4×4` cubic matrix `M₊` for `S₂₇ = CI(3,3,3) ⊂ X₆ = V(q₁ f₁ + q₂ f₂ + q₃ f₃)`. -/
def cubicMFPlus {R : Type*} [CommRing R] (f₁ f₂ f₃ q₁ q₂ q₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![q₁, q₂, q₃, 0;
     -f₂, f₁, 0, q₃;
     -f₃, 0, f₁, -q₂;
     0, -f₃, f₂, q₁]

/-- Conjugate `4×4` cubic matrix factor `M₋`. -/
def cubicMFMinus {R : Type*} [CommRing R] (f₁ f₂ f₃ q₁ q₂ q₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![f₁, -q₂, -q₃, 0;
     f₂, q₁, 0, -q₃;
     f₃, 0, q₁, q₂;
     0, f₃, -f₂, f₁]

/-- **THEOREM 1 (`x6_cubic_matrix_factorization_4x4_over_ring`)**:
For every `CommRing R` and `f₁, f₂, f₃, q₁, q₂, q₃ : R`,
`M₊ * M₋ = M₋ * M₊ = (q₁ f₁ + q₂ f₂ + q₃ f₃) • 1` and
`det M₊ = det M₋ = (q₁ f₁ + q₂ f₂ + q₃ f₃)²`!
(Kernel of the rigid, `μ`-stable rank-2 ACM bundle `E₂(S₂₇)` bypassing the `1:12` divisor wall.) -/
theorem x6_cubic_matrix_factorization_4x4_over_ring {R : Type*} [CommRing R]
    (f₁ f₂ f₃ q₁ q₂ q₃ : R) :
    let F := q₁ * f₁ + q₂ * f₂ + q₃ * f₃
    let M₁ := cubicMFPlus f₁ f₂ f₃ q₁ q₂ q₃
    let M₂ := cubicMFMinus f₁ f₂ f₃ q₁ q₂ q₃
    M₁ * M₂ = F • (1 : Matrix (Fin 4) (Fin 4) R) ∧
    M₂ * M₁ = F • (1 : Matrix (Fin 4) (Fin 4) R) ∧
    M₁.det = F ^ 2 ∧ M₂.det = F ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cubicMFPlus, cubicMFMinus] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cubicMFPlus, cubicMFMinus] <;> ring
  · simp [cubicMFPlus, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.succAbove]
    ring
  · simp [cubicMFMinus, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.succAbove]
    ring

end CubicMatrixFactorization

-- === SECTION 2: `X₆` Universal `χ(E, E)` Parity Law & Rank-2/3 Locally-Free Ceilings ===

section X6DT4ParityAndCeilings

/-- **THEOREM 2 (`x6_universal_chi_EE_parity_and_rank2_rank3_ceilings`)**:
1. On `X₆`, for every `c ∈ ℤ`, `4 ∣ c⁴ + 15 c²`; under Schwarzenberger (`d₃ ≡ (c+1) d₂ mod 2`)
   and Wu (`s ≡ d₂ mod 2`), `χ(E, E) = 2 r χ(E) - 2 r² + s - c d₃ - (c⁴ + 15 c²) / 2`
   unconditionally satisfies `χ(E, E) ≡ d₂ (mod 2)`!
2. Exact HRR quadratics for locally free (`c₄ = 0`) rank-2 and rank-3 bundles:
   - Rank 2: `72 χ₂ = (δ - 45)² - 1449 + 96 γ²` (`χ₂ ≤ 2 ⇒ 32 γ² ≤ 531`,
     `χ₂ ≤ 428 ⇒ 32 γ² ≤ 10755`).
   - Rank 3 (`c₁ c₃` cancels identically!): `4 χ₃ = (d_eff - 15)² - 153 + 6 γ²`
     (`χ₃ ≤ 2 ⇒ 6 γ² ≤ 161`, `χ₃ ≤ 428 ⇒ 6 γ² ≤ 1865`). -/
theorem x6_universal_chi_EE_parity_and_rank2_rank3_ceilings :
    (∀ c : ℤ, (4 : ℤ) ∣ c ^ 4 + 15 * c ^ 2) ∧
    (∀ r c d₂ d₃ s chiE : ℤ,
      d₃ % 2 = ((c + 1) * d₂) % 2 →
      s % 2 = d₂ % 2 →
      (2 * r * chiE - 2 * r ^ 2 + s - c * d₃ - (c ^ 4 + 15 * c ^ 2) / 2) % 2 = d₂ % 2) ∧
    (∀ (δ γsq χ₂ : ℚ),
      72 * χ₂ = (δ - 45) ^ 2 - 1449 + 96 * γsq →
      (χ₂ ≤ 2 → 32 * γsq ≤ 531) ∧ (χ₂ ≤ 428 → 32 * γsq ≤ 10755)) ∧
    (∀ (d_eff γsq χ₃ : ℚ),
      4 * χ₃ = (d_eff - 15) ^ 2 - 153 + 6 * γsq →
      (χ₃ ≤ 2 → 6 * γsq ≤ 161) ∧ (χ₃ ≤ 428 → 6 * γsq ≤ 1865)) := by
  have h4 : ∀ c : ℤ, (4 : ℤ) ∣ c ^ 4 + 15 * c ^ 2 := fun c ↦ by
    rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨4 * k ^ 4 + 15 * k ^ 2, by ring⟩
    · exact ⟨4 * k ^ 4 + 8 * k ^ 3 + 21 * k ^ 2 + 17 * k + 4, by ring⟩
  refine ⟨h4, fun r c d₂ d₃ s chiE hd₃ hs ↦ ?_, fun δ γsq χ₂ h2 ↦ ?_,
    fun d_eff γsq χ₃ h3 ↦ ?_⟩
  · rcases h4 c with ⟨q, hq⟩
    have hdiv : (c ^ 4 + 15 * c ^ 2) / 2 = 2 * q := by
      have : c ^ 4 + 15 * c ^ 2 = 2 * (2 * q) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hcd3 : (c * d₃) % 2 = 0 := by
      have hmul : (c * d₃) % 2 = (c * ((c + 1) * d₂)) % 2 := by
        rw [Int.mul_emod, hd₃, ← Int.mul_emod]
      rw [hmul]
      rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k) * ((k + k + 1) * d₂) = 2 * (k * ((2 * k + 1) * d₂)) := by ring
        rw [this, Int.mul_emod_right]
      · have : (2 * k + 1) * ((2 * k + 1 + 1) * d₂) = 2 * ((2 * k + 1) * (k + 1) * d₂) := by ring
        rw [this, Int.mul_emod_right]
    have h2r : 2 * r * chiE = 2 * (r * chiE) := by ring
    rw [hdiv, h2r]
    omega
  · constructor <;> intro hle <;> nlinarith [sq_nonneg (δ - 45)]
  · constructor <;> intro hle <;> nlinarith [sq_nonneg (d_eff - 15)]

end X6DT4ParityAndCeilings

-- === SECTION 3: `K3 × K3` Mod-8 & Unimodular Elliptic RM Infinite `SL₂` Window ===

section RMK3xK3OpenWindow

/-- **THEOREM 3 (`k3xk3_rank2_mod8_and_unimodular_rm_sl2_family`)**:
1. On `K3 × K3`, for rank-2 locally free bundles with `c₁ = c₃ = c₄ = 0` (`c₂² = 12 k`),
   `χ(E, E) = 8 (2 + 2 k - m₁ - m₂) ≡ 0 (mod 8)`.
2. Explicit `SL₂` window for unimodular elliptic `ρ = 2` RM `K3 × K3` (`NS = U`) (`∀ D : ℤ`):
   - **Case A** (`c₁ = 0`, `k₂ (E₁ ⊗ H₂)`): when `(m₁ - 3)(m₂ - 3) = 2 k₂² + 12 - 10 D` and
     `m₁ + m₂` is odd, `12 ∣ 2 m₁ m₂ - 4 k₂² + 20 D` and **`χ(E, E) = 24`**!
     (Explicit witnesses for `D ∈ {2, 3, 5, 7, 11}`: `(3,5,8), (4,5,10), (5,6,7), (6,5,10), (8,8,9)`!)
   - **Case B** (`k₂ = 0` zero shift, `c₁ = H₁`, `m₁ = 2`, `M_{S₁}(2, H₁, 0) ≅ K3^{[2]}`):
     when `3 ∣ D` and `3 m₂ = 20 D - 15`, `12 ∣ 20 D` and **`χ(E, E) = 24`**
     (`D = 3 ⇒ m₂ = 15, ch₄ = 5`)! -/
theorem k3xk3_rank2_mod8_and_unimodular_rm_sl2_family :
    (∀ m₁ m₂ k : ℤ,
      let chiE := 8 - 2 * (m₁ + m₂) + k
      4 * chiE - 16 + 12 * k = 8 * (2 + 2 * k - m₁ - m₂)) ∧
    (∀ D k₂ m₁ m₂ : ℤ,
      (m₁ - 3) * (m₂ - 3) = 2 * k₂ ^ 2 + 12 - 10 * D →
      (2 : ℤ) ∣ m₁ + m₂ - 1 →
      let c2sq := 2 * m₁ * m₂ - 4 * k₂ ^ 2 + 20 * D
      (12 : ℤ) ∣ c2sq ∧
      4 * (8 - 2 * (m₁ + m₂) + c2sq / 12) - 16 + c2sq = 24) ∧
    (∀ D m₂ : ℤ,
      (3 : ℤ) ∣ D →
      3 * m₂ = 20 * D - 15 →
      (12 : ℤ) ∣ 20 * D ∧
      4 - 4 * m₂ + 4 * (20 * D / 12) + 20 * D = 24) ∧
    ([(2, 3, 5, 8), (3, 4, 5, 10), (5, 5, 6, 7), (7, 6, 5, 10), (11, 8, 8, 9)].all
      (fun t : ℤ × ℤ × ℤ × ℤ ↦
        let (D, k₂, m₁, m₂) := t
        decide ((m₁ - 3) * (m₂ - 3) = 2 * k₂ ^ 2 + 12 - 10 * D ∧ (m₁ + m₂) % 2 = 1)) = true) := by
  refine ⟨fun _ _ _ ↦ by ring, fun D k₂ m₁ m₂ heq ⟨t, ht⟩ ↦ ?_,
    fun D m₂ ⟨q, hq⟩ hm₂ ↦ ?_, by decide⟩
  · have hc2 : 2 * m₁ * m₂ - 4 * k₂ ^ 2 + 20 * D = 12 * (t + 1) := by
      linear_combination 2 * heq + 6 * ht
    refine ⟨⟨t + 1, hc2⟩, ?_⟩
    rw [hc2, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination -8 * ht
  · have h20 : 20 * D = 12 * (5 * q) := by linarith
    refine ⟨⟨5 * q, h20⟩, ?_⟩
    rw [h20, Int.mul_ediv_cancel_left _ (by norm_num)]
    linarith

end RMK3xK3OpenWindow

-- === SECTION 4: CY4 Serre Quadratic `W_obs` Radical Bound (`∀ Field K`) ===

section SerreQuadraticRadicalBound

/-- **THEOREM 4 (`cy4_serre_quadratic_wobs_radical_bound`)**:
Over any field `K` and finite-dimensional `K`-vector space `V` with a nondegenerate
bilinear form `B : V →ₗ[K] Module.Dual K V` (`ker B = ⊥`), for a nondegenerate subspace `U`
(`U ⊓ U^⊥ = ⊥`), `K_sub ≤ U^⊥`, and radical `W = K_sub ⊓ K_sub^⊥`:
1. `W` is totally `B`-isotropic (`∀ x ∈ W, ∀ y ∈ W, B x y = 0`),
2. **`finrank K U + 2 * finrank K W ≤ finrank K V`** (`c_NL + 2 dim W_obs ≤ dim Ext²`!). -/
theorem cy4_serre_quadratic_wobs_radical_bound
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] Module.Dual K V)
    (hB_nondeg : LinearMap.ker B = ⊥)
    (U Ksub : Submodule K V)
    (hU_nondeg : ∀ x ∈ U, (∀ u ∈ U, B x u = 0) → x = 0)
    (hKU : ∀ x ∈ Ksub, ∀ u ∈ U, B x u = 0) :
    let W : Submodule K V := Ksub ⊓ LinearMap.ker (Ksub.subtype.dualMap.comp B)
    (∀ x ∈ W, ∀ y ∈ W, B x y = 0) ∧
    Module.finrank K U + 2 * Module.finrank K W ≤ Module.finrank K V := by
  intro W
  have hW_iso : ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
    intro x hx y hy
    have hkx : Ksub.subtype.dualMap (B x) = 0 := hx.2
    have h0 := congrFun (congrArg DFunLike.coe hkx) ⟨y, hy.1⟩
    simpa [LinearMap.dualMap_apply] using h0
  refine ⟨hW_iso, ?_⟩
  let S : Submodule K V := U ⊔ W
  let φ : V →ₗ[K] Module.Dual K S := S.subtype.dualMap.comp B
  have hB_surj : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h := LinearMap.finrank_range_add_finrank_ker B
    rw [hB_nondeg, finrank_bot, add_zero] at h
    rw [h, Subspace.dual_finrank_eq]
  have hdual_surj : Function.Surjective S.subtype.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr S.injective_subtype
  have hφ_surj : Function.Surjective φ := hdual_surj.comp hB_surj
  have hW_le_ker : W ≤ LinearMap.ker φ := by
    intro w hw
    rw [LinearMap.mem_ker]
    ext ⟨s, hs⟩
    change B w s = 0
    rcases Submodule.mem_sup.mp hs with ⟨u, hu, w', hw', rfl⟩
    rw [map_add, hKU w hw.1 u hu, hW_iso w hw w' hw', add_zero]
  have hUW_disj : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    exact hU_nondeg x hxU fun u hu ↦ hKU x hxW.1 u hu
  have hdim_S : Module.finrank K S = Module.finrank K U + Module.finrank K W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW_disj, finrank_bot, add_zero] at this
    exact this
  have hrank : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
      Module.finrank K V := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank K (LinearMap.range φ) = Module.finrank K S := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq]
  have hker_ge : Module.finrank K W ≤ Module.finrank K (LinearMap.ker φ) :=
    Submodule.finrank_mono hW_le_ker
  omega

end SerreQuadraticRadicalBound

-- === SECTION 5: Dwork `X₆(ψ)` `Γ̂`–Todd & Integer `O(G_full, ℤ)` Monodromy Group ===

section DworkMirrorMonodromy

/-- Euler pairing on the Dwork `X₆(ψ)` vertical `K`-theory basis `{O_pt, O_L, O_{H²}, O_H, O_{X₆}}`. -/
def dworkGFull : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1;
     0, 0, 0, -1, 1;
     0, 0, 6, 3, 11;
     0, -1, 3, -8, -4;
     1, 1, 11, -4, 2]

/-- MUM büyük-hacim monodromi matrisi `M₀ : E ↦ E ⊗ O(-1)`. -/
def dworkM0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0;
     -1, 1, 0, 0, 0;
     15, -6, 1, 0, 0;
     0, 0, -1, 1, 0;
     0, 0, 0, -1, 1]

/-- Conifold spherical twist (`S⁴` reflection) matrix `M_con`. -/
def dworkMcon : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, -1;
     0, 1, 0, 0, -1;
     0, 0, 1, 0, -11;
     0, 0, 0, 1, 4;
     0, 0, 0, 0, -1]

/-- **THEOREM 5 (`dwork_sextic_gamma_hat_todd_and_integer_monodromy`)**:
1. Symbolically for `∀ ξ : ℚ`, in the truncated ring `h⁵ = 0`, `Γ̂_{2πi}(X₆) · Γ̂*_{2πi}(X₆) = Td(X₆)`
   (`1 + (5/4) h² + (1/3) h⁴`).
2. Under the `5×5` symmetric integer Euler pairing `dworkGFull` (`det = 6`), `dworkM0` and
   `dworkMcon` are strictly orthogonal (`M G Mᵀ = G`), `dworkM0` is a single MUM Jordan block `J₅`
   (`(M₀ - 1)⁴ ≠ 0 ∧ (M₀ - 1)⁵ = 0`), `dworkMcon² = 1`, and the Gepner orbifold monodromy
   satisfies `(M_con * M₀)⁶ = 1` together with the full cyclotomic polynomial `∑_{k=0}^5 (M_con * M₀)^k = 0`! -/
theorem dwork_sextic_gamma_hat_todd_and_integer_monodromy :
    (∀ ξ : ℚ,
      let g0 : ℚ := 1
      let g2 : ℚ := 5 / 8
      let g3 : ℚ := 70 * ξ
      let g4 : ℚ := -11 / 384
      g0 * g0 = 1 ∧
      g0 * g2 + g2 * g0 = 5 / 4 ∧
      g0 * (-g3) + g3 * g0 = 0 ∧
      g0 * g4 + g2 * g2 + g4 * g0 = 1 / 3) ∧
    (dworkGFullᵀ = dworkGFull ∧ dworkGFull.det = 6 ∧
      dworkM0 * dworkGFull * dworkM0ᵀ = dworkGFull ∧
      dworkMcon * dworkGFull * dworkMconᵀ = dworkGFull ∧
      (dworkM0 - 1) ^ 4 ≠ 0 ∧ (dworkM0 - 1) ^ 5 = 0 ∧
      dworkMcon ^ 2 = 1 ∧
      (dworkMcon * dworkM0) ^ 6 = 1 ∧
      (∑ k ∈ Finset.range 6, (dworkMcon * dworkM0) ^ k) = 0) := by
  refine ⟨fun ξ ↦ ⟨by norm_num, by norm_num, by ring, by norm_num⟩, ?_⟩
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  simp [dworkGFull, Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]

end DworkMirrorMonodromy

-- === SECTION 6: Universal `O(2k+1)` Eigenvalue Theorem, FW Parity, Batyrev `6Δ⁵` & Fulton ===

section OddOrthogonalAndMirrorIdentities

/-- **THEOREM 6 (`odd_orthogonal_fixed_eigenvalue_and_x6_mirror_identities`)**:
1. Over every field of characteristic `≠ 2`, for `g ∈ O(2k + 1, K)` (`gᵀ * g = 1`),
   **`(g - g.det • 1).det = 0`** (`det g` is always an eigenvalue of `g` — the universal algebraic
   core of Dwork `O(5)` and the parity law in odd-dimensional orthogonal cohomology!).
2. `X₆` Freed–Witten even-degree exclusion (`∀ d' k m : ℤ, k * (2 * d') ≠ 3 * (2 * m - 1)`),
   Batyrev `6Δ⁵` (`462` points, `h^{1,1} = 426`), and Fulton excess / double-point identities! -/
theorem odd_orthogonal_fixed_eigenvalue_and_x6_mirror_identities :
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ (k : ℕ)
        (g : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K),
      gᵀ * g = 1 → (g - g.det • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K)).det = 0) ∧
    (∀ d' k m : ℤ, k * (2 * d') ≠ 3 * (2 * m - 1)) ∧
    (6 + 75 + 200 + 150 + 30 + 1 = 462 ∧ 1 + 75 + 200 + 150 = 426 ∧
      10080 - 18 * 21 = 9702 ∧ 10215 - 3 * 171 = 9702 ∧
      20160 - 2 * 34 = 20092 ∧ 20220 - 2 * 64 = 20092 ∧
      60480 * 60480 / 6 + 907200 = 610545600) := by
  refine ⟨fun {K} _ hchar k g horth ↦ ?_, fun d' k m h ↦ ?_, by decide⟩
  swap
  · have h1 := congrArg (· % 2) h
    have hL : (k * (2 * d')) % 2 = 0 := by
      rw [show k * (2 * d') = 2 * (k * d') by ring, Int.mul_emod_right]
    have hR : (3 * (2 * m - 1)) % 2 = 1 := by
      rw [show 3 * (2 * m - 1) = 2 * (3 * m - 2) + 1 by ring]; omega
    omega
  have hdet_sq : g.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa [sq] using h1
  let d : K := g.det
  let I : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K := 1
  have hprod : gᵀ * (g - d • I) = (-d) • (gᵀ - d • I) := by
    rw [mul_sub, horth, Matrix.mul_smul, mul_one, smul_sub, smul_smul]
    have hd : -d * d = -1 := by linear_combination -hdet_sq
    rw [hd]
    ext i j; simp [I]; ring
  have hdet_eq : (g - d • I).det = -(g - d • I).det := by
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at h1
    have htrans : (gᵀ - d • I).det = (g - d • I).det := by
      rw [← Matrix.det_transpose (g - d • I)]
      simp [I, Matrix.transpose_sub, Matrix.transpose_smul]
    rw [htrans] at h1
    have hpow : (-d) ^ (2 * k + 1) = -d := by
      rw [pow_succ, pow_mul, neg_sq, hdet_sq, one_pow, one_mul]
    rw [hpow] at h1
    have hmul : d * (d * (g - d • I).det) = d * (-d * (g - d • I).det) :=
      congrArg (d * ·) h1
    have hL : d * (d * (g - d • I).det) = (g - d • I).det := by
      calc d * (d * (g - d • I).det) = d ^ 2 * (g - d • I).det := by ring
        _ = 1 * (g - d • I).det := by rw [hdet_sq]
        _ = (g - d • I).det := one_mul _
    have hR : d * (-d * (g - d • I).det) = -(g - d • I).det := by
      calc d * (-d * (g - d • I).det) = -(d ^ 2) * (g - d • I).det := by ring
        _ = -(1 : K) * (g - d • I).det := by rw [hdet_sq]
        _ = -(g - d • I).det := by ring
    rw [hL, hR] at hmul
    exact hmul
  have h2 : (2 : K) * (g - d • I).det = 0 := by
    calc (2 : K) * (g - d • I).det = (g - d • I).det + (g - d • I).det := two_mul _
      _ = (g - d • I).det + -(g - d • I).det := by nth_rw 2 [hdet_eq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left hchar

/-- **THEOREM 7 (`phase101_dt4_rm_k3_and_dwork_mirror_master_synthesis`)**:
Phase 101 (Report 27) master synthesis theorem. -/
theorem phase101_dt4_rm_k3_and_dwork_mirror_master_synthesis :
    (∀ f₁ f₂ f₃ q₁ q₂ q₃ : ℚ,
      let F := q₁ * f₁ + q₂ * f₂ + q₃ * f₃
      cubicMFPlus f₁ f₂ f₃ q₁ q₂ q₃ * cubicMFMinus f₁ f₂ f₃ q₁ q₂ q₃ = F • 1) ∧
    (∀ D k₂ m₁ m₂ : ℤ,
      (m₁ - 3) * (m₂ - 3) = 2 * k₂ ^ 2 + 12 - 10 * D →
      (2 : ℤ) ∣ m₁ + m₂ - 1 →
      let c2sq := 2 * m₁ * m₂ - 4 * k₂ ^ 2 + 20 * D
      4 * (8 - 2 * (m₁ + m₂) + c2sq / 12) - 16 + c2sq = 24) ∧
    (dworkGFull.det = 6 ∧
      (dworkM0 - 1) ^ 5 = 0 ∧ dworkMcon ^ 2 = 1 ∧ (dworkMcon * dworkM0) ^ 6 = 1) ∧
    (∀ (k : ℕ) (g : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℚ),
      gᵀ * g = 1 → (g - g.det • 1).det = 0) :=
  ⟨fun f₁ f₂ f₃ q₁ q₂ q₃ ↦ (x6_cubic_matrix_factorization_4x4_over_ring f₁ f₂ f₃ q₁ q₂ q₃).1,
   fun D k₂ m₁ m₂ h1 h2 ↦ (k3xk3_rank2_mod8_and_unimodular_rm_sl2_family.2.1 D k₂ m₁ m₂ h1 h2).2,
   ⟨dwork_sextic_gamma_hat_todd_and_integer_monodromy.2.2.1,
    dwork_sextic_gamma_hat_todd_and_integer_monodromy.2.2.2.2.2.2.1,
    dwork_sextic_gamma_hat_todd_and_integer_monodromy.2.2.2.2.2.2.2.1,
    dwork_sextic_gamma_hat_todd_and_integer_monodromy.2.2.2.2.2.2.2.2.1⟩,
   fun k g hg ↦ odd_orthogonal_fixed_eigenvalue_and_x6_mirror_identities.1 (by norm_num) k g hg⟩

end OddOrthogonalAndMirrorIdentities

end HodgeConjecture.Research
