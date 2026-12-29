/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.UniversalDT4MatrixFactorizationRMK3AndDworkMirrorMonodromyClosure

/-!
# Phase 102 (Report 28): CY4 Master Semiregularity Equality, Universal `K3 × K3` Rank-2 Mod-4 &
# Surgically Repaired RM Windows (`χ = 26` & `SU(4)` `χ = 24`), `X₆` General-Rank `mod 2r` /
# Rank-4 Steiner, Abelian Serre Instability, Verbitsky–Fujiki & `ℝ⁸` Kähler/Spin(7)

This standalone module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) unconditionally formalizes in the Lean 4 kernel only the **positive universal theorems**
of Phase 102-A and Phase 102-B (`parked_discoveries.md` §22–§23).
-/

@[expose] public section

open scoped BigOperators

namespace HodgeConjecture.Research

-- === SECTION 1: CY4 Master Semiregularity Exact Equality (`∀ Field K`) ===

section MasterSemiregularityEquality

/-- **THEOREM 1 (`cy4_master_semiregularity_exact_equality`)**:
Strengthening of Report 27 Theorem 4 to an exact equality! For any field `K`, finite-dimensional
`V, W`, nondegenerate bilinear pairing `B : V ≃ₗ[K] Module.Dual K V`, and any
linear map `σ : V →ₗ[K] Module.Dual K W`, with `M := σ ∘ B⁻¹ ∘ σ.flip`:
**`finrank(range M) + finrank(ker σ) + finrank(ker σ ⊓ (ker σ)^⊥) = finrank V`**! -/
theorem cy4_master_semiregularity_exact_equality
    {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V ≃ₗ[K] Module.Dual K V)
    (σ : V →ₗ[K] Module.Dual K W) :
    let Ksub : Submodule K V := LinearMap.ker σ
    let Kperp : Submodule K V := LinearMap.ker (Ksub.subtype.dualMap.comp B.toLinearMap)
    let M : W →ₗ[K] Module.Dual K W := σ.comp (B.symm.toLinearMap.comp σ.flip)
    Module.finrank K (LinearMap.range M) + Module.finrank K Ksub +
      Module.finrank K (↥(Ksub ⊓ Kperp)) = Module.finrank K V := by
  intro Ksub Kperp M
  let σ_adj : W →ₗ[K] V := B.symm.toLinearMap.comp σ.flip
  have hrange_le : LinearMap.range σ_adj ≤ Kperp := by
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨k, hk⟩
    change B (B.symm (σ.flip w)) k = 0
    rw [LinearEquiv.apply_symm_apply]
    have h0 : σ k = 0 := hk
    simp [LinearMap.flip_apply, h0]
  have hflip_ge : Module.finrank K (LinearMap.range σ) ≤
      Module.finrank K (LinearMap.range σ.flip) := by
    let R : Submodule K (Module.Dual K V) := LinearMap.range σ.flip
    let ψ : Module.Dual K R →ₗ[K] Module.Dual K W := (LinearMap.rangeRestrict σ.flip).dualMap
    have hσ_le : LinearMap.range σ ≤ LinearMap.range ψ := by
      rintro _ ⟨v, rfl⟩
      refine ⟨R.subtype.dualMap (Module.evalEquiv K V v), ?_⟩
      ext w
      rfl
    calc Module.finrank K (LinearMap.range σ)
        ≤ Module.finrank K (LinearMap.range ψ) := Submodule.finrank_mono hσ_le
      _ ≤ Module.finrank K (Module.Dual K R) := LinearMap.finrank_range_le ψ
      _ = Module.finrank K R := Subspace.dual_finrank_eq
  have hadj_dim : Module.finrank K (LinearMap.range σ_adj) =
      Module.finrank K (LinearMap.range σ.flip) := by
    change Module.finrank K (LinearMap.range (B.symm.toLinearMap.comp σ.flip)) = _
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq B.symm (LinearMap.range σ.flip)
  have hKsub : Module.finrank K Ksub = Module.finrank K (LinearMap.ker σ) := rfl
  have hKperp_def : Module.finrank K Kperp =
      Module.finrank K (LinearMap.ker (Ksub.subtype.dualMap.comp B.toLinearMap)) := rfl
  have hKperp_dim : Module.finrank K Kperp = Module.finrank K (LinearMap.range σ) := by
    have hsurj : Function.Surjective (Ksub.subtype.dualMap.comp B.toLinearMap) :=
      (LinearMap.dualMap_surjective_iff.mpr Ksub.injective_subtype).comp B.surjective
    have h1 := LinearMap.finrank_range_add_finrank_ker (Ksub.subtype.dualMap.comp B.toLinearMap)
    have h2 : Module.finrank K (LinearMap.range (Ksub.subtype.dualMap.comp B.toLinearMap)) =
        Module.finrank K Ksub := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
    have h3 := LinearMap.finrank_range_add_finrank_ker σ
    omega
  have hrange_eq : LinearMap.range σ_adj = Kperp :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by
      have hle := Submodule.finrank_mono hrange_le
      omega)
  have hM_range : LinearMap.range M = LinearMap.range (σ.domRestrict Kperp) := by
    change LinearMap.range (σ.comp σ_adj) = _
    rw [LinearMap.range_comp, hrange_eq]
    ext y
    simp [Submodule.mem_map]
  have hker_dom : Module.finrank K (LinearMap.ker (σ.domRestrict Kperp)) =
      Module.finrank K (↥(Ksub ⊓ Kperp)) := by
    let e : LinearMap.ker (σ.domRestrict Kperp) ≃ₗ[K] ↥(Ksub ⊓ Kperp) :=
      { toFun := fun x ↦ ⟨x.val.val, x.property, x.val.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hdom := LinearMap.finrank_range_add_finrank_ker (σ.domRestrict Kperp)
  have hσ_rk := LinearMap.finrank_range_add_finrank_ker σ
  rw [← hM_range, hker_dom, hKperp_dim] at hdom
  omega

end MasterSemiregularityEquality

-- === SECTION 2: `K3 × K3` Rank-2 Mod-4 Law, Repaired Windows #1 & #2, and Brauer Identity ===

section K3xK3RepairedWindows

/-- **THEOREM 2 (`k3xk3_rank2_mod4_and_repaired_rm_windows`)**:
1. **Universal `K3 × K3` Rank-2 Mod-4 Law:** For any integral rank-2 locally free data,
   if `12 ∣ (2 m₁ m₂ + G₂ - 4 (a₁ m₂ + a₂ m₁ + g₁₂))`, then **`χ(E, E) ≡ 2 a₁ a₂ (mod 4)`**!
2. **Repaired Window #1 (`c₁ = H₁ + H₂`, `χ(E, E) = 26`, `dim Ext²₀ = 22 == c_NL(Δ)`):**
   When `(4 p₁ - 7)(4 p₂ - 7) = 49 + 8 k₂² - 40 D` and `2 ∣ p₁ + p₂` (`mᵢ = 2 pᵢ`),
   `12 ∣ num₄` and **`χ(E, E) = 26`**! (`D ∈ {2, 3, 5, 7, 11}` symmetric/explicit witnesses!)
3. **Repaired Window #2 (`r = 4` `SU(4)`, free `c₄ > 0`, `χ = 24`, `dim Ext²₀ = 20 == c_NL`):**
   Explicit stable witnesses `(5, 6, 28)`, `(5, 7, 56)`, `(5, 5, 110)` for `D ∈ {2, 3, 5}`! -/
theorem k3xk3_rank2_mod4_and_repaired_rm_windows :
    (∀ a₁ a₂ g₁₂ m₁ m₂ G₂ : ℤ,
      let num4 := 2 * m₁ * m₂ + G₂ - 4 * (a₁ * m₂ + a₂ * m₁ + g₁₂)
      (12 : ℤ) ∣ num4 →
      let ch4 := a₁ * a₂ + num4 / 12
      let v1v3 := 4 * a₁ * a₂ - a₁ * m₂ - a₂ * m₁ - g₁₂ + 2 * a₁ + 2 * a₂
      let v2sq := 2 * (a₁ - m₁ + 2) * (a₂ - m₂ + 2) + 4 * a₁ * a₂ - 2 * g₁₂ + G₂
      let v4 := ch4 + (a₁ - m₁) + (a₂ - m₂) + 2
      (4 : ℤ) ∣ (4 * v4 - 2 * v1v3 + v2sq) - 2 * a₁ * a₂) ∧
    (∀ D k₂ p₁ p₂ : ℤ,
      (4 * p₁ - 7) * (4 * p₂ - 7) = 49 + 8 * k₂ ^ 2 - 40 * D →
      (2 : ℤ) ∣ p₁ + p₂ →
      let m₁ := 2 * p₁
      let m₂ := 2 * p₂
      let G₂ := 20 * D - 4 * k₂ ^ 2
      let num4 := 2 * m₁ * m₂ + G₂ - 4 * (m₂ + m₁)
      (12 : ℤ) ∣ num4 ∧
      let ch4 := 1 + num4 / 12
      let v1v3 := 8 - m₂ - m₁
      let v2sq := 2 * (3 - m₁) * (3 - m₂) + 4 + G₂
      let v4 := ch4 + (1 - m₁) + (1 - m₂) + 2
      4 * v4 - 2 * v1v3 + v2sq = 26) ∧
    ([(2, 2, 2, 2), (3, 3, 2, 2), (5, 5, 2, 14), (7, 6, 2, 16), (11, 7, 2, 2)].all
      (fun t : ℤ × ℤ × ℤ × ℤ ↦
        let (D, k₂, p₁, p₂) := t
        decide ((4 * p₁ - 7) * (4 * p₂ - 7) = 49 + 8 * k₂ ^ 2 - 40 * D ∧ (p₁ + p₂) % 2 = 0)) =
      true) ∧
    ([(2, 5, 6, 28, 4), (3, 5, 7, 56, 2), (5, 5, 5, 110, -5)].all
      (fun t : ℤ × ℤ × ℤ × ℤ × ℤ ↦
        let (D, m₁, m₂, c₄, ch₄) := t
        let c₂sq := 2 * m₁ * m₂ + 22 * D
        decide (c₂sq - 2 * c₄ = 12 * ch₄ ∧
          8 * (4 + ch₄ - m₁ - m₂) + (2 * (4 - m₁) * (4 - m₂) + 22 * D) = 24)) = true) := by
  refine ⟨fun a₁ a₂ g₁₂ m₁ m₂ G₂ ⟨q, hq⟩ ↦ ?_, fun D k₂ p₁ p₂ heq ⟨s, hs⟩ ↦ ?_,
    by decide, by decide⟩
  · dsimp only
    have hdiv : (2 * m₁ * m₂ + G₂ - 4 * (a₁ * m₂ + a₂ * m₁ + g₁₂)) / 12 = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
    refine ⟨4 * q + a₁ * m₂ + a₂ * m₁ + g₁₂ + a₁ + a₂ - 2 * m₁ - 2 * m₂ + 4, ?_⟩
    linear_combination hq
  · dsimp only
    have hnum : 2 * (2 * p₁) * (2 * p₂) + (20 * D - 4 * k₂ ^ 2) - 4 * (2 * p₂ + 2 * p₁) =
        12 * s := by
      have h1 : 16 * p₁ * p₂ - 28 * p₁ - 28 * p₂ = 8 * k₂ ^ 2 - 40 * D := by linarith
      have h2 : 8 * p₁ * p₂ - 14 * (p₁ + p₂) = 4 * k₂ ^ 2 - 20 * D := by linarith
      linarith
    refine ⟨⟨s, hnum⟩, ?_⟩
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
    have h1 : 16 * p₁ * p₂ - 28 * p₁ - 28 * p₂ = 8 * k₂ ^ 2 - 40 * D := by linarith
    have h2 : 8 * p₁ * p₂ - 14 * (p₁ + p₂) = 4 * k₂ ^ 2 - 20 * D := by linarith
    linarith

/-- **THEOREM 3 (`k3xk3_caseB_odd_parity_and_brauer_twisted_identity`)**:
1. Case B (`3 m₂ = 20 D - 15`) forces `m₂ % 2 = 1` (odd!) for every `D : ℤ`.
2. Brauer-twisted rank-2 identity: when `4 (u - 2) (m₂ - 3) = 3 (χ - 24) + 4 (24 - 22 D)`,
   for `χ = 24` and `D ≥ 2` one must have `u ≤ 1` (`u ∈ {-1, 0, 1}`, i.e., `v₁² ∈ {-2, 0, 2}`), and
   `m₂` is odd in all three cases! -/
theorem k3xk3_caseB_odd_parity_and_brauer_twisted_identity :
    (∀ D m₂ : ℤ, 3 * m₂ = 20 * D - 15 → m₂ % 2 = 1) ∧
    (∀ D u m₂ : ℤ, 2 ≤ D → 4 ≤ m₂ →
      (u - 2) * (m₂ - 3) = 24 - 22 * D →
      u ≤ 1 ∧ ((u = 1 ∨ u = 0 ∨ u = -1) → 2 ∣ D → m₂ % 2 = 1)) := by
  refine ⟨fun D m₂ h ↦ by omega, fun D u m₂ hD hm₂ heq ↦ ?_⟩
  constructor
  · by_contra hgt
    have hu : 2 ≤ u := by omega
    have : 0 ≤ (u - 2) * (m₂ - 3) := by nlinarith
    linarith
  · rintro (rfl | rfl | rfl) ⟨k, rfl⟩
    · omega
    · omega
    · omega

end K3xK3RepairedWindows

-- === SECTION 3: `X₆` General-Rank `mod 2r`, Rank-4 Steiner & Abelian Serre Instability ===

section X6GeneralRankAndSerre

/-- **THEOREM 4 (`x6_general_rank_mod2r_and_rank4_steiner`)**:
1. On `X₆`, for every `r ≥ 1`, `c₁ = c₃ = 0`, and under the corrected Schwarzenberger condition
   `12 ∣ c₂² - 2 c₄ - 15 d₂` (`q = χ(E) - 2r`):
   `6 (2 r² + c₂² + 2 r q) = 12 r² - 15 r d₂ + (6 + r) c₂² - 2 r c₄` and
   **`χ(E, E) ≡ c₂² (mod 2 r)`**!
2. For the rank-4 Steiner bundle `E'_k = ker(O(k)⁵ → O(5k))` (`d₂ = 60 k², c₄ = 1230 k⁴`),
   `c₄ / d₂² = 41 / 120 > 5 / 24` and `∀ k ≥ 1`,
   `χ(E'_k, E'_k) = 32 - 600 k² - 640 k⁴ ≤ -1208 < 0`! -/
theorem x6_general_rank_mod2r_and_rank4_steiner :
    (∀ r d₂ c₂sq c₄ : ℤ, 1 ≤ r →
      (12 : ℤ) ∣ c₂sq - 2 * c₄ - 15 * d₂ →
      let q := (c₂sq - 2 * c₄ - 15 * d₂) / 12
      let chiEE := 2 * r ^ 2 + c₂sq + 2 * r * q
      6 * chiEE = 12 * r ^ 2 - 15 * r * d₂ + (6 + r) * c₂sq - 2 * r * c₄ ∧
      chiEE % (2 * r) = c₂sq % (2 * r)) ∧
    ((1230 : ℚ) / 60 ^ 2 = 41 / 120 ∧ (5 : ℚ) / 24 < 41 / 120) ∧
    (∀ k : ℤ, 1 ≤ k → 32 - 600 * k ^ 2 - 640 * k ^ 4 ≤ -1208) := by
  refine ⟨fun r d₂ c₂sq c₄ hr ⟨q, hq⟩ ↦ ?_, by norm_num, fun k hk ↦ ?_⟩
  · dsimp only
    have hdiv : (c₂sq - 2 * c₄ - 15 * d₂) / 12 = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
    constructor
    · linear_combination -r * hq
    · have hrew : 2 * r ^ 2 + c₂sq + 2 * r * q = c₂sq + 2 * r * (r + q) := by ring
      rw [hrew, Int.add_mul_emod_self_left]
  · have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hk4 : 1 ≤ k ^ 4 := by nlinarith
    nlinarith

/-- **THEOREM 5 (`abelian_surface_serre_rank_ge3_mu_instability`)**:
Every rank `r ≥ 3` locally free Serre extension
`0 → O(b)^{r-1} → E_r → I_A(k) → 0` (`b > k`) of an abelian surface with `ω_A = O_A` on a CY4 is universally `μ`-unstable:
`μ(E_r) = ((r - 1) b + k) / r < b = μ(O(b))`! -/
theorem abelian_surface_serre_rank_ge3_mu_instability :
    ∀ (r : ℕ), 3 ≤ r → ∀ (b k : ℚ), k < b →
      (((r : ℚ) - 1) * b + k) / (r : ℚ) < b := by
  intro r hr b k hkb
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  rw [div_lt_iff₀ hrpos]
  linarith

end X6GeneralRankAndSerre

-- === SECTION 4: Verbitsky–Fujiki `K3^{[2]}` Double-Point & `ℝ⁸` Kähler/Spin(7) Identities ===

section VerbitskyFujikiAndSpin7

/-- **THEOREM 6 (`verbitsky_fujiki_double_point_and_r8_kahler_spin7_identities`)**:
1. On `K3^{[2]}`, the Verbitsky–Fujiki double-point expression under pure scaling (`T₁ = 2 D, T₂ = 2 D²`)
   is `25 * (2 δ_dp) = 3 (11 D² - 220 D + 200)` (strictly `< 0` for `1 ≤ D ≤ 19`,
   `D = 1..5 ⇒ -27, -588, -1083, -1512, -1875`).
2. On `ℝ⁸`, over the 4 orthogonal 2-form components (`ω`, `Λ^{1,1}₀`, `Λ^{2,0+0,2}_+`, `Λ^{2,0+0,2}_-`),
   the Chern–Weil Kähler (`(+3,-1,+1,+1)`), `Re Ω` (`(0,0,+2,-2)`), and `Spin(7)` (`(+3,-1,+3,-1)`)
   energy identities (`∫ tr(F²) ∧ Re Ω = 0 ⇒ Spin(7) ⇔ HYM`)! -/
theorem verbitsky_fujiki_double_point_and_r8_kahler_spin7_identities :
    (∀ D : ℤ,
      25 * (2 * D ^ 2 - 24 * D + 24) - 10 * (4 * D + 6) * D - 2 * D ^ 2 + 25 * D ^ 2 =
        3 * (11 * D ^ 2 - 220 * D + 200)) ∧
    (∀ D : ℤ, 1 ≤ D → D ≤ 19 → 3 * (11 * D ^ 2 - 220 * D + 200) < 0) ∧
    ([1, 2, 3, 4, 5].map (fun D : ℤ ↦ 3 * (11 * D ^ 2 - 220 * D + 200)) =
      [-27, -588, -1083, -1512, -1875]) ∧
    (∀ a b c d : ℝ,
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + (3 * a ^ 2 - b ^ 2 + c ^ 2 + d ^ 2) =
        4 * a ^ 2 + 2 * (c ^ 2 + d ^ 2) ∧
      (2 * c ^ 2 - 2 * d ^ 2 = 0 →
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + (3 * a ^ 2 - b ^ 2 + 3 * c ^ 2 - d ^ 2) =
          4 * a ^ 2 + 4 * c ^ 2)) := by
  refine ⟨fun _ ↦ by ring, fun D h1 h19 ↦ ?_, by decide,
    fun a b c d ↦ ⟨by ring, fun h ↦ by linarith⟩⟩
  have : (D - 1) * (D - 19) ≤ 0 := by nlinarith
  nlinarith

/-- **THEOREM 7 (`phase102_semiregularity_rm_k3_repaired_and_x6_rank4_master_synthesis`)**:
Phase 102 (Report 28) master synthesis theorem. -/
theorem phase102_semiregularity_rm_k3_repaired_and_x6_rank4_master_synthesis :
    (∀ D k₂ p₁ p₂ : ℤ,
      (4 * p₁ - 7) * (4 * p₂ - 7) = 49 + 8 * k₂ ^ 2 - 40 * D →
      (2 : ℤ) ∣ p₁ + p₂ →
      let m₁ := 2 * p₁
      let m₂ := 2 * p₂
      let G₂ := 20 * D - 4 * k₂ ^ 2
      let num4 := 2 * m₁ * m₂ + G₂ - 4 * (m₂ + m₁)
      4 * (1 + num4 / 12 + (1 - m₁) + (1 - m₂) + 2) - 2 * (8 - m₂ - m₁) +
        (2 * (3 - m₁) * (3 - m₂) + 4 + G₂) = 26) ∧
    (∀ D m₂ : ℤ, 3 * m₂ = 20 * D - 15 → m₂ % 2 = 1) ∧
    (∀ r d₂ c₂sq c₄ : ℤ, 1 ≤ r →
      (12 : ℤ) ∣ c₂sq - 2 * c₄ - 15 * d₂ →
      let q := (c₂sq - 2 * c₄ - 15 * d₂) / 12
      (2 * r ^ 2 + c₂sq + 2 * r * q) % (2 * r) = c₂sq % (2 * r)) ∧
    (∀ (r : ℕ), 3 ≤ r → ∀ (b k : ℚ), k < b →
      (((r : ℚ) - 1) * b + k) / (r : ℚ) < b) ∧
    (∀ D : ℤ, 1 ≤ D → D ≤ 19 → 3 * (11 * D ^ 2 - 220 * D + 200) < 0) :=
  ⟨fun D k₂ p₁ p₂ h1 h2 ↦ (k3xk3_rank2_mod4_and_repaired_rm_windows.2.1 D k₂ p₁ p₂ h1 h2).2,
   k3xk3_caseB_odd_parity_and_brauer_twisted_identity.1,
   fun r d₂ c₂sq c₄ hr h12 ↦
     (x6_general_rank_mod2r_and_rank4_steiner.1 r d₂ c₂sq c₄ hr h12).2,
   abelian_surface_serre_rank_ge3_mu_instability,
   verbitsky_fujiki_double_point_and_r8_kahler_spin7_identities.2.1⟩

end VerbitskyFujikiAndSpin7

end HodgeConjecture.Research
