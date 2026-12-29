/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ConiveauReductionEquiv
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

/-!
# Phase 26A-1: Connectedness of Irreducible Smooth Projective Varieties & Unconditional `p = 0`

This module eliminates the `[ConnectedSpace (ComplexPoints toSpecC)]` hypothesis from
`satisfiesClayHodgeConjectureAt_zero_of_connected`, proving:

1. **`irreducible_smoothProjective_connectedSpace`**:
   For **EVERY** irreducible smooth complex projective variety `X / Spec ℂ` of ANY dimension `d`,
   its complex analytic space `ComplexPoints toSpecC` is connected (`ConnectedSpace`), proved
   directly via Noether normalization, the primitive element theorem, Zariski-open density in
   `X(ℂ)`, holomorphic root branches on the finite étale locus, Cauchy root bounds, and the
   multivariate polynomial-growth removable-singularity Liouville theorem (zero GAGA, zero
   Hartogs).
2. **`satisfiesClayHodgeConjectureAt_zero_unconditional`**:
   For **EVERY** smooth complex projective variety `X / Spec ℂ` of ANY dimension `d` (including
   disconnected or empty varieties!), `SatisfiesClayHodgeConjectureAt d toSpecC 0` holds
   unconditionally.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function TopologicalSpace
open scoped Manifold ContDiff BigOperators Matrix TensorProduct IntermediateField

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Connectedness of `ℂ^s \ V(g)` and Multivariate Liouville's Theorem ===

section ConnectedComplAndLiouville

/-- The complement of any finite subset `F ⊆ ℂ` is connected in `ℂ` (connected via a 2-segment
broken line avoiding the finitely many bad slopes). -/
lemma isConnected_compl_finite_complex {F : Set ℂ} (hF : F.Finite) : IsConnected Fᶜ := by
  refine ⟨let ⟨x, _, hx⟩ := (Set.infinite_univ.sdiff hF).nonempty; ⟨x, hx⟩, ?_⟩
  intro U V hU hV hsub ⟨x, hxF, hxU⟩ ⟨y, hyF, hyV⟩
  by_cases hxy : x = y
  · exact ⟨x, hxF, hxU, hxy ▸ hyV⟩
  · have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    let c : ℝ → ℂ := fun r ↦ (x + y) / 2 + (r : ℂ) * ((y - x) * Complex.I)
    let bad₁ : Set ℝ :=
      (fun w : ℂ ↦ ((w - x) / (y - x)).im / (2 * ((w - x) / (y - x)).re)) '' F
    let bad₂ : Set ℝ :=
      (fun w : ℂ ↦ ((w - y) / (y - x)).im / (-2 * ((w - y) / (y - x)).re)) '' F
    have hbad_fin : (bad₁ ∪ bad₂).Finite := (hF.image _).union (hF.image _)
    obtain ⟨r, _, hr_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hseg₁ : segment ℝ x (c r) ⊆ Fᶜ := by
      intro w hw hwF
      obtain ⟨a, b, _, _, hab, hcomb⟩ := hw
      have hwx : w - x = (b : ℂ) * (c r - x) := by
        have h1 : (a : ℂ) * x + (b : ℂ) * c r = w := by
          simpa [Complex.real_smul] using hcomb
        have ha : (a : ℂ) = 1 - (b : ℂ) := by
          have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination this
        rw [ha] at h1
        linear_combination -h1
      have hcx : c r - x = (y - x) * (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      have hdiv : (w - x) / (y - x) = ((b / 2 : ℝ) : ℂ) + ((b * r : ℝ) : ℂ) * Complex.I := by
        rw [hwx, hcx, mul_left_comm, mul_div_cancel_left₀ _ hyx]
        push_cast; ring
      have hb0 : b ≠ 0 := by
        intro hb
        rw [hb, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hwx
        exact hxF (hwx ▸ hwF)
      have hre : ((w - x) / (y - x)).re = b / 2 := by
        rw [hdiv]; simp [Complex.add_re, Complex.mul_re]
      have him : ((w - x) / (y - x)).im = b * r := by
        rw [hdiv]; simp [Complex.add_im, Complex.mul_im]
      have hr_eq : ((w - x) / (y - x)).im / (2 * ((w - x) / (y - x)).re) = r := by
        rw [hre, him]
        have h2 : 2 * (b / 2) = b := by ring
        rw [h2, mul_div_cancel_left₀ r hb0]
      exact hr_not (Or.inl ⟨w, hwF, hr_eq⟩)
    have hseg₂ : segment ℝ (c r) y ⊆ Fᶜ := by
      intro w hw hwF
      obtain ⟨a, b, _, _, hab, hcomb⟩ := hw
      have hwy : w - y = (a : ℂ) * (c r - y) := by
        have h1 : (a : ℂ) * c r + (b : ℂ) * y = w := by
          simpa [Complex.real_smul] using hcomb
        have hb : (b : ℂ) = 1 - (a : ℂ) := by
          have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination this
        rw [hb] at h1
        linear_combination -h1
      have hcy : c r - y = (y - x) * (((-(1 / 2) : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      have hdiv : (w - y) / (y - x) = ((-(a / 2) : ℝ) : ℂ) + ((a * r : ℝ) : ℂ) * Complex.I := by
        rw [hwy, hcy, mul_left_comm, mul_div_cancel_left₀ _ hyx]
        push_cast; ring
      have ha0 : a ≠ 0 := by
        intro ha
        rw [ha, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hwy
        exact hyF (hwy ▸ hwF)
      have hre : ((w - y) / (y - x)).re = -(a / 2) := by
        rw [hdiv]; simp [Complex.add_re, Complex.mul_re]
      have him : ((w - y) / (y - x)).im = a * r := by
        rw [hdiv]; simp [Complex.add_im, Complex.mul_im]
      have hr_eq : ((w - y) / (y - x)).im / (-2 * ((w - y) / (y - x)).re) = r := by
        rw [hre, him]
        have h2 : -2 * -(a / 2) = a := by ring
        rw [h2, mul_div_cancel_left₀ r ha0]
      exact hr_not (Or.inr ⟨w, hwF, hr_eq⟩)
    let S : Set ℂ := segment ℝ x (c r) ∪ segment ℝ (c r) y
    have hS_conn : IsPreconnected S :=
      (convex_segment x (c r)).isPreconnected.union (c r)
        (right_mem_segment ℝ x (c r)) (left_mem_segment ℝ (c r) y)
        (convex_segment (c r) y).isPreconnected
    have hS_sub : S ⊆ Fᶜ := Set.union_subset hseg₁ hseg₂
    obtain ⟨z, hzS, hzUV⟩ := hS_conn U V hU hV (hS_sub.trans hsub)
      ⟨x, Or.inl (left_mem_segment ℝ x (c r)), hxU⟩
      ⟨y, Or.inr (right_mem_segment ℝ (c r) y), hyV⟩
    exact ⟨z, hS_sub hzS, hzUV⟩

/-- Restricting any multivariate polynomial `g ∈ ℂ[X₀,...,X_{s-1}]` to a complex affine line
`t ↦ (1 - t) • a + t • b` produces a univariate complex polynomial. -/
lemma mvPolynomial_eval_line {s : ℕ} (g : MvPolynomial (Fin s) ℂ) (a b : Fin s → ℂ) :
    ∃ p : Polynomial ℂ, ∀ t : ℂ,
      MvPolynomial.eval ((1 - t) • a + t • b) g = p.eval t := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C c, fun t ↦ by simp⟩
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨p₁, hp₁⟩ := h₁
    obtain ⟨p₂, hp₂⟩ := h₂
    exact ⟨p₁ + p₂, fun t ↦ by simp [hp₁ t, hp₂ t]⟩
  | mul_X g k hg =>
    obtain ⟨p, hp⟩ := hg
    refine ⟨p * (Polynomial.C (a k) + Polynomial.C (b k - a k) * Polynomial.X), fun t ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hp t, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Connectedness of `ℂ^s \ V(g)`**: for any nonzero polynomial `g ∈ MvPolynomial (Fin s) ℂ`,
the Zariski-open complement `{z : Fin s → ℂ | MvPolynomial.eval z g ≠ 0}` is connected! -/
theorem isConnected_mvPolynomial_ne_zero {s : ℕ} {g : MvPolynomial (Fin s) ℂ} (hg : g ≠ 0) :
    IsConnected {z : Fin s → ℂ | MvPolynomial.eval z g ≠ 0} := by
  let W : Set (Fin s → ℂ) := {z : Fin s → ℂ | MvPolynomial.eval z g ≠ 0}
  have hne : W.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hg
    apply MvPolynomial.funext
    intro z
    by_contra hnz
    exact Set.notMem_empty z (h ▸ (show z ∈ W from hnz))
  refine ⟨hne, fun U V hU hV hsub ⟨a, haW, haU⟩ ⟨b, hbW, hbV⟩ ↦ ?_⟩
  let L : ℂ → (Fin s → ℂ) := fun t ↦ (1 - t) • a + t • b
  have hL_cont : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨p, hp⟩ := mvPolynomial_eval_line g a b
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 := hp 0
    simp only [sub_zero, one_smul, zero_smul, add_zero, h0, Polynomial.eval_zero] at h1
    exact haW h1
  let F : Set ℂ := {t : ℂ | p.eval t = 0}
  have hF_fin : F.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact ht
  have hmaps : L '' Fᶜ ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    change MvPolynomial.eval (L t) g ≠ 0
    rw [hp t]
    exact ht
  have himg_conn : IsPreconnected (L '' Fᶜ) :=
    (isConnected_compl_finite_complex hF_fin).isPreconnected.image L hL_cont.continuousOn
  have ha_img : a ∈ L '' Fᶜ := ⟨0, fun h0 ↦ haW (by
    have h1 := hp 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h1
    exact h1.trans h0), by simp [L]⟩
  have hb_img : b ∈ L '' Fᶜ := ⟨1, fun h0 ↦ hbW (by
    have h1 := hp 1
    simp only [sub_self, zero_smul, one_smul, zero_add] at h1
    exact h1.trans h0), by simp [L]⟩
  obtain ⟨z, hz_img, hzUV⟩ := himg_conn U V hU hV (hmaps.trans hsub) ⟨a, ha_img, haU⟩
    ⟨b, hb_img, hbV⟩
  exact ⟨z, hmaps hz_img, hzUV⟩

/-- Every open ball in `ℂ^s` contains a point where any nonzero multivariate polynomial `g` does
not vanish (density of `{z | eval z g ≠ 0}`). -/
lemma mvPolynomial_exists_ne_zero_in_ball {s : ℕ} {g : MvPolynomial (Fin s) ℂ} (hg : g ≠ 0)
    (z₀ : Fin s → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball z₀ r, MvPolynomial.eval z g ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := (isConnected_mvPolynomial_ne_zero hg).nonempty
  obtain ⟨p, hp⟩ := mvPolynomial_eval_line g z₀ z₁
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 := hp 1
    simp only [sub_self, zero_smul, one_smul, zero_add, h0, Polynomial.eval_zero] at h1
    exact hz₁ h1
  let F : Set ℂ := {t : ℂ | p.eval t = 0}
  have hF_fin : F.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact ht
  let ρ : ℝ := r / (‖z₁ - z₀‖ + 1)
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hball_inf : (Metric.ball (0 : ℂ) ρ).Infinite := by
    refine Set.Infinite.mono (s := (fun n : ℕ ↦ ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)) '' Set.univ) ?_ ?_
    · rintro _ ⟨n, _, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hρ (by linarith)
    · refine Set.infinite_univ.image ?_
      intro m _ n _ hmn
      have h1 : ρ / (m + 2 : ℝ) = ρ / (n + 2 : ℝ) := Complex.ofReal_injective hmn
      have h2 : (m + 2 : ℝ) = (n + 2 : ℝ) := by
        have hm : (m + 2 : ℝ) ≠ 0 := by positivity
        have hn : (n + 2 : ℝ) ≠ 0 := by positivity
        have := (div_eq_div_iff hm hn).mp h1
        exact mul_left_cancel₀ hρ.ne' this.symm
      exact_mod_cast add_right_cancel h2
  obtain ⟨t, ht_ball, ht_notF⟩ := (hball_inf.sdiff hF_fin).nonempty
  refine ⟨(1 - t) • z₀ + t • z₁, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (1 - t) • z₀ + t • z₁ - z₀ = t • (z₁ - z₀) := by
      funext k; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
    rw [hsub, norm_smul]
    have ht_lt : ‖t‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
    calc ‖t‖ * ‖z₁ - z₀‖ ≤ ‖t‖ * (‖z₁ - z₀‖ + 1) := by
          gcongr; linarith
      _ < ρ * (‖z₁ - z₀‖ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  · rw [hp t]; exact ht_notF

/-- **1-Variable Removable-Singularity + Polynomial-Growth Liouville Lemma**:
If `φ : ℂ → ℂ` is holomorphic outside a finite set `S : Finset ℂ` and satisfies
`‖φ t‖ ≤ C * (1 + ‖t‖) ^ D` on `(S : Set ℂ)ᶜ`, then `φ` agrees on `(S : Set ℂ)ᶜ` with a univariate
polynomial `p : Polynomial ℂ` of degree `≤ D` obeying the same global norm bound everywhere on `ℂ`.
-/
lemma exists_polynomial_of_differentiableOn_compl_finset_polyGrowth
    (S : Finset ℂ) (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (S : Set ℂ)ᶜ)
    (C : ℝ) (D : ℕ) (hC : 0 ≤ C)
    (hbd : ∀ t ∉ (S : Set ℂ), ‖φ t‖ ≤ C * (1 + ‖t‖) ^ D) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      (∀ t ∉ (S : Set ℂ), φ t = p.eval t) ∧
      (∀ t : ℂ, ‖p.eval t‖ ≤ C * (1 + ‖t‖) ^ D) := by
  have hext : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      (∀ t ∉ (S : Set ℂ), Φ t = φ t) ∧
      (∀ t : ℂ, ‖Φ t‖ ≤ C * (1 + ‖t‖) ^ D) := by
    induction S using Finset.induction_on generalizing φ with
    | empty =>
      refine ⟨φ, fun z ↦ (hφ.differentiableAt (by simp)), fun _ _ ↦ rfl, fun t ↦ hbd t (by simp)⟩
    | @insert c s hcs ih =>
      let U : Set ℂ := Metric.ball c 1 ∩ (s : Set ℂ)ᶜ
      have hU_open : IsOpen U := Metric.isOpen_ball.inter s.finite_toSet.isClosed.isOpen_compl
      have hcU : c ∈ U := ⟨Metric.mem_ball_self zero_lt_one, by simpa using hcs⟩
      have hU_sdiff : U \ {c} ⊆ ((insert c s : Finset ℂ) : Set ℂ)ᶜ := by
        intro z ⟨hzU, hzc⟩ hzmem
        rw [Finset.coe_insert, Set.mem_insert_iff] at hzmem
        rcases hzmem with rfl | hzs
        · exact hzc rfl
        · exact hzU.2 hzs
      have hbdd : BddAbove (norm ∘ φ '' (U \ {c})) := by
        refine ⟨C * (1 + (‖c‖ + 1)) ^ D, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hz_norm : ‖z‖ ≤ ‖c‖ + 1 := by
          have h1 : ‖z - c‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1.1
          calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
            _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
            _ ≤ 1 + ‖c‖ := by linarith
            _ = ‖c‖ + 1 := add_comm _ _
        exact (hbd z (hU_sdiff hz)).trans (by gcongr)
      let φ' : ℂ → ℂ := Function.update φ c (limUnder (𝓝[≠] c) φ)
      have hφ'_U : DifferentiableOn ℂ φ' U :=
        Complex.differentiableOn_update_limUnder_of_bddAbove (hU_open.mem_nhds hcU)
          (hφ.mono hU_sdiff) hbdd
      have hφ'_diff : DifferentiableOn ℂ φ' (s : Set ℂ)ᶜ := by
        intro z hz
        by_cases hzc : z = c
        · subst hzc
          exact (hφ'_U.differentiableAt (hU_open.mem_nhds hcU)).differentiableWithinAt
        · have hz_ins : z ∈ ((insert c s : Finset ℂ) : Set ℂ)ᶜ := by
            intro hmem
            rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
            rcases hmem with rfl | hzs
            · exact hzc rfl
            · exact hz hzs
          have hopen_ins : IsOpen ((insert c s : Finset ℂ) : Set ℂ)ᶜ :=
            (insert c s).finite_toSet.isClosed.isOpen_compl
          have hev : φ' =ᶠ[𝓝 z] φ := by
            filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
            exact Function.update_of_ne hw _ _
          exact ((hφ.differentiableAt (hopen_ins.mem_nhds hz_ins)).congr_of_eventuallyEq
            hev).differentiableWithinAt
      have hφ'_bd : ∀ t ∉ (s : Set ℂ), ‖φ' t‖ ≤ C * (1 + ‖t‖) ^ D := by
        intro t ht
        by_cases htc : t = c
        · subst htc
          have hcont_φ' : ContinuousAt (fun z ↦ ‖φ' z‖) t :=
            (hφ'_U.differentiableAt (hU_open.mem_nhds hcU)).continuousAt.norm
          have hcont_rhs : ContinuousAt (fun z : ℂ ↦ C * (1 + ‖z‖) ^ D) t :=
            (continuous_const.mul ((continuous_const.add continuous_norm).pow D)).continuousAt
          have hle_ev : ∀ᶠ z in 𝓝[≠] t, ‖φ' z‖ ≤ C * (1 + ‖z‖) ^ D := by
            filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hcU),
              self_mem_nhdsWithin] with z hzU hzt
            have hzeq : φ' z = φ z := Function.update_of_ne hzt _ _
            rw [hzeq]
            exact hbd z (hU_sdiff ⟨hzU, hzt⟩)
          exact le_of_tendsto_of_tendsto (hcont_φ'.tendsto.mono_left nhdsWithin_le_nhds)
            (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
        · dsimp only [φ']
          rw [Function.update_of_ne htc]
          refine hbd t fun hmem ↦ ?_
          rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
          rcases hmem with rfl | hts
          · exact htc rfl
          · exact ht hts
      obtain ⟨Φ, hΦ_diff, hΦ_eq, hΦ_bd⟩ := ih φ' hφ'_diff hφ'_bd
      refine ⟨Φ, hΦ_diff, fun t ht ↦ ?_, hΦ_bd⟩
      have hts : t ∉ (s : Set ℂ) := fun h ↦ ht (by simp [h])
      have htc : t ≠ c := fun h ↦ ht (by simp [h])
      rw [hΦ_eq t hts]
      dsimp only [φ']
      rw [Function.update_of_ne htc]
  obtain ⟨Φ, hΦ_diff, hΦ_eq, hΦ_bd⟩ := hext
  have hbigO : Φ =O[Bornology.cobounded ℂ] (· ^ D) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C * 2 ^ D, ?_⟩
    have hmem : (Metric.ball (0 : ℂ) 1)ᶜ ∈ Bornology.cobounded ℂ :=
      Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)
    filter_upwards [hmem] with z hz
    have hz1 : 1 ≤ ‖z‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
    have h1 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    calc ‖Φ z‖ ≤ C * (1 + ‖z‖) ^ D := hΦ_bd z
      _ ≤ C * (2 * ‖z‖) ^ D := by gcongr
      _ = C * 2 ^ D * ‖z ^ D‖ := by rw [mul_pow, norm_pow]; ring
  obtain ⟨p, hp_deg, hp_eq⟩ := hΦ_diff.exists_eq_polynomial_eval_of_isBigO_pow hbigO
  refine ⟨p, hp_deg, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [← hΦ_eq t ht, hp_eq]
  · rw [← congrFun hp_eq t]; exact hΦ_bd t

/-- Evaluation of any multivariate complex polynomial `p : MvPolynomial (Fin s) ℂ` is continuous. -/
private lemma continuous_mvPolynomial_eval {s : ℕ} (p : MvPolynomial (Fin s) ℂ) :
    Continuous (fun z : Fin s → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add q r hq hr =>
    have : (fun z ↦ MvPolynomial.eval z (q + r)) =
        fun z ↦ MvPolynomial.eval z q + MvPolynomial.eval z r := funext fun _ ↦ map_add _ _ _
    rw [this]; exact hq.add hr
  | mul_X q k hq =>
    have : (fun z ↦ MvPolynomial.eval z (q * MvPolynomial.X k)) =
        fun z ↦ MvPolynomial.eval z q * z k := funext fun _ ↦ by simp
    rw [this]; exact hq.mul (continuous_apply k)

/-- **Multivariate Polynomial-Growth Removable-Singularity Liouville Theorem**:
If `g ∈ MvPolynomial (Fin s) ℂ` is nonzero and `f : (Fin s → ℂ) → ℂ` is holomorphic on
`W = {z | eval z g ≠ 0}` with global polynomial growth `‖f z‖ ≤ C * (1 + ‖z‖) ^ D` on `W`,
then `f` agrees on ALL of `W` with a multivariate polynomial `P ∈ MvPolynomial (Fin s) ℂ`! -/
theorem exists_mvPolynomial_of_differentiableOn_polyGrowth :
    ∀ (s : ℕ) (g : MvPolynomial (Fin s) ℂ), g ≠ 0 →
      ∀ (f : (Fin s → ℂ) → ℂ),
        DifferentiableOn ℂ f {z : Fin s → ℂ | MvPolynomial.eval z g ≠ 0} →
        ∀ (C : ℝ) (D : ℕ), 0 ≤ C →
          (∀ z : Fin s → ℂ, MvPolynomial.eval z g ≠ 0 → ‖f z‖ ≤ C * (1 + ‖z‖) ^ D) →
          ∃ P : MvPolynomial (Fin s) ℂ,
            ∀ z : Fin s → ℂ, MvPolynomial.eval z g ≠ 0 → f z = MvPolynomial.eval z P := by
  intro s
  induction s with
  | zero =>
    intro g _ f _ _ _ _ _
    refine ⟨MvPolynomial.C (f Fin.elim0), fun z _ ↦ ?_⟩
    rw [MvPolynomial.eval_C]
    exact congrArg f (Subsingleton.elim z Fin.elim0)
  | succ s ih =>
    intro g hg f hf C D hC hbd
    let W : Set (Fin (s + 1) → ℂ) := {z | MvPolynomial.eval z g ≠ 0}
    let gp : Polynomial (MvPolynomial (Fin s) ℂ) := MvPolynomial.finSuccEquiv ℂ s g
    have hgp_ne : gp ≠ 0 := by
      intro h0
      exact hg ((MvPolynomial.finSuccEquiv ℂ s).injective (h0.trans (map_zero _).symm))
    let h : MvPolynomial (Fin s) ℂ := gp.leadingCoeff
    have hh_ne : h ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgp_ne
    let W' : Set (Fin s → ℂ) := {w | MvPolynomial.eval w h ≠ 0}
    have hW'_open : IsOpen W' := isOpen_ne.preimage (continuous_mvPolynomial_eval h)
    have heval_cons : ∀ (t : ℂ) (w : Fin s → ℂ),
        (gp.map (MvPolynomial.eval w)).eval t = MvPolynomial.eval (Fin.cons t w) g := by
      intro t w
      rw [MvPolynomial.eval_eq_eval_mv_eval']
    have hnorm_cons : ∀ (t : ℂ) (w : Fin s → ℂ),
        1 + ‖(Fin.cons t w : Fin (s + 1) → ℂ)‖ ≤ (1 + ‖w‖) * (1 + ‖t‖) := by
      intro t w
      have hle : ‖(Fin.cons t w : Fin (s + 1) → ℂ)‖ ≤ ‖t‖ + ‖w‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
          Fin.cases (by rw [Fin.cons_zero]; linarith [norm_nonneg w])
            (fun j ↦ by
              rw [Fin.cons_succ]
              exact (norm_le_pi_norm w j).trans (by linarith [norm_nonneg t])) i
      nlinarith [norm_nonneg t, norm_nonneg w]
    -- Step 1: For every `w ∈ W'`, slice `t ↦ f (Fin.cons t w)` is a polynomial `p_w` of deg `≤ D`.
    have hslice : ∀ w : Fin s → ℂ, w ∈ W' →
        ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
          (∀ t : ℂ, MvPolynomial.eval (Fin.cons t w) g ≠ 0 → f (Fin.cons t w) = p.eval t) ∧
          (∀ t : ℂ, ‖p.eval t‖ ≤ (C * (1 + ‖w‖) ^ D) * (1 + ‖t‖) ^ D) := by
      intro w hw
      let qw : Polynomial ℂ := gp.map (MvPolynomial.eval w)
      have hqw_ne : qw ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : Polynomial ℂ ↦ r.coeff gp.natDegree) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
        exact hw hc
      let Sw : Finset ℂ := qw.roots.toFinset
      have hSw_iff : ∀ t : ℂ, t ∉ (Sw : Set ℂ) ↔ MvPolynomial.eval (Fin.cons t w) g ≠ 0 := by
        intro t
        simp only [Sw, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqw_ne,
          Polynomial.IsRoot.def, qw, heval_cons t w]
      have hcons_diff : Differentiable ℂ (fun t : ℂ ↦ (Fin.cons t w : Fin (s + 1) → ℂ)) :=
        differentiable_pi.mpr fun i ↦ Fin.cases differentiable_id (fun _ ↦ differentiable_const _) i
      have hφ_diff : DifferentiableOn ℂ (fun t ↦ f (Fin.cons t w)) (Sw : Set ℂ)ᶜ :=
        hf.comp hcons_diff.differentiableOn fun t ht ↦ (hSw_iff t).mp ht
      have hφ_bd : ∀ t ∉ (Sw : Set ℂ),
          ‖f (Fin.cons t w)‖ ≤ (C * (1 + ‖w‖) ^ D) * (1 + ‖t‖) ^ D := by
        intro t ht
        have h1 := hbd (Fin.cons t w) ((hSw_iff t).mp ht)
        have h2 := hnorm_cons t w
        calc ‖f (Fin.cons t w)‖ ≤ C * (1 + ‖(Fin.cons t w : Fin (s + 1) → ℂ)‖) ^ D := h1
          _ ≤ C * ((1 + ‖w‖) * (1 + ‖t‖)) ^ D := by gcongr
          _ = (C * (1 + ‖w‖) ^ D) * (1 + ‖t‖) ^ D := by rw [mul_pow]; ring
      obtain ⟨p, hp_deg, hp_eq, hp_bd⟩ :=
        exists_polynomial_of_differentiableOn_compl_finset_polyGrowth Sw (fun t ↦ f (Fin.cons t w))
          hφ_diff (C * (1 + ‖w‖) ^ D) D (by positivity) hφ_bd
      exact ⟨p, hp_deg, fun t ht ↦ hp_eq t ((hSw_iff t).mpr ht), hp_bd⟩
    let pw : (w : Fin s → ℂ) → w ∈ W' → Polynomial ℂ := fun w hw ↦ (hslice w hw).choose
    have hpw_deg : ∀ (w : Fin s → ℂ) (hw : w ∈ W'), (pw w hw).natDegree ≤ D :=
      fun w hw ↦ (hslice w hw).choose_spec.1
    have hpw_eq : ∀ (w : Fin s → ℂ) (hw : w ∈ W') (t : ℂ),
        MvPolynomial.eval (Fin.cons t w) g ≠ 0 → f (Fin.cons t w) = (pw w hw).eval t :=
      fun w hw ↦ (hslice w hw).choose_spec.2.1
    have hpw_bd : ∀ (w : Fin s → ℂ) (hw : w ∈ W') (t : ℂ),
        ‖(pw w hw).eval t‖ ≤ (C * (1 + ‖w‖) ^ D) * (1 + ‖t‖) ^ D :=
      fun w hw ↦ (hslice w hw).choose_spec.2.2
    let coeffFun : Fin (D + 1) → (Fin s → ℂ) → ℂ := fun k w ↦
      if hw : w ∈ W' then (pw w hw).coeff k.val else 0
    have hpw_sum : ∀ (w : Fin s → ℂ) (hw : w ∈ W') (t : ℂ),
        (pw w hw).eval t = ∑ k : Fin (D + 1), coeffFun k w * t ^ k.val := by
      intro w hw t
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hpw_deg w hw))]
      symm
      calc ∑ k : Fin (D + 1), coeffFun k w * t ^ k.val
          = ∑ k : Fin (D + 1), (pw w hw).coeff k.val * t ^ k.val :=
              Finset.sum_congr rfl fun k _ ↦ by simp [coeffFun, hw]
        _ = ∑ i ∈ Finset.range (D + 1), (pw w hw).coeff i * t ^ i :=
              Fin.sum_univ_eq_sum_range (fun i ↦ (pw w hw).coeff i * t ^ i) (D + 1)
    -- Step 2: Each `coeffFun k` is holomorphic on `W'` via local Vandermonde inversion!
    have hcoeff_diff : ∀ k : Fin (D + 1), DifferentiableOn ℂ (coeffFun k) W' := by
      intro k w₀ hw₀
      let qw₀ : Polynomial ℂ := gp.map (MvPolynomial.eval w₀)
      have hqw₀_ne : qw₀ ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : Polynomial ℂ ↦ r.coeff gp.natDegree) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
        exact hw₀ hc
      -- Bound `M₀` strictly exceeding all roots of `qw₀`:
      let M₀ : ℝ := 1 + ∑ z ∈ qw₀.roots.toFinset, ‖z‖
      let τ : Fin (D + 1) → ℂ := fun j ↦ ((M₀ + (j.val : ℝ) : ℝ) : ℂ)
      have hτ_inj : Function.Injective τ := fun i j hij ↦ by
        have h1 : M₀ + (i.val : ℝ) = M₀ + (j.val : ℝ) := Complex.ofReal_injective hij
        have h2 : (i.val : ℝ) = (j.val : ℝ) := add_left_cancel h1
        exact Fin.ext (by exact_mod_cast h2)
      have hτ_ne : ∀ j : Fin (D + 1), MvPolynomial.eval (Fin.cons (τ j) w₀) g ≠ 0 := by
        intro j h0
        have hmem : τ j ∈ qw₀.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hqw₀_ne, Polynomial.IsRoot.def]
          simpa [qw₀, heval_cons (τ j) w₀] using h0
        have hle : ‖τ j‖ ≤ ∑ z ∈ qw₀.roots.toFinset, ‖z‖ :=
          Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hmem
        have hnorm_τ : ‖τ j‖ = M₀ + (j.val : ℝ) := by
          dsimp only [τ]
          rw [Complex.norm_real, Real.norm_of_nonneg (by
            have : 0 ≤ ∑ z ∈ qw₀.roots.toFinset, ‖z‖ := Finset.sum_nonneg fun z _ ↦ norm_nonneg z
            dsimp only [M₀]; positivity)]
        have : M₀ + (j.val : ℝ) ≤ ∑ z ∈ qw₀.roots.toFinset, ‖z‖ := hnorm_τ ▸ hle
        dsimp only [M₀] at this
        have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      let V : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ := Matrix.vandermonde τ
      have hV_det : IsUnit V.det :=
        isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hτ_inj)
      let U : Set (Fin s → ℂ) :=
        W' ∩ ⋂ j : Fin (D + 1), {w | MvPolynomial.eval (Fin.cons (τ j) w) g ≠ 0}
      have hg_cont : Continuous (fun z : Fin (s + 1) → ℂ ↦ MvPolynomial.eval z g) :=
        continuous_mvPolynomial_eval g
      have hcons_cont : ∀ t : ℂ,
          Continuous (fun w : Fin s → ℂ ↦ (Fin.cons t w : Fin (s + 1) → ℂ)) :=
        fun t ↦ continuous_pi fun i ↦ Fin.cases continuous_const continuous_apply i
      have hU_open : IsOpen U :=
        hW'_open.inter (isOpen_iInter_of_finite fun j ↦
          isOpen_ne.preimage (hg_cont.comp (hcons_cont (τ j))))
      have hw₀U : w₀ ∈ U := ⟨hw₀, Set.mem_iInter.mpr hτ_ne⟩
      have hev_eq : coeffFun k =ᶠ[𝓝 w₀]
          fun w ↦ ∑ j : Fin (D + 1), V⁻¹ k j * f (Fin.cons (τ j) w) := by
        filter_upwards [hU_open.mem_nhds hw₀U] with w hw
        have hmul : V.mulVec (fun r : Fin (D + 1) ↦ coeffFun r w) =
            fun j : Fin (D + 1) ↦ f (Fin.cons (τ j) w) := by
          funext j
          rw [Matrix.mulVec, dotProduct, hpw_eq w hw.1 (τ j) (Set.mem_iInter.mp hw.2 j),
            hpw_sum w hw.1 (τ j)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [V, Matrix.vandermonde_apply]; ring
        have hinv := congrArg (V⁻¹.mulVec) hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mulVec] at hinv
        have hk_eq := congrFun hinv k
        simpa [Matrix.mulVec, dotProduct] using hk_eq
      have hrhs_diff : DifferentiableAt ℂ
          (fun w : Fin s → ℂ ↦ ∑ j : Fin (D + 1), V⁻¹ k j * f (Fin.cons (τ j) w)) w₀ := by
        refine DifferentiableAt.fun_sum fun j _ ↦ ?_
        refine (differentiableAt_const (V⁻¹ k j)).mul ?_
        have hcons_d : DifferentiableAt ℂ
            (fun w : Fin s → ℂ ↦ (Fin.cons (τ j) w : Fin (s + 1) → ℂ)) w₀ :=
          (differentiable_pi.mpr fun i ↦
            Fin.cases (differentiable_const _) (fun l ↦ differentiable_apply l) i) w₀
        have hW_open : IsOpen W := isOpen_ne.preimage hg_cont
        have hf_at : DifferentiableAt ℂ f (Fin.cons (τ j) w₀) :=
          hf.differentiableAt (hW_open.mem_nhds (hτ_ne j))
        exact hf_at.comp w₀ hcons_d
      exact (hrhs_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
    -- Step 3: Global polynomial growth bound on each `coeffFun k` via fixed Vandermonde at `0..D`!
    let τ₀ : Fin (D + 1) → ℂ := fun j ↦ (j.val : ℂ)
    have hτ₀_inj : Function.Injective τ₀ := fun i j hij ↦ by
      exact Fin.ext (Nat.cast_injective hij)
    let V₀ : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ := Matrix.vandermonde τ₀
    have hV₀_det : IsUnit V₀.det :=
      isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hτ₀_inj)
    have hcoeff_poly : ∀ k : Fin (D + 1), ∃ Pk : MvPolynomial (Fin s) ℂ,
        ∀ w : Fin s → ℂ, MvPolynomial.eval w h ≠ 0 → coeffFun k w = MvPolynomial.eval w Pk := by
      intro k
      let Ck : ℝ := ∑ j : Fin (D + 1), ‖V₀⁻¹ k j‖ * C * (1 + (j.val : ℝ)) ^ D
      have hCk : 0 ≤ Ck := Finset.sum_nonneg fun j _ ↦ by positivity
      refine ih h hh_ne (coeffFun k) (hcoeff_diff k) Ck D hCk fun w hw ↦ ?_
      have hmul : V₀.mulVec (fun r : Fin (D + 1) ↦ coeffFun r w) =
          fun j : Fin (D + 1) ↦ (pw w hw).eval (τ₀ j) := by
        funext j
        rw [Matrix.mulVec, dotProduct, hpw_sum w hw (τ₀ j)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [V₀, Matrix.vandermonde_apply]; ring
      have hinv := congrArg (V₀⁻¹.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV₀_det, Matrix.one_mulVec] at hinv
      have hk_eq : coeffFun k w = ∑ j : Fin (D + 1), V₀⁻¹ k j * (pw w hw).eval (τ₀ j) := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hinv k
      rw [hk_eq]
      calc ‖∑ j : Fin (D + 1), V₀⁻¹ k j * (pw w hw).eval (τ₀ j)‖
          ≤ ∑ j : Fin (D + 1), ‖V₀⁻¹ k j * (pw w hw).eval (τ₀ j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (D + 1), ‖V₀⁻¹ k j‖ * ((C * (1 + ‖w‖) ^ D) * (1 + ‖τ₀ j‖) ^ D) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hpw_bd w hw (τ₀ j)) (norm_nonneg _)
        _ = Ck * (1 + ‖w‖) ^ D := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnj : ‖τ₀ j‖ = (j.val : ℝ) := by simp [τ₀]
          rw [hnj]; ring
    choose Pk hPk using hcoeff_poly
    -- Step 4: Assemble `P ∈ MvPolynomial (Fin (s + 1)) ℂ` and extend from dense open to all `W`!
    let P : MvPolynomial (Fin (s + 1)) ℂ :=
      ∑ k : Fin (D + 1), MvPolynomial.rename Fin.succ (Pk k) * (MvPolynomial.X 0) ^ k.val
    refine ⟨P, fun z hz ↦ ?_⟩
    have hP_agree : ∀ z' : Fin (s + 1) → ℂ, MvPolynomial.eval z' g ≠ 0 →
        MvPolynomial.eval (Fin.tail z') h ≠ 0 → f z' = MvPolynomial.eval z' P := by
      intro z' hz' hw'
      have hcons_eq : Fin.cons (z' 0) (Fin.tail z') = z' := Fin.cons_self_tail z'
      rw [← hcons_eq, hpw_eq (Fin.tail z') hw' (z' 0) (hcons_eq.symm ▸ hz'),
        hpw_sum (Fin.tail z') hw' (z' 0)]
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_rename, map_pow, MvPolynomial.eval_X, hPk k (Fin.tail z') hw']
      rw [hcons_eq]; rfl
    have hP_cont : Continuous (fun z' : Fin (s + 1) → ℂ ↦ MvPolynomial.eval z' P) :=
      continuous_mvPolynomial_eval P
    have hg_cont : Continuous (fun z' : Fin (s + 1) → ℂ ↦ MvPolynomial.eval z' g) :=
      continuous_mvPolynomial_eval g
    have hW_open : IsOpen W := isOpen_ne.preimage hg_cont
    have hf_cont : ContinuousAt f z := (hf.differentiableAt (hW_open.mem_nhds hz)).continuousAt
    let h_up : MvPolynomial (Fin (s + 1)) ℂ := MvPolynomial.rename Fin.succ h
    have hh_up_ne : h_up ≠ 0 := by
      intro h0
      exact hh_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective s)
        (h0.trans (map_zero _).symm))
    have hgh_ne : g * h_up ≠ 0 := mul_ne_zero hg hh_up_ne
    by_contra hne
    have hdiff_cont : ContinuousAt (fun z' ↦ f z' - MvPolynomial.eval z' P) z :=
      hf_cont.sub hP_cont.continuousAt
    have hnhds : ∀ᶠ z' in 𝓝 z, f z' - MvPolynomial.eval z' P ≠ 0 ∧ z' ∈ W :=
      (hdiff_cont.eventually_ne (sub_ne_zero.mpr hne)).and (hW_open.mem_nhds hz)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    obtain ⟨z', hz'_ball, hz'_gh⟩ := mvPolynomial_exists_ne_zero_in_ball hgh_ne z hr
    have hz'_g : MvPolynomial.eval z' g ≠ 0 := fun h0 ↦ hz'_gh (by rw [map_mul, h0, zero_mul])
    have hz'_h : MvPolynomial.eval (Fin.tail z') h ≠ 0 := fun h0 ↦ hz'_gh (by
      rw [map_mul, MvPolynomial.eval_rename]
      have hcomp : z' ∘ Fin.succ = Fin.tail z' := rfl
      rw [hcomp, h0, mul_zero])
    exact (hball (Metric.mem_ball.mp hz'_ball)).1 (sub_eq_zero.mpr (hP_agree z' hz'_g hz'_h))

end ConnectedComplAndLiouville

-- === SECTION 2: Reducedness, Integral Domain Property and Density of Smooth Affine Rings ===

section SmoothDomainAndDensity

/-- Every standard-smooth `ULift ℂ`-algebra `S` is **reduced** (`IsReduced S`): its localization at
every maximal ideal is a domain by `smooth_stalk_isDomain` and Hilbert's Nullstellensatz. -/
lemma isReduced_of_isStandardSmooth {S : Type u} [CommRing S] [Algebra (ULift.{u} ℂ) S]
    {d : ℕ} [hsm : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) S] :
    _root_.IsReduced S := by
  classical
  obtain ⟨ι, σ, _, _, P, hdim⟩ := hsm.out
  have : Algebra.FiniteType (ULift.{u} ℂ) S := P.toPresentation.finiteType
  refine ⟨fun a ⟨n, hn⟩ ↦ ?_⟩
  let Ann : Ideal S :=
    { carrier := {x : S | x * a = 0}
      add_mem' := fun hx hy ↦ by change (_ + _) * a = 0; rw [add_mul, hx, hy, add_zero]
      zero_mem' := zero_mul a
      smul_mem' := fun c _ hx ↦ by
        change (c * _) * a = 0; rw [mul_assoc, hx, mul_zero] }
  have hAnn_top : Ann = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal Ann hne
    have : 𝔪.IsMaximal := h𝔪_max
    obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal 𝔪
    have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
    have hdom : IsDomain (Localization.AtPrime (RingHom.ker φ.toRingHom)) :=
      smooth_stalk_isDomain P hdim φ
    have ha0 : algebraMap S (Localization.AtPrime (RingHom.ker φ.toRingHom)) a = 0 := by
      have hpow : (algebraMap S (Localization.AtPrime (RingHom.ker φ.toRingHom)) a) ^ n = 0 := by
        rw [← map_pow, hn, map_zero]
      exact isNilpotent_iff_eq_zero.mp ⟨n, hpow⟩
    rw [IsLocalization.map_eq_zero_iff (RingHom.ker φ.toRingHom).primeCompl] at ha0
    obtain ⟨⟨t, ht⟩, hta⟩ := ha0
    have ht_Ann : t ∈ Ann := hta
    exact ht (hφ.symm ▸ hle ht_Ann)
  have h1 : (1 : S) ∈ Ann := hAnn_top ▸ trivial
  simpa [Ann] using h1

/-- On an irreducible smooth projective scheme `X / Spec ℂ`, the coordinate ring `Γ(X, D.U₀)` of
any `SmoothProjectiveAffineDatum` is an **integral domain** (`IsDomain`)! -/
lemma isDomain_of_smooth_irreducible {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IrreducibleSpace X] {e : ProjectiveEmbedding toSpecC} {x₀ : ComplexPoints toSpecC}
    (D : SmoothProjectiveAffineDatum d e x₀) :
    IsDomain Γ(X, D.U₀) := by
  let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  have hsm : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, D.U₀) :=
    ⟨⟨D.ι, D.σ, inferInstance, inferInstance, D.pres, D.hdim⟩⟩
  have hred : _root_.IsReduced Γ(X, D.U₀) := isReduced_of_isStandardSmooth (d := d)
  have hU₀_ne : Nonempty D.U₀ := ⟨⟨x₀.toSchemePoint, D.hxU₀⟩⟩
  have hU₀_irr : IrreducibleSpace D.U₀ := by
    have hpre : IsPreirreducible (D.U₀ : Set X) := by
      intro U V hU hV ⟨a, haU₀, haU⟩ ⟨b, hbU₀, hbV⟩
      obtain ⟨q, _, ⟨hqU, hqU₀⟩, hqV, _⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (X := X) (U ∩ D.U₀) (V ∩ D.U₀)
          (hU.inter D.U₀.isOpen) (hV.inter D.U₀.isOpen)
          ⟨a, trivial, haU, haU₀⟩ ⟨b, trivial, hbV, hbU₀⟩
      exact ⟨q, hqU₀, hqU, hqV⟩
    exact isIrreducible_iff_irreducibleSpace.mp ⟨⟨x₀.toSchemePoint, D.hxU₀⟩, hpre⟩
  have hSpec_irr : IrreducibleSpace (PrimeSpectrum Γ(X, D.U₀)) := by
    let f : D.U₀ → PrimeSpectrum Γ(X, D.U₀) := D.hU₀_aff.isoSpec.hom.base
    have hf_surj : Function.Surjective f := fun p ↦
      ⟨D.hU₀_aff.isoSpec.inv.base p, by
        change (D.hU₀_aff.isoSpec.inv ≫ D.hU₀_aff.isoSpec.hom).base p = p
        rw [D.hU₀_aff.isoSpec.inv_hom_id]; rfl⟩
    have h2 : IsIrreducible (Set.univ : Set (PrimeSpectrum Γ(X, D.U₀))) := by
      rw [← Set.image_univ_of_surjective hf_surj]
      exact (IrreducibleSpace.isIrreducible_univ (X := D.U₀)).image f
        D.hU₀_aff.isoSpec.hom.continuous.continuousOn
    exact { isPreirreducible_univ := h2.isPreirreducible
            toNonempty := ⟨f ⟨x₀.toSchemePoint, D.hxU₀⟩⟩ }
  have hnt : Nontrivial Γ(X, D.U₀) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(X, D.U₀)))
    exact ⟨⟨0, 1, fun h01 ↦
      P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ Ideal.zero_mem _) isUnit_one)⟩⟩
  have hnozd : NoZeroDivisors Γ(X, D.U₀) := ⟨fun {a b} hab ↦ by
    have hcov : PrimeSpectrum.zeroLocus ({a} : Set Γ(X, D.U₀)) ∪
        PrimeSpectrum.zeroLocus ({b} : Set Γ(X, D.U₀)) = Set.univ := by
      ext P
      simp only [Set.mem_union, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
        SetLike.mem_coe, Set.mem_univ, iff_true]
      exact P.isPrime.mem_or_mem (hab ▸ Ideal.zero_mem _)
    have hcl_a : IsClosed (PrimeSpectrum.zeroLocus ({a} : Set Γ(X, D.U₀))) :=
      PrimeSpectrum.isClosed_zeroLocus _
    have hcl_b : IsClosed (PrimeSpectrum.zeroLocus ({b} : Set Γ(X, D.U₀))) :=
      PrimeSpectrum.isClosed_zeroLocus _
    have hor : PrimeSpectrum.zeroLocus ({a} : Set Γ(X, D.U₀)) = Set.univ ∨
        PrimeSpectrum.zeroLocus ({b} : Set Γ(X, D.U₀)) = Set.univ := by
      by_contra h
      push Not at h
      have hUa : (PrimeSpectrum.zeroLocus ({a} : Set Γ(X, D.U₀)))ᶜ.Nonempty :=
        Set.nonempty_compl.mpr h.1
      have hUb : (PrimeSpectrum.zeroLocus ({b} : Set Γ(X, D.U₀)))ᶜ.Nonempty :=
        Set.nonempty_compl.mpr h.2
      obtain ⟨P, _, hPa, hPb⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum Γ(X, D.U₀)) _ _
          hcl_a.isOpen_compl hcl_b.isOpen_compl
          (by simpa using hUa) (by simpa using hUb)
      have hP : P ∈ Set.univ := trivial
      rw [← hcov] at hP
      exact hP.elim hPa hPb
    rcases hor with haU | hbU
    · left
      have ha_nil : a ∈ nilradical Γ(X, D.U₀) := by
        rw [nilradical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
        have hmem : (⟨P, hP⟩ : PrimeSpectrum Γ(X, D.U₀)) ∈
            PrimeSpectrum.zeroLocus ({a} : Set Γ(X, D.U₀)) := haU.symm ▸ trivial
        simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
          SetLike.mem_coe] at hmem
        exact hmem
      exact isNilpotent_iff_eq_zero.mp ha_nil
    · right
      have hb_nil : b ∈ nilradical Γ(X, D.U₀) := by
        rw [nilradical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
        have hmem : (⟨P, hP⟩ : PrimeSpectrum Γ(X, D.U₀)) ∈
            PrimeSpectrum.zeroLocus ({b} : Set Γ(X, D.U₀)) := hbU.symm ▸ trivial
        simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
          SetLike.mem_coe] at hmem
        exact hmem
      exact isNilpotent_iff_eq_zero.mp hb_nil⟩
  exact NoZeroDivisors.to_isDomain Γ(X, D.U₀)

/-- **Analytic Density of Any Nonempty Zariski Open on Irreducible Smooth Projective `X`**:
For every nonempty Zariski open `V : X.Opens`, `{y : ComplexPoints toSpecC | y.toSchemePoint ∈ V}`
is **dense** in `ComplexPoints toSpecC` (proved via holomorphic germ injectivity from
`smooth_stalk_holomorphic_structure`!). -/
theorem dense_zariskiOpen_complexPoints_of_irreducible {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] [IrreducibleSpace X]
    (V : X.Opens) (hV : (V : Set X).Nonempty) :
    Dense {y : ComplexPoints toSpecC | y.toSchemePoint ∈ V} := by
  classical
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  rw [dense_iff_inter_open]
  intro O hO_open ⟨y₀, hy₀O⟩
  let D := smoothProjectiveAffineDatum d e y₀
  let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
  have hdom : IsDomain Γ(X, D.U₀) := isDomain_of_smooth_irreducible D
  -- Intersect `V` with `D.U₀` using irreducibility of `X`, then shrink to `X.basicOpen h ≤ V`:
  obtain ⟨q₀, hq₀⟩ := hV
  obtain ⟨q, _, hqV, hqU₀⟩ :=
    PreirreducibleSpace.isPreirreducible_univ (X := X) (V : Set X) (D.U₀ : Set X)
      V.isOpen D.U₀.isOpen ⟨q₀, trivial, hq₀⟩ ⟨y₀.toSchemePoint, trivial, D.hxU₀⟩
  obtain ⟨h, hDh_le, hqDh⟩ := D.hU₀_aff.exists_basicOpen_le (V := V) ⟨q, hqV⟩ hqU₀
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hqDh
    exact hqDh
  let φ := complexPointEvalAlgHom y₀ D.U₀ D.hxU₀
  have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
  let R := Localization.AtPrime (RingHom.ker φ.toRingHom)
  have hh_R_ne : algebraMap Γ(X, D.U₀) R h ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap Γ(X, D.U₀) R) :=
      IsLocalization.injective R (RingHom.ker φ.toRingHom).primeCompl_le_nonZeroDivisors
    exact hh_ne (hinj (h0.trans (map_zero _).symm))
  -- Apply `smooth_stalk_holomorphic_structure` at `y₀`:
  obtain ⟨δ, U₂, gS, evS, hδ, hU₂_open, hb₀_U₂, hgS_a₀, hgS_cd, hgS_in, hgS_iff,
    _, _, _, _, _, hevS_poly, _, _, hevS_vanish, _⟩ :=
    smooth_stalk_holomorphic_structure D.pres D.hdim φ
  let a₀ : Fin d → ℂ := (D.splitCLE.symm (D.coord y₀ D.hxU₀)).1
  let C' : SmoothProjectiveChartData d e y₀ :=
    { datum := D
      U₁ := Metric.ball a₀ δ
      U₂ := U₂
      ψ := gS
      hU₁_open := Metric.isOpen_ball
      hu₀_mem := Metric.mem_ball_self hδ
      hU₂_open := hU₂_open
      hv₀_mem := hb₀_U₂
      hψ_base := hgS_a₀
      hψ_contDiff := hgS_cd
      hψ_mapsTo := hgS_in
      hψ_iff := hgS_iff }
  have hsymm_a₀ : C'.toOpenPartialHomeomorph.symm a₀ = y₀ := by
    have hCz : C'.toOpenPartialHomeomorph y₀ = a₀ := by
      change (D.splitCLE.symm (D.R (projSpaceOpenChart.{u} e.ambientDim D.chartIdx
        (ComplexPoints.map e.hom e.comm y₀)))).1 = a₀
      rw [← D.coord_eq_R_chart y₀ D.hxU₀]
    rw [← hCz]
    exact C'.toOpenPartialHomeomorph.left_inv C'.mem_chartSource_self
  have hsymm_cont : ContinuousAt C'.toOpenPartialHomeomorph.symm a₀ :=
    C'.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hnhdsO : ∀ᶠ a in 𝓝 a₀, C'.toOpenPartialHomeomorph.symm a ∈ O ∧ a ∈ Metric.ball a₀ δ :=
    Filter.inter_mem
      (hsymm_cont.preimage_mem_nhds (hO_open.mem_nhds (hsymm_a₀.symm ▸ hy₀O)))
      (Metric.ball_mem_nhds a₀ hδ)
  have hnot_all0 : ¬ (∀ᶠ a in 𝓝 a₀, evS h a = 0) :=
    fun h0 ↦ hh_R_ne (hevS_vanish h h0)
  have hfreq : ∃ᶠ a in 𝓝 a₀, evS h a ≠ 0 := fun h ↦
    hnot_all0 (by filter_upwards [h] with a ha; exact not_not.mp ha)
  obtain ⟨a, ha_ne, haO, ha_ball⟩ := (hfreq.and_eventually hnhdsO).exists
  let y : ComplexPoints toSpecC := C'.toOpenPartialHomeomorph.symm a
  have hyU₀ : y.toSchemePoint ∈ D.U₀ := (C'.toOpenPartialHomeomorph.map_target ha_ball).1
  have hev_y : evS h a = (complexPointEval y D.U₀ hyU₀ h).down := by
    have h1 := hevS_poly (D.pres.σ h) a ha_ball
    rw [D.pres.aeval_val_σ h] at h1
    rw [h1]
    have hcoord : D.splitCLE (a, gS a) = D.coord y hyU₀ := (C'.coord_symm ha_ball).symm
    change evalMvPolyC.{u} (D.splitCLE (a, gS a)) (D.pres.σ h) = _
    rw [hcoord]
    have h2 := evalMvPolyC_of_algHom D.pres (complexPointEvalAlgHom y D.U₀ hyU₀) (D.pres.σ h)
    rw [D.pres.aeval_val_σ h] at h2
    exact h2
  have hy_Dh : y.toSchemePoint ∈ X.basicOpen h := by
    rw [mem_basicOpen_iff_complexPointEval_ne_zero y hyU₀ h]
    intro h0
    exact ha_ne (hev_y.trans (congrArg ULift.down h0))
  exact ⟨y, haO, hDh_le hy_Dh⟩

end SmoothDomainAndDensity

-- === SECTION 3: Noether Normalization, Primitive Element and Connectedness of Irreducible Varieties ===

section IrreducibleConnected

/-- Evaluation ring hom of a polynomial ring (local wrapper). -/
def pmEval₂Hom {R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S) (x : S) :
    Polynomial R →+* S := Polynomial.eval₂RingHom f x

@[simp] lemma pmEval₂Hom_coe {R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S) (x : S) :
    ⇑(pmEval₂Hom f x) = Polynomial.eval₂ f x := rfl

@[simp] lemma pmEval₂Hom_C {R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S) (x : S)
    (a : R) : pmEval₂Hom f x (Polynomial.C a) = f a := Polynomial.eval₂_C f x

@[simp] lemma pmEval₂Hom_X {R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S) (x : S) :
    pmEval₂Hom f x Polynomial.X = x := Polynomial.eval₂_X f x

/-- Convert a multivariate polynomial over `ULift.{u} ℂ` to one over `ℂ`. -/
def unliftMvPoly {ι : Type*} : MvPolynomial ι (ULift.{u} ℂ) →+* MvPolynomial ι ℂ :=
  MvPolynomial.map ULift.ringEquiv.toRingHom

/-- Convert a multivariate polynomial over `ℂ` to one over `ULift.{u} ℂ`. -/
def liftMvPoly {ι : Type*} : MvPolynomial ι ℂ →+* MvPolynomial ι (ULift.{u} ℂ) :=
  MvPolynomial.map ULift.ringEquiv.symm.toRingHom

lemma eval_unliftMvPoly {ι : Type*} (z : ι → ℂ) (p : MvPolynomial ι (ULift.{u} ℂ)) :
    MvPolynomial.eval z (unliftMvPoly p) = evalMvPolyC.{u} z p := by
  dsimp only [unliftMvPoly, evalMvPolyC]
  rw [MvPolynomial.eval_map]
  rfl

lemma unliftMvPoly_liftMvPoly {ι : Type*} (p : MvPolynomial ι ℂ) :
    unliftMvPoly.{u} (liftMvPoly.{u} p) = p := by
  dsimp only [unliftMvPoly, liftMvPoly]
  rw [MvPolynomial.map_map]
  have h1 : ULift.ringEquiv.toRingHom.comp ULift.ringEquiv.symm.toRingHom = RingHom.id ℂ := by
    ext x; rfl
  rw [h1, MvPolynomial.map_id]

lemma unliftMvPoly_injective {ι : Type*} :
    Function.Injective (unliftMvPoly.{u} (ι := ι)) :=
  MvPolynomial.map_injective _ ULift.ringEquiv.injective

/-- **Cauchy's Root Bound**: every root `t ∈ ℂ` of a monic complex polynomial `p` satisfies
`‖t‖ ≤ 1 + ∑ j < deg p, ‖p.coeff j‖`. -/
lemma cauchy_root_bound {p : Polynomial ℂ} (hp : p.Monic) {t : ℂ} (ht : p.eval t = 0) :
    ‖t‖ ≤ 1 + ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ := by
  by_cases hle : ‖t‖ ≤ 1
  · have hsum : 0 ≤ ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · push Not at hle
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd
      rw [hp1, Polynomial.eval_one] at ht
      exact one_ne_zero ht
    have hev : p.eval t = t ^ p.natDegree +
        ∑ j ∈ Finset.range p.natDegree, p.coeff j * t ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
        add_comm]
    have ht_pow : t ^ p.natDegree = -(∑ j ∈ Finset.range p.natDegree, p.coeff j * t ^ j) := by
      rw [hev] at ht
      exact eq_neg_of_add_eq_zero_left ht
    have hbound : ‖t‖ ^ p.natDegree ≤
        (∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖) * ‖t‖ ^ (p.natDegree - 1) := by
      calc ‖t‖ ^ p.natDegree = ‖t ^ p.natDegree‖ := (norm_pow t p.natDegree).symm
        _ = ‖∑ j ∈ Finset.range p.natDegree, p.coeff j * t ^ j‖ := by rw [ht_pow, norm_neg]
        _ ≤ ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j * t ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * ‖t‖ ^ (p.natDegree - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul, norm_pow]
          have hj_le : j ≤ p.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hle.le hj_le) (norm_nonneg _)
        _ = (∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖) * ‖t‖ ^ (p.natDegree - 1) := by
          rw [Finset.sum_mul]
    have hsplit : ‖t‖ ^ p.natDegree = ‖t‖ * ‖t‖ ^ (p.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg_pos]
    rw [hsplit] at hbound
    have hpos : 0 < ‖t‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
    have hlt := le_of_mul_le_mul_right hbound hpos
    linarith

/-- Elementary coefficient bound for a product of monic linear factors `∏ t ∈ S, (X - C t)`:
if `∀ t ∈ S, ‖t‖ ≤ M` with `1 ≤ M`, then every coefficient has norm `≤ (2 * M) ^ S.card`. -/
private lemma norm_coeff_prod_X_sub_C_le (S : Finset ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ t ∈ S, ‖t‖ ≤ M) (k : ℕ) :
    ‖(∏ t ∈ S, (Polynomial.X - Polynomial.C t)).coeff k‖ ≤ (2 * M) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | @insert t s hts ih =>
    rw [Finset.prod_insert hts, Finset.card_insert_of_notMem hts, pow_succ]
    have ht : ‖t‖ ≤ M := hS t (Finset.mem_insert_self t s)
    have hs : ∀ u ∈ s, ‖u‖ ≤ M := fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
    let q : Polynomial ℂ := ∏ u ∈ s, (Polynomial.X - Polynomial.C u)
    have hq_sub : ((Polynomial.X - Polynomial.C t) * q).coeff k =
        (Polynomial.X * q).coeff k - t * q.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hq_sub]
    have hX_le : ‖(Polynomial.X * q).coeff k‖ ≤ (2 * M) ^ s.card := by
      cases k with
      | zero => simp [pow_nonneg (by linarith : 0 ≤ 2 * M)]
      | succ k' =>
        rw [Polynomial.coeff_X_mul]
        exact ih hs k'
    have hC_le : ‖t * q.coeff k‖ ≤ M * (2 * M) ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul ht (ih hs k) (norm_nonneg _) (by linarith)
    calc ‖(Polynomial.X * q).coeff k - t * q.coeff k‖
        ≤ ‖(Polynomial.X * q).coeff k‖ + ‖t * q.coeff k‖ := norm_sub_le _ _
      _ ≤ (2 * M) ^ s.card + M * (2 * M) ^ s.card := add_le_add hX_le hC_le
      _ ≤ (2 * M) ^ s.card * (2 * M) := by
        have hp : 0 ≤ (2 * M) ^ s.card := pow_nonneg (by linarith) _
        nlinarith

/-- Global polynomial growth bound for any multivariate polynomial `p ∈ MvPolynomial (Fin s) ℂ`. -/
lemma mvPolynomial_norm_le_polyGrowth {s : ℕ} (p : MvPolynomial (Fin s) ℂ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ z : Fin s → ℂ, ‖MvPolynomial.eval z p‖ ≤ C * (1 + ‖z‖) ^ D := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨‖a‖, 0, norm_nonneg a, fun z ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max D₁ D₂, by linarith, fun z ↦ ?_⟩
    have hge : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖MvPolynomial.eval z (p + q)‖
        = ‖MvPolynomial.eval z p + MvPolynomial.eval z q‖ := by rw [map_add]
      _ ≤ ‖MvPolynomial.eval z p‖ + ‖MvPolynomial.eval z q‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖z‖) ^ D₁ + C₂ * (1 + ‖z‖) ^ D₂ := add_le_add (h₁ z) (h₂ z)
      _ ≤ C₁ * (1 + ‖z‖) ^ max D₁ D₂ + C₂ * (1 + ‖z‖) ^ max D₁ D₂ := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (le_max_left _ _)) hC₁)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (le_max_right _ _)) hC₂)
      _ = (C₁ + C₂) * (1 + ‖z‖) ^ max D₁ D₂ := by ring
  | mul_X p k hp =>
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := hp
    refine ⟨C₁, D₁ + 1, hC₁, fun z ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ]
    have hzk : ‖z k‖ ≤ 1 + ‖z‖ := (norm_le_pi_norm z k).trans (by linarith)
    calc ‖MvPolynomial.eval z p‖ * ‖z k‖
        ≤ (C₁ * (1 + ‖z‖) ^ D₁) * (1 + ‖z‖) :=
          mul_le_mul (h₁ z) hzk (norm_nonneg _) (by positivity)
      _ = C₁ * ((1 + ‖z‖) ^ D₁ * (1 + ‖z‖)) := by ring

/-- **Local Holomorphic Simple-Root Branches**:
Given a monic polynomial `P(z, T) ∈ (ℂ[X₀,...,X_{s-1}])[T]` of degree `m` satisfying the
separability identity `u * P + v * P' = C d₁`, around any point `z₀ ∈ ℂ^s` with `d₁(z₀) ≠ 0`,
there exists an open ball `B(z₀, r)` and `m` holomorphic functions `ρ : Fin m → (Fin s → ℂ) → ℂ`
whose values at every `z ∈ B(z₀, r)` are precisely the `m` distinct simple roots of `P(z, T)`. -/
lemma exists_local_holomorphic_roots {s : ℕ}
    (P u v : Polynomial (MvPolynomial (Fin s) ℂ)) (hP_monic : P.Monic)
    (d₁ : MvPolynomial (Fin s) ℂ) (hcop : u * P + v * P.derivative = Polynomial.C d₁)
    (z₀ : Fin s → ℂ) (hz₀ : MvPolynomial.eval z₀ d₁ ≠ 0) :
    let m := P.natDegree
    ∃ (r : ℝ) (ρ : Fin m → (Fin s → ℂ) → ℂ),
      0 < r ∧
      (∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval z d₁ ≠ 0) ∧
      (∀ j : Fin m, ContDiffOn ℂ ω (ρ j) (Metric.ball z₀ r)) ∧
      (∀ z ∈ Metric.ball z₀ r, Function.Injective (fun j ↦ ρ j z)) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ w : ℂ,
        (P.map (MvPolynomial.eval z)).eval w = 0 ↔ ∃ j : Fin m, w = ρ j z) := by
  classical
  intro m
  let Pz : (Fin s → ℂ) → Polynomial ℂ := fun z ↦ P.map (MvPolynomial.eval z)
  have hPz_monic : ∀ z, (Pz z).Monic := fun z ↦ hP_monic.map (MvPolynomial.eval z)
  have hPz_deg : ∀ z, (Pz z).natDegree = m := fun z ↦ hP_monic.natDegree_map (MvPolynomial.eval z)
  have hPz_cop : ∀ z, MvPolynomial.eval z d₁ ≠ 0 →
      ∀ w : ℂ, (Pz z).eval w = 0 → (Pz z).derivative.eval w ≠ 0 := by
    intro z hzd w hw hdw
    have hmap := congrArg (Polynomial.map (MvPolynomial.eval z)) hcop
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C] at hmap
    have hev := congrArg (Polynomial.eval w) hmap
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [hw, hdw, mul_zero, mul_zero, add_zero] at hev
    exact hzd hev.symm
  have hPz₀_sep : (Pz z₀).Separable := by
    have hmap := congrArg (Polynomial.map (MvPolynomial.eval z₀)) hcop
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C] at hmap
    refine ⟨Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ * u.map (MvPolynomial.eval z₀),
      Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ * v.map (MvPolynomial.eval z₀), ?_⟩
    calc Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ * u.map (MvPolynomial.eval z₀) * Pz z₀ +
          Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ * v.map (MvPolynomial.eval z₀) *
            (Pz z₀).derivative
        = Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ *
            (u.map (MvPolynomial.eval z₀) * Pz z₀ +
              v.map (MvPolynomial.eval z₀) * (Pz z₀).derivative) := by ring
      _ = Polynomial.C (MvPolynomial.eval z₀ d₁)⁻¹ * Polynomial.C (MvPolynomial.eval z₀ d₁) := by
          rw [hmap]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hz₀, map_one]
  have hcard : (Pz z₀).roots.card = m := by
    rw [← hPz_deg z₀]
    exact ((IsAlgClosed.splits (Pz z₀)).natDegree_eq_card_roots).symm
  have hnodup : (Pz z₀).roots.Nodup := Polynomial.nodup_roots hPz₀_sep
  let rootsFin : Finset ℂ := (Pz z₀).roots.toFinset
  have hcard_fin : rootsFin.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let eRoot : Fin m ≃ rootsFin := (Fintype.equivFinOfCardEq (by simp [hcard_fin])).symm
  let t₀ : Fin m → ℂ := fun j ↦ (eRoot j).val
  have ht₀_inj : Function.Injective t₀ := fun i j h ↦ eRoot.injective (Subtype.ext h)
  have ht₀_root : ∀ j : Fin m, (Pz z₀).eval (t₀ j) = 0 := fun j ↦ by
    have hmem : t₀ j ∈ (Pz z₀).roots := Multiset.mem_toFinset.mp (eRoot j).prop
    exact (Polynomial.mem_roots (hPz_monic z₀).ne_zero).mp hmem
  -- Define `F : (Fin s → ℂ) × ℂ → ℂ` as `(z, w) ↦ (Pz z).eval w` and check `ContDiff ℂ ω F`:
  let F : (Fin s → ℂ) × ℂ → ℂ := fun zw ↦ (Pz zw.1).eval zw.2
  have hmv_cd : ∀ q : MvPolynomial (Fin s) ℂ,
      ContDiff ℂ ω (fun z : Fin s → ℂ ↦ MvPolynomial.eval z q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p₁ p₂ h₁ h₂ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ + p₂)) =
          fun z ↦ MvPolynomial.eval z p₁ + MvPolynomial.eval z p₂ := funext fun _ ↦ map_add _ _ _
      rw [this]; exact h₁.add h₂
    | mul_X p₁ k h₁ =>
      have : (fun z ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X k)) =
          fun z ↦ MvPolynomial.eval z p₁ * z k := funext fun _ ↦ by simp
      rw [this]; exact h₁.mul (contDiff_apply ℂ (fun _ : Fin s ↦ ℂ) k)
  have hF_eq : ∀ zw : (Fin s → ℂ) × ℂ,
      F zw = ∑ k ∈ Finset.range (m + 1), MvPolynomial.eval zw.1 (P.coeff k) * zw.2 ^ k := by
    intro zw
    dsimp only [F, Pz]
    rw [Polynomial.eval_eq_sum_range' (by rw [hPz_deg]; exact Nat.lt_succ_self m)]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
  have hF_cd : ContDiff ℂ ω F := by
    have hfun : F = fun zw : (Fin s → ℂ) × ℂ ↦
        ∑ k ∈ Finset.range (m + 1), MvPolynomial.eval zw.1 (P.coeff k) * zw.2 ^ k :=
      funext hF_eq
    rw [hfun]
    exact ContDiff.sum fun k _ ↦
      ((hmv_cd (P.coeff k)).comp contDiff_fst).mul (contDiff_snd.pow k)
  -- Partial derivative of `F` in `w` is multiplication by `(Pz z₀).derivative.eval w`:
  have hF_deriv_inr : ∀ j : Fin m,
      (fderiv ℂ F (z₀, t₀ j) ∘L ContinuousLinearMap.inr ℂ (Fin s → ℂ) ℂ).IsInvertible := by
    intro j
    have hcomp_has :
        HasDerivAt (fun w : ℂ ↦ F (z₀, w)) ((Pz z₀).derivative.eval (t₀ j)) (t₀ j) := by
      have h1 : (fun w : ℂ ↦ F (z₀, w)) = fun w : ℂ ↦ (Pz z₀).eval w := rfl
      rw [h1]
      exact (Pz z₀).hasDerivAt (t₀ j)
    have hF_has : HasFDerivAt F (fderiv ℂ F (z₀, t₀ j)) (z₀, t₀ j) :=
      (hF_cd.differentiable (by simp) _).hasFDerivAt
    have hinr_has : HasDerivAt (fun w : ℂ ↦ ((z₀, w) : (Fin s → ℂ) × ℂ)) (0, (1 : ℂ)) (t₀ j) :=
      (hasDerivAt_const (t₀ j) z₀).prodMk (hasDerivAt_id (t₀ j))
    have hchain := hF_has.comp_hasDerivAt (t₀ j) hinr_has
    have hval : fderiv ℂ F (z₀, t₀ j) (0, (1 : ℂ)) = (Pz z₀).derivative.eval (t₀ j) :=
      hchain.unique hcomp_has
    have hne : (Pz z₀).derivative.eval (t₀ j) ≠ 0 := hPz_cop z₀ hz₀ (t₀ j) (ht₀_root j)
    let c := (Pz z₀).derivative.eval (t₀ j)
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_
    · apply ContinuousLinearMap.ext; intro w
      change (fderiv ℂ F (z₀, t₀ j)) (0, c⁻¹ * w) = w
      have hsm : ((0 : Fin s → ℂ), c⁻¹ * w) = (c⁻¹ * w) • ((0 : Fin s → ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [hsm, map_smul, hval, smul_eq_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · apply ContinuousLinearMap.ext; intro w
      change c⁻¹ * (fderiv ℂ F (z₀, t₀ j)) (0, w) = w
      have hsm : ((0 : Fin s → ℂ), w) = w • ((0 : Fin s → ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [hsm, map_smul, hval, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  -- Apply `ContDiffAt.implicitFunction` at each `(z₀, t₀ j)`!
  have hbranch : ∀ j : Fin m,
      ∃ (rj εj : ℝ) (ρj : (Fin s → ℂ) → ℂ),
        0 < rj ∧ 0 < εj ∧
        (∀ i : Fin m, i ≠ j → εj ≤ dist (t₀ j) (t₀ i) / 2) ∧
        ρj z₀ = t₀ j ∧
        ContDiffOn ℂ ω ρj (Metric.ball z₀ rj) ∧
        (∀ z ∈ Metric.ball z₀ rj, ρj z ∈ Metric.ball (t₀ j) εj) ∧
        (∀ z ∈ Metric.ball z₀ rj, F (z, ρj z) = 0) := by
    intro j
    have hcd_at : ContDiffAt ℂ ω F (z₀, t₀ j) := hF_cd.contDiffAt
    have hinv := hF_deriv_inr j
    let ρj : (Fin s → ℂ) → ℂ := hcd_at.implicitFunction (by simp) hinv
    have hρ0 : ρj z₀ = t₀ j := hcd_at.implicitFunction_apply_self (by simp) hinv
    have hρ_cd : ContDiffAt ℂ ω ρj z₀ := hcd_at.contDiffAt_implicitFunction (by simp) hinv
    have hρ_iff : ∀ᶠ zw in 𝓝 (z₀, t₀ j), F zw = F (z₀, t₀ j) ↔ ρj zw.1 = zw.2 :=
      hcd_at.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have hF0 : F (z₀, t₀ j) = 0 := ht₀_root j
    rw [hF0] at hρ_iff
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hρ_iff
    obtain ⟨p, hp, q, hq, hpq⟩ := hρ_iff
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hp
    obtain ⟨ε₁, hε₁, hball₂⟩ := Metric.eventually_nhds_iff.mp hq
    -- Shrink `εj` so balls around distinct `t₀ j` are pairwise disjoint!
    let other : Finset (Fin m) := Finset.univ.erase j
    have hsep : ∃ εj > 0, εj ≤ ε₁ ∧ ∀ i : Fin m, i ≠ j → εj ≤ dist (t₀ j) (t₀ i) / 2 := by
      by_cases hemp : other.Nonempty
      · let dmin : ℝ := other.inf' hemp fun i ↦ dist (t₀ j) (t₀ i) / 2
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          exact div_pos (dist_pos.mpr fun h ↦ hij (ht₀_inj h.symm)) two_pos
        refine ⟨min ε₁ dmin, lt_min hε₁ hdmin_pos, min_le_left _ _, fun i hij ↦ ?_⟩
        exact (min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
      · refine ⟨ε₁, hε₁, le_rfl, fun i hij ↦ ?_⟩
        exact (hemp ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩).elim
    obtain ⟨εj, hεj, hεj_le, hεj_sep⟩ := hsep
    obtain ⟨r₂, hr₂, hball_cd⟩ := Metric.eventually_nhds_iff.mp
      (hρ_cd.eventually (by simp : (ω : WithTop ℕ∞) ≠ ∞))
    obtain ⟨r₃, hr₃, hball_in⟩ := Metric.eventually_nhds_iff.mp
      (hρ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (by rw [hρ0]; exact Metric.mem_ball_self hεj)))
    let rj : ℝ := min r₁ (min r₂ r₃)
    have hrj : 0 < rj := lt_min hr₁ (lt_min hr₂ hr₃)
    refine ⟨rj, εj, ρj, hrj, hεj, hεj_sep, hρ0, ?_, ?_, ?_⟩
    · intro z hz
      exact (hball_cd (lt_of_lt_of_le (Metric.mem_ball.mp hz)
        ((min_le_right _ _).trans (min_le_left _ _)))).contDiffWithinAt
    · intro z hz
      exact hball_in (lt_of_lt_of_le (Metric.mem_ball.mp hz)
        ((min_le_right _ _).trans (min_le_right _ _)))
    · intro z hz
      have hzp : p z := hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
      have hzin : ρj z ∈ Metric.ball (t₀ j) εj :=
        hball_in (lt_of_lt_of_le (Metric.mem_ball.mp hz)
          ((min_le_right _ _).trans (min_le_right _ _)))
      have hzq : q (ρj z) := hball₂ (lt_of_lt_of_le (Metric.mem_ball.mp hzin) hεj_le)
      exact (hpq hzp hzq).mpr rfl
  choose rj εj ρ hrj hεj hεj_sep hρ0 hρ_cd hρ_in hρ_zero using hbranch
  obtain ⟨r_d, hr_d, hball_d⟩ := Metric.isOpen_iff.mp
    (isOpen_ne.preimage (hmv_cd d₁).continuous) z₀ hz₀
  -- Take `r = min r_d (min_j rj j)`!
  have hex_r : ∃ r > 0, r ≤ r_d ∧ ∀ j : Fin m, r ≤ rj j := by
    by_cases hm0 : m = 0
    · exact ⟨r_d, hr_d, le_rfl, fun j ↦ (hm0 ▸ j).elim0⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
      let rmin := Finset.univ.inf' hne rj
      have hrmin : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hrj j
      exact ⟨min r_d rmin, lt_min hr_d hrmin, min_le_left _ _,
        fun j ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))⟩
  obtain ⟨r, hr, hr_le_d, hr_le_j⟩ := hex_r
  have hinj : ∀ z ∈ Metric.ball z₀ r, Function.Injective (fun j ↦ ρ j z) := by
    intro z hz i j hij
    by_contra hne
    have hi : dist (ρ i z) (t₀ i) < εj i :=
      Metric.mem_ball.mp (hρ_in i z (Metric.ball_subset_ball (hr_le_j i) hz))
    have hj : dist (ρ j z) (t₀ j) < εj j :=
      Metric.mem_ball.mp (hρ_in j z (Metric.ball_subset_ball (hr_le_j j) hz))
    have hle1 : εj i ≤ dist (t₀ i) (t₀ j) / 2 := hεj_sep i j (Ne.symm hne)
    have hle2 : εj j ≤ dist (t₀ j) (t₀ i) / 2 := hεj_sep j i hne
    rw [dist_comm (t₀ j) (t₀ i)] at hle2
    have htri : dist (t₀ i) (t₀ j) ≤ dist (t₀ i) (ρ i z) + dist (ρ i z) (t₀ j) :=
      dist_triangle _ _ _
    dsimp only at hij
    rw [hij] at hi
    rw [dist_comm (t₀ i) (ρ i z), hij] at htri
    linarith
  refine ⟨r, ρ, hr, fun z hz ↦ hball_d (Metric.ball_subset_ball hr_le_d hz),
    fun j ↦ (hρ_cd j).mono (Metric.ball_subset_ball (hr_le_j j)), hinj, fun z hz w ↦ ?_⟩
  constructor
  · intro hw
    let S_img : Finset ℂ := Finset.univ.image (fun j : Fin m ↦ ρ j z)
    have hS_card : S_img.card = m := by
      rw [Finset.card_image_of_injective _ (hinj z hz), Finset.card_univ, Fintype.card_fin]
    have hS_sub : S_img ⊆ (Pz z).roots.toFinset := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPz_monic z).ne_zero, Polynomial.IsRoot.def]
      exact hρ_zero j z (Metric.ball_subset_ball (hr_le_j j) hz)
    have hroots_card : (Pz z).roots.toFinset.card ≤ m := by
      calc (Pz z).roots.toFinset.card ≤ (Pz z).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Pz z).natDegree := Polynomial.card_roots' _
        _ = m := hPz_deg z
    have hS_eq : S_img = (Pz z).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hw_mem : w ∈ S_img := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots (hPz_monic z).ne_zero,
        Polynomial.IsRoot.def]
      exact hw
    rcases Finset.mem_image.mp hw_mem with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact hρ_zero j z (Metric.ball_subset_ball (hr_le_j j) hz)

/-- Elementary symmetric coefficients of a finite product of holomorphic monic linear factors
`∏ j ∈ JS, (X - ρ j z)` are holomorphic on `Metric.ball z₀ r`. -/
private lemma differentiableOn_prod_linear_coeff {s m : ℕ} {r : ℝ} {z₀ : Fin s → ℂ}
    {ρ : Fin m → (Fin s → ℂ) → ℂ}
    (hρ_cd : ∀ j, ContDiffOn ℂ ω (ρ j) (Metric.ball z₀ r))
    (JS : Finset (Fin m)) (k : ℕ) :
    DifferentiableOn ℂ
      (fun z ↦ (∏ j ∈ JS, (Polynomial.X - Polynomial.C (ρ j z))).coeff k)
      (Metric.ball z₀ r) := by
  induction JS using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | @insert j₀ s₀ hj₀ ih =>
    have hEq : (fun z ↦ (∏ j ∈ insert j₀ s₀, (Polynomial.X - Polynomial.C (ρ j z))).coeff k) =
        fun z ↦ (Polynomial.X * ∏ j ∈ s₀, (Polynomial.X - Polynomial.C (ρ j z))).coeff k -
          ρ j₀ z * (∏ j ∈ s₀, (Polynomial.X - Polynomial.C (ρ j z))).coeff k := by
      funext z
      rw [Finset.prod_insert hj₀, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hEq]
    have hρj₀ : DifferentiableOn ℂ (ρ j₀) (Metric.ball z₀ r) :=
      (hρ_cd j₀).differentiableOn (by simp)
    refine DifferentiableOn.sub ?_ (hρj₀.mul (ih k))
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero]
      exact differentiableOn_const _
    | succ k' =>
      simp only [Polynomial.coeff_X_mul]
      exact ih k'

/-- **Liouville Monic Factor Construction**:
Given a holomorphic root-subset family `rootsS z` of constant cardinality `mS` over
`W = {z | gC(z) ≠ 0} ⊆ ℂ^s`, whose elements obey a uniform polynomial root bound, construct a
monic algebraic polynomial `PS ∈ (MvPolynomial (Fin s) (ULift ℂ))[T]` of degree `mS` whose
specialization at every `z ∈ W` equals `∏ t ∈ rootsS z, (X - C t)`. -/
lemma build_monic_poly_factor_of_holomorphic_roots {s m : ℕ}
    (gC : MvPolynomial (Fin s) ℂ) (hgC_ne : gC ≠ 0)
    (PC : Polynomial (MvPolynomial (Fin s) ℂ))
    (Croot : ℝ) (Droot : ℕ) (hCroot_ge : 1 ≤ Croot)
    (hroot_bd : ∀ (z : Fin s → ℂ) (t : ℂ), (PC.map (MvPolynomial.eval z)).eval t = 0 →
      ‖t‖ ≤ Croot * (1 + ‖z‖) ^ Droot)
    (rootsS : (z : Fin s → ℂ) → MvPolynomial.eval z gC ≠ 0 → Finset ℂ) (mS : ℕ)
    (hcardS : ∀ z hz, (rootsS z hz).card = mS)
    (hsubS : ∀ z hz, ∀ t ∈ rootsS z hz, (PC.map (MvPolynomial.eval z)).eval t = 0)
    (hlocS : ∀ z₀ (_hz₀ : MvPolynomial.eval z₀ gC ≠ 0),
      ∃ (r : ℝ) (_ : 0 < r) (hsub : Metric.ball z₀ r ⊆ {z | MvPolynomial.eval z gC ≠ 0})
        (ρ : Fin m → (Fin s → ℂ) → ℂ) (JS : Finset (Fin m)),
        (∀ j, ContDiffOn ℂ ω (ρ j) (Metric.ball z₀ r)) ∧
        (∀ z ∈ Metric.ball z₀ r, Function.Injective (fun j ↦ ρ j z)) ∧
        (∀ z (hz : z ∈ Metric.ball z₀ r), rootsS z (hsub hz) = JS.image (fun j ↦ ρ j z))) :
    ∃ PS : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ)),
      PS.Monic ∧ PS.natDegree = mS ∧
      ∀ z (hz : MvPolynomial.eval z gC ≠ 0),
        (PS.map unliftMvPoly).map (MvPolynomial.eval z) =
          ∏ t ∈ rootsS z hz, (Polynomial.X - Polynomial.C t) := by
  classical
  let A := MvPolynomial (Fin s) (ULift.{u} ℂ)
  let W : Set (Fin s → ℂ) := {z | MvPolynomial.eval z gC ≠ 0}
  let cFun : Fin mS → (Fin s → ℂ) → ℂ := fun k z ↦
    if hz : z ∈ W then (∏ t ∈ rootsS z hz, (Polynomial.X - Polynomial.C t)).coeff k.val else 0
  have hc_poly : ∀ k : Fin mS, ∃ Qk : MvPolynomial (Fin s) ℂ,
      ∀ z : Fin s → ℂ, MvPolynomial.eval z gC ≠ 0 → cFun k z = MvPolynomial.eval z Qk := by
    intro k
    have hc_diff : DifferentiableOn ℂ (cFun k) W := by
      intro z₀ hz₀
      obtain ⟨r, hr, hsub, ρ, JS, hρ_cd, hρ_inj, hroots_eq⟩ := hlocS z₀ hz₀
      have hev : cFun k =ᶠ[𝓝 z₀]
          fun z ↦ (∏ j ∈ JS, (Polynomial.X - Polynomial.C (ρ j z))).coeff k.val := by
        filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
        have hzW : z ∈ W := hsub hz
        dsimp only [cFun]
        simp only [hzW, ↓reduceDIte, hroots_eq z hz]
        rw [Finset.prod_image (fun i _ j _ hij ↦ hρ_inj z hz hij)]
      have hd_at : DifferentiableAt ℂ
          (fun z ↦ (∏ j ∈ JS, (Polynomial.X - Polynomial.C (ρ j z))).coeff k.val) z₀ :=
        (differentiableOn_prod_linear_coeff hρ_cd JS k.val).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      exact (hd_at.congr_of_eventuallyEq hev).differentiableWithinAt
    refine exists_mvPolynomial_of_differentiableOn_polyGrowth s gC hgC_ne (cFun k) hc_diff
      ((2 * Croot) ^ mS) (Droot * mS) (by positivity) fun z hz ↦ ?_
    have hzW : z ∈ W := hz
    dsimp only [cFun]
    simp only [hzW, ↓reduceDIte]
    have hM_ge : 1 ≤ Croot * (1 + ‖z‖) ^ Droot := by
      have h1 : 1 ≤ (1 + ‖z‖) ^ Droot := one_le_pow₀ (by linarith [norm_nonneg z])
      nlinarith
    have hle := norm_coeff_prod_X_sub_C_le (rootsS z hz) hM_ge
      (fun t ht ↦ hroot_bd z t (hsubS z hz t ht)) k.val
    rw [hcardS z hz] at hle
    calc ‖(∏ t ∈ rootsS z hz, (Polynomial.X - Polynomial.C t)).coeff k.val‖
        ≤ (2 * (Croot * (1 + ‖z‖) ^ Droot)) ^ mS := hle
      _ = (2 * Croot) ^ mS * (1 + ‖z‖) ^ (Droot * mS) := by
        rw [← mul_assoc, mul_pow, ← pow_mul]
  choose Qk hQk using hc_poly
  let PS : Polynomial A :=
    Polynomial.X ^ mS + ∑ k : Fin mS, Polynomial.C (liftMvPoly (Qk k)) * Polynomial.X ^ k.val
  have hsum_deg :
      (∑ k : Fin mS, Polynomial.C (liftMvPoly (Qk k)) * Polynomial.X ^ k.val).degree <
        (Polynomial.X ^ mS : Polynomial A).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe mS)).mpr fun k _ ↦ ?_
    calc (Polynomial.C (liftMvPoly (Qk k)) * Polynomial.X ^ k.val).degree
        ≤ (Polynomial.C (liftMvPoly (Qk k))).degree + (Polynomial.X ^ k.val).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k.val : WithBot ℕ) := by
        gcongr
        · exact Polynomial.degree_C_le
        · rw [Polynomial.degree_X_pow]
      _ = (k.val : WithBot ℕ) := zero_add _
      _ < (mS : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.isLt
  have hPS_monic : PS.Monic :=
    (Polynomial.monic_X_pow mS).add_of_left hsum_deg
  have hPS_deg : PS.natDegree = mS := by
    have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hsum_deg
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine ⟨PS, hPS_monic, hPS_deg, fun z hz ↦ ?_⟩
  let lhs := (PS.map unliftMvPoly).map (MvPolynomial.eval z)
  let rhs := ∏ t ∈ rootsS z hz, (Polynomial.X - Polynomial.C t)
  have hlhs_monic : lhs.Monic := (hPS_monic.map unliftMvPoly).map (MvPolynomial.eval z)
  have hrhs_monic : rhs.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t
  have hlhs_deg : lhs.natDegree = mS := by
    dsimp only [lhs]
    rw [(hPS_monic.map unliftMvPoly).natDegree_map, hPS_monic.natDegree_map, hPS_deg]
  have hrhs_deg : rhs.natDegree = mS := by
    dsimp only [rhs]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t]
    simp [hcardS z hz]
  ext n
  by_cases hlt : n < mS
  · dsimp only [lhs, PS]
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, zero_add]
    have hsum_coeff :
        (∑ k : Fin mS, Polynomial.C (liftMvPoly (Qk k)) * Polynomial.X ^ k.val).coeff n =
          ∑ k : Fin mS, (Polynomial.C (liftMvPoly (Qk k)) * Polynomial.X ^ k.val).coeff n :=
      map_sum (Polynomial.lcoeff A n) _ _
    rw [hsum_coeff, map_sum, map_sum, Finset.sum_eq_single ⟨n, hlt⟩]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        unliftMvPoly_liftMvPoly]
      have hzW : z ∈ W := hz
      have h1 := hQk ⟨n, hlt⟩ z hz
      dsimp only [cFun] at h1
      simp only [hzW, ↓reduceDIte] at h1
      exact h1.symm
    · intro k _ hkn
      have hne : n ≠ k.val := fun h ↦ hkn (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases heq : n = mS
    · subst heq
      calc lhs.coeff n = lhs.coeff lhs.natDegree := by rw [hlhs_deg]
        _ = 1 := hlhs_monic.coeff_natDegree
        _ = rhs.coeff rhs.natDegree := hrhs_monic.coeff_natDegree.symm
        _ = rhs.coeff n := by rw [hrhs_deg]
    · have hgt : mS < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlhs_deg.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hrhs_deg.symm ▸ hgt)]

/-- **Analytic Liouville-Factorization Connectedness Criterion**:
Given an irreducible monic polynomial `P ∈ (ℂ[X₀,...,X_{s-1}])[T]` that is generically separable
over `W = {z | g(z) ≠ 0} ⊆ ℂ^s` and parameterizes the complex points of a dense Zariski-open
`Ug ⊆ D.U₀` with rational coordinate formulas `(Qa a)(z, t) / (da a)(z)`, the ambient complex
space `ComplexPoints toSpecC` is **CONNECTED**. -/
private lemma connectedSpace_of_irreducible_fiber_cover
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {e : ProjectiveEmbedding toSpecC} {x₀ : ComplexPoints toSpecC}
    (D : SmoothProjectiveAffineDatum d e x₀)
    {s : ℕ}
    (g d₁ : MvPolynomial (Fin s) (ULift.{u} ℂ))
    (P u₁ v₁ : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ)))
    (hg_ne : g ≠ 0) (hP_monic : P.Monic)
    (hPF_irr : Irreducible (P.map (algebraMap (MvPolynomial (Fin s) (ULift.{u} ℂ))
      (FractionRing (MvPolynomial (Fin s) (ULift.{u} ℂ))))))
    (hcopA : u₁ * P + v₁ * P.derivative = Polynomial.C d₁)
    (hd₁_dvd_g : d₁ ∣ g)
    (da : D.ι → MvPolynomial (Fin s) (ULift.{u} ℂ))
    (Qa : D.ι → Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ)))
    (hda_dvd_g : ∀ a : D.ι, da a ∣ g)
    (Ug : X.Opens)
    (hUg_dense : Dense {y : ComplexPoints toSpecC | y.toSchemePoint ∈ Ug})
    (fiberPt : ∀ (z : Fin s → ℂ), MvPolynomial.eval z (unliftMvPoly g) ≠ 0 →
      ∀ (t : ℂ), ((P.map unliftMvPoly).map (MvPolynomial.eval z)).eval t = 0 →
      ComplexPoints toSpecC)
    (hfiberPt_memU₀ : ∀ z hz t ht, (fiberPt z hz t ht).toSchemePoint ∈ D.U₀)
    (hfiberPt_coord : ∀ z hz t ht (a : D.ι),
      D.coord (fiberPt z hz t ht) (hfiberPt_memU₀ z hz t ht) a =
        (((Qa a).map unliftMvPoly).map (MvPolynomial.eval z)).eval t /
          MvPolynomial.eval z (unliftMvPoly (da a)))
    (hfiberPt_surj : ∀ (y : ComplexPoints toSpecC), y.toSchemePoint ∈ Ug →
      ∃ (z : Fin s → ℂ) (hz : MvPolynomial.eval z (unliftMvPoly g) ≠ 0)
        (t : ℂ) (ht : ((P.map unliftMvPoly).map (MvPolynomial.eval z)).eval t = 0),
        y = fiberPt z hz t ht) :
    ConnectedSpace (ComplexPoints toSpecC) := by
  classical
  let K := ULift.{u} ℂ
  let A := MvPolynomial (Fin s) K
  let F := FractionRing A
  let PF : Polynomial F := P.map (algebraMap A F)
  let gC : MvPolynomial (Fin s) ℂ := unliftMvPoly g
  have hgC_ne : gC ≠ 0 := fun h0 ↦ hg_ne (unliftMvPoly_injective (h0.trans (map_zero _).symm))
  let W : Set (Fin s → ℂ) := {z | MvPolynomial.eval z gC ≠ 0}
  have hW_conn : IsConnected W := isConnected_mvPolynomial_ne_zero hgC_ne
  let PC : Polynomial (MvPolynomial (Fin s) ℂ) := P.map unliftMvPoly
  let uC : Polynomial (MvPolynomial (Fin s) ℂ) := u₁.map unliftMvPoly
  let vC : Polynomial (MvPolynomial (Fin s) ℂ) := v₁.map unliftMvPoly
  let d₁C : MvPolynomial (Fin s) ℂ := unliftMvPoly d₁
  have hPC_monic : PC.Monic := hP_monic.map unliftMvPoly
  have hcopC : uC * PC + vC * PC.derivative = Polynomial.C d₁C := by
    have h1 := congrArg (Polynomial.map unliftMvPoly) hcopA
    simpa [PC, uC, vC, d₁C, Polynomial.derivative_map] using h1
  let m : ℕ := PC.natDegree
  have hW_d₁ : ∀ z ∈ W, MvPolynomial.eval z d₁C ≠ 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := hd₁_dvd_g
    apply hz
    have : gC = d₁C * unliftMvPoly c := by dsimp only [gC, d₁C]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  have hW_da : ∀ z ∈ W, ∀ a : D.ι, MvPolynomial.eval z (unliftMvPoly (da a)) ≠ 0 := by
    intro z hz a h0
    obtain ⟨c, hc⟩ := hda_dvd_g a
    apply hz
    have : gC = unliftMvPoly (da a) * unliftMvPoly c := by dsimp only [gC]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  refine { isPreconnected_univ := ?_, toNonempty := ⟨x₀⟩ }
  by_contra hnot_conn
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot_conn
  push Not at hnot_conn
  obtain ⟨Aset, Bset, hA_cl, hB_cl, hcov, hdisj, hA_ne, hB_ne⟩ := hnot_conn
  have hAB_disj : ∀ y, y ∈ Aset → y ∈ Bset → False := by
    intro y hA hB
    have hmem : y ∈ Set.univ ∩ (Aset ∩ Bset) := ⟨trivial, hA, hB⟩
    rw [hdisj] at hmem
    exact hmem
  have hA_open : IsOpen Aset := by
    have hcompl : Aset = Bsetᶜ := by
      ext y; constructor
      · intro hyA hyB; exact hAB_disj y hyA hyB
      · intro hyB; exact (hcov trivial).resolve_right hyB
    rw [hcompl]; exact hB_cl.isOpen_compl
  have hB_open : IsOpen Bset := by
    have hcompl : Bset = Asetᶜ := by
      ext y; constructor
      · intro hyB hyA; exact hAB_disj y hyA hyB
      · intro hyA; exact (hcov trivial).resolve_left hyA
    rw [hcompl]; exact hA_cl.isOpen_compl
  have hA_Ug_ne : ∃ y : ComplexPoints toSpecC, y ∈ Aset ∧ y.toSchemePoint ∈ Ug := by
    obtain ⟨y, _, hyB_not⟩ := Set.not_subset.mp hB_ne
    have hyA : y ∈ Aset := (hcov trivial).resolve_right hyB_not
    obtain ⟨y', hy'A, hy'U⟩ := dense_iff_inter_open.mp hUg_dense Aset hA_open ⟨y, hyA⟩
    exact ⟨y', hy'A, hy'U⟩
  have hB_Ug_ne : ∃ y : ComplexPoints toSpecC, y ∈ Bset ∧ y.toSchemePoint ∈ Ug := by
    obtain ⟨y, _, hyA_not⟩ := Set.not_subset.mp hA_ne
    have hyB : y ∈ Bset := (hcov trivial).resolve_left hyA_not
    obtain ⟨y', hy'B, hy'U⟩ := dense_iff_inter_open.mp hUg_dense Bset hB_open ⟨y, hyB⟩
    exact ⟨y', hy'B, hy'U⟩
  let rootsA (z : Fin s → ℂ) (hz : z ∈ W) : Finset ℂ :=
    ((PC.map (MvPolynomial.eval z)).roots.toFinset).filter fun t ↦
      if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then fiberPt z hz t ht ∈ Aset else False
  let rootsB (z : Fin s → ℂ) (hz : z ∈ W) : Finset ℂ :=
    ((PC.map (MvPolynomial.eval z)).roots.toFinset).filter fun t ↦
      if ht : (PC.map (MvPolynomial.eval z)).eval t = 0 then fiberPt z hz t ht ∈ Bset else False
  have hbranch_const : ∀ (z₀ : Fin s → ℂ) (hz₀ : z₀ ∈ W),
      ∃ (r : ℝ) (_ : 0 < r) (hsub : Metric.ball z₀ r ⊆ W)
        (ρ : Fin m → (Fin s → ℂ) → ℂ) (JA JB : Finset (Fin m)),
        (∀ j : Fin m, ContDiffOn ℂ ω (ρ j) (Metric.ball z₀ r)) ∧
        (∀ z ∈ Metric.ball z₀ r, Function.Injective (fun j ↦ ρ j z)) ∧
        (∀ (z : Fin s → ℂ) (hz : z ∈ Metric.ball z₀ r),
          rootsA z (hsub hz) = JA.image (fun j ↦ ρ j z) ∧
          rootsB z (hsub hz) = JB.image (fun j ↦ ρ j z)) := by
    intro z₀ hz₀
    obtain ⟨r₁, ρ, hr₁, _, hρ_cd, hρ_inj, hρ_iff⟩ :=
      exists_local_holomorphic_roots PC uC vC hPC_monic d₁C hcopC z₀ (hW_d₁ z₀ hz₀)
    have hW_open : IsOpen W := by
      have hgC_cont : Continuous (fun z : Fin s → ℂ ↦ MvPolynomial.eval z gC) := by
        induction gC using MvPolynomial.induction_on with
        | C a => simpa using continuous_const
        | add p q hp hq =>
          have : (fun z ↦ MvPolynomial.eval z (p + q)) =
              fun z ↦ MvPolynomial.eval z p + MvPolynomial.eval z q :=
            funext fun _ ↦ map_add _ _ _
          rw [this]; exact hp.add hq
        | mul_X p k hp =>
          have : (fun z ↦ MvPolynomial.eval z (p * MvPolynomial.X k)) =
              fun z ↦ MvPolynomial.eval z p * z k := funext fun _ ↦ by simp
          rw [this]; exact hp.mul (continuous_apply k)
      exact isOpen_ne.preimage hgC_cont
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball z₀ r ⊆ W :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
    have hsub₁ : Metric.ball z₀ r ⊆ Metric.ball z₀ r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    let Bball := Metric.ball z₀ r
    have hmv_cont : ∀ q : MvPolynomial (Fin s) ℂ,
        Continuous (fun z : Fin s → ℂ ↦ MvPolynomial.eval z q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simpa using continuous_const
      | add p₁ p₂ h₁ h₂ =>
        have : (fun z ↦ MvPolynomial.eval z (p₁ + p₂)) =
            fun z ↦ MvPolynomial.eval z p₁ + MvPolynomial.eval z p₂ :=
          funext fun _ ↦ map_add _ _ _
        rw [this]; exact h₁.add h₂
      | mul_X p₁ k h₁ =>
        have : (fun z ↦ MvPolynomial.eval z (p₁ * MvPolynomial.X k)) =
            fun z ↦ MvPolynomial.eval z p₁ * z k := funext fun _ ↦ by simp
        rw [this]; exact h₁.mul (continuous_apply k)
    let σ (j : Fin m) (z : Bball) : ComplexPoints toSpecC :=
      fiberPt z.val (hsub z.prop) (ρ j z.val)
        ((hρ_iff z.val (hsub₁ z.prop) (ρ j z.val)).mpr ⟨j, rfl⟩)
    have hσ_cont : ∀ j : Fin m, Continuous (σ j) := by
      intro j
      have hρj_cont : Continuous (fun z : Bball ↦ ρ j z.val) :=
        (hρ_cd j).continuousOn.comp_continuous continuous_subtypeVal (fun z ↦ hsub₁ z.prop)
      let coordFn : Bball → {w : D.ι → ℂ // ∀ i : D.σ, evalMvPolyC.{u} w (D.rel i) = 0} :=
        fun z ↦ ⟨D.coord (σ j z) (hfiberPt_memU₀ _ _ _ _),
          D.coord_rel (σ j z) (hfiberPt_memU₀ _ _ _ _)⟩
      have hcoord_cont : Continuous coordFn := by
        refine Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _
        have hEq : (fun z : Bball ↦ (coordFn z).val a) = fun z : Bball ↦
            (((Qa a).map unliftMvPoly).map (MvPolynomial.eval z.val)).eval (ρ j z.val) /
              MvPolynomial.eval z.val (unliftMvPoly (da a)) :=
          funext fun z ↦ hfiberPt_coord z.val (hsub z.prop) (ρ j z.val) _ a
        rw [hEq]
        refine Continuous.div ?_ ((hmv_cont (unliftMvPoly (da a))).comp continuous_subtypeVal)
          (fun z ↦ hW_da z.val (hsub z.prop) a)
        let QaC := (Qa a).map unliftMvPoly
        have hsum : (fun z : Bball ↦ (QaC.map (MvPolynomial.eval z.val)).eval (ρ j z.val)) =
            fun z : Bball ↦ ∑ k ∈ Finset.range (QaC.natDegree + 1),
              MvPolynomial.eval z.val (QaC.coeff k) * (ρ j z.val) ^ k := by
          funext z
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
        rw [hsum]
        have hfin_cont : ∀ (Sfin : Finset ℕ) (f : ℕ → Bball → ℂ),
            (∀ k ∈ Sfin, Continuous (f k)) → Continuous (fun z ↦ ∑ k ∈ Sfin, f k z) := by
          intro Sfin f hf
          induction Sfin using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert k₀ s₀ hk₀ ih =>
            have hEq' : (fun z ↦ ∑ k ∈ insert k₀ s₀, f k z) =
                fun z ↦ f k₀ z + ∑ k ∈ s₀, f k z :=
              funext fun z ↦ Finset.sum_insert hk₀
            rw [hEq']
            exact (hf k₀ (Finset.mem_insert_self k₀ s₀)).add
              (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
        exact hfin_cont _ _ fun k _ ↦
          ((hmv_cont (QaC.coeff k)).comp continuous_subtypeVal).mul (hρj_cont.pow k)
      have hσ_eq : σ j = Subtype.val ∘ D.coordHomeomorph.symm ∘ coordFn := by
        funext z
        change σ j z = D.fromZero (D.coord (σ j z) _) (D.coord_rel (σ j z) _)
        exact (D.fromZero_coord (σ j z) _).symm
      rw [hσ_eq]
      exact continuous_subtypeVal.comp (D.coordHomeomorph.symm.continuous.comp hcoord_cont)
    have hBball_conn : ConnectedSpace Bball :=
      Subtype.connectedSpace ⟨⟨z₀, Metric.mem_ball_self hr⟩, (convex_ball z₀ r).isPreconnected⟩
    let z₀B : Bball := ⟨z₀, Metric.mem_ball_self hr⟩
    have hσ_dichot : ∀ j : Fin m,
        (σ j z₀B ∈ Aset → ∀ z : Bball, σ j z ∈ Aset) ∧
        (σ j z₀B ∈ Bset → ∀ z : Bball, σ j z ∈ Bset) := by
      intro j
      have hclopA : IsClopen (σ j ⁻¹' Aset) :=
        ⟨hA_cl.preimage (hσ_cont j), hA_open.preimage (hσ_cont j)⟩
      have hclopB : IsClopen (σ j ⁻¹' Bset) :=
        ⟨hB_cl.preimage (hσ_cont j), hB_open.preimage (hσ_cont j)⟩
      refine ⟨fun h0 z ↦ ?_, fun h0 z ↦ ?_⟩
      · rcases isClopen_iff.mp hclopA with hemp | huniv
        · have h0' : z₀B ∈ σ j ⁻¹' Aset := h0
          rw [hemp] at h0'
          exact h0'.elim
        · have hz_mem : z ∈ σ j ⁻¹' Aset := by rw [huniv]; trivial
          exact hz_mem
      · rcases isClopen_iff.mp hclopB with hemp | huniv
        · have h0' : z₀B ∈ σ j ⁻¹' Bset := h0
          rw [hemp] at h0'
          exact h0'.elim
        · have hz_mem : z ∈ σ j ⁻¹' Bset := by rw [huniv]; trivial
          exact hz_mem
    let JA : Finset (Fin m) := Finset.univ.filter fun j ↦ σ j z₀B ∈ Aset
    let JB : Finset (Fin m) := Finset.univ.filter fun j ↦ σ j z₀B ∈ Bset
    refine ⟨r, hr, hsub, ρ, JA, JB,
      fun j ↦ (hρ_cd j).mono hsub₁,
      fun z hz ↦ hρ_inj z (hsub₁ hz), fun z hz ↦ ?_⟩
    constructor
    · ext t
      simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def,
        Finset.mem_image, JA, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ht, htA⟩
        simp only [ht, ↓reduceDIte] at htA
        obtain ⟨j, rfl⟩ := (hρ_iff z (hsub₁ hz) t).mp ht
        refine ⟨j, ?_, rfl⟩
        by_contra hnotA
        have hB0 : σ j z₀B ∈ Bset := (hcov trivial).resolve_left hnotA
        have hBz : σ j ⟨z, hz⟩ ∈ Bset := (hσ_dichot j).2 hB0 ⟨z, hz⟩
        exact hAB_disj _ htA hBz
      · rintro ⟨j, hjA, rfl⟩
        have ht : (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 :=
          (hρ_iff z (hsub₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
        refine ⟨ht, ?_⟩
        simp only [ht, ↓reduceDIte]
        exact (hσ_dichot j).1 hjA ⟨z, hz⟩
    · ext t
      simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def,
        Finset.mem_image, JB, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ht, htB⟩
        simp only [ht, ↓reduceDIte] at htB
        obtain ⟨j, rfl⟩ := (hρ_iff z (hsub₁ hz) t).mp ht
        refine ⟨j, ?_, rfl⟩
        by_contra hnotB
        have hA0 : σ j z₀B ∈ Aset := (hcov trivial).resolve_right hnotB
        have hAz : σ j ⟨z, hz⟩ ∈ Aset := (hσ_dichot j).1 hA0 ⟨z, hz⟩
        exact hAB_disj _ hAz htB
      · rintro ⟨j, hjB, rfl⟩
        have ht : (PC.map (MvPolynomial.eval z)).eval (ρ j z) = 0 :=
          (hρ_iff z (hsub₁ hz) (ρ j z)).mpr ⟨j, rfl⟩
        refine ⟨ht, ?_⟩
        simp only [ht, ↓reduceDIte]
        exact (hσ_dichot j).2 hjB ⟨z, hz⟩
  let cardA : W → ℕ := fun z ↦ (rootsA z.val z.prop).card
  let cardB : W → ℕ := fun z ↦ (rootsB z.val z.prop).card
  have hW_conn_sub : ConnectedSpace W := Subtype.connectedSpace hW_conn
  have hcardA_loc : IsLocallyConstant cardA := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨z₀, hz₀⟩
    obtain ⟨r, hr, hsub, ρ, JA, _, _, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
    have hnbhd : Subtype.val ⁻¹' Metric.ball z₀ r ∈ 𝓝 (⟨z₀, hz₀⟩ : W) :=
      (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds (Metric.mem_ball_self hr)
    filter_upwards [hnbhd] with ⟨z, hz⟩ hz_ball
    change (rootsA z hz).card = (rootsA z₀ hz₀).card
    rw [(hroots_eq z hz_ball).1, (hroots_eq z₀ (Metric.mem_ball_self hr)).1,
      Finset.card_image_of_injective _ (hρ_inj z hz_ball),
      Finset.card_image_of_injective _ (hρ_inj z₀ (Metric.mem_ball_self hr))]
  have hcardB_loc : IsLocallyConstant cardB := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨z₀, hz₀⟩
    obtain ⟨r, hr, hsub, ρ, _, JB, _, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
    have hnbhd : Subtype.val ⁻¹' Metric.ball z₀ r ∈ 𝓝 (⟨z₀, hz₀⟩ : W) :=
      (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds (Metric.mem_ball_self hr)
    filter_upwards [hnbhd] with ⟨z, hz⟩ hz_ball
    change (rootsB z hz).card = (rootsB z₀ hz₀).card
    rw [(hroots_eq z hz_ball).2, (hroots_eq z₀ (Metric.mem_ball_self hr)).2,
      Finset.card_image_of_injective _ (hρ_inj z hz_ball),
      Finset.card_image_of_injective _ (hρ_inj z₀ (Metric.mem_ball_self hr))]
  obtain ⟨z_base, hz_base⟩ := hW_conn.nonempty
  let mA : ℕ := (rootsA z_base hz_base).card
  let mB : ℕ := (rootsB z_base hz_base).card
  have hcardA_eq : ∀ (z : Fin s → ℂ) (hz : z ∈ W), (rootsA z hz).card = mA := fun z hz ↦ by
    change cardA ⟨z, hz⟩ = cardA ⟨z_base, hz_base⟩
    exact hcardA_loc.apply_eq_of_isPreconnected (s := Set.univ) (x := ⟨z, hz⟩)
      (y := ⟨z_base, hz_base⟩) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hcardB_eq : ∀ (z : Fin s → ℂ) (hz : z ∈ W), (rootsB z hz).card = mB := fun z hz ↦ by
    change cardB ⟨z, hz⟩ = cardB ⟨z_base, hz_base⟩
    exact hcardB_loc.apply_eq_of_isPreconnected (s := Set.univ) (x := ⟨z, hz⟩)
      (y := ⟨z_base, hz_base⟩) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hmA_pos : 0 < mA := by
    obtain ⟨yA, hyA_set, hyA_Ug⟩ := hA_Ug_ne
    obtain ⟨zA, hzA, tA, htA, rfl⟩ := hfiberPt_surj yA hyA_Ug
    have htA' : (PC.map (MvPolynomial.eval zA)).eval tA = 0 := htA
    rw [← hcardA_eq zA hzA]
    refine Finset.card_pos.mpr ⟨tA, ?_⟩
    simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval zA)).ne_zero, Polynomial.IsRoot.def,
      htA', ↓reduceDIte]
    exact ⟨trivial, hyA_set⟩
  have hmB_pos : 0 < mB := by
    obtain ⟨yB, hyB_set, hyB_Ug⟩ := hB_Ug_ne
    obtain ⟨zB, hzB, tB, htB, rfl⟩ := hfiberPt_surj yB hyB_Ug
    have htB' : (PC.map (MvPolynomial.eval zB)).eval tB = 0 := htB
    rw [← hcardB_eq zB hzB]
    refine Finset.card_pos.mpr ⟨tB, ?_⟩
    simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval zB)).ne_zero, Polynomial.IsRoot.def,
      htB', ↓reduceDIte]
    exact ⟨trivial, hyB_set⟩
  have hPC_growth : ∀ j : Fin m, ∃ (Cj : ℝ) (Dj : ℕ), 0 ≤ Cj ∧
      ∀ z : Fin s → ℂ, ‖MvPolynomial.eval z (PC.coeff j.val)‖ ≤ Cj * (1 + ‖z‖) ^ Dj :=
    fun j ↦ mvPolynomial_norm_le_polyGrowth (PC.coeff j.val)
  choose Cj Dj hCj_nonneg hCj_bd using hPC_growth
  let Croot : ℝ := 1 + ∑ j : Fin m, Cj j
  let Droot : ℕ := Finset.univ.sup Dj
  have hCroot_ge : 1 ≤ Croot := by
    have : 0 ≤ ∑ j : Fin m, Cj j := Finset.sum_nonneg fun j _ ↦ hCj_nonneg j
    dsimp only [Croot]; linarith
  have hroot_bd : ∀ (z : Fin s → ℂ) (t : ℂ), (PC.map (MvPolynomial.eval z)).eval t = 0 →
      ‖t‖ ≤ Croot * (1 + ‖z‖) ^ Droot := by
    intro z t ht
    have hcau := cauchy_root_bound (hPC_monic.map (MvPolynomial.eval z)) ht
    have hdeg_eq : (PC.map (MvPolynomial.eval z)).natDegree = m :=
      hPC_monic.natDegree_map (MvPolynomial.eval z)
    rw [hdeg_eq, ← Fin.sum_univ_eq_sum_range] at hcau
    have hge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow1 : 1 ≤ (1 + ‖z‖) ^ Droot := one_le_pow₀ hge1
    calc ‖t‖ ≤ 1 + ∑ j : Fin m, ‖(PC.map (MvPolynomial.eval z)).coeff j.val‖ := hcau
      _ = 1 + ∑ j : Fin m, ‖MvPolynomial.eval z (PC.coeff j.val)‖ := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_map]
      _ ≤ 1 + ∑ j : Fin m, Cj j * (1 + ‖z‖) ^ Droot := by
        gcongr with j _
        exact (hCj_bd j z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hge1 (Finset.le_sup (f := Dj) (Finset.mem_univ j))) (hCj_nonneg j))
      _ = 1 + (∑ j : Fin m, Cj j) * (1 + ‖z‖) ^ Droot := by rw [← Finset.sum_mul]
      _ ≤ 1 * (1 + ‖z‖) ^ Droot + (∑ j : Fin m, Cj j) * (1 + ‖z‖) ^ Droot := by linarith
      _ = Croot * (1 + ‖z‖) ^ Droot := by dsimp only [Croot]; ring
  obtain ⟨PA_alg, hPA_monic, hPA_deg, hPA_eq⟩ :=
    build_monic_poly_factor_of_holomorphic_roots gC hgC_ne PC Croot Droot hCroot_ge hroot_bd
      rootsA mA hcardA_eq
      (fun z hz t ht ↦ by
        simp only [rootsA, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at ht
        exact ht.1)
      (fun z₀ hz₀ ↦ by
        obtain ⟨r, hr, hsub, ρ, JA, _, hρ_cd, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
        exact ⟨r, hr, hsub, ρ, JA, hρ_cd, hρ_inj, fun z hz ↦ (hroots_eq z hz).1⟩)
  obtain ⟨PB_alg, hPB_monic, hPB_deg, hPB_eq⟩ :=
    build_monic_poly_factor_of_holomorphic_roots gC hgC_ne PC Croot Droot hCroot_ge hroot_bd
      rootsB mB hcardB_eq
      (fun z hz t ht ↦ by
        simp only [rootsB, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at ht
        exact ht.1)
      (fun z₀ hz₀ ↦ by
        obtain ⟨r, hr, hsub, ρ, _, JB, hρ_cd, hρ_inj, hroots_eq⟩ := hbranch_const z₀ hz₀
        exact ⟨r, hr, hsub, ρ, JB, hρ_cd, hρ_inj, fun z hz ↦ (hroots_eq z hz).2⟩)
  have hprod_eval : ∀ z (hz : z ∈ W),
      ((PA_alg * PB_alg).map unliftMvPoly).map (MvPolynomial.eval z) =
        PC.map (MvPolynomial.eval z) := by
    intro z hz
    rw [Polynomial.map_mul, Polynomial.map_mul, hPA_eq z hz, hPB_eq z hz]
    have hdisj_AB : Disjoint (rootsA z hz) (rootsB z hz) := by
      rw [Finset.disjoint_left]
      intro t htA htB
      simp only [rootsA, rootsB, Finset.mem_filter] at htA htB
      rcases htA with ⟨ht_mem, htA'⟩
      rcases htB with ⟨_, htB'⟩
      have ht0 : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (hPC_monic.map (MvPolynomial.eval z)).ne_zero,
          Polynomial.IsRoot.def] at ht_mem
        exact ht_mem
      simp only [ht0, ↓reduceDIte] at htA' htB'
      exact hAB_disj _ htA' htB'
    have hunion_AB : rootsA z hz ∪ rootsB z hz = (PC.map (MvPolynomial.eval z)).roots.toFinset := by
      ext t
      simp only [Finset.mem_union, rootsA, rootsB, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ht
        have ht0 : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots
            (hPC_monic.map (MvPolynomial.eval z)).ne_zero, Polynomial.IsRoot.def] at ht
          exact ht
        rcases hcov (Set.mem_univ (fiberPt z hz t ht0)) with hA | hB
        · exact Or.inl ⟨ht, by simp [ht0, hA]⟩
        · exact Or.inr ⟨ht, by simp [ht0, hB]⟩
    rw [← Finset.prod_union hdisj_AB, hunion_AB]
    have hsep_z : (PC.map (MvPolynomial.eval z)).Separable := by
      have hmap := congrArg (Polynomial.map (MvPolynomial.eval z)) hcopC
      simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        Polynomial.map_C] at hmap
      refine ⟨Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * uC.map (MvPolynomial.eval z),
        Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * vC.map (MvPolynomial.eval z), ?_⟩
      calc Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * uC.map (MvPolynomial.eval z) *
              PC.map (MvPolynomial.eval z) +
            Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ * vC.map (MvPolynomial.eval z) *
              (PC.map (MvPolynomial.eval z)).derivative
          = Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ *
              (uC.map (MvPolynomial.eval z) * PC.map (MvPolynomial.eval z) +
                vC.map (MvPolynomial.eval z) * (PC.map (MvPolynomial.eval z)).derivative) := by
            ring
        _ = Polynomial.C (MvPolynomial.eval z d₁C)⁻¹ *
              Polynomial.C (MvPolynomial.eval z d₁C) := by rw [hmap]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (hW_d₁ z hz), map_one]
    have hnodup_z : (PC.map (MvPolynomial.eval z)).roots.Nodup := Polynomial.nodup_roots hsep_z
    have hcard_z : (PC.map (MvPolynomial.eval z)).roots.card =
        (PC.map (MvPolynomial.eval z)).natDegree :=
      ((IsAlgClosed.splits (PC.map (MvPolynomial.eval z))).natDegree_eq_card_roots).symm
    have hprod_ms : (∏ t ∈ (PC.map (MvPolynomial.eval z)).roots.toFinset,
          (Polynomial.X - Polynomial.C t)) =
        (Multiset.map (fun t ↦ Polynomial.X - Polynomial.C t)
          (PC.map (MvPolynomial.eval z)).roots).prod := by
      change ((PC.map (MvPolynomial.eval z)).roots.toFinset.val.map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod = _
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup_z]
    rw [hprod_ms]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (hPC_monic.map (MvPolynomial.eval z)) hcard_z
  have hP_fact : P = PA_alg * PB_alg := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change P.coeff k = (PA_alg * PB_alg).coeff k
    apply unliftMvPoly_injective
    have hmul0 :
        gC * (unliftMvPoly (P.coeff k) - unliftMvPoly ((PA_alg * PB_alg).coeff k)) = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_zero, map_mul, map_sub]
      by_cases hz : z ∈ W
      · have h1 := congrArg (fun r : Polynomial ℂ ↦ r.coeff k) (hprod_eval z hz)
        simp only [Polynomial.coeff_map, PC] at h1
        rw [h1, sub_self, mul_zero]
      · have hg0 : MvPolynomial.eval z gC = 0 := not_not.mp hz
        rw [hg0, zero_mul]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hgC_ne))
  have hPF_fact : PF = PA_alg.map (algebraMap A F) * PB_alg.map (algebraMap A F) := by
    dsimp only [PF]
    rw [hP_fact, Polynomial.map_mul]
  rcases hPF_irr.isUnit_or_isUnit hPF_fact with huA | huB
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huA
    rw [hPA_monic.natDegree_map, hPA_deg] at hdeg0
    omega
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huB
    rw [hPB_monic.natDegree_map, hPB_deg] at hdeg0
    omega

/-- Finite branched-cover datum produced by Noether normalization + Primitive Element on an
affine neighborhood `D.U₀` of an irreducible smooth projective variety `X / Spec ℂ`. -/
structure IrreducibleFiberCoverDatum {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    {e : ProjectiveEmbedding toSpecC} {x₀ : ComplexPoints toSpecC}
    (D : SmoothProjectiveAffineDatum d e x₀) where
  s : ℕ
  ι : @AlgHom (ULift.{u} ℂ) (MvPolynomial (Fin s) (ULift.{u} ℂ)) Γ(X, D.U₀) _ _ _ _
    (sectionComplexAlg toSpecC D.U₀)
  hι_inj : Function.Injective ι
  hgen_int : ∀ a : D.ι, ∃ pa : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ)),
    pa.Monic ∧ pa.eval₂ ι (D.gen a) = 0
  θ : Γ(X, D.U₀)
  g : MvPolynomial (Fin s) (ULift.{u} ℂ)
  d₁ : MvPolynomial (Fin s) (ULift.{u} ℂ)
  P : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ))
  u₁ : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ))
  v₁ : Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ))
  hg_ne : g ≠ 0
  hP_monic : P.Monic
  hPF_irr : Irreducible (P.map (algebraMap (MvPolynomial (Fin s) (ULift.{u} ℂ))
    (FractionRing (MvPolynomial (Fin s) (ULift.{u} ℂ)))))
  hcopA : u₁ * P + v₁ * P.derivative = Polynomial.C d₁
  hd₁_dvd_g : d₁ ∣ g
  da : D.ι → MvPolynomial (Fin s) (ULift.{u} ℂ)
  Qa : D.ι → Polynomial (MvPolynomial (Fin s) (ULift.{u} ℂ))
  hda_dvd_g : ∀ a : D.ι, da a ∣ g
  Ug : X.Opens
  hUg_eq : Ug = X.basicOpen (ι g)
  hUg_dense : Dense {y : ComplexPoints toSpecC | y.toSchemePoint ∈ Ug}
  fiberPt : ∀ (z : Fin s → ℂ), MvPolynomial.eval z (unliftMvPoly g) ≠ 0 →
    ∀ (t : ℂ), ((P.map unliftMvPoly).map (MvPolynomial.eval z)).eval t = 0 →
    ComplexPoints toSpecC
  hfiberPt_memU₀ : ∀ z hz t ht, (fiberPt z hz t ht).toSchemePoint ∈ D.U₀
  hfiberPt_memUg : ∀ z hz t ht, (fiberPt z hz t ht).toSchemePoint ∈ Ug
  hfiberPt_ι : ∀ z hz t ht (a : MvPolynomial (Fin s) (ULift.{u} ℂ)),
    (complexPointEval (fiberPt z hz t ht) D.U₀ (hfiberPt_memU₀ z hz t ht) (ι a)).down =
      MvPolynomial.eval z (unliftMvPoly a)
  hfiberPt_θ : ∀ z hz t ht,
    (complexPointEval (fiberPt z hz t ht) D.U₀ (hfiberPt_memU₀ z hz t ht) θ).down = t
  hfiberPt_coord : ∀ z hz t ht (a : D.ι),
    D.coord (fiberPt z hz t ht) (hfiberPt_memU₀ z hz t ht) a =
      (((Qa a).map unliftMvPoly).map (MvPolynomial.eval z)).eval t /
        MvPolynomial.eval z (unliftMvPoly (da a))
  hfiberPt_surj : ∀ (y : ComplexPoints toSpecC), y.toSchemePoint ∈ Ug →
    ∃ (z : Fin s → ℂ) (hz : MvPolynomial.eval z (unliftMvPoly g) ≠ 0)
      (t : ℂ) (ht : ((P.map unliftMvPoly).map (MvPolynomial.eval z)).eval t = 0),
      y = fiberPt z hz t ht

/-- **Existence of an Irreducible Branched Fiber Cover (`exists_irreducible_fiber_cover`)**:
Given any affine datum `D` on an irreducible smooth complex projective variety `X / Spec ℂ`,
constructs a finite Noether-normalization branched cover over `ℂ^s` with primitive element `θ`,
separable irreducible minimal polynomial `P`, and explicit complex fiber points `fiberPt`. -/
theorem exists_irreducible_fiber_cover {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] [IrreducibleSpace X]
    {e : ProjectiveEmbedding toSpecC} {x₀ : ComplexPoints toSpecC}
    (D : SmoothProjectiveAffineDatum d e x₀) :
    Nonempty (IrreducibleFiberCoverDatum D) := by
  classical
  let K := ULift.{u} ℂ
  let S := Γ(X, D.U₀)
  let : Algebra K S := sectionComplexAlg toSpecC D.U₀
  have hS_dom : IsDomain S := isDomain_of_smooth_irreducible D
  have hS_ft : Algebra.FiniteType K S := D.pres.toPresentation.finiteType
  -- Step 1: Noether Normalization `ι : A = K[X₀,...,X_{s-1}] ↪ S` (injective & finite)!
  obtain ⟨s, ι, hι_inj, hι_fin⟩ := exists_finite_inj_algHom_of_fg K S
  let A := MvPolynomial (Fin s) K
  let : Algebra A S := ι.toRingHom.toAlgebra
  have hAS_fin : Module.Finite A S := hι_fin
  have hAS_int : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  -- Step 2: Fraction fields `F = Frac(A) ↪ L = Frac(S)`, finite separable extension + primitive θ!
  let F := FractionRing A
  let L := FractionRing S
  have hA_ufd : UniqueFactorizationMonoid A := MvPolynomial.uniqueFactorizationMonoid (Fin s)
  have hA_ic : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let ιF : F →+* L := IsFractionRing.map (A := A) (B := S) (K := F) (L := L) hι_inj
  let : Algebra F L := ιF.toAlgebra
  have hAL_tower_F : IsScalarTower A F L := ⟨fun a x y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1
    rw [IsScalarTower.algebraMap_apply A S L a]
    change ιF (algebraMap A F a) = algebraMap S L (ι a)
    exact IsLocalization.map_eq _ a⟩
  have hAL_tower_S : IsScalarTower A S L := inferInstance
  -- Clearing denominators in `S` over `A`: every nonzero `b ∈ S` has a multiple `r * b = ι a ≠ 0`.
  have hclear_elem : ∀ b : S, b ≠ 0 → ∃ (r : S) (a : A), a ≠ 0 ∧ r * b = ι a := by
    intro b hb
    have hb_int : IsIntegral A b := hAS_int.isIntegral b
    -- Take minimal-degree monic polynomial annihilating `b` over `A`:
    let p : Polynomial A := minpoly A (algebraMap S L b)
    have hb_intL : IsIntegral A (algebraMap S L b) := hb_int.map (IsScalarTower.toAlgHom A S L)
    have hp_monic : p.Monic := minpoly.monic hb_intL
    have hp_irr : Irreducible (p.map (algebraMap A F)) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hb_intL]
      exact minpoly.irreducible (hb_intL.tower_top (R := A))
    have hp_ev : p.eval₂ ι b = 0 := by
      apply IsFractionRing.injective S L
      rw [map_zero]
      have h1 : algebraMap S L (p.eval₂ ι b) = Polynomial.aeval (algebraMap S L b) p := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        rfl
      rw [h1]
      exact minpoly.aeval A (algebraMap S L b)
    have hp0_ne : p.coeff 0 ≠ 0 := by
      intro hc0
      have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨q, hq⟩ := hdvd
      have hq_ev : q.eval₂ ι b = 0 := by
        have h1 : b * q.eval₂ ι b = 0 := by
          have := congrArg (Polynomial.eval₂ ι b) hq
          rw [hp_ev, Polynomial.eval₂_mul, Polynomial.eval₂_X] at this
          exact this.symm
        exact (mul_eq_zero.mp h1).resolve_left hb
      have hq_map : (p.map (algebraMap A F)) = Polynomial.X * (q.map (algebraMap A F)) := by
        rw [hq, Polynomial.map_mul, Polynomial.map_X]
      rcases hp_irr.isUnit_or_isUnit hq_map with hX | hqu
      · exact Polynomial.not_isUnit_X hX
      · have hq0 : q.eval₂ ι b = 0 := hq_ev
        have hqF_ev : Polynomial.aeval (algebraMap S L b) (q.map (algebraMap A F)) = 0 := by
          rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
          have h1 : Polynomial.eval₂ (algebraMap A L) (algebraMap S L b) q =
              algebraMap S L (q.eval₂ ι b) := by
            rw [Polynomial.hom_eval₂]; rfl
          rw [h1, hq0, map_zero]
        obtain ⟨u, hu⟩ := hqu
        have h1 : Polynomial.aeval (algebraMap S L b) (u * u⁻¹ : Polynomial F) = 1 := by
          rw [Units.mul_inv, map_one]
        rw [map_mul, hu, hqF_ev, zero_mul] at h1
        exact zero_ne_one h1
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd
      rw [hp1, Polynomial.eval₂_one] at hp_ev
      exact one_ne_zero hp_ev
    -- Write `p = X * q + C (p.coeff 0)` so `(-q.eval₂ ι b) * b = ι (p.coeff 0)`!
    let q : Polynomial A := p.divX
    have hsplit : Polynomial.X * q + Polynomial.C (p.coeff 0) = p := by
      rw [mul_comm, Polynomial.divX_mul_X_add]
    have hmul : (-(q.eval₂ ι b)) * b = ι (p.coeff 0) := by
      have h1 := congrArg (Polynomial.eval₂ ι b) hsplit
      rw [hp_ev, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at h1
      change (-(q.eval₂ ι b)) * b = (ι : A →+* S) (p.coeff 0)
      linear_combination -h1
    exact ⟨-(q.eval₂ ι b), p.coeff 0, hp0_ne, hmul⟩
  -- `FiniteDimensional F L`:
  have hFL_fin : FiniteDimensional F L := by
    obtain ⟨B, hB⟩ := hAS_fin.fg_top
    refine Module.Finite.of_fg_top ⟨B.image (algebraMap S L), ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors S) x
    have hden_ne : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    obtain ⟨r, a, ha_ne, hra⟩ := hclear_elem den hden_ne
    have hmem_span : r * num ∈ Submodule.span A (B : Set S) := hB.symm ▸ trivial
    have hx_eq : x = (algebraMap A F a)⁻¹ • algebraMap S L (r * num) := by
      have haF_ne : algebraMap A F a ≠ 0 :=
        (IsFractionRing.injective A F).ne_iff' (map_zero _) |>.mpr ha_ne
      have haL_ne : algebraMap F L (algebraMap A F a) ≠ 0 :=
        (RingHom.injective (algebraMap F L)).ne_iff' (map_zero _) |>.mpr haF_ne
      apply mul_left_cancel₀ haL_ne
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ haF_ne, map_one, one_mul]
      have h1 : algebraMap F L (algebraMap A F a) = algebraMap S L (ι a) := by
        rw [← IsScalarTower.algebraMap_apply A F L a, IsScalarTower.algebraMap_apply A S L a]; rfl
      rw [h1, ← hra, map_mul, map_mul]
      calc algebraMap S L r * algebraMap S L den * x
          = algebraMap S L r * (x * algebraMap S L den) := by ring
        _ = algebraMap S L r * algebraMap S L num := by rw [hx]
    rw [hx_eq]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c y _ hy ↦ ?_) hmem_span
    · exact Submodule.subset_span (by rw [Finset.coe_image]; exact Set.mem_image_of_mem _ hy)
    · have hsm : algebraMap S L (c • y) = algebraMap A F c • algebraMap S L y := by
        change algebraMap S L (ι c * y) = algebraMap F L (algebraMap A F c) * algebraMap S L y
        have h1 : algebraMap F L (algebraMap A F c) = algebraMap S L (ι c) := by
          rw [← IsScalarTower.algebraMap_apply A F L c, IsScalarTower.algebraMap_apply A S L c]
          rfl
        rw [map_mul, h1]
      rw [hsm]
      exact Submodule.smul_mem _ _ hy
  -- `CharZero F`, hence `Algebra.IsSeparable F L`:
  have hF_char0 : CharZero F := by
    have hinjK : Function.Injective ((algebraMap A F).comp (algebraMap K A)) :=
      (IsFractionRing.injective A F).comp (MvPolynomial.C_injective (Fin s) K)
    have : CharZero K := ⟨fun m n h ↦ Nat.cast_injective (congrArg ULift.down h)⟩
    exact charZero_of_injective_algebraMap (R := K) (A := F) hinjK
  have hFL_sep : Algebra.IsSeparable F L :=
    ⟨fun x ↦ (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩
  -- Step 3: Primitive element `θ ∈ S` generating `L / F`!
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element F L
  obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hα_eq⟩ := IsLocalization.surj (nonZeroDivisors S) α
  obtain ⟨r₀, a₀, ha₀_ne, hr₀⟩ := hclear_elem s₂ (mem_nonZeroDivisors_iff_ne_zero.mp hs₂)
  let θ : S := r₀ * s₁
  have hθ_eq : algebraMap S L θ = algebraMap A F a₀ • α := by
    have h1 : algebraMap F L (algebraMap A F a₀) = algebraMap S L (ι a₀) := by
      rw [← IsScalarTower.algebraMap_apply A F L a₀, IsScalarTower.algebraMap_apply A S L a₀]; rfl
    rw [Algebra.smul_def, h1, ← hr₀]
    dsimp only [θ]
    rw [map_mul, map_mul, ← hα_eq]
    ring
  have hθ_gen : F⟮algebraMap S L θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα_gen, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have ha₀F : algebraMap A F a₀ ≠ 0 :=
      (IsFractionRing.injective A F).ne_iff' (map_zero _) |>.mpr ha₀_ne
    have hα_expr : α = (algebraMap A F a₀)⁻¹ • algebraMap S L θ := by
      rw [hθ_eq, smul_smul, inv_mul_cancel₀ ha₀F, one_smul]
    rw [hα_expr]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F _)
  -- Step 4: Minimal polynomial `P ∈ A[T]` of `θ` (monic, irreducible over `F`, degree `m ≥ 1`)!
  have hθ_intL : IsIntegral A (algebraMap S L θ) :=
    (hAS_int.isIntegral θ).map (IsScalarTower.toAlgHom A S L)
  let P : Polynomial A := minpoly A (algebraMap S L θ)
  have hP_monic : P.Monic := minpoly.monic hθ_intL
  let PF : Polynomial F := P.map (algebraMap A F)
  have hPF_eq : PF = minpoly F (algebraMap S L θ) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F hθ_intL).symm
  have hPF_irr : Irreducible PF := hPF_eq ▸ minpoly.irreducible (hθ_intL.tower_top (R := A))
  have hP_eval : P.eval₂ ι θ = 0 := by
    apply IsFractionRing.injective S L
    rw [map_zero]
    have h1 : algebraMap S L (P.eval₂ ι θ) = Polynomial.aeval (algebraMap S L θ) P := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
    rw [h1]
    exact minpoly.aeval A (algebraMap S L θ)
  -- Step 5: Clear denominators for `IsCoprime PF PF'` and for generators `D.gen a` in `F[θ]`!
  have hclear_poly : ∀ qF : Polynomial F,
      ∃ (d : A) (qA : Polynomial A),
        d ≠ 0 ∧ qA.map (algebraMap A F) = Polynomial.C (algebraMap A F d) * qF := by
    intro qF
    have hcoeff : ∀ n ∈ qF.support, ∃ (num den : A), den ≠ 0 ∧
        algebraMap A F den * qF.coeff n = algebraMap A F num := by
      intro n _
      obtain ⟨⟨num, ⟨den, hden⟩⟩, hspec⟩ := IsLocalization.surj (nonZeroDivisors A) (qF.coeff n)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, by rw [mul_comm, hspec]⟩
    let denF : ℕ → A := fun n ↦ if hn : n ∈ qF.support then (hcoeff n hn).choose_spec.choose else 1
    let d : A := ∏ n ∈ qF.support, denF n
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn ↦ by
      dsimp only [denF]; simp only [hn, ↓reduceDIte]
      exact (hcoeff n hn).choose_spec.choose_spec.1
    have hterm : ∀ n : ℕ, ∃ c : A, algebraMap A F c = algebraMap A F d * qF.coeff n := by
      intro n
      by_cases hn : n ∈ qF.support
      · let rest : A := ∏ k ∈ qF.support.erase n, denF k
        have hd_split : d = rest * denF n := by
          dsimp only [d, rest]
          rw [mul_comm, Finset.mul_prod_erase _ _ hn]
        let num := (hcoeff n hn).choose
        have hspec : algebraMap A F (denF n) * qF.coeff n = algebraMap A F num := by
          dsimp only [denF]; simp only [hn, ↓reduceDIte]
          exact (hcoeff n hn).choose_spec.choose_spec.2
        refine ⟨rest * num, ?_⟩
        rw [hd_split, map_mul, map_mul, mul_assoc, hspec]
      · refine ⟨0, ?_⟩
        rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
    let qA : Polynomial A := ∑ n ∈ qF.support, Polynomial.monomial n (hterm n).choose
    refine ⟨d, qA, hd_ne, ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [qA]
    have hsum_c :
        (∑ k ∈ qF.support, Polynomial.monomial k (hterm k).choose).coeff n =
          ∑ k ∈ qF.support, (Polynomial.monomial k (hterm k).choose).coeff n :=
      map_sum (Polynomial.lcoeff A n) _ qF.support
    have hmono : ∀ k : ℕ, (Polynomial.monomial k (hterm k).choose).coeff n =
        if k = n then (hterm k).choose else 0 := fun k ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsum_c, map_sum]
    by_cases hn : n ∈ qF.support
    · rw [Finset.sum_eq_single n]
      · rw [hmono n]; simp [(hterm n).choose_spec]
      · intro k _ hkn
        rw [hmono k]; simp [hkn]
      · intro h; exact (h hn).elim
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
          have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
          rw [hmono k]; simp [hkn]),
        Polynomial.notMem_support_iff.mp hn, mul_zero]
  -- Separability identity `u_A * P + v_A * P' = C d₁`:
  obtain ⟨uF, vF, huvF⟩ := hPF_irr.separable
  obtain ⟨du, uA, hdu_ne, huA⟩ := hclear_poly uF
  obtain ⟨dv, vA, hdv_ne, hvA⟩ := hclear_poly vF
  let d₁ : A := du * dv
  have hd₁_ne : d₁ ≠ 0 := mul_ne_zero hdu_ne hdv_ne
  let u₁ : Polynomial A := Polynomial.C dv * uA
  let v₁ : Polynomial A := Polynomial.C du * vA
  have hcopA : u₁ * P + v₁ * P.derivative = Polynomial.C d₁ := by
    apply Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C, u₁, v₁, d₁, huA, hvA]
    change Polynomial.C (algebraMap A F dv) * (Polynomial.C (algebraMap A F du) * uF) * PF +
        Polynomial.C (algebraMap A F du) * (Polynomial.C (algebraMap A F dv) * vF) * PF.derivative =
      Polynomial.C (algebraMap A F (du * dv))
    calc Polynomial.C (algebraMap A F dv) * (Polynomial.C (algebraMap A F du) * uF) * PF +
          Polynomial.C (algebraMap A F du) * (Polynomial.C (algebraMap A F dv) * vF) * PF.derivative
        = Polynomial.C (algebraMap A F du * algebraMap A F dv) *
            (uF * PF + vF * PF.derivative) := by rw [map_mul]; ring
      _ = Polynomial.C (algebraMap A F (du * dv)) := by rw [huvF, mul_one, ← map_mul]
  -- Express every generator `D.gen a` (`a : D.ι`) in `A[θ]` up to a nonzero denominator `da a ∈ A`:
  have hgen_expr : ∀ a : D.ι, ∃ (da : A) (Qa : Polynomial A),
      da ≠ 0 ∧ ι da * D.gen a = Qa.eval₂ ι θ := by
    intro a
    have hmem : algebraMap S L (D.gen a) ∈ F⟮algebraMap S L θ⟯.toSubalgebra :=
      hθ_gen.symm ▸ trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((hθ_intL.tower_top (R := A)).isAlgebraic),
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨qF, hqF⟩ := hmem
    obtain ⟨da, Qa, hda_ne, hQa⟩ := hclear_poly qF
    refine ⟨da, Qa, hda_ne, ?_⟩
    apply IsFractionRing.injective S L
    rw [map_mul]
    have h1 : algebraMap S L (Qa.eval₂ ι θ) = Polynomial.aeval (algebraMap S L θ) Qa := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl
    have hqF' : Polynomial.aeval (algebraMap S L θ) qF = algebraMap S L (D.gen a) := hqF
    rw [h1, ← Polynomial.aeval_map_algebraMap (R := A) (A := F), hQa, map_mul,
      Polynomial.aeval_C, hqF']
    have h2 : algebraMap S L (ι da) = algebraMap F L (algebraMap A F da) := by
      rw [← IsScalarTower.algebraMap_apply A F L da, IsScalarTower.algebraMap_apply A S L da]
      rfl
    rw [h2]
  choose da Qa hda_ne hQa using hgen_expr
  -- Combine all denominators into a single nonzero polynomial `g ∈ A`:
  let g : A := d₁ * ∏ a : D.ι, da a
  have hg_ne : g ≠ 0 := mul_ne_zero hd₁_ne (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hda_ne a)
  have hd₁_dvd_g : d₁ ∣ g := dvd_mul_right d₁ _
  have hda_dvd_g : ∀ a : D.ι, da a ∣ g := fun a ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem da (Finset.mem_univ a)) d₁
  -- Every `x ∈ S` satisfies `ι (g ^ N) * x = q.eval₂ ι θ` for some `N : ℕ, q : Polynomial A`!
  have hS_repr : ∀ x : S, ∃ (N : ℕ) (q : Polynomial A), ι (g ^ N) * x = q.eval₂ ι θ := by
    intro x
    have hx_lift := D.pres.aeval_val_σ x
    rw [← hx_lift]
    induction (D.pres.σ x) using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, Polynomial.C (MvPolynomial.C c), ?_⟩
      simp only [pow_zero, map_one, one_mul, MvPolynomial.aeval_C, Polynomial.eval₂_C]
      change algebraMap K S c = ι (algebraMap K A c)
      exact (ι.commutes c).symm
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨N₁, q₁, hq₁⟩ := h₁
      obtain ⟨N₂, q₂, hq₂⟩ := h₂
      refine ⟨N₁ + N₂, Polynomial.C (g ^ N₂) * q₁ + Polynomial.C (g ^ N₁) * q₂, ?_⟩
      rw [map_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, mul_add, pow_add, map_mul]
      calc ι (g ^ N₁) * ι (g ^ N₂) * MvPolynomial.aeval D.pres.val p₁ +
            ι (g ^ N₁) * ι (g ^ N₂) * MvPolynomial.aeval D.pres.val p₂
          = ι (g ^ N₂) * (ι (g ^ N₁) * MvPolynomial.aeval D.pres.val p₁) +
            ι (g ^ N₁) * (ι (g ^ N₂) * MvPolynomial.aeval D.pres.val p₂) := by ring
        _ = ι (g ^ N₂) * q₁.eval₂ ι θ + ι (g ^ N₁) * q₂.eval₂ ι θ := by rw [hq₁, hq₂]
    | mul_X p₁ a h₁ =>
      obtain ⟨N₁, q₁, hq₁⟩ := h₁
      obtain ⟨ca, hca⟩ := hda_dvd_g a
      refine ⟨N₁ + 1, q₁ * (Polynomial.C ca * Qa a), ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, pow_succ, map_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hga : ι g * D.gen a = ι ca * (Qa a).eval₂ ι θ := by
        rw [hca, map_mul, mul_comm (ι (da a)), mul_assoc, hQa a]
      calc ι (g ^ N₁) * ι g * (MvPolynomial.aeval D.pres.val p₁ * D.pres.val a)
          = (ι (g ^ N₁) * MvPolynomial.aeval D.pres.val p₁) * (ι g * D.gen a) := by
              change _ = (ι (g ^ N₁) * MvPolynomial.aeval D.pres.val p₁) * (ι g * D.pres.val a)
              ring
        _ = q₁.eval₂ ι θ * (ι ca * (Qa a).eval₂ ι θ) := by rw [hq₁, hga]
  -- Key `modByMonic` kernel lemma: any `q ∈ A[T]` vanishing at `θ` is divisible by `P` in `A[T]`!
  have hP_dvd_ker : ∀ q : Polynomial A, q.eval₂ ι θ = 0 → P ∣ q := by
    intro q hq
    have hrem : (q %ₘ P).eval₂ ι θ = 0 := by
      have hdiv := Polynomial.modByMonic_add_div q P
      have hev := congrArg (Polynomial.eval₂ ι θ) hdiv
      rw [hq, Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_eval, zero_mul, add_zero] at hev
      exact hev
    have hremF : (q %ₘ P).map (algebraMap A F) = 0 := by
      have hrem_aeval :
          Polynomial.aeval (algebraMap S L θ) ((q %ₘ P).map (algebraMap A F)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
        have h1 : Polynomial.eval₂ (algebraMap A L) (algebraMap S L θ) (q %ₘ P) =
            algebraMap S L ((q %ₘ P).eval₂ ι θ) := by
          rw [Polynomial.hom_eval₂]; rfl
        rw [h1, hrem, map_zero]
      have hdvd : PF ∣ (q %ₘ P).map (algebraMap A F) :=
        hPF_eq ▸ minpoly.dvd F (algebraMap S L θ) hrem_aeval
      by_contra hne0
      have hdeg_le : PF.degree ≤ ((q %ₘ P).map (algebraMap A F)).degree :=
        Polynomial.degree_le_of_dvd hdvd hne0
      have hdeg_lt : (q %ₘ P).degree < P.degree := Polynomial.degree_modByMonic_lt q hP_monic
      rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective A F),
        Polynomial.degree_map_eq_of_injective (IsFractionRing.injective A F)] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_lt
    have hrem0 : q %ₘ P = 0 :=
      Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
        (hremF.trans (Polynomial.map_zero _).symm)
    have hdiv := Polynomial.modByMonic_add_div q P
    rw [hrem0, zero_add] at hdiv
    exact ⟨q /ₘ P, hdiv.symm⟩
  -- Step 6: Covering locus `W = {z | g(z) ≠ 0} ⊆ ℂ^s` and explicit fiber homeomorphism!
  let gC : MvPolynomial (Fin s) ℂ := unliftMvPoly g
  have hgC_ne : gC ≠ 0 := fun h0 ↦ hg_ne (unliftMvPoly_injective (h0.trans (map_zero _).symm))
  let W : Set (Fin s → ℂ) := {z | MvPolynomial.eval z gC ≠ 0}
  have hW_conn : IsConnected W := isConnected_mvPolynomial_ne_zero hgC_ne
  let PC : Polynomial (MvPolynomial (Fin s) ℂ) := P.map unliftMvPoly
  let uC : Polynomial (MvPolynomial (Fin s) ℂ) := u₁.map unliftMvPoly
  let vC : Polynomial (MvPolynomial (Fin s) ℂ) := v₁.map unliftMvPoly
  let d₁C : MvPolynomial (Fin s) ℂ := unliftMvPoly d₁
  have hPC_monic : PC.Monic := hP_monic.map unliftMvPoly
  have hcopC : uC * PC + vC * PC.derivative = Polynomial.C d₁C := by
    have h1 := congrArg (Polynomial.map unliftMvPoly) hcopA
    simpa [PC, uC, vC, d₁C, Polynomial.derivative_map] using h1
  let m : ℕ := PC.natDegree
  have hm_pos : 1 ≤ m := by
    have hdeg_eq : m = PF.natDegree := by
      dsimp only [m, PC, PF]
      rw [hP_monic.natDegree_map, hP_monic.natDegree_map]
    rw [hdeg_eq, hPF_eq]
    exact minpoly.natDegree_pos (hθ_intL.tower_top (R := A))
  have hW_d₁ : ∀ z ∈ W, MvPolynomial.eval z d₁C ≠ 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := hd₁_dvd_g
    apply hz
    have : gC = d₁C * unliftMvPoly c := by dsimp only [gC, d₁C]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  have hW_da : ∀ z ∈ W, ∀ a : D.ι, MvPolynomial.eval z (unliftMvPoly (da a)) ≠ 0 := by
    intro z hz a h0
    obtain ⟨c, hc⟩ := hda_dvd_g a
    apply hz
    have : gC = unliftMvPoly (da a) * unliftMvPoly c := by dsimp only [gC]; rw [hc, map_mul]
    rw [this, map_mul, h0, zero_mul]
  -- Construct the exact fiber point `fiberPt z hz t ht ∈ U_g(ℂ)` for any `z ∈ W` and root `t`!
  let Ug : X.Opens := X.basicOpen (ι g)
  have hUg_le : Ug ≤ D.U₀ := X.basicOpen_le (ι g)
  have hUg_ne : (Ug : Set X).Nonempty := by
    have hιg_ne : ι g ≠ 0 := fun h0 ↦ hg_ne (hι_inj (h0.trans (map_zero _).symm))
    have h0_prime : (⊥ : Ideal S).IsPrime :=
      ⟨by simp, fun {a b} hab ↦ mul_eq_zero.mp hab⟩
    let p0 : Spec Γ(X, D.U₀) := (⟨⊥, h0_prime⟩ : PrimeSpectrum Γ(X, D.U₀))
    refine ⟨D.hU₀_aff.fromSpec p0, ?_⟩
    have hmem : D.hU₀_aff.fromSpec p0 ∈ (D.U₀ : Set X) := by
      rw [← D.hU₀_aff.range_fromSpec]; exact Set.mem_range_self p0
    have hprime_eq : D.hU₀_aff.primeIdealOf ⟨D.hU₀_aff.fromSpec p0, hmem⟩ = p0 := by
      apply D.hU₀_aff.fromSpec.isOpenEmbedding.injective
      rw [D.hU₀_aff.fromSpec_primeIdealOf]
    change (⟨D.hU₀_aff.fromSpec p0, hmem⟩ : D.U₀).val ∈ X.basicOpen (ι g)
    rw [D.hU₀_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hmem⟩ (ι g), hprime_eq]
    exact hιg_ne
  have hUg_dense : Dense {y : ComplexPoints toSpecC | y.toSchemePoint ∈ Ug} :=
    dense_zariskiOpen_complexPoints_of_irreducible (d := d) Ug hUg_ne
  -- Given `z ∈ W` and `t : ℂ` with `(PC.map (MvPolynomial.eval z)).eval t = 0`, build `S →ₐ[K] K`:
  have hιc : ∀ a : A, (ι : A →+* S) a = ι a := fun _ ↦ rfl
  let evAf (z : Fin s → ℂ) : A →+* K := ULift.ringEquiv.symm.toRingHom.comp (evalMvPolyC.{u} z)
  have hevAf_down : ∀ (z : Fin s → ℂ) (a : A),
      (evAf z a).down = MvPolynomial.eval z (unliftMvPoly a) :=
    fun z a ↦ (eval_unliftMvPoly z a).symm
  have hevAf_g : ∀ z ∈ W, evAf z g ≠ 0 := fun z hz h0 ↦ hz (by
    change MvPolynomial.eval z (unliftMvPoly g) = 0
    rw [eval_unliftMvPoly]
    exact congrArg ULift.down h0)
  have hevAT_P : ∀ (z : Fin s → ℂ) (t : ℂ), (PC.map (MvPolynomial.eval z)).eval t = 0 →
      pmEval₂Hom (evAf z) (ULift.up t) P = 0 := by
    intro z t ht
    apply ULift.ext
    have hΨ : ULift.ringEquiv.toRingHom.comp (evAf z) =
        (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext (hevAf_down z)
    have ht' : Polynomial.eval₂ ((MvPolynomial.eval z).comp unliftMvPoly) t P = 0 := by
      have h0 := ht
      dsimp only [PC] at h0
      rwa [Polynomial.eval_map, Polynomial.eval₂_map] at h0
    have h1 : ULift.ringEquiv.toRingHom (Polynomial.eval₂ (evAf z) (ULift.up t) P) = 0 := by
      rw [Polynomial.hom_eval₂, hΨ]
      exact ht'
    exact h1
  have hpoly_eval : ∀ (z : Fin s → ℂ) (t : ℂ) (φ : S →ₐ[K] K),
      (∀ a : A, (φ (ι a)).down = MvPolynomial.eval z (unliftMvPoly a)) → (φ θ).down = t →
      ∀ q : Polynomial A, (φ (q.eval₂ ι θ)).down =
        ((q.map unliftMvPoly).map (MvPolynomial.eval z)).eval t := by
    intro z t φ hφι hφθ q
    let ψ : S →+* ℂ := ULift.ringEquiv.toRingHom.comp φ.toRingHom
    have hψ : ψ (q.eval₂ ι θ) = Polynomial.eval₂ (ψ.comp ι.toRingHom) (ψ θ) q :=
      Polynomial.hom_eval₂ q ι.toRingHom ψ θ
    have hc : ψ.comp ι.toRingHom = (MvPolynomial.eval z).comp unliftMvPoly := RingHom.ext hφι
    have hθ' : ψ θ = t := hφθ
    change ψ (q.eval₂ ι θ) = _
    rw [hψ, hc, hθ', Polynomial.eval_map, Polynomial.eval₂_map]
  have hval_eq : ∀ (z : Fin s → ℂ) (t : ℂ) (φ : S →ₐ[K] K),
      (∀ a : A, (φ (ι a)).down = MvPolynomial.eval z (unliftMvPoly a)) → (φ θ).down = t →
      ∀ (x : S) (N : ℕ) (q : Polynomial A), ι (g ^ N) * x = q.eval₂ ι θ →
        (MvPolynomial.eval z gC) ^ N * (φ x).down =
          ((q.map unliftMvPoly).map (MvPolynomial.eval z)).eval t := by
    intro z t φ hφι hφθ x N q hq
    rw [← hpoly_eval z t φ hφι hφθ q, ← hq, map_mul]
    change _ = (φ (ι (g ^ N))).down * (φ x).down
    rw [hφι (g ^ N)]
    simp only [map_pow, gC]
  have hfiber_exists : ∀ (z : Fin s → ℂ), z ∈ W → ∀ (t : ℂ),
      (PC.map (MvPolynomial.eval z)).eval t = 0 →
      ∃ φ : S →ₐ[K] K, ∀ (x : S) (N : ℕ) (q : Polynomial A), ι (g ^ N) * x = q.eval₂ ι θ →
        φ x = pmEval₂Hom (evAf z) (ULift.up t) q / (evAf z g) ^ N := by
    intro z hz t ht
    have hevA_g := hevAf_g z hz
    have hevAT_zero : ∀ q : Polynomial A, q.eval₂ ι θ = 0 →
        pmEval₂Hom (evAf z) (ULift.up t) q = 0 := by
      intro q hq
      obtain ⟨r, hr⟩ := hP_dvd_ker q hq
      rw [hr, map_mul, hevAT_P z t ht, zero_mul]
    have hwd : ∀ (x : S) (N₁ N₂ : ℕ) (q₁ q₂ : Polynomial A),
        ι (g ^ N₁) * x = q₁.eval₂ ι θ → ι (g ^ N₂) * x = q₂.eval₂ ι θ →
        pmEval₂Hom (evAf z) (ULift.up t) q₁ / (evAf z g) ^ N₁ =
          pmEval₂Hom (evAf z) (ULift.up t) q₂ / (evAf z g) ^ N₂ := by
      intro x N₁ N₂ q₁ q₂ h₁ h₂
      have hker : (Polynomial.C (g ^ N₂) * q₁ - Polynomial.C (g ^ N₁) * q₂).eval₂ ι θ = 0 := by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_C, ← h₁, ← h₂]
        simp only [hιc]
        ring
      have he0 := hevAT_zero _ hker
      rw [map_sub, map_mul, map_mul, pmEval₂Hom_C, pmEval₂Hom_C,
        map_pow, map_pow, sub_eq_zero] at he0
      rw [div_eq_div_iff (pow_ne_zero N₁ hevA_g) (pow_ne_zero N₂ hevA_g)]
      linear_combination he0
    let val : S → K := fun x ↦
      pmEval₂Hom (evAf z) (ULift.up t) (hS_repr x).choose_spec.choose /
        (evAf z g) ^ (hS_repr x).choose
    have hval_spec : ∀ (x : S) (N : ℕ) (q : Polynomial A),
        ι (g ^ N) * x = q.eval₂ ι θ →
        val x = pmEval₂Hom (evAf z) (ULift.up t) q / (evAf z g) ^ N := fun x N q hq ↦
      hwd x _ N _ q (hS_repr x).choose_spec.choose_spec hq
    refine ⟨
      { toFun := val
        map_one' := by
          rw [hval_spec 1 0 1 (by simp), map_one, pow_zero, div_one]
        map_mul' := fun x y ↦ by
          obtain ⟨N₁, q₁, h₁⟩ := hS_repr x
          obtain ⟨N₂, q₂, h₂⟩ := hS_repr y
          rw [hval_spec x N₁ q₁ h₁, hval_spec y N₂ q₂ h₂,
            hval_spec (x * y) (N₁ + N₂) (q₁ * q₂) (by
              rw [pow_add, map_mul, Polynomial.eval₂_mul, ← h₁, ← h₂]; ring),
            map_mul, pow_add, div_mul_div_comm]
        map_zero' := by
          rw [hval_spec 0 0 0 (by simp), map_zero, pow_zero, div_one]
        map_add' := fun x y ↦ by
          obtain ⟨N₁, q₁, h₁⟩ := hS_repr x
          obtain ⟨N₂, q₂, h₂⟩ := hS_repr y
          rw [hval_spec x N₁ q₁ h₁, hval_spec y N₂ q₂ h₂,
            hval_spec (x + y) (N₁ + N₂)
              (Polynomial.C (g ^ N₂) * q₁ + Polynomial.C (g ^ N₁) * q₂) (by
                rw [pow_add, map_mul, mul_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
                  Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, ← h₁, ← h₂]
                simp only [hιc]
                ring),
            map_add, map_mul, map_mul, pmEval₂Hom_C, pmEval₂Hom_C,
            map_pow, map_pow, pow_add, div_add_div _ _ (pow_ne_zero N₁ hevA_g)
              (pow_ne_zero N₂ hevA_g)]
          congr 1; ring
        commutes' := fun c ↦ by
          rw [hval_spec (algebraMap K S c) 0 (Polynomial.C (MvPolynomial.C c)) (by
            simp only [pow_zero, map_one, one_mul, Polynomial.eval₂_C]
            exact (ι.commutes c).symm),
            pow_zero, div_one, pmEval₂Hom_C]
          change ULift.up (evalMvPolyC.{u} z (MvPolynomial.C c)) = c
          rw [evalMvPolyC_C] },
      fun x N q hq ↦ hval_spec x N q hq⟩
  choose fiberHom hfiberHom_spec using hfiber_exists
  let fiberPt (z : Fin s → ℂ) (hz : z ∈ W) (t : ℂ)
      (ht : (PC.map (MvPolynomial.eval z)).eval t = 0) : ComplexPoints toSpecC :=
    complexPointOfAlgHom D.hU₀_aff (fiberHom z hz t ht)
  have hfiberHom_ι : ∀ z hz t ht (a : A),
      (fiberHom z hz t ht (ι a)).down = MvPolynomial.eval z (unliftMvPoly a) := by
    intro z hz t ht a
    have h := hfiberHom_spec z hz t ht (ι a) 0 (Polynomial.C a) (by simp)
    rw [pmEval₂Hom_C, pow_zero, div_one] at h
    exact (congrArg ULift.down h).trans (hevAf_down z a)
  have hfiberHom_θ : ∀ z hz t ht, (fiberHom z hz t ht θ).down = t := by
    intro z hz t ht
    have h := hfiberHom_spec z hz t ht θ 0 Polynomial.X (by simp)
    rw [pmEval₂Hom_X, pow_zero, div_one] at h
    exact congrArg ULift.down h
  have hfiberPt_mem : ∀ z hz t ht, (fiberPt z hz t ht).toSchemePoint ∈ Ug := by
    intro z hz t ht
    rw [mem_basicOpen_iff_complexPointEval_ne_zero _ (complexPointOfAlgHom_mem D.hU₀_aff _) (ι g),
      complexPointEval_complexPointOfAlgHom]
    intro h0
    have h1 := hfiberHom_ι z hz t ht g
    rw [h0] at h1
    exact hz h1.symm
  have hfiberPt_coord : ∀ z hz t ht (a : D.ι),
      D.coord (fiberPt z hz t ht) (complexPointOfAlgHom_mem D.hU₀_aff _) a =
        ((Qa a).map unliftMvPoly |>.map (MvPolynomial.eval z)).eval t /
          MvPolynomial.eval z (unliftMvPoly (da a)) := by
    intro z hz t ht a
    change (complexPointEval (fiberPt z hz t ht) D.U₀ _ (D.gen a)).down = _
    rw [complexPointEval_complexPointOfAlgHom]
    have hmul : (fiberHom z hz t ht (ι (da a) * D.gen a)).down =
        (fiberHom z hz t ht ((Qa a).eval₂ ι θ)).down := by rw [hQa a]
    rw [map_mul] at hmul
    have h1 : (fiberHom z hz t ht (ι (da a)) * fiberHom z hz t ht (D.gen a)).down =
        MvPolynomial.eval z (unliftMvPoly (da a)) * (fiberHom z hz t ht (D.gen a)).down := by
      change (fiberHom z hz t ht (ι (da a))).down * (fiberHom z hz t ht (D.gen a)).down = _
      rw [hfiberHom_ι z hz t ht]
    have h2 : (fiberHom z hz t ht ((Qa a).eval₂ ι θ)).down =
        (((Qa a).map unliftMvPoly).map (MvPolynomial.eval z)).eval t :=
      hpoly_eval z t (fiberHom z hz t ht) (hfiberHom_ι z hz t ht) (hfiberHom_θ z hz t ht) (Qa a)
    rw [h1, h2] at hmul
    exact eq_div_of_mul_eq (hW_da z hz a) (by rw [mul_comm]; exact hmul)
  -- Every point `y ∈ Ug(ℂ)` equals `fiberPt z hz t ht` for its projection `(z, t)`!
  have hfiberPt_surj : ∀ (y : ComplexPoints toSpecC), y.toSchemePoint ∈ Ug →
      ∃ (z : Fin s → ℂ) (hz : z ∈ W) (t : ℂ) (ht : (PC.map (MvPolynomial.eval z)).eval t = 0),
        y = fiberPt z hz t ht := by
    intro y hy
    have hyU₀ : y.toSchemePoint ∈ D.U₀ := hUg_le hy
    let φy : S →ₐ[K] K := complexPointEvalAlgHom y D.U₀ hyU₀
    let z : Fin s → ℂ := fun k ↦ (φy (ι (MvPolynomial.X k))).down
    have hφy_ι : ∀ a : A, (φy (ι a)).down = MvPolynomial.eval z (unliftMvPoly a) := by
      intro a
      have hhom : ULift.ringEquiv.toRingHom.comp (φy.toRingHom.comp ι.toRingHom) =
          (MvPolynomial.eval z).comp unliftMvPoly := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, unliftMvPoly, MvPolynomial.map_C, MvPolynomial.eval_C]
          change (φy (ι (algebraMap K A c))).down = c.down
          rw [ι.commutes, φy.commutes]; rfl
        · intro k
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, unliftMvPoly, MvPolynomial.map_X, MvPolynomial.eval_X, z]
          rfl
      exact RingHom.congr_fun hhom a
    have hz : z ∈ W := by
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero y hyU₀ (ι g)).mp hy
      intro h0
      exact hne (ULift.ext ((hφy_ι g).trans h0))
    have hz' : MvPolynomial.eval z gC ≠ 0 := hz
    let t : ℂ := (φy θ).down
    have ht : (PC.map (MvPolynomial.eval z)).eval t = 0 := by
      have h1 : (φy (P.eval₂ ι θ)).down = 0 := by simp [hP_eval]
      have h2 : (φy (P.eval₂ ι θ)).down = (PC.map (MvPolynomial.eval z)).eval t :=
        hpoly_eval z t φy hφy_ι rfl P
      exact h2.symm.trans h1
    refine ⟨z, hz, t, ht, ?_⟩
    have hφ_eq : φy = fiberHom z hz t ht := by
      ext x
      obtain ⟨N, q, hq⟩ := hS_repr x
      have hA := hval_eq z t φy hφy_ι rfl x N q hq
      have hB := hval_eq z t (fiberHom z hz t ht) (hfiberHom_ι z hz t ht)
        (hfiberHom_θ z hz t ht) x N q hq
      exact mul_left_cancel₀ (pow_ne_zero N hz') (hA.trans hB.symm)
    have hcoord_eq : D.coord y hyU₀ = D.coord (fiberPt z hz t ht)
        (complexPointOfAlgHom_mem D.hU₀_aff _) := by
      funext a
      change (φy (D.gen a)).down = (complexPointEval (fiberPt z hz t ht) D.U₀ _ (D.gen a)).down
      rw [complexPointEval_complexPointOfAlgHom, hφ_eq]
    rw [← D.fromZero_coord y hyU₀, ← D.fromZero_coord (fiberPt z hz t ht)
      (complexPointOfAlgHom_mem D.hU₀_aff _)]
    have hcongr : ∀ {w₁ w₂ : D.ι → ℂ} (h : w₁ = w₂)
        (hw₁ : ∀ j, evalMvPolyC.{u} w₁ (D.rel j) = 0)
        (hw₂ : ∀ j, evalMvPolyC.{u} w₂ (D.rel j) = 0),
        D.fromZero w₁ hw₁ = D.fromZero w₂ hw₂ := by rintro _ _ rfl _ _; rfl
    exact hcongr hcoord_eq _ _
  exact ⟨{
    s := s
    ι := ι
    hι_inj := hι_inj
    hgen_int := fun a ↦ hAS_int.isIntegral (D.gen a)
    θ := θ
    g := g
    d₁ := d₁
    P := P
    u₁ := u₁
    v₁ := v₁
    hg_ne := hg_ne
    hP_monic := hP_monic
    hPF_irr := hPF_irr
    hcopA := hcopA
    hd₁_dvd_g := hd₁_dvd_g
    da := da
    Qa := Qa
    hda_dvd_g := hda_dvd_g
    Ug := Ug
    hUg_eq := rfl
    hUg_dense := hUg_dense
    fiberPt := fiberPt
    hfiberPt_memU₀ := fun z hz t ht ↦ complexPointOfAlgHom_mem D.hU₀_aff (fiberHom z hz t ht)
    hfiberPt_memUg := hfiberPt_mem
    hfiberPt_ι := fun z hz t ht a ↦ by
      change (complexPointEval (complexPointOfAlgHom D.hU₀_aff (fiberHom z hz t ht))
        D.U₀ _ (ι a)).down = _
      rw [complexPointEval_complexPointOfAlgHom]
      exact hfiberHom_ι z hz t ht a
    hfiberPt_θ := fun z hz t ht ↦ by
      change (complexPointEval (complexPointOfAlgHom D.hU₀_aff (fiberHom z hz t ht))
        D.U₀ _ θ).down = _
      rw [complexPointEval_complexPointOfAlgHom]
      exact hfiberHom_θ z hz t ht
    hfiberPt_coord := hfiberPt_coord
    hfiberPt_surj := hfiberPt_surj }⟩

/-- **CONNECTEDNESS OF IRREDUCIBLE SMOOTH COMPLEX PROJECTIVE VARIETIES**
(`irreducible_smoothProjective_connectedSpace`):
For **EVERY** irreducible smooth complex projective variety `X / Spec ℂ` of ANY dimension `d`,
the complex analytic space `ComplexPoints toSpecC` is **CONNECTED** (`ConnectedSpace`)! -/
theorem irreducible_smoothProjective_connectedSpace {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] [IrreducibleSpace X] :
    ConnectedSpace (ComplexPoints toSpecC) := by
  classical
  have hneX : Nonempty (ComplexPoints toSpecC) := nonempty_complexPoints_of_smooth toSpecC (d := d)
  obtain ⟨x₀⟩ := id hneX
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let D := smoothProjectiveAffineDatum d e x₀
  obtain ⟨F⟩ := exists_irreducible_fiber_cover D
  exact connectedSpace_of_irreducible_fiber_cover D F.g F.d₁ F.P F.u₁ F.v₁ F.hg_ne F.hP_monic
    F.hPF_irr F.hcopA F.hd₁_dvd_g F.da F.Qa F.hda_dvd_g F.Ug F.hUg_dense F.fiberPt
    F.hfiberPt_memU₀ F.hfiberPt_coord F.hfiberPt_surj

end IrreducibleConnected

-- === SECTION 4: Irreducible Component Decomposition and Unconditional Codimension-0 Clay Hodge Conjecture ===

section UnconditionalCodimZero

/-- On ANY smooth projective scheme `X / Spec ℂ` of dimension `d`, the set of codimension-0
points `M₀ = {η : X | Order.coheight η = 0}` is finite, its closures `closure {η}` partition `X`
into pairwise disjoint clopen subsets, and each `closure {η}` is smooth of dimension `d` over
`Spec ℂ` with connected clopen complex locus `Z_η(ℂ)`! -/
lemma minimalPoints_partition_and_smooth {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    let M₀ : Set X := {η : X | Order.coheight η = (0 : ℕ∞)}
    M₀.Finite ∧
    (∀ y : X, ∃! η : X, η ∈ M₀ ∧ y ∈ closure ({η} : Set X)) ∧
    (∀ η ∈ M₀, IsClopen (closure ({η} : Set X))) ∧
    (∀ η ∈ M₀, SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η)) := by
  classical
  intro M₀
  have : IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian toSpecC
      isCompact_univ := (compactSpace_of_isProperToSpecC toSpecC).isCompact_univ }
  have : TopologicalSpace.NoetherianSpace X := inferInstance
  -- Step 1: Every `η ∈ M₀` has `closure {η} ∈ irreducibleComponents X` (injectively).
  have hcl_mem_irr : ∀ η ∈ M₀, closure ({η} : Set X) ∈ irreducibleComponents X := by
    intro η hη
    have hmax : IsMax η := Order.coheight_eq_zero.mp hη
    refine ⟨isIrreducible_singleton.closure, fun Z hZ_irr hsub ↦ ?_⟩
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ_irr.closure isClosed_closure
    have hη_cl : η ∈ closure ({ξ} : Set X) :=
      hξ.symm ▸ (subset_closure (hsub (subset_closure (Set.mem_singleton η))))
    have hle : η ≤ ξ := specializes_iff_mem_closure.mpr hη_cl
    have hEq : ξ = η := (Specializes.antisymm hle (hmax hle)).eq
    subst hEq
    exact subset_closure.trans hξ.symm.subset
  have hcl_inj : Function.Injective (fun η : X ↦ closure ({η} : Set X)) := by
    intro η₁ η₂ h
    dsimp only at h
    have h1 : η₁ ⤳ η₂ := specializes_iff_closure_subset.mpr (by rw [h])
    have h2 : η₂ ⤳ η₁ := specializes_iff_closure_subset.mpr (by rw [h])
    exact (h1.antisymm h2).eq
  have hM₀_fin : M₀.Finite :=
    NoetherianSpace.finite_irreducibleComponents.preimage hcl_inj.injOn |>.subset hcl_mem_irr
  -- Step 2: Every `y : X` lies in a UNIQUE `closure {η}` (`η ∈ M₀`) via `smooth_stalk_isDomain`!
  have huniq : ∀ y : X, ∃! η : X, η ∈ M₀ ∧ y ∈ closure ({η} : Set X) := by
    intro y
    -- Existence: `irreducibleComponent y = closure {η}` for some `η ∈ M₀`.
    obtain ⟨η, hη_gen⟩ :=
      QuasiSober.sober (isIrreducible_irreducibleComponent (x := y))
        (isClosed_irreducibleComponent (x := y))
    have hη_max : IsMax η := by
      intro ξ hle
      have hsub : irreducibleComponent y ⊆ closure ({ξ} : Set X) := by
        rw [← hη_gen]
        exact closure_minimal (Set.singleton_subset_iff.mpr
          (specializes_iff_mem_closure.mp hle)) isClosed_closure
      have heq := (irreducibleComponent_mem_irreducibleComponents y).2
        isIrreducible_singleton.closure hsub
      have hξ_mem : ξ ∈ closure ({η} : Set X) := by
        rw [hη_gen]; exact heq (subset_closure (Set.mem_singleton ξ))
      exact specializes_iff_mem_closure.mpr hξ_mem
    have hη_M₀ : η ∈ M₀ := Order.coheight_eq_zero.mpr hη_max
    have hy_cl : y ∈ closure ({η} : Set X) := hη_gen ▸ mem_irreducibleComponent
    refine ⟨η, ⟨hη_M₀, hy_cl⟩, fun η' ⟨hη'_M₀, hy_cl'⟩ ↦ ?_⟩
    -- Uniqueness: smooth affine open `V ∋ y` has integral local ring at maximal `𝔪 ≥ y`!
    obtain ⟨S_open, _, V, hV_aff, hyV, hVS, hsmV⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (n := d) (f := toSpecC) y
    have hS_top : S_open = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      have : pt = toSpecC.base y := Subsingleton.elim _ _
      rw [this]; exact hVS hyV
    have hsmV_top : RingHom.IsStandardSmoothOfRelativeDimension d
        (toSpecC.appLE ⊤ V (fun _ _ ↦ trivial)).hom := by
      revert hVS hsmV; rw [hS_top]; intro _ h; exact h
    let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let : Algebra (ULift.{u} ℂ) Γ(X, V) := sectionComplexAlg toSpecC V
    have hsmV_alg : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, V) := by
      change RingHom.IsStandardSmoothOfRelativeDimension d
        ((eTop.inv ≫ toSpecC.appLE ⊤ V (fun _ _ ↦ trivial)).hom)
      rw [CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
        eTop.symm.commRingCatIsoToRingEquiv hsmV_top
    obtain ⟨ι, σ, _, _, P, hdimP⟩ := hsmV_alg.out
    have : Algebra.FiniteType (ULift.{u} ℂ) Γ(X, V) := P.toPresentation.finiteType
    let qy : PrimeSpectrum Γ(X, V) := hV_aff.primeIdealOf ⟨y, hyV⟩
    obtain ⟨𝔪, h𝔪_max, hqy_le⟩ := Ideal.exists_le_maximal qy.asIdeal qy.isPrime.ne_top
    have : 𝔪.IsMaximal := h𝔪_max
    obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal 𝔪
    have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
    have hR_dom : IsDomain (Localization.AtPrime (RingHom.ker φ.toRingHom)) :=
      smooth_stalk_isDomain P hdimP φ
    let R := Localization.AtPrime (RingHom.ker φ.toRingHom)
    let 𝔭₀ : Ideal Γ(X, V) := (⊥ : Ideal R).comap (algebraMap Γ(X, V) R)
    have h𝔭₀_prime : 𝔭₀.IsPrime := Ideal.IsPrime.comap (algebraMap Γ(X, V) R)
    have hle_of_spec : ∀ ζ : X, y ∈ closure ({ζ} : Set X) →
        ∃ (hζV : ζ ∈ V), 𝔭₀ ≤ (hV_aff.primeIdealOf ⟨ζ, hζV⟩).asIdeal := by
      intro ζ hζ_cl
      have hspec : ζ ⤳ y := specializes_iff_mem_closure.mpr hζ_cl
      have hζV : ζ ∈ V := hspec.mem_open V.isOpen hyV
      refine ⟨hζV, fun s hs ↦ ?_⟩
      have hspecV : (⟨ζ, hζV⟩ : V) ⤳ ⟨y, hyV⟩ :=
        (V.ι.isOpenEmbedding.isInducing.specializes_iff).mp hspec
      have hζ_le_qy : (hV_aff.primeIdealOf ⟨ζ, hζV⟩).asIdeal ≤ qy.asIdeal :=
        (PrimeSpectrum.le_iff_specializes _ _).mpr (hspecV.map hV_aff.isoSpec.hom.continuous)
      have hs0 : algebraMap Γ(X, V) R s = 0 := hs
      rw [IsLocalization.map_eq_zero_iff (RingHom.ker φ.toRingHom).primeCompl R] at hs0
      obtain ⟨⟨t, ht⟩, hts⟩ := hs0
      have ht_not : t ∉ (hV_aff.primeIdealOf ⟨ζ, hζV⟩).asIdeal := fun hmem ↦
        ht (hφ.symm ▸ hqy_le (hζ_le_qy hmem))
      have hprod : t * s ∈ (hV_aff.primeIdealOf ⟨ζ, hζV⟩).asIdeal := by
        rw [hts]; exact Ideal.zero_mem _
      exact ((hV_aff.primeIdealOf ⟨ζ, hζV⟩).isPrime.mem_or_mem hprod).resolve_left ht_not
    obtain ⟨hηV, h𝔭₀_le_η⟩ := hle_of_spec η hy_cl
    obtain ⟨hη'V, h𝔭₀_le_η'⟩ := hle_of_spec η' hy_cl'
    let ξ : X := hV_aff.fromSpec ⟨𝔭₀, h𝔭₀_prime⟩
    have hspec_ξ : ∀ (ζ : X) (hζV : ζ ∈ V),
        𝔭₀ ≤ (hV_aff.primeIdealOf ⟨ζ, hζV⟩).asIdeal → ζ ≤ ξ := by
      intro ζ hζV hle
      have hspS : (⟨𝔭₀, h𝔭₀_prime⟩ : PrimeSpectrum Γ(X, V)) ⤳ hV_aff.primeIdealOf ⟨ζ, hζV⟩ :=
        (PrimeSpectrum.le_iff_specializes _ _).mp hle
      have hspX := hspS.map hV_aff.fromSpec.continuous
      rwa [hV_aff.fromSpec_primeIdealOf] at hspX
    have hη_eq : ξ = η :=
      (Specializes.antisymm (hspec_ξ η hηV h𝔭₀_le_η)
        ((Order.coheight_eq_zero.mp hη_M₀) (hspec_ξ η hηV h𝔭₀_le_η))).eq
    have hη'_eq : ξ = η' :=
      (Specializes.antisymm (hspec_ξ η' hη'V h𝔭₀_le_η')
        ((Order.coheight_eq_zero.mp hη'_M₀) (hspec_ξ η' hη'V h𝔭₀_le_η'))).eq
    exact hη'_eq.symm.trans hη_eq
  -- Step 3: Each `closure {η}` (`η ∈ M₀`) is clopen in `X`!
  have hclopen : ∀ η ∈ M₀, IsClopen (closure ({η} : Set X)) := by
    intro η hη
    refine ⟨isClosed_closure, ?_⟩
    have hcompl : closure ({η} : Set X) =
        (⋃ η' ∈ (hM₀_fin.toFinset.erase η), closure ({η'} : Set X))ᶜ := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Set.Finite.mem_toFinset]
      constructor
      · rintro hy ⟨η', ⟨hne, hη'M₀⟩, hy'⟩
        exact hne ((huniq y).unique ⟨hη'M₀, hy'⟩ ⟨hη, hy⟩)
      · intro hnot
        obtain ⟨η', ⟨hη'M₀, hy'⟩, _⟩ := huniq y
        by_cases hEq : η' = η
        · exact hEq ▸ hy'
        · exact (hnot ⟨η', ⟨hEq, hη'M₀⟩, hy'⟩).elim
    rw [hcompl]
    exact (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
  -- Step 4: Each `subvarietyScheme η` (`η ∈ M₀`) is smooth of relative dimension `d` over `Spec ℂ`!
  have hsmooth : ∀ η ∈ M₀, SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η) := by
    intro η hη
    let Uη : X.Opens := ⟨closure ({η} : Set X), (hclopen η hη).2⟩
    refine ⟨fun z ↦ ?_⟩
    let y : X := subvarietyIncl η z
    have hyUη : y ∈ Uη := by
      change subvarietyIncl η z ∈ closure {η}
      rw [← range_subvarietyIncl η]; exact Set.mem_range_self z
    obtain ⟨S_open, _, V, hV_aff, hyV, hVS, hsmV⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (n := d) (f := toSpecC) y
    have hS_top : S_open = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      have : pt = toSpecC.base y := Subsingleton.elim _ _
      rw [this]; exact hVS hyV
    have hV_top : V ≤ toSpecC ⁻¹ᵁ ⊤ := by simp
    have hsmV_top : RingHom.IsStandardSmoothOfRelativeDimension d
        (toSpecC.appLE ⊤ V hV_top).hom := by
      revert hVS hsmV; rw [hS_top]; intro _ h; exact h
    obtain ⟨f, hWf_le, hyWf⟩ := hV_aff.exists_basicOpen_le (V := Uη) ⟨y, hyUη⟩ hyV
    let W : X.Opens := X.basicOpen f
    have hW_aff : IsAffineOpen W := hV_aff.basicOpen f
    let W_aff : X.affineOpens := ⟨W, hW_aff⟩
    have hW_le_V : W ≤ V := X.basicOpen_le f
    have hW_top : W ≤ toSpecC ⁻¹ᵁ ⊤ := by simp
    have hsm_res : RingHom.IsStandardSmoothOfRelativeDimension 0
        (X.presheaf.map (homOfLE hW_le_V).op).hom := by
      have : IsLocalization.Away f Γ(X, W) := hV_aff.isLocalization_basicOpen f
      let : Algebra Γ(X, V) Γ(X, W) := (X.presheaf.map (homOfLE hW_le_V).op).hom.toAlgebra
      exact RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway f
    have hsmW_top : RingHom.IsStandardSmoothOfRelativeDimension d
        (toSpecC.appLE ⊤ W hW_top).hom := by
      have hfac : (toSpecC.appLE ⊤ W hW_top).hom =
          (X.presheaf.map (homOfLE hW_le_V).op).hom.comp
            (toSpecC.appLE ⊤ V hV_top).hom := by
        rw [← CommRingCat.hom_comp]
        exact (congrArg CommRingCat.Hom.hom
          (Scheme.Hom.appLE_map toSpecC hV_top (homOfLE hW_le_V).op)).symm
      rw [hfac, ← zero_add d]
      exact hsm_res.comp hsmV_top
    let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let : Algebra (ULift.{u} ℂ) Γ(X, W) := sectionComplexAlg toSpecC W
    have hsmW_alg : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, W) := by
      change RingHom.IsStandardSmoothOfRelativeDimension d
        ((eTop.inv ≫ toSpecC.appLE ⊤ W hW_top).hom)
      rw [CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
        eTop.symm.commRingCatIsoToRingEquiv hsmW_top
    have hW_red : _root_.IsReduced Γ(X, W) := isReduced_of_isStandardSmooth (d := d)
    have hideal_bot : (subvarietyIdeal η).ideal W_aff = ⊥ := by
      dsimp only [subvarietyIdeal]
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal, eq_bot_iff]
      intro x hx
      rw [PrimeSpectrum.mem_vanishingIdeal] at hx
      have hx_nil : x ∈ nilradical Γ(X, W) := by
        rw [nilradical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun P hP ↦ ?_
        have hmem : (⟨P, hP⟩ : PrimeSpectrum Γ(X, W)) ∈
            hW_aff.fromSpec ⁻¹' (subvarietyClosed η : Set X) := by
          change hW_aff.fromSpec ⟨P, hP⟩ ∈ closure {η}
          have hpW : hW_aff.fromSpec ⟨P, hP⟩ ∈ (W : Set X) := by
            rw [← hW_aff.range_fromSpec]; exact Set.mem_range_self _
          exact hWf_le hpW
        exact hx ⟨P, hP⟩ hmem
      rw [nilradical_eq_zero] at hx_nil
      exact hx_nil
    let WZ : (subvarietyScheme η).Opens := subvarietyIncl η ⁻¹ᵁ W
    have hWZ_aff : IsAffineOpen WZ := hW_aff.preimage (subvarietyIncl η)
    have hWZ_top : WZ ≤ (subvarietyToSpecC toSpecC η) ⁻¹ᵁ ⊤ := by simp
    have hzWZ : z ∈ WZ := hyWf
    refine ⟨⊤, isAffineOpen_top _, WZ, hWZ_aff, hzWZ, hWZ_top, ?_⟩
    let isoQ := (subvarietyIdeal η).subschemeObjIso W_aff
    have hcomp_app : (subvarietyToSpecC toSpecC η).appLE ⊤ WZ hWZ_top =
        toSpecC.appLE ⊤ W hW_top ≫ (subvarietyIncl η).app W := by
      simp only [subvarietyToSpecC, Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
      rw [Scheme.Hom.naturality]
      rfl
    have hsub_app : (subvarietyIncl η).app W =
        CommRingCat.ofHom (Ideal.Quotient.mk ((subvarietyIdeal η).ideal W_aff)) ≫ isoQ.inv :=
      (subvarietyIdeal η).subschemeι_app W_aff
    let eBot : Γ(X, W) ≃+* Γ(X, W) ⧸ (subvarietyIdeal η).ideal W_aff :=
      (RingEquiv.quotientBot Γ(X, W)).symm.trans (Ideal.quotEquivOfEq hideal_bot.symm)
    have heBot_apply : ∀ x : Γ(X, W),
        eBot x = Ideal.Quotient.mk ((subvarietyIdeal η).ideal W_aff) x := fun _ ↦ rfl
    let eTot : Γ(X, W) ≃+* Γ(subvarietyScheme η, WZ) :=
      eBot.trans isoQ.symm.commRingCatIsoToRingEquiv
    have hhom_eq : ((subvarietyToSpecC toSpecC η).appLE ⊤ WZ hWZ_top).hom =
        eTot.toRingHom.comp (toSpecC.appLE ⊤ W hW_top).hom := by
      rw [hcomp_app, hsub_app, CommRingCat.hom_comp, CommRingCat.hom_comp]
      ext c
      change isoQ.inv.hom (Ideal.Quotient.mk _ _) =
        isoQ.inv.hom (eBot ((toSpecC.appLE ⊤ W hW_top).hom c))
      rw [heBot_apply]
    rw [hhom_eq]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ eTot hsmW_top
  exact ⟨hM₀_fin, huniq, hclopen, hsmooth⟩

/-- Multiply any `C^∞` `k`-form on `M` by the indicator function of a clopen subset `U ⊆ M`. -/
private def clopenMulForm {d k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (U : Set M) (hU : IsClopen U) (α : CInfDifferentialForm d M k) :
    CInfDifferentialForm d M k where
  inChart e he w := by
    classical
    exact if w ∈ e.target ∧ e.symm w ∈ U then α.inChart e he w else 0
  zero_outside e he w hw := by
    classical
    simp [hw]
  contDiffOn e he w hw := by
    classical
    by_cases hy : e.symm w ∈ U
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
        e.isOpen_inter_preimage_symm hU.2
      have hev : (fun z ↦ if z ∈ e.target ∧ e.symm z ∈ U then α.inChart e he z else 0) =ᶠ[𝓝 w]
          α.inChart e he := by
        filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
        have hzU : e.symm z ∈ U := hz.2
        simp [hz.1, hzU]
      exact (((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Uᶜ) :=
        e.isOpen_inter_preimage_symm hU.1.isOpen_compl
      have hev : (fun z ↦ if z ∈ e.target ∧ e.symm z ∈ U then α.inChart e he z else 0) =ᶠ[𝓝 w]
          fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
        have hnz : e.symm z ∉ U := hz.2
        simp [hnz]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    classical
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    by_cases hy : e₁.symm w ∈ U
    · simp only [hw1, hw2, hsym, hy, and_self, ↓reduceIte]
      exact α.pullback_compat e₁ he₁ e₂ he₂ w hw
    · simp only [hw1, hw2, hsym, hy, and_false, ↓reduceIte]
      ext v; simp

/-- **UNCONDITIONAL OFFICIAL CLAY HODGE CONJECTURE AT CODIMENSION `p = 0`**:
For **EVERY** smooth complex projective variety `X / Spec ℂ` of ANY dimension `d` (including
disconnected or empty varieties!), `SatisfiesClayHodgeConjectureAt d toSpecC 0` holds
unconditionally! -/
theorem satisfiesClayHodgeConjectureAt_zero_unconditional {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    SatisfiesClayHodgeConjectureAt d toSpecC 0 := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  let M₀ : Set X := {η : X | Order.coheight η = (0 : ℕ∞)}
  obtain ⟨hM₀_fin, huniq, hclopen_X, hsmooth_Z⟩ :=
    minimalPoints_partition_and_smooth (d := d) (toSpecC := toSpecC)
  let S₀ : Finset X := hM₀_fin.toFinset
  have hS₀_mem : ∀ η : X, η ∈ S₀ ↔ Order.coheight η = (0 : ℕ∞) := fun η ↦
    hM₀_fin.mem_toFinset
  -- Each `Z_η(ℂ) = subvarietyComplexPoints toSpecC η` is clopen and CONNECTED in `M`!
  have hZ_clopen : ∀ η ∈ S₀, IsClopen (subvarietyComplexPoints toSpecC η) := by
    intro η hη
    rw [subvarietyComplexPoints_eq_preimage]
    have hcl := hclopen_X η ((hS₀_mem η).mp hη)
    exact ⟨hcl.1.preimage (continuous_toSchemePoint_of_isProjective toSpecC),
      hcl.2.preimage (continuous_toSchemePoint_of_isProjective toSpecC)⟩
  have hZ_conn : ∀ η ∈ S₀, IsConnected (subvarietyComplexPoints toSpecC η) := by
    intro η hη
    have : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η) :=
      hsmooth_Z η ((hS₀_mem η).mp hη)
    have : ConnectedSpace (ComplexPoints (subvarietyToSpecC toSpecC η)) :=
      irreducible_smoothProjective_connectedSpace d (subvarietyToSpecC toSpecC η)
    have hcont : Continuous
        (ComplexPoints.map (toSpecX := subvarietyToSpecC toSpecC η) (toSpecY := toSpecC)
          (subvarietyIncl η) rfl) :=
      continuous_map_of_isProjective (toSpecX := subvarietyToSpecC toSpecC η) (toSpecY := toSpecC)
        (subvarietyIncl η) rfl
    have h1 := (isConnected_univ (α := ComplexPoints (subvarietyToSpecC toSpecC η))).image _
      hcont.continuousOn
    rwa [Set.image_univ] at h1
  have hM_part : ∀ x : M, ∃! η ∈ S₀, x ∈ subvarietyComplexPoints toSpecC η := by
    intro x
    obtain ⟨η, ⟨hη_M₀, hx_cl⟩, hη_uniq⟩ := huniq x.toSchemePoint
    refine ⟨η, ⟨(hS₀_mem η).mpr hη_M₀,
      (subvarietyComplexPoints_eq_preimage toSpecC η).symm ▸ hx_cl⟩,
      fun η' ⟨hη'S, hx'⟩ ↦ ?_⟩
    rw [subvarietyComplexPoints_eq_preimage] at hx'
    exact hη_uniq η' ⟨(hS₀_mem η').mp hη'S, hx'⟩
  -- Step 1: Bound `Module.finrank ℂ (CInfDeRhamCohomology d M 0) ≤ S₀.card`!
  let indForm (η : S₀) : CInfDifferentialForm d M 0 :=
    clopenMulForm (subvarietyComplexPoints toSpecC η.val) (hZ_clopen η.val η.prop)
      ((globalUnitZeroForm d M).toCInf 0)
  have hindForm_cl : ∀ η : S₀, cinfExtDeriv d M 0 (indForm η) = 0 := by
    intro η
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [cinfExtDeriv_inChart_of_mem _ e he hw]
      have hcl := hZ_clopen η.val η.prop
      by_cases hy : e.symm w ∈ subvarietyComplexPoints toSpecC η.val
      · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' subvarietyComplexPoints toSpecC η.val) :=
          e.isOpen_inter_preimage_symm hcl.2
        have hev : (indForm η).inChart e he =ᶠ[𝓝 w]
            fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) := by
          filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
          change (if z ∈ e.target ∧ e.symm z ∈ subvarietyComplexPoints toSpecC η.val then
            (if z ∈ e.target then
              ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0)
            else 0) = _
          have hzZ : e.symm z ∈ subvarietyComplexPoints toSpecC η.val := hz.2
          simp [hz.1, hzZ]
        rw [hev.extDeriv_eq]; ext v
        rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, fderiv_const_apply]
        simp
      · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (subvarietyComplexPoints toSpecC η.val)ᶜ) :=
          e.isOpen_inter_preimage_symm hcl.1.isOpen_compl
        have hev : (indForm η).inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
          filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
          have hnz : e.symm z ∉ subvarietyComplexPoints toSpecC η.val := hz.2
          change (if z ∈ e.target ∧ e.symm z ∈ subvarietyComplexPoints toSpecC η.val
            then _ else 0) = 0
          simp [hnz]
        rw [hev.extDeriv_eq]; ext v
        rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, fderiv_const_apply]
        simp
    · rw [(cinfExtDeriv d M 0 (indForm η)).zero_outside e he w hw]; rfl
  let indClass : S₀ → CInfDeRhamCohomology d M 0 :=
    fun η ↦ cinfDeRhamClass (indForm η) (hindForm_cl η)
  have hind_span : Submodule.span ℂ (Set.range indClass) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨⟨f, hf_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let val : M → ℂ := fun x ↦
      f.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x)
        (chartAt (Fin d → ℂ) x x) Fin.elim0
    have hval_chart : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) M) {w : Fin d → ℂ},
        w ∈ e.target → f.inChart e he w Fin.elim0 = val (e.symm w) := by
      intro e he w hw
      let x := e.symm w
      let e0 := chartAt (Fin d → ℂ) x
      have hcomp := congrArg (fun F ↦ F Fin.elim0)
        (f.pullback_compat e he e0 (chart_mem_atlas (Fin d → ℂ) x) w
          ⟨hw, mem_chart_source (Fin d → ℂ) x⟩)
      rw [← hcomp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      change f.inChart e0 (chart_mem_atlas (Fin d → ℂ) x) (e0 x) _ =
        f.inChart e0 (chart_mem_atlas (Fin d → ℂ) x) (e0 x) Fin.elim0
      congr 1; exact Subsingleton.elim _ _
    have hval_loc : IsLocallyConstant val := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      let e := chartAt (Fin d → ℂ) x
      have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp e.open_target (e x) (e.map_source (mem_chart_source _ x))
      have hconst_ball : ∀ w ∈ Metric.ball (e x) r,
          f.inChart e he w Fin.elim0 = f.inChart e he (e x) Fin.elim0 := fun w hw ↦ by
        let g : (Fin d → ℂ) → ℂ := fun t ↦ f.inChart e he t Fin.elim0
        have hg_diff : ∀ t ∈ Metric.ball (e x) r,
            DifferentiableWithinAt ℝ g (Metric.ball (e x) r) t := fun t ht ↦
          ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            (Fin.elim0 : Fin 0 → Fin d → ℂ) |>.contDiff.comp_contDiffOn
              (f.contDiffOn e he)).contDiffAt
            (e.open_target.mem_nhds (hr_sub ht))).differentiableAt
              (by simp) |>.differentiableWithinAt
        have hg_fd0 : ∀ t ∈ Metric.ball (e x) r,
            fderivWithin ℝ g (Metric.ball (e x) r) t = 0 := fun t ht ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ht]; ext u
          have hdf0 : (cinfExtDeriv d M 0 f).inChart e he t = 0 := by rw [hf_cl]; rfl
          rw [cinfExtDeriv_inChart_of_mem f e he (hr_sub ht)] at hdf0
          have h1 := congrArg (fun F ↦ F ![u]) hdf0
          dsimp only [extDeriv] at h1
          rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h1
          have hfd_f : DifferentiableAt ℝ (f.inChart e he) t :=
            ((f.contDiffOn e he).contDiffAt
              (e.open_target.mem_nhds (hr_sub ht))).differentiableAt (by simp)
          have hfd_g : fderiv ℝ g t u = fderiv ℝ (f.inChart e he) t u Fin.elim0 := by
            rw [show g = (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                (Fin.elim0 : Fin 0 → Fin d → ℂ)) ∘ f.inChart e he from rfl,
              fderiv_comp t (ContinuousLinearMap.differentiableAt _) hfd_f]
            simp
          rw [hfd_g]
          have h1' : fderiv ℝ (f.inChart e he) t u ![] = 0 := by simpa using h1
          rwa [show (![] : Fin 0 → Fin d → ℂ) = Fin.elim0 from Subsingleton.elim _ _] at h1'
        exact (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero hg_diff hg_fd0
          hw (Metric.mem_ball_self hr_pos)
      have hnbhd : e.source ∩ e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
        (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨mem_chart_source _ x, Metric.mem_ball_self hr_pos⟩
      filter_upwards [hnbhd] with y hy
      have h1 := hval_chart e he (e.map_source hy.1)
      rw [e.left_inv hy.1] at h1
      rw [← h1, hconst_ball (e y) hy.2]
    let ptZ : S₀ → M := fun η ↦ (hZ_conn η.val η.prop).nonempty.choose
    have hptZ_mem : ∀ η : S₀, ptZ η ∈ subvarietyComplexPoints toSpecC η.val :=
      fun η ↦ (hZ_conn η.val η.prop).nonempty.choose_spec
    have hval_const : ∀ (η : S₀) (x : M), x ∈ subvarietyComplexPoints toSpecC η.val →
        val x = val (ptZ η) := fun η x hx ↦
      hval_loc.apply_eq_of_isPreconnected (hZ_conn η.val η.prop).isPreconnected hx (hptZ_mem η)
    have hf_eq_sum : f = ∑ η : S₀, val (ptZ η) • indForm η := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · ext v
        have hv : v = Fin.elim0 := Subsingleton.elim _ _
        subst hv
        rw [hval_chart e he hw]
        have hsum_in : (∑ η : S₀, val (ptZ η) • indForm η).inChart e he w Fin.elim0 =
            ∑ η : S₀, val (ptZ η) * ((indForm η).inChart e he w Fin.elim0) := by
          have hfin : ∀ (T : Finset S₀),
              (∑ η ∈ T, val (ptZ η) • indForm η).inChart e he w Fin.elim0 =
                ∑ η ∈ T, val (ptZ η) * ((indForm η).inChart e he w Fin.elim0) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change (val (ptZ a) • indForm a).inChart e he w Fin.elim0 +
                (∑ η ∈ t, val (ptZ η) • indForm η).inChart e he w Fin.elim0 = _
              rw [ih]; rfl
          exact hfin Finset.univ
        rw [hsum_in]
        obtain ⟨η₀, ⟨hη₀S, hxη₀⟩, hη₀_uniq⟩ := hM_part (e.symm w)
        rw [Finset.sum_eq_single (⟨η₀, hη₀S⟩ : S₀)]
        · rw [hval_const ⟨η₀, hη₀S⟩ (e.symm w) hxη₀]
          change val (ptZ ⟨η₀, hη₀S⟩) = val (ptZ ⟨η₀, hη₀S⟩) *
            (if w ∈ e.target ∧ e.symm w ∈ subvarietyComplexPoints toSpecC η₀ then
              (if w ∈ e.target then
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) else 0)
              else 0) Fin.elim0
          simp [hw, hxη₀]
        · intro η _ hne
          have hnot : e.symm w ∉ subvarietyComplexPoints toSpecC η.val := fun hmem ↦
            hne (Subtype.ext (hη₀_uniq η.val ⟨η.prop, hmem⟩))
          have h0 : (indForm η).inChart e he w = 0 := by
            change (if w ∈ e.target ∧ e.symm w ∈ subvarietyComplexPoints toSpecC η.val then
              ((globalUnitZeroForm d M).toCInf 0).inChart e he w else 0) = 0
            simp [hnot]
          rw [h0]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [f.zero_outside e he w hw, (∑ η : S₀, val (ptZ η) • indForm η).zero_outside e he w hw]
    have hmk_eq : (Submodule.Quotient.mk ⟨f, hf_cl⟩ : CInfDeRhamCohomology d M 0) =
        ∑ η : S₀, val (ptZ η) • indClass η := by
      let qMap := Submodule.mkQ (CInfExactForms d M 0)
      have h1 : ∑ η : S₀, val (ptZ η) • indClass η =
          qMap (∑ η : S₀, val (ptZ η) •
            (⟨indForm η, LinearMap.mem_ker.mpr (hindForm_cl η)⟩ : CInfClosedForms d M 0)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [map_smul]; rfl
      rw [h1]
      change qMap ⟨f, hf_cl⟩ = qMap _
      congr 1; apply Subtype.ext
      change f = (∑ η : S₀, val (ptZ η) •
        (⟨indForm η, LinearMap.mem_ker.mpr (hindForm_cl η)⟩ : CInfClosedForms d M 0)).val
      simp [hf_eq_sum]
    rw [hmk_eq]
    exact Submodule.sum_mem _ fun η _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)
  have hfin_C : Module.finrank ℂ (CInfDeRhamCohomology d M 0) ≤ S₀.card := by
    have hsurj : Function.Surjective (Fintype.linearCombination ℂ indClass) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hind_span]
    calc Module.finrank ℂ (CInfDeRhamCohomology d M 0)
        ≤ Module.finrank ℂ (S₀ → ℂ) := LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = Fintype.card S₀ := Module.finrank_pi ℂ
      _ = S₀.card := Fintype.card_coe S₀
  -- Step 2: Linear independence of `{cl_0([Z_η]) | η ∈ S₀}` over `ℚ` via clopen-localized pairing!
  let cl0 : S₀ → RationalSingularCohomology (TopCat.of M) 0 := fun η ↦
    irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η.val ((hS₀_mem η.val).mp η.prop)
  have hcl0_li : LinearIndependent ℚ cl0 := by
    rw [Fintype.linearIndependent_iff]
    intro q hsum η₀
    have hne0 : cl0 η₀ ≠ 0 :=
      irreducibleCycleClass_ne_zero (d := d) (p := 0) (toSpecC := toSpecC) η₀.val
        ((hS₀_mem η₀.val).mp η₀.prop)
    let x₀ : CInfDeRhamCohomology d M 0 :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
        (complexificationMap _ (cl0 η₀))
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hcx : complexificationMap _ (cl0 η₀) = 0 :=
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm.injective
          (h0.trans (map_zero _).symm)
      exact hne0 (complexificationMap_injective _ (hcx.trans (map_zero _).symm))
    have hpair_ne : deRhamPoincarePairing d M (Nat.zero_le (2 * d)) x₀ ≠ 0 := by
      intro h0
      exact hx₀_ne (cinfDeRhamPoincarePairing_nondegenerate (Nat.zero_le (2 * d))
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
        (h0.trans (map_zero _).symm))
    obtain ⟨y_dR, hy_ne⟩ : ∃ y_dR : CInfDeRhamCohomology d M (2 * d - 0),
        deRhamPoincarePairing d M (Nat.zero_le (2 * d)) x₀ y_dR ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpair_ne (LinearMap.ext hall)
    obtain ⟨⟨ω_top, hω_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y_dR
    let ω₀ : CInfDifferentialForm d M (2 * d - 0) :=
      clopenMulForm (subvarietyComplexPoints toSpecC η₀.val) (hZ_clopen η₀.val η₀.prop) ω_top
    have hω₀_cl : cinfExtDeriv d M (2 * d - 0) ω₀ = 0 :=
      cinfDifferentialForm_eq_zero_of_gt (by omega : 2 * d < 2 * d - 0 + 1) _
    -- Evaluate `deRhamPoincarePairing` of `cl0 η` against `[ω₀]` via cycle-class integral!
    have hpair_η : ∀ η : S₀,
        deRhamPoincarePairing d M (Nat.zero_le (2 * d))
          ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
            (complexificationMap _ (cl0 η)))
          (cinfDeRhamClass ω₀ hω₀_cl) =
        if η = η₀ then
          deRhamPoincarePairing d M (Nat.zero_le (2 * d)) x₀ (cinfDeRhamClass ω_top hω_cl)
        else 0 := by
      intro η
      have hη_coh : Order.coheight η.val = ((0 : ℕ) : ℕ∞) := (hS₀_mem η.val).mp η.prop
      let _ := subvarietySmoothChartedSpace d 0 toSpecC η.val hη_coh
      let _ := subvarietySmoothIsManifold d 0 toSpecC η.val hη_coh
      let _ := isManifold_real_infty (d - 0)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val)
      rw [irreducibleCycleClass_pairing_eq_integral (d := d) (p := 0) (toSpecC := toSpecC)
        η.val hη_coh ω₀ hω₀_cl]
      by_cases hEq : η = η₀
      · subst hEq
        simp only [↓reduceIte]
        rw [irreducibleCycleClass_pairing_eq_integral (d := d) (p := 0) (toSpecC := toSpecC)
          η.val hη_coh ω_top hω_cl]
        congr 1
        apply RealCInfForm.ext; intro c hc w
        by_cases hw : w ∈ c.target
        · let ιG := subvarietySmoothGlobalInclusion (d := d) (p := 0) (toSpecC := toSpecC)
            η.val hη_coh
          let eX := chartAt (Fin d → ℂ) (c.symm w).val
          have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
          have hyX : ιG.toFun (c.symm w) ∈ eX.source := mem_chart_source _ _
          dsimp only [subvarietySmoothPullbackForm]
          rw [realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX,
            realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX,
            realCInfCastDeg_inChart, realCInfCastDeg_inChart]
          congr 2
          change ω₀.inChart eX heX (eX (c.symm w).val) = ω_top.inChart eX heX (eX (c.symm w).val)
          have hmt : eX (c.symm w).val ∈ eX.target := eX.map_source hyX
          have hsym : eX.symm (eX (c.symm w).val) = (c.symm w).val := eX.left_inv hyX
          have hmemZ : (c.symm w).val ∈ subvarietyComplexPoints toSpecC η.val := (c.symm w).prop.1
          change (if eX (c.symm w).val ∈ eX.target ∧
              eX.symm (eX (c.symm w).val) ∈ subvarietyComplexPoints toSpecC η.val then
              ω_top.inChart eX heX (eX (c.symm w).val) else 0) = _
          simp [hmt, hsym, hmemZ]
        · rw [(subvarietySmoothPullbackForm _ _ _ _).zero_outside c hc w hw,
            (subvarietySmoothPullbackForm _ _ _ _).zero_outside c hc w hw]
      · simp only [hEq, ↓reduceIte]
        have hpb0 : subvarietySmoothPullbackForm η.val hη_coh (2 * (d - 0))
            (realCInfCastDeg (by omega : 2 * d - 2 * 0 = 2 * (d - 0))
              (cinfFormEquivReal d M (2 * d - 2 * 0) ω₀)) = 0 := by
          apply RealCInfForm.ext; intro c hc w
          by_cases hw : w ∈ c.target
          · let ιG := subvarietySmoothGlobalInclusion (d := d) (p := 0) (toSpecC := toSpecC)
              η.val hη_coh
            let eX := chartAt (Fin d → ℂ) (c.symm w).val
            have heX : eX ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
            have hyX : ιG.toFun (c.symm w) ∈ eX.source := mem_chart_source _ _
            dsimp only [subvarietySmoothPullbackForm]
            rw [realCInfPullbackForm_inChart_of_mem ιG _ hc heX hw hyX, realCInfCastDeg_inChart]
            have hsym : eX.symm (eX (c.symm w).val) = (c.symm w).val := eX.left_inv hyX
            have hnotZ₀ : (c.symm w).val ∉ subvarietyComplexPoints toSpecC η₀.val := fun hmem ↦
              hEq (Subtype.ext ((hM_part (c.symm w).val).unique ⟨η.prop, (c.symm w).prop.1⟩
                ⟨η₀.prop, hmem⟩))
            have hω0_pt : ω₀.inChart eX heX (eX (c.symm w).val) = 0 := by
              change (if eX (c.symm w).val ∈ eX.target ∧
                eX.symm (eX (c.symm w).val) ∈ subvarietyComplexPoints toSpecC η₀.val then _
                else 0) = 0
              simp [hsym, hnotZ₀]
            change (altDomCast _ (ω₀.inChart eX heX (eX (c.symm w).val))).compContinuousLinearMap _
              = 0
            rw [hω0_pt]
            ext v; simp
          · rw [(subvarietySmoothPullbackForm _ _ _ _).zero_outside c hc w hw]; rfl
        rw [hpb0]
        let P := canonicalSubvarietyChartPartition d 0 toSpecC η.val hη_coh
        have hz : ∀ j : P.idx, subvarietyChartTermInt P j
            (0 : RealCInfForm (Fin (d - 0) → ℂ)
              (subvarietySmoothComplexPoints (toSpecC := toSpecC) η.val) (2 * (d - 0))) = 0 :=
          fun j ↦ by
            dsimp only [subvarietyChartTermInt]
            refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
            change _ * (0 : ℂ) = 0; ring
        change ∑' j : P.idx, subvarietyChartTermInt P j 0 = 0
        rw [show (fun j : P.idx ↦ subvarietyChartTermInt P j 0) = fun _ ↦ (0 : ℂ) from funext hz,
          tsum_zero]
    -- Pair `hsum` with `[ω₀]` to kill all `η ≠ η₀` and force `q η₀ = 0`!
    have h0_pair : deRhamPoincarePairing d M (Nat.zero_le (2 * d))
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
          (complexificationMap _ (∑ η : S₀, q η • cl0 η)))
        (cinfDeRhamClass ω₀ hω₀_cl) = 0 := by
      rw [hsum, map_zero, map_zero, map_zero, LinearMap.zero_apply]
    have hsum_pair : deRhamPoincarePairing d M (Nat.zero_le (2 * d))
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
          (complexificationMap _ (∑ η : S₀, q η • cl0 η)))
        (cinfDeRhamClass ω₀ hω₀_cl) =
        ((q η₀ : ℚ) : ℂ) *
          deRhamPoincarePairing d M (Nat.zero_le (2 * d)) x₀ (cinfDeRhamClass ω_top hω_cl) := by
      have hsm : ∀ (r : ℚ) (v : RationalSingularCohomology (TopCat.of M) 0),
          complexificationMap _ (r • v) = ((r : ℚ) : ℂ) • complexificationMap _ v := fun r v ↦ by
        change (1 : ℂ) ⊗ₜ[ℚ] (r • v) = ((r : ℚ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Rat.smul_def, smul_eq_mul]
      rw [map_sum, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single η₀]
      · rw [hsm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair_η η₀]
        simp
      · intro η _ hne
        rw [hsm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair_η η]
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_pair] at h0_pair
    have hqC0 : ((q η₀ : ℚ) : ℂ) = 0 := (mul_eq_zero.mp h0_pair).resolve_right hy_ne
    exact Rat.cast_injective (α := ℂ) (hqC0.trans Rat.cast_zero.symm)
  -- Step 3: Dimension counting `S₀.card = finrank_ℚ span(cl0) ≤ finrank_ℚ H^0 ≤ S₀.card`!
  have _ := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) 0
  have hfin_Q : Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) ≤ S₀.card := by
    have heq1 : Module.finrank ℂ (CInfDeRhamCohomology d M 0) =
        Module.finrank ℂ (Complexification (RationalSingularCohomology (TopCat.of M) 0)) :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).finrank_eq
    have heq2 : Module.finrank ℂ (Complexification (RationalSingularCohomology (TopCat.of M) 0)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) := by
      let b := Module.finBasis ℚ (RationalSingularCohomology (TopCat.of M) 0)
      exact (Module.finrank_eq_card_basis (b.baseChange ℂ)).trans (Fintype.card_fin _)
    omega
  have hspan_top : Submodule.span ℚ (Set.range cl0) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range cl0)) = S₀.card := by
        rw [finrank_span_eq_card hcl0_li, Fintype.card_coe]
      have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range cl0)) ≤
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) :=
        Submodule.finrank_le _
      omega)
  refine satisfiesClayHodgeConjectureAt_of_span_generators d toSpecC 0 (Set.range cl0)
    (by rw [hspan_top]; exact le_top) ?_
  rintro _ ⟨η, rfl⟩
  refine ⟨singleCodimCycle η.val ((hS₀_mem η.val).mp η.prop) 1, ?_⟩
  have hsing := smoothProjective_canonicalCycleClassMap_single (d := d) (toSpecC := toSpecC)
    η.val ((hS₀_mem η.val).mp η.prop) 1
  rw [one_smul] at hsing
  exact hsing

end UnconditionalCodimZero

end HodgeConjecture.Cohomology
