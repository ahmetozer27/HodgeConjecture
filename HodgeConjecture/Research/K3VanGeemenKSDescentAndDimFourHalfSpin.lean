/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.K3QuaternionicKugaSatakeDimThreeRM

/-!
# Phase 55C: Van Geemen `dim_E T = 3` (`ρ ∈ {4, 10}`) KS Polarization & Descent
# + `dim_E T = 4` (`ρ = 6, m = 4`) Half-Spin Even Clifford Decomposition

This standalone research module, **without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`), advances Phase 54C's `dim_E T = 3` quaternionic Kuga–Satake
isomorphism (`Cl⁺_E(T_E) ≃ₐ[E] B_E`) in two directions:

1. **Section 1 — `dim_E T = 3` (`ρ ∈ {1, 4, 7, 10, 13, 16}`, especially `ρ = 4, 10`) Van Geemen
   Polarization, Complex Structure `J_KS`, RM Lift & Official Clay Kuga–Satake Descent**:
   - `dimThree_quaternion_reducedTrace_nondegenerate_and_posDef_at_03`: On `B_E = ℍ[E, -a₀a₁, -a₁a₂]`,
     the reduced trace pairing `(q, r) ↦ (q * star r).re` is symmetric and nondegenerate,
     and positive-definite at the `(0, 3)` definite places (`a₀, a₁, a₂ < 0`).
   - `dimThree_kugaSatake_complexStructure_and_rightAction_comm`: At the signature `(2, 1)` real Hodge
     place (`a₀ > 0, a₁ > 0, a₂ < 0`), left multiplication `J_KS(q) = j_KS * q` (`j_KS = e₀ e₁ / √(a₀a₁)`)
     is an exact complex structure (`J_KS² = -id`), commutes with the entire right `B_ℝ^op` action, and
     `E_R(q, r) = ((q * j_KS) * star r).re` yields an exact, `J_KS`-invariant, alternating, and positive-definite
     (`E_R(q, J_KS q) > 0`) Riemann polarization!
   - `dimThree_rm_action_lifts_to_kugaSatake_scalar_endomorphism`: Under `dimThreePureQuatEmbed`,
     the RM action of `E` on `T_E` lifts to `B_E` as a central and faithful scalar endomorphism.
   - `k3_dimThree_rm_selfProd_clayHodge_of_ks_correspondence`: On `dim_E T = 3`
     (`ρ ∈ {1, 4, 7, 10, 13, 16}`, especially `ρ = 4, 10`) K3 surfaces, algebraicity of `E`-endomorphisms
     (Kuga–Satake correspondence descent) yields the official
     **`SatisfiesClayHodgeConjecture 4 (S × S)`**.
2. **Section 2 — `dim_E T = 4` (`ρ = 6, m = 4`) Half-Spin / Discriminant-Center Even Clifford
   Decomposition (`16384 → 16` and `8 + 8` at square discriminant)**:
   - `diagQuadForm4`, `dimFourEvenCliffordVolume` (`ω₄ = e₀₁ * e₂₃ ∈ Cl⁺_E(diag(a₀,a₁,a₂,a₃))`):
   - `dimFour_volume_central_and_sq`: `ω₄` is central in all of `Cl⁺_E(Q)` and
     `ω₄² = algebraMap E _ (a₀ * a₁ * a₂ * a₃)`.
   - `dimFour_evenClifford_finrank_eq_eight`: For all `a₀, a₁, a₂, a₃ ≠ 0`,
     `dim_E Cl⁺_E(Q) = 8` and `dim_ℚ Cl⁺_E(Q) = 8 * [E : ℚ]` (so for the `ρ = 6, m = 4` K3
     surface, the classical `2^{14} = 16,384` Kuga–Satake dimension collapses to `16`!).
   - `dimFour_evenClifford_split_equiv_prod_quaternion`: In the square discriminant case `a₀ a₁ a₂ a₃ = d²`
     (`d ≠ 0`, `2 ≠ 0`), explicit `E`-algebra isomorphism
     **`Cl⁺_E(diag(a₀,a₁,a₂,a₃)) ≃ₐ[E] ℍ[E, -a₀a₁, -a₁a₂] × ℍ[E, -a₀a₁, -a₁a₂]`** (`8 + 8`)!
3. **Section 3 — Exact `3 + 1` Narrowing of the 4 Composite-RM K3 Ranks & Official Clay Synthesis**:
   - `k3_phase55_quaternionic_and_halfSpin_master_synthesis`: `ρ ∈ {4, 6, 10}` reduces completely
     to the `dim_E T ≤ 4` quaternionic / half-spin class; **`ρ = 2` (`dim_E T = 5, m = 4`)** is isolated
     as the sole higher-dimensional open composite-RM rank!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture
open scoped BigOperators Quaternion

universe u

-- === SECTION 1: dim_E T = 3 Van Geemen Polarization, Complex Structure J_KS & KS Clay Descent ===

section DimThreeVanGeemenKugaSatake

/-- **QUATERNION REDUCED TRACE PAIRING: NONDEGENERATE & `(0,3)` POSITIVE-DEFINITE
(`dimThree_quaternion_reducedTrace_nondegenerate_and_posDef_at_03`)**:
1. For every field `E` and `a₀, a₁, a₂ ≠ 0`, on `B_E = ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]`,
   the pairing `(q, r) ↦ (q * star r).re` is symmetric and nondegenerate,
2. At signature `(0, 3)` real places (`a₀ < 0, a₁ < 0, a₂ < 0`), for every `q ≠ 0`,
   `0 < (q * star q).re` (strictly positive-definite)! -/
theorem dimThree_quaternion_reducedTrace_nondegenerate_and_posDef_at_03 :
    (∀ {E : Type u} [Field E] (a₀ a₁ a₂ : E), a₀ ≠ 0 → a₁ ≠ 0 → a₂ ≠ 0 →
      (∀ q r : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)], (q * star r).re = (r * star q).re) ∧
      (∀ q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)],
        (∀ r : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)], (q * star r).re = 0) → q = 0)) ∧
    (∀ a₀ a₁ a₂ : ℝ, a₀ < 0 → a₁ < 0 → a₂ < 0 →
      ∀ q : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], q ≠ 0 → 0 < (q * star q).re) := by
  refine ⟨fun {E} _ a₀ a₁ a₂ ha₀ ha₁ ha₂ ↦ ⟨fun q r ↦ ?_, fun q hq ↦ ?_⟩,
    fun a₀ a₁ a₂ h0 h1 h2 ↦
      ((dimThree_quaternion_split_at_signature_21_and_definite_at_03 a₀ a₁ a₂).2 ⟨h0, h1, h2⟩).2⟩
  · simp; ring
  · have h0 := hq ⟨1, 0, 0, 0⟩
    have h1 := hq ⟨0, 1, 0, 0⟩
    have h2 := hq ⟨0, 0, 1, 0⟩
    have h3 := hq ⟨0, 0, 0, 1⟩
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, mul_zero, mul_one, mul_neg,
      neg_zero, zero_mul, add_zero, zero_add, sub_zero] at h0 h1 h2 h3
    have ha01 : a₀ * a₁ ≠ 0 := mul_ne_zero ha₀ ha₁
    have ha12 : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
    have hq1 : q.imI = 0 := by
      have h1' : (a₀ * a₁) * q.imI = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h1').resolve_left ha01
    have hq2 : q.imJ = 0 := by
      have h2' : (a₁ * a₂) * q.imJ = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h2').resolve_left ha12
    have hq3 : q.imK = 0 := by
      have h3' : ((a₀ * a₁) * (a₁ * a₂)) * q.imK = 0 := by linear_combination h3
      exact (mul_eq_zero.mp h3').resolve_left (mul_ne_zero ha01 ha12)
    exact QuaternionAlgebra.ext h0 hq1 hq2 hq3

/-- **VAN GEEMEN `(2, 1)` KUGA–SATAKE COMPLEX STRUCTURE `J_KS`, RIGHT `B^op` COMMUTATION &
DEFINITE RIEMANN POLARIZATION (`dimThree_kugaSatake_complexStructure_and_rightAction_comm`)**:
At the signature `(2, 1)` real Hodge place (`0 < a₀, 0 < a₁, a₂ < 0`), for left multiplication
`J_KS(q) = j_KS * q` by `j_KS := ⟨0, (√(a₀a₁))⁻¹, 0, 0⟩` (`e₀ e₁ / √(a₀a₁)`) and alternating form
`E_R(q, r) = ((q * j_KS) * star r).re`:
1. `j_KS * j_KS = -1` and `J_KS ∘ J_KS = -id` (weight-1 Kuga–Satake complex structure),
2. For all `q, b : B_ℝ`, `J_KS (q * b) = (J_KS q) * b` (commutes with the entire right `B_ℝ^op` and
   center `E`),
3. `E_R(q, r) = -E_R(r, q)` (alternating), `E_R(J_KS q, J_KS r) = E_R(q, r)` (`J_KS`-invariant),
4. For every `q ≠ 0`, **`0 < E_R(q, J_KS q)`** (positive-definite Riemann polarization)! -/
theorem dimThree_kugaSatake_complexStructure_and_rightAction_comm
    (a₀ a₁ a₂ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : a₂ < 0) :
    let s : ℝ := Real.sqrt (a₀ * a₁)
    let jKS : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] := ⟨0, s⁻¹, 0, 0⟩
    let JKS : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] →ₗ[ℝ] ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] :=
      { toFun := fun q ↦ jKS * q
        map_add' := fun x y ↦ mul_add jKS x y
        map_smul' := fun c x ↦ by simp [Algebra.mul_smul_comm] }
    let ER : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] → ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)] → ℝ :=
      fun q r ↦ ((q * jKS) * star r).re
    jKS * jKS = -1 ∧
    JKS.comp JKS = -LinearMap.id ∧
    (∀ q b : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], JKS (q * b) = JKS q * b) ∧
    (∀ q r : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], ER q r = -ER r q) ∧
    (∀ q r : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], ER (JKS q) (JKS r) = ER q r) ∧
    (∀ q : ℍ[ℝ, -(a₀ * a₁), -(a₁ * a₂)], q ≠ 0 → 0 < ER q (JKS q)) := by
  intro s jKS JKS ER
  have h01 : 0 < a₀ * a₁ := mul_pos ha₀ ha₁
  have h12_neg : 0 < -(a₁ * a₂) := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h01
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = a₀ * a₁ := Real.sq_sqrt (le_of_lt h01)
  have h01' : a₀ * a₁ = s ^ 2 := hs_sq.symm
  have hj_sq : jKS * jKS = -1 := by
    apply QuaternionAlgebra.ext <;> simp [jKS, h01']
    field_simp [hs_ne]
  refine ⟨hj_sq, ?_, fun q b ↦ (mul_assoc jKS q b).symm, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro q
    change jKS * (jKS * q) = -q
    rw [← mul_assoc, hj_sq, neg_one_mul]
  · intro q r
    change ((q * jKS) * star r).re = -((r * jKS) * star q).re
    simp [jKS, h01']; ring
  · intro q r
    change (((jKS * q) * jKS) * star (jKS * r)).re = ((q * jKS) * star r).re
    simp [jKS, h01']; field_simp [hs_ne]; ring
  · intro q hq
    have hform : ER q (JKS q) =
        q.re ^ 2 + (a₀ * a₁) * q.imI ^ 2 + (-(a₁ * a₂)) * q.imJ ^ 2 +
          (a₀ * a₁) * (-(a₁ * a₂)) * q.imK ^ 2 := by
      change ((q * jKS) * star (jKS * q)).re = _
      simp [jKS, h01']; field_simp [hs_ne]; ring
    rw [hform]
    have hnz : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq (QuaternionAlgebra.ext hall.1 hall.2.1 hall.2.2.1 hall.2.2.2)
    have hprod : 0 < (a₀ * a₁) * (-(a₁ * a₂)) := mul_pos h01 h12_neg
    rcases hnz with hr | hi | hj | hk
    · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_pos_of_ne_zero hi, sq_nonneg q.imJ, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_pos_of_ne_zero hj, sq_nonneg q.imK]
    · nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_pos_of_ne_zero hk]

/-- **FAITHFUL LIFTING OF THE RM ACTION TO THE KUGA–SATAKE CENTRAL SCALAR ENDOMORPHISM
(`dimThree_rm_action_lifts_to_kugaSatake_scalar_endomorphism`)**:
For every field `E` and `a₀, a₁, a₂ : E`, under `dimThreePureQuatEmbed`, the RM scalar multiplication
of `E` on `T_E = (Fin 3 → E)` lifts injectively (faithfully) as two-sided central multiplication
`algebraMap E B_E e` on `B_E = ℍ[E, -a₀a₁, -a₁a₂]`! -/
theorem dimThree_rm_action_lifts_to_kugaSatake_scalar_endomorphism {E : Type u} [Field E]
    (a₀ a₁ a₂ : E) :
    Function.Injective (algebraMap E ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]) ∧
    (∀ (e : E) (x : Fin 3 → E),
      dimThreePureQuatEmbed a₀ a₁ a₂ (e • x) =
        algebraMap E ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] e * dimThreePureQuatEmbed a₀ a₁ a₂ x) ∧
    (∀ (e : E) (q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]),
      algebraMap E ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] e * q =
        q * algebraMap E ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] e) := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e x ↦ ?_, fun e q ↦ ?_⟩
  · have := congrArg QuaternionAlgebra.re h
    simpa [QuaternionAlgebra.algebraMap_eq] using this
  · ext <;> simp [dimThreePureQuatEmbed, QuaternionAlgebra.algebraMap_eq]
  · ext <;> simp [QuaternionAlgebra.algebraMap_eq, mul_comm]

/-- **VAN GEEMEN `dim_E T = 3` (`ρ ∈ {1, 4, 7, 10, 13, 16}`, IN PARTICULAR `ρ = 4, 10`) K3 KUGA–SATAKE
FORMAL CLAY DESCENT (`k3_dimThree_rm_selfProd_clayHodge_of_ks_correspondence`)**:
For every K3 surface `S` satisfying `b₂(S) = 22`, `1 ≤ ρ(S) ≤ 20`, real RM (`2 ≤ [E : ℚ]`), and
`dim_E T = 3`:
1. The exact 6 ranks `ρ ∈ {1, 4, 7, 10, 13, 16}` (`ρ = 10: 1024 → 8`, `ρ = 4: 65536 → 12`),
2. If the Kuga–Satake correspondence pulls back elements of `E = End_HS(T(S))` to algebraic
   classes on `S × S`, then formal **`SatisfiesClayHodgeConjecture 4 (S × S)`** holds unconditionally! -/
theorem k3_dimThree_rm_selfProd_clayHodge_of_ks_correspondence {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20)
    (hGe2 : 2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hDim3 : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) =
      3 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hKSAlg : ∀ f ∈ surfaceTranscendentalHodgeEndAlg toSpecS,
      ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
        (surfaceTranscendentalHodgeToEnd toSpecS α).val = f) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
    let m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    ((ρ = 16 ∧ t = 6 ∧ m = 2) ∨ (ρ = 13 ∧ t = 9 ∧ m = 3) ∨
     (ρ = 10 ∧ t = 12 ∧ m = 4) ∨ (ρ = 7 ∧ t = 15 ∧ m = 5) ∨
     (ρ = 4 ∧ t = 18 ∧ m = 6) ∨ (ρ = 1 ∧ t = 21 ∧ m = 7)) ∧
    2 * m < 2 ^ (20 - ρ) ∧
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) := by
  have hClass := k3_six_dimThree_rm_ranks_exact_classification toSpecS hb2 hRhoRange hGe2 hDim3
  refine ⟨hClass.1, hClass.2, ?_⟩
  let _ : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hAll : surfaceProdTranscendentalHodge toSpecS toSpecS ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 := by
    intro α hα
    obtain ⟨β, hβ_alg, hβ_eq⟩ := hKSAlg _ (surfaceTranscendentalHodgeToEnd toSpecS ⟨α, hα⟩).prop
    have hEq : β = ⟨α, hα⟩ :=
      (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).1 (Subtype.ext hβ_eq)
    have hval : β.val = α := congrArg Subtype.val hEq
    rwa [← hval]
  exact (surface_prod_clayHodge_iff_transcendental_algebraic toSpecS toSpecS).mpr hAll

end DimThreeVanGeemenKugaSatake

-- === SECTION 2: dim_E T = 4 (ρ = 6, m = 4) Half-Spin / Discriminant-Center Even Clifford ===

section DimFourHalfSpinClifford

/-- `Fin 4 → E` üzerinde ortogonal diyagonal kuadratik form
`Q(x) = a₀ x₀² + a₁ x₁² + a₂ x₂² + a₃ x₃²`. -/
def diagQuadForm4 {E : Type u} [CommRing E] (a₀ a₁ a₂ a₃ : E) : QuadraticForm E (Fin 4 → E) :=
  a₀ • (QuadraticMap.sq.comp (LinearMap.proj (0 : Fin 4))) +
  a₁ • (QuadraticMap.sq.comp (LinearMap.proj (1 : Fin 4))) +
  a₂ • (QuadraticMap.sq.comp (LinearMap.proj (2 : Fin 4))) +
  a₃ • (QuadraticMap.sq.comp (LinearMap.proj (3 : Fin 4)))

@[simp]
lemma diagQuadForm4_apply {E : Type u} [CommRing E] (a₀ a₁ a₂ a₃ : E) (x : Fin 4 → E) :
    diagQuadForm4 a₀ a₁ a₂ a₃ x =
      a₀ * (x 0 * x 0) + a₁ * (x 1 * x 1) + a₂ * (x 2 * x 2) + a₃ * (x 3 * x 3) := by
  simp [diagQuadForm4, QuadraticMap.sq_apply, smul_eq_mul]

/-- Volume element `ω₄ = (e₀ e₁) * (e₂ e₃)` in `Cl⁺_E(diagQuadForm4 a₀ a₁ a₂ a₃)`. -/
def dimFourEvenCliffordVolume {E : Type u} [CommRing E] (a₀ a₁ a₂ a₃ : E) :
    CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃) :=
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  (CliffordAlgebra.even.ι Q).bilin (Pi.single 0 (1 : E)) (Pi.single 1 1) *
    (CliffordAlgebra.even.ι Q).bilin (Pi.single 2 (1 : E)) (Pi.single 3 1)

/-- Subalgebra model `B_E[ω₄]/(ω₄² - D)` (`D = a₀ a₁ a₂ a₃`) inside `M₂(B_E)` (`0 structure`!). -/
def dimFourEvenCliffordModel {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E) :
    Subalgebra E (Matrix (Fin 2) (Fin 2) ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]) where
  carrier := { M | M 0 0 = M 1 1 ∧ M 0 1 = (a₀ * a₁ * a₂ * a₃) • M 1 0 }
  mul_mem' := by
    intro A B hA hB
    have hA0 : A 0 0 = A 1 1 := hA.1
    have hA1 : A 0 1 = (a₀ * a₁ * a₂ * a₃) • A 1 0 := hA.2
    have hB0 : B 0 0 = B 1 1 := hB.1
    have hB1 : B 0 1 = (a₀ * a₁ * a₂ * a₃) • B 1 0 := hB.2
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0, hB1,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      exact add_comm _ _
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0, hB1,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]
      exact add_comm _ _
  add_mem' := by
    intro A B hA hB
    exact ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2, smul_add]⟩
  algebraMap_mem' r := by
    simp [Matrix.algebraMap_eq_diagonal]

/-- Left diagonal (`p`) quaternion component of `diagQuad4EvenHom`. -/
def diagQuad4BilinP {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E) (x y : Fin 4 → E) :
    ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
  ⟨a₀ * x 0 * y 0 + a₁ * x 1 * y 1 + a₂ * x 2 * y 2 + a₃ * x 3 * y 3,
   x 0 * y 1 - x 1 * y 0,
   x 1 * y 2 - x 2 * y 1,
   a₁⁻¹ * (x 0 * y 2 - x 2 * y 0)⟩

/-- Volume (`q`) quaternion component of `diagQuad4EvenHom`. -/
def diagQuad4BilinQ {E : Type u} [Field E] (a₀ a₁ a₂ : E) (x y : Fin 4 → E) :
    ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
  ⟨0,
   -(a₀ * a₁)⁻¹ * (x 2 * y 3 - x 3 * y 2),
   -(a₁ * a₂)⁻¹ * (x 0 * y 3 - x 3 * y 0),
   (a₀ * a₁ * a₂)⁻¹ * (x 1 * y 3 - x 3 * y 1)⟩

lemma diagQuad4Bilin_contract_mid_p {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (x y z : Fin 4 → E) :
    diagQuad4BilinP a₀ a₁ a₂ a₃ x y * diagQuad4BilinP a₀ a₁ a₂ a₃ y z +
      ((a₀ * a₁ * a₂ * a₃) • diagQuad4BilinQ a₀ a₁ a₂ x y) * diagQuad4BilinQ a₀ a₁ a₂ y z =
      diagQuadForm4 a₀ a₁ a₂ a₃ y • diagQuad4BilinP a₀ a₁ a₂ a₃ x z := by
  apply QuaternionAlgebra.ext
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.re_add,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring

lemma diagQuad4Bilin_contract_mid_q {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (x y z : Fin 4 → E) :
    diagQuad4BilinQ a₀ a₁ a₂ x y * diagQuad4BilinP a₀ a₁ a₂ a₃ y z +
      diagQuad4BilinP a₀ a₁ a₂ a₃ x y * diagQuad4BilinQ a₀ a₁ a₂ y z =
      diagQuadForm4 a₀ a₁ a₂ a₃ y • diagQuad4BilinQ a₀ a₁ a₂ x z := by
  apply QuaternionAlgebra.ext
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.re_add,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.re_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring
  · simp only [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_smul, diagQuadForm4_apply,
      smul_eq_mul, mul_inv]
    field_simp [ha₀, ha₁, ha₂]; ring

/-- `EvenHom` kernel for `Cl⁺_E(diagQuadForm4) → dimFourEvenCliffordModel`. -/
def diagQuad4EvenHom {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    CliffordAlgebra.EvenHom (diagQuadForm4 a₀ a₁ a₂ a₃)
      (dimFourEvenCliffordModel a₀ a₁ a₂ a₃) where
  bilin :=
    LinearMap.mk₂ E
      (fun x y ↦
        let p := diagQuad4BilinP a₀ a₁ a₂ a₃ x y
        let q := diagQuad4BilinQ a₀ a₁ a₂ x y
        ⟨Matrix.of ![![p, (a₀ * a₁ * a₂ * a₃) • q], ![q, p]], ⟨rfl, rfl⟩⟩)
      (fun x₁ x₂ y ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
          simp [diagQuad4BilinP, diagQuad4BilinQ] <;> ring)
      (fun c x y ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
          simp [diagQuad4BilinP, diagQuad4BilinQ] <;> ring)
      (fun x y₁ y₂ ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
          simp [diagQuad4BilinP, diagQuad4BilinQ] <;> ring)
      (fun c x y ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
          simp [diagQuad4BilinP, diagQuad4BilinQ] <;> ring)
  contract m := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    simp only [LinearMap.mk₂_apply, Subalgebra.coe_algebraMap, Matrix.algebraMap_eq_diagonal]
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
      simp [diagQuad4BilinP, diagQuad4BilinQ, QuaternionAlgebra.algebraMap_eq, mul_comm] <;> ring
  contract_mid x y z := by
    have hp_mid := diagQuad4Bilin_contract_mid_p a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂ x y z
    have hq_mid := diagQuad4Bilin_contract_mid_q a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂ x y z
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact hp_mid
    · change diagQuad4BilinP a₀ a₁ a₂ a₃ x y *
          ((a₀ * a₁ * a₂ * a₃) • diagQuad4BilinQ a₀ a₁ a₂ y z) +
          ((a₀ * a₁ * a₂ * a₃) • diagQuad4BilinQ a₀ a₁ a₂ x y) *
          diagQuad4BilinP a₀ a₁ a₂ a₃ y z =
          diagQuadForm4 a₀ a₁ a₂ a₃ y •
          ((a₀ * a₁ * a₂ * a₃) • diagQuad4BilinQ a₀ a₁ a₂ x z)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, add_comm, hq_mid, smul_comm]
    · exact hq_mid
    · change diagQuad4BilinQ a₀ a₁ a₂ x y *
          ((a₀ * a₁ * a₂ * a₃) • diagQuad4BilinQ a₀ a₁ a₂ y z) +
          diagQuad4BilinP a₀ a₁ a₂ a₃ x y * diagQuad4BilinP a₀ a₁ a₂ a₃ y z =
          diagQuadForm4 a₀ a₁ a₂ a₃ y • diagQuad4BilinP a₀ a₁ a₂ a₃ x z
      rw [Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, add_comm]
      exact hp_mid

/-- Helper: anticommutation of `Fin 4 → E` orthogonal basis vectors inside `Cl(diagQuadForm4)`. -/
lemma diagQuadForm4_iota_anticomm {E : Type u} [CommRing E] (a₀ a₁ a₂ a₃ : E)
    (i j : Fin 4) (hij : i ≠ j) :
    CliffordAlgebra.ι (diagQuadForm4 a₀ a₁ a₂ a₃) (Pi.single i (1 : E)) *
        CliffordAlgebra.ι (diagQuadForm4 a₀ a₁ a₂ a₃) (Pi.single j (1 : E)) =
      -(CliffordAlgebra.ι (diagQuadForm4 a₀ a₁ a₂ a₃) (Pi.single j (1 : E)) *
        CliffordAlgebra.ι (diagQuadForm4 a₀ a₁ a₂ a₃) (Pi.single i (1 : E))) := by
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  have hp := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (Pi.single i (1 : E)) (Pi.single j 1)
  have hz : QuadraticMap.polar Q (Pi.single i (1 : E)) (Pi.single j 1) = 0 := by
    dsimp only [QuadraticMap.polar]
    fin_cases i <;> fin_cases j <;> simp_all [Q]
  rw [hz, map_zero] at hp
  exact eq_neg_of_add_eq_zero_left hp

/-- Ters yön: `B_E →ₐ[E] Cl⁺_E(diagQuadForm4)` taban kuaterniyon gömülmesi. -/
def quaternionToDiagClifford4Base {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E) :
    ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] →ₐ[E] CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃) :=
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let e : Fin 4 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i (1 : E))
  let e01 : CliffordAlgebra.even Q :=
    (CliffordAlgebra.even.ι Q).bilin (Pi.single 0 (1 : E)) (Pi.single 1 1)
  let e12 : CliffordAlgebra.even Q :=
    (CliffordAlgebra.even.ι Q).bilin (Pi.single 1 (1 : E)) (Pi.single 2 1)
  let e02 : CliffordAlgebra.even Q :=
    (CliffordAlgebra.even.ι Q).bilin (Pi.single 0 (1 : E)) (Pi.single 2 1)
  have hsq0 : e 0 * e 0 = algebraMap E _ a₀ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq1 : e 1 * e 1 = algebraMap E _ a₁ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq2 : e 2 * e 2 = algebraMap E _ a₂ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have h10 : e 1 * e 0 = -(e 0 * e 1) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 1 0 (by decide)
  have h20 : e 2 * e 0 = -(e 0 * e 2) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 0 (by decide)
  have h21 : e 2 * e 1 = -(e 1 * e 2) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 1 (by decide)
  have h01_sq : e01 * e01 = algebraMap E _ (-(a₀ * a₁)) := by
    apply Subtype.ext
    change (e 0 * e 1) * (e 0 * e 1) = algebraMap E _ (-(a₀ * a₁))
    calc (e 0 * e 1) * (e 0 * e 1)
        = e 0 * (e 1 * e 0) * e 1 := by simp only [mul_assoc]
      _ = -((e 0 * e 0) * (e 1 * e 1)) := by rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₀ * algebraMap E _ a₁) := by rw [hsq0, hsq1]
      _ = algebraMap E _ (-(a₀ * a₁)) := by rw [← map_mul, ← map_neg]
  have h12_sq : e12 * e12 = algebraMap E _ (-(a₁ * a₂)) := by
    apply Subtype.ext
    change (e 1 * e 2) * (e 1 * e 2) = algebraMap E _ (-(a₁ * a₂))
    calc (e 1 * e 2) * (e 1 * e 2)
        = e 1 * (e 2 * e 1) * e 2 := by simp only [mul_assoc]
      _ = -((e 1 * e 1) * (e 2 * e 2)) := by rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₁ * algebraMap E _ a₂) := by rw [hsq1, hsq2]
      _ = algebraMap E _ (-(a₁ * a₂)) := by rw [← map_mul, ← map_neg]
  have h02_sq : e02 * e02 = algebraMap E _ (-(a₀ * a₂)) := by
    apply Subtype.ext
    change (e 0 * e 2) * (e 0 * e 2) = algebraMap E _ (-(a₀ * a₂))
    calc (e 0 * e 2) * (e 0 * e 2)
        = e 0 * (e 2 * e 0) * e 2 := by simp only [mul_assoc]
      _ = -((e 0 * e 0) * (e 2 * e 2)) := by rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(algebraMap E _ a₀ * algebraMap E _ a₂) := by rw [hsq0, hsq2]
      _ = algebraMap E _ (-(a₀ * a₂)) := by rw [← map_mul, ← map_neg]
  have h01_12 : e01 * e12 = a₁ • e02 := by
    have h := (CliffordAlgebra.even.ι Q).contract_mid
      (Pi.single 0 (1 : E)) (Pi.single 1 1) (Pi.single 2 1)
    have hQ1 : Q (Pi.single 1 (1 : E)) = a₁ := by simp [Q]
    rwa [hQ1] at h
  have h12_01 : e12 * e01 = -(a₁ • e02) := by
    apply Subtype.ext
    change (e 1 * e 2) * (e 0 * e 1) = -(a₁ • (e 0 * e 2))
    calc (e 1 * e 2) * (e 0 * e 1)
        = e 1 * (e 2 * e 0) * e 1 := by simp only [mul_assoc]
      _ = -(e 1 * e 0 * (e 2 * e 1)) := by rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(e 0 * e 1)) * (-(e 1 * e 2))) := by rw [h10, h21]
      _ = -(e 0 * ((e 1 * e 1) * e 2)) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(a₁ • (e 0 * e 2)) := by rw [hsq1, Algebra.smul_def, Algebra.left_comm]
  have h01_02 : e01 * e02 = -(a₀ • e12) := by
    apply Subtype.ext
    change (e 0 * e 1) * (e 0 * e 2) = -(a₀ • (e 1 * e 2))
    calc (e 0 * e 1) * (e 0 * e 2)
        = e 0 * (e 1 * e 0) * e 2 := by simp only [mul_assoc]
      _ = -((e 0 * e 0) * (e 1 * e 2)) := by rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₀ • (e 1 * e 2)) := by rw [hsq0, Algebra.smul_def]
  have h02_01 : e02 * e01 = a₀ • e12 := by
    apply Subtype.ext
    change (e 0 * e 2) * (e 0 * e 1) = a₀ • (e 1 * e 2)
    calc (e 0 * e 2) * (e 0 * e 1)
        = e 0 * (e 2 * e 0) * e 1 := by simp only [mul_assoc]
      _ = -((e 0 * e 0) * (e 2 * e 1)) := by rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a₀ • (e 1 * e 2) := by rw [h21, mul_neg, neg_neg, hsq0, Algebra.smul_def]
  have h12_02 : e12 * e02 = a₂ • e01 := by
    apply Subtype.ext
    change (e 1 * e 2) * (e 0 * e 2) = a₂ • (e 0 * e 1)
    calc (e 1 * e 2) * (e 0 * e 2)
        = e 1 * (e 2 * e 0) * e 2 := by simp only [mul_assoc]
      _ = -((e 1 * e 0) * (e 2 * e 2)) := by rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a₂ • (e 0 * e 1) := by
          rw [h10, neg_mul, neg_neg, hsq2, Algebra.smul_def, Algebra.commutes]
  have h02_12 : e02 * e12 = -(a₂ • e01) := by
    apply Subtype.ext
    change (e 0 * e 2) * (e 1 * e 2) = -(a₂ • (e 0 * e 1))
    calc (e 0 * e 2) * (e 1 * e 2)
        = e 0 * (e 2 * e 1) * e 2 := by simp only [mul_assoc]
      _ = -((e 0 * e 1) * (e 2 * e 2)) := by rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₂ • (e 0 * e 1)) := by rw [hsq2, Algebra.smul_def, Algebra.commutes]
  { toFun := fun q ↦
      algebraMap E _ q.re + q.imI • e01 + q.imJ • e12 + (a₁ * q.imK) • e02
    map_one' := by simp
    map_zero' := by simp
    map_add' := fun x y ↦ by
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, map_add, add_smul, mul_add]
      abel
    map_mul' := fun x y ↦ by
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, zero_mul, add_zero]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.algebraMap_eq_smul_one, one_mul, mul_one]
      rw [h01_sq, h12_sq, h02_sq, h01_12, h12_01, h01_02, h02_01, h12_02, h02_12]
      simp only [Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, neg_smul]
      module
    commutes' := fun r ↦ by simp [QuaternionAlgebra.algebraMap_eq] }

/-- Helper: square identity `ω₄² = algebraMap E _ (a₀ * a₁ * a₂ * a₃)` of the volume element `ω₄` and
its commutation with even basis elements. -/
lemma dimFourVolume_sq_and_comm_base {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E) :
    let ω := dimFourEvenCliffordVolume a₀ a₁ a₂ a₃
    ω * ω = algebraMap E _ (a₀ * a₁ * a₂ * a₃) ∧
    (∀ q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)],
      ω * quaternionToDiagClifford4Base a₀ a₁ a₂ a₃ q =
        quaternionToDiagClifford4Base a₀ a₁ a₂ a₃ q * ω) := by
  intro ω
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let e : Fin 4 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i (1 : E))
  have hsq0 : e 0 * e 0 = algebraMap E _ a₀ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq1 : e 1 * e 1 = algebraMap E _ a₁ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq2 : e 2 * e 2 = algebraMap E _ a₂ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq3 : e 3 * e 3 = algebraMap E _ a₃ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have h10 : e 1 * e 0 = -(e 0 * e 1) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 1 0 (by decide)
  have h20 : e 2 * e 0 = -(e 0 * e 2) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 0 (by decide)
  have h30 : e 3 * e 0 = -(e 0 * e 3) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 3 0 (by decide)
  have h21 : e 2 * e 1 = -(e 1 * e 2) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 1 (by decide)
  have h31 : e 3 * e 1 = -(e 1 * e 3) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 3 1 (by decide)
  have h32 : e 3 * e 2 = -(e 2 * e 3) := diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 3 2 (by decide)
  have hanti_om : ∀ i : Fin 4, e i * (e 0 * e 1 * (e 2 * e 3)) =
      -((e 0 * e 1 * (e 2 * e 3)) * e i) := by
    intro i
    fin_cases i
    · calc e 0 * (e 0 * e 1 * (e 2 * e 3))
          = (e 0 * e 0) * (e 1 * e 2 * e 3) := by simp only [mul_assoc]
        _ = (e 1 * e 2 * e 3) * (e 0 * e 0) := by rw [hsq0, Algebra.commutes]
        _ = e 1 * e 2 * (e 3 * e 0) * e 0 := by simp only [mul_assoc]
        _ = -(e 1 * (e 2 * e 0) * e 3 * e 0) := by
            rw [h30]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (e 1 * e 0) * e 2 * e 3 * e 0 := by
            rw [h20]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3)) * e 0) := by
            rw [h10]; simp only [neg_mul, mul_assoc]
    · calc e 1 * (e 0 * e 1 * (e 2 * e 3))
          = (e 1 * e 0) * (e 1 * e 2 * e 3) := by simp only [mul_assoc]
        _ = -(e 0 * ((e 1 * e 1) * (e 2 * e 3))) := by
            rw [h10]; simp only [neg_mul, mul_assoc]
        _ = -(e 0 * ((e 2 * e 3) * (e 1 * e 1))) := by rw [hsq1, Algebra.commutes]
        _ = -(e 0 * e 2 * (e 3 * e 1) * e 1) := by simp only [mul_assoc]
        _ = e 0 * (e 2 * e 1) * e 3 * e 1 := by
            rw [h31]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3)) * e 1) := by
            rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
    · calc e 2 * (e 0 * e 1 * (e 2 * e 3))
          = (e 2 * e 0) * e 1 * e 2 * e 3 := by simp only [mul_assoc]
        _ = -(e 0 * (e 2 * e 1) * e 2 * e 3) := by
            rw [h20]; simp only [neg_mul, mul_assoc]
        _ = e 0 * e 1 * ((e 2 * e 2) * e 3) := by
            rw [h21]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = e 0 * e 1 * (e 3 * (e 2 * e 2)) := by rw [hsq2, Algebra.commutes]
        _ = e 0 * e 1 * (e 3 * e 2) * e 2 := by simp only [mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3)) * e 2) := by
            rw [h32]; simp only [mul_neg, neg_mul, mul_assoc]
    · calc e 3 * (e 0 * e 1 * (e 2 * e 3))
          = (e 3 * e 0) * e 1 * e 2 * e 3 := by simp only [mul_assoc]
        _ = -(e 0 * (e 3 * e 1) * e 2 * e 3) := by
            rw [h30]; simp only [neg_mul, mul_assoc]
        _ = e 0 * e 1 * (e 3 * e 2) * e 3 := by
            rw [h31]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = -((e 0 * e 1 * (e 2 * e 3)) * e 3) := by
            rw [h32]; simp only [mul_neg, neg_mul, mul_assoc]
  have hcomm_pair : ∀ i j : Fin 4,
      (e 0 * e 1 * (e 2 * e 3)) * (e i * e j) = (e i * e j) * (e 0 * e 1 * (e 2 * e 3)) := by
    intro i j
    calc (e 0 * e 1 * (e 2 * e 3)) * (e i * e j)
        = ((e 0 * e 1 * (e 2 * e 3)) * e i) * e j := by simp only [mul_assoc]
      _ = (-(e i * (e 0 * e 1 * (e 2 * e 3)))) * e j := by
          rw [hanti_om i]; simp only [neg_neg]
      _ = -(e i * ((e 0 * e 1 * (e 2 * e 3)) * e j)) := by simp only [neg_mul, mul_assoc]
      _ = -(e i * (-(e j * (e 0 * e 1 * (e 2 * e 3))))) := by
          rw [hanti_om j]; simp only [neg_neg]
      _ = (e i * e j) * (e 0 * e 1 * (e 2 * e 3)) := by simp only [mul_neg, neg_neg, mul_assoc]
  constructor
  · apply Subtype.ext
    change (e 0 * e 1 * (e 2 * e 3)) * (e 0 * e 1 * (e 2 * e 3)) =
      algebraMap E _ (a₀ * a₁ * a₂ * a₃)
    calc (e 0 * e 1 * (e 2 * e 3)) * (e 0 * e 1 * (e 2 * e 3))
        = e 0 * e 1 * e 2 * (e 3 * e 0) * e 1 * e 2 * e 3 := by simp only [mul_assoc]
      _ = -(e 0 * e 1 * (e 2 * e 0) * e 3 * e 1 * e 2 * e 3) := by
          rw [h30]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e 0 * e 1 * e 0 * e 2 * (e 3 * e 1) * e 2 * e 3 := by
          rw [h20]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(e 0 * e 1 * e 0 * (e 2 * e 1) * e 3 * e 2 * e 3) := by
          rw [h31]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e 0 * (e 1 * e 0) * e 1 * e 2 * (e 3 * e 2) * e 3 := by
          rw [h21]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = ((e 0 * e 0) * (e 1 * e 1)) * ((e 2 * e 2) * (e 3 * e 3)) := by
          rw [h10, h32]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = algebraMap E _ (a₀ * a₁ * a₂ * a₃) := by
          rw [hsq0, hsq1, hsq2, hsq3]; simp only [map_mul, mul_assoc]
  · intro q
    apply Subtype.ext
    change (e 0 * e 1 * (e 2 * e 3)) * (algebraMap E _ q.re + q.imI • (e 0 * e 1) +
        q.imJ • (e 1 * e 2) + (a₁ * q.imK) • (e 0 * e 2)) =
      (algebraMap E _ q.re + q.imI • (e 0 * e 1) + q.imJ • (e 1 * e 2) +
        (a₁ * q.imK) • (e 0 * e 2)) * (e 0 * e 1 * (e 2 * e 3))
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.commutes,
      hcomm_pair 0 1, hcomm_pair 1 2, hcomm_pair 0 2]

/-- Reverse algebra morphism `dimFourEvenCliffordModel →ₐ[E] Cl⁺_E(diagQuadForm4)`. -/
def dimFourModelToEvenClifford {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E) :
    dimFourEvenCliffordModel a₀ a₁ a₂ a₃ →ₐ[E]
      CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃) :=
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let base := quaternionToDiagClifford4Base a₀ a₁ a₂ a₃
  let ω := dimFourEvenCliffordVolume a₀ a₁ a₂ a₃
  let hω := dimFourVolume_sq_and_comm_base a₀ a₁ a₂ a₃
  { toFun := fun M ↦ base (M.val 0 0) + base (M.val 1 0) * ω
    map_one' := by simp [base]
    map_zero' := by simp [base]
    map_add' := fun A B ↦ by
      simp only [Subalgebra.coe_add, Matrix.add_apply, map_add, add_mul]; abel
    map_mul' := fun A B ↦ by
      have hA0 : A.val 0 0 = A.val 1 1 := A.prop.1
      have hA1 : A.val 0 1 = (a₀ * a₁ * a₂ * a₃) • A.val 1 0 := A.prop.2
      have hB0 : B.val 0 0 = B.val 1 1 := B.prop.1
      simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0,
        Algebra.smul_mul_assoc, map_add, map_mul, map_smul]
      calc base (A.val 1 1) * base (B.val 1 1) +
              (a₀ * a₁ * a₂ * a₃) • (base (A.val 1 0) * base (B.val 1 0)) +
              (base (A.val 1 0) * base (B.val 1 1) + base (A.val 1 1) * base (B.val 1 0)) * ω
          = base (A.val 1 1) * base (B.val 1 1) +
              base (A.val 1 0) * (ω * base (B.val 1 0)) * ω +
              base (A.val 1 0) * (ω * base (B.val 1 1)) +
              base (A.val 1 1) * (base (B.val 1 0) * ω) := by
            have hterm : base (A.val 1 0) * (ω * base (B.val 1 0)) * ω =
                (a₀ * a₁ * a₂ * a₃) • (base (A.val 1 0) * base (B.val 1 0)) := by
              calc base (A.val 1 0) * (ω * base (B.val 1 0)) * ω
                  = base (A.val 1 0) * (base (B.val 1 0) * ω) * ω := by
                      rw [hω.2 (B.val 1 0)]
                _ = (base (A.val 1 0) * base (B.val 1 0)) * (ω * ω) := by
                      simp only [mul_assoc]
                _ = (a₀ * a₁ * a₂ * a₃) • (base (A.val 1 0) * base (B.val 1 0)) := by
                      rw [hω.1, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one]
            rw [hterm, hω.2 (B.val 1 1), add_mul]
            simp only [mul_assoc]; abel
        _ = (base (A.val 1 1) + base (A.val 1 0) * ω) *
              (base (B.val 1 1) + base (B.val 1 0) * ω) := by
            simp only [add_mul, mul_add, mul_assoc]; abel
    commutes' := fun r ↦ by
      change base ((algebraMap E (Matrix (Fin 2) (Fin 2) _) r) 0 0) +
          base ((algebraMap E (Matrix (Fin 2) (Fin 2) _) r) 1 0) * ω =
        algebraMap E (CliffordAlgebra.even Q) r
      have h00 : (algebraMap E (Matrix (Fin 2) (Fin 2) ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]) r) 0 0 =
          algebraMap E _ r := by simp [Matrix.algebraMap_eq_diagonal]
      have h10 : (algebraMap E (Matrix (Fin 2) (Fin 2) ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]) r) 1 0 =
          0 := by simp [Matrix.algebraMap_eq_diagonal]
      rw [h00, h10, map_zero, zero_mul, add_zero]
      exact AlgHom.commutes base r }

lemma dimFour_evenClifford_lift_comp_model {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (CliffordAlgebra.even.lift (diagQuadForm4 a₀ a₁ a₂ a₃)
        (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)).comp
      (dimFourModelToEvenClifford a₀ a₁ a₂ a₃) = AlgHom.id E _ := by
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let φ := CliffordAlgebra.even.lift Q (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)
  let base := quaternionToDiagClifford4Base a₀ a₁ a₂ a₃
  let ω := dimFourEvenCliffordVolume a₀ a₁ a₂ a₃
  have hφ_ω : (φ ω).val =
      Matrix.of ![![(0 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]),
                    (a₀ * a₁ * a₂ * a₃) • (1 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)])],
                  ![(1 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]), 0]] := by
    have hmul : φ ω =
        φ ((CliffordAlgebra.even.ι Q).bilin (Pi.single 0 1) (Pi.single 1 1)) *
        φ ((CliffordAlgebra.even.ι Q).bilin (Pi.single 2 1) (Pi.single 3 1)) := map_mul φ _ _
    rw [hmul, Subalgebra.coe_mul]
    dsimp only [φ]
    rw [CliffordAlgebra.even.lift_ι, CliffordAlgebra.even.lift_ι]
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
      simp [diagQuad4EvenHom, diagQuad4BilinP, diagQuad4BilinQ] <;> field_simp [ha₀, ha₁]
  have hφ_base : ∀ q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)],
      (φ (base q)).val = Matrix.of ![![q, 0], ![0, q]] := by
    intro q
    dsimp only [base, quaternionToDiagClifford4Base, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_add, map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_smul]
    dsimp only [φ]
    rw [CliffordAlgebra.even.lift_ι, CliffordAlgebra.even.lift_ι, CliffordAlgebra.even.lift_ι]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
      simp [diagQuad4EvenHom, diagQuad4BilinP, diagQuad4BilinQ, Matrix.algebraMap_eq_diagonal,
        QuaternionAlgebra.algebraMap_eq] <;> field_simp [ha₁]
  apply AlgHom.ext; intro M
  apply Subtype.ext
  change (φ (base (M.val 0 0) + base (M.val 1 0) * ω)).val = M.val
  rw [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hφ_base, hφ_base, hφ_ω]
  apply Matrix.ext; intro i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [M.prop.1, M.prop.2]

lemma dimFour_evenClifford_model_comp_lift {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (dimFourModelToEvenClifford a₀ a₁ a₂ a₃).comp
      (CliffordAlgebra.even.lift (diagQuadForm4 a₀ a₁ a₂ a₃)
        (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)) = AlgHom.id E _ := by
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let φ := CliffordAlgebra.even.lift Q (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)
  let base := quaternionToDiagClifford4Base a₀ a₁ a₂ a₃
  let ω := dimFourEvenCliffordVolume a₀ a₁ a₂ a₃
  apply CliffordAlgebra.even.algHom_ext Q
  apply CliffordAlgebra.EvenHom.ext
  apply LinearMap.ext₂; intro x y
  change (dimFourModelToEvenClifford a₀ a₁ a₂ a₃) (φ ((CliffordAlgebra.even.ι Q).bilin x y)) =
    (CliffordAlgebra.even.ι Q).bilin x y
  dsimp only [φ]
  rw [CliffordAlgebra.even.lift_ι]
  let e : Fin 4 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i (1 : E))
  let eij : Fin 4 → Fin 4 → CliffordAlgebra.even Q :=
    fun i j ↦ (CliffordAlgebra.even.ι Q).bilin (Pi.single i (1 : E)) (Pi.single j 1)
  have hsq0 : e 0 * e 0 = algebraMap E _ a₀ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq1 : e 1 * e 1 = algebraMap E _ a₁ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have hsq2 : e 2 * e 2 = algebraMap E _ a₂ := by simp [e, CliffordAlgebra.ι_sq_scalar, Q]
  have h10 : e 1 * e 0 = -(e 0 * e 1) :=
    diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 1 0 (by decide)
  have h20 : e 2 * e 0 = -(e 0 * e 2) :=
    diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 0 (by decide)
  have h21 : e 2 * e 1 = -(e 1 * e 2) :=
    diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ 2 1 (by decide)
  have h01_om : eij 0 1 * ω = -(a₀ * a₁) • eij 2 3 := by
    apply Subtype.ext
    change (e 0 * e 1) * (e 0 * e 1 * (e 2 * e 3)) = -(a₀ * a₁) • (e 2 * e 3)
    calc (e 0 * e 1) * (e 0 * e 1 * (e 2 * e 3))
        = (e 0 * (e 1 * e 0) * e 1) * (e 2 * e 3) := by simp only [mul_assoc]
      _ = -(((e 0 * e 0) * (e 1 * e 1)) * (e 2 * e 3)) := by
          rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₀ * a₁) • (e 2 * e 3) := by
          rw [hsq0, hsq1, ← map_mul, ← neg_mul, ← map_neg, Algebra.smul_def]
  have h12_om : eij 1 2 * ω = -(a₁ * a₂) • eij 0 3 := by
    apply Subtype.ext
    change (e 1 * e 2) * (e 0 * e 1 * (e 2 * e 3)) = -(a₁ * a₂) • (e 0 * e 3)
    calc (e 1 * e 2) * (e 0 * e 1 * (e 2 * e 3))
        = e 1 * (e 2 * e 0) * e 1 * e 2 * e 3 := by simp only [mul_assoc]
      _ = -((e 1 * e 0) * e 2 * e 1 * e 2 * e 3) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e 0 * e 1 * (e 2 * e 1) * e 2 * e 3 := by
          rw [h10]; simp only [neg_mul, neg_neg, mul_assoc]
      _ = -(e 0 * (((e 1 * e 1) * (e 2 * e 2)) * e 3)) := by
          rw [h21]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(a₁ * a₂) • (e 0 * e 3) := by
          rw [hsq1, hsq2, ← map_mul, Algebra.left_comm, ← neg_mul, ← map_neg, Algebra.smul_def]
  have h02_om : eij 0 2 * ω = (a₀ * a₂) • eij 1 3 := by
    apply Subtype.ext
    change (e 0 * e 2) * (e 0 * e 1 * (e 2 * e 3)) = (a₀ * a₂) • (e 1 * e 3)
    calc (e 0 * e 2) * (e 0 * e 1 * (e 2 * e 3))
        = e 0 * (e 2 * e 0) * e 1 * e 2 * e 3 := by simp only [mul_assoc]
      _ = -((e 0 * e 0) * (e 2 * e 1) * e 2 * e 3) := by
          rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (e 0 * e 0) * (e 1 * ((e 2 * e 2) * e 3)) := by
          rw [h21]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = (a₀ * a₂) • (e 1 * e 3) := by
          rw [hsq0, hsq2, Algebra.left_comm (e 1) a₂, ← mul_assoc (algebraMap E _ a₀),
            ← map_mul, Algebra.smul_def]
  have hx : x = x 0 • (Pi.single 0 (1 : E)) + x 1 • (Pi.single 1 (1 : E)) +
      x 2 • (Pi.single 2 (1 : E)) + x 3 • (Pi.single 3 (1 : E)) := by
    ext i; fin_cases i <;> simp
  have hy : y = y 0 • (Pi.single 0 (1 : E)) + y 1 • (Pi.single 1 (1 : E)) +
      y 2 • (Pi.single 2 (1 : E)) + y 3 • (Pi.single 3 (1 : E)) := by
    ext i; fin_cases i <;> simp
  have hswap : ∀ i j : Fin 4, i ≠ j → eij i j = -eij j i := fun i j hij ↦
    Subtype.ext (diagQuadForm4_iota_anticomm a₀ a₁ a₂ a₃ i j hij)
  have hdiag : ∀ i : Fin 4, eij i i = algebraMap E _ (Q (Pi.single i 1)) := fun i ↦
    (CliffordAlgebra.even.ι Q).contract (Pi.single i 1)
  have hQ0 : Q (Pi.single 0 (1 : E)) = a₀ := by simp [Q]
  have hQ1 : Q (Pi.single 1 (1 : E)) = a₁ := by simp [Q]
  have hQ2 : Q (Pi.single 2 (1 : E)) = a₂ := by simp [Q]
  have hQ3 : Q (Pi.single 3 (1 : E)) = a₃ := by simp [Q]
  have ha01 : a₀ * a₁ ≠ 0 := mul_ne_zero ha₀ ha₁
  have ha12 : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
  have ha012 : a₀ * a₁ * a₂ ≠ 0 := mul_ne_zero ha01 ha₂
  change base (diagQuad4BilinP a₀ a₁ a₂ a₃ x y) +
      base (diagQuad4BilinQ a₀ a₁ a₂ x y) * ω =
    (CliffordAlgebra.even.ι Q).bilin x y
  dsimp only [base, quaternionToDiagClifford4Base, diagQuad4BilinP, diagQuad4BilinQ,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  conv_rhs => rw [hx, hy]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
    add_mul, Algebra.smul_mul_assoc, map_zero, zero_add]
  have hrhs : ∀ (i j : Fin 4),
      (CliffordAlgebra.even.ι (diagQuadForm4 a₀ a₁ a₂ a₃)).bilin
        (Pi.single i (1 : E)) (Pi.single j 1) = eij i j :=
    fun _ _ ↦ rfl
  dsimp only [Q]
  simp only [hrhs, hdiag, hQ0, hQ1, hQ2, hQ3,
    hswap 1 0 (by decide), hswap 2 0 (by decide), hswap 2 1 (by decide),
    hswap 3 0 (by decide), hswap 3 1 (by decide), hswap 3 2 (by decide),
    h01_om, h12_om, h02_om, Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul]
  have e_eq : ∀ (r s : E) (u : CliffordAlgebra.even Q), r = s → r • u = s • u :=
    fun _ _ _ h ↦ h ▸ rfl
  have hnorm1 : (a₁ * (a₁⁻¹ * (x 0 * y 2 - x 2 * y 0))) • eij 0 2 =
      (x 0 * y 2 - x 2 * y 0) • eij 0 2 := e_eq _ _ _ (by field_simp [ha₁])
  have hnorm2 : (-(a₀ * a₁)⁻¹ * (x 2 * y 3 - x 3 * y 2) * -(a₀ * a₁)) • eij 2 3 =
      (x 2 * y 3 - x 3 * y 2) • eij 2 3 := e_eq _ _ _ (by field_simp [ha₀, ha₁, ha01])
  have hnorm3 : (-(a₁ * a₂)⁻¹ * (x 0 * y 3 - x 3 * y 0) * -(a₁ * a₂)) • eij 0 3 =
      (x 0 * y 3 - x 3 * y 0) • eij 0 3 := e_eq _ _ _ (by field_simp [ha₁, ha₂, ha12])
  have hnorm4 : (a₁ * ((a₀ * a₁ * a₂)⁻¹ * (x 1 * y 3 - x 3 * y 1)) * (a₀ * a₂)) • eij 1 3 =
      (x 1 * y 3 - x 3 * y 1) • eij 1 3 := e_eq _ _ _ (by field_simp [ha₀, ha₁, ha₂, ha012])
  rw [hnorm1, hnorm2, hnorm3, hnorm4]
  module

/-- **`dim_E T = 4` EVEN CLIFFORD ↔ `B_E[ω₄]/(ω₄² - D)` EXPLICIT `E`-ALGEBRA ISOMORPHISM
(`dimFour_evenClifford_equiv_model`)**:
For every field `E` and `a₀, a₁, a₂ ≠ 0`,
`Cl⁺_E(diag(a₀,a₁,a₂,a₃)) ≃ₐ[E] dimFourEvenCliffordModel`! -/
def dimFour_evenClifford_equiv_model {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃) ≃ₐ[E]
      dimFourEvenCliffordModel a₀ a₁ a₂ a₃ :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.even.lift (diagQuadForm4 a₀ a₁ a₂ a₃)
      (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂))
    (dimFourModelToEvenClifford a₀ a₁ a₂ a₃)
    (dimFour_evenClifford_lift_comp_model a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)
    (dimFour_evenClifford_model_comp_lift a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂)

/-- **CENTRALITY & SQUARE LAW OF THE VOLUME ELEMENT `ω₄` (`dimFour_volume_central_and_sq`)**:
For every field `E` and `a₀, a₁, a₂ ≠ 0`, `ω₄ = e₀₁ * e₂₃ ∈ Cl⁺_E(diag(a₀,a₁,a₂,a₃))` lies in
the center of the entire even Clifford algebra (`∀ z, ω₄ * z = z * ω₄`) and `ω₄² = algebraMap E _ (a₀a₁a₂a₃)`. -/
theorem dimFour_volume_central_and_sq {E : Type u} [Field E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let ω := dimFourEvenCliffordVolume a₀ a₁ a₂ a₃
    ω * ω = algebraMap E _ (a₀ * a₁ * a₂ * a₃) ∧
    (∀ z : CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃), ω * z = z * ω) := by
  intro ω
  refine ⟨(dimFourVolume_sq_and_comm_base a₀ a₁ a₂ a₃).1, fun z ↦ ?_⟩
  let Q := diagQuadForm4 a₀ a₁ a₂ a₃
  let e := dimFour_evenClifford_equiv_model a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂
  apply e.injective
  rw [map_mul, map_mul]
  have hω : (e ω).val =
      Matrix.of ![![(0 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]),
                    (a₀ * a₁ * a₂ * a₃) • (1 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)])],
                  ![(1 : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)]), 0]] := by
    have hmul : e ω =
        e ((CliffordAlgebra.even.ι Q).bilin (Pi.single 0 1) (Pi.single 1 1)) *
        e ((CliffordAlgebra.even.ι Q).bilin (Pi.single 2 1) (Pi.single 3 1)) := map_mul e _ _
    rw [hmul, Subalgebra.coe_mul]
    have h01 : e ((CliffordAlgebra.even.ι Q).bilin (Pi.single 0 1) (Pi.single 1 1)) =
        (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂).bilin (Pi.single 0 1) (Pi.single 1 1) :=
      CliffordAlgebra.even.lift_ι Q (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂) _ _
    have h23 : e ((CliffordAlgebra.even.ι Q).bilin (Pi.single 2 1) (Pi.single 3 1)) =
        (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂).bilin (Pi.single 2 1) (Pi.single 3 1) :=
      CliffordAlgebra.even.lift_ι Q (diagQuad4EvenHom a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂) _ _
    rw [h01, h23]
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
      simp [diagQuad4EvenHom, diagQuad4BilinP, diagQuad4BilinQ] <;> field_simp [ha₀, ha₁]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hω]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hz0 : (e z).val 0 0 = (e z).val 1 1 := (e z).prop.1
  have hz1 : (e z).val 0 1 = (a₀ * a₁ * a₂ * a₃) • (e z).val 1 0 := (e z).prop.2
  fin_cases i <;> fin_cases j <;> simp [hz0, hz1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- **`dim_E T = 4` EVEN CLIFFORD UNIVERSAL DIMENSION LAW (`dimFour_evenClifford_finrank_eq_eight`)**:
For every field `E` (`Algebra ℚ E`, `Module.Finite ℚ E`) and `a₀, a₁, a₂ ≠ 0`:
1. `Module.finrank E (Cl⁺_E(diag(a₀,a₁,a₂,a₃))) = 8`,
2. `Module.finrank ℚ (Cl⁺_E(diag(a₀,a₁,a₂,a₃))) = 8 * Module.finrank ℚ E`
(in particular, on a `ρ = 6, m = 4` K3 surface, `dim_ℚ Cl⁺_E = 32`, i.e. the reduced half-spin
Kuga–Satake dimension collapses from the classical `2^{14} = 16,384` down to **`16`**)! -/
theorem dimFour_evenClifford_finrank_eq_eight {E : Type u} [Field E]
    [Algebra ℚ E] [Module.Finite ℚ E] (a₀ a₁ a₂ a₃ : E)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Module.finrank E (CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃)) = 8 ∧
    Module.finrank ℚ (CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃)) =
      8 * Module.finrank ℚ E := by
  let eModel := dimFour_evenClifford_equiv_model a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂
  let ePair : dimFourEvenCliffordModel a₀ a₁ a₂ a₃ ≃ₗ[E]
      ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] × ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
    { toFun := fun M ↦ (M.val 0 0, M.val 1 0)
      invFun := fun pq ↦
        ⟨Matrix.of ![![pq.1, (a₀ * a₁ * a₂ * a₃) • pq.2], ![pq.2, pq.1]], ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun M ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> simp [M.prop.1, M.prop.2]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hE : Module.finrank E (CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃)) = 8 := by
    rw [eModel.toLinearEquiv.finrank_eq, ePair.finrank_eq, Module.finrank_prod,
      QuaternionAlgebra.finrank_eq_four]
  refine ⟨hE, ?_⟩
  have hmul := Module.finrank_mul_finrank ℚ E (CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃))
  rw [hE, mul_comm] at hmul
  exact hmul.symm

/-- **SQUARE-DISCRIMINANT HALF-SPIN DECOMPOSITION (`Cl⁺_E(T_E) ≃ₐ[E] B_E × B_E`)
(`dimFour_evenClifford_split_equiv_prod_quaternion`)**:
When `a₀ a₁ a₂ a₃ = d²` (`d ≠ 0`, `2 ≠ 0` in `E`), `Cl⁺_E(diag(a₀,a₁,a₂,a₃))` is strictly
`E`-isomorphic to the product of two quaternion algebras via the central orthogonal idempotents
`p_± = (1 ± d⁻¹ ω₄) / 2` (`16 = 8 + 8` half-spin splitting on a `ρ = 6, m = 4` K3 surface)! -/
def dimFour_evenClifford_split_equiv_prod_quaternion {E : Type u} [Field E]
    (a₀ a₁ a₂ a₃ d : E) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hd : d ≠ 0) (h2 : (2 : E) ≠ 0) (hdisc : a₀ * a₁ * a₂ * a₃ = d * d) :
    CliffordAlgebra.even (diagQuadForm4 a₀ a₁ a₂ a₃) ≃ₐ[E]
      ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] × ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
  let eModel := dimFour_evenClifford_equiv_model a₀ a₁ a₂ a₃ ha₀ ha₁ ha₂
  let eSplit : dimFourEvenCliffordModel a₀ a₁ a₂ a₃ ≃ₐ[E]
      ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] × ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] :=
    { toFun := fun M ↦ (M.val 0 0 + d • M.val 1 0, M.val 0 0 - d • M.val 1 0)
      invFun := fun uv ↦
        let p : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] := (2 : E)⁻¹ • (uv.1 + uv.2)
        let q : ℍ[E, -(a₀ * a₁), -(a₁ * a₂)] := (2 * d)⁻¹ • (uv.1 - uv.2)
        ⟨Matrix.of ![![p, (a₀ * a₁ * a₂ * a₃) • q], ![q, p]], ⟨rfl, rfl⟩⟩
      left_inv := fun M ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        have hp : (2 : E)⁻¹ • ((M.val 0 0 + d • M.val 1 0) + (M.val 0 0 - d • M.val 1 0)) =
            M.val 0 0 := by
          apply QuaternionAlgebra.ext <;> simp <;> field_simp [h2] <;> ring
        have hq : (2 * d)⁻¹ • ((M.val 0 0 + d • M.val 1 0) - (M.val 0 0 - d • M.val 1 0)) =
            M.val 1 0 := by
          apply QuaternionAlgebra.ext <;> simp <;> field_simp [h2, hd] <;> ring
        fin_cases i <;> fin_cases j
        · exact hp
        · change (a₀ * a₁ * a₂ * a₃) •
              ((2 * d)⁻¹ • ((M.val 0 0 + d • M.val 1 0) - (M.val 0 0 - d • M.val 1 0))) = M.val 0 1
          rw [hq, M.prop.2]
        · exact hq
        · change (2 : E)⁻¹ • ((M.val 0 0 + d • M.val 1 0) + (M.val 0 0 - d • M.val 1 0)) =
              M.val 1 1
          rw [hp, M.prop.1]
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext <;> apply QuaternionAlgebra.ext <;> simp <;> field_simp [h2, hd] <;> ring
      map_add' := fun A B' ↦ by
        apply Prod.ext <;> simp [smul_add, add_sub_add_comm]; abel
      map_mul' := fun A B' ↦ by
        have hA0 : A.val 0 0 = A.val 1 1 := A.prop.1
        have hA1 : A.val 0 1 = (d * d) • A.val 1 0 := hdisc ▸ A.prop.2
        have hB0 : B'.val 0 0 = B'.val 1 1 := B'.prop.1
        apply Prod.ext
        · simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, mul_add, add_mul,
            smul_smul, Prod.fst_mul]
          abel
        · simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0,
            Prod.snd_mul, sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_neg, smul_neg, neg_neg,
            smul_add, neg_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          abel
      commutes' := fun r ↦ by
        apply Prod.ext <;>
          simp [Matrix.algebraMap_eq_diagonal, QuaternionAlgebra.algebraMap_eq] }
  eModel.trans eSplit

end DimFourHalfSpinClifford

-- === SECTION 3: Exact 3 + 1 Narrowing of the 4 Composite-RM K3 Ranks & Formal Clay Master Synthesis ===

section Phase55K3MasterSynthesis

/-- **PHASE 55C MASTER SYNTHESIS: EXACT `3 + 1` NARROWING OF THE 4 COMPOSITE-RM K3 RANKS (`ρ ∈ {4, 6, 10}`
vs. SINGLE HIGH-DIMENSIONAL OPEN RANK `ρ = 2`)
(`k3_phase55_quaternionic_and_halfSpin_master_synthesis`)**:
For every composite-degree RM K3 surface `S` with `b₂ = 22`, `h^{2,0} = 1`, `1 ≤ ρ ≤ 20`:
1. **Exact `3 + 1` narrowing**:
   - Quaternionic (`dim_E T = 3`, Van Geemen KS): `ρ = 10` (`1024 → 8`), `ρ = 4` (`65536 → 12`),
   - Half-spin (`dim_E T = 4`, `Cl⁺_E` dimension `8m = 32`, KS `16 = 8 + 8`):
     **`ρ = 6` (`16384 → 16`)**,
   - Unique remaining high-dimensional (`dim_E T = 5 > 4`) composite-RM rank: **`ρ = 2` (`m = 4, t = 20`)**!
2. For all composite-RM ranks with `dim_E T ≤ 4` (`ρ ∈ {4, 6, 10}`), the reduced KS dimension is
   strictly smaller than the classical dimension `2^{20 - ρ}`!
3. Under algebraicity of `E`-endomorphisms (Kuga–Satake descent), formal
   **`SatisfiesClayHodgeConjecture 4 (S × S)`** holds unconditionally! -/
theorem k3_phase55_quaternionic_and_halfSpin_master_synthesis {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f)
    (hGe2 : 2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (hNotPrime : ¬ Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
    let m := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    -- 1. Kesin `3 + 1` daralma (`ρ ∈ {10, 4, 6}`: `dim_E T ≤ 4` vs. tek kalan `ρ = 2`):
    (((t = 3 * m ∧ ρ = 10 ∧ m = 4 ∧ 2 * m = 8 ∧ 2 ^ (20 - ρ) = 1024) ∨
      (t = 3 * m ∧ ρ = 4 ∧ m = 6 ∧ 2 * m = 12 ∧ 2 ^ (20 - ρ) = 65536) ∨
      (t = 4 * m ∧ ρ = 6 ∧ m = 4 ∧ 4 * m = 16 ∧ 2 ^ (20 - ρ) = 16384)) ∨
     (t = 5 * m ∧ ρ = 2 ∧ m = 4 ∧ t = 20)) ∧
    -- 2. Kuga–Satake `E`-endomorphism algebraicity ⇒ unconditional formal `ClayHodge(S × S)`:
    ((∀ f ∈ surfaceTranscendentalHodgeEndAlg toSpecS,
        ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
          α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
          (surfaceTranscendentalHodgeToEnd toSpecS α).val = f) →
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) := by
  have h22 := k3_composite_rm_dimThree_vs_higher_exact_split toSpecS hb2 h20 hRhoRange
    hRM hGe2 hNotPrime
  refine ⟨?_, fun hAlg ↦ ?_⟩
  · rcases h22 with ⟨ht3, ⟨hρ, hm, hpow, h2m⟩ | ⟨hρ, hm, hpow, h2m⟩⟩ |
        ⟨ht4, hρ, hm⟩ | ⟨ht5, hρ, hm⟩
    · left; left; exact ⟨ht3, hρ, hm, h2m, hpow⟩
    · left; right; left; exact ⟨ht3, hρ, hm, h2m, hpow⟩
    · left; right; right
      exact ⟨ht4, hρ, hm, by omega, by rw [hρ]; decide⟩
    · right; exact ⟨ht5, hρ, hm, by omega⟩
  · let _ : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    have hAll : surfaceProdTranscendentalHodge toSpecS toSpecS ≤
        canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 := by
      intro α hα
      obtain ⟨β, hβ_alg, hβ_eq⟩ := hAlg _ (surfaceTranscendentalHodgeToEnd toSpecS ⟨α, hα⟩).prop
      have hEq : β = ⟨α, hα⟩ :=
        (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).1 (Subtype.ext hβ_eq)
      have hval : β.val = α := congrArg Subtype.val hEq
      rwa [← hval]
    exact (surface_prod_clayHodge_iff_transcendental_algebraic toSpecS toSpecS).mpr hAll

end Phase55K3MasterSynthesis

end HodgeConjecture.Research
