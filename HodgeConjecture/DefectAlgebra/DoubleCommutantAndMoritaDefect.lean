/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.SymmetryCommutantAndBicommutant

/-!
# Phase 46A: Rational `⋆`-Double-Commutant, Full Corners (Morita) & Reynolds Averaging

This module brings the abstract star-algebra theory of `HodgeConjecture/DefectAlgebra/` to a pinnacle
without adding any new `structure` (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`)
via three new structural theorems:

1. **Section 1 — Rational Finite-Dimensional `⋆`-Double-Commutant (`end_doubleCommutant_eq_self`)**:
   - For any `⋆`-closed subalgebra `B ≤ End_ℚ(V)` on a finite-dimensional `ℚ`-space `V` with
     a positive-definite orthogonal basis, `C(C(B)) = B` (rational Jacobson–von Neumann lift).
   - Geometric counterpart (`geometric_doubleCommutant_eq_self`) and double-commutant criterion
     (`geometric_commutant_noBridgeable_iff_mem_bicommutant`):
     `e_br(𝒜_B(X, e)) = 0 ↔ e_Ph(X, e) ∈ B`!
   - Division subalgebra / CM field dichotomy (`geometric_bicommutant_division_phantom_dichotomy`).
2. **Section 2 — Non-Central Full Corners, Central Support, Morita & `M₂(ℚ)`**:
   - Two-sided support ideal `A · p · A` and central support for every `p ∈ A.hdgSub`.
   - `nonCentralCorner_phantom_eq_of_commute`: Under `p * e_Ph = e_Ph * p` alone,
     `e_Ph(p A p) = p * e_Ph * p`.
   - `fullCorner_centralPhantom_survival` & `fullCorner_morita_phantom_iff_of_twoSided`: For every
     full `⋆`-idempotent `p` (`z_p = 1`), central phantoms survive (`z_Ph(pAp) = 0 → z_Ph = 0`),
     and when `e_br = 0`, full Morita invariance (`P(pAp) = ⊥ ↔ P(A) = ⊥`) holds.
   - `matrix2_fullCorner_bridgeable_becomes_central`: On `M₂(ℚ)`, the full corner `p = E₁₁`
     turns a bridgeable phantom into a central phantom, whereas `p = E₀₀` kills it.
3. **Section 3 — Finite Group Unitary Reynolds Averaging (`reynoldsOp`) & Trace Preservation**:
   - `reynoldsOp_mem_commutant`, `reynoldsOp_orthoProj_and_contractive`,
     `reynoldsOp_fixes_phantomIdempotent_and_trace`: `ℛ_G` is an orthogonal contractive
     `⋆`-projection onto the commutant, satisfying `ℛ_G(e_Ph) = e_Ph` and `tr(x * e_Ph) = tr(ℛ_G(x) * e_Ph)`.
   - `geometric_finiteGroup_reynolds_fixes_phantom`: Geometric Reynolds trace preservation for
     finite automorphism groups on genuine `2m`-folds.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix

universe u

-- === SECTION 1: Rational Finite-Dimensional ⋆-Double-Commutant Theorem & Geometric Bridge ===

section RationalDoubleCommutant

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Adjoint (`⋆`-operator) of `End_ℚ(V)` on `V` with a positive-definite orthogonal basis. -/
def orthoEndAdjoint (Bform : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) {n : ℕ} (b : Fin n → V) :
    Module.End ℚ V →ₗ[ℚ] Module.End ℚ V where
  toFun f :=
    { toFun := fun v ↦
        ∑ i : Fin n, (Bform v (f (b i)) / Bform (b i) (b i)) • b i
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, LinearMap.add_apply, add_div, add_smul]
      map_smul' := fun q v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul] }
  map_add' f g := by
    apply LinearMap.ext; intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, add_div, add_smul]
  map_smul' q f := by
    apply LinearMap.ext; intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc, mul_smul]

/-- Commutant subalgebra `C(S)` of the set `S` inside `End_ℚ(V)`. -/
def endCommutant (S : Set (Module.End ℚ V)) : Subalgebra ℚ (Module.End ℚ V) where
  carrier := {t : Module.End ℚ V | ∀ s ∈ S, t * s = s * t}
  mul_mem' {x y} hx hy s hs := by rw [mul_assoc, hy s hs, ← mul_assoc, hx s hs, mul_assoc]
  one_mem' s _ := (one_mul s).trans (mul_one s).symm
  add_mem' {x y} hx hy s hs := by rw [add_mul, mul_add, hx s hs, hy s hs]
  zero_mem' s _ := (zero_mul s).trans (mul_zero s).symm
  algebraMap_mem' q s _ := Algebra.commutes q s

private lemma orthoEndAdjoint_spec (Bform : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_symm : ∀ u v : V, Bform u v = Bform v u)
    {n : ℕ} (b : Fin n → V)
    (hb_expand : ∀ v : V, v = ∑ i : Fin n, (Bform v (b i) / Bform (b i) (b i)) • b i)
    (f : Module.End ℚ V) (u v : V) :
    Bform (f u) v = Bform u (orthoEndAdjoint Bform b f v) := by
  have h1 : Bform (f u) v =
      ∑ i : Fin n, (Bform u (b i) / Bform (b i) (b i)) * Bform (f (b i)) v := by
    conv_lhs => rw [hb_expand u]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : Bform u (orthoEndAdjoint Bform b f v) =
      ∑ i : Fin n, (Bform v (f (b i)) / Bform (b i) (b i)) * Bform u (b i) := by
    dsimp only [orthoEndAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB_symm (f (b i)) v]
  ring

private lemma finite_of_ortho_expand (Bform : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    {n : ℕ} (b : Fin n → V)
    (hb_expand : ∀ v : V, v = ∑ i : Fin n, (Bform v (b i) / Bform (b i) (b i)) • b i) :
    Module.Finite ℚ V := by
  let φ : (Fin n → ℚ) →ₗ[ℚ] V :=
    { toFun := fun c ↦ ∑ i : Fin n, c i • b i
      map_add' := fun c₁ c₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul (c₁ i) (c₂ i) (b i)
      map_smul' := fun q c ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (q * c i) • b i = q • (c i • b i)
        rw [mul_smul] }
  have hsurj : Function.Surjective φ := fun v ↦
    ⟨fun i ↦ Bform v (b i) / Bform (b i) (b i), (hb_expand v).symm⟩
  exact Module.Finite.of_surjective φ hsurj

private lemma exists_orthoProj_directSum (Bform : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_pos : ∀ v : V, v ≠ 0 → 0 < Bform v v)
    {n : ℕ} (b : Fin n → V)
    (hb_expand : ∀ v : V, v = ∑ i : Fin n, (Bform v (b i) / Bform (b i) (b i)) • b i)
    (W : Submodule ℚ (Fin n → V)) :
    ∃ P : Module.End ℚ (Fin n → V),
      (∀ u, P u ∈ W) ∧
      (∀ u, ∀ w ∈ W,
        ∑ i : Fin n, Bform (P u i) (w i) = ∑ i : Fin n, Bform (u i) (w i)) := by
  have : Module.Finite ℚ V := finite_of_ortho_expand Bform b hb_expand
  have : Module.Finite ℚ (Fin n → V) := inferInstance
  have : Module.Finite ℚ W := inferInstance
  let Bsum : (Fin n → V) →ₗ[ℚ] (Fin n → V) →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ i : Fin n, Bform (u i) (v i)
          map_add' := fun v₁ v₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ map_add (Bform (u i)) (v₁ i) (v₂ i)
          map_smul' := fun q v ↦ by
            rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              change Bform (u i) (q • v i) = q * Bform (u i) (v i)
              rw [map_smul, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        apply LinearMap.ext; intro v
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change Bform (u₁ i + u₂ i) (v i) = Bform (u₁ i) (v i) + Bform (u₂ i) (v i)
          rw [map_add, LinearMap.add_apply]
      map_smul' := fun q u ↦ by
        apply LinearMap.ext; intro v
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change Bform (q • u i) (v i) = q * Bform (u i) (v i)
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hBsum_pos : ∀ u : Fin n → V, u ≠ 0 → 0 < Bsum u u := by
    intro u hne
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ Bform (u i) (u i) := fun i _ ↦ by
      by_cases h0 : u i = 0
      · simp [h0]
      · exact le_of_lt (hB_pos _ h0)
    exact Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ _, hB_pos _ hi₀⟩
  let Φ : W →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun w₁ ↦
        { toFun := fun w₂ ↦ Bsum w₁.val w₂.val
          map_add' := fun a b ↦ map_add (Bsum w₁.val) a.val b.val
          map_smul' := fun q a ↦ by
            change Bsum w₁.val (q • a.val) = q • Bsum w₁.val a.val
            rw [map_smul] }
      map_add' := fun a b ↦ by
        apply LinearMap.ext; intro c
        change Bsum (a.val + b.val) c.val = Bsum a.val c.val + Bsum b.val c.val
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun q a ↦ by
        apply LinearMap.ext; intro c
        change Bsum (q • a.val) c.val = q * Bsum a.val c.val
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have hwval : w.val ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hpos := hBsum_pos w.val hwval
    have h0 : Bsum w.val w.val = 0 := by
      have h := LinearMap.congr_fun hw w
      simpa [Φ] using h
    linarith
  have hfin_eq : Module.finrank ℚ W = Module.finrank ℚ (Module.Dual ℚ W) :=
    (Subspace.dual_finrank_eq (K := ℚ) (V := W)).symm
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩
  let Φe : W ≃ₗ[ℚ] Module.Dual ℚ W := LinearEquiv.ofBijective Φ hΦ_bij
  let restr : (Fin n → V) →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun u ↦
        { toFun := fun w ↦ Bsum u w.val
          map_add' := fun a b ↦ map_add (Bsum u) a.val b.val
          map_smul' := fun q a ↦ by
            change Bsum u (q • a.val) = q • Bsum u a.val
            rw [map_smul] }
      map_add' := fun u₁ u₂ ↦ by
        apply LinearMap.ext; intro w
        change Bsum (u₁ + u₂) w.val = Bsum u₁ w.val + Bsum u₂ w.val
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun q u ↦ by
        apply LinearMap.ext; intro w
        change Bsum (q • u) w.val = q * Bsum u w.val
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let P : Module.End ℚ (Fin n → V) := W.subtype.comp (Φe.symm.toLinearMap.comp restr)
  refine ⟨P, fun u ↦ (Φe.symm (restr u)).prop, fun u w hw ↦ ?_⟩
  exact LinearMap.congr_fun (Φe.apply_symm_apply (restr u)) ⟨w, hw⟩

/-- **RATIONAL FINITE-DIMENSIONAL `⋆`-DOUBLE-COMMUTANT THEOREM (`end_doubleCommutant_eq_self`)**:
On a finite-dimensional `ℚ`-space `V` with a positive-definite orthogonal basis, for any `⋆`-closed
subalgebra `B ≤ End_ℚ(V)`, `C(C(B)) = B` holds identically! (Rational Jacobson–von Neumann lift
with zero `ℂ`-dependence.) -/
theorem end_doubleCommutant_eq_self (Bform : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_symm : ∀ u v : V, Bform u v = Bform v u)
    (hB_pos : ∀ v : V, v ≠ 0 → 0 < Bform v v)
    {n : ℕ} (b : Fin n → V)
    (hb_expand : ∀ v : V, v = ∑ i : Fin n, (Bform v (b i) / Bform (b i) (b i)) • b i)
    (B : Subalgebra ℚ (Module.End ℚ V))
    (hB_star : ∀ f ∈ B, orthoEndAdjoint Bform b f ∈ B) :
    endCommutant ((endCommutant (B : Set (Module.End ℚ V)) :
      Subalgebra ℚ (Module.End ℚ V)) : Set (Module.End ℚ V)) = B := by
  apply le_antisymm
  · intro t ht
    let W : Submodule ℚ (Fin n → V) :=
      { carrier := {u : Fin n → V | ∃ f ∈ B, ∀ i : Fin n, u i = f (b i)}
        add_mem' := by
          rintro _ _ ⟨f, hf, rfl_f⟩ ⟨g, hg, rfl_g⟩
          refine ⟨f + g, B.add_mem hf hg, fun i ↦ ?_⟩
          change _ + _ = f (b i) + g (b i)
          rw [rfl_f i, rfl_g i]
        zero_mem' := ⟨0, B.zero_mem, fun _ ↦ rfl⟩
        smul_mem' := by
          rintro q _ ⟨f, hf, rfl_f⟩
          refine ⟨q • f, B.smul_mem hf q, fun i ↦ ?_⟩
          change q • _ = q • f (b i)
          rw [rfl_f i] }
    obtain ⟨P, hP_mem, hP_ortho⟩ :=
      exists_orthoProj_directSum Bform hB_pos b hb_expand W
    have hBsum_eq : ∀ u₁ u₂ : Fin n → V,
        (∀ v : Fin n → V,
          ∑ i : Fin n, Bform (u₁ i) (v i) = ∑ i : Fin n, Bform (u₂ i) (v i)) →
        u₁ = u₂ := by
      intro u₁ u₂ heq
      by_contra hne
      have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hex : ∃ i : Fin n, (u₁ - u₂) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hdiff (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ Bform ((u₁ - u₂) i) ((u₁ - u₂) i) := fun i _ ↦ by
        by_cases h0 : (u₁ - u₂) i = 0
        · simp [h0]
        · exact le_of_lt (hB_pos _ h0)
      have hpos := Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ _, hB_pos _ hi₀⟩
      have hzero : ∑ i : Fin n, Bform ((u₁ - u₂) i) ((u₁ - u₂) i) = 0 := by
        have hsub : ∑ i : Fin n, Bform ((u₁ - u₂) i) ((u₁ - u₂) i) =
            (∑ i : Fin n, Bform (u₁ i) ((u₁ - u₂) i)) -
              ∑ i : Fin n, Bform (u₂ i) ((u₁ - u₂) i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change Bform (u₁ i - u₂ i) _ = Bform (u₁ i) _ - Bform (u₂ i) _
          rw [map_sub, LinearMap.sub_apply]
        rw [hsub, heq (u₁ - u₂), sub_self]
      linarith
    have hP_selfAdj : ∀ u v : Fin n → V,
        ∑ i : Fin n, Bform (P u i) (v i) = ∑ i : Fin n, Bform (u i) (P v i) := by
      intro u v
      have h1 : ∑ i : Fin n, Bform (P u i) (v i) = ∑ i : Fin n, Bform (P u i) (P v i) := by
        have hsym1 : ∑ i : Fin n, Bform (P u i) (v i) = ∑ i : Fin n, Bform (v i) (P u i) :=
          Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
        have hsym2 : ∑ i : Fin n, Bform (P v i) (P u i) = ∑ i : Fin n, Bform (P u i) (P v i) :=
          Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
        rw [hsym1, ← hP_ortho v (P u) (hP_mem u), hsym2]
      rw [h1, hP_ortho u (P v) (hP_mem v)]
    have hP_comm_diag : ∀ f ∈ B, ∀ u : Fin n → V,
        (fun i ↦ f (P u i)) = P (fun i ↦ f (u i)) := by
      intro f hf u
      have hfW : ∀ w ∈ W, (fun i ↦ f (w i)) ∈ W := by
        rintro w ⟨g, hg, hgw⟩
        exact ⟨f * g, B.mul_mem hf hg, fun i ↦ by
          change f (w i) = f (g (b i)); rw [hgw i]⟩
      have hfstarW : ∀ w ∈ W, (fun i ↦ orthoEndAdjoint Bform b f (w i)) ∈ W := by
        rintro w ⟨g, hg, hgw⟩
        exact ⟨orthoEndAdjoint Bform b f * g, B.mul_mem (hB_star f hf) hg, fun i ↦ by
          change orthoEndAdjoint Bform b f (w i) = orthoEndAdjoint Bform b f (g (b i))
          rw [hgw i]⟩
      apply hBsum_eq
      intro v
      have h1 : ∑ i : Fin n, Bform (f (P u i)) (v i) =
          ∑ i : Fin n, Bform (P u i) (orthoEndAdjoint Bform b f (v i)) :=
        Finset.sum_congr rfl fun i _ ↦
          orthoEndAdjoint_spec Bform hB_symm b hb_expand f (P u i) (v i)
      have h2 : ∑ i : Fin n, Bform (P (fun j ↦ f (u j)) i) (v i) =
          ∑ i : Fin n, Bform (f (u i)) (P v i) := hP_selfAdj (fun j ↦ f (u j)) v
      have h3 : ∑ i : Fin n, Bform (f (u i)) (P v i) =
          ∑ i : Fin n, Bform (u i) (orthoEndAdjoint Bform b f (P v i)) :=
        Finset.sum_congr rfl fun i _ ↦
          orthoEndAdjoint_spec Bform hB_symm b hb_expand f (u i) (P v i)
      have h4 : ∑ i : Fin n, Bform (u i) (orthoEndAdjoint Bform b f (P v i)) =
          ∑ i : Fin n, Bform (P u i) (orthoEndAdjoint Bform b f (P v i)) :=
        (hP_ortho u (fun i ↦ orthoEndAdjoint Bform b f (P v i))
          (hfstarW (P v) (hP_mem v))).symm
      have h5 : ∑ i : Fin n, Bform (f (P u i)) (v i) =
          ∑ i : Fin n, Bform (f (P u i)) (P v i) := by
        have hmem_fPu : (fun i ↦ f (P u i)) ∈ W := hfW (P u) (hP_mem u)
        have h6 : ∑ i : Fin n, Bform (v i) (f (P u i)) =
            ∑ i : Fin n, Bform (P v i) (f (P u i)) :=
          (hP_ortho v (fun i ↦ f (P u i)) hmem_fPu).symm
        calc ∑ i : Fin n, Bform (f (P u i)) (v i)
            = ∑ i : Fin n, Bform (v i) (f (P u i)) :=
              Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
          _ = ∑ i : Fin n, Bform (P v i) (f (P u i)) := h6
          _ = ∑ i : Fin n, Bform (f (P u i)) (P v i) :=
              Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
      rw [h5, h2, h3, h4]
      exact Finset.sum_congr rfl fun i _ ↦
        orthoEndAdjoint_spec Bform hB_symm b hb_expand f (P u i) (P v i)
    -- Matrix entries `P_{ij} : End_ℚ(V)` lie in `endCommutant B`:
    let Pentry : Fin n → Fin n → Module.End ℚ V := fun i j ↦
      { toFun := fun v ↦ P (Pi.single j v) i
        map_add' := fun v₁ v₂ ↦ by
          rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun q v ↦ by
          rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
    have hPentry_comm : ∀ i j : Fin n,
        Pentry i j ∈ endCommutant (B : Set (Module.End ℚ V)) := by
      intro i j f hf
      apply LinearMap.ext; intro v
      change P (Pi.single j (f v)) i = f (P (Pi.single j v) i)
      have hpi : (fun k ↦ f ((Pi.single (M := fun _ ↦ V) j v) k)) =
          Pi.single (M := fun _ ↦ V) j (f v) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      have hcomm := congrFun (hP_comm_diag f hf (Pi.single (M := fun _ ↦ V) j v)) i
      rw [hpi] at hcomm
      exact hcomm.symm
    have ht_comm_Pentry : ∀ i j : Fin n, ∀ v : V,
        t (P (Pi.single j v) i) = P (Pi.single j (t v)) i := by
      intro i j v
      exact LinearMap.congr_fun (ht (Pentry i j) (hPentry_comm i j)) v
    have ht_comm_P : ∀ u : Fin n → V, (fun i ↦ t (P u i)) = P (fun i ↦ t (u i)) := by
      intro u
      have hu_decomp : u = ∑ j : Fin n, Pi.single j (u j) := by
        ext k
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have htu_decomp : (fun i ↦ t (u i)) = ∑ j : Fin n, Pi.single j (t (u j)) := by
        ext k
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      ext i
      conv_lhs => rw [hu_decomp, map_sum, Finset.sum_apply, map_sum]
      conv_rhs => rw [htu_decomp, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ ht_comm_Pentry i j (u j)
    have hb_in_W : b ∈ W := ⟨1, B.one_mem, fun _ ↦ rfl⟩
    have hPb : P b = b := by
      apply hBsum_eq
      intro v
      calc ∑ i : Fin n, Bform (P b i) (v i)
          = ∑ i : Fin n, Bform (b i) (P v i) := hP_selfAdj b v
        _ = ∑ i : Fin n, Bform (P v i) (b i) := Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
        _ = ∑ i : Fin n, Bform (v i) (b i) := hP_ortho v b hb_in_W
        _ = ∑ i : Fin n, Bform (b i) (v i) := Finset.sum_congr rfl fun i _ ↦ hB_symm _ _
    have htb_in_W : (fun i ↦ t (b i)) ∈ W := by
      have h1 : (fun i ↦ t (b i)) = P (fun i ↦ t (b i)) := by
        calc (fun i ↦ t (b i)) = (fun i ↦ t (P b i)) := by rw [hPb]
          _ = P (fun i ↦ t (b i)) := ht_comm_P b
      rw [h1]
      exact hP_mem _
    rcases htb_in_W with ⟨f, hfB, htf⟩
    have hteqf : t = f := by
      apply LinearMap.ext; intro v
      conv_lhs => rw [hb_expand v]
      conv_rhs => rw [hb_expand v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi : t (b i) = f (b i) := htf i
      rw [map_smul, map_smul, hfi]
    rwa [hteqf]
  · intro f hf t ht
    exact (ht f hf).symm

end RationalDoubleCommutant

section GeometricDoubleCommutant

variable {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]

private lemma primBasis_expand_public (e : ProjectiveEmbedding toSpecX)
    (v : primitiveMiddleHodgeSubspace (m := m) e) :
    v = ∑ i : Fin (primBasisDim (m := m) e),
      (primitiveMiddleHodgePosForm (m := m) e v (primBasisVec (m := m) e i) /
        primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
          (primBasisVec (m := m) e i)) • primBasisVec (m := m) e i :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose_spec.2.2 v

/-- **GEOMETRIC `⋆`-DOUBLE-COMMUTANT THEOREM (`geometric_doubleCommutant_eq_self`)**:
For every smooth projective `2m`-fold `X / Spec ℂ`, on any `⋆`-closed subalgebra `B` inside
`End_ℚ(P^{2m}(X) ∩ Hdg^m(X))`, `C(C(B)) = B` holds identically! -/
theorem geometric_doubleCommutant_eq_self (e : ProjectiveEmbedding toSpecX)
    (B : Subalgebra ℚ (Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)))
    (hB_star : ∀ f ∈ B, primHodgeAdjoint (m := m) e f ∈ B) :
    endCommutant (endCommutant B.carrier).carrier = B :=
  end_doubleCommutant_eq_self
    (primitiveMiddleHodgePosForm (m := m) e)
    (primitiveMiddleHodgePosForm_symm (m := m) e)
    (primitiveMiddleHodgePosForm_pos (m := m) e)
    (primBasisVec (m := m) e)
    (primBasis_expand_public (m := m) e)
    B hB_star

/-- **DOUBLE-COMMUTANT BRIDGEABLE PHANTOM VANISHING CRITERION
(`geometric_commutant_noBridgeable_iff_mem_bicommutant`)**:
For a `⋆`-closed symmetry subalgebra `B ≤ End_ℚ(V)` preserving `coniveauOnePrimitiveHodge e`,
on the commutant algebra `𝒜_B := geometricSymmetryConiveauStarAlgebra e S_B`:
**`e_br(𝒜_B) = 0 ↔ e_Ph(X, e) ∈ B`**!
Having no bridgeable phantoms remaining in the symmetry commutant is EXACTLY equivalent to
the geometric phantom idempotent lying inside the symmetry subalgebra (`B = S''`)! -/
theorem geometric_commutant_noBridgeable_iff_mem_bicommutant (e : ProjectiveEmbedding toSpecX)
    (B : Subalgebra ℚ (Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)))
    (hB_star : ∀ f ∈ B, primHodgeAdjoint (m := m) e f ∈ B)
    (hB_con : ∀ f ∈ B, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      f v ∈ coniveauOnePrimitiveHodge (m := m) e) :
    let A := geometricConiveauStarAlgebra (m := m) e
    let S : Set A.hdgSub := {s : A.hdgSub | s.val ∈ B}
    let hS_star : ∀ s ∈ S, A.hdgStar s ∈ S := fun s hs ↦ hB_star s.val hs
    let C := geometricSymmetryConiveauStarAlgebra (m := m) e S hS_star
    C.bridgeablePhantomIdempotent = 0 ↔ A.phantomIdempotent.val ∈ B := by
  intro A S hS_star C
  have hS_con : ∀ s ∈ S, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      geomEndOf (m := m) e s v ∈ coniveauOnePrimitiveHodge (m := m) e :=
    fun s hs ↦ hB_con s.val hs
  have hph_eq : C.phantomIdempotent.val = A.phantomIdempotent.val :=
    (geometricSymmetry_phantomIdempotent_eq (m := m) e S hS_star hS_con).1
  have hcent_iff : C.bridgeablePhantomIdempotent = 0 ↔
      ∀ x : C.hdgSub, x * C.phantomIdempotent = C.phantomIdempotent * x :=
    C.central_and_bridgeable_phantom_decomp.2.2.2.2.2.1
  rw [hcent_iff]
  have hC_carrier : ∀ x : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e),
      x ∈ C.hdgSub ↔ x ∈ endCommutant (B : Set _) := fun x ↦ by
    constructor
    · intro hx s hs
      exact hx.2 ⟨s, trivial⟩ hs
    · intro hx
      refine ⟨trivial, fun s hs ↦ hx s.val hs⟩
  constructor
  · intro hcomm
    have hmem_cc : A.phantomIdempotent.val ∈
        endCommutant (endCommutant B.carrier).carrier := by
      intro x hx
      have hxC : x ∈ C.hdgSub := (hC_carrier x).mpr hx
      have h : (⟨x, hxC⟩ : C.hdgSub).val * C.phantomIdempotent.val =
          C.phantomIdempotent.val * (⟨x, hxC⟩ : C.hdgSub).val :=
        congrArg Subtype.val (hcomm ⟨x, hxC⟩)
      rw [hph_eq] at h
      exact h.symm
    rwa [geometric_doubleCommutant_eq_self (m := m) e B hB_star] at hmem_cc
  · intro hmem x
    apply Subtype.ext
    change x.val * C.phantomIdempotent.val = C.phantomIdempotent.val * x.val
    rw [hph_eq]
    have hxC : x.val ∈ endCommutant (B : Set _) := (hC_carrier x.val).mp x.prop
    exact hxC A.phantomIdempotent.val hmem

/-- **DIVISION SUBALGEBRA / CM FIELD DOUBLE-COMMUTANT DICHOTOMY
(`geometric_bicommutant_division_phantom_dichotomy`)**:
For a `⋆`-closed subalgebra `B ≤ End_ℚ(V)` in which every nonzero element is invertible (e.g., a CM
field `K` or a division quaternion algebra), if `e_Ph(X, e) ∈ B`, then either `e_Ph = 0` or `e_Ph = 1`;
hence even a single nonzero coniveau-1 class forces `e_Ph = 0` (and full Clay Hodge for `m = 2`)! -/
theorem geometric_bicommutant_division_phantom_dichotomy (e : ProjectiveEmbedding toSpecX)
    (B : Subalgebra ℚ (Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)))
    (hdiv : ∀ f ∈ B, f ≠ 0 → ∃ g ∈ B, g * f = 1)
    (he_mem : (geometricConiveauStarAlgebra (m := m) e).phantomIdempotent.val ∈ B) :
    let A := geometricConiveauStarAlgebra (m := m) e
    (A.phantomIdempotent = 0 ∨ A.phantomIdempotent = 1) ∧
    (coniveauOnePrimitiveHodge (m := m) e ≠ ⊥ → A.phantomIdempotent = 0) := by
  intro A
  let ep : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) := A.phantomIdempotent.val
  have hsq : ep * ep = ep := congrArg Subtype.val A.phantomIdempotent_properties.2.1.1
  have hdich : A.phantomIdempotent = 0 ∨ A.phantomIdempotent = 1 := by
    by_cases h0 : ep = 0
    · exact Or.inl (Subtype.ext h0)
    · right
      obtain ⟨g, _, hgf⟩ := hdiv ep he_mem h0
      apply Subtype.ext
      change ep = 1
      calc ep = 1 * ep := (one_mul _).symm
        _ = (g * ep) * ep := by rw [hgf]
        _ = g * (ep * ep) := by rw [mul_assoc]
        _ = g * ep := by rw [hsq]
        _ = 1 := hgf
  refine ⟨hdich, fun hcon_ne ↦ ?_⟩
  rcases hdich with h0 | h1
  · exact h0
  · exfalso
    have hcon0 : A.coniveauIdempotent = 0 := by
      have hsum := A.coniveauIdempotent_add_phantomIdempotent
      rw [h1] at hsum
      exact add_right_cancel (hsum.trans (zero_add (1 : A.hdgSub)).symm)
    have hRbot : A.rightIdeal = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro r hr
      have h := (A.mem_rightIdeal_iff_coniveauIdempotent_mul r).mp hr
      rw [hcon0, zero_mul] at h
      exact h.symm
    apply hcon_ne
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_cases hv0 : v = 0
    · exact hv0
    · let f : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) :=
        { toFun := fun u ↦ primitiveMiddleHodgePosForm (m := m) e u v • v
          map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, add_smul]
          map_smul' := fun q u ↦ by
            rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul] }
      have hfR : (⟨f, trivial⟩ : A.hdgSub) ∈ A.rightIdeal :=
        fun u ↦ Submodule.smul_mem _ _ hv
      rw [hRbot, Submodule.mem_bot] at hfR
      have hfv0 : f v = 0 := by
        have h := congrArg Subtype.val hfR
        exact LinearMap.congr_fun h v
      have hpos : 0 < primitiveMiddleHodgePosForm (m := m) e v v :=
        primitiveMiddleHodgePosForm_pos (m := m) e v hv0
      have hsm : primitiveMiddleHodgePosForm (m := m) e v v • v = 0 := hfv0
      rcases smul_eq_zero.mp hsm with hq | hv'
      · linarith
      · exact hv'

end GeometricDoubleCommutant

-- === SECTION 2: Non-Central Full Corners, Central Support & Morita Invariance ===

namespace ConiveauStarAlgebra

section NonCentralCornersAndMorita

variable (A : ConiveauStarAlgebra.{u})

/-- Smallest two-sided ideal `Hdg · p · Hdg` generated by the element `p ∈ A.hdgSub`. -/
def twoSidedIdealGenerated (p : A.hdgSub) : Submodule ℚ A.hdgSub :=
  Submodule.span ℚ {x : A.hdgSub | ∃ a b : A.hdgSub, x = a * p * b}

lemma mem_twoSidedIdealGenerated_self (p : A.hdgSub) : p ∈ A.twoSidedIdealGenerated p :=
  Submodule.subset_span ⟨1, 1, by simp⟩

lemma twoSidedIdealGenerated_mul_right (p : A.hdgSub) {x : A.hdgSub} (c : A.hdgSub)
    (hx : x ∈ A.twoSidedIdealGenerated p) : x * c ∈ A.twoSidedIdealGenerated p := by
  refine Submodule.span_induction (p := fun y _ ↦ y * c ∈ A.twoSidedIdealGenerated p)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, b, rfl⟩
    rw [mul_assoc]
    exact Submodule.subset_span ⟨a, b * c, rfl⟩
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu

lemma twoSidedIdealGenerated_mul_left (p : A.hdgSub) (c : A.hdgSub) {x : A.hdgSub}
    (hx : x ∈ A.twoSidedIdealGenerated p) : c * x ∈ A.twoSidedIdealGenerated p := by
  refine Submodule.span_induction (p := fun y _ ↦ c * y ∈ A.twoSidedIdealGenerated p)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, b, rfl⟩
    rw [← mul_assoc, ← mul_assoc]
    exact Submodule.subset_span ⟨c * a, b, rfl⟩
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
  · intro q u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu

/-- Central support `z_p` of the element `p ∈ A.hdgSub` (projector onto `Hdg · p · Hdg`). -/
def centralSupport (p : A.hdgSub) : A.hdgSub :=
  A.rightIdealProj (A.twoSidedIdealGenerated p) (A.twoSidedIdealGenerated_mul_right p)

/-- **CENTRAL SUPPORT CHARACTERIZATION (`centralSupport_spec`)**:
For every `p ∈ A.hdgSub`, `z_p := A.centralSupport p`:
1. Is a central `⋆`-idempotent (`z_p⋆ = z_p`, `z_p² = z_p`, `∀ a, a * z_p = z_p * a`);
2. Satisfies `z_p * p = p`, and `w * z_p = z_p` for every central `w` with `w * p = p`;
3. `p` is full (`z_p = 1`) ⇔ `1 ∈ Hdg · p · Hdg`! -/
theorem centralSupport_spec (p : A.hdgSub) :
    let z := A.centralSupport p
    (A.hdgStar z = z ∧ z * z = z ∧ ∀ a : A.hdgSub, a * z = z * a) ∧
    z * p = p ∧
    (∀ w : A.hdgSub, (∀ a : A.hdgSub, a * w = w * a) → w * p = p → w * z = z) ∧
    (z = 1 ↔ (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p) := by
  intro z
  have h2s := A.twoSidedIdeal_proj_central (A.twoSidedIdealGenerated p)
    (A.twoSidedIdealGenerated_mul_right p) (A.twoSidedIdealGenerated_mul_left p)
  have hzp : z * p = p := (h2s.2.2.2.1 p).mp (A.mem_twoSidedIdealGenerated_self p)
  have hmin : ∀ w : A.hdgSub, (∀ a : A.hdgSub, a * w = w * a) → w * p = p → w * z = z := by
    intro w hw_cent hwp
    have hz_mem : z ∈ A.twoSidedIdealGenerated p :=
      (A.rightIdealProj_spec (A.twoSidedIdealGenerated p)
        (A.twoSidedIdealGenerated_mul_right p)).2.2.1
    refine Submodule.span_induction (p := fun y _ ↦ w * y = y) ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨a, b, rfl⟩
      calc w * (a * p * b) = (w * a) * p * b := by simp only [mul_assoc]
        _ = (a * w) * p * b := by rw [hw_cent a]
        _ = a * (w * p) * b := by simp only [mul_assoc]
        _ = a * p * b := by rw [hwp]
    · rw [mul_zero]
    · intro u v _ _ hu hv; rw [mul_add, hu, hv]
    · intro q u _ hu; rw [mul_smul_comm, hu]
  have hfull : z = 1 ↔ (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p := by
    constructor
    · intro h1
      have hz_mem : z ∈ A.twoSidedIdealGenerated p :=
        (A.rightIdealProj_spec (A.twoSidedIdealGenerated p)
          (A.twoSidedIdealGenerated_mul_right p)).2.2.1
      rwa [h1] at hz_mem
    · intro h1
      have h : z * 1 = 1 := (h2s.2.2.2.1 1).mp h1
      rwa [mul_one] at h
  exact ⟨⟨h2s.1, h2s.2.1, h2s.2.2.1⟩, hzp, hmin, hfull⟩

/-- **NON-CENTRAL CORNER PHANTOM IDENTITY (`nonCentralCorner_phantom_eq_of_commute`)**:
Without REQUIRING `p` to be central, if merely `p * e_Ph = e_Ph * p` holds, then in the corner `p A p`:
1. `e_Ph(p A p) = p * e_Ph(A) * p`,
2. `tr(e_Ph(p A p)) = tr(p * e_Ph(A))`,
3. `P(p A p) = ⊥ ↔ p ∈ A.rightIdeal`! -/
theorem nonCentralCorner_phantom_eq_of_commute (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hcomm : p * A.phantomIdempotent = A.phantomIdempotent * p) :
    let Ap := A.corner p hp_sq hp_star
    Ap.phantomIdempotent.val.val = (p * A.phantomIdempotent * p).val ∧
    Ap.hdgTr Ap.phantomIdempotent = A.hdgTr (p * A.phantomIdempotent) ∧
    (Ap.phantomSector = ⊥ ↔ p ∈ A.rightIdeal) := by
  intro Ap
  have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
  have hp_st : A.starOp p.val = p.val := congrArg Subtype.val hp_star
  have hcomm_con : p * A.coniveauIdempotent = A.coniveauIdempotent * p := by
    have hsum := A.coniveauIdempotent_add_phantomIdempotent
    have hcon_eq : A.coniveauIdempotent = 1 - A.phantomIdempotent := eq_sub_of_add_eq hsum
    rw [hcon_eq, mul_sub, sub_mul, mul_one, one_mul, hcomm]
  have heA_P : A.phantomIdempotent ∈ A.phantomSector :=
    (A.phantomIdempotent_properties.2.2.2.1 A.phantomIdempotent).mpr
      ⟨1, by rw [mul_one, A.phantomIdempotent_properties.2.1.1]⟩
  have hcA_R : A.coniveauIdempotent ∈ A.rightIdeal :=
    A.phantomIdempotent_properties.2.2.2.2.1
  have hmem_e : p.val * (p * A.phantomIdempotent * p).val * p.val =
      (p * A.phantomIdempotent * p).val := by
    change p.val * (p.val * A.phantomIdempotent.val * p.val) * p.val =
      p.val * A.phantomIdempotent.val * p.val
    calc p.val * (p.val * A.phantomIdempotent.val * p.val) * p.val
        = (p.val * p.val) * A.phantomIdempotent.val * (p.val * p.val) := by
          simp only [mul_assoc]
      _ = p.val * A.phantomIdempotent.val * p.val := by rw [hpp]
  have hmem_c : p.val * (p * A.coniveauIdempotent * p).val * p.val =
      (p * A.coniveauIdempotent * p).val := by
    change p.val * (p.val * A.coniveauIdempotent.val * p.val) * p.val =
      p.val * A.coniveauIdempotent.val * p.val
    calc p.val * (p.val * A.coniveauIdempotent.val * p.val) * p.val
        = (p.val * p.val) * A.coniveauIdempotent.val * (p.val * p.val) := by
          simp only [mul_assoc]
      _ = p.val * A.coniveauIdempotent.val * p.val := by rw [hpp]
  let pe : Ap.hdgSub := ⟨⟨(p * A.phantomIdempotent * p).val, hmem_e⟩,
    (p * A.phantomIdempotent * p).prop⟩
  let pc : Ap.hdgSub := ⟨⟨(p * A.coniveauIdempotent * p).val, hmem_c⟩,
    (p * A.coniveauIdempotent * p).prop⟩
  have hsum_Ap : pc + pe = (1 : Ap.hdgSub) := by
    apply Subtype.ext; apply Subtype.ext
    change (p * A.coniveauIdempotent * p).val + (p * A.phantomIdempotent * p).val = p.val
    have h : p * A.coniveauIdempotent * p + p * A.phantomIdempotent * p = p := by
      rw [← add_mul, ← mul_add, A.coniveauIdempotent_add_phantomIdempotent, mul_one, hp_sq]
    exact congrArg Subtype.val h
  have hpc_R : pc ∈ Ap.rightIdeal := by
    change p * A.coniveauIdempotent * p ∈ A.rightIdeal
    rw [hcomm_con, mul_assoc, hp_sq]
    exact A.rightIdeal_mul_right p hcA_R
  have hpe_val : p * A.phantomIdempotent * p = p * A.phantomIdempotent := by
    rw [mul_assoc, ← hcomm, ← mul_assoc, hp_sq]
  have hpe_P : pe ∈ Ap.phantomSector := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [Ap.starInner_add_left]
    have h1 : Ap.starInner l pe = 0 := by
      change A.tr (A.starOp l.val.val * (p * A.phantomIdempotent * p).val) = 0
      rw [hpe_val]
      have hl_star_R : (⟨A.starOp l.val.val, A.hdg_star_closed l.prop⟩ : A.hdgSub) ∈
          A.rightIdeal := (Ap.mem_leftIdeal_iff l).mp hl
      have hl_star_p : (⟨A.starOp l.val.val, A.hdg_star_closed l.prop⟩ : A.hdgSub) * p ∈
          A.rightIdeal := A.rightIdeal_mul_right p hl_star_R
      have htr_l : A.tr (A.starOp l.val.val * (p.val * A.phantomIdempotent.val)) =
          A.tr ((A.starOp l.val.val * p.val) * A.phantomIdempotent.val) := by
        rw [mul_assoc]
      change A.tr (A.starOp l.val.val * (p.val * A.phantomIdempotent.val)) = 0
      rw [htr_l]
      have h0' := heA_P
        (A.hdgStar ((⟨A.starOp l.val.val, A.hdg_star_closed l.prop⟩ : A.hdgSub) * p))
        (Submodule.mem_sup_left ((A.mem_leftIdeal_iff _).mpr (by
          rwa [A.hdgStar_involutive])))
      change A.tr (A.starOp (A.starOp (A.starOp l.val.val * p.val)) *
        A.phantomIdempotent.val) = 0 at h0'
      rwa [A.star_involutive] at h0'
    have h2 : Ap.starInner r pe = 0 := by
      change A.tr (A.starOp r.val.val * (p * A.phantomIdempotent * p).val) = 0
      rw [hpe_val]
      have hr_p : p.val * r.val.val = r.val.val := by
        calc p.val * r.val.val = p.val * (p.val * r.val.val * p.val) := by rw [r.val.prop]
          _ = (p.val * p.val) * r.val.val * p.val := by simp only [mul_assoc]
          _ = r.val.val := by rw [hpp, r.val.prop]
      have hr_star_p : A.starOp r.val.val * p.val = A.starOp r.val.val := by
        have h := congrArg A.starOp hr_p
        rwa [A.star_mul, hp_st] at h
      change A.tr (A.starOp r.val.val * (p.val * A.phantomIdempotent.val)) = 0
      rw [← mul_assoc, hr_star_p]
      exact heA_P ⟨r.val.val, r.prop⟩ (Submodule.mem_sup_right hr)
    rw [h1, h2, add_zero]
  have heAp_P : Ap.phantomIdempotent ∈ Ap.phantomSector :=
    (Ap.phantomIdempotent_properties.2.2.2.1 Ap.phantomIdempotent).mpr
      ⟨1, by rw [mul_one, Ap.phantomIdempotent_properties.2.1.1]⟩
  have hcAp_R : Ap.coniveauIdempotent ∈ Ap.rightIdeal :=
    Ap.phantomIdempotent_properties.2.2.2.2.1
  have hpe_eq : Ap.phantomIdempotent = pe := by
    have hdisj := (Ap.isCompl_starOrtho Ap.coniveauSum).disjoint
    have hdiff : Ap.coniveauIdempotent - pc = -(Ap.phantomIdempotent - pe) := by
      have h1 := Ap.coniveauIdempotent_add_phantomIdempotent
      rw [← hsum_Ap] at h1
      have h2 : (Ap.coniveauIdempotent - pc) + (Ap.phantomIdempotent - pe) = 0 := by
        calc (Ap.coniveauIdempotent - pc) + (Ap.phantomIdempotent - pe)
            = (Ap.coniveauIdempotent + Ap.phantomIdempotent) - (pc + pe) := by abel
          _ = 0 := sub_eq_zero.mpr h1
      exact eq_neg_of_add_eq_zero_left h2
    have hmem1 : Ap.phantomIdempotent - pe ∈ Ap.phantomSector :=
      Submodule.sub_mem _ heAp_P hpe_P
    have hmem2 : Ap.phantomIdempotent - pe ∈ Ap.coniveauSum := by
      have hneg : -(Ap.phantomIdempotent - pe) ∈ Ap.coniveauSum := by
        rw [← hdiff]
        exact Submodule.mem_sup_right (Submodule.sub_mem _ hcAp_R hpc_R)
      simpa using Submodule.neg_mem _ hneg
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _ hmem2 hmem1)
  have hval : Ap.phantomIdempotent.val.val = (p * A.phantomIdempotent * p).val := by
    rw [hpe_eq]
  have htr : Ap.hdgTr Ap.phantomIdempotent = A.hdgTr (p * A.phantomIdempotent) := by
    change A.tr Ap.phantomIdempotent.val.val = A.tr (p * A.phantomIdempotent).val
    rw [hval, hpe_val]
  have hbot : Ap.phantomSector = ⊥ ↔ p ∈ A.rightIdeal := by
    rw [Ap.phantomSector_eq_bot_iff.1]
    constructor
    · intro h0
      have h0val : (p * A.phantomIdempotent).val = 0 := by
        have h1 : Ap.phantomIdempotent.val.val = 0 := by rw [h0]; rfl
        rw [hval, hpe_val] at h1
        exact h1
      have hp_eq : p = p * A.coniveauIdempotent := by
        have h1 : p * A.phantomIdempotent = 0 := Subtype.ext h0val
        have h2 := congrArg (fun z ↦ p * z) A.coniveauIdempotent_add_phantomIdempotent
        rw [mul_add, mul_one, h1, add_zero] at h2
        exact h2.symm
      rw [hp_eq, hcomm_con]
      exact A.rightIdeal_mul_right p hcA_R
    · intro hpR
      have hp_eq : A.coniveauIdempotent * p = p :=
        (A.mem_rightIdeal_iff_coniveauIdempotent_mul p).mp hpR
      have hpe0 : A.phantomIdempotent * p = 0 := by
        have h := congrArg (fun z ↦ z * p) A.coniveauIdempotent_add_phantomIdempotent
        rw [add_mul, one_mul, hp_eq] at h
        exact add_left_cancel (h.trans (add_zero p).symm)
      rw [hpe_eq]
      apply Subtype.ext; apply Subtype.ext
      change (p * A.phantomIdempotent * p).val = 0
      rw [mul_assoc, hpe0, mul_zero]; rfl
  exact ⟨hval, htr, hbot⟩

/-- **CENTRAL PHANTOM SURVIVAL LAW IN A FULL CORNER (`fullCorner_centralPhantom_survival`)**:
Without REQUIRING centrality or commutation with `e_Ph`, for any full `⋆`-idempotent `p`
(`A.centralSupport p = 1`, i.e., `p A p` is Morita equivalent!):
1. `tr(p * z_Ph(A)) ≤ tr(z_Ph(p A p))`,
2. `z_Ph(p A p) = 0 → z_Ph(A) = 0`,
3. `P(p A p) = ⊥ → z_Ph(A) = 0` (a central phantom can never be killed in any Morita corner!). -/
theorem fullCorner_centralPhantom_survival (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1) :
    let Ap := A.corner p hp_sq hp_star
    A.hdgTr (p * A.centralPhantomIdempotent) ≤ Ap.hdgTr Ap.centralPhantomIdempotent ∧
    (Ap.centralPhantomIdempotent = 0 → A.centralPhantomIdempotent = 0) ∧
    (Ap.phantomSector = ⊥ → A.centralPhantomIdempotent = 0) := by
  intro Ap
  have hzP_props := A.central_and_bridgeable_phantom_decomp
  have hzP_star : A.hdgStar A.centralPhantomIdempotent = A.centralPhantomIdempotent :=
    hzP_props.1.1
  have hzP_sq : A.centralPhantomIdempotent * A.centralPhantomIdempotent =
      A.centralPhantomIdempotent := hzP_props.1.2
  have hzP_cent : ∀ x : A.hdgSub, x * A.centralPhantomIdempotent =
      A.centralPhantomIdempotent * x := hzP_props.2.2.2.1
  have hmem_pz : p.val * (p * A.centralPhantomIdempotent).val * p.val =
      (p * A.centralPhantomIdempotent).val := by
    have h : p * (p * A.centralPhantomIdempotent) * p = p * A.centralPhantomIdempotent := by
      calc p * (p * A.centralPhantomIdempotent) * p
          = (p * p) * (A.centralPhantomIdempotent * p) := by simp only [mul_assoc]
        _ = p * (p * A.centralPhantomIdempotent) := by rw [hp_sq, hzP_cent p]
        _ = (p * p) * A.centralPhantomIdempotent := by rw [← mul_assoc]
        _ = p * A.centralPhantomIdempotent := by rw [hp_sq]
    exact congrArg Subtype.val h
  let pz : Ap.hdgSub :=
    ⟨⟨(p * A.centralPhantomIdempotent).val, hmem_pz⟩, (p * A.centralPhantomIdempotent).prop⟩
  have hpz_star : Ap.hdgStar pz = pz := by
    apply Subtype.ext; apply Subtype.ext
    change A.starOp (p * A.centralPhantomIdempotent).val = (p * A.centralPhantomIdempotent).val
    have h : A.hdgStar (p * A.centralPhantomIdempotent) = p * A.centralPhantomIdempotent := by
      rw [A.hdgStar_mul, hp_star, hzP_star, hzP_cent p]
    exact congrArg Subtype.val h
  have hpz_sq : pz * pz = pz := by
    apply Subtype.ext; apply Subtype.ext
    change (p * A.centralPhantomIdempotent).val * (p * A.centralPhantomIdempotent).val =
      (p * A.centralPhantomIdempotent).val
    have h : (p * A.centralPhantomIdempotent) * (p * A.centralPhantomIdempotent) =
        p * A.centralPhantomIdempotent := by
      calc (p * A.centralPhantomIdempotent) * (p * A.centralPhantomIdempotent)
          = p * (A.centralPhantomIdempotent * p) * A.centralPhantomIdempotent := by
            simp only [mul_assoc]
        _ = (p * p) * (A.centralPhantomIdempotent * A.centralPhantomIdempotent) := by
            rw [← hzP_cent p]; simp only [mul_assoc]
        _ = p * A.centralPhantomIdempotent := by rw [hp_sq, hzP_sq]
    exact congrArg Subtype.val h
  have hpz_ortho : pz ∈ Ap.starOrtho Ap.twoSidedConiveauIdeal := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ Ap.starInner y pz = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, r, hr, rfl⟩
      change A.tr (A.starOp (a.val.val * r.val.val) * (p * A.centralPhantomIdempotent).val) = 0
      let a' : A.hdgSub := ⟨a.val.val, a.prop⟩
      let r' : A.hdgSub := ⟨r.val.val, r.prop⟩
      have har'_J : a' * r' ∈ A.twoSidedConiveauIdeal :=
        A.twoSidedConiveauIdeal_mul_left a' (A.rightIdeal_le_twoSidedConiveauIdeal hr)
      have hzp_zero : (a' * r') * A.centralPhantomIdempotent = 0 := by
        have h2s := A.twoSidedIdeal_proj_central A.twoSidedConiveauIdeal
          A.twoSidedConiveauIdeal_mul_right A.twoSidedConiveauIdeal_mul_left
        have hmul : A.centralConiveauIdempotent * (a' * r') = a' * r' :=
          (h2s.2.2.2.1 (a' * r')).mp har'_J
        have hcent_c : (a' * r') * A.centralConiveauIdempotent =
            A.centralConiveauIdempotent * (a' * r') := h2s.2.2.1 (a' * r')
        have hmul' : (a' * r') * A.centralConiveauIdempotent = a' * r' :=
          hcent_c.trans hmul
        change (a' * r') * (1 - A.centralConiveauIdempotent) = 0
        rw [mul_sub, mul_one, hmul', sub_self]
      have hstar_zero : A.hdgStar (a' * r') * A.centralPhantomIdempotent = 0 := by
        have h := congrArg A.hdgStar hzp_zero
        rw [A.hdgStar_mul, hzP_star, map_zero, ← hzP_cent] at h
        exact h
      have hmul_zero : A.hdgStar (a' * r') * (p * A.centralPhantomIdempotent) = 0 := by
        rw [hzP_cent p, ← mul_assoc, hstar_zero, zero_mul]
      have hval0 : A.starOp (a.val.val * r.val.val) * (p * A.centralPhantomIdempotent).val = 0 :=
        congrArg Subtype.val hmul_zero
      rw [hval0, map_zero]
    · rw [Ap.starInner_zero_left]
    · intro u v _ _ hu hv; rw [Ap.starInner_add_left, hu, hv, add_zero]
    · intro q u _ hu; rw [Ap.starInner_smul_left, hu, mul_zero]
  have h2sAp := Ap.twoSidedIdeal_proj_central Ap.twoSidedConiveauIdeal
    Ap.twoSidedConiveauIdeal_mul_right Ap.twoSidedConiveauIdeal_mul_left
  have hzc_pz : Ap.centralConiveauIdempotent * pz = 0 :=
    (h2sAp.2.2.2.2 pz).mp hpz_ortho
  have hzP_pz : Ap.centralPhantomIdempotent * pz = pz := by
    change (1 - Ap.centralConiveauIdempotent) * pz = pz
    rw [sub_mul, one_mul, hzc_pz, sub_zero]
  have hzP_Ap_props := Ap.central_and_bridgeable_phantom_decomp
  have hpz_zP : pz * Ap.centralPhantomIdempotent = pz :=
    (hzP_Ap_props.2.2.2.1 pz).trans hzP_pz
  let diff := Ap.centralPhantomIdempotent - pz
  have hdiff_star : Ap.hdgStar diff = diff := by
    dsimp only [diff]; rw [map_sub, hzP_Ap_props.1.1, hpz_star]
  have hdiff_sq : diff * diff = diff := by
    dsimp only [diff]
    rw [mul_sub, sub_mul, sub_mul, hzP_Ap_props.1.2, hzP_pz, hpz_zP, hpz_sq]; abel
  have hdiff_nn : 0 ≤ Ap.hdgTr diff := by
    have h := Ap.starInner_nonneg diff
    change 0 ≤ Ap.hdgTr (Ap.hdgStar diff * diff) at h
    rwa [hdiff_star, hdiff_sq] at h
  have htr_le :
      A.hdgTr (p * A.centralPhantomIdempotent) ≤ Ap.hdgTr Ap.centralPhantomIdempotent := by
    have hsub : Ap.hdgTr diff =
        Ap.hdgTr Ap.centralPhantomIdempotent - A.hdgTr (p * A.centralPhantomIdempotent) := by
      dsimp only [diff]; rw [map_sub]; rfl
    linarith
  have hz_imp : Ap.centralPhantomIdempotent = 0 → A.centralPhantomIdempotent = 0 := by
    intro h0
    have hpz0 : pz = 0 := by rw [← hzP_pz, h0, zero_mul]
    have hpz_val : p * A.centralPhantomIdempotent = 0 :=
      Subtype.ext (congrArg (fun w : Ap.hdgSub ↦ w.val.val) hpz0)
    have h1_mem : (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p :=
      (A.centralSupport_spec p).2.2.2.mp hfull
    have hkill : ∀ y ∈ A.twoSidedIdealGenerated p, y * A.centralPhantomIdempotent = 0 := by
      intro y hy
      refine Submodule.span_induction
        (p := fun w _ ↦ w * A.centralPhantomIdempotent = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a, b, rfl⟩
        calc (a * p * b) * A.centralPhantomIdempotent
            = a * p * (b * A.centralPhantomIdempotent) := by simp only [mul_assoc]
          _ = a * p * (A.centralPhantomIdempotent * b) := by rw [hzP_cent b]
          _ = a * (p * A.centralPhantomIdempotent) * b := by simp only [mul_assoc]
          _ = 0 := by rw [hpz_val, mul_zero, zero_mul]
      · rw [zero_mul]
      · intro u v _ _ hu hv; rw [add_mul, hu, hv, add_zero]
      · intro q u _ hu; rw [smul_mul_assoc, hu, smul_zero]
    have h1z := hkill 1 h1_mem
    rwa [one_mul] at h1z
  have hP_imp : Ap.phantomSector = ⊥ → A.centralPhantomIdempotent = 0 := fun hbot ↦
    hz_imp (hzP_Ap_props.2.2.2.2.2.2.2.mp (Ap.phantomSector_eq_bot_iff.1.mp hbot)).1
  exact ⟨htr_le, hz_imp, hP_imp⟩

/-- **TWO-SIDED MORITA INVARIANCE (`fullCorner_morita_phantom_iff_of_twoSided`)**:
When `e_br(A) = 0` (`A.rightIdeal` is two-sided), for every full `⋆`-idempotent `p` the corner `p A p`
satisfies exact Morita phantom invariance:
`P(p A p) = ⊥ ↔ P(A) = ⊥`, `z_Ph(p A p) = 0 ↔ z_Ph(A) = 0`, and `e_br(p A p) = 0`! -/
theorem fullCorner_morita_phantom_iff_of_twoSided (p : A.hdgSub)
    (hp_sq : p * p = p) (hp_star : A.hdgStar p = p)
    (hfull : A.centralSupport p = 1)
    (hnoBr : A.bridgeablePhantomIdempotent = 0) :
    let Ap := A.corner p hp_sq hp_star
    (Ap.phantomSector = ⊥ ↔ A.phantomSector = ⊥) ∧
    (Ap.centralPhantomIdempotent = 0 ↔ A.centralPhantomIdempotent = 0) ∧
    Ap.bridgeablePhantomIdempotent = 0 := by
  intro Ap
  have hcent_ePh : ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x :=
    A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.1.mp hnoBr
  have he_eq_z : A.phantomIdempotent = A.centralPhantomIdempotent := by
    have h := A.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
    rw [hnoBr, add_zero] at h
    exact h
  have hnc := A.nonCentralCorner_phantom_eq_of_commute p hp_sq hp_star (hcent_ePh p)
  have hsurv := A.fullCorner_centralPhantom_survival p hp_sq hp_star hfull
  have hAp_cent : ∀ x : Ap.hdgSub, x * Ap.phantomIdempotent = Ap.phantomIdempotent * x := by
    intro x
    apply Subtype.ext; apply Subtype.ext
    change x.val.val * Ap.phantomIdempotent.val.val = Ap.phantomIdempotent.val.val * x.val.val
    rw [hnc.1]
    have hpe : p * A.phantomIdempotent * p = p * A.phantomIdempotent := by
      rw [mul_assoc, ← hcent_ePh p, ← mul_assoc, hp_sq]
    rw [hpe]
    have hxp : x.val.val * p.val = x.val.val := by
      have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
      calc x.val.val * p.val = (p.val * x.val.val * p.val) * p.val := by rw [x.val.prop]
        _ = p.val * x.val.val * (p.val * p.val) := by simp only [mul_assoc]
        _ = x.val.val := by rw [hpp, x.val.prop]
    have hpx : p.val * x.val.val = x.val.val := by
      have hpp : p.val * p.val = p.val := congrArg Subtype.val hp_sq
      calc p.val * x.val.val = p.val * (p.val * x.val.val * p.val) := by rw [x.val.prop]
        _ = (p.val * p.val) * x.val.val * p.val := by simp only [mul_assoc]
        _ = x.val.val := by rw [hpp, x.val.prop]
    have hx_e : x.val.val * A.phantomIdempotent.val = A.phantomIdempotent.val * x.val.val :=
      congrArg Subtype.val (hcent_ePh ⟨x.val.val, x.prop⟩)
    have hpe_c : p.val * A.phantomIdempotent.val = A.phantomIdempotent.val * p.val :=
      congrArg Subtype.val (hcent_ePh p)
    change x.val.val * (p.val * A.phantomIdempotent.val) =
      (p.val * A.phantomIdempotent.val) * x.val.val
    calc x.val.val * (p.val * A.phantomIdempotent.val)
        = (x.val.val * p.val) * A.phantomIdempotent.val := by rw [mul_assoc]
      _ = x.val.val * A.phantomIdempotent.val := by rw [hxp]
      _ = A.phantomIdempotent.val * x.val.val := hx_e
      _ = A.phantomIdempotent.val * (p.val * x.val.val) := by rw [hpx]
      _ = (A.phantomIdempotent.val * p.val) * x.val.val := by rw [mul_assoc]
      _ = (p.val * A.phantomIdempotent.val) * x.val.val := by rw [hpe_c]
  have hAp_br0 : Ap.bridgeablePhantomIdempotent = 0 :=
    Ap.central_and_bridgeable_phantom_decomp.2.2.2.2.2.1.mpr hAp_cent
  have hP_iff : Ap.phantomSector = ⊥ ↔ A.phantomSector = ⊥ := by
    constructor
    · intro hbot
      have hz0 := hsurv.2.2 hbot
      rw [A.phantomSector_eq_bot_iff.1, he_eq_z]
      exact hz0
    · intro hbot
      have h1R : (1 : A.hdgSub) ∈ A.rightIdeal :=
        A.phantomSector_eq_bot_iff.2.2.1.mp (A.phantomSector_eq_bot_iff.1.mp hbot)
      have hpR : p ∈ A.rightIdeal := by
        have := A.rightIdeal_mul_right p h1R
        rwa [one_mul] at this
      exact hnc.2.2.mpr hpR
  have hz_iff : Ap.centralPhantomIdempotent = 0 ↔ A.centralPhantomIdempotent = 0 := by
    constructor
    · exact hsurv.2.1
    · intro hz0
      have heA0 : A.phantomIdempotent = 0 := he_eq_z.trans hz0
      have hbotAp : Ap.phantomSector = ⊥ := hP_iff.mpr (A.phantomSector_eq_bot_iff.1.mpr heA0)
      exact (Ap.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp
        (Ap.phantomSector_eq_bot_iff.1.mp hbotAp)).1
  exact ⟨hP_iff, hz_iff, hAp_br0⟩

end NonCentralCornersAndMorita

end ConiveauStarAlgebra

/-- **CONCRETE `M_2(ℚ)` CORNER COMPRESSION TRAP (`matrix2_fullCorner_bridgeable_becomes_central`)**:
On `matrix2BridgeableModel` (`M_2(ℚ)`, `R = E₀₀ M_2`, `z_Ph = 0`, `e_br = E₁₁ ≠ 0`):
1. Both `p₀ = E₀₀` and `p₁ = E₁₁` are **FULL** `⋆`-idempotents (`centralSupport = 1`);
2. In the full corner `p₁ = E₁₁`, the bridgeable phantom turns into a **central phantom**
   (`z_Ph(E₁₁ M₂ E₁₁) = 1 ≠ 0`, `e_br = 0`, `tr = 1`);
3. In the full corner `p₀ = E₀₀`, the phantom vanishes completely (`P(E₀₀ M₂ E₀₀) = ⊥`)! -/
theorem matrix2_fullCorner_bridgeable_becomes_central :
    let A := matrix2BridgeableModel
    let p0 := matE 0 0
    let p1 := matE 1 1
    have hp0_sq : p0 * p0 = p0 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (stdMatE 0 0 * stdMatE 0 0) i j = stdMatE 0 0 i j
      fin_cases i <;> fin_cases j <;> simp [stdMatE, Matrix.mul_apply]
    have hp0_star : A.hdgStar p0 = p0 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (stdMatE 0 0)ᵀ i j = stdMatE 0 0 i j
      fin_cases i <;> fin_cases j <;> simp [stdMatE]
    have hp1_sq : p1 * p1 = p1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (stdMatE 1 1 * stdMatE 1 1) i j = stdMatE 1 1 i j
      fin_cases i <;> fin_cases j <;> simp [stdMatE, Matrix.mul_apply]
    have hp1_star : A.hdgStar p1 = p1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (stdMatE 1 1)ᵀ i j = stdMatE 1 1 i j
      fin_cases i <;> fin_cases j <;> simp [stdMatE]
    A.centralSupport p0 = 1 ∧
    A.centralSupport p1 = 1 ∧
    A.centralPhantomIdempotent = 0 ∧
    (A.corner p1 hp1_sq hp1_star).centralPhantomIdempotent = 1 ∧
    (A.corner p1 hp1_sq hp1_star).centralPhantomIdempotent ≠ 0 ∧
    (A.corner p1 hp1_sq hp1_star).bridgeablePhantomIdempotent = 0 ∧
    (A.corner p0 hp0_sq hp0_star).phantomSector = ⊥ := by
  intro A p0 p1 hp0_sq hp0_star hp1_sq hp1_star
  have hex := matrix2BridgeableModel_exact_structure
  have h1_in_p0 : (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p0 := by
    have h1 : (1 : A.hdgSub) = matE 0 0 * p0 * matE 0 0 + matE 1 0 * p0 * matE 0 1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (1 : Matrix (Fin 2) (Fin 2) ℚ) i j =
        (stdMatE 0 0 * stdMatE 0 0 * stdMatE 0 0 +
          stdMatE 1 0 * stdMatE 0 0 * stdMatE 0 1) i j
      fin_cases i <;> fin_cases j <;>
        simp [stdMatE, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨matE 0 0, matE 0 0, rfl⟩)
      (Submodule.subset_span ⟨matE 1 0, matE 0 1, rfl⟩)
  have h1_in_p1 : (1 : A.hdgSub) ∈ A.twoSidedIdealGenerated p1 := by
    have h1 : (1 : A.hdgSub) = matE 0 1 * p1 * matE 1 0 + matE 1 1 * p1 * matE 1 1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      change (1 : Matrix (Fin 2) (Fin 2) ℚ) i j =
        (stdMatE 0 1 * stdMatE 1 1 * stdMatE 1 0 +
          stdMatE 1 1 * stdMatE 1 1 * stdMatE 1 1) i j
      fin_cases i <;> fin_cases j <;>
        simp [stdMatE, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨matE 0 1, matE 1 0, rfl⟩)
      (Submodule.subset_span ⟨matE 1 1, matE 1 1, rfl⟩)
  have hfull0 : A.centralSupport p0 = 1 := (A.centralSupport_spec p0).2.2.2.mpr h1_in_p0
  have hfull1 : A.centralSupport p1 = 1 := (A.centralSupport_spec p1).2.2.2.mpr h1_in_p1
  have hcomm0 : p0 * A.phantomIdempotent = A.phantomIdempotent * p0 := by
    rw [hex.1]
    apply Subtype.ext; apply Matrix.ext; intro i j
    change (stdMatE 0 0 * stdMatE 1 1) i j = (stdMatE 1 1 * stdMatE 0 0) i j
    fin_cases i <;> fin_cases j <;> simp [stdMatE, Matrix.mul_apply]
  have hcomm1 : p1 * A.phantomIdempotent = A.phantomIdempotent * p1 := by
    rw [hex.1]
  have hnc0 := A.nonCentralCorner_phantom_eq_of_commute p0 hp0_sq hp0_star hcomm0
  have hnc1 := A.nonCentralCorner_phantom_eq_of_commute p1 hp1_sq hp1_star hcomm1
  have hp0_R : p0 ∈ A.rightIdeal := ⟨by simp [p0, matE, stdMatE], by simp [p0, matE, stdMatE]⟩
  have hAp0_bot : (A.corner p0 hp0_sq hp0_star).phantomSector = ⊥ := hnc0.2.2.mpr hp0_R
  let Ap1 := A.corner p1 hp1_sq hp1_star
  have hAp1_ePh : Ap1.phantomIdempotent = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change Ap1.phantomIdempotent.val.val = p1.val
    rw [hnc1.1, hex.1]
    change (p1 * p1 * p1).val = p1.val
    rw [hp1_sq, hp1_sq]
  have hAp1_br0 : Ap1.bridgeablePhantomIdempotent = 0 := by
    refine Ap1.central_and_bridgeable_phantom_decomp.2.2.2.2.2.1.mpr fun x ↦ ?_
    rw [hAp1_ePh, mul_one, one_mul]
  have hAp1_zP1 : Ap1.centralPhantomIdempotent = 1 := by
    have h := Ap1.central_and_bridgeable_phantom_decomp.2.2.2.2.1.1
    rw [hAp1_ePh, hAp1_br0, add_zero] at h
    exact h.symm
  have hAp1_1ne0 : (1 : Ap1.hdgSub) ≠ 0 := by
    intro h0
    have hval : (p1.val : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := by
      have h := congrArg (fun w : Ap1.hdgSub ↦ w.val.val) h0
      exact congrFun (congrFun h 1) 1
    simp [p1, matE, stdMatE] at hval
  exact ⟨hfull0, hfull1, hex.2.2.2.1, hAp1_zP1, by rwa [hAp1_zP1], hAp1_br0, hAp0_bot⟩

-- === SECTION 3: Finite Group Unitary Reynolds Averaging & Geometric Trace Preservation ===

namespace ConiveauStarAlgebra

section ReynoldsAveraging

variable (A : ConiveauStarAlgebra.{u})

/-- **FINITE GROUP UNITARY REYNOLDS AVERAGING OPERATOR (`reynoldsOp`)**:
`ℛ_G(x) := |G|⁻¹ • ∑_{g ∈ G} u(g) * x * u(g⁻¹)`. -/
def reynoldsOp {G : Type*} [Group G] [Fintype G] (u : G → A.hdgSub) :
    A.hdgSub →ₗ[ℚ] A.hdgSub where
  toFun x := ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, u g * x * u g⁻¹
  map_add' x y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_add, add_mul]
  map_smul' q x := by
    rw [RingHom.id_apply, ← smul_comm ((Fintype.card G : ℚ)⁻¹) q]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]

/-- **REYNOLDS AVERAGING LANDS IN THE COMMUTANT (`reynoldsOp_mem_commutant`)**:
For every `x ∈ A.hdgSub`, `ℛ_G(x) ∈ C_A(u(G))` and elements in the commutant remain fixed! -/
theorem reynoldsOp_mem_commutant {G : Type*} [Group G] [Fintype G]
    (u : G → A.hdgSub) (hu_one : u 1 = 1) (hu_mul : ∀ g h : G, u (g * h) = u g * u h) :
    (∀ x : A.hdgSub, (A.reynoldsOp u x).val ∈ A.commutantSubalgebra (Set.range u)) ∧
    (∀ x : A.hdgSub, x.val ∈ A.commutantSubalgebra (Set.range u) → A.reynoldsOp u x = x) := by
  have hcard_ne : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : G)⟩).ne'
  have hu_inv : ∀ g : G, u g⁻¹ * u g = 1 ∧ u g * u g⁻¹ = 1 := fun g ↦
    ⟨by rw [← hu_mul, inv_mul_cancel, hu_one], by rw [← hu_mul, mul_inv_cancel, hu_one]⟩
  constructor
  · intro x
    refine ⟨(A.reynoldsOp u x).prop, ?_⟩
    rintro _ ⟨h, rfl⟩
    have hcomm : A.reynoldsOp u x * u h = u h * A.reynoldsOp u x := by
      dsimp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
      congr 1
      have hreidx : ∑ g : G, u g * x * u g⁻¹ * u h =
          ∑ g : G, u (h * g) * x * u (h * g)⁻¹ * u h :=
        (Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ u g * x * u g⁻¹ * u h).symm
      rw [hreidx]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [mul_inv_rev, hu_mul h g, hu_mul g⁻¹ h⁻¹]
      calc (u h * u g) * x * (u g⁻¹ * u h⁻¹) * u h
          = u h * (u g * x * u g⁻¹) * (u h⁻¹ * u h) := by simp only [mul_assoc]
        _ = u h * (u g * x * u g⁻¹) := by rw [(hu_inv h).1, mul_one]
    exact congrArg Subtype.val hcomm
  · intro x hx
    dsimp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ g : G, u g * x * u g⁻¹ = x := fun g ↦ by
      have hcomm : x * u g⁻¹ = u g⁻¹ * x := Subtype.ext (hx.2 (u g⁻¹) ⟨g⁻¹, rfl⟩)
      calc u g * x * u g⁻¹ = u g * (x * u g⁻¹) := by rw [mul_assoc]
        _ = u g * (u g⁻¹ * x) := by rw [hcomm]
        _ = (u g * u g⁻¹) * x := by rw [← mul_assoc]
        _ = x := by rw [(hu_inv g).2, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]

/-- **REYNOLDS IS AN ORTHOGONAL CONTRACTIVE `⋆`-PROJECTION (`reynoldsOp_orthoProj_and_contractive`)**:
For every unitary representation `u` (`u(g)⋆ = u(g⁻¹)`), `ℛ_G` is:
1. Idempotent (`ℛ_G(ℛ_G(x)) = ℛ_G(x)`),
2. `⋆`-compatible (`ℛ_G(x)⋆ = ℛ_G(x⋆)`),
3. Self-adjoint (`⟨ℛ_G(x), y⟩ = ⟨x, ℛ_G(y)⟩`),
4. Norm-contractive (`⟨ℛ_G(x), ℛ_G(x)⟩ ≤ ⟨x, x⟩`)! -/
theorem reynoldsOp_orthoProj_and_contractive {G : Type*} [Group G] [Fintype G]
    (u : G → A.hdgSub) (hu_one : u 1 = 1) (hu_mul : ∀ g h : G, u (g * h) = u g * u h)
    (hu_star : ∀ g : G, A.hdgStar (u g) = u g⁻¹) :
    (∀ x : A.hdgSub, A.reynoldsOp u (A.reynoldsOp u x) = A.reynoldsOp u x) ∧
    (∀ x : A.hdgSub, A.hdgStar (A.reynoldsOp u x) = A.reynoldsOp u (A.hdgStar x)) ∧
    (∀ x y : A.hdgSub, A.starInner (A.reynoldsOp u x) y = A.starInner x (A.reynoldsOp u y)) ∧
    (∀ x : A.hdgSub, A.starInner (A.reynoldsOp u x) (A.reynoldsOp u x) ≤ A.starInner x x) := by
  have hmc := A.reynoldsOp_mem_commutant u hu_one hu_mul
  have hidem : ∀ x : A.hdgSub, A.reynoldsOp u (A.reynoldsOp u x) = A.reynoldsOp u x :=
    fun x ↦ hmc.2 _ (hmc.1 x)
  have hstar : ∀ x : A.hdgSub, A.hdgStar (A.reynoldsOp u x) = A.reynoldsOp u (A.hdgStar x) := by
    intro x
    dsimp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [A.hdgStar_mul, A.hdgStar_mul, hu_star g⁻¹, hu_star g, inv_inv, mul_assoc]
  have hselfAdj : ∀ x y : A.hdgSub,
      A.starInner (A.reynoldsOp u x) y = A.starInner x (A.reynoldsOp u y) := by
    intro x y
    change A.hdgTr (A.hdgStar (A.reynoldsOp u x) * y) =
      A.hdgTr (A.hdgStar x * A.reynoldsOp u y)
    rw [hstar x]
    dsimp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Finset.sum_mul, Finset.mul_sum,
      map_sum, map_sum]
    congr 1
    have hreidx : ∑ g : G, A.hdgTr (u g * A.hdgStar x * u g⁻¹ * y) =
        ∑ g : G, A.hdgTr (u g⁻¹ * A.hdgStar x * u g⁻¹⁻¹ * y) :=
      (Equiv.sum_comp (Equiv.inv G) fun g ↦ A.hdgTr (u g * A.hdgStar x * u g⁻¹ * y)).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [inv_inv]
    calc A.hdgTr (u g⁻¹ * A.hdgStar x * u g * y)
        = A.hdgTr (u g⁻¹ * (A.hdgStar x * (u g * y))) := by simp only [mul_assoc]
      _ = A.hdgTr ((A.hdgStar x * (u g * y)) * u g⁻¹) := A.hdgTr_mul_comm _ _
      _ = A.hdgTr (A.hdgStar x * (u g * y * u g⁻¹)) := by simp only [mul_assoc]
  have hcontr : ∀ x : A.hdgSub,
      A.starInner (A.reynoldsOp u x) (A.reynoldsOp u x) ≤ A.starInner x x := by
    intro x
    let r := A.reynoldsOp u x
    have hpyth : A.starInner x x =
        A.starInner r r + A.starInner (x - r) (x - r) := by
      have hdecomp : x = r + (x - r) := (add_sub_cancel r x).symm
      have hortho : A.starInner r (x - r) = 0 := by
        change A.hdgTr (A.hdgStar r * (x - r)) = 0
        rw [mul_sub, map_sub]
        change A.starInner r x - A.starInner r r = 0
        rw [hselfAdj x r, hidem x, A.starInner_symm r x, sub_self]
      have hortho' : A.starInner (x - r) r = 0 := by
        rw [A.starInner_symm, hortho]
      conv_lhs => rw [hdecomp]
      rw [A.starInner_add_left, A.starInner_add_right, A.starInner_add_right,
        hortho, hortho', add_zero, zero_add]
    linarith [A.starInner_nonneg (x - r)]
  exact ⟨hidem, hstar, hselfAdj, hcontr⟩

/-- **REYNOLDS PHANTOM-FIXING & EQUIVARIANT TRACE PRESERVATION
(`reynoldsOp_fixes_phantomIdempotent_and_trace`)**:
When `u(g)` preserves the right ideal from the left:
1. `ℛ_G(e_Ph) = e_Ph`;
2. `ℛ_G(R) ≤ R` and `ℛ_G(P) ≤ P`;
3. For every `x ∈ A.hdgSub`, **`tr(x * e_Ph) = tr(ℛ_G(x) * e_Ph)`**! -/
theorem reynoldsOp_fixes_phantomIdempotent_and_trace {G : Type*} [Group G] [Fintype G]
    (u : G → A.hdgSub) (hu_one : u 1 = 1) (hu_mul : ∀ g h : G, u (g * h) = u g * u h)
    (hu_star : ∀ g : G, A.hdgStar (u g) = u g⁻¹)
    (hpres : ∀ g : G, ∀ r ∈ A.rightIdeal, u g * r ∈ A.rightIdeal) :
    A.reynoldsOp u A.phantomIdempotent = A.phantomIdempotent ∧
    (∀ r ∈ A.rightIdeal, A.reynoldsOp u r ∈ A.rightIdeal) ∧
    (∀ p ∈ A.phantomSector, A.reynoldsOp u p ∈ A.phantomSector) ∧
    (∀ x : A.hdgSub,
      A.hdgTr (x * A.phantomIdempotent) =
        A.hdgTr (A.reynoldsOp u x * A.phantomIdempotent)) := by
  have hS_star : ∀ s ∈ Set.range u, A.hdgStar s ∈ Set.range u := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (hu_star g).symm⟩
  have hS_pres : ∀ s ∈ Set.range u, ∀ r ∈ A.rightIdeal, s * r ∈ A.rightIdeal := by
    rintro _ ⟨g, rfl⟩ r hr
    exact hpres g r hr
  let B := A.commutantConiveauStarAlgebra (Set.range u) hS_star
  have he_eq : B.phantomIdempotent.val = A.phantomIdempotent.val :=
    (A.commutant_phantomIdempotent_eq (Set.range u) hS_star hS_pres).2.1
  have he_comm : A.phantomIdempotent.val ∈ A.commutantSubalgebra (Set.range u) := by
    rw [← he_eq]
    exact B.phantomIdempotent.prop
  have hmc := A.reynoldsOp_mem_commutant u hu_one hu_mul
  have hop := A.reynoldsOp_orthoProj_and_contractive u hu_one hu_mul hu_star
  have hfix : A.reynoldsOp u A.phantomIdempotent = A.phantomIdempotent :=
    hmc.2 A.phantomIdempotent he_comm
  have hR_pres : ∀ r ∈ A.rightIdeal, A.reynoldsOp u r ∈ A.rightIdeal := fun r hr ↦ by
    dsimp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ ?_)
    exact A.rightIdeal_mul_right (u g⁻¹) (hpres g r hr)
  have hP_pres : ∀ p ∈ A.phantomSector, A.reynoldsOp u p ∈ A.phantomSector := fun p hp ↦ by
    intro x hx
    rw [← hop.2.2.1 x p]
    refine hp (A.reynoldsOp u x) ?_
    rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hR_pres r hr))
    refine Submodule.mem_sup_left ((A.mem_leftIdeal_iff _).mpr ?_)
    rw [hop.2.1 l]
    exact hR_pres (A.hdgStar l) ((A.mem_leftIdeal_iff l).mp hl)
  have htr : ∀ x : A.hdgSub,
      A.hdgTr (x * A.phantomIdempotent) =
        A.hdgTr (A.reynoldsOp u x * A.phantomIdempotent) := fun x ↦ by
    have h1 : A.hdgTr (x * A.phantomIdempotent) =
        A.starInner (A.hdgStar x) A.phantomIdempotent := by
      change A.hdgTr (x * A.phantomIdempotent) =
        A.hdgTr (A.hdgStar (A.hdgStar x) * A.phantomIdempotent)
      rw [A.hdgStar_involutive]
    have h2 : A.hdgTr (A.reynoldsOp u x * A.phantomIdempotent) =
        A.starInner (A.hdgStar (A.reynoldsOp u x)) A.phantomIdempotent := by
      change A.hdgTr (A.reynoldsOp u x * A.phantomIdempotent) =
        A.hdgTr (A.hdgStar (A.hdgStar (A.reynoldsOp u x)) * A.phantomIdempotent)
      rw [A.hdgStar_involutive]
    rw [h1, h2, hop.2.1 x, hop.2.2.1 (A.hdgStar x) A.phantomIdempotent, hfix]
  exact ⟨hfix, hR_pres, hP_pres, htr⟩

end ReynoldsAveraging

end ConiveauStarAlgebra

section GeometricReynolds

variable {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]

/-- **GEOMETRIC FINITE GROUP REYNOLDS PHANTOM TRACE PRESERVATION
(`geometric_finiteGroup_reynolds_fixes_phantom`)**:
For a finite unitary symmetry group `u : G → End_ℚ(V)` preserving `coniveauOnePrimitiveHodge e`
on any `2m`-fold `X / Spec ℂ`, `ℛ_G(e_Ph) = e_Ph` and for every `x ∈ End_ℚ(V)`,
`tr(x * e_Ph) = tr(ℛ_G(x) * e_Ph)`! -/
theorem geometric_finiteGroup_reynolds_fixes_phantom (e : ProjectiveEmbedding toSpecX)
    {G : Type*} [Group G] [Fintype G]
    (u : G → (geometricConiveauStarAlgebra (m := m) e).hdgSub)
    (hu_one : u 1 = 1) (hu_mul : ∀ g h : G, u (g * h) = u g * u h)
    (hu_star : ∀ g : G, (geometricConiveauStarAlgebra (m := m) e).hdgStar (u g) = u g⁻¹)
    (hu_con : ∀ g : G, ∀ v ∈ coniveauOnePrimitiveHodge (m := m) e,
      geomEndOf (m := m) e (u g) v ∈ coniveauOnePrimitiveHodge (m := m) e) :
    let A := geometricConiveauStarAlgebra (m := m) e
    A.reynoldsOp u A.phantomIdempotent = A.phantomIdempotent ∧
    ∀ x : A.hdgSub,
      A.hdgTr (x * A.phantomIdempotent) =
        A.hdgTr (A.reynoldsOp u x * A.phantomIdempotent) := by
  intro A
  have hpres : ∀ g : G, ∀ r ∈ A.rightIdeal, u g * r ∈ A.rightIdeal := fun g r hr ↦
    geometric_automorphism_preserves_rightIdeal_left (m := m) e (geomEndOf (m := m) e (u g))
      (hu_con g) r hr
  have h := A.reynoldsOp_fixes_phantomIdempotent_and_trace u hu_one hu_mul hu_star hpres
  exact ⟨h.1, h.2.2.2⟩

end GeometricReynolds

end HodgeConjecture.DefectAlgebra
