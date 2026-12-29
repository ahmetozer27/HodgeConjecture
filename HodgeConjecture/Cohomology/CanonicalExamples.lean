/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Concrete Zero-Free-Field Benchmarks for `ℙ^N_ℂ` (`ℙ¹_ℂ`, `ℙ²_ℂ`)

This module constructs genuine, non-vacuous zero-free-field canonical benchmarks for complex
projective spaces `ℙ^N_ℂ` (`N : ℕ`) using ALL canonical Phase 18–24 definitions directly on
`ProjSpaceComplex.{u} N` and `projSpaceToSpecC.{u} N`:
- `projSpaceEvenCohomEquivRat`: canonical `ℚ ≃ₗ[ℚ] H^{2p}_sing(ℙ^N_ℂ(ℂ), ℚ)` for `p ≤ N`,
- `projSpaceHyperplaneIntersectStep`: explicit linear-subspace hyperplane intersection along the
  standard flag `L_{N, 0} ⊃ L_{N, 1} ⊃ ... ⊃ L_{N, N}`,
- `projSpace1_finrank_H2`: `dim_ℚ H²_sing(ℙ¹_ℂ(ℂ), ℚ) = 1`,
- `projSpace1_pointCycle_traceTop` & `projSpace1_pointCycle_cycleClassMap_ne_zero`: explicit point
  cycle on `ℙ¹_ℂ` with `traceTop = 1` and nonzero canonical cycle class,
- `projSpace1_anyPoint_cycleClassMap_ne_zero`: EVERY complex point `pt : ℙ¹_ℂ(ℂ)` defines a
  codimension-1 point cycle with nonzero canonical cycle class,
- `projSpace2_finrank_even` and `projSpace2_cycleClassMap_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Statement
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

-- === SECTION 1: `ℙ^N_ℂ` Hyperplane Intersection Operator ===

/-- `ℚ`-linear embedding `q ↦ q • [η]` into `RationalCodimCycle X p` for a fixed codimension-`p`
point `η : X`. -/
def singleCodimCycleHom {X : Scheme.{u}} {p : ℕ} (η : X)
    (hη : Order.coheight η = (p : ℕ∞)) : ℚ →ₗ[ℚ] RationalCodimCycle X p where
  toFun q := singleCodimCycle η hη q
  map_add' q₁ q₂ := by
    classical
    apply Subtype.ext; ext x
    change Function.locallyFinsuppWithin.single η (q₁ + q₂) x =
      Function.locallyFinsuppWithin.single η q₁ x +
      Function.locallyFinsuppWithin.single η q₂ x
    by_cases hx : x = η <;> simp [Function.locallyFinsuppWithin.single_apply, hx]
  map_smul' r q := by
    classical
    apply Subtype.ext; ext x
    change Function.locallyFinsuppWithin.single η (r * q) x =
      r * Function.locallyFinsuppWithin.single η q x
    by_cases hx : x = η <;> simp [Function.locallyFinsuppWithin.single_apply, hx]

/-- For `p ≤ N`, the canonical `ℚ`-linear isomorphism
`ℚ ≃ₗ[ℚ] H^{2p}_sing(ℙ^N_ℂ(ℂ), ℚ)` sending `1 ↦ cl_p([L_{N, p}])`. -/
def projSpaceEvenCohomEquivRat (N p : ℕ) (hp : p ≤ N) :
    ℚ ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * p) :=
  let V :=
    RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * p)
  let η := projLinearSubspacePoint.{u} N p
  let hη := projLinearSubspacePoint_coheight.{u} N p hp
  let v : V :=
    irreducibleCycleClass (d := N) (p := p) (toSpecC := projSpaceToSpecC.{u} N) η hη
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V v) (by
    have hv : v ≠ 0 :=
      irreducibleCycleClass_ne_zero (d := N) (p := p) (toSpecC := projSpaceToSpecC.{u} N) η hη
    have hfin1 : Module.finrank ℚ V = 1 := by
      rw [projSpace_rationalSingularCohomology_finrank.{u} N (2 * p)]
      have hev : Even (2 * p) ∧ 2 * p ≤ 2 * N := ⟨⟨p, by omega⟩, by omega⟩
      simp [hev]
    have : Module.Finite ℚ V :=
      smoothProjective_rationalSingularCohomology_finite (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) (2 * p)
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      change q₁ • v = q₂ • v at hq
      have hsub : (q₁ - q₂) • v = 0 := by rw [sub_smul, hq, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact (hv h0).elim
    · intro α
      have hspan_top : Submodule.span ℚ ({v} : Set V) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hfin1.symm)
      have hmem : α ∈ Submodule.span ℚ ({v} : Set V) := by rw [hspan_top]; trivial
      exact Submodule.mem_span_singleton.mp hmem)

/-- **Canonical Step-by-Step Hyperplane Intersection on `ℙ^N_ℂ`**
(`projSpaceHyperplaneIntersectStep`):
for `p + 1 ≤ N`, maps `z ∈ Z^p(ℙ^N_ℂ)_ℚ` to the unique rational multiple of the standard linear
subspace `[L_{N, p+1}]` whose cycle class equals `L_e(cl_p(z)) ∈ H^{2(p+1)}_sing(ℙ^N_ℂ(ℂ), ℚ)`.
For `p + 1 > N`, returns `0` (matching `H^{2(p+1)}_sing(ℙ^N_ℂ(ℂ), ℚ) = 0`). -/
def projSpaceHyperplaneIntersectStep (N p : ℕ) :
    RationalCodimCycle (ProjSpaceComplex.{u} N) p →ₗ[ℚ]
      RationalCodimCycle (ProjSpaceComplex.{u} N) (p + 1) :=
  if hp : p + 1 ≤ N then
    (singleCodimCycleHom (projLinearSubspacePoint.{u} N (p + 1))
      (projLinearSubspacePoint_coheight.{u} N (p + 1) hp)).comp
      ((projSpaceEvenCohomEquivRat.{u} N (p + 1) hp).symm.toLinearMap.comp
        (((projSpaceIdEmbedding.{u} N).canonicalLefschetzStep p).comp
          (smoothProjective_canonicalCycleClassMap (d := N)
            (toSpecC := projSpaceToSpecC.{u} N) p)))
  else 0

theorem projSpace_cycleClassMap_hyperplaneIntersectStep (N p : ℕ)
    (z : RationalCodimCycle (ProjSpaceComplex.{u} N) p) :
    smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) (p + 1)
        (projSpaceHyperplaneIntersectStep.{u} N p z) =
      (projSpaceIdEmbedding.{u} N).canonicalLefschetzStep p
        (smoothProjective_canonicalCycleClassMap (d := N) (toSpecC := projSpaceToSpecC.{u} N) p
          z) := by
  dsimp only [projSpaceHyperplaneIntersectStep]
  split_ifs with hp
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, singleCodimCycleHom,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [smoothProjective_canonicalCycleClassMap_single (d := N)
      (toSpecC := projSpaceToSpecC.{u} N)
      (projLinearSubspacePoint.{u} N (p + 1))
      (projLinearSubspacePoint_coheight.{u} N (p + 1) hp)]
    exact (projSpaceEvenCohomEquivRat.{u} N (p + 1) hp).apply_symm_apply _
  · have : Subsingleton (RationalSingularCohomology
        (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * (p + 1))) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) (by omega : 2 * N < 2 * (p + 1))
    exact Subsingleton.elim _ _

-- === SECTION 2: Concrete `ℙ¹_ℂ` and `ℙ²_ℂ` Examples (Zero-Free-Field Gaplessness Audit) ===

/-- **Vacuity Exclusion Check 1 (`dim_ℚ H²_sing(ℂℙ¹, ℚ) = 1`)**:
the second rational singular cohomology of `ℙ¹_ℂ(ℂ)` has exact dimension `1`. -/
theorem projSpace1_finrank_H2 :
    Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2) = 1 := by
  rw [projSpace_rationalSingularCohomology_finrank.{u} 1 2]
  simp

/-- Explicit rational point cycle `[pt] ∈ Z¹(ℙ¹_ℂ)_ℚ` given by the standard origin point
`L_{1, 1} = [0 : 1] ∈ ℙ¹_ℂ`. -/
def projSpace1_pointCycle : RationalCodimCycle (ProjSpaceComplex.{u} 1) 1 :=
  singleCodimCycle (projLinearSubspacePoint.{u} 1 1)
    (projLinearSubspacePoint_coheight.{u} 1 1 le_rfl) 1

/-- **Vacuity Exclusion Check 2 (Trace Calibration `traceTop (cl_1([pt])) = 1`)** on `ℙ¹_ℂ`. -/
theorem projSpace1_pointCycle_traceTop :
    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)
      (smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
        projSpace1_pointCycle.{u}) = 1 := by
  dsimp only [projSpace1_pointCycle]
  rw [smoothProjective_canonicalCycleClassMap_single (d := 1)
    (toSpecC := projSpaceToSpecC.{u} 1), one_smul]
  exact smoothProjective_canonicalTraceTop_irreducibleCycleClass_top (d := 1)
    (toSpecC := projSpaceToSpecC.{u} 1) _ _

/-- **Vacuity Exclusion Check 3 (`cl_1([pt]) ≠ 0` on `ℙ¹_ℂ`)**:
the image of the point cycle `projSpace1_pointCycle` under `smoothProjective_canonicalCycleClassMap`
is strictly nonzero in `H²_sing(ℂℙ¹, ℚ)`. -/
theorem projSpace1_pointCycle_cycleClassMap_ne_zero :
    smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
      projSpace1_pointCycle.{u} ≠ 0 := by
  intro h0
  have htr := projSpace1_pointCycle_traceTop.{u}
  rw [h0, map_zero] at htr
  exact zero_ne_one htr

/-- Helper: every `ℂ`-point `pt` of `ℙ¹_ℂ` has scheme point of exact coheight `1`. -/
theorem projSpace1_complexPoint_coheight (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    Order.coheight pt.toSchemePoint = ((1 : ℕ) : ℕ∞) := by
  have htop :
      ⨆ i : Fin 2, Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} 1) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X 1 i⟩) (adjoin_X_eq_top.{u} 1)
  have hmem_top : pt.toSchemePoint ∈
      ⨆ i : Fin 2, Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X i) := by
    rw [htop]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem_top
  let U := projBasicOpen.{u} 1 i
  have hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} 1) (MvPolynomial.X i)
      (mem_projGrading_X 1 i) Nat.zero_lt_one
  let eAway : CommRingCat.of
      (HomogeneousLocalization.Away (projGrading.{u} 1) (MvPolynomial.X i)) ≅
      Γ(ProjSpaceComplex.{u} 1, U) :=
    Proj.basicOpenIsoAway (projGrading.{u} 1) (MvPolynomial.X i)
      (mem_projGrading_X 1 i) Nat.zero_lt_one
  let j₀ : { j : Fin 2 // j ≠ i } := ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩
  have hj₀_uniq : ∀ j : { j : Fin 2 // j ≠ i }, j = j₀ := fun ⟨j, hj⟩ ↦ by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    exact Subtype.ext hk.symm
  let ePolyMv : Polynomial (ULift.{u} ℂ) ≃+*
      MvPolynomial { j : Fin 2 // j ≠ i } (ULift.{u} ℂ) :=
    { toFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j₀)
      invFun := MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
      left_inv := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | monomial n a =>
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Polynomial.C_mul_X_pow_eq_monomial]
      right_inv := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, map_mul, hp, hj₀_uniq j, MvPolynomial.eval₂Hom_X',
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      map_mul' := map_mul _
      map_add' := map_add _ }
  let ePoly : Polynomial (ULift.{u} ℂ) ≃+* Γ(ProjSpaceComplex.{u} 1, U) :=
    (ePolyMv.trans (mvPolyEquivAway.{u} 1 i)).trans eAway.commRingCatIsoToRingEquiv
  let fOpen : Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))) ⟶ ProjSpaceComplex.{u} 1 :=
    Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom) ≫ hU.fromSpec
  have : IsIso (CommRingCat.ofHom ePoly.symm.toRingHom) :=
    (ePoly.symm.toCommRingCatIso).isIso_hom
  have : IsOpenImmersion hU.fromSpec :=
    inferInstanceAs (IsOpenImmersion (hU.isoSpec.inv ≫ U.ι))
  have : IsOpenImmersion fOpen :=
    IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom)) hU.fromSpec
  let qU : Spec Γ(ProjSpaceComplex.{u} 1, U) := hU.primeIdealOf ⟨pt.toSchemePoint, hi⟩
  let q : Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))) :=
    (Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU
  have hfq : fOpen q = pt.toSchemePoint := by
    change hU.fromSpec ((Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom))
      ((Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU)) = pt.toSchemePoint
    have hcomp :
        Spec.map (CommRingCat.ofHom ePoly.toRingHom) ≫
          Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom) = 𝟙 _ := by
      rw [← Spec.map_comp]
      have hring : CommRingCat.ofHom ePoly.symm.toRingHom ≫ CommRingCat.ofHom ePoly.toRingHom =
          𝟙 Γ(ProjSpaceComplex.{u} 1, U) := by
        apply CommRingCat.hom_ext; ext x; exact ePoly.apply_symm_apply x
      rw [hring]
      exact Spec.map_id _
    have hq_id : (Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom))
        ((Spec.map (CommRingCat.ofHom ePoly.toRingHom)) qU) = qU := by
      change (Spec.map (CommRingCat.ofHom ePoly.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ePoly.symm.toRingHom)) qU = qU
      rw [hcomp]; rfl
    rw [hq_id]
    exact hU.fromSpec_primeIdealOf ⟨pt.toSchemePoint, hi⟩
  have hco : Order.coheight pt.toSchemePoint = q.asIdeal.height := by
    rw [← hfq, coheight_eq_of_isOpenImmersion fOpen,
      ← idealHeight_eq_coheight (CommRingCat.of (Polynomial (ULift.{u} ℂ))) q]
  rw [hco]
  -- `q.asIdeal` is a nonzero prime ideal in the PID `ℂ[X]`, hence maximal of height `1`!
  have : q.asIdeal.IsPrime := q.isPrime
  have hne_bot : q.asIdeal ≠ ⊥ := by
    intro hbot
    have : IsProper (pt.val ≫ projSpaceToSpecC.{u} 1) := by rw [pt.property]; infer_instance
    have : IsProper pt.val := IsProper.of_comp pt.val (projSpaceToSpecC.{u} 1)
    have hrange : Set.range pt.val.base = {pt.toSchemePoint} := by
      ext y
      exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
        fun hy ↦ ⟨default, hy.symm⟩⟩
    have hclosed_pt : IsClosed ({pt.toSchemePoint} : Set (ProjSpaceComplex.{u} 1)) := by
      rw [← hrange]
      exact pt.val.isClosedMap.isClosed_range
    have hclosed_q : IsClosed ({q} : Set (Spec (CommRingCat.of (Polynomial (ULift.{u} ℂ))))) := by
      have hpre : fOpen ⁻¹' ({pt.toSchemePoint} : Set (ProjSpaceComplex.{u} 1)) = {q} := by
        ext r
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hr ↦ fOpen.isOpenEmbedding.injective (hr.trans hfq.symm),
          fun hr ↦ hr ▸ hfq⟩
      rw [← hpre]
      exact hclosed_pt.preimage fOpen.continuous
    have hmax : q.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hclosed_q
    rw [hbot] at hmax
    have hX_ne_top : (Ideal.span {Polynomial.X} : Ideal (Polynomial (ULift.{u} ℂ))) ≠ ⊤ := by
      intro h1
      have hmem1 : (1 : Polynomial (ULift.{u} ℂ)) ∈ Ideal.span {Polynomial.X} := by
        rw [h1]; trivial
      rcases Ideal.mem_span_singleton.mp hmem1 with ⟨p, hp⟩
      have h0 := congrArg (Polynomial.eval 0) hp
      simp at h0
    have hbot_eq := hmax.eq_of_le hX_ne_top bot_le
    have hX_mem : (Polynomial.X : Polynomial (ULift.{u} ℂ)) ∈ (⊥ : Ideal _) := by
      rw [hbot_eq]; exact Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX_mem)
  have hge : ((1 : ℕ) : ℕ∞) ≤ q.asIdeal.height := by
    have : (⊥ : Ideal (Polynomial (ULift.{u} ℂ))).IsPrime := Ideal.isPrime_bot
    have hlt : (⊥ : Ideal (Polynomial (ULift.{u} ℂ))) < q.asIdeal :=
      bot_lt_iff_ne_bot.mpr hne_bot
    calc ((1 : ℕ) : ℕ∞) = 0 + 1 := rfl
      _ ≤ (⊥ : Ideal (Polynomial (ULift.{u} ℂ))).height + 1 := by gcongr; exact zero_le
      _ ≤ q.asIdeal.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hle : q.asIdeal.height ≤ ((1 : ℕ) : ℕ∞) := by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal q.asIdeal
    have hkrull := Ideal.height_le_spanRank_toENat q.asIdeal q.isPrime.ne_top
    have hsr : q.asIdeal.spanRank ≤ (1 : Cardinal) := by
      rw [hg]
      simpa using Submodule.spanRank_span_le_card ({g} : Set (Polynomial (ULift.{u} ℂ)))
    calc q.asIdeal.height ≤ q.asIdeal.spanRank.toENat := hkrull
      _ ≤ (1 : Cardinal).toENat := OrderHomClass.mono Cardinal.toENat hsr
      _ = ((1 : ℕ) : ℕ∞) := by simp
  exact le_antisymm hle hge

/-- **Universal Non-Vanishing for ANY Point Cycle on `ℙ¹_ℂ`**:
for EVERY complex point `pt : ℙ¹_ℂ(ℂ)`, the point cycle `1 • [pt] ∈ Z¹(ℙ¹_ℂ)_ℚ` has nonzero image
under `smoothProjective_canonicalCycleClassMap 1`! -/
theorem projSpace1_anyPoint_cycleClassMap_ne_zero
    (pt : ComplexPoints (projSpaceToSpecC.{u} 1)) :
    smoothProjective_canonicalCycleClassMap (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 1
      (singleCodimCycle pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt) 1) ≠ 0 := by
  rw [smoothProjective_canonicalCycleClassMap_single (d := 1) (toSpecC := projSpaceToSpecC.{u} 1),
    one_smul]
  exact irreducibleCycleClass_ne_zero (d := 1) (p := 1) (toSpecC := projSpaceToSpecC.{u} 1)
    pt.toSchemePoint (projSpace1_complexPoint_coheight.{u} pt)

/-- **Vacuity Exclusion Check 4 (`ℙ²_ℂ` Even Cohomology Dimensions)**:
`dim_ℚ H^{2p}_sing(ℂℙ², ℚ) = 1` for every `p ≤ 2` (`H⁰`, `H²`, `H⁴`). -/
theorem projSpace2_finrank_even (p : ℕ) (hp : p ≤ 2) :
    Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 2)))
        (2 * p)) = 1 := by
  rw [projSpace_rationalSingularCohomology_finrank.{u} 2 (2 * p)]
  have h : Even (2 * p) ∧ 2 * p ≤ 2 * 2 := ⟨⟨p, by omega⟩, by omega⟩
  simp [h]

/-- **Vacuity Exclusion Check 5 (`ℙ²_ℂ` Non-Vanishing Cycle Class Maps)**:
`smoothProjective_canonicalCycleClassMap p ≠ 0` on `ℙ²_ℂ` for every codimension `p ≤ 2`. -/
theorem projSpace2_cycleClassMap_ne_zero (p : ℕ) (hp : p ≤ 2) :
    smoothProjective_canonicalCycleClassMap (d := 2) (toSpecC := projSpaceToSpecC.{u} 2) p ≠ 0 := by
  intro h0
  let η := projLinearSubspacePoint.{u} 2 p
  have hη : Order.coheight η = (p : ℕ∞) := projLinearSubspacePoint_coheight.{u} 2 p hp
  have hev := LinearMap.congr_fun h0 (singleCodimCycle η hη 1)
  rw [smoothProjective_canonicalCycleClassMap_single (d := 2) (toSpecC := projSpaceToSpecC.{u} 2),
    one_smul] at hev
  exact irreducibleCycleClass_ne_zero (d := 2) (p := p) (toSpecC := projSpaceToSpecC.{u} 2) η hη hev

end HodgeConjecture.Cohomology
