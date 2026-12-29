/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse
public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import HodgeConjecture.Research.FermatD70ThreefoldJoinAndHighDegreeCompleteness

/-!
# Phase 56D: General Fermat Hypersurface Scheme `X_d^n ⊂ ℙ^{n+1}_ℂ` (`∀ n, d ≥ 1`),
# `d = 70 #3*` Multi-Level (`m = 1..6`) Wall, `d = 33 → X₁₃₂⁴` First Level-Lifting
# Rescue & `8` New (`17` Total!) `m > 100` Universal (`∀ α`) Fermat 4-Fold Certificate

This standalone research module proves three main results on the Fermat hypersurfaces front
**without defining any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom
`axiom`, `0 opaque`, `0 native_decide`, zero Python dependencies!):

1. **Section 1 — General Fermat Hypersurface Scheme `X_d^n ⊂ ℙ^{n+1}_ℂ` (`∀ n ≥ 0, d ≥ 1`)**:
   - `fermatHomPoly n d`, `fermatHypersurfaceScheme n d`, `fermatHypersurfaceToSpecC n d`:
     For every dimension `n : ℕ` and every degree `d ≥ 1`, the reduced closed subscheme
     `X_d^n = V(∑_{i=0}^{n+1} X_i^d) ⊂ ℙ^{n+1}_ℂ`.
   - `instIsProjectiveFermatHypersurface` & `fermatHypersurface_smoothOfRelativeDimension`:
     Full projectivity (`IsProjectiveOverSpecC`) and smoothness of relative dimension `n`
     (`SmoothOfRelativeDimension n`) for **ALL** `n : ℕ` and `1 ≤ d`!
   - `fermatHypersurface_lowDim_clayHodge_unconditional`: Unconditional truth of the formal
     Clay Hodge Conjecture (`SatisfiesClayHodgeConjecture n`) for **ALL** `n ≤ 3` and `1 ≤ d`
     (all Fermat curves, surfaces, and 3-folds!).
   - `fermatHomPoly_diagAction_invariant`: Diagonal `μ_d^{n+2}` ring automorphism invariance.
2. **Section 2 — Universal Two-Pair Step Dichotomy, `d = 70 #3*` `m = 1..6` Multi-Level Dead-End
   Wall & First Level-Lifting Rescue Separation (`d = 33 → X₁₃₂⁴`)**:
   - `twoPairStep_dichotomy_of_noOpp_no33`: On any opposite-pair-free and `3+3`-free
     Shioda–Hodge 6-tuple, every `IsShiodaTwoPairStep` is either a trivial permutation or
     modifies exactly 2 coordinates.
   - `fermat_d70_thirdStar_multilevel_m1_to_m6_dead_end`: Across **ALL** levels **`m ∈ {1, 2, 3, 4, 5, 6}`**
     (`D ∈ {70, 140, 210, 280, 350, 420}`) and for **ALL `k : ℕ`**,
     `¬ ClosesToPure33ByTwoPairSteps k (70 * m) (fun i ↦ m * ![1, 20, 24, 42, 61, 62] i)`!
     (`m ∈ {1, 2, 4, 5}`: 1-element closed component; `m ∈ {3, 6}`: 2-element closed component!)
   - `fermat_d33_openOrbit_isolated_yet_rescued_in_X132`: While `α₃₃ = ![1, 4, 16, 22, 25, 31]`
     **cannot close inside `X₃₃⁴` for ALL `k : ℕ`**, it closes to pure `3+3` **in 1 step
     inside `X₁₃₂⁴`** via `× 4` level-lifting!
3. **Section 3 — `8` New (`17` Total!) `m > 100` All-Divisor Universal (`∀ α`) Fermat 4-Fold
   Closure (`X₁₁₁⁴, X₁₁₉⁴, X₁₂₃⁴, X₁₂₉⁴, X₁₃₂⁴, X₁₃₃⁴, X₁₃₄⁴, X₁₃₆⁴`)**:
   - First `5` odd composite `m > 100` degrees (`111, 119, 123, 129, 133`) + `3` even composite degrees
     (`132, 134, 136`, 100% closed in `≤ 2` steps via `X₁₃₂⁴` level-lifting rescue!).

## Referee-Transparent Scope Separation
- **Unconditionally proved in the Lean 4 kernel**: All `(n, d ≥ 1)` scheme smoothness,
  projectivity, and `n ≤ 3` formal Clay Hodge theorem of Section 1; the `d = 70 #3*` `m = 1..6` full
  two-pair dead end and `d = 33 → X₁₃₂⁴` level-lifting separation of Section 2; the `8` new (`17` total)
  `m > 100` universal `∀ α` closure certificates of Section 3.
- **Literature bridge (Shioda 1979)**: The transfer `ClosesToPure33ByTwoPairSteps → Alg²(X_d⁴)`
  relies on Shioda's (1979) cone-union + cancellation theorem; on concrete `X_d⁴`, this cancellation
  bridge is combined with Phase 56B's abstract `shioda_subspace_correspondence_cancellation_algebraicity`
  theorem.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles HodgeConjecture.DefectAlgebra
open scoped BigOperators

universe u

-- === SECTION 1: General Fermat Hypersurface Scheme `X_d^n ⊂ ℙ^{n+1}_ℂ` (`∀ n, d ≥ 1`) ===

section GeneralFermatHypersurfaceScheme

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homojen Fermat polinomu `F_{n,d} = ∑_{i=0}^{n+1} X_i^d ∈ ℂ[X₀, …, X_{n+1}]`. -/
noncomputable def fermatHomPoly (n d : ℕ) : ProjRing.{u} (n + 1) :=
  ∑ i : Fin (n + 2), (MvPolynomial.X i) ^ d

lemma fermatHomPoly_mem_grading (n d : ℕ) :
    fermatHomPoly.{u} n d ∈ projGrading.{u} (n + 1) d := by
  dsimp only [fermatHomPoly]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hX : (MvPolynomial.X i : ProjRing.{u} (n + 1)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i
  simpa using hX.pow d

/-- Closed subset `V(X₀^d + ⋯ + X_{n+1}^d)` inside `ℙ^{n+1}_ℂ`. -/
noncomputable def fermatHypersurfaceClosed (n d : ℕ) :
    TopologicalSpace.Closeds (ProjSpaceComplex.{u} (n + 1)) :=
  ⟨ProjectiveSpectrum.zeroLocus (projGrading.{u} (n + 1)) {fermatHomPoly.{u} n d},
    ProjectiveSpectrum.isClosed_zeroLocus (projGrading.{u} (n + 1)) {fermatHomPoly.{u} n d}⟩

/-- `X_d^n ⊂ ℙ^{n+1}_ℂ` yok olma ideal demeti. -/
noncomputable def fermatHypersurfaceIdeal (n d : ℕ) :
    (ProjSpaceComplex.{u} (n + 1)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (fermatHypersurfaceClosed.{u} n d)

/-- General reduced closed Fermat hypersurface subscheme `X_d^n ⊂ ℙ^{n+1}_ℂ`. -/
noncomputable def fermatHypersurfaceScheme (n d : ℕ) : Scheme.{u} :=
  (fermatHypersurfaceIdeal.{u} n d).subscheme

/-- Closed immersion `ι : X_d^n ↪ ℙ^{n+1}_ℂ`. -/
noncomputable def fermatHypersurfaceIncl (n d : ℕ) :
    fermatHypersurfaceScheme.{u} n d ⟶ ProjSpaceComplex.{u} (n + 1) :=
  (fermatHypersurfaceIdeal.{u} n d).subschemeι

instance instIsClosedImmersionFermatHypersurfaceIncl (n d : ℕ) :
    IsClosedImmersion (fermatHypersurfaceIncl.{u} n d) :=
  inferInstanceAs (IsClosedImmersion (fermatHypersurfaceIdeal.{u} n d).subschemeι)

/-- Structural morphism `X_d^n ⟶ Spec ℂ`. -/
noncomputable def fermatHypersurfaceToSpecC (n d : ℕ) :
    fermatHypersurfaceScheme.{u} n d ⟶ SpecComplex.{u} :=
  fermatHypersurfaceIncl.{u} n d ≫ projSpaceToSpecC.{u} (n + 1)

/-- Canonical projective embedding `X_d^n ↪ ℙ^{n+1}_ℂ`. -/
noncomputable def fermatHypersurfaceEmbedding (n d : ℕ) :
    ProjectiveEmbedding (fermatHypersurfaceToSpecC.{u} n d) where
  ambientDim := n + 1
  hom := fermatHypersurfaceIncl.{u} n d
  isClosedImmersion := inferInstance
  comm := rfl

instance instIsProjectiveFermatHypersurface (n d : ℕ) :
    IsProjectiveOverSpecC (fermatHypersurfaceToSpecC.{u} n d) :=
  ⟨⟨fermatHypersurfaceEmbedding.{u} n d⟩⟩

/-- Afin dehomojenize Fermat polinomu `1 + ∑_{i=0}^n t_i^d ∈ ℂ[t₀, …, t_n]`. -/
noncomputable def fermatAffPolyGen (n d : ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) :=
  1 + ∑ i : Fin (n + 1), (MvPolynomial.X i) ^ d

/-- For every `n : ℕ` and `1 ≤ d`, `fermatAffPolyGen n d` is squarefree. -/
lemma squarefree_fermatAffPolyGen (n d : ℕ) (hd : 1 ≤ d) :
    Squarefree (fermatAffPolyGen.{u} n d) := by
  let A := MvPolynomial (Fin n) (ULift.{u} ℂ)
  let e : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ≃ₐ[ULift.{u} ℂ] Polynomial A :=
    MvPolynomial.finSuccEquiv (ULift.{u} ℂ) n
  let c : A := 1 + ∑ j : Fin n, (MvPolynomial.X j) ^ d
  have he_f : e (fermatAffPolyGen.{u} n d) = Polynomial.X ^ d + Polynomial.C c := by
    dsimp only [fermatAffPolyGen, e, c]
    rw [map_add, map_one, map_sum, Fin.sum_univ_succ, map_add, map_one, map_sum]
    simp only [map_pow]
    have hsucc : ∀ x : Fin n,
        (MvPolynomial.finSuccEquiv (ULift.{u} ℂ) n) (MvPolynomial.X x.succ) =
          Polynomial.C (MvPolynomial.X x) := fun _ ↦ MvPolynomial.finSuccEquiv_X_succ
    simp_rw [hsucc]
    rw [show (MvPolynomial.finSuccEquiv (ULift.{u} ℂ) n) (MvPolynomial.X (0 : Fin (n + 1))) =
        Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
    ring
  have hc_ne : ((d : ℕ) : A) * c ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ULift.{u} ℂ))) h0
    simp only [c, map_mul, map_add, map_one, map_sum, map_pow, map_natCast, MvPolynomial.eval_X,
      zero_pow (by omega : d ≠ 0), Finset.sum_const_zero, add_zero, mul_one, map_zero] at hev
    have hd0 : (d : ℂ) = 0 := congrArg ULift.down hev
    exact (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)) hd0
  have hmonic : (Polynomial.X ^ d + Polynomial.C c : Polynomial A).Monic := by
    have hdeg : (Polynomial.C c : Polynomial A).degree <
        (Polynomial.X ^ d : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : (0 : ℕ) < d))
    exact (Polynomial.monic_X_pow d).add_of_left hdeg
  intro q hq
  have hq_dvd : e q * e q ∣ Polynomial.X ^ d + Polynomial.C c := by
    rw [← map_mul, ← he_f]; exact map_dvd e hq
  rcases hq_dvd with ⟨r, hr⟩
  have hderiv : Polynomial.derivative (Polynomial.X ^ d + Polynomial.C c) =
      (d : Polynomial A) * Polynomial.X ^ (d - 1) := by
    simp [Polynomial.derivative_pow, Polynomial.derivative_C]
  have hdvd_d : e q ∣ (d : Polynomial A) * Polynomial.X ^ (d - 1) := by
    rw [← hderiv, hr]
    refine ⟨2 * Polynomial.derivative (e q) * r + e q * Polynomial.derivative r, ?_⟩
    simp only [Polynomial.derivative_mul]; ring
  have hdvd_f : e q ∣ Polynomial.X ^ d + Polynomial.C c := ⟨e q * r, by rw [hr]; ring⟩
  have hdvd_C : e q ∣ Polynomial.C (((d : ℕ) : A) * c) := by
    have hxd : Polynomial.X * (Polynomial.X ^ (d - 1) : Polynomial A) = Polynomial.X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hbez : Polynomial.C (((d : ℕ) : A) * c) =
        (d : Polynomial A) * (Polynomial.X ^ d + Polynomial.C c) -
        Polynomial.X * ((d : Polynomial A) * Polynomial.X ^ (d - 1)) := by
      rw [map_mul, map_natCast, mul_add, ← mul_assoc, mul_comm Polynomial.X (d : Polynomial A),
        mul_assoc, hxd]
      ring
    rcases hdvd_f with ⟨sf, hsf⟩
    rcases hdvd_d with ⟨sd, hsd⟩
    refine ⟨(d : Polynomial A) * sf - Polynomial.X * sd, ?_⟩
    rw [hbez, hsf, hsd]; ring
  have hC_ne : Polynomial.C (((d : ℕ) : A) * c) ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
  have hdeg0 : (e q).natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_C hC_ne
    rw [Polynomial.natDegree_C] at hle
    exact Nat.le_zero.mp hle
  have hq_C : e q = Polynomial.C ((e q).leadingCoeff) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0 |>.trans (by simp [Polynomial.leadingCoeff, hdeg0])
  have hl_dvd : (e q).leadingCoeff ∣ 1 := by
    rcases hdvd_f with ⟨s, hs⟩
    have hlc := congrArg Polynomial.leadingCoeff hs
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact ⟨s.leadingCoeff, hlc⟩
  have hu_e : IsUnit (e q) := by
    rw [hq_C]; exact (isUnit_of_dvd_one hl_dvd).map Polynomial.C
  rcases hu_e with ⟨u, hu⟩
  exact isUnit_iff_exists_inv.mpr ⟨e.symm u.inv, e.injective (by
    rw [map_mul, map_one, ← hu, e.apply_symm_apply]; exact u.val_inv)⟩

/-- `Ideal.span {fermatAffPolyGen n d}` bir radikal idealdir (`1 ≤ d`). -/
lemma fermatAffPolyGen_radical (n d : ℕ) (hd : 1 ≤ d) :
    (Ideal.span ({fermatAffPolyGen.{u} n d} :
      Set (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)))).radical =
      Ideal.span {fermatAffPolyGen.{u} n d} := by
  refine le_antisymm ?_ Ideal.le_radical
  intro g hg
  rw [Ideal.mem_radical_iff] at hg
  rcases hg with ⟨m, hgm⟩
  rw [Ideal.mem_span_singleton] at hgm ⊢
  suffices h : ∀ a : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ), Squarefree a → a ∣ g ^ m → a ∣ g
    from h (fermatAffPolyGen.{u} n d) (squarefree_fermatAffPolyGen.{u} n d hd) hgm
  intro a
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro _ h0
    have hgm0 : g ^ m = 0 := zero_dvd_iff.mp h0
    rw [eq_zero_of_pow_eq_zero hgm0]
  | h₂ u hu => intro _ _; exact hu.dvd
  | h₃ b p _ hp ih =>
    intro hsq hdvd
    have hsq_b : Squarefree b := fun x hx ↦ hsq x (hx.trans (dvd_mul_left b p))
    have hnot_pb : ¬ p ∣ b := fun hpb ↦
      hp.not_isUnit (hsq p (mul_dvd_mul_left p hpb))
    have hp_g : p ∣ g := hp.dvd_of_dvd_pow ((dvd_mul_right p b).trans hdvd)
    have hb_g : b ∣ g := ih hsq_b ((dvd_mul_left b p).trans hdvd)
    rcases hb_g with ⟨c, rfl⟩
    have hp_c : p ∣ c := (hp.dvd_mul.mp hp_g).resolve_left hnot_pb
    rcases hp_c with ⟨q, rfl⟩
    exact ⟨q, by ring⟩

/-- Standard affine chart index equivalence `Fin (n + 1) ≃ { j : Fin (n + 2) // j ≠ i }`. -/
noncomputable def fermatGenChartIdxEquiv (n : ℕ) (i : Fin (n + 2)) :
    Fin (n + 1) ≃ { j : Fin (n + 2) // j ≠ i } where
  toFun k := ⟨i.succAbove k, Fin.succAbove_ne i k⟩
  invFun j := (Fin.exists_succAbove_eq j.prop).choose
  left_inv k :=
    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne i k)).choose_spec
  right_inv j := Subtype.ext (Fin.exists_succAbove_eq j.prop).choose_spec

/-- Standard affine chart ring isomorphism `ℂ[t₀, …, t_n] ≃+* Γ(ℙ^{n+1}_ℂ, D₊(X_i))`. -/
noncomputable def fermatGenChartRingEquiv (n : ℕ) (i : Fin (n + 2)) :
    MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ≃+*
      Γ(ProjSpaceComplex.{u} (n + 1), projBasicOpen.{u} (n + 1) i) :=
  ((MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatGenChartIdxEquiv n i)).toRingEquiv.trans
    (mvPolyEquivAway.{u} (n + 1) i)).trans
    (Proj.basicOpenIsoAway (projGrading.{u} (n + 1)) (MvPolynomial.X i)
      (mem_projGrading_X (n + 1) i) Nat.zero_lt_one).commRingCatIsoToRingEquiv

/-- `F_{n,d} / X_i^d ∈ HomogeneousLocalization.Away (projGrading (n+1)) (X i)`. -/
noncomputable def fermatGenAwayElem (n d : ℕ) (i : Fin (n + 2)) :
    HomogeneousLocalization.Away (projGrading.{u} (n + 1)) (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    ⟨d, ⟨fermatHomPoly.{u} n d, fermatHomPoly_mem_grading.{u} n d⟩,
      ⟨(MvPolynomial.X i) ^ d,
        by simpa using (MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i).pow d⟩,
      ⟨d, rfl⟩⟩

private lemma fermatGen_mvPolyEquivAway_X (n : ℕ) (i : Fin (n + 2))
    (j : { j : Fin (n + 2) // j ≠ i }) :
    mvPolyEquivAway.{u} (n + 1) i (MvPolynomial.X j) = coordRatio.{u} (n + 1) i j.val := by
  have hsym : (mvPolyEquivAway.{u} (n + 1) i).symm (coordRatio.{u} (n + 1) i j.val) =
      MvPolynomial.X j := by
    change awayToMvPolyHom.{u} (n + 1) i (coordRatio.{u} (n + 1) i j.val) = MvPolynomial.X j
    rw [awayToMvPolyHom_coordRatio]
    simp [j.property]
  rw [← hsym, (mvPolyEquivAway.{u} (n + 1) i).apply_symm_apply]

private lemma mvPolyEquivAway_fermatAffPolyGen (n d : ℕ) (i : Fin (n + 2)) :
    mvPolyEquivAway.{u} (n + 1) i
        (MvPolynomial.rename (fermatGenChartIdxEquiv n i) (fermatAffPolyGen.{u} n d)) =
      fermatGenAwayElem.{u} n d i := by
  ext
  let dd : Submonoid.powers (MvPolynomial.X i : ProjRing.{u} (n + 1)) :=
    ⟨(MvPolynomial.X i) ^ d, ⟨d, rfl⟩⟩
  let d1 : Submonoid.powers (MvPolynomial.X i : ProjRing.{u} (n + 1)) :=
    ⟨(MvPolynomial.X i) ^ 1, ⟨1, rfl⟩⟩
  have hren : MvPolynomial.rename (fermatGenChartIdxEquiv n i) (fermatAffPolyGen.{u} n d) =
      1 + ∑ k : Fin (n + 1), (MvPolynomial.X (fermatGenChartIdxEquiv n i k)) ^ d := by
    dsimp only [fermatAffPolyGen]
    simp only [map_add, map_one, map_sum, map_pow, MvPolynomial.rename_X]
  have hcr : ∀ k : Fin (n + 1),
      (mvPolyEquivAway.{u} (n + 1) i (MvPolynomial.X (fermatGenChartIdxEquiv n i k))).val =
        Localization.mk (MvPolynomial.X (i.succAbove k)) d1 := fun k ↦ by
    rw [fermatGen_mvPolyEquivAway_X.{u} n i (fermatGenChartIdxEquiv n i k), coordRatio,
      HomogeneousLocalization.Away.val_mk]
    rfl
  rw [hren]
  change (mvPolyEquivAway.{u} (n + 1) i
      (1 + ∑ k : Fin (n + 1), (MvPolynomial.X (fermatGenChartIdxEquiv n i k)) ^ d)).val =
    Localization.mk (fermatHomPoly.{u} n d) dd
  have hval_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) →
      HomogeneousLocalization.Away (projGrading.{u} (n + 1)) (MvPolynomial.X i)),
      (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
  rw [map_add, map_one, map_sum, HomogeneousLocalization.val_add,
    HomogeneousLocalization.val_one, hval_sum]
  have hpow : ∀ k : Fin (n + 1),
      (mvPolyEquivAway.{u} (n + 1) i ((MvPolynomial.X (fermatGenChartIdxEquiv n i k)) ^ d)).val =
        Localization.mk ((MvPolynomial.X (i.succAbove k)) ^ d) dd := fun k ↦ by
    rw [map_pow, HomogeneousLocalization.val_pow, hcr k, Localization.mk_pow]
    congr 1; apply Subtype.ext
    change ((MvPolynomial.X i : ProjRing.{u} (n + 1)) ^ 1) ^ d = (MvPolynomial.X i) ^ d
    rw [pow_one]
  simp_rw [hpow]
  have hmk_sum : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → ProjRing.{u} (n + 1)),
      ∑ k ∈ s, Localization.mk (g k) dd = Localization.mk (∑ k ∈ s, g k) dd := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Localization.mk_zero dd).symm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
  rw [hmk_sum, (Localization.mk_self dd).symm, Localization.add_mk_self]
  congr 1
  dsimp only [fermatHomPoly]
  rw [Fin.sum_univ_succAbove _ i]

private lemma projSpaceToSpecC_appLE_C_gen (n : ℕ) (i : Fin (n + 2)) (c : ULift.{u} ℂ) :
    ((projSpaceToSpecC.{u} (n + 1)).appLE ⊤ (projBasicOpen.{u} (n + 1) i) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom c) =
      fermatGenChartRingEquiv.{u} n i (MvPolynomial.C c) := by
  let Ui : (ProjSpaceComplex.{u} (n + 1)).Opens :=
    Proj.basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i)
  have hUi_le : Ui ≤ (projSpaceToSpecC.{u} (n + 1)) ⁻¹ᵁ ⊤ := le_top
  let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
    Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let eUi : CommRingCat.of (HomogeneousLocalization.Away (projGrading.{u} (n + 1))
      (MvPolynomial.X i)) ≅ Γ(ProjSpaceComplex.{u} (n + 1), Ui) :=
    Proj.basicOpenIsoAway (projGrading.{u} (n + 1)) (MvPolynomial.X i)
      (mem_projGrading_X (n + 1) i) Nat.zero_lt_one
  let awayι := Proj.awayι (projGrading.{u} (n + 1)) (MvPolynomial.X i)
    (mem_projGrading_X (n + 1) i) Nat.zero_lt_one
  have hle_away : ⊤ ≤ awayι ⁻¹ᵁ Ui := fun pt _ ↦ by
    have hr := Proj.opensRange_awayι (projGrading.{u} (n + 1)) (MvPolynomial.X i)
      (mem_projGrading_X (n + 1) i) Nat.zero_lt_one
    change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i)
    rw [← hr]; exact ⟨pt, rfl⟩
  have hcomp_scheme :
      awayι ≫ projSpaceToSpecC.{u} (n + 1) =
        Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} (n + 1) i)) := by
    dsimp [awayι, projSpaceToSpecC, complexToAwayHom]
    rw [Proj.awayι_toSpecZero_assoc (projGrading.{u} (n + 1)) (MvPolynomial.X i)
      (mem_projGrading_X (n + 1) i) Nat.zero_lt_one, ← Spec.map_comp]
    rfl
  have hsq_cat :
      eTop.inv ≫ (projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui hUi_le =
        CommRingCat.ofHom (complexToAwayHom.{u} (n + 1) i) ≫ eUi.hom := by
    have happ_top :
        (projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
          (Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} (n + 1) i))).appTop := by
      have hcomp_app :
          (projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
            (awayι ≫ projSpaceToSpecC.{u} (n + 1)).appLE ⊤ ⊤ le_top := by
        rw [Scheme.Hom.comp_appLE awayι (projSpaceToSpecC.{u} (n + 1)) ⊤ ⊤ le_top,
          Scheme.Hom.appLE, Category.assoc]
        congr 1
        exact Scheme.Hom.map_appLE awayι hle_away (homOfLE hUi_le).op
      rw [hcomp_app]
      have hcongr : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
          (U : B.Opens) (V : A.Opens) (hf₁ : V ≤ f₁ ⁻¹ᵁ U),
          f₁.appLE U V hf₁ = f₂.appLE U V (h ▸ hf₁) := by
        rintro _ _ _ _ rfl _ _ _; rfl
      have happ_top_eq : ∀ {A B : Scheme.{u}} (f : A ⟶ B), f.appLE ⊤ ⊤ le_top = f.appTop := by
        intro A B f
        have hmap :
            A.presheaf.map (homOfLE (le_top : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤)).op = 𝟙 Γ(A, ⊤) :=
          CategoryTheory.Functor.map_id A.presheaf (Opposite.op (⊤ : A.Opens))
        exact (congrArg (fun m ↦ f.app ⊤ ≫ m) hmap).trans (Category.comp_id _)
      exact (hcongr hcomp_scheme ⊤ ⊤ le_top).trans (happ_top_eq _)
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (complexToAwayHom.{u} (n + 1) i))
    have hcancel :
        (eTop.inv ≫ (projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui hUi_le) ≫
            awayι.appLE Ui ⊤ hle_away =
          (CommRingCat.ofHom (complexToAwayHom.{u} (n + 1) i) ≫ eUi.hom) ≫
            awayι.appLE Ui ⊤ hle_away := by
      rw [Category.assoc, happ_top, ← hnat, Category.assoc]
      congr 1
      exact (awayToSection_comp_awayι_appLE.{u} (n + 1) i).symm
    have : IsIso (awayι.appLE Ui ⊤ hle_away) := by
      have h1 := awayToSection_comp_awayι_appLE.{u} (n + 1) i
      have : IsIso (Proj.awayToSection (projGrading.{u} (n + 1)) (MvPolynomial.X i)) :=
        inferInstanceAs (IsIso eUi.hom)
      have : IsIso (Proj.awayToSection (projGrading.{u} (n + 1)) (MvPolynomial.X i) ≫
          awayι.appLE Ui ⊤ hle_away) := by rw [h1]; infer_instance
      exact IsIso.of_isIso_comp_left
        (Proj.awayToSection (projGrading.{u} (n + 1)) (MvPolynomial.X i))
        (awayι.appLE Ui ⊤ hle_away)
    exact (cancel_mono (awayι.appLE Ui ⊤ hle_away)).mp hcancel
  have h1 := congrArg (fun m ↦ m.hom c) hsq_cat
  have hrenC : (MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatGenChartIdxEquiv n i))
      (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ c
  change ((projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui hUi_le).hom (eTop.inv.hom c) =
    eUi.hom.hom (mvPolyEquivAway.{u} (n + 1) i
      ((MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatGenChartIdxEquiv n i)) (MvPolynomial.C c)))
  rw [hrenC, mvPolyEquivAway_C]
  exact h1

/-- On each standard affine chart `U_i = D₊(X_i) ⊂ ℙ^{n+1}_ℂ`, `fermatHypersurfaceIdeal n d`
is the principal ideal `Ideal.span {e_i(fermatAffPolyGen n d)}` (`1 ≤ d`). -/
lemma fermatHypersurfaceIdeal_on_chart (n d : ℕ) (hd : 1 ≤ d) (i : Fin (n + 2)) :
    let U : (ProjSpaceComplex.{u} (n + 1)).affineOpens :=
      ⟨projBasicOpen.{u} (n + 1) i,
        Proj.isAffineOpen_basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i)
          (mem_projGrading_X (n + 1) i) Nat.zero_lt_one⟩
    (fermatHypersurfaceIdeal.{u} n d).ideal U =
      Ideal.span {fermatGenChartRingEquiv.{u} n i (fermatAffPolyGen.{u} n d)} := by
  intro U
  have hU_aff : IsAffineOpen U.val := U.property
  have hpre : (hU_aff.fromSpec ⁻¹' (fermatHypersurfaceClosed.{u} n d : Set _) :
        Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} (n + 1), U.val))) =
      PrimeSpectrum.zeroLocus {fermatGenChartRingEquiv.{u} n i (fermatAffPolyGen.{u} n d)} := by
    let eAway : CommRingCat.of
        (HomogeneousLocalization.Away (projGrading.{u} (n + 1)) (MvPolynomial.X i)) ≅
        Γ(ProjSpaceComplex.{u} (n + 1), U.val) :=
      Proj.basicOpenIsoAway (projGrading.{u} (n + 1)) (MvPolynomial.X i)
        (mem_projGrading_X (n + 1) i) Nat.zero_lt_one
    have hsec : fermatGenChartRingEquiv.{u} n i (fermatAffPolyGen.{u} n d) =
        eAway.hom.hom (fermatGenAwayElem.{u} n d i) := by
      dsimp only [fermatGenChartRingEquiv, RingEquiv.trans_apply]
      rw [← mvPolyEquivAway_fermatAffPolyGen.{u} n d i]
      rfl
    ext q
    let qS : Spec Γ(ProjSpaceComplex.{u} (n + 1), U.val) := q
    let y : U.val := ⟨hU_aff.fromSpec qS, by
      have hmem : hU_aff.fromSpec qS ∈ Set.range hU_aff.fromSpec := ⟨qS, rfl⟩
      rwa [hU_aff.range_fromSpec] at hmem⟩
    have hq_spec : U.val.toSpecΓ y = qS := by
      have h2 : hU_aff.isoSpec.hom (hU_aff.isoSpec.inv qS) = qS := by
        change (hU_aff.isoSpec.inv ≫ hU_aff.isoSpec.hom) qS = qS
        rw [hU_aff.isoSpec.inv_hom_id]; rfl
      have hy_iso : y = hU_aff.isoSpec.inv qS := Subtype.ext rfl
      rw [hy_iso]; exact h2
    have htoSpec : (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} (n + 1))
        (MvPolynomial.X i)).base y = (Spec.map eAway.hom) qS := by
      change (Spec.map eAway.hom).base (U.val.toSpecΓ.base y) = (Spec.map eAway.hom).base qS
      rw [hq_spec]
    have hmem_iff := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (projGrading.{u} (n + 1)) y
      ⟨d, ⟨fermatHomPoly.{u} n d, fermatHomPoly_mem_grading.{u} n d⟩,
        ⟨(MvPolynomial.X i) ^ d,
          by simpa using (MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i).pow d⟩,
        ⟨d, rfl⟩⟩
    rw [htoSpec] at hmem_iff
    have hLHS : q ∈ (hU_aff.fromSpec ⁻¹' (fermatHypersurfaceClosed.{u} n d : Set _) :
          Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} (n + 1), U.val))) ↔
        fermatHomPoly.{u} n d ∈ y.val.asHomogeneousIdeal := by
      let xP : ProjectiveSpectrum (projGrading.{u} (n + 1)) := hU_aff.fromSpec qS
      change xP ∈ ProjectiveSpectrum.zeroLocus (projGrading.{u} (n + 1))
          {fermatHomPoly.{u} n d} ↔ fermatHomPoly.{u} n d ∈ xP.asHomogeneousIdeal
      rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]; rfl
    have hRHS : q ∈ PrimeSpectrum.zeroLocus
          {fermatGenChartRingEquiv.{u} n i (fermatAffPolyGen.{u} n d)} ↔
        fermatGenChartRingEquiv.{u} n i (fermatAffPolyGen.{u} n d) ∈ q.asIdeal := by
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    rw [hLHS, hRHS, hsec, ← hmem_iff]; rfl
  change PrimeSpectrum.vanishingIdeal
    (hU_aff.fromSpec ⁻¹' (fermatHypersurfaceClosed.{u} n d : Set _) :
      Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} (n + 1), U.val))) = _
  rw [hpre, ← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  let e := fermatGenChartRingEquiv.{u} n i
  have hmap : Ideal.span {e (fermatAffPolyGen.{u} n d)} =
      (Ideal.span ({fermatAffPolyGen.{u} n d} : Set _)).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [hmap]
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [Ideal.mem_radical_iff, ← map_pow]
  have hmem_map : ∀ z : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ),
      e z ∈ (Ideal.span ({fermatAffPolyGen.{u} n d} : Set _)).map e.toRingHom ↔
        z ∈ Ideal.span ({fermatAffPolyGen.{u} n d} : Set _) := fun z ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  simp only [hmem_map]
  rw [← Ideal.mem_radical_iff, fermatAffPolyGen_radical.{u} n d hd]

/-- Standard `n`-dimensional smoothness of the localization at `d · t_a^{d-1}` on each affine
chart and each `a : Fin (n + 1)` (`∀ n : ℕ, 1 ≤ d`). -/
lemma fermatHypersurface_isStandardSmooth_away (n d : ℕ) (hd : 1 ≤ d) (a : Fin (n + 1)) :
    let I : Ideal (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) :=
      Ideal.span {fermatAffPolyGen.{u} n d}
    Algebra.IsStandardSmoothOfRelativeDimension n (ULift.{u} ℂ)
      (Localization.Away (Ideal.Quotient.mk I
        ((d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) * (MvPolynomial.X a) ^ (d - 1)))) := by
  intro I
  let S := MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)
  let P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S (Fin (n + 1)) PEmpty :=
    Algebra.SubmersivePresentation.mvPolynomial.{0, 0} (ULift.{u} ℂ) (Fin (n + 1))
  have hdim : P.dimension = n + 1 :=
    (Algebra.Presentation.dimension_mvPolynomial
      (R := ULift.{u} ℂ) (ι := Fin (n + 1))).trans (by simp)
  let g : Fin 1 → S := fun _ ↦ fermatAffPolyGen.{u} n d
  let G : Fin 1 → MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) := fun _ ↦ fermatAffPolyGen.{u} n d
  have hG : ∀ k : Fin 1, MvPolynomial.aeval P.val (G k) = g k := fun _ ↦
    AlgHom.congr_fun MvPolynomial.aeval_X_left (fermatAffPolyGen.{u} n d)
  obtain ⟨s, hs⟩ := (splitSubmersiveVars P hdim).surjective a
  cases s with
  | inr j => exact j.elim
  | inl a0 =>
    let idx : Fin 1 → Fin (n + 1) := fun _ ↦ a0
    have hidx : Function.Injective idx := fun x y _ ↦ Subsingleton.elim x y
    let ζ : ℂ := Complex.exp ((Real.pi / (d : ℂ)) * Complex.I)
    have hζd : ζ ^ d = -1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (d : ℂ) * ((Real.pi / (d : ℂ)) * Complex.I) = Real.pi * Complex.I := by
        rw [← mul_assoc, mul_div_cancel₀ _ hdC]
      rw [harg, Complex.exp_pi_mul_I]
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    let φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
      MvPolynomial.aeval (fun k : Fin (n + 1) ↦ if k = a then ULift.up ζ else 0)
    have hg_ker : ∀ k : Fin 1, φ (g k) = 0 := fun _ ↦ by
      apply ULift.ext
      change (φ (fermatAffPolyGen.{u} n d)).down = 0
      dsimp only [fermatAffPolyGen, φ]
      rw [map_add, map_one, map_sum, ULift.add_down, ULift.one_down]
      have hsum_down : (∑ k : Fin (n + 1),
          (MvPolynomial.aeval (R := ULift.{u} ℂ)
            (fun m : Fin (n + 1) ↦ if m = a then ULift.up ζ else 0)) ((MvPolynomial.X k) ^ d)).down
          = ζ ^ d := by
        rw [Finset.sum_eq_single a]
        · rw [map_pow, MvPolynomial.aeval_X]; simp
        · intro k _ hka
          rw [map_pow, MvPolynomial.aeval_X, ite_eq_right hka, zero_pow (by omega : d ≠ 0)]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsum_down, hζd, add_neg_cancel]
    have hpderiv : MvPolynomial.pderiv a (fermatAffPolyGen.{u} n d) =
        (d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) * (MvPolynomial.X a) ^ (d - 1) := by
      dsimp only [fermatAffPolyGen]
      rw [map_add, MvPolynomial.pderiv_one, zero_add, map_sum, Finset.sum_eq_single a]
      · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
      · intro k _ hka
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hka, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hdet_mat :
        (Matrix.of fun i j : PEmpty ⊕ Fin 1 ↦
            MvPolynomial.pderiv (Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim
              (Sum.inl (idx k))) i) (Sum.elim P.relation G j)).det =
          (d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) * (MvPolynomial.X a) ^ (d - 1) := by
      let e1 : Fin 1 ≃ PEmpty ⊕ Fin 1 :=
        { toFun := Sum.inr
          invFun := Sum.elim PEmpty.elim id
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by cases x with | inl j => exact j.elim | inr k => rfl }
      rw [← Matrix.det_reindex_self e1.symm, Matrix.det_fin_one]
      change MvPolynomial.pderiv (splitSubmersiveVars P hdim (Sum.inl a0))
        (fermatAffPolyGen.{u} n d) = _
      rw [hs, hpderiv]
    have hdet_ne :
        (Matrix.of fun i j : PEmpty ⊕ Fin 1 ↦
          (φ (MvPolynomial.aeval P.val (MvPolynomial.pderiv
            (Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim (Sum.inl (idx k))) i)
            (Sum.elim P.relation G j)))).down).det ≠ 0 := by
      let e1 : Fin 1 ≃ PEmpty ⊕ Fin 1 :=
        { toFun := Sum.inr
          invFun := Sum.elim PEmpty.elim id
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by cases x with | inl j => exact j.elim | inr k => rfl }
      rw [← Matrix.det_reindex_self e1.symm, Matrix.det_fin_one]
      change (φ (MvPolynomial.aeval MvPolynomial.X
        (MvPolynomial.pderiv (splitSubmersiveVars P hdim (Sum.inl a0))
          (fermatAffPolyGen.{u} n d)))).down ≠ 0
      rw [hs, hpderiv, AlgHom.congr_fun MvPolynomial.aeval_X_left, AlgHom.id_apply]
      dsimp only [φ]
      rw [map_mul, map_natCast, map_pow, MvPolynomial.aeval_X]
      simp only [↓reduceIte]
      change (d : ℂ) * ζ ^ (d - 1) ≠ 0
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (d - 1) hζ_ne)
    have hsub := submersive_add_relations P hdim g G hG idx hidx φ hg_ker hdet_ne
    have hI_eq : Ideal.span (Set.range g) = I := by rw [Set.range_const]
    have hh_eq : MvPolynomial.aeval P.val
        (Matrix.of fun i j : PEmpty ⊕ Fin 1 ↦
          MvPolynomial.pderiv (Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim
            (Sum.inl (idx k))) i) (Sum.elim P.relation G j)).det =
        (d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) * (MvPolynomial.X a) ^ (d - 1) := by
      rw [hdet_mat]; exact AlgHom.congr_fun MvPolynomial.aeval_X_left _
    have hsm := hsub.2.1
    rw [hI_eq, hh_eq] at hsm
    exact hsm

/-- **UNCONDITIONAL SMOOTHNESS OF THE GENERAL FERMAT HYPERSURFACE (`∀ n : ℕ, 1 ≤ d`)**:
For every `n : ℕ` and `1 ≤ d`, `fermatHypersurfaceToSpecC n d : X_d^n ⟶ Spec ℂ` is a smooth
complex projective variety of relative dimension `n`! -/
theorem fermatHypersurface_smoothOfRelativeDimension (n d : ℕ) (hd : 1 ≤ d) :
    SmoothOfRelativeDimension n (fermatHypersurfaceToSpecC.{u} n d) where
  exists_isStandardSmoothOfRelativeDimension x := by
    have htop :
        ⨆ i : Fin (n + 2), Proj.basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top' (projGrading.{u} (n + 1)) MvPolynomial.X
        (fun i ↦ ⟨1, mem_projGrading_X (n + 1) i⟩) (adjoin_X_eq_top.{u} (n + 1))
    have hx_mem : fermatHypersurfaceIncl.{u} n d x ∈
        ⨆ i : Fin (n + 2), Proj.basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i) := by
      rw [htop]; trivial
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_mem
    let Ui : (ProjSpaceComplex.{u} (n + 1)).Opens := projBasicOpen.{u} (n + 1) i
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} (n + 1)) (MvPolynomial.X i)
        (mem_projGrading_X (n + 1) i) Nat.zero_lt_one
    let Ui_aff : (ProjSpaceComplex.{u} (n + 1)).affineOpens := ⟨Ui, hUi_aff⟩
    let Vi : (fermatHypersurfaceScheme.{u} n d).Opens := fermatHypersurfaceIncl.{u} n d ⁻¹ᵁ Ui
    have hVi_aff : IsAffineOpen Vi := hUi_aff.preimage (fermatHypersurfaceIncl.{u} n d)
    have hxVi : x ∈ Vi := hxi
    let I : Ideal (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) :=
      Ideal.span {fermatAffPolyGen.{u} n d}
    let eChart : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ≃+*
        Γ(ProjSpaceComplex.{u} (n + 1), Ui) := fermatGenChartRingEquiv.{u} n i
    have hId : (fermatHypersurfaceIdeal.{u} n d).ideal Ui_aff =
        Ideal.span {eChart (fermatAffPolyGen.{u} n d)} :=
      fermatHypersurfaceIdeal_on_chart.{u} n d hd i
    have hId_map : I.map eChart.toRingHom = (fermatHypersurfaceIdeal.{u} n d).ideal Ui_aff := by
      rw [hId]; dsimp only [I]; rw [Ideal.map_span, Set.image_singleton]; rfl
    let eQuot : (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I) ≃+*
        (Γ(ProjSpaceComplex.{u} (n + 1), Ui) ⧸ (fermatHypersurfaceIdeal.{u} n d).ideal Ui_aff) :=
      Ideal.quotientEquiv I ((fermatHypersurfaceIdeal.{u} n d).ideal Ui_aff) eChart hId_map.symm
    let eS₀ := eQuot.trans
      ((fermatHypersurfaceIdeal.{u} n d).subschemeObjIso Ui_aff).symm.commRingCatIsoToRingEquiv
    let eS : (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I) ≃+*
        Γ(fermatHypersurfaceScheme.{u} n d, Vi) :=
      { toEquiv := eS₀.toEquiv, map_mul' := eS₀.map_mul', map_add' := eS₀.map_add' }
    let mkI := Ideal.Quotient.mk I
    let sec : Fin (n + 1) → Γ(fermatHypersurfaceScheme.{u} n d, Vi) :=
      fun a ↦ eS (mkI ((d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) *
        (MvPolynomial.X a) ^ (d - 1)))
    have hex_a : ∃ a : Fin (n + 1), x ∈ (fermatHypersurfaceScheme.{u} n d).basicOpen (sec a) := by
      let qx : Spec Γ(fermatHypersurfaceScheme.{u} n d, Vi) := hVi_aff.primeIdealOf ⟨x, hxVi⟩
      have hmem_basic : ∀ a : Fin (n + 1),
          x ∈ (fermatHypersurfaceScheme.{u} n d).basicOpen (sec a) ↔ sec a ∉ qx.asIdeal := by
        intro a
        have h1 : x ∈ (fermatHypersurfaceScheme.{u} n d).basicOpen (sec a) ↔
            x ∈ hVi_aff.fromSpec ''ᵁ PrimeSpectrum.basicOpen (sec a) := by
          rw [hVi_aff.fromSpec_image_basicOpen (sec a)]
        have hfrom : hVi_aff.fromSpec qx = x := hVi_aff.fromSpec_primeIdealOf ⟨x, hxVi⟩
        rw [h1]
        constructor
        · rintro ⟨r, hr, hrx⟩
          have hrq : r = qx := hVi_aff.fromSpec.isOpenEmbedding.injective (hrx.trans hfrom.symm)
          exact hrq ▸ hr
        · intro hnot; exact ⟨qx, hnot, hfrom⟩
      by_contra hall
      push Not at hall
      have hd_unit : IsUnit (eS (mkI ((d : ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)))) := by
        have hdC : ((d : ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) =
            MvPolynomial.C (ULift.up (d : ℂ)) := (map_natCast MvPolynomial.C d).symm
        rw [hdC]
        have huC : IsUnit (ULift.up (d : ℂ)) := isUnit_iff_ne_zero.mpr (fun h0 ↦
          Nat.cast_ne_zero.mpr (by omega : d ≠ 0) (congrArg ULift.down h0))
        exact ((huC.map MvPolynomial.C).map mkI).map eS
      have hd_not : eS (mkI ((d : ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ))) ∉ qx.asIdeal :=
        fun hdm ↦ qx.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hdm hd_unit)
      by_cases hd1 : d = 1
      · have hnot0 : sec 0 ∈ qx.asIdeal := not_not.mp ((hmem_basic 0).not.mp (hall 0))
        have h1m : (1 : Γ(fermatHypersurfaceScheme.{u} n d, Vi)) ∈ qx.asIdeal := by
          simpa [sec, hd1] using hnot0
        exact qx.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      · have hXa : ∀ a : Fin (n + 1), eS (mkI (MvPolynomial.X a)) ∈ qx.asIdeal := fun a ↦ by
          have hnot : sec a ∈ qx.asIdeal := not_not.mp ((hmem_basic a).not.mp (hall a))
          have hdm : eS (mkI ((d : ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ))) *
              (eS (mkI (MvPolynomial.X a))) ^ (d - 1) ∈ qx.asIdeal := by
            simpa [sec, map_mul, map_pow] using hnot
          rcases qx.isPrime.mem_or_mem hdm with hdm' | hpow
          · exact (hd_not hdm').elim
          · exact qx.isPrime.mem_of_pow_mem (d - 1) hpow
        have h1_eq : (1 : Γ(fermatHypersurfaceScheme.{u} n d, Vi)) =
            -(∑ a : Fin (n + 1), (eS (mkI (MvPolynomial.X a))) ^ d) := by
          have h0 : eS (mkI (fermatAffPolyGen.{u} n d)) = 0 := by
            rw [show mkI (fermatAffPolyGen.{u} n d) = 0 from
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
          dsimp only [fermatAffPolyGen] at h0
          simp only [map_add, map_one, map_sum, map_pow] at h0
          exact eq_neg_of_add_eq_zero_left h0
        have h1_mem : (1 : Γ(fermatHypersurfaceScheme.{u} n d, Vi)) ∈ qx.asIdeal := by
          rw [h1_eq]
          exact Submodule.neg_mem _ (Ideal.sum_mem _ fun a _ ↦
            Ideal.pow_mem_of_mem _ (hXa a) d (by omega))
        exact qx.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨a, hxa⟩ := hex_a
    let Wa : (fermatHypersurfaceScheme.{u} n d).Opens :=
      (fermatHypersurfaceScheme.{u} n d).basicOpen (sec a)
    have hWa_aff : IsAffineOpen Wa := hVi_aff.basicOpen (sec a)
    refine ⟨⊤, isAffineOpen_top SpecComplex.{u}, Wa, hWa_aff, hxa, le_top, ?_⟩
    let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
      Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let eR : ULift.{u} ℂ ≃+* Γ(SpecComplex.{u}, ⊤) := eTop.symm.commRingCatIsoToRingEquiv
    have hres_le : Wa ≤ Vi := (fermatHypersurfaceScheme.{u} n d).basicOpen_le (sec a)
    let res : Γ(fermatHypersurfaceScheme.{u} n d, Vi) →+*
        Γ(fermatHypersurfaceScheme.{u} n d, Wa) :=
      ((fermatHypersurfaceScheme.{u} n d).presheaf.map (homOfLE hres_le).op).hom
    let : Algebra Γ(fermatHypersurfaceScheme.{u} n d, Vi)
        Γ(fermatHypersurfaceScheme.{u} n d, Wa) := res.toAlgebra
    have : IsLocalization.Away (sec a) Γ(fermatHypersurfaceScheme.{u} n d, Wa) :=
      hVi_aff.isLocalization_basicOpen (sec a)
    let da : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I :=
      mkI ((d : MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ)) * (MvPolynomial.X a) ^ (d - 1))
    let eLoc : Localization.Away da ≃+* Γ(fermatHypersurfaceScheme.{u} n d, Wa) :=
      IsLocalization.ringEquivOfRingEquiv
        (R := MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I)
        (P := Γ(fermatHypersurfaceScheme.{u} n d, Vi))
        (M := Submonoid.powers da)
        (T := Submonoid.powers (sec a))
        (Localization.Away da)
        Γ(fermatHypersurfaceScheme.{u} n d, Wa) eS
        (by rw [Submonoid.map_powers]; rfl)
    have hcomm :
        ((fermatHypersurfaceToSpecC.{u} n d).appLE ⊤ Wa le_top).hom.comp eR.toRingHom =
          eLoc.toRingHom.comp (algebraMap (ULift.{u} ℂ) (Localization.Away da)) := by
      ext c
      have hcomp_app : (fermatHypersurfaceToSpecC.{u} n d).appLE ⊤ Wa le_top =
          (projSpaceToSpecC.{u} (n + 1)).appLE ⊤ Ui le_top ≫
            (fermatHypersurfaceIncl.{u} n d).app Ui ≫
            (fermatHypersurfaceScheme.{u} n d).presheaf.map (homOfLE hres_le).op := by
        dsimp only [fermatHypersurfaceToSpecC]
        rw [Scheme.Hom.comp_appLE (fermatHypersurfaceIncl.{u} n d)
          (projSpaceToSpecC.{u} (n + 1)) ⊤ Wa le_top]
        dsimp only [Scheme.Hom.appLE]
        rw [Category.assoc]
        have hnat := (fermatHypersurfaceIncl.{u} n d).naturality
          (homOfLE (show Ui ≤ (projSpaceToSpecC.{u} (n + 1)) ⁻¹ᵁ ⊤ from le_top)).op
        congr 1
        rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, hcomp_app]
      change res (((fermatHypersurfaceIncl.{u} n d).app Ui).hom
        (((projSpaceToSpecC.{u} (n + 1)).appLE ⊤ (projBasicOpen.{u} (n + 1) i) le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom c))) =
        eLoc (algebraMap (ULift.{u} ℂ) (Localization.Away da) c)
      rw [projSpaceToSpecC_appLE_C_gen.{u} n i c]
      have hsub_app := (fermatHypersurfaceIdeal.{u} n d).subschemeι_app Ui_aff
      change res (((fermatHypersurfaceIdeal.{u} n d).subschemeι.app Ui_aff).hom
        (eChart (MvPolynomial.C c))) = _
      rw [hsub_app]
      have hloc_C : eLoc (algebraMap (ULift.{u} ℂ) (Localization.Away da) c) =
          res (eS (mkI (MvPolynomial.C c))) := by
        rw [IsScalarTower.algebraMap_apply (ULift.{u} ℂ)
          (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I) (Localization.Away da) c]
        have hq : algebraMap (ULift.{u} ℂ) (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I) c =
            mkI (MvPolynomial.C c) :=
          IsScalarTower.algebraMap_apply (ULift.{u} ℂ) (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ))
            (MvPolynomial (Fin (n + 1)) (ULift.{u} ℂ) ⧸ I) c
        rw [hq]
        exact IsLocalization.ringEquivOfRingEquiv_eq _ (mkI (MvPolynomial.C c))
      rw [hloc_C]; rfl
    have hsm_alg : RingHom.IsStandardSmoothOfRelativeDimension n
        (algebraMap (ULift.{u} ℂ) (Localization.Away da)) := by
      rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
      exact fermatHypersurface_isStandardSmooth_away.{u} n d hd a
    have hcomp_sm := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eLoc hsm_alg
    rw [← hcomm] at hcomp_sm
    have hfinal := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ eR.symm hcomp_sm
    have heq_hom : (((fermatHypersurfaceToSpecC.{u} n d).appLE ⊤ Wa le_top).hom.comp
        eR.toRingHom).comp eR.symm.toRingHom =
        ((fermatHypersurfaceToSpecC.{u} n d).appLE ⊤ Wa le_top).hom := by
      ext z; simp
    rw [heq_hom] at hfinal
    exact hfinal

/-- **FORMAL CLAY HODGE CONJECTURE FOR ALL LOW-DIMENSIONAL (`n ≤ 3`) FERMAT HYPERSURFACES
(`fermatHypersurface_lowDim_clayHodge_unconditional`)**:
For every dimension `n ≤ 3` (points, all Fermat curves `C_d`, all Fermat surfaces `X_d²`, all
Fermat 3-folds `X_d³`) and **EVERY DEGREE `d ≥ 1`**, the formal Clay Hodge Conjecture holds
unconditionally! -/
theorem fermatHypersurface_lowDim_clayHodge_unconditional (n d : ℕ) (hn : n ≤ 3) (hd : 1 ≤ d) :
    letI : SmoothOfRelativeDimension n (fermatHypersurfaceToSpecC.{u} n d) :=
      fermatHypersurface_smoothOfRelativeDimension.{u} n d hd
    SatisfiesClayHodgeConjecture n (fermatHypersurfaceToSpecC.{u} n d) := by
  let : SmoothOfRelativeDimension n (fermatHypersurfaceToSpecC.{u} n d) :=
    fermatHypersurface_smoothOfRelativeDimension.{u} n d hd
  exact clayHodgeConjecture_of_dim_le_three_unconditional n
    (fermatHypersurfaceToSpecC.{u} n d) hn

/-- The diagonal `μ_d^{n+2}` action (`X_i ↦ ζ_i · X_i`, `ζ_i^d = 1`) preserves the general homogeneous
Fermat polynomial `fermatHomPoly n d` identically. -/
theorem fermatHomPoly_diagAction_invariant (n d : ℕ) (ζ : Fin (n + 2) → ULift.{u} ℂ)
    (hζ : ∀ i : Fin (n + 2), ζ i ^ d = 1) :
    MvPolynomial.aeval (fun i : Fin (n + 2) ↦
        MvPolynomial.C (ζ i) * (MvPolynomial.X i : ProjRing.{u} (n + 1)))
      (fermatHomPoly.{u} n d) = fermatHomPoly.{u} n d := by
  dsimp only [fermatHomPoly]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, MvPolynomial.aeval_X, mul_pow, ← map_pow, hζ i, map_one, one_mul]

end GeneralFermatHypersurfaceScheme

-- === SECTION 2: Two-Pair Step Dichotomy, d = 70 #3* m = 1..6 Wall & d = 33 → X₁₃₂⁴ Rescue ===

section MultiLevelDeadEndAndLevelLiftRescue

private lemma s56_nat_beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  change (a == b) = true ↔ a = b; exact beq_iff_eq

private lemma s56_nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  change (a == b) = false ↔ a ≠ b; exact beq_eq_false_iff_ne

private lemma s56_list_perm_of_count_eq_union {l₁ l₂ : List ℕ}
    (h : ∀ x ∈ l₁ ++ l₂, l₁.count x = l₂.count x) : List.Perm l₁ l₂ := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l₁ ++ l₂
  · exact h a ha
  · rw [List.mem_append, not_or] at ha
    rw [List.count_eq_zero.mpr ha.1, List.count_eq_zero.mpr ha.2]

private lemma s56_mul_mod_compl {d t c : ℕ} (hc1 : 1 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime t d) : (t * c) % d + (t * (d - c)) % d = d := by
  have hd : 0 < d := by omega
  have h1 : (t * c) % d < d := Nat.mod_lt _ hd
  have h2 : (t * (d - c)) % d < d := Nat.mod_lt _ hd
  have hsum : ((t * c) % d + (t * (d - c)) % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hcd), Nat.mul_mod_left]
  have hnz : (t * c) % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ c := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Nat.dvd_of_mod_eq_zero h0)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    have hk0 : 1 ≤ k := by
      by_contra hlt; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    nlinarith
  rw [hk1, mul_one] at hk; exact hk

private lemma s56_perm_toList10_exists_equiv {f g : Fin 10 → ℕ}
    (hp : List.Perm ((List.finRange 10).map f) ((List.finRange 10).map g)) :
    ∃ π : Equiv.Perm (Fin 10), ∀ k : Fin 10, f (π k) = g k := by
  have hmult : Multiset.map f (Finset.univ : Finset (Fin 10)).val =
      Multiset.map g (Finset.univ : Finset (Fin 10)).val := by
    have hfr : ((List.finRange 10 : List (Fin 10)) : Multiset (Fin 10)) =
        (Finset.univ : Finset (Fin 10)).val := by decide
    have h1 : (((List.finRange 10).map f : List ℕ) : Multiset ℕ) =
        (((List.finRange 10).map g : List ℕ) : Multiset ℕ) := Multiset.coe_eq_coe.mpr hp
    rw [← hfr, Multiset.map_coe, Multiset.map_coe]
    exact h1
  have hcard : ∀ y : ℕ,
      (Finset.univ.filter fun k : Fin 10 ↦ f k = y).card =
      (Finset.univ.filter fun k : Fin 10 ↦ g k = y).card := fun y ↦ by
    have hcnt := congrArg (Multiset.count y) hmult
    simpa only [Multiset.count_map, Finset.card_def, Finset.filter_val, eq_comm] using hcnt
  classical
  have hbij : ∀ y : ℕ,
      Nonempty ({k : Fin 10 // g k = y} ≃ {k : Fin 10 // f k = y}) := fun y ↦ by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hcard y).symm
  let e : ∀ y : ℕ, {k : Fin 10 // g k = y} ≃ {k : Fin 10 // f k = y} :=
    fun y ↦ Classical.choice (hbij y)
  let σ : (Σ y : ℕ, {k : Fin 10 // g k = y}) ≃ (Σ y : ℕ, {k : Fin 10 // f k = y}) :=
    Equiv.sigmaCongrRight e
  let eG : Fin 10 ≃ Σ y : ℕ, {k : Fin 10 // g k = y} :=
    { toFun := fun k ↦ ⟨g k, ⟨k, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  let eF : (Σ y : ℕ, {k : Fin 10 // f k = y}) ≃ Fin 10 :=
    { toFun := fun p ↦ p.2.val
      invFun := fun k ↦ ⟨f k, ⟨k, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨(eG.trans σ).trans eF, fun k ↦ ?_⟩
  exact (e (g k) ⟨k, rfl⟩).property

private lemma s56_count_ge_two_fin4 (f : Fin 4 → ℕ) {a b : Fin 4} (hab : a ≠ b) (heq : f a = f b) :
    2 ≤ [f 0, f 1, f 2, f 3].count (f a) := by
  have hcard : 2 ≤ (Finset.univ.filter (fun k : Fin 4 ↦ f k = f a)).card := by
    have hsub : ({a, b} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k : Fin 4 ↦ f k = f a) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact heq.symm
    have h2 : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
    have hle := Finset.card_le_card hsub
    omega
  have hcnt : [f 0, f 1, f 2, f 3].count (f a) =
      (Finset.univ.filter (fun k : Fin 4 ↦ f k = f a)).card := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    omega
  omega

private lemma s56_exists_ne_eq_of_count_ge_two_fin4 (f : Fin 4 → ℕ) (x : ℕ)
    (h : 2 ≤ [f 0, f 1, f 2, f 3].count x) :
    ∃ r s : Fin 4, r ≠ s ∧ f r = x ∧ f s = x := by
  by_contra hno; push Not at hno
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
  by_cases h0 : f 0 = x <;> by_cases h1 : f 1 = x <;>
    by_cases h2 : f 2 = x <;> by_cases h3 : f 3 = x <;>
    simp only [h0, h1, h2, h3, ↓reduceIte] at h
  all_goals try omega
  · exact hno 0 1 (by decide) h0 h1
  · exact hno 0 1 (by decide) h0 h1
  · exact hno 0 1 (by decide) h0 h1
  · exact hno 0 1 (by decide) h0 h1
  · exact hno 0 2 (by decide) h0 h2
  · exact hno 0 2 (by decide) h0 h2
  · exact hno 0 3 (by decide) h0 h3
  · exact hno 1 2 (by decide) h1 h2
  · exact hno 1 2 (by decide) h1 h2
  · exact hno 1 3 (by decide) h1 h3
  · exact hno 2 3 (by decide) h2 h3

/-- **UNIVERSAL TWO-PAIR STEP DICHOTOMY (`twoPairStep_dichotomy_of_noOpp_no33`)**:
On an opposite-pair-free (`∀ i j, α i + α j ≠ D`) and `3+3`-free (`¬ HasShioda33SurfaceJoin D α`)
Shioda–Hodge 6-tuple `α`, **EVERY** `IsShiodaTwoPairStep D α β v c₁ c₂` step is either:
1. A trivial permutation (`List.Perm (toList6 α) (toList6 β)`), **OR**
2. Picks 2 distinct indices `i < j` from `α` and replaces them with `(D - x, D - y)`,
   producing an opposite-pair-free pure `(1,1)` surface `![α i, α j, x, y]`! -/
theorem twoPairStep_dichotomy_of_noOpp_no33 {D : ℕ} (hD : 3 ≤ D) {α β : Fin 6 → ℕ}
    {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    (hα : IsShiodaHodgeGeneral 2 D α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ D)
    (hno33 : ¬ HasShioda33SurfaceJoin D α)
    (hStep : IsShiodaTwoPairStep D α β v c₁ c₂) :
    List.Perm (toList6 α) (toList6 β) ∨
    ∃ (i j : Fin 6), i < j ∧ ∃ x y : ℕ,
      1 ≤ x ∧ x < D ∧ 1 ≤ y ∧ y < D ∧
      (∀ a b : Fin 4, a ≠ b →
        (![α i, α j, x, y] : Fin 4 → ℕ) a + (![α i, α j, x, y] : Fin 4 → ℕ) b ≠ D) ∧
      IsPure11FermatSurface D ![α i, α j, x, y] ∧
      List.Perm (toList6 β)
        ((((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α) ++
          [D - x, D - y]) := by
  classical
  rcases hStep with ⟨hc1_1, hc1_D, hc2_1, hc2_D, hα_rng, hv, hcnt⟩
  have hperm10 : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, D - c₁, c₂, D - c₂]
      [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] :=
    s56_list_perm_of_count_eq_union hcnt
  have hv_sum : v 0 + v 1 + v 2 + v 3 = 2 * D := by
    have h1 := hv.2 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (Nat.coprime_one_left D)
    rw [Fin.sum_univ_four] at h1
    have hmod : ∀ a : Fin 4, (1 * v a) % D = v a := fun a ↦ by
      rw [one_mul, Nat.mod_eq_of_lt]; have := (hv.1 a).2; omega
    simpa only [hmod, add_assoc] using h1
  by_cases hv_opp : ∃ a b : Fin 4, a ≠ b ∧ v a + v b = D
  · -- Case 1: `v` contains an opposite pair ⇒ `v ~ [p, D-p, q, D-q]` ⇒ `α ~ β`!
    left
    rcases hv_opp with ⟨a, b, hab, hvab⟩
    have hpair_split : ∃ x y : ℕ, 1 ≤ x ∧ x < D ∧ 1 ≤ y ∧ y < D ∧
        List.Perm [v 0, v 1, v 2, v 3] [x, D - x, y, D - y] := by
      have hv0 := hv.1 0; have hv1 := hv.1 1; have hv2 := hv.1 2; have hv3 := hv.1 3
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      · change v 0 + v 1 = D at hvab
        refine ⟨v 0, v 2, hv0.1, by omega, hv2.1, by omega, ?_⟩
        rw [show D - v 0 = v 1 by omega, show D - v 2 = v 3 by omega]
      · change v 0 + v 2 = D at hvab
        refine ⟨v 0, v 1, hv0.1, by omega, hv1.1, by omega, ?_⟩
        rw [show D - v 0 = v 2 by omega, show D - v 1 = v 3 by omega]
        exact List.Perm.cons _ (List.Perm.swap _ _ _)
      · change v 0 + v 3 = D at hvab
        refine ⟨v 0, v 1, hv0.1, by omega, hv1.1, by omega, ?_⟩
        rw [show D - v 0 = v 3 by omega, show D - v 1 = v 2 by omega]
        exact List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
          (List.Perm.swap _ _ _))
      · change v 1 + v 0 = D at hvab
        refine ⟨v 1, v 2, hv1.1, by omega, hv2.1, by omega, ?_⟩
        rw [show D - v 1 = v 0 by omega, show D - v 2 = v 3 by omega]
        exact List.Perm.swap _ _ _
      · change v 1 + v 2 = D at hvab
        refine ⟨v 1, v 0, hv1.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 1 = v 2 by omega, show D - v 0 = v 3 by omega]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      · change v 1 + v 3 = D at hvab
        refine ⟨v 1, v 0, hv1.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 1 = v 3 by omega, show D - v 0 = v 2 by omega]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
      · change v 2 + v 0 = D at hvab
        refine ⟨v 2, v 1, hv2.1, by omega, hv1.1, by omega, ?_⟩
        rw [show D - v 2 = v 0 by omega, show D - v 1 = v 3 by omega]
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      · change v 2 + v 1 = D at hvab
        refine ⟨v 2, v 0, hv2.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 2 = v 1 by omega, show D - v 0 = v 3 by omega]
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans
          ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
      · change v 2 + v 3 = D at hvab
        refine ⟨v 2, v 0, hv2.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 2 = v 3 by omega, show D - v 0 = v 1 by omega]
        exact List.perm_append_comm (l₁ := [v 0, v 1]) (l₂ := [v 2, v 3])
      · change v 3 + v 0 = D at hvab
        refine ⟨v 3, v 1, hv3.1, by omega, hv1.1, by omega, ?_⟩
        rw [show D - v 3 = v 0 by omega, show D - v 1 = v 2 by omega]
        exact (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      · change v 3 + v 1 = D at hvab
        refine ⟨v 3, v 0, hv3.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 3 = v 1 by omega, show D - v 0 = v 2 by omega]
        exact (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
            ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
      · change v 3 + v 2 = D at hvab
        refine ⟨v 3, v 0, hv3.1, by omega, hv0.1, by omega, ?_⟩
        rw [show D - v 3 = v 2 by omega, show D - v 0 = v 1 by omega]
        exact (List.perm_append_comm (l₁ := [v 0, v 1]) (l₂ := [v 2, v 3])).trans
          (List.Perm.swap _ _ _)
    rcases hpair_split with ⟨x, y, hx1, hxD, hy1, hyD, hvp⟩
    have hno_both : ∀ z : ℕ, 1 ≤ z → z < D → ¬ (z ∈ toList6 α ∧ D - z ∈ toList6 α) := by
      intro z hz1 hzD ⟨h1, h2⟩
      simp only [toList6, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      have hex1 : ∃ i : Fin 6, α i = z := by
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      have hex2 : ∃ j : Fin 6, α j = D - z := by
        rcases h2 with h | h | h | h | h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩
        · exact ⟨3, h.symm⟩
        · exact ⟨4, h.symm⟩
        · exact ⟨5, h.symm⟩
      rcases hex1 with ⟨i, hi⟩; rcases hex2 with ⟨j, hj⟩
      exact hopp i j (by omega)
    have hperm_xy : List.Perm (toList6 α ++ [c₁, D - c₁, c₂, D - c₂])
        (toList6 β ++ [x, D - x, y, D - y]) :=
      hperm10.trans (List.Perm.append_left (toList6 β) hvp)
    have hmem_pair : ∀ (z : ℕ) (a b : ℕ), 1 ≤ z → z < D → 1 ≤ a → a < D →
        (z = a ∨ z = D - a ∨ D - z = a ∨ D - z = D - a) →
        List.Perm [a, D - a] [z, D - z] := by
      intro z a b hz1 hzD ha1 haD h
      rcases h with rfl | h | h | h
      · exact List.Perm.refl _
      · have : D - z = a := by omega
        rw [this, h]; exact List.Perm.swap _ _ _
      · have hda : D - a = z := by omega
        rw [hda, ← h]; exact List.Perm.swap _ _ _
      · have : a = z := by omega
        rw [this]
    have hx_in : x ∈ toList6 α ++ [c₁, D - c₁, c₂, D - c₂] :=
      hperm_xy.symm.subset (by simp)
    have hdx_in : D - x ∈ toList6 α ++ [c₁, D - c₁, c₂, D - c₂] :=
      hperm_xy.symm.subset (by simp)
    have hnot_both_x := hno_both x hx1 hxD
    have hx_case : List.Perm [c₁, D - c₁] [x, D - x] ∨ List.Perm [c₂, D - c₂] [x, D - x] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx_in hdx_in
      by_cases hxα : x ∈ toList6 α
      · have hdxn : D - x ∉ toList6 α := fun h ↦ hnot_both_x ⟨hxα, h⟩
        rcases hdx_in.resolve_left hdxn with h | h | h | h
        · exact Or.inl (hmem_pair x c₁ c₂ hx1 hxD hc1_1 hc1_D (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl (hmem_pair x c₁ c₂ hx1 hxD hc1_1 hc1_D (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (hmem_pair x c₂ c₁ hx1 hxD hc2_1 hc2_D (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (hmem_pair x c₂ c₁ hx1 hxD hc2_1 hc2_D (Or.inr (Or.inr (Or.inr h))))
      · rcases hx_in.resolve_left hxα with h | h | h | h
        · exact Or.inl (hmem_pair x c₁ c₂ hx1 hxD hc1_1 hc1_D (Or.inl h))
        · exact Or.inl (hmem_pair x c₁ c₂ hx1 hxD hc1_1 hc1_D (Or.inr (Or.inl h)))
        · exact Or.inr (hmem_pair x c₂ c₁ hx1 hxD hc2_1 hc2_D (Or.inl h))
        · exact Or.inr (hmem_pair x c₂ c₁ hx1 hxD hc2_1 hc2_D (Or.inr (Or.inl h)))
    have hcancel_one : ∀ (c : ℕ), 1 ≤ c → c < D →
        List.Perm (toList6 α ++ [c, D - c]) (toList6 β ++ [y, D - y]) →
        List.Perm (toList6 α) (toList6 β) := by
      intro c hc1 hcD hp1
      have hy_in : y ∈ toList6 α ++ [c, D - c] := hp1.symm.subset (by simp)
      have hdy_in : D - y ∈ toList6 α ++ [c, D - c] := hp1.symm.subset (by simp)
      have hnot_both_y := hno_both y hy1 hyD
      have hy_p : List.Perm [c, D - c] [y, D - y] := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_in hdy_in
        by_cases hyα : y ∈ toList6 α
        · have hdyn : D - y ∉ toList6 α := fun h ↦ hnot_both_y ⟨hyα, h⟩
          rcases hdy_in.resolve_left hdyn with h | h
          · exact hmem_pair y c c hy1 hyD hc1 hcD (Or.inr (Or.inr (Or.inl h)))
          · exact hmem_pair y c c hy1 hyD hc1 hcD (Or.inr (Or.inr (Or.inr h)))
        · rcases hy_in.resolve_left hyα with h | h
          · exact hmem_pair y c c hy1 hyD hc1 hcD (Or.inl h)
          · exact hmem_pair y c c hy1 hyD hc1 hcD (Or.inr (Or.inl h))
      have hp2 : List.Perm (toList6 α ++ [y, D - y]) (toList6 β ++ [y, D - y]) :=
        (List.Perm.append_left (toList6 α) hy_p.symm).trans hp1
      exact (List.perm_append_right_iff [y, D - y]).mp hp2
    rcases hx_case with hp1 | hp2
    · have h1 : List.Perm ((toList6 α ++ [c₂, D - c₂]) ++ [x, D - x])
          ((toList6 β ++ [y, D - y]) ++ [x, D - x]) := by
        have hL : List.Perm ((toList6 α ++ [c₂, D - c₂]) ++ [x, D - x])
            (toList6 α ++ [c₁, D - c₁, c₂, D - c₂]) := by
          rw [List.append_assoc]
          refine List.Perm.append_left (toList6 α) ?_
          exact (List.Perm.append_left [c₂, D - c₂] hp1.symm).trans List.perm_append_comm
        have hR : List.Perm (toList6 β ++ [x, D - x, y, D - y])
            ((toList6 β ++ [y, D - y]) ++ [x, D - x]) := by
          rw [List.append_assoc]
          exact List.Perm.append_left (toList6 β)
            (List.perm_append_comm (l₁ := [x, D - x]) (l₂ := [y, D - y]))
        exact hL.trans (hperm_xy.trans hR)
      exact hcancel_one c₂ hc2_1 hc2_D ((List.perm_append_right_iff [x, D - x]).mp h1)
    · have h1 : List.Perm ((toList6 α ++ [c₁, D - c₁]) ++ [x, D - x])
          ((toList6 β ++ [y, D - y]) ++ [x, D - x]) := by
        have hL : List.Perm ((toList6 α ++ [c₁, D - c₁]) ++ [x, D - x])
            (toList6 α ++ [c₁, D - c₁, c₂, D - c₂]) := by
          rw [List.append_assoc]
          exact List.Perm.append_left (toList6 α) (List.Perm.append_left [c₁, D - c₁] hp2.symm)
        have hR : List.Perm (toList6 β ++ [x, D - x, y, D - y])
            ((toList6 β ++ [y, D - y]) ++ [x, D - x]) := by
          rw [List.append_assoc]
          exact List.Perm.append_left (toList6 β)
            (List.perm_append_comm (l₁ := [x, D - x]) (l₂ := [y, D - y]))
        exact hL.trans (hperm_xy.trans hR)
      exact hcancel_one c₁ hc1_1 hc1_D ((List.perm_append_right_iff [x, D - x]).mp h1)
  · -- Case 2: `v` is opposite-pair-free ⇒ `V` takes 2 elements from `Fin 6`, and 1 each from `{6,7}` and `{8,9}`!
    right
    push Not at hv_opp
    let lhsF : Fin 10 → ℕ :=
      ![α 0, α 1, α 2, α 3, α 4, α 5, c₁, D - c₁, c₂, D - c₂]
    let rhsF : Fin 10 → ℕ :=
      ![β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
    have hfr_lhs : (List.finRange 10).map lhsF =
        [α 0, α 1, α 2, α 3, α 4, α 5, c₁, D - c₁, c₂, D - c₂] := rfl
    have hfr_rhs : (List.finRange 10).map rhsF =
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] := rfl
    obtain ⟨π, hπ⟩ := s56_perm_toList10_exists_equiv (hfr_lhs.symm ▸ hfr_rhs.symm ▸ hperm10)
    let V : Finset (Fin 10) := ({6, 7, 8, 9} : Finset (Fin 10)).image π
    have hV_card : V.card = 4 := by
      rw [Finset.card_image_of_injective _ π.injective]; decide
    have hV_no67 : ¬ ((6 : Fin 10) ∈ V ∧ (7 : Fin 10) ∈ V) := by
      rintro ⟨h6, h7⟩
      rcases Finset.mem_image.mp h6 with ⟨a, ha, hπa⟩
      rcases Finset.mem_image.mp h7 with ⟨b, hb, hπb⟩
      have hab : a ≠ b := fun h ↦ by
        subst h; rw [hπa] at hπb; exact (by decide : (6 : Fin 10) ≠ 7) hπb
      have hfa := hπ a; rw [hπa] at hfa
      have hfb := hπ b; rw [hπb] at hfb
      have hsum_ab : rhsF a + rhsF b = D := by
        rw [← hfa, ← hfb]; change c₁ + (D - c₁) = D; omega
      have h69 : ∀ k ∈ ({6, 7, 8, 9} : Finset (Fin 10)),
          ∃ r : Fin 4, rhsF k = v r ∧ k.val = r.val + 6 := by
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      rcases h69 a ha with ⟨ra, hra, hva⟩
      rcases h69 b hb with ⟨rb, hrb, hvb⟩
      have hrne : ra ≠ rb := fun h ↦ hab (Fin.ext (by omega))
      exact hv_opp ra rb hrne (by rw [← hra, ← hrb]; exact hsum_ab)
    have hV_no89 : ¬ ((8 : Fin 10) ∈ V ∧ (9 : Fin 10) ∈ V) := by
      rintro ⟨h8, h9⟩
      rcases Finset.mem_image.mp h8 with ⟨a, ha, hπa⟩
      rcases Finset.mem_image.mp h9 with ⟨b, hb, hπb⟩
      have hab : a ≠ b := fun h ↦ by
        subst h; rw [hπa] at hπb; exact (by decide : (8 : Fin 10) ≠ 9) hπb
      have hfa := hπ a; rw [hπa] at hfa
      have hfb := hπ b; rw [hπb] at hfb
      have hsum_ab : rhsF a + rhsF b = D := by
        rw [← hfa, ← hfb]; change c₂ + (D - c₂) = D; omega
      have h69 : ∀ k ∈ ({6, 7, 8, 9} : Finset (Fin 10)),
          ∃ r : Fin 4, rhsF k = v r ∧ k.val = r.val + 6 := by
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      rcases h69 a ha with ⟨ra, hra, hva⟩
      rcases h69 b hb with ⟨rb, hrb, hvb⟩
      have hrne : ra ≠ rb := fun h ↦ hab (Fin.ext (by omega))
      exact hv_opp ra rb hrne (by rw [← hra, ← hrb]; exact hsum_ab)
    let S6 : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 ↦ (Fin.castAdd 4 k) ∈ V)
    have hcard_split : S6.card + (V ∩ ({6, 7} : Finset (Fin 10))).card +
        (V ∩ ({8, 9} : Finset (Fin 10))).card = 4 := by
      have hS6_eq : S6.card = (V ∩ ({0, 1, 2, 3, 4, 5} : Finset (Fin 10))).card := by
        refine Finset.card_bij (fun k _ ↦ Fin.castAdd 4 k) ?_ ?_ ?_
        · intro k hk
          simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine Finset.mem_inter.mpr ⟨hk, ?_⟩
          fin_cases k <;> decide
        · intro a _ b _ h; exact Fin.castAdd_injective 6 4 h
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxV, hx6⟩
          fin_cases x <;> simp at hx6
          · exact ⟨0, by simpa [S6] using hxV, rfl⟩
          · exact ⟨1, by simpa [S6] using hxV, rfl⟩
          · exact ⟨2, by simpa [S6] using hxV, rfl⟩
          · exact ⟨3, by simpa [S6] using hxV, rfl⟩
          · exact ⟨4, by simpa [S6] using hxV, rfl⟩
          · exact ⟨5, by simpa [S6] using hxV, rfl⟩
      rw [hS6_eq]
      have hunion : V = (V ∩ {0, 1, 2, 3, 4, 5}) ∪ (V ∩ {6, 7}) ∪ (V ∩ {8, 9}) := by
        ext x; fin_cases x <;> simp
      have hd1 : Disjoint (V ∩ ({0, 1, 2, 3, 4, 5} : Finset (Fin 10))) (V ∩ {6, 7}) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.disjoint_left.mp
            (by decide : Disjoint ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)) {6, 7}))
            (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hd2 : Disjoint ((V ∩ ({0, 1, 2, 3, 4, 5} : Finset (Fin 10))) ∪ (V ∩ {6, 7}))
          (V ∩ {8, 9}) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          have hb := (Finset.mem_inter.mp h2).2
          have ha : x ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) := by
            rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact (by decide : ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)) ⊆ {0, 1, 2, 3, 4, 5, 6, 7})
                (Finset.mem_inter.mp h1a).2
            · exact (by decide : ({6, 7} : Finset (Fin 10)) ⊆ {0, 1, 2, 3, 4, 5, 6, 7})
                (Finset.mem_inter.mp h1b).2
          exact (Finset.disjoint_left.mp
            (by decide : Disjoint ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) {8, 9})) ha hb
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, ← hunion,
        hV_card]
    have hc67_le : (V ∩ ({6, 7} : Finset (Fin 10))).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hle2 : (V ∩ ({6, 7} : Finset (Fin 10))).card ≤ ({6, 7} : Finset (Fin 10)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcard2 : ({6, 7} : Finset (Fin 10)).card = 2 := by decide
      have heq : V ∩ ({6, 7} : Finset (Fin 10)) = {6, 7} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h6 : (6 : Fin 10) ∈ V ∩ {6, 7} :=
        heq.symm ▸ (by decide : (6 : Fin 10) ∈ ({6, 7} : Finset (Fin 10)))
      have h7 : (7 : Fin 10) ∈ V ∩ {6, 7} :=
        heq.symm ▸ (by decide : (7 : Fin 10) ∈ ({6, 7} : Finset (Fin 10)))
      exact hV_no67 ⟨(Finset.mem_inter.mp h6).1, (Finset.mem_inter.mp h7).1⟩
    have hc89_le : (V ∩ ({8, 9} : Finset (Fin 10))).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hle2 : (V ∩ ({8, 9} : Finset (Fin 10))).card ≤ ({8, 9} : Finset (Fin 10)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcard2 : ({8, 9} : Finset (Fin 10)).card = 2 := by decide
      have heq : V ∩ ({8, 9} : Finset (Fin 10)) = {8, 9} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h8 : (8 : Fin 10) ∈ V ∩ {8, 9} :=
        heq.symm ▸ (by decide : (8 : Fin 10) ∈ ({8, 9} : Finset (Fin 10)))
      have h9 : (9 : Fin 10) ∈ V ∩ {8, 9} :=
        heq.symm ▸ (by decide : (9 : Fin 10) ∈ ({8, 9} : Finset (Fin 10)))
      exact hV_no89 ⟨(Finset.mem_inter.mp h8).1, (Finset.mem_inter.mp h9).1⟩
    have hV_t_sum : ∀ t ∈ Finset.Ioo 0 D, Nat.Coprime t D →
        ∑ x ∈ V, (t * lhsF x) % D = 2 * D := by
      intro t ht hcop
      have hv_t := hv.2 t ht hcop
      rw [Fin.sum_univ_four] at hv_t
      have h69 : ∑ k ∈ ({6, 7, 8, 9} : Finset (Fin 10)), (t * rhsF k) % D = 2 * D := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simpa [rhsF, add_assoc] using hv_t
      rw [← h69]
      dsimp only [V]
      rw [Finset.sum_image (fun a _ b _ h ↦ π.injective h)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hπ k]
    have hS6_ne4 : S6.card ≠ 4 := by
      intro h4
      have hc01 : (V ∩ ({6, 7} : Finset (Fin 10))).card = 0 := by omega
      have hc02 : (V ∩ ({8, 9} : Finset (Fin 10))).card = 0 := by omega
      have hV_sub : V = S6.image (Fin.castAdd 4) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hx67 : x ∉ ({6, 7} : Finset (Fin 10)) := fun h ↦ by
            have := Finset.card_eq_zero.mp hc01
            exact Finset.notMem_empty x (this ▸ Finset.mem_inter.mpr ⟨hx, h⟩)
          have hx89 : x ∉ ({8, 9} : Finset (Fin 10)) := fun h ↦ by
            have := Finset.card_eq_zero.mp hc02
            exact Finset.notMem_empty x (this ▸ Finset.mem_inter.mpr ⟨hx, h⟩)
          fin_cases x
          · exact Finset.mem_image.mpr ⟨0, by simpa [S6] using hx, rfl⟩
          · exact Finset.mem_image.mpr ⟨1, by simpa [S6] using hx, rfl⟩
          · exact Finset.mem_image.mpr ⟨2, by simpa [S6] using hx, rfl⟩
          · exact Finset.mem_image.mpr ⟨3, by simpa [S6] using hx, rfl⟩
          · exact Finset.mem_image.mpr ⟨4, by simpa [S6] using hx, rfl⟩
          · exact Finset.mem_image.mpr ⟨5, by simpa [S6] using hx, rfl⟩
          · exact (hx67 (by decide)).elim
          · exact (hx67 (by decide)).elim
          · exact (hx89 (by decide)).elim
          · exact (hx89 (by decide)).elim
        · rw [Finset.card_image_of_injective _ (Fin.castAdd_injective 6 4), h4, hV_card]
      have hsumS6 : ∑ k ∈ S6, α k = 2 * D := by
        have h1 := hV_t_sum 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (Nat.coprime_one_left D)
        rw [hV_sub, Finset.sum_image (fun a _ b _ h ↦ Fin.castAdd_injective 6 4 h)] at h1
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans h1
        have hlk : lhsF (Fin.castAdd 4 k) = α k := by fin_cases k <;> rfl
        rw [hlk, one_mul, Nat.mod_eq_of_lt]; have := (hα.1 k).2; omega
      have hcompl_card : (Finset.univ \ S6).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S6),
          Finset.card_fin, h4]
      obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hcompl_card
      have hsum_all := isShiodaHodgeGeneral_sum_eq (by omega) hα
      have hsp := Finset.sum_sdiff (f := α) (Finset.subset_univ S6)
      rw [hpair, Finset.sum_pair hpq, hsumS6, hsum_all] at hsp
      exact hopp p q (by omega)
    have hS6_ne3 : S6.card ≠ 3 := by
      intro h3
      have hrest_card : (V \ S6.image (Fin.castAdd 4)).card = 1 := by
        have hsub : S6.image (Fin.castAdd 4) ⊆ V := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact (Finset.mem_filter.mp hk).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hV_card,
          Finset.card_image_of_injective _ (Fin.castAdd_injective 6 4), h3]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrest_card
      have hwV : w ∈ V := by
        have : w ∈ V \ S6.image (Fin.castAdd 4) := hw_eq ▸ Finset.mem_singleton_self w
        exact (Finset.mem_sdiff.mp this).1
      have hw_notS6 : w ∉ S6.image (Fin.castAdd 4) := by
        have : w ∈ V \ S6.image (Fin.castAdd 4) := hw_eq ▸ Finset.mem_singleton_self w
        exact (Finset.mem_sdiff.mp this).2
      have hV_eq : V = insert w (S6.image (Fin.castAdd 4)) := by
        ext x; constructor
        · intro hx
          by_cases hmem : x ∈ S6.image (Fin.castAdd 4)
          · exact Finset.mem_insert_of_mem hmem
          · have : x ∈ ({w} : Finset (Fin 10)) := hw_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hmem⟩
            exact Finset.mem_insert_self _ _ |> fun h ↦ by rwa [Finset.mem_singleton.mp this]
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hmem
          · exact hwV
          · rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
            exact (Finset.mem_filter.mp hk).2
      have hlw_rng : 1 ≤ lhsF w ∧ lhsF w < D := by
        have hw69 : w ∈ ({6, 7, 8, 9} : Finset (Fin 10)) := by
          fin_cases w
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨0, by simpa [S6] using hwV, rfl⟩)
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨1, by simpa [S6] using hwV, rfl⟩)
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨2, by simpa [S6] using hwV, rfl⟩)
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨3, by simpa [S6] using hwV, rfl⟩)
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨4, by simpa [S6] using hwV, rfl⟩)
          · exfalso; exact hw_notS6 (Finset.mem_image.mpr ⟨5, by simpa [S6] using hwV, rfl⟩)
          · decide
          · decide
          · decide
          · decide
        fin_cases w <;> simp at hw69
        · change 1 ≤ c₁ ∧ c₁ < D; omega
        · change 1 ≤ D - c₁ ∧ D - c₁ < D; omega
        · change 1 ≤ c₂ ∧ c₂ < D; omega
        · change 1 ≤ D - c₂ ∧ D - c₂ < D; omega
      have hS6_wt : ∀ t ∈ Finset.Ioo 0 D, Nat.Coprime t D →
          (∑ k ∈ S6, (t * α k) % D) + (t * lhsF w) % D = 2 * D := by
        intro t ht hcop
        have h1 := hV_t_sum t ht hcop
        rw [hV_eq, Finset.sum_insert hw_notS6,
          Finset.sum_image (fun a _ b _ h ↦ Fin.castAdd_injective 6 4 h)] at h1
        have hcongr : ∑ k ∈ S6, (t * lhsF (Fin.castAdd 4 k)) % D = ∑ k ∈ S6, (t * α k) % D :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hlk : lhsF (Fin.castAdd 4 k) = α k := by fin_cases k <;> rfl
            rw [hlk]
        rw [hcongr] at h1; omega
      have hsum1 := hS6_wt 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (Nat.coprime_one_left D)
      have hmod_S6 : ∑ k ∈ S6, (1 * α k) % D = ∑ k ∈ S6, α k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [one_mul, Nat.mod_eq_of_lt]; have := (hα.1 k).2; omega
      rw [hmod_S6, one_mul, Nat.mod_eq_of_lt hlw_rng.2] at hsum1
      have hc1_eq : (D - (∑ k ∈ S6, α k) % D) % D = lhsF w := by
        have hmod : (∑ k ∈ S6, α k) % D = D - lhsF w := by
          have : ∑ k ∈ S6, α k = (D - lhsF w) + 1 * D := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show D - (D - lhsF w) = lhsF w by omega, Nat.mod_eq_of_lt hlw_rng.2]
      apply hno33
      refine ⟨S6, h3, by rw [hc1_eq]; exact hlw_rng.1, by rw [hc1_eq]; exact hlw_rng.2,
        hα.1, fun t ht hcop ↦ ?_⟩
      rw [hc1_eq]
      have hwt1 := hS6_wt t ht hcop
      have ht1 : 1 ≤ t := by have := (Finset.mem_Ioo.mp ht).1; omega
      have htd : t < D := (Finset.mem_Ioo.mp ht).2
      have hfull := hα.2 t ht1 htd hcop
      have hsp := Finset.sum_sdiff (f := fun k : Fin 6 ↦ (t * α k) % D) (Finset.subset_univ S6)
      rw [hfull] at hsp
      have hcompl := s56_mul_mod_compl hlw_rng.1 hlw_rng.2 hcop
      exact ⟨hwt1, by omega⟩
    have hS6_card2 : S6.card = 2 := by omega
    have hc67_eq1 : (V ∩ ({6, 7} : Finset (Fin 10))).card = 1 := by omega
    have hc89_eq1 : (V ∩ ({8, 9} : Finset (Fin 10))).card = 1 := by omega
    obtain ⟨i0, j0, hij0, hS6_pair⟩ := Finset.card_eq_two.mp hS6_card2
    have hij_ord : ∃ i j : Fin 6, i < j ∧ S6 = {i, j} := by
      rcases lt_or_gt_of_ne hij0 with hlt | hgt
      · exact ⟨i0, j0, hlt, hS6_pair⟩
      · exact ⟨j0, i0, hgt, hS6_pair.trans (Finset.pair_comm i0 j0)⟩
    rcases hij_ord with ⟨i, j, hij, hS6_ij⟩
    obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp hc67_eq1
    obtain ⟨p₂, hp₂_eq⟩ := Finset.card_eq_one.mp hc89_eq1
    have hp₁_mem : p₁ ∈ V ∧ p₁ ∈ ({6, 7} : Finset (Fin 10)) :=
      Finset.mem_inter.mp (hp₁_eq ▸ Finset.mem_singleton_self p₁)
    have hp₂_mem : p₂ ∈ V ∧ p₂ ∈ ({8, 9} : Finset (Fin 10)) :=
      Finset.mem_inter.mp (hp₂_eq ▸ Finset.mem_singleton_self p₂)
    let x : ℕ := lhsF p₁
    let y : ℕ := lhsF p₂
    have hx_rng : 1 ≤ x ∧ x < D := by
      have hp1 := hp₁_mem.2; fin_cases p₁ <;> simp at hp1
      · change 1 ≤ c₁ ∧ c₁ < D; omega
      · change 1 ≤ D - c₁ ∧ D - c₁ < D; omega
    have hy_rng : 1 ≤ y ∧ y < D := by
      have hp2 := hp₂_mem.2; fin_cases p₂ <;> simp at hp2
      · change 1 ≤ c₂ ∧ c₂ < D; omega
      · change 1 ≤ D - c₂ ∧ D - c₂ < D; omega
    -- `V = {castAdd 4 i, castAdd 4 j, p₁, p₂}` ⇒ `![α i, α j, x, y]` `v`'nin permütasyonudur!
    let q₁ : Fin 10 := if p₁ = 6 then 7 else 6
    let q₂ : Fin 10 := if p₂ = 8 then 9 else 8
    have hq₁_val : lhsF q₁ = D - x := by
      have hp1 := hp₁_mem.2; fin_cases p₁ <;> simp at hp1
      · change D - c₁ = D - c₁; rfl
      · change c₁ = D - (D - c₁); omega
    have hq₂_val : lhsF q₂ = D - y := by
      have hp2 := hp₂_mem.2; fin_cases p₂ <;> simp at hp2
      · change D - c₂ = D - c₂; rfl
      · change c₂ = D - (D - c₂); omega
    have hV_eq4 : V = {Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂} := by
      have hsub : ({Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂} : Finset (Fin 10)) ⊆ V := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · have hiS : i ∈ S6 := hS6_ij.symm ▸ Finset.mem_insert_self i {j}
          exact (Finset.mem_filter.mp hiS).2
        · have hjS : j ∈ S6 := hS6_ij.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          exact (Finset.mem_filter.mp hjS).2
        · exact hp₁_mem.1
        · exact hp₂_mem.1
      have hcard4 : ({Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂} : Finset (Fin 10)).card = 4 := by
        have h1 : Fin.castAdd 4 i ≠ Fin.castAdd 4 j := fun h ↦
          ne_of_lt hij (Fin.castAdd_injective 6 4 h)
        have h2 : Fin.castAdd 4 i ≠ p₁ := by
          have := hp₁_mem.2; fin_cases p₁ <;> simp at this <;> fin_cases i <;> decide
        have h3 : Fin.castAdd 4 i ≠ p₂ := by
          have := hp₂_mem.2; fin_cases p₂ <;> simp at this <;> fin_cases i <;> decide
        have h4 : Fin.castAdd 4 j ≠ p₁ := by
          have := hp₁_mem.2; fin_cases p₁ <;> simp at this <;> fin_cases j <;> decide
        have h5 : Fin.castAdd 4 j ≠ p₂ := by
          have := hp₂_mem.2; fin_cases p₂ <;> simp at this <;> fin_cases j <;> decide
        have h6 : p₁ ≠ p₂ := fun heq ↦
          (Finset.disjoint_left.mp (by decide : Disjoint ({6, 7} : Finset (Fin 10)) {8, 9}))
            hp₁_mem.2 (heq ▸ hp₂_mem.2)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h6]
        · simp [h4, h5]
        · simp [h1, h2, h3]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hV_card, hcard4])).symm
    -- `![α i, α j, x, y]` listesi `[v 0, v 1, v 2, v 3]`'ün kesin permütasyonu:
    have hV_perm_v : List.Perm [α i, α j, x, y] [v 0, v 1, v 2, v 3] := by
      have hV_nodup : [Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂].Nodup := by
        have h1 : Fin.castAdd 4 i ≠ Fin.castAdd 4 j := fun h ↦
          ne_of_lt hij (Fin.castAdd_injective 6 4 h)
        have h2 : Fin.castAdd 4 i ≠ p₁ := by
          have := hp₁_mem.2; fin_cases p₁ <;> simp at this <;> fin_cases i <;> decide
        have h3 : Fin.castAdd 4 i ≠ p₂ := by
          have := hp₂_mem.2; fin_cases p₂ <;> simp at this <;> fin_cases i <;> decide
        have h4 : Fin.castAdd 4 j ≠ p₁ := by
          have := hp₁_mem.2; fin_cases p₁ <;> simp at this <;> fin_cases j <;> decide
        have h5 : Fin.castAdd 4 j ≠ p₂ := by
          have := hp₂_mem.2; fin_cases p₂ <;> simp at this <;> fin_cases j <;> decide
        have h6 : p₁ ≠ p₂ := fun heq ↦
          (Finset.disjoint_left.mp (by decide : Disjoint ({6, 7} : Finset (Fin 10)) {8, 9}))
            hp₁_mem.2 (heq ▸ hp₂_mem.2)
        simp [h1, h2, h3, h4, h5, h6]
      have hR_nodup : ([6, 7, 8, 9] : List (Fin 10)).map π |>.Nodup :=
        (by decide : ([6, 7, 8, 9] : List (Fin 10)).Nodup).map π.injective
      have hidx_perm : List.Perm [Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂]
          (([6, 7, 8, 9] : List (Fin 10)).map π) := by
        refine (List.perm_ext_iff_of_nodup hV_nodup hR_nodup).mpr fun u ↦ ?_
        have hL : u ∈ [Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂] ↔ u ∈ V := by
          rw [hV_eq4]; simp
        have hR : u ∈ ([6, 7, 8, 9] : List (Fin 10)).map π ↔ u ∈ V := by
          dsimp only [V]; simp
        rw [hL, hR]
      have hmap := hidx_perm.map lhsF
      have hli : lhsF (Fin.castAdd 4 i) = α i := by fin_cases i <;> rfl
      have hlj : lhsF (Fin.castAdd 4 j) = α j := by fin_cases j <;> rfl
      have hL_eq : [Fin.castAdd 4 i, Fin.castAdd 4 j, p₁, p₂].map lhsF = [α i, α j, x, y] := by
        simp [hli, hlj, x, y]
      have hR_eq : (([6, 7, 8, 9] : List (Fin 10)).map π).map lhsF = [v 0, v 1, v 2, v 3] := by
        simp [hπ, rhsF]
      rwa [hL_eq, hR_eq] at hmap
    have hV_no_opp : ∀ a b : Fin 4, a ≠ b →
        (![α i, α j, x, y] : Fin 4 → ℕ) a + (![α i, α j, x, y] : Fin 4 → ℕ) b ≠ D := by
      have hv_pair_no : ∀ a b : Fin 4, a ≠ b →
          (![α i, α j, x, y] : Fin 4 → ℕ) a + (![α i, α j, x, y] : Fin 4 → ℕ) b ≠ D := by
        intro a b hab heq
        -- `a ≠ b` ⇒ the elements `(v'_a, v'_b)` come from distinct indices within `[v 0..v 3]`!
        have h2 : List.Perm [v 0, v 1, v 2, v 3] [α i, α j, x, y] := hV_perm_v.symm
        let v' : Fin 4 → ℕ := ![α i, α j, x, y]
        have hcnt_a :
            [v 0, v 1, v 2, v 3].count (v' a) = [v' 0, v' 1, v' 2, v' 3].count (v' a) :=
          h2.count_eq (v' a)
        by_cases hval : v' a = v' b
        · have hge2 : 2 ≤ [v' 0, v' 1, v' 2, v' 3].count (v' a) :=
            s56_count_ge_two_fin4 v' hab hval
          rw [← hcnt_a] at hge2
          rcases s56_exists_ne_eq_of_count_ge_two_fin4 v (v' a) hge2 with ⟨r, s, hrs, hr, hs⟩
          exact hv_opp r s hrs (by rw [hr, hs]; calc v' a + v' a = v' a + v' b := by rw [hval]
            _ = D := heq)
        · have hmem_a : v' a ∈ [v 0, v 1, v 2, v 3] :=
            h2.symm.subset (by fin_cases a <;> simp [v'])
          have hmem_b : v' b ∈ [v 0, v 1, v 2, v 3] :=
            h2.symm.subset (by fin_cases b <;> simp [v'])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_a hmem_b
          have hex_a : ∃ r : Fin 4, v r = v' a := by
            rcases hmem_a with h | h | h | h
            · exact ⟨0, h.symm⟩
            · exact ⟨1, h.symm⟩
            · exact ⟨2, h.symm⟩
            · exact ⟨3, h.symm⟩
          have hex_b : ∃ s : Fin 4, v s = v' b := by
            rcases hmem_b with h | h | h | h
            · exact ⟨0, h.symm⟩
            · exact ⟨1, h.symm⟩
            · exact ⟨2, h.symm⟩
            · exact ⟨3, h.symm⟩
          rcases hex_a with ⟨r, hr⟩; rcases hex_b with ⟨s, hs⟩
          have hrs : r ≠ s := fun h ↦ hval (by rw [← hr, ← hs, h])
          exact hv_opp r s hrs (by rw [hr, hs]; exact heq)
      exact hv_pair_no
    have hV_p11 : IsPure11FermatSurface D ![α i, α j, x, y] := by
      refine ⟨fun a ↦ ?_, fun t ht hcop ↦ ?_⟩
      · fin_cases a
        · exact hα.1 i
        · exact hα.1 j
        · change 1 ≤ x ∧ x ≤ D - 1; exact ⟨hx_rng.1, by omega⟩
        · change 1 ≤ y ∧ y ≤ D - 1; exact ⟨hy_rng.1, by omega⟩
      · have hsum_map := (hV_perm_v.map (fun z ↦ (t * z) % D)).sum_eq
        have hvt := hv.2 t ht hcop
        rw [Fin.sum_univ_four] at hvt ⊢
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum_map
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc] using
          hsum_map.trans (by simpa only [add_assoc] using hvt)
    -- Permutation of the remaining 6 elements with `toList6 β`:
    have hβ_perm : List.Perm (toList6 β)
        ((((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α) ++
          [D - x, D - y]) := by
      have hα_split : List.Perm (toList6 α)
          ([α i, α j] ++ (((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α)) := by
        have h6 : List.Perm (List.finRange 6)
            ([i, j] ++ (List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))) := by
          have hnd1 : (List.finRange 6).Nodup := List.nodup_finRange 6
          have hnd2 :
              ([i, j] ++ (List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).Nodup := by
            rw [List.nodup_append]
            refine ⟨by simp [ne_of_lt hij], (List.nodup_finRange 6).filter _, fun a ha b hb h ↦ ?_⟩
            subst h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            simp only [List.mem_filter, decide_eq_true_eq] at hb
            rcases ha with rfl | rfl
            · exact hb.2.1 rfl
            · exact hb.2.2 rfl
          refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun k ↦ ?_
          simp only [List.mem_finRange, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_filter, true_and, decide_eq_true_eq, true_iff]
          by_cases hki : k = i
          · exact Or.inl (Or.inl hki)
          · by_cases hkj : k = j
            · exact Or.inl (Or.inr hkj)
            · exact Or.inr ⟨hki, hkj⟩
        have hmap := h6.map α
        have hL : (List.finRange 6).map α = toList6 α := rfl
        rw [hL, List.map_append] at hmap
        exact hmap
      have hc_split : List.Perm [c₁, D - c₁, c₂, D - c₂] [x, y, D - x, D - y] := by
        have h1 : List.Perm [c₁, D - c₁] [x, D - x] := by
          have := hp₁_mem.2; fin_cases p₁ <;> simp at this
          · change List.Perm [c₁, D - c₁] [c₁, D - c₁]; exact List.Perm.refl _
          · change List.Perm [c₁, D - c₁] [D - c₁, D - (D - c₁)]
            rw [Nat.sub_sub_self (le_of_lt hc1_D)]; exact List.Perm.swap _ _ _
        have h2 : List.Perm [c₂, D - c₂] [y, D - y] := by
          have := hp₂_mem.2; fin_cases p₂ <;> simp at this
          · change List.Perm [c₂, D - c₂] [c₂, D - c₂]; exact List.Perm.refl _
          · change List.Perm [c₂, D - c₂] [D - c₂, D - (D - c₂)]
            rw [Nat.sub_sub_self (le_of_lt hc2_D)]; exact List.Perm.swap _ _ _
        have h12 : List.Perm [c₁, D - c₁, c₂, D - c₂] [x, D - x, y, D - y] :=
          List.Perm.append h1 h2
        exact h12.trans (List.Perm.cons x (List.Perm.swap y (D - x) [D - y]))
      have hfull_L : List.Perm (toList6 α ++ [c₁, D - c₁, c₂, D - c₂])
          (((((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α) ++
              [D - x, D - y]) ++
            [α i, α j, x, y]) := by
        have h1 := List.Perm.append hα_split hc_split
        refine h1.trans ?_
        let remL := ((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α
        have hswap1 : List.Perm (([α i, α j] ++ remL) ++ [x, y, D - x, D - y])
            ((remL ++ [α i, α j]) ++ ([x, y] ++ [D - x, D - y])) :=
          List.Perm.append List.perm_append_comm (List.Perm.refl _)
        refine hswap1.trans ?_
        rw [List.append_assoc, List.append_assoc]
        refine List.Perm.append_left remL ?_
        have hmid : List.Perm ([α i, α j] ++ ([x, y] ++ [D - x, D - y]))
            ([α i, α j, x, y] ++ [D - x, D - y]) := by
          rw [← List.append_assoc]; exact List.Perm.refl _
        exact hmid.trans List.perm_append_comm
      have hfull_R : List.Perm (toList6 β ++ [v 0, v 1, v 2, v 3])
          (toList6 β ++ [α i, α j, x, y]) :=
        List.Perm.append_left (toList6 β) hV_perm_v.symm
      exact ((List.perm_append_right_iff [α i, α j, x, y]).mp
        (hfull_R.symm.trans (hperm10.symm.trans hfull_L)))
    exact ⟨i, j, hij, x, y, hx_rng.1, hx_rng.2, hy_rng.1, hy_rng.2, hV_no_opp, hV_p11, hβ_perm⟩

/-- Fast kernel checker: verifies on given `D, U` that all non-trivial two-pair steps
emerging from `α` are permutations of a 6-tuple in `targets`. -/
def checkClosedComponentBool (D : Nat) (U : List Nat) (α : List Nat)
    (targets : List (List Nat)) : Bool :=
  let pairs : List (Nat × Nat) :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
     (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  let d2 := Nat.mul 2 D
  pairs.all fun (i, j) ↦
    let ai := α.getD i 0
    let aj := α.getD j 0
    let rem := ((List.finRange 6).filter (fun k ↦ !(Nat.beq k.val i) && !(Nat.beq k.val j))).map
      (fun k ↦ α.getD k.val 0)
    (List.range D).all fun x ↦
      bif Nat.beq x 0 then true else
      let s := Nat.add (Nat.add ai aj) x
      bif Nat.ble d2 s then true else
      let y := Nat.sub d2 s
      bif Nat.ble D y then true else
      bif Nat.beq (Nat.add ai x) D || Nat.beq (Nat.add ai y) D ||
          Nat.beq (Nat.add aj x) D || Nat.beq (Nat.add aj y) D ||
          Nat.beq (Nat.add x y) D then true else
      let isP11 := U.all fun t ↦
        Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t ai) D) (Nat.mod (Nat.mul t aj) D))
          (Nat.add (Nat.mod (Nat.mul t x) D) (Nat.mod (Nat.mul t y) D))) d2
      bif !isP11 then true else
      let cand := sortListNat (rem ++ [Nat.sub D x, Nat.sub D y])
      targets.any fun tgt ↦ eqListNat cand (sortListNat tgt)

private lemma s56_insertNat_perm (a : Nat) : ∀ l : List Nat, List.Perm (insertNat a l) (a :: l)
  | [] => List.Perm.refl _
  | b :: bs => by
      dsimp only [insertNat]
      cases Nat.ble a b
      · simp only [Bool.cond_false]
        exact (List.Perm.cons b (s56_insertNat_perm a bs)).trans (List.Perm.swap a b bs)
      · exact List.Perm.refl _

private lemma s56_sortListNat_perm : ∀ l : List Nat, List.Perm (sortListNat l) l
  | [] => List.Perm.refl _
  | a :: as =>
      (s56_insertNat_perm a (sortListNat as)).trans (List.Perm.cons a (s56_sortListNat_perm as))

private lemma s56_eqListNat_eq : ∀ l₁ l₂ : List Nat, eqListNat l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
      dsimp only [eqListNat] at h
      cases hb : Nat.beq a b
      · rw [hb] at h; cases h
      · rw [hb, Bool.cond_true] at h
        rw [s56_nat_beq_true.mp hb, s56_eqListNat_eq as bs h]

private lemma checkClosedComponentBool_sound {D : ℕ} (hD : 3 ≤ D) {U : List ℕ}
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < D ∧ Nat.Coprime t D)
    {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    {targets : List (Fin 6 → ℕ)}
    (hα : IsShiodaHodgeGeneral 2 D α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ D)
    (hno33 : ¬ HasShioda33SurfaceJoin D α)
    (hchk : checkClosedComponentBool D U (toList6 α) (targets.map toList6) = true)
    (hStep : IsShiodaTwoPairStep D α β v c₁ c₂) :
    List.Perm (toList6 β) (toList6 α) ∨ ∃ γ ∈ targets, List.Perm (toList6 β) (toList6 γ) := by
  rcases twoPairStep_dichotomy_of_noOpp_no33 hD hα hopp hno33 hStep with htriv |
    ⟨i, j, hij, x, y, hx1, hxD, hy1, hyD, hv_noopp, hv_p11, hβ_perm⟩
  · exact Or.inl htriv.symm
  · right
    have hij_mem : (i.val, j.val) ∈
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
         (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] := by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
    dsimp only [checkClosedComponentBool] at hchk
    have hp := List.all_eq_true.mp hchk (i.val, j.val) hij_mem
    have hx := List.all_eq_true.mp hp x (List.mem_range.mpr hxD)
    have hget : ∀ k : Fin 6, (toList6 α).getD k.val 0 = α k := fun k ↦ by
      fin_cases k <;> rfl
    have hai : (toList6 α).getD i.val 0 = α i := hget i
    have haj : (toList6 α).getD j.val 0 = α j := hget j
    have hy_sum : α i + α j + x + y = 2 * D := by
      have h1 := hv_p11.2 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (Nat.coprime_one_left D)
      rw [Fin.sum_univ_four] at h1
      have hmod : ∀ a : Fin 4, (1 * (![α i, α j, x, y] : Fin 4 → ℕ) a) % D =
          (![α i, α j, x, y] : Fin 4 → ℕ) a := fun a ↦ by
        rw [one_mul, Nat.mod_eq_of_lt]; have := (hv_p11.1 a).2; omega
      have h0 := hmod 0; have h1' := hmod 1; have h2 := hmod 2; have h3 := hmod 3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2 h3 h1
      rw [h0, h1', h2, h3] at h1; omega
    have hx_ne0 : Nat.beq x 0 = false := s56_nat_beq_false.mpr (by omega)
    have hs_lt : Nat.ble (Nat.mul 2 D) (Nat.add (Nat.add (α i) (α j)) x) = false := by
      change decide (2 * D ≤ α i + α j + x) = false; simp; omega
    have hy_eq : Nat.sub (Nat.mul 2 D) (Nat.add (Nat.add (α i) (α j)) x) = y := by
      change 2 * D - (α i + α j + x) = y; omega
    have hy_lt : Nat.ble D y = false := by
      change decide (D ≤ y) = false; simp; omega
    have hno_opp_b : (Nat.beq (Nat.add (α i) x) D || Nat.beq (Nat.add (α i) y) D ||
        Nat.beq (Nat.add (α j) x) D || Nat.beq (Nat.add (α j) y) D ||
        Nat.beq (Nat.add x y) D) = false := by
      have h02 := hv_noopp 0 2 (by decide)
      have h03 := hv_noopp 0 3 (by decide)
      have h12 := hv_noopp 1 2 (by decide)
      have h13 := hv_noopp 1 3 (by decide)
      have h23 := hv_noopp 2 3 (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02 h03 h12 h13 h23
      simp only [Bool.or_eq_false_iff, s56_nat_beq_false]
      exact ⟨⟨⟨⟨h02, h03⟩, h12⟩, h13⟩, h23⟩
    have hp11_b : U.all (fun t ↦
        Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t (α i)) D) (Nat.mod (Nat.mul t (α j)) D))
          (Nat.add (Nat.mod (Nat.mul t x) D) (Nat.mod (Nat.mul t y) D))) (Nat.mul 2 D)) = true := by
      refine List.all_eq_true.mpr fun t htU ↦ ?_
      have ht := hU t htU
      have h2 := hv_p11.2 t (Finset.mem_Ioo.mpr ⟨by omega, ht.2.1⟩) ht.2.2
      rw [Fin.sum_univ_four] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
      refine s56_nat_beq_true.mpr ?_
      change ((t * α i) % D + (t * α j) % D) + ((t * x) % D + (t * y) % D) = 2 * D
      omega
    dsimp only at hx
    rw [hai, haj, hx_ne0, Bool.cond_false, hs_lt, Bool.cond_false, hy_eq, hy_lt, Bool.cond_false,
      hno_opp_b, Bool.cond_false, hp11_b, Bool.not_true, Bool.cond_false] at hx
    rw [List.any_eq_true] at hx
    rcases hx with ⟨tgtL, htgtL, heqL⟩
    rcases List.mem_map.mp htgtL with ⟨γ, hγ, rfl⟩
    have hrem_eq : (((List.finRange 6).filter
        (fun k ↦ !(Nat.beq k.val i.val) && !(Nat.beq k.val j.val))).map
        (fun k ↦ (toList6 α).getD k.val 0)) =
        ((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α := by
      have hf : (fun k : Fin 6 ↦ !(Nat.beq k.val i.val) && !(Nat.beq k.val j.val)) =
          (fun k : Fin 6 ↦ decide (k ≠ i ∧ k ≠ j)) := by
        funext k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; simp
        · subst hki; simp
        · subst hkj; simp
        · have h1 : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
          have h2 : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
          simp [s56_nat_beq_false.mpr h1, s56_nat_beq_false.mpr h2, hki, hkj]
      rw [hf]
      exact List.map_congr_left fun k _ ↦ hget k
    rw [hrem_eq] at heqL
    have hs_eq := s56_eqListNat_eq _ _ heqL
    have hp_cand : List.Perm
        ((((List.finRange 6).filter (fun k ↦ decide (k ≠ i ∧ k ≠ j))).map α) ++ [D - x, D - y])
        (toList6 γ) :=
      (s56_sortListNat_perm _).symm.trans (hs_eq ▸ s56_sortListNat_perm _)
    exact ⟨γ, hγ, hβ_perm.trans hp_cand⟩

private lemma s56_toList6_perm_comp (f : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) :
    List.Perm (toList6 (f ∘ σ)) (toList6 f) := by
  have hfr : List.Perm ((List.finRange 6).map σ) (List.finRange 6) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange 6).map σ.injective)
      (List.nodup_finRange 6)).mpr fun x ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hm := hfr.map f
  rw [List.map_map] at hm
  exact hm

private lemma s56_exists_perm_of_perm_toList6 {α β : Fin 6 → ℕ}
    (hp : List.Perm (toList6 α) (toList6 β)) : ∃ σ : Equiv.Perm (Fin 6), α ∘ σ = β := by
  have hp' : List.Perm (toList6 (α ∘ Tuple.sort α)) (toList6 (β ∘ Tuple.sort β)) :=
    (s56_toList6_perm_comp _ _).trans (hp.trans (s56_toList6_perm_comp _ _).symm)
  have hpw : ∀ f : Fin 6 → ℕ, Monotone f → List.Pairwise (· ≤ ·) (toList6 f) := fun f hf ↦ by
    simp only [toList6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const,
      and_true]
    exact ⟨⟨hf (by decide : (0 : Fin 6) ≤ 1), hf (by decide : (0 : Fin 6) ≤ 2),
      hf (by decide : (0 : Fin 6) ≤ 3), hf (by decide : (0 : Fin 6) ≤ 4),
      hf (by decide : (0 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (1 : Fin 6) ≤ 2), hf (by decide : (1 : Fin 6) ≤ 3),
      hf (by decide : (1 : Fin 6) ≤ 4), hf (by decide : (1 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (2 : Fin 6) ≤ 3), hf (by decide : (2 : Fin 6) ≤ 4),
      hf (by decide : (2 : Fin 6) ≤ 5)⟩,
      ⟨hf (by decide : (3 : Fin 6) ≤ 4), hf (by decide : (3 : Fin 6) ≤ 5)⟩,
      hf (by decide : (4 : Fin 6) ≤ 5)⟩
  have heq := hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (hpw _ (Tuple.monotone_sort α)) (hpw _ (Tuple.monotone_sort β))
  have hfun : α ∘ Tuple.sort α = β ∘ Tuple.sort β := by
    ext i; have h := congrArg (fun l ↦ l.getD i.val 0) heq
    fin_cases i <;> simpa [toList6] using h
  refine ⟨(Tuple.sort β).symm.trans (Tuple.sort α), ?_⟩
  ext i
  change (α ∘ Tuple.sort α) ((Tuple.sort β).symm i) = β i
  rw [hfun]; simp

private lemma s56_step_perm_left {D : ℕ} {α α' β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    (hp : List.Perm (toList6 α) (toList6 α'))
    (hStep : IsShiodaTwoPairStep D α β v c₁ c₂) :
    IsShiodaTwoPairStep D α' β v c₁ c₂ := by
  rcases hStep with ⟨hc1_1, hc1_D, hc2_1, hc2_D, hα_rng, hv, hcnt⟩
  refine ⟨hc1_1, hc1_D, hc2_1, hc2_D, fun i ↦ ?_, hv, fun x _ ↦ ?_⟩
  · have hmem : α' i ∈ toList6 α := hp.symm.subset (by fin_cases i <;> simp [toList6])
    simp only [toList6, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> exact hα_rng _
  · have hperm1 := s56_list_perm_of_count_eq_union hcnt
    have hperm2 : List.Perm (toList6 α' ++ [c₁, D - c₁, c₂, D - c₂])
        (toList6 β ++ [v 0, v 1, v 2, v 3]) :=
      (List.Perm.append_right [c₁, D - c₁, c₂, D - c₂] hp.symm).trans hperm1
    exact hperm2.count_eq x

private lemma s56_has33_of_perm {D : ℕ} {α β : Fin 6 → ℕ}
    (hp : List.Perm (toList6 α) (toList6 β)) (h : HasShioda33SurfaceJoin D α) :
    HasShioda33SurfaceJoin D β := by
  obtain ⟨σ, hσ⟩ := s56_exists_perm_of_perm_toList6 hp
  have hcl : ClosesToPure33ByTwoPairSteps 0 D α := h
  have hcl' := closesToPure33_perm σ hcl
  rwa [hσ] at hcl'

/-- 1-element closed component wall: when `α` is opposite-pair-free, `3+3`-free, and `targets = []`,
`¬ ClosesToPure33ByTwoPairSteps k D α` for ALL `k : ℕ`! -/
private lemma s56_never_closes_singleton {D : ℕ} (hD : 3 ≤ D) {U : List ℕ}
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < D ∧ Nat.Coprime t D) {α : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 D α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ D)
    (hno33 : ¬ HasShioda33SurfaceJoin D α)
    (hchk : checkClosedComponentBool D U (toList6 α) [] = true) :
    ∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k D α := by
  suffices h : ∀ (k : ℕ) (γ : Fin 6 → ℕ),
      List.Perm (toList6 γ) (toList6 α) → ¬ ClosesToPure33ByTwoPairSteps k D γ from
    fun k ↦ h k α (List.Perm.refl _)
  intro k
  induction k with
  | zero =>
    intro γ hγ h33
    exact hno33 (s56_has33_of_perm hγ h33)
  | succ n ih =>
    intro γ hγ ⟨β, v, c₁, c₂, hStep, hRest⟩
    have hStep' := s56_step_perm_left hγ hStep
    have hres := checkClosedComponentBool_sound hD hU (targets := []) hα hopp hno33 hchk hStep'
    rcases hres with hpermβ | ⟨_, hmem, _⟩
    · exact ih β hpermβ hRest
    · exact absurd hmem (List.not_mem_nil)

/-- 2-element closed component wall (`{α, β₀}`): when both elements are opposite-pair-free, `3+3`-free,
and closed under each other, `¬ ClosesToPure33ByTwoPairSteps k D α` for ALL `k : ℕ`! -/
private lemma s56_never_closes_pair {D : ℕ} (hD : 3 ≤ D) {U : List ℕ}
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < D ∧ Nat.Coprime t D) {α β₀ : Fin 6 → ℕ}
    (hα : IsShiodaHodgeGeneral 2 D α) (hβ₀ : IsShiodaHodgeGeneral 2 D β₀)
    (hoppα : ∀ i j : Fin 6, α i + α j ≠ D) (hoppβ : ∀ i j : Fin 6, β₀ i + β₀ j ≠ D)
    (hno33α : ¬ HasShioda33SurfaceJoin D α) (hno33β : ¬ HasShioda33SurfaceJoin D β₀)
    (hchkα : checkClosedComponentBool D U (toList6 α) [toList6 β₀] = true)
    (hchkβ : checkClosedComponentBool D U (toList6 β₀) [toList6 α] = true) :
    ∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k D α := by
  suffices h : ∀ (k : ℕ) (γ : Fin 6 → ℕ),
      (List.Perm (toList6 γ) (toList6 α) ∨ List.Perm (toList6 γ) (toList6 β₀)) →
      ¬ ClosesToPure33ByTwoPairSteps k D γ from
    fun k ↦ h k α (Or.inl (List.Perm.refl _))
  intro k
  induction k with
  | zero =>
    intro γ hγ h33
    rcases hγ with h1 | h2
    · exact hno33α (s56_has33_of_perm h1 h33)
    · exact hno33β (s56_has33_of_perm h2 h33)
  | succ n ih =>
    intro γ hγ ⟨δ, v, c₁, c₂, hStep, hRest⟩
    rcases hγ with h1 | h2
    · have hStep' := s56_step_perm_left h1 hStep
      have hres := checkClosedComponentBool_sound hD hU (targets := [β₀])
        hα hoppα hno33α hchkα hStep'
      rcases hres with hp | ⟨t, ht, hp⟩
      · exact ih δ (Or.inl hp) hRest
      · simp only [List.mem_singleton] at ht; subst ht
        exact ih δ (Or.inr hp) hRest
    · have hStep' := s56_step_perm_left h2 hStep
      have hres := checkClosedComponentBool_sound hD hU (targets := [α])
        hβ₀ hoppβ hno33β hchkβ hStep'
      rcases hres with hp | ⟨t, ht, hp⟩
      · exact ih δ (Or.inr hp) hRest
      · simp only [List.mem_singleton] at ht; subst ht
        exact ih δ (Or.inl hp) hRest

/-- Helper: fast kernel proof for `¬ HasShioda33SurfaceJoin D α`. -/
private lemma s56_not_has33_of_check {D : ℕ} (hD : 3 ≤ D) {U : List ℕ}
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < D ∧ Nat.Coprime t D) {α : Fin 6 → ℕ}
    (hchk : hasShioda33Bool D (1 :: U) (ofFin6 α) = false) :
    ¬ HasShioda33SurfaceJoin D α := by
  intro ⟨S₁, hcard, hc1_1, hc1_D, hα_rng, hwt⟩
  have htr : ∀ (i j : Fin 6), (0 : Fin 6) < i → i < j →
      check33Triple D (2 * D) (α 0) (α i) (α j) (1 :: U) = false := by
    dsimp only [hasShioda33Bool, ofFin6] at hchk
    simp only [Bool.or_eq_false_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
    intro i j hi0 hij
    have hi0' : 0 < i.val := hi0
    have hij' : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;>
      first | (dsimp only at hi0' hij'; omega) | exact h12 | exact h13 | exact h14 | exact h15 |
        exact h23 | exact h24 | exact h25 | exact h34 | exact h35 | exact h45
  have h10 : ∃ (S : Finset (Fin 6)), S.card = 3 ∧ (0 : Fin 6) ∈ S ∧
      (S = S₁ ∨ S = Finset.univ \ S₁) := by
    by_cases h0 : (0 : Fin 6) ∈ S₁
    · exact ⟨S₁, hcard, h0, Or.inl rfl⟩
    · refine ⟨Finset.univ \ S₁, ?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0⟩, Or.inr rfl⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S₁),
        Finset.card_fin, hcard]
  rcases h10 with ⟨S, hScard, h0S, hS_or⟩
  have hcard2 : (S.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0S, hScard]
  obtain ⟨i0, j0, hij0, her⟩ := Finset.card_eq_two.mp hcard2
  have hex_ij : ∃ i j : Fin 6, (0 : Fin 6) < i ∧ i < j ∧ S = {0, i, j} := by
    have hi0_ne : i0 ≠ 0 := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_self i0 {j0})).1
    have hj0_ne : j0 ≠ 0 := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self j0))).1
    have hSeq : S = {0, i0, j0} := by
      rw [← Finset.insert_erase h0S, her]
    rcases lt_or_gt_of_ne hij0 with hlt | hgt
    · exact ⟨i0, j0, Fin.pos_iff_ne_zero.mpr hi0_ne, hlt, hSeq⟩
    · exact ⟨j0, i0, Fin.pos_iff_ne_zero.mpr hj0_ne, hgt,
        by rw [hSeq, Finset.pair_comm i0 j0]⟩
  rcases hex_ij with ⟨i, j, hi0, hij, hS_eq⟩
  have hsumS : ∀ f : Fin 6 → ℕ, ∑ x ∈ S, f x = f 0 + f i + f j := fun f ↦ by
    rw [hS_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [ne_of_lt hij]
    · simp [ne_of_lt hi0, ne_of_lt (lt_trans hi0 hij)]
  set c₁ := (D - (∑ x ∈ S₁, α x) % D) % D
  have hS_wt : ∃ k : ℕ, 1 ≤ k ∧ k < D ∧ k = (D - (α 0 + α i + α j) % D) % D ∧
      ∀ t ∈ 1 :: U, (t * α 0) % D + (t * α i) % D + (t * α j) % D + (t * k) % D = 2 * D := by
    rcases hS_or with rfl | hcompl
    · refine ⟨c₁, hc1_1, hc1_D, by dsimp only [c₁]; rw [hsumS], fun t ht ↦ ?_⟩
      have ht_ok : t ∈ Finset.Ioo 0 D ∧ Nat.Coprime t D := by
        rcases List.mem_cons.mp ht with rfl | htU
        · exact ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Nat.coprime_one_left D⟩
        · have := hU t htU; exact ⟨Finset.mem_Ioo.mpr ⟨by omega, this.2.1⟩, this.2.2⟩
      have h1 := (hwt t ht_ok.1 ht_ok.2).1
      rw [hsumS (fun x ↦ (t * α x) % D)] at h1; exact h1
    · refine ⟨D - c₁, by omega, by omega, ?_, fun t ht ↦ ?_⟩
      · have h1 := (hwt 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (Nat.coprime_one_left D)).2
        rw [← hcompl, hsumS (fun x ↦ (1 * α x) % D)] at h1
        have hmod_a : ∀ x : Fin 6, (1 * α x) % D = α x := fun x ↦ by
          rw [one_mul, Nat.mod_eq_of_lt]; have := (hα_rng x).2; omega
        have hmod1 : (1 * (D - c₁)) % D = D - c₁ := by
          rw [one_mul, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_a 0, hmod_a i, hmod_a j, hmod1] at h1
        have hmodS : (α 0 + α i + α j) % D = c₁ := by
          have : α 0 + α i + α j = c₁ + 1 * D := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1_D]
        rw [hmodS, Nat.mod_eq_of_lt (by omega)]
      · have ht_ok : t ∈ Finset.Ioo 0 D ∧ Nat.Coprime t D := by
          rcases List.mem_cons.mp ht with rfl | htU
          · exact ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Nat.coprime_one_left D⟩
          · have := hU t htU; exact ⟨Finset.mem_Ioo.mpr ⟨by omega, this.2.1⟩, this.2.2⟩
        have h2 := (hwt t ht_ok.1 ht_ok.2).2
        rw [← hcompl, hsumS (fun x ↦ (t * α x) % D)] at h2; exact h2
  rcases hS_wt with ⟨k, hk1, hkD, hk_eq, hk_wt⟩
  have hfalse := htr i j hi0 hij
  dsimp only [check33Triple] at hfalse
  have hk_eq' : Nat.mod (Nat.sub D (Nat.mod (Nat.add (Nat.add (α 0) (α i)) (α j)) D)) D = k :=
    hk_eq.symm
  rw [hk_eq', s56_nat_beq_false.mpr (by omega : k ≠ 0), Bool.cond_false] at hfalse
  have htrue : (1 :: U).all (fun t ↦
      Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t (α 0)) D) (Nat.mod (Nat.mul t (α i)) D))
        (Nat.add (Nat.mod (Nat.mul t (α j)) D) (Nat.mod (Nat.mul t k) D))) (2 * D)) = true := by
    refine List.all_eq_true.mpr fun t ht ↦ s56_nat_beq_true.mpr ?_
    have h := hk_wt t ht
    change ((t * α 0) % D + (t * α i) % D) + ((t * α j) % D + (t * k) % D) = 2 * D
    omega
  rw [htrue] at hfalse; cases hfalse

private lemma s56_isShiodaHodge_of_check {D : ℕ} {α : Fin 6 → ℕ}
    (h1 : (List.finRange 6).all (fun i ↦ Nat.ble 1 (α i) && Nat.blt (α i) D) = true)
    (h2 : (List.range D).all (fun t ↦ Nat.beq t 0 || !Nat.beq (Nat.gcd t D) 1 ||
      Nat.beq (∑ i : Fin 6, (t * α i) % D) (3 * D)) = true) :
    IsShiodaHodgeGeneral 2 D α := by
  refine ⟨fun i ↦ ?_, fun t ht1 htD hcop ↦ ?_⟩
  · have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hi
    omega
  · have ht := List.all_eq_true.mp h2 t (List.mem_range.mpr htD)
    simp only [Bool.or_eq_true, Bool.not_eq_true', s56_nat_beq_true, s56_nat_beq_false] at ht
    rcases ht with (ht0 | hncop) | hsum
    · omega
    · exact absurd hcop.gcd_eq_one hncop
    · exact hsum

/-- `d = 70 #3*` (`![1, 20, 24, 42, 61, 62]`) `m = 1..6` multi-level proof data (minimal unit
subsets). -/
private def uCheck70 : List ℕ := [3, 9, 11, 13, 17, 19, 23, 27, 29, 31, 33]
private def uCheck140 : List ℕ := [3, 9, 11, 13, 17, 19, 23, 27, 29, 31, 33, 37, 39, 41]
private def uCheck210 : List ℕ := [11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
private def uCheck280 : List ℕ := [23, 27, 29, 31, 33, 43, 47, 51, 53, 57, 59, 61, 67, 69, 71]
private def uCheck350 : List ℕ := [23, 27, 31, 37, 39, 41, 43, 47, 51, 53, 57, 59, 61, 67, 71]
private def uCheck420 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- **`d = 70 #3*` MULTI-LEVEL (`m = 1..6`) TWO-PAIR DEAD-END WALL
(`fermat_d70_thirdStar_multilevel_m1_to_m6_dead_end`)**:
For `α₇₀ := ![1, 20, 24, 42, 61, 62]`, across **ALL** levels **`m ∈ {1, 2, 3, 4, 5, 6}`**
(`D = 70, 140, 210, 280, 350, 420`) and for **ALL `k : ℕ`**:
**`¬ ClosesToPure33ByTwoPairSteps k (70 * m) (fun i ↦ m * α₇₀ i)`**!
- `m ∈ {1, 2, 4, 5}`: single-element closed component (`0` non-trivial two-pair edges!),
- `m ∈ {3, 6}`: 2-element closed component (`{m·α₇₀, (m/3)·![3, 60, 94, 126, 164, 183]}`). -/
theorem fermat_d70_thirdStar_multilevel_m1_to_m6_dead_end :
    ∀ m ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∀ k : ℕ,
      ¬ ClosesToPure33ByTwoPairSteps k (70 * m)
        (fun i : Fin 6 ↦ m * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) := by
  have hsh70 : IsShiodaHodgeGeneral 2 70 ![1, 20, 24, 42, 61, 62] :=
    s56_isShiodaHodge_of_check (by decide +kernel) (by decide +kernel)
  have hsh_mul : ∀ m : ℕ, 1 ≤ m →
      IsShiodaHodgeGeneral 2 (70 * m)
        (fun i : Fin 6 ↦ m * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) := fun m hm ↦ by
    have h := shiodaHodge_divisorPullback (m := 2) (D := 70) (k := m) (by decide) hm hsh70
    rwa [mul_comm] at h
  have hsh210b : IsShiodaHodgeGeneral 2 210 ![3, 60, 94, 126, 164, 183] :=
    s56_isShiodaHodge_of_check (by decide +kernel) (by decide +kernel)
  have hsh420b : IsShiodaHodgeGeneral 2 420 ![6, 120, 188, 252, 328, 366] := by
    have h := shiodaHodge_divisorPullback (m := 2) (D := 210) (k := 2)
      (by decide) (by decide) hsh210b
    have hfun : (fun i : Fin 6 ↦ 2 * (![3, 60, 94, 126, 164, 183] : Fin 6 → ℕ) i) =
        ![6, 120, 188, 252, 328, 366] := by ext i; fin_cases i <;> rfl
    rwa [hfun] at h
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · -- m = 1 (D = 70)
    have hU : ∀ t ∈ uCheck70, 1 ≤ t ∧ t < 70 ∧ Nat.Coprime t 70 := by decide +kernel
    exact s56_never_closes_singleton (by decide) hU (hsh_mul 1 le_rfl) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel)) (by decide +kernel)
  · -- m = 2 (D = 140)
    have hU : ∀ t ∈ uCheck140, 1 ≤ t ∧ t < 140 ∧ Nat.Coprime t 140 := by decide +kernel
    exact s56_never_closes_singleton (by decide) hU (hsh_mul 2 (by omega)) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel)) (by decide +kernel)
  · -- m = 3 (D = 210, 2-element closed component!)
    have hU : ∀ t ∈ uCheck210, 1 ≤ t ∧ t < 210 ∧ Nat.Coprime t 210 := by decide +kernel
    exact s56_never_closes_pair (by decide) hU (hsh_mul 3 (by omega)) hsh210b
      (by decide +kernel) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel))
      (s56_not_has33_of_check (by decide) hU (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · -- m = 4 (D = 280)
    have hU : ∀ t ∈ uCheck280, 1 ≤ t ∧ t < 280 ∧ Nat.Coprime t 280 := by decide +kernel
    exact s56_never_closes_singleton (by decide) hU (hsh_mul 4 (by omega)) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel)) (by decide +kernel)
  · -- m = 5 (D = 350)
    have hU : ∀ t ∈ uCheck350, 1 ≤ t ∧ t < 350 ∧ Nat.Coprime t 350 := by decide +kernel
    exact s56_never_closes_singleton (by decide) hU (hsh_mul 5 (by omega)) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel)) (by decide +kernel)
  · -- m = 6 (D = 420, 2-element closed component!)
    have hU : ∀ t ∈ uCheck420, 1 ≤ t ∧ t < 420 ∧ Nat.Coprime t 420 := by decide +kernel
    exact s56_never_closes_pair (by decide) hU (hsh_mul 6 (by omega)) hsh420b
      (by decide +kernel) (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU (by decide +kernel))
      (s56_not_has33_of_check (by decide) hU (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

/-- **FIRST LEVEL-LIFTING RESCUE SEPARATION (`fermat_d33_openOrbit_isolated_yet_rescued_in_X132`)**:
On `α₃₃ := ![1, 4, 16, 22, 25, 31]`:
1. **Cannot close inside `X₃₃⁴` for ALL `k : ℕ`** (`∀ k, ¬ ClosesToPure33ByTwoPairSteps k 33 α₃₃`),
2. **HOWEVER, closes in a SINGLE STEP inside `X₁₃₂⁴` via `× 4` level-lifting**:
   `ClosesToPure33ByTwoPairSteps 1 132 (fun i ↦ 4 * α₃₃ i)` (`v = ![4, 64, 66, 130]` →
   `β = ![2, 16, 66, 88, 100, 124]`, `S₁ = {0, 3, 4}`, `c₁ = 74`)! -/
theorem fermat_d33_openOrbit_isolated_yet_rescued_in_X132 :
    (∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k 33 ![1, 4, 16, 22, 25, 31]) ∧
    ClosesToPure33ByTwoPairSteps 1 132
      (fun i : Fin 6 ↦ 4 * (![1, 4, 16, 22, 25, 31] : Fin 6 → ℕ) i) := by
  have hU33 : ∀ t ∈ ([2, 4, 5, 7, 8, 10, 13, 14, 16] : List ℕ),
      1 ≤ t ∧ t < 33 ∧ Nat.Coprime t 33 := by decide +kernel
  have hsh33 : IsShiodaHodgeGeneral 2 33 ![1, 4, 16, 22, 25, 31] :=
    s56_isShiodaHodge_of_check (by decide +kernel) (by decide +kernel)
  refine ⟨s56_never_closes_singleton (by decide) hU33 hsh33 (by decide +kernel)
      (s56_not_has33_of_check (by decide) hU33 (by decide +kernel)) (by decide +kernel), ?_⟩
  exact ⟨![2, 16, 66, 88, 100, 124], ![4, 64, 66, 130], 66, 130, by decide +kernel,
    ⟨{0, 3, 4}, by decide +kernel⟩⟩

end MultiLevelDeadEndAndLevelLiftRescue

-- === SECTION 3: 8 New (`17` Total!) `m > 100` Universal (`∀ α`) Fermat 4-Fold Closure ===

section Phase56HighDegreeUniversalCompleteness

private lemma s56_invSound_of_check (d : ℕ) (invFn : ℕ → ℕ)
    (h : (List.range d).all (fun a ↦ Nat.beq (invFn a) 0 ||
      Nat.beq (Nat.mod (Nat.mul (invFn a) a) d) 1) = true) : InvSound d invFn := by
  intro a ha hne
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true, s56_nat_beq_true] at h1
  rcases h1 with h0 | h1
  · exact absurd h0 hne
  · exact h1

private lemma s56_okDivs_of_dvd {a b : ℕ} (h : b ∣ a) :
    ∀ ms : List ℕ, okDivs b ms = true → okDivs a ms = true
  | [], h0 => by cases h0
  | m :: ms, h0 => by
      dsimp only [okDivs] at h0 ⊢
      cases hb : Nat.beq (Nat.mod b m) 0
      · rw [hb] at h0; simp only [Bool.cond_false] at h0
        cases Nat.beq (Nat.mod a m) 0 <;> simp [s56_okDivs_of_dvd h ms h0]
      · have hmb : m ∣ b := Nat.dvd_of_mod_eq_zero (s56_nat_beq_true.mp hb)
        have hma : Nat.mod a m = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans hmb h)
        rw [s56_nat_beq_true.mpr hma]; rfl

private lemma s56_divsSound_of_check (d g : ℕ) (ms : List ℕ)
    (h : (List.range d).all (fun k ↦ Nat.beq k 0 || !Nat.beq (Nat.mod d k) 0 ||
      Nat.blt k g || okDivs k ms) = true) : DivsSound d g ms := by
  intro a ha1 had hg
  set k := Nat.gcd a d
  have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by omega)) had
  have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_left d (by omega)
  have hk_dvd_d : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a d)
  have h1 := List.all_eq_true.mp h k (List.mem_range.mpr hk_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', s56_nat_beq_true,
    s56_nat_beq_false, Nat.blt_eq] at h1
  rcases h1 with ((h0 | hnd) | hlt) | hok
  · omega
  · exact absurd hk_dvd_d hnd
  · omega
  · exact s56_okDivs_of_dvd (Nat.gcd_dvd_left a d) ms hok

private lemma s56_unitsHalfSound_of_check (d : ℕ) (U : List ℕ)
    (h1 : U.all (fun t ↦ Nat.ble 1 t && Nat.blt t d && Nat.beq (Nat.gcd t d) 1) = true)
    (h2 : (List.range (d / 2 + 1)).all (fun t ↦ Nat.blt t 2 || !Nat.beq (Nat.gcd t d) 1 ||
      U.any (fun s ↦ Nat.beq s t)) = true) : UnitsHalfSound d U := by
  refine ⟨fun t ht ↦ ?_, fun t ht2 hth hcop ↦ ?_⟩
  · have h := List.all_eq_true.mp h1 t ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, s56_nat_beq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have h := List.all_eq_true.mp h2 t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s56_nat_beq_false,
      List.any_eq_true, s56_nat_beq_true] at h
    rcases h with (hlt | hnc) | ⟨s, hs, rfl⟩
    · omega
    · exact absurd hcop hnc
    · exact hs

private lemma s56_uallCoprime_of_check (d : ℕ) (Uall : List ℕ)
    (h : Uall.all (fun t ↦ Nat.beq (Nat.gcd t d) 1) = true) :
    ∀ t ∈ Uall, Nat.Coprime t d := fun t ht ↦
  s56_nat_beq_true.mp (List.all_eq_true.mp h t ht)

private lemma s56_dvd_tupleGcd {d p : ℕ} {α : Fin 6 → ℕ}
    (hd : p ∣ d) (hα : ∀ i : Fin 6, p ∣ α i) : p ∣ tupleGcd d α := by
  unfold tupleGcd
  exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd
    (Nat.dvd_gcd hd (hα 0)) (hα 1)) (hα 2)) (hα 3)) (hα 4)) (hα 5)

private lemma s56_mem_validGs_of_primitive {d : ℕ} (hd : 3 ≤ d) {gs ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hchk : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) (hprim : tupleGcd d α = 1)
    (hg1 : 1 ≤ α 0) (hgh : α 0 ≤ d / 2) (hgd : α 0 ∣ d)
    (hgcd : ∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) : α 0 ∈ gs := by
  have h1 := List.all_eq_true.mp hchk (α 0) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', s56_nat_beq_true,
    s56_nat_beq_false, List.any_eq_true] at h1
  rcases h1 with ((h0 | hnd) | ⟨g0, hg0, heq⟩) | ⟨p, hp, hall⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hgd) hnd
  · exact heq ▸ hg0
  · exfalso
    have hp2 := hps p hp
    have hdvd_all : ∀ i : Fin 6, p ∣ α i := fun i ↦ by
      set k := Nat.gcd (α i) d
      have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by have := (hα.1 i).1; omega))
        (by have := (hα.1 i).2; omega)
      have hk_dvd : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right (α i) d)
      have hk_ge : α 0 ≤ k := hgcd i
      have h2 := List.all_eq_true.mp hall k (List.mem_range.mpr hk_lt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s56_nat_beq_false,
        s56_nat_beq_true] at h2
      rcases h2 with (hlt | hnd) | hpmod
      · omega
      · exact absurd hk_dvd hnd
      · exact dvd_trans (Nat.dvd_of_mod_eq_zero hpmod) (Nat.gcd_dvd_left (α i) d)
    have hpd : p ∣ tupleGcd d α := s56_dvd_tupleGcd hp2.2 hdvd_all
    rw [hprim] at hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega

private lemma s56_primitive_universal_closure_of_split {d K : ℕ} (hd : 3 ≤ d)
    {W : List Tuple6} {U Uall gs ps : List ℕ}
    (hU : UnitsHalfSound d U) (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hcover : ∀ (α : Fin 6 → ℕ), Monotone α → IsShiodaHodgeGeneral 2 d α →
      (∀ i j : Fin 6, α i + α j ≠ d) → tupleGcd d α = 1 → α 0 ∈ gs →
      (∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) →
      (α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d) →
      checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp hprim
  obtain ⟨t, σ, ht_cop, hmono, hβ_sh, hβ_opp, hβ_prim, hβ0_1, hβ0_h, hβ0_d, hβ_gcd, hlex1⟩ :=
    exists_canonical_galois_rep hd hα hopp hprim
  set β := (scaleTuple d t α) ∘ σ
  have hmem_g : β 0 ∈ gs :=
    s56_mem_validGs_of_primitive hd hps hgs hβ_sh hβ_prim hβ0_1 hβ0_h hβ0_d hβ_gcd
  have hchk := hcover β hmono hβ_sh hβ_opp hβ_prim hmem_g hβ_gcd hlex1
  obtain ⟨k, hkK, hcl_β⟩ := checkClosedBool_sound hd hU hUall hW hβ_sh hchk
  refine ⟨k, hkK, ?_⟩
  have hcl_sc : ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α) := by
    have h1 := closesToPure33_perm σ.symm hcl_β
    have heq : β ∘ σ.symm = scaleTuple d t α := by ext i; dsimp only [β]; simp
    rwa [heq] at h1
  exact closesToPure33_of_scale (by omega) ht_cop hα.1 hcl_sc

/-- `d = 33 → D = 132` level-lifting rescue wrapper: for every `s ∈ (ℤ/33ℤ)^×`,
`s' := if s % 2 = 1 then s else s + 33` lies directly in `(ℤ/132ℤ)^×` and commutes with `× 4`! -/
private lemma s56_lift33_coprime_and_scale (s : ℕ) (hs : Nat.Coprime s 33) :
    let s' := if s % 2 = 1 then s else s + 33
    Nat.Coprime s' 132 ∧ ∀ x : ℕ, (s' * (4 * x)) % 132 = 4 * ((s * x) % 33) := by
  intro s'
  have hs'_odd : s' % 2 = 1 := by dsimp only [s']; split_ifs <;> omega
  have hcop2 : Nat.Coprime s' 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hcop4 : Nat.Coprime s' 4 := by
    simpa only [show (4 : ℕ) = 2 * 2 from rfl] using hcop2.mul_right hcop2
  have hcop33 : Nat.Coprime s' 33 := by
    dsimp only [s']; split_ifs
    · exact hs
    · exact Nat.coprime_add_self_left.mpr hs
  refine ⟨by simpa only [show (132 : ℕ) = 4 * 33 from rfl] using hcop4.mul_right hcop33, fun x ↦ ?_⟩
  have hmul : 4 * ((s * x) % 33) = (s * (4 * x)) % 132 := by
    rw [← Nat.mul_mod_mul_left 4 (s * x) 33]
    congr 1; ring
  rw [hmul]
  dsimp only [s']; split_ifs
  · rfl
  · have hadd : (s + 33) * (4 * x) = s * (4 * x) + x * 132 := by ring
    rw [hadd, Nat.add_mul_mod_self_right]

private lemma s56_primitive_d33_lifted_132_of_split
    {W : List Tuple6} {U Uall gs ps : List ℕ}
    (hU : UnitsHalfSound 33 U) (hUall : ∀ t ∈ Uall, Nat.Coprime t 33)
    (hW : ∀ w ∈ W, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 132 (fun i ↦ 4 * toFin6 w i))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 33)
    (hgs : (List.range 17).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod 33 g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range 33).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod 33 k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hcover : ∀ (α : Fin 6 → ℕ), Monotone α → IsShiodaHodgeGeneral 2 33 α →
      (∀ i j : Fin 6, α i + α j ≠ 33) → tupleGcd 33 α = 1 → α 0 ∈ gs →
      (∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) 33) →
      (α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % 33 = 1 → α 1 ≤ (s * α j) % 33) →
      checkClosedBool 33 W (1 :: U) Uall (ofFin6 α) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 33 α → (∀ i j : Fin 6, α i + α j ≠ 33) →
      tupleGcd 33 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 132 (fun i ↦ 4 * α i) := by
  intro α hα hopp hprim
  obtain ⟨t, σ, ht_cop, hmono, hβ_sh, hβ_opp, hβ_prim, hβ0_1, hβ0_h, hβ0_d, hβ_gcd, hlex1⟩ :=
    exists_canonical_galois_rep (by decide : 3 ≤ 33) hα hopp hprim
  set β := (scaleTuple 33 t α) ∘ σ
  have hmem_g : β 0 ∈ gs :=
    s56_mem_validGs_of_primitive (by decide) hps hgs hβ_sh hβ_prim hβ0_1 hβ0_h hβ0_d hβ_gcd
  have hchk := hcover β hmono hβ_sh hβ_opp hβ_prim hmem_g hβ_gcd hlex1
  have hcl_β132 : ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 132 (fun i ↦ 4 * β i) := by
    dsimp only [checkClosedBool] at hchk
    rcases (Bool.or_eq_true _ _).mp hchk with h33 | horb
    · have h0 := checkClosedBool_sound (d := 33) (K := 0) (W := []) (by decide) hU hUall
        (fun _ hw ↦ by cases hw) hβ_sh (by simp [checkClosedBool, h33])
      rcases h0 with ⟨k, hk0, hcl33⟩
      have hpull := closesToPure33_divisorPullback (c := 4) (by decide) (by decide) hcl33
      exact ⟨k, by omega, hpull⟩
    · dsimp only [inWitnessOrbitBool] at horb
      rcases List.any_eq_true.mp horb with ⟨s, hsU, hWany⟩
      rcases List.any_eq_true.mp hWany with ⟨w, hwW, heqL⟩
      have hlist_eq := s56_eqListNat_eq _ _ heqL
      have hp1 : List.Perm (toList6 (scaleTuple 33 s β)) (toList6 (toFin6 w)) := by
        have hA : sortTuple6List (scaleTuple6 33 s (ofFin6 β)) =
            sortListNat (toList6 (scaleTuple 33 s β)) := rfl
        have hB : sortTuple6List w = sortListNat (toList6 (toFin6 w)) := by
          rcases w with ⟨w0, w1, w2, w3, w4, w5⟩; rfl
        rw [hA, hB] at hlist_eq
        exact (s56_sortListNat_perm _).symm.trans (hlist_eq ▸ s56_sortListNat_perm _)
      obtain ⟨τ, hτ⟩ := s56_exists_perm_of_perm_toList6 hp1
      obtain ⟨k, hk1, hcl_w⟩ := hW w hwW
      obtain ⟨hs'_cop, hs'_sc⟩ := s56_lift33_coprime_and_scale s (hUall s hsU)
      set s' := if s % 2 = 1 then s else s + 33
      have hcl_sc : ClosesToPure33ByTwoPairSteps k 132
          (scaleTuple 132 s' (fun i ↦ 4 * β i)) := by
        have h1 := closesToPure33_perm τ.symm hcl_w
        have heq : (fun i ↦ 4 * toFin6 w i) ∘ τ.symm = scaleTuple 132 s' (fun i ↦ 4 * β i) := by
          ext i
          have hτi := congrFun hτ (τ.symm i)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hτi ⊢
          rw [← hτi]
          exact (hs'_sc (β i)).symm
        rwa [heq] at h1
      have hβ4_rng : ∀ i : Fin 6, 1 ≤ 4 * β i ∧ 4 * β i ≤ 132 - 1 := fun i ↦ by
        have := hβ_sh.1 i; omega
      exact ⟨k, hk1, closesToPure33_of_scale (by decide) hs'_cop hβ4_rng hcl_sc⟩
  rcases hcl_β132 with ⟨k, hk1, hcl_β⟩
  obtain ⟨ht'_cop, ht'_sc⟩ := s56_lift33_coprime_and_scale t ht_cop
  set t' := if t % 2 = 1 then t else t + 33
  have hcl_sc : ClosesToPure33ByTwoPairSteps k 132 (scaleTuple 132 t' (fun i ↦ 4 * α i)) := by
    have h1 := closesToPure33_perm σ.symm hcl_β
    have heq : (fun i ↦ 4 * β i) ∘ σ.symm = scaleTuple 132 t' (fun i ↦ 4 * α i) := by
      ext i
      simp only [Function.comp_apply, β, Equiv.apply_symm_apply, scaleTuple]
      exact (ht'_sc (α i)).symm
    rwa [heq] at h1
  have hα4_rng : ∀ i : Fin 6, 1 ≤ 4 * α i ∧ 4 * α i ≤ 132 - 1 := fun i ↦ by
    have := hα.1 i; omega
  exact ⟨k, hk1, closesToPure33_of_scale (by decide) ht'_cop hα4_rng hcl_sc⟩

private lemma s56_genRange_all_closed_hit {d g t1 t2 t3 t4 mode lo1 hi1 : ℕ}
    {useInv useDivs : Bool} {invFn : ℕ → ℕ} {ms ps U Urest Uall : List ℕ} {W : List Tuple6}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hinv : useInv = true → g = 1 ∧ InvSound d invFn)
    (hdivs : useDivs = true → DivsSound d g ms)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hall : (genRange d g t1 t2 t3 t4 mode lo1 hi1 useInv useDivs invFn ms ps U Urest).all
      (checkClosedBool d W (1 :: U) Uall) = true)
    {α : Fin 6 → ℕ} (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ d) (hprim : tupleGcd d α = 1)
    (hg0 : α 0 = g) (hgcd : ∀ i : Fin 6, g ≤ Nat.gcd (α i) d)
    (hlex1 : α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d)
    (ha1_lo : lo1 ≤ α 1) (ha1_hi : α 1 ≤ hi1) :
    checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true :=
  List.all_eq_true.mp hall (ofFin6 α)
    (mem_genRange_of_canonical hd ht1 ht2 ht3 ht4 hmode hinv hdivs hps hU hUrest
      hmono hα hopp hprim hg0 hgcd hlex1 ha1_lo ha1_hi)

private lemma s56_canonical_a1_bounds {d g : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α) (hg0 : α 0 = g) :
    g ≤ α 1 ∧ α 1 ≤ (3 * d - g) / 5 := by
  have hsum := isShiodaHodgeGeneral_sum_eq (by omega) hα
  simp only [Fin.sum_univ_six] at hsum
  have h01 : α 0 ≤ α 1 := hmono (by decide); have h12 : α 1 ≤ α 2 := hmono (by decide)
  have h13 : α 1 ≤ α 3 := hmono (by decide); have h14 : α 1 ≤ α 4 := hmono (by decide)
  have h15 : α 1 ≤ α 5 := hmono (by decide)
  omega

private lemma s56_primitive_universal_of_fastAll {d K t1 t2 t3 t4 mode : ℕ}
    {W : List Tuple6} {U Urest Uall gs ps : List ℕ}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hU : UnitsHalfSound d U) (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hall : gs.all (fun g ↦
      (genRange d g t1 t2 t3 t4 mode g ((3 * d - g) / 5) false false (fun _ ↦ 0) [] ps U Urest).all
        (checkClosedBool d W (1 :: U) Uall)) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  refine s56_primitive_universal_closure_of_split hd hU hUall hW hps hgs ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  have hb := s56_canonical_a1_bounds hd hmono hα rfl
  have hg_ok := List.all_eq_true.mp hall (α 0) hmem_g
  exact s56_genRange_all_closed_hit hd ht1 ht2 ht3 ht4 hmode
    (fun h ↦ by cases h) (fun h ↦ by cases h) hps hU.1 hUrest hg_ok
    hmono hα hopp hprim rfl hgcd hlex1 hb.1 hb.2

private lemma s56_full_universal_of_all_divisors {d K : ℕ} (hd : 3 ≤ d)
    (hdivs : ∀ m : ℕ, 3 ≤ m → m ∣ d →
      ∀ α' : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 m α' → (∀ i j : Fin 6, α' i + α' j ≠ m) →
        tupleGcd m α' = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k m α') :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp
  obtain ⟨hc1, hm3, hd_eq, hα_eq, hsh', hopp', hprim'⟩ := primitivize_shiodaHodge hd hα hopp
  set c := tupleGcd d α
  set m := d / c
  have hmd : m ∣ d := ⟨c, by rw [mul_comm]; exact hd_eq⟩
  obtain ⟨k, hkK, hcl'⟩ := hdivs m hm3 hmd (fun i ↦ α i / c) hsh' hopp' hprim'
  refine ⟨k, hkK, ?_⟩
  have hpull := closesToPure33_divisorPullback hc1 (by omega : 2 ≤ m) hcl'
  have hfun : (fun i ↦ c * (α i / c)) = α := by ext i; exact (hα_eq i).symm
  rwa [← hd_eq, hfun] at hpull

private lemma s56_full_universal_of_all_divisors_lifted {d K : ℕ} (hd : 3 ≤ d)
    (hdivs : ∀ m : ℕ, 3 ≤ m → m ∣ d →
      ∀ α' : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 m α' → (∀ i j : Fin 6, α' i + α' j ≠ m) →
        tupleGcd m α' = 1 →
        ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (fun i ↦ (d / m) * α' i)) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp
  obtain ⟨hc1, hm3, hd_eq, hα_eq, hsh', hopp', hprim'⟩ := primitivize_shiodaHodge hd hα hopp
  set c := tupleGcd d α
  set m := d / c
  have hmd : m ∣ d := ⟨c, by rw [mul_comm]; exact hd_eq⟩
  have hdm : d / m = c := by rw [hd_eq, Nat.mul_div_cancel c (by omega)]
  obtain ⟨k, hkK, hcl'⟩ := hdivs m hm3 hmd (fun i ↦ α i / c) hsh' hopp' hprim'
  have hfun : (fun i ↦ (d / m) * (α i / c)) = α := by ext i; rw [hdm]; exact (hα_eq i).symm
  rw [hfun] at hcl'
  exact ⟨k, hkK, hcl'⟩

private lemma s56_mem_divisors_of_check (d : ℕ) (ms : List ℕ)
    (h : (List.range (d + 1)).all (fun m ↦ Nat.blt m 3 || !Nat.beq (Nat.mod d m) 0 ||
      ms.any (fun k ↦ Nat.beq m k)) = true)
    {m : ℕ} (hm3 : 3 ≤ m) (hmd : m ∣ d) (hd : 1 ≤ d) : m ∈ ms := by
  have hle : m ≤ d := Nat.le_of_dvd (by omega) hmd
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s56_nat_beq_false,
    List.any_eq_true, s56_nat_beq_true] at h1
  rcases h1 with (hlt | hnd) | ⟨k, hk, rfl⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hmd) hnd
  · exact hk

private lemma s56_close_one_hop {d : ℕ} {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β v c₁ c₂)
    (h33 : IsShioda33SurfaceJoinSubset d β S₁) :
    ClosesToPure33ByTwoPairSteps 1 d α :=
  ⟨β, v, c₁, c₂, h1, ⟨S₁, h33⟩⟩

private lemma s56_close_two_hop {d : ℕ} {α β₁ β₂ : Fin 6 → ℕ} {v₁ v₂ : Fin 4 → ℕ}
    {c₁ c₂ c₃ c₄ : ℕ} {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β₁ v₁ c₁ c₂)
    (h2 : IsShiodaTwoPairStep d β₁ β₂ v₂ c₃ c₄)
    (h33 : IsShioda33SurfaceJoinSubset d β₂ S₁) :
    ClosesToPure33ByTwoPairSteps 2 d α :=
  ⟨β₁, v₁, c₁, c₂, h1, ⟨β₂, v₂, c₃, c₄, h2, ⟨S₁, h33⟩⟩⟩

-- --- Divisor d = 3 (K = 0, witness = 0) ---
private lemma prim_closed_d3 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 3 α →
      (∀ i j : Fin 6, α i + α j ≠ 3) → tupleGcd 3 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 3 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2]
  let gs : List ℕ := [1]
  let ps : List ℕ := [3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 3 U :=
    s56_unitsHalfSound_of_check 3 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 3 ∧ Nat.Coprime t 3 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 3 :=
    s56_uallCoprime_of_check 3 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 3 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 3 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 1) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 2) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 4 (K = 0, witness = 0) ---
private lemma prim_closed_d4 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 4 α →
      (∀ i j : Fin 6, α i + α j ≠ 4) → tupleGcd 4 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 4 U :=
    s56_unitsHalfSound_of_check 4 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 4 ∧ Nat.Coprime t 4 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 4 :=
    s56_uallCoprime_of_check 4 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 4 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 1) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 6 (K = 0, witness = 0) ---
private lemma prim_closed_d6 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 6 α →
      (∀ i j : Fin 6, α i + α j ≠ 6) → tupleGcd 6 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 6 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 5]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 6 U :=
    s56_unitsHalfSound_of_check 6 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 6 ∧ Nat.Coprime t 6 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 6 :=
    s56_uallCoprime_of_check 6 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 6 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 6 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 1) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 7 (K = 0, witness = 0) ---
private lemma prim_closed_d7 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 7 α →
      (∀ i j : Fin 6, α i + α j ≠ 7) → tupleGcd 7 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 7 α := by
  let U : List ℕ := [2, 3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6]
  let gs : List ℕ := [1]
  let ps : List ℕ := [7]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 7 U :=
    s56_unitsHalfSound_of_check 7 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 7 ∧ Nat.Coprime t 7 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 7 :=
    s56_uallCoprime_of_check 7 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 7 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 7 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 1) (t4 := 1) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 8 (K = 0, witness = 0) ---
private lemma prim_closed_d8 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 8 α →
      (∀ i j : Fin 6, α i + α j ≠ 8) → tupleGcd 8 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 α := by
  let U : List ℕ := [3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 8 U :=
    s56_unitsHalfSound_of_check 8 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 8 ∧ Nat.Coprime t 8 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 8 :=
    s56_uallCoprime_of_check 8 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 8 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 3) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 11 (K = 0, witness = 0) ---
private lemma prim_closed_d11 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 11 α →
      (∀ i j : Fin 6, α i + α j ≠ 11) → tupleGcd 11 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 11 α := by
  let U : List ℕ := [2, 3, 4, 5]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let gs : List ℕ := [1]
  let ps : List ℕ := [11]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 11 U :=
    s56_unitsHalfSound_of_check 11 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 11 ∧ Nat.Coprime t 11 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 11 :=
    s56_uallCoprime_of_check 11 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 11 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 11 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 4) (t4 := 5) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 12 (K = 0, witness = 0) ---
private lemma prim_closed_d12 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 12 α →
      (∀ i j : Fin 6, α i + α j ≠ 12) → tupleGcd 12 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 12 α := by
  let U : List ℕ := [5]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 5, 7, 11]
  let gs : List ℕ := [1, 2, 3]
  let ps : List ℕ := [2, 3]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 12 U :=
    s56_unitsHalfSound_of_check 12 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 12 ∧ Nat.Coprime t 12 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 12 :=
    s56_uallCoprime_of_check 12 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 12 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 12 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 5) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 17 (K = 0, witness = 0) ---
private lemma prim_closed_d17 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 17 α →
      (∀ i j : Fin 6, α i + α j ≠ 17) → tupleGcd 17 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 17 α := by
  let U : List ℕ := [2, 3, 4, 5, 6, 7, 8]
  let Urest : List ℕ := [6, 7, 8]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let gs : List ℕ := [1]
  let ps : List ℕ := [17]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 17 U :=
    s56_unitsHalfSound_of_check 17 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 17 ∧ Nat.Coprime t 17 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 17 :=
    s56_uallCoprime_of_check 17 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 17 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 17 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 4) (t4 := 5) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 19 (K = 0, witness = 0) ---
private lemma prim_closed_d19 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 19 α →
      (∀ i j : Fin 6, α i + α j ≠ 19) → tupleGcd 19 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 19 α := by
  let U : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9]
  let Urest : List ℕ := [6, 7, 8, 9]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  let gs : List ℕ := [1]
  let ps : List ℕ := [19]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 19 U :=
    s56_unitsHalfSound_of_check 19 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 19 ∧ Nat.Coprime t 19 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 19 :=
    s56_uallCoprime_of_check 19 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 19 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 19 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 4) (t4 := 5) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 22 (K = 0, witness = 0) ---
private lemma prim_closed_d22 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 22 α →
      (∀ i j : Fin 6, α i + α j ≠ 22) → tupleGcd 22 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 22 α := by
  let U : List ℕ := [3, 5, 7, 9]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7, 9, 13, 15, 17, 19, 21]
  let gs : List ℕ := [1, 2]
  let ps : List ℕ := [2, 11]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 22 U :=
    s56_unitsHalfSound_of_check 22 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 22 ∧ Nat.Coprime t 22 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 22 :=
    s56_uallCoprime_of_check 22 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 22 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 22 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s56_primitive_universal_of_fastAll (t1 := 3) (t2 := 5)
    (t3 := 7) (t4 := 9) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

-- --- Divisor d = 33 (K = 1, witness = 1) ---
private def inv33 (x : Nat) : Nat :=
  (bif Nat.ble x 16 then
    (bif Nat.ble x 8 then
      (bif Nat.ble x 4 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 17)
        else
          (bif Nat.ble x 3 then 0 else 25))
      else
        (bif Nat.ble x 6 then
          (bif Nat.ble x 5 then 20 else 0)
        else
          (bif Nat.ble x 7 then 19 else 29)))
    else
      (bif Nat.ble x 12 then
        (bif Nat.ble x 10 then
          (bif Nat.ble x 9 then 0 else 10)
        else
          (bif Nat.ble x 11 then 0 else 0))
      else
        (bif Nat.ble x 14 then
          (bif Nat.ble x 13 then 28 else 26)
        else
          (bif Nat.ble x 15 then 0 else 31))))
  else
    (bif Nat.ble x 24 then
      (bif Nat.ble x 20 then
        (bif Nat.ble x 18 then
          (bif Nat.ble x 17 then 2 else 0)
        else
          (bif Nat.ble x 19 then 7 else 5))
      else
        (bif Nat.ble x 22 then
          (bif Nat.ble x 21 then 0 else 0)
        else
          (bif Nat.ble x 23 then 23 else 0)))
    else
      (bif Nat.ble x 28 then
        (bif Nat.ble x 26 then
          (bif Nat.ble x 25 then 4 else 14)
        else
          (bif Nat.ble x 27 then 0 else 13))
      else
        (bif Nat.ble x 30 then
          (bif Nat.ble x 29 then 8 else 0)
        else
          (bif Nat.ble x 31 then 16 else 32)))))

private lemma inv33_sound : InvSound 33 inv33 :=
  s56_invSound_of_check 33 inv33 (by decide +kernel)

private def uHalf33 : List ℕ := [2, 4, 5, 7, 8, 10, 13, 14, 16]
private def uRest33 : List ℕ := [8, 10, 13, 14, 16]
private def uAll33 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29,
    31, 32]
private def ps33 : List ℕ := [3, 11]
private def gs33 : List ℕ := [1, 3]
private def wList33 : List Tuple6 := [
    (1, 4, 16, 22, 25, 31)]

private lemma chk_d33_g1_p0 :
    (genRange 33 1 2 4 5 7 0 1 19 true false
      inv33 [] [] uHalf33 uRest33).all
      (checkClosedBool 33 wList33 (1 :: uHalf33) uAll33) = true := by
  decide +kernel

private lemma chk_d33_g3_p0 :
    (genRange 33 3 2 4 5 7 0 3 19 false true
      (fun _ ↦ 0) [3, 11] ps33 uHalf33 uRest33).all
      (checkClosedBool 33 wList33 (1 :: uHalf33) uAll33) = true := by
  decide +kernel

private lemma prim_lifted_d33_in_X132 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 33 α →
      (∀ i j : Fin 6, α i + α j ≠ 33) → tupleGcd 33 α = 1 →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 132 (fun i ↦ 4 * α i) := by
  have hU : UnitsHalfSound 33 uHalf33 :=
    s56_unitsHalfSound_of_check 33 uHalf33 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest33, 1 ≤ t ∧ t < 33 ∧ Nat.Coprime t 33 := by decide +kernel
  have hUall : ∀ t ∈ uAll33, Nat.Coprime t 33 :=
    s56_uallCoprime_of_check 33 uAll33 (by decide +kernel)
  have hps : ∀ p ∈ ps33, 2 ≤ p ∧ p ∣ 33 := by decide +kernel
  have hW : ∀ w ∈ wList33, ∃ k ≤ 1,
      ClosesToPure33ByTwoPairSteps k 132 (fun i ↦ 4 * toFin6 w i) := by
    intro w hw
    simp only [wList33, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, s56_close_one_hop (d := 132)
      (β := ![2, 16, 66, 88, 100, 124]) (v := ![4, 64, 66, 130])
      (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 4})
      (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_d33_lifted_132_of_split (W := wList33) (U := uHalf33)
    (Uall := uAll33) (gs := gs33) (ps := ps33) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs33, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 33 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv33_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d33_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 33 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 33 3 [3, 11] :=
      s56_divsSound_of_check 33 3 [3, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d33_g3_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 34 (K = 0, witness = 0) ---
private def inv34 (x : Nat) : Nat :=
  (bif Nat.ble x 16 then
    (bif Nat.ble x 8 then
      (bif Nat.ble x 4 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
        else
          (bif Nat.ble x 3 then 23 else 0))
      else
        (bif Nat.ble x 6 then
          (bif Nat.ble x 5 then 7 else 0)
        else
          (bif Nat.ble x 7 then 5 else 0)))
    else
      (bif Nat.ble x 12 then
        (bif Nat.ble x 10 then
          (bif Nat.ble x 9 then 19 else 0)
        else
          (bif Nat.ble x 11 then 31 else 0))
      else
        (bif Nat.ble x 14 then
          (bif Nat.ble x 13 then 21 else 0)
        else
          (bif Nat.ble x 15 then 25 else 0))))
  else
    (bif Nat.ble x 25 then
      (bif Nat.ble x 21 then
        (bif Nat.ble x 19 then
          (bif Nat.ble x 18 then (bif Nat.ble x 17 then 0 else 0) else 9)
        else
          (bif Nat.ble x 20 then 0 else 13))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 22 then 0 else 3)
        else
          (bif Nat.ble x 24 then 0 else 15)))
    else
      (bif Nat.ble x 29 then
        (bif Nat.ble x 27 then
          (bif Nat.ble x 26 then 0 else 29)
        else
          (bif Nat.ble x 28 then 0 else 27))
      else
        (bif Nat.ble x 31 then
          (bif Nat.ble x 30 then 0 else 11)
        else
          (bif Nat.ble x 32 then 0 else 33)))))

private lemma inv34_sound : InvSound 34 inv34 :=
  s56_invSound_of_check 34 inv34 (by decide +kernel)

private def uHalf34 : List ℕ := [3, 5, 7, 9, 11, 13, 15]
private def uRest34 : List ℕ := [11, 13, 15]
private def uAll34 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33]
private def ps34 : List ℕ := [2, 17]
private def gs34 : List ℕ := [1, 2]
private def wList34 : List Tuple6 := []

private lemma chk_d34_g1_p0 :
    (genRange 34 1 3 5 7 9 0 1 20 true false
      inv34 [] [] uHalf34 uRest34).all
      (checkClosedBool 34 wList34 (1 :: uHalf34) uAll34) = true := by
  decide +kernel

private lemma chk_d34_g2_p0 :
    (genRange 34 2 3 5 7 9 0 2 20 false true
      (fun _ ↦ 0) [2, 17] ps34 uHalf34 uRest34).all
      (checkClosedBool 34 wList34 (1 :: uHalf34) uAll34) = true := by
  decide +kernel

private lemma prim_closed_d34 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 34 α →
      (∀ i j : Fin 6, α i + α j ≠ 34) → tupleGcd 34 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 34 α := by
  have hU : UnitsHalfSound 34 uHalf34 :=
    s56_unitsHalfSound_of_check 34 uHalf34 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest34, 1 ≤ t ∧ t < 34 ∧ Nat.Coprime t 34 := by decide +kernel
  have hUall : ∀ t ∈ uAll34, Nat.Coprime t 34 :=
    s56_uallCoprime_of_check 34 uAll34 (by decide +kernel)
  have hps : ∀ p ∈ ps34, 2 ≤ p ∧ p ∣ 34 := by decide +kernel
  have hW : ∀ w ∈ wList34, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 34 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList34, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList34) (U := uHalf34)
    (Uall := uAll34) (gs := gs34) (ps := ps34) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs34, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 34 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv34_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d34_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 34 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 34 2 [2, 17] :=
      s56_divsSound_of_check 34 2 [2, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d34_g2_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 37 (K = 0, witness = 0) ---
private def inv37 (x : Nat) : Nat :=
  (bif Nat.ble x 18 then
    (bif Nat.ble x 9 then
      (bif Nat.ble x 4 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 19)
        else
          (bif Nat.ble x 3 then 25 else 28))
      else
        (bif Nat.ble x 7 then
          (bif Nat.ble x 6 then (bif Nat.ble x 5 then 15 else 31) else 16)
        else
          (bif Nat.ble x 8 then 14 else 33)))
    else
      (bif Nat.ble x 14 then
        (bif Nat.ble x 12 then
          (bif Nat.ble x 11 then (bif Nat.ble x 10 then 26 else 27) else 34)
        else
          (bif Nat.ble x 13 then 20 else 8))
      else
        (bif Nat.ble x 16 then
          (bif Nat.ble x 15 then 5 else 7)
        else
          (bif Nat.ble x 17 then 24 else 35))))
  else
    (bif Nat.ble x 27 then
      (bif Nat.ble x 23 then
        (bif Nat.ble x 21 then
          (bif Nat.ble x 20 then (bif Nat.ble x 19 then 2 else 13) else 30)
        else
          (bif Nat.ble x 22 then 32 else 29))
      else
        (bif Nat.ble x 25 then
          (bif Nat.ble x 24 then 17 else 3)
        else
          (bif Nat.ble x 26 then 10 else 11)))
    else
      (bif Nat.ble x 32 then
        (bif Nat.ble x 30 then
          (bif Nat.ble x 29 then (bif Nat.ble x 28 then 4 else 23) else 21)
        else
          (bif Nat.ble x 31 then 6 else 22))
      else
        (bif Nat.ble x 34 then
          (bif Nat.ble x 33 then 9 else 12)
        else
          (bif Nat.ble x 35 then 18 else 36)))))

private lemma inv37_sound : InvSound 37 inv37 :=
  s56_invSound_of_check 37 inv37 (by decide +kernel)

private def uHalf37 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
private def uRest37 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
private def uAll37 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
private def ps37 : List ℕ := [37]
private def gs37 : List ℕ := [1]
private def wList37 : List Tuple6 := []

private lemma chk_d37_g1_p0 :
    (genRange 37 1 2 3 4 5 0 1 22 true false
      inv37 [] [] uHalf37 uRest37).all
      (checkClosedBool 37 wList37 (1 :: uHalf37) uAll37) = true := by
  decide +kernel

private lemma prim_closed_d37 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 37 α →
      (∀ i j : Fin 6, α i + α j ≠ 37) → tupleGcd 37 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 37 α := by
  have hU : UnitsHalfSound 37 uHalf37 :=
    s56_unitsHalfSound_of_check 37 uHalf37 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest37, 1 ≤ t ∧ t < 37 ∧ Nat.Coprime t 37 := by decide +kernel
  have hUall : ∀ t ∈ uAll37, Nat.Coprime t 37 :=
    s56_uallCoprime_of_check 37 uAll37 (by decide +kernel)
  have hps : ∀ p ∈ ps37, 2 ≤ p ∧ p ∣ 37 := by decide +kernel
  have hW : ∀ w ∈ wList37, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 37 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList37, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList37) (U := uHalf37)
    (Uall := uAll37) (gs := gs37) (ps := ps37) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs37, List.mem_singleton] at hmem_g
  have hb := s56_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 37 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s56_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv37_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d37_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 41 (K = 0, witness = 0) ---
private def inv41 (x : Nat) : Nat :=
  (bif Nat.ble x 20 then
    (bif Nat.ble x 10 then
      (bif Nat.ble x 5 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 21)
        else
          (bif Nat.ble x 4 then (bif Nat.ble x 3 then 14 else 31) else 33))
      else
        (bif Nat.ble x 8 then
          (bif Nat.ble x 7 then (bif Nat.ble x 6 then 7 else 6) else 36)
        else
          (bif Nat.ble x 9 then 32 else 37)))
    else
      (bif Nat.ble x 15 then
        (bif Nat.ble x 13 then
          (bif Nat.ble x 12 then (bif Nat.ble x 11 then 15 else 24) else 19)
        else
          (bif Nat.ble x 14 then 3 else 11))
      else
        (bif Nat.ble x 18 then
          (bif Nat.ble x 17 then (bif Nat.ble x 16 then 18 else 29) else 16)
        else
          (bif Nat.ble x 19 then 13 else 39))))
  else
    (bif Nat.ble x 30 then
      (bif Nat.ble x 25 then
        (bif Nat.ble x 23 then
          (bif Nat.ble x 22 then (bif Nat.ble x 21 then 2 else 28) else 25)
        else
          (bif Nat.ble x 24 then 12 else 23))
      else
        (bif Nat.ble x 28 then
          (bif Nat.ble x 27 then (bif Nat.ble x 26 then 30 else 38) else 22)
        else
          (bif Nat.ble x 29 then 17 else 26)))
    else
      (bif Nat.ble x 35 then
        (bif Nat.ble x 33 then
          (bif Nat.ble x 32 then (bif Nat.ble x 31 then 4 else 9) else 5)
        else
          (bif Nat.ble x 34 then 35 else 34))
      else
        (bif Nat.ble x 38 then
          (bif Nat.ble x 37 then (bif Nat.ble x 36 then 8 else 10) else 27)
        else
          (bif Nat.ble x 39 then 20 else 40)))))

private lemma inv41_sound : InvSound 41 inv41 :=
  s56_invSound_of_check 41 inv41 (by decide +kernel)

private def uHalf41 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20]
private def uRest41 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
private def uAll41 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
private def ps41 : List ℕ := [41]
private def gs41 : List ℕ := [1]
private def wList41 : List Tuple6 := []

private lemma chk_d41_g1_p0 :
    (genRange 41 1 2 3 4 5 0 1 24 true false
      inv41 [] [] uHalf41 uRest41).all
      (checkClosedBool 41 wList41 (1 :: uHalf41) uAll41) = true := by
  decide +kernel

private lemma prim_closed_d41 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 41 α →
      (∀ i j : Fin 6, α i + α j ≠ 41) → tupleGcd 41 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 41 α := by
  have hU : UnitsHalfSound 41 uHalf41 :=
    s56_unitsHalfSound_of_check 41 uHalf41 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest41, 1 ≤ t ∧ t < 41 ∧ Nat.Coprime t 41 := by decide +kernel
  have hUall : ∀ t ∈ uAll41, Nat.Coprime t 41 :=
    s56_uallCoprime_of_check 41 uAll41 (by decide +kernel)
  have hps : ∀ p ∈ ps41, 2 ≤ p ∧ p ∣ 41 := by decide +kernel
  have hW : ∀ w ∈ wList41, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 41 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList41, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList41) (U := uHalf41)
    (Uall := uAll41) (gs := gs41) (ps := ps41) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs41, List.mem_singleton] at hmem_g
  have hb := s56_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 41 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s56_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv41_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d41_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 43 (K = 0, witness = 0) ---
private def inv43 (x : Nat) : Nat :=
  (bif Nat.ble x 21 then
    (bif Nat.ble x 10 then
      (bif Nat.ble x 5 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 22)
        else
          (bif Nat.ble x 4 then (bif Nat.ble x 3 then 29 else 11) else 26))
      else
        (bif Nat.ble x 8 then
          (bif Nat.ble x 7 then (bif Nat.ble x 6 then 36 else 37) else 27)
        else
          (bif Nat.ble x 9 then 24 else 13)))
    else
      (bif Nat.ble x 16 then
        (bif Nat.ble x 13 then
          (bif Nat.ble x 12 then (bif Nat.ble x 11 then 4 else 18) else 10)
        else
          (bif Nat.ble x 15 then (bif Nat.ble x 14 then 40 else 23) else 35))
      else
        (bif Nat.ble x 19 then
          (bif Nat.ble x 18 then (bif Nat.ble x 17 then 38 else 12) else 34)
        else
          (bif Nat.ble x 20 then 28 else 41))))
  else
    (bif Nat.ble x 32 then
      (bif Nat.ble x 27 then
        (bif Nat.ble x 24 then
          (bif Nat.ble x 23 then (bif Nat.ble x 22 then 2 else 15) else 9)
        else
          (bif Nat.ble x 26 then (bif Nat.ble x 25 then 31 else 5) else 8))
      else
        (bif Nat.ble x 30 then
          (bif Nat.ble x 29 then (bif Nat.ble x 28 then 20 else 3) else 33)
        else
          (bif Nat.ble x 31 then 25 else 39)))
    else
      (bif Nat.ble x 37 then
        (bif Nat.ble x 35 then
          (bif Nat.ble x 34 then (bif Nat.ble x 33 then 30 else 19) else 16)
        else
          (bif Nat.ble x 36 then 6 else 7))
      else
        (bif Nat.ble x 40 then
          (bif Nat.ble x 39 then (bif Nat.ble x 38 then 17 else 32) else 14)
        else
          (bif Nat.ble x 41 then 21 else 42)))))

private lemma inv43_sound : InvSound 43 inv43 :=
  s56_invSound_of_check 43 inv43 (by decide +kernel)

private def uHalf43 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21]
private def uRest43 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
private def uAll43 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42]
private def ps43 : List ℕ := [43]
private def gs43 : List ℕ := [1]
private def wList43 : List Tuple6 := []

private lemma chk_d43_g1_p0 :
    (genRange 43 1 2 3 4 5 0 1 25 true false
      inv43 [] [] uHalf43 uRest43).all
      (checkClosedBool 43 wList43 (1 :: uHalf43) uAll43) = true := by
  decide +kernel

private lemma prim_closed_d43 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 43 α →
      (∀ i j : Fin 6, α i + α j ≠ 43) → tupleGcd 43 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 43 α := by
  have hU : UnitsHalfSound 43 uHalf43 :=
    s56_unitsHalfSound_of_check 43 uHalf43 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest43, 1 ≤ t ∧ t < 43 ∧ Nat.Coprime t 43 := by decide +kernel
  have hUall : ∀ t ∈ uAll43, Nat.Coprime t 43 :=
    s56_uallCoprime_of_check 43 uAll43 (by decide +kernel)
  have hps : ∀ p ∈ ps43, 2 ≤ p ∧ p ∣ 43 := by decide +kernel
  have hW : ∀ w ∈ wList43, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 43 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList43, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList43) (U := uHalf43)
    (Uall := uAll43) (gs := gs43) (ps := ps43) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs43, List.mem_singleton] at hmem_g
  have hb := s56_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 43 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s56_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv43_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d43_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 44 (K = 1, witness = 1) ---
private def inv44 (x : Nat) : Nat :=
  (bif Nat.ble x 21 then
    (bif Nat.ble x 10 then
      (bif Nat.ble x 5 then
        (bif Nat.ble x 2 then
          (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
        else
          (bif Nat.ble x 4 then (bif Nat.ble x 3 then 15 else 0) else 9))
      else
        (bif Nat.ble x 8 then
          (bif Nat.ble x 7 then (bif Nat.ble x 6 then 0 else 19) else 0)
        else
          (bif Nat.ble x 9 then 5 else 0)))
    else
      (bif Nat.ble x 16 then
        (bif Nat.ble x 13 then
          (bif Nat.ble x 12 then (bif Nat.ble x 11 then 0 else 0) else 17)
        else
          (bif Nat.ble x 15 then (bif Nat.ble x 14 then 0 else 3) else 0))
      else
        (bif Nat.ble x 19 then
          (bif Nat.ble x 18 then (bif Nat.ble x 17 then 13 else 0) else 7)
        else
          (bif Nat.ble x 20 then 0 else 21))))
  else
    (bif Nat.ble x 32 then
      (bif Nat.ble x 27 then
        (bif Nat.ble x 24 then
          (bif Nat.ble x 23 then (bif Nat.ble x 22 then 0 else 23) else 0)
        else
          (bif Nat.ble x 26 then (bif Nat.ble x 25 then 37 else 0) else 31))
      else
        (bif Nat.ble x 30 then
          (bif Nat.ble x 29 then (bif Nat.ble x 28 then 0 else 41) else 0)
        else
          (bif Nat.ble x 31 then 27 else 0)))
    else
      (bif Nat.ble x 38 then
        (bif Nat.ble x 35 then
          (bif Nat.ble x 34 then (bif Nat.ble x 33 then 0 else 0) else 39)
        else
          (bif Nat.ble x 37 then (bif Nat.ble x 36 then 0 else 25) else 0))
      else
        (bif Nat.ble x 41 then
          (bif Nat.ble x 40 then (bif Nat.ble x 39 then 35 else 0) else 29)
        else
          (bif Nat.ble x 42 then 0 else 43)))))

private lemma inv44_sound : InvSound 44 inv44 :=
  s56_invSound_of_check 44 inv44 (by decide +kernel)

private def uHalf44 : List ℕ := [3, 5, 7, 9, 13, 15, 17, 19, 21]
private def uRest44 : List ℕ := [13, 15, 17, 19, 21]
private def uAll44 : List ℕ := [1, 3, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37,
    39, 41, 43]
private def ps44 : List ℕ := [2, 11]
private def gs44 : List ℕ := [1, 2, 4]
private def wList44 : List Tuple6 := [
    (1, 12, 23, 26, 34, 36)]

private lemma chk_d44_g1_p0 :
    (genRange 44 1 3 5 7 9 1 1 26 true false
      inv44 [] [] uHalf44 uRest44).all
      (checkClosedBool 44 wList44 (1 :: uHalf44) uAll44) = true := by
  decide +kernel

private lemma chk_d44_g2_p0 :
    (genRange 44 2 3 5 7 9 1 2 26 false true
      (fun _ ↦ 0) [2, 11] ps44 uHalf44 uRest44).all
      (checkClosedBool 44 wList44 (1 :: uHalf44) uAll44) = true := by
  decide +kernel

private lemma chk_d44_g4_p0 :
    (genRange 44 4 3 5 7 9 1 4 25 false true
      (fun _ ↦ 0) [4, 11] ps44 uHalf44 uRest44).all
      (checkClosedBool 44 wList44 (1 :: uHalf44) uAll44) = true := by
  decide +kernel

private lemma prim_closed_d44 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 44 α →
      (∀ i j : Fin 6, α i + α j ≠ 44) → tupleGcd 44 α = 1 →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 44 α := by
  have hU : UnitsHalfSound 44 uHalf44 :=
    s56_unitsHalfSound_of_check 44 uHalf44 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest44, 1 ≤ t ∧ t < 44 ∧ Nat.Coprime t 44 := by decide +kernel
  have hUall : ∀ t ∈ uAll44, Nat.Coprime t 44 :=
    s56_uallCoprime_of_check 44 uAll44 (by decide +kernel)
  have hps : ∀ p ∈ ps44, 2 ≤ p ∧ p ∣ 44 := by decide +kernel
  have hW : ∀ w ∈ wList44, ∃ k ≤ 1,
      ClosesToPure33ByTwoPairSteps k 44 (toFin6 w) := by
    intro w hw
    simp only [wList44, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 12, 22, 26, 34, 36]) (v := ![1, 23, 22, 42])
        (c₁ := 22) (c₂ := 42) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_universal_closure_of_split (W := wList44) (U := uHalf44)
    (Uall := uAll44) (gs := gs44) (ps := ps44) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs44, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 44 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun _ ↦ ⟨rfl, inv44_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d44_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 44 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 44 2 [2, 11] :=
      s56_divsSound_of_check 44 2 [2, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d44_g2_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 44 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 44 4 [4, 11] :=
      s56_divsSound_of_check 44 4 [4, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d44_g4_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 66 (K = 2, witness = 23) ---
private def inv66 (x : Nat) : Nat :=
  (bif Nat.ble x 32 then
    (bif Nat.ble x 16 then
      (bif Nat.ble x 8 then
        (bif Nat.ble x 4 then
          (bif Nat.ble x 2 then
            (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
          else
            (bif Nat.ble x 3 then 0 else 0))
        else
          (bif Nat.ble x 6 then
            (bif Nat.ble x 5 then 53 else 0)
          else
            (bif Nat.ble x 7 then 19 else 0)))
      else
        (bif Nat.ble x 12 then
          (bif Nat.ble x 10 then
            (bif Nat.ble x 9 then 0 else 0)
          else
            (bif Nat.ble x 11 then 0 else 0))
        else
          (bif Nat.ble x 14 then
            (bif Nat.ble x 13 then 61 else 0)
          else
            (bif Nat.ble x 15 then 0 else 0))))
    else
      (bif Nat.ble x 24 then
        (bif Nat.ble x 20 then
          (bif Nat.ble x 18 then
            (bif Nat.ble x 17 then 35 else 0)
          else
            (bif Nat.ble x 19 then 7 else 0))
        else
          (bif Nat.ble x 22 then
            (bif Nat.ble x 21 then 0 else 0)
          else
            (bif Nat.ble x 23 then 23 else 0)))
      else
        (bif Nat.ble x 28 then
          (bif Nat.ble x 26 then
            (bif Nat.ble x 25 then 37 else 0)
          else
            (bif Nat.ble x 27 then 0 else 0))
        else
          (bif Nat.ble x 30 then
            (bif Nat.ble x 29 then 41 else 0)
          else
            (bif Nat.ble x 31 then 49 else 0)))))
  else
    (bif Nat.ble x 49 then
      (bif Nat.ble x 41 then
        (bif Nat.ble x 37 then
          (bif Nat.ble x 35 then
            (bif Nat.ble x 34 then (bif Nat.ble x 33 then 0 else 0) else 17)
          else
            (bif Nat.ble x 36 then 0 else 25))
        else
          (bif Nat.ble x 39 then
            (bif Nat.ble x 38 then 0 else 0)
          else
            (bif Nat.ble x 40 then 0 else 29)))
      else
        (bif Nat.ble x 45 then
          (bif Nat.ble x 43 then
            (bif Nat.ble x 42 then 0 else 43)
          else
            (bif Nat.ble x 44 then 0 else 0))
        else
          (bif Nat.ble x 47 then
            (bif Nat.ble x 46 then 0 else 59)
          else
            (bif Nat.ble x 48 then 0 else 31))))
    else
      (bif Nat.ble x 57 then
        (bif Nat.ble x 53 then
          (bif Nat.ble x 51 then
            (bif Nat.ble x 50 then 0 else 0)
          else
            (bif Nat.ble x 52 then 0 else 5))
        else
          (bif Nat.ble x 55 then
            (bif Nat.ble x 54 then 0 else 0)
          else
            (bif Nat.ble x 56 then 0 else 0)))
      else
        (bif Nat.ble x 61 then
          (bif Nat.ble x 59 then
            (bif Nat.ble x 58 then 0 else 47)
          else
            (bif Nat.ble x 60 then 0 else 13))
        else
          (bif Nat.ble x 63 then
            (bif Nat.ble x 62 then 0 else 0)
          else
            (bif Nat.ble x 64 then 0 else 65))))))

private lemma inv66_sound : InvSound 66 inv66 :=
  s56_invSound_of_check 66 inv66 (by decide +kernel)

private def uHalf66 : List ℕ := [5, 7, 13, 17, 19, 23, 25, 29, 31]
private def uRest66 : List ℕ := [19, 23, 25, 29, 31]
private def uAll66 : List ℕ := [1, 5, 7, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53,
    59, 61, 65]
private def ps66 : List ℕ := [2, 3, 11]
private def gs66 : List ℕ := [1, 2, 3, 6]
private def wList66 : List Tuple6 := [
    (1, 5, 27, 38, 63, 64),
    (1, 5, 36, 38, 54, 64),
    (1, 5, 45, 46, 50, 51),
    (1, 6, 10, 54, 63, 64),
    (1, 8, 22, 50, 55, 62),
    (1, 8, 23, 52, 54, 60),
    (1, 9, 23, 51, 54, 60),
    (1, 9, 34, 46, 48, 60),
    (1, 10, 18, 51, 54, 64),
    (1, 10, 24, 46, 54, 63),
    (1, 10, 27, 36, 60, 64),
    (1, 10, 36, 42, 45, 64),
    (1, 10, 36, 45, 46, 60),
    (1, 12, 34, 45, 46, 60),
    (1, 18, 23, 37, 59, 60),
    (1, 20, 23, 36, 54, 64),
    (1, 22, 25, 31, 55, 64),
    (1, 23, 24, 34, 56, 60),
    (1, 23, 24, 36, 54, 60),
    (1, 24, 30, 34, 46, 63),
    (1, 24, 34, 39, 46, 54),
    (1, 25, 31, 37, 49, 55),
    (2, 9, 30, 46, 48, 63)]

private lemma chk_d66_g1_p0 :
    (genRange 66 1 5 7 13 17 2 1 39 true false
      inv66 [] [] uHalf66 uRest66).all
      (checkClosedBool 66 wList66 (1 :: uHalf66) uAll66) = true := by
  decide +kernel

private lemma chk_d66_g2_p0 :
    (genRange 66 2 5 7 13 17 2 2 39 false true
      (fun _ ↦ 0) [2, 3, 11] ps66 uHalf66 uRest66).all
      (checkClosedBool 66 wList66 (1 :: uHalf66) uAll66) = true := by
  decide +kernel

private lemma chk_d66_g3_p0 :
    (genRange 66 3 5 7 13 17 2 3 39 false true
      (fun _ ↦ 0) [3, 11] ps66 uHalf66 uRest66).all
      (checkClosedBool 66 wList66 (1 :: uHalf66) uAll66) = true := by
  decide +kernel

private lemma chk_d66_g6_p0 :
    (genRange 66 6 5 7 13 17 2 6 38 false true
      (fun _ ↦ 0) [6, 11] ps66 uHalf66 uRest66).all
      (checkClosedBool 66 wList66 (1 :: uHalf66) uAll66) = true := by
  decide +kernel

private lemma prim_closed_d66 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 66 α →
      (∀ i j : Fin 6, α i + α j ≠ 66) → tupleGcd 66 α = 1 →
      ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 66 α := by
  have hU : UnitsHalfSound 66 uHalf66 :=
    s56_unitsHalfSound_of_check 66 uHalf66 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest66, 1 ≤ t ∧ t < 66 ∧ Nat.Coprime t 66 := by decide +kernel
  have hUall : ∀ t ∈ uAll66, Nat.Coprime t 66 :=
    s56_uallCoprime_of_check 66 uAll66 (by decide +kernel)
  have hps : ∀ p ∈ ps66, 2 ≤ p ∧ p ∣ 66 := by decide +kernel
  have hW : ∀ w ∈ wList66, ∃ k ≤ 2,
      ClosesToPure33ByTwoPairSteps k 66 (toFin6 w) := by
    intro w hw
    simp only [wList66, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![5, 21, 27, 38, 43, 64]) (v := ![1, 63, 23, 45])
        (c₁ := 23) (c₂ := 45) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![5, 32, 33, 36, 38, 54]) (v := ![1, 64, 33, 34])
        (c₁ := 33) (c₂ := 34) (S₁ := {0, 2, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 5, 43, 46, 50, 51]) (v := ![1, 45, 23, 63])
        (c₁ := 23) (c₂ := 63) (S₁ := {0, 4, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![6, 10, 32, 33, 54, 63]) (v := ![1, 64, 33, 34])
        (c₁ := 33) (c₂ := 34) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![8, 22, 22, 29, 55, 62]) (v := ![1, 50, 37, 44])
        (c₁ := 37) (c₂ := 44) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨2, le_rfl, s56_close_two_hop
        (β₁ := ![3, 8, 21, 52, 54, 60]) (v₁ := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (β₂ := ![8, 21, 27, 30, 52, 60])
        (v₂ := ![3, 54, 36, 39]) (c₃ := 36) (c₄ := 39)
        (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 9, 21, 51, 54, 60]) (v := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![2, 9, 33, 46, 48, 60]) (v := ![1, 34, 33, 64])
        (c₁ := 33) (c₂ := 64) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![10, 18, 32, 33, 51, 54]) (v := ![1, 64, 33, 34])
        (c₁ := 33) (c₂ := 34) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![10, 21, 24, 43, 46, 54]) (v := ![1, 63, 23, 45])
        (c₁ := 23) (c₂ := 45) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![10, 27, 32, 33, 36, 60]) (v := ![1, 64, 33, 34])
        (c₁ := 33) (c₂ := 34) (S₁ := {0, 1, 2})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![10, 32, 33, 36, 42, 45]) (v := ![1, 64, 33, 34])
        (c₁ := 33) (c₂ := 34) (S₁ := {0, 1, 3})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 10, 36, 43, 46, 60]) (v := ![1, 45, 23, 63])
        (c₁ := 23) (c₂ := 63) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![2, 12, 33, 45, 46, 60]) (v := ![1, 34, 33, 64])
        (c₁ := 33) (c₂ := 64) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 18, 21, 37, 59, 60]) (v := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (S₁ := {0, 1, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 20, 21, 36, 54, 64]) (v := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![4, 22, 22, 31, 55, 64]) (v := ![1, 25, 44, 62])
        (c₁ := 44) (c₂ := 62) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 21, 24, 34, 56, 60]) (v := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![3, 21, 24, 36, 54, 60]) (v := ![1, 23, 45, 63])
        (c₁ := 45) (c₂ := 63) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![2, 24, 30, 33, 46, 63]) (v := ![1, 34, 33, 64])
        (c₁ := 33) (c₂ := 64) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![2, 24, 33, 39, 46, 54]) (v := ![1, 34, 33, 64])
        (c₁ := 33) (c₂ := 64) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨2, le_rfl, s56_close_two_hop
        (β₁ := ![4, 22, 31, 37, 49, 55]) (v₁ := ![1, 25, 44, 62])
        (c₁ := 44) (c₂ := 62) (β₂ := ![2, 22, 33, 37, 49, 55])
        (v₂ := ![4, 31, 33, 64]) (c₃ := 33) (c₄ := 64)
        (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by omega, s56_close_one_hop
        (β := ![6, 9, 30, 42, 48, 63]) (v := ![2, 46, 24, 60])
        (c₁ := 24) (c₂ := 60) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_universal_closure_of_split (W := wList66) (U := uHalf66)
    (Uall := uAll66) (gs := gs66) (ps := ps66) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs66, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 66 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun _ ↦ ⟨rfl, inv66_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d66_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 66 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 66 2 [2, 3, 11] :=
      s56_divsSound_of_check 66 2 [2, 3, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d66_g2_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 66 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 66 3 [3, 11] :=
      s56_divsSound_of_check 66 3 [3, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d66_g3_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 6 ≤ Nat.gcd (α i) 66 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 66 6 [6, 11] :=
      s56_divsSound_of_check 66 6 [6, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d66_g6_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 67 (K = 0, witness = 0) ---
private def inv67 (x : Nat) : Nat :=
  (bif Nat.ble x 33 then
    (bif Nat.ble x 16 then
      (bif Nat.ble x 8 then
        (bif Nat.ble x 4 then
          (bif Nat.ble x 2 then
            (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 34)
          else
            (bif Nat.ble x 3 then 45 else 17))
        else
          (bif Nat.ble x 6 then
            (bif Nat.ble x 5 then 27 else 56)
          else
            (bif Nat.ble x 7 then 48 else 42)))
      else
        (bif Nat.ble x 12 then
          (bif Nat.ble x 10 then
            (bif Nat.ble x 9 then 15 else 47)
          else
            (bif Nat.ble x 11 then 61 else 28))
        else
          (bif Nat.ble x 14 then
            (bif Nat.ble x 13 then 31 else 24)
          else
            (bif Nat.ble x 15 then 9 else 21))))
    else
      (bif Nat.ble x 25 then
        (bif Nat.ble x 21 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 18 then (bif Nat.ble x 17 then 4 else 41) else 60)
          else
            (bif Nat.ble x 20 then 57 else 16))
        else
          (bif Nat.ble x 23 then
            (bif Nat.ble x 22 then 64 else 35)
          else
            (bif Nat.ble x 24 then 14 else 59)))
      else
        (bif Nat.ble x 29 then
          (bif Nat.ble x 27 then
            (bif Nat.ble x 26 then 49 else 5)
          else
            (bif Nat.ble x 28 then 12 else 37))
        else
          (bif Nat.ble x 31 then
            (bif Nat.ble x 30 then 38 else 13)
          else
            (bif Nat.ble x 32 then 44 else 65)))))
  else
    (bif Nat.ble x 50 then
      (bif Nat.ble x 42 then
        (bif Nat.ble x 38 then
          (bif Nat.ble x 36 then
            (bif Nat.ble x 35 then (bif Nat.ble x 34 then 2 else 23) else 54)
          else
            (bif Nat.ble x 37 then 29 else 30))
        else
          (bif Nat.ble x 40 then
            (bif Nat.ble x 39 then 55 else 62)
          else
            (bif Nat.ble x 41 then 18 else 8)))
      else
        (bif Nat.ble x 46 then
          (bif Nat.ble x 44 then
            (bif Nat.ble x 43 then 53 else 32)
          else
            (bif Nat.ble x 45 then 3 else 51))
        else
          (bif Nat.ble x 48 then
            (bif Nat.ble x 47 then 10 else 7)
          else
            (bif Nat.ble x 49 then 26 else 63))))
    else
      (bif Nat.ble x 58 then
        (bif Nat.ble x 54 then
          (bif Nat.ble x 52 then
            (bif Nat.ble x 51 then 46 else 58)
          else
            (bif Nat.ble x 53 then 43 else 36))
        else
          (bif Nat.ble x 56 then
            (bif Nat.ble x 55 then 39 else 6)
          else
            (bif Nat.ble x 57 then 20 else 52)))
      else
        (bif Nat.ble x 62 then
          (bif Nat.ble x 60 then
            (bif Nat.ble x 59 then 25 else 19)
          else
            (bif Nat.ble x 61 then 11 else 40))
        else
          (bif Nat.ble x 64 then
            (bif Nat.ble x 63 then 50 else 22)
          else
            (bif Nat.ble x 65 then 33 else 66))))))

private lemma inv67_sound : InvSound 67 inv67 :=
  s56_invSound_of_check 67 inv67 (by decide +kernel)

private def uHalf67 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
private def uRest67 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
private def uAll67 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66]
private def ps67 : List ℕ := [67]
private def gs67 : List ℕ := [1]
private def wList67 : List Tuple6 := []

private lemma chk_d67_g1_p0 :
    (genRange 67 1 2 3 4 5 0 1 40 true false
      inv67 [] [] uHalf67 uRest67).all
      (checkClosedBool 67 wList67 (1 :: uHalf67) uAll67) = true := by
  decide +kernel

private lemma prim_closed_d67 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 67 α →
      (∀ i j : Fin 6, α i + α j ≠ 67) → tupleGcd 67 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 67 α := by
  have hU : UnitsHalfSound 67 uHalf67 :=
    s56_unitsHalfSound_of_check 67 uHalf67 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest67, 1 ≤ t ∧ t < 67 ∧ Nat.Coprime t 67 := by decide +kernel
  have hUall : ∀ t ∈ uAll67, Nat.Coprime t 67 :=
    s56_uallCoprime_of_check 67 uAll67 (by decide +kernel)
  have hps : ∀ p ∈ ps67, 2 ≤ p ∧ p ∣ 67 := by decide +kernel
  have hW : ∀ w ∈ wList67, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 67 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList67, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList67) (U := uHalf67)
    (Uall := uAll67) (gs := gs67) (ps := ps67) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs67, List.mem_singleton] at hmem_g
  have hb := s56_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 67 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s56_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv67_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d67_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 68 (K = 1, witness = 1) ---
private def inv68 (x : Nat) : Nat :=
  (bif Nat.ble x 33 then
    (bif Nat.ble x 16 then
      (bif Nat.ble x 8 then
        (bif Nat.ble x 4 then
          (bif Nat.ble x 2 then
            (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
          else
            (bif Nat.ble x 3 then 23 else 0))
        else
          (bif Nat.ble x 6 then
            (bif Nat.ble x 5 then 41 else 0)
          else
            (bif Nat.ble x 7 then 39 else 0)))
      else
        (bif Nat.ble x 12 then
          (bif Nat.ble x 10 then
            (bif Nat.ble x 9 then 53 else 0)
          else
            (bif Nat.ble x 11 then 31 else 0))
        else
          (bif Nat.ble x 14 then
            (bif Nat.ble x 13 then 21 else 0)
          else
            (bif Nat.ble x 15 then 59 else 0))))
    else
      (bif Nat.ble x 25 then
        (bif Nat.ble x 21 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 18 then (bif Nat.ble x 17 then 0 else 0) else 43)
          else
            (bif Nat.ble x 20 then 0 else 13))
        else
          (bif Nat.ble x 23 then
            (bif Nat.ble x 22 then 0 else 3)
          else
            (bif Nat.ble x 24 then 0 else 49)))
      else
        (bif Nat.ble x 29 then
          (bif Nat.ble x 27 then
            (bif Nat.ble x 26 then 0 else 63)
          else
            (bif Nat.ble x 28 then 0 else 61))
        else
          (bif Nat.ble x 31 then
            (bif Nat.ble x 30 then 0 else 11)
          else
            (bif Nat.ble x 32 then 0 else 33)))))
  else
    (bif Nat.ble x 50 then
      (bif Nat.ble x 42 then
        (bif Nat.ble x 38 then
          (bif Nat.ble x 36 then
            (bif Nat.ble x 35 then (bif Nat.ble x 34 then 0 else 35) else 0)
          else
            (bif Nat.ble x 37 then 57 else 0))
        else
          (bif Nat.ble x 40 then
            (bif Nat.ble x 39 then 7 else 0)
          else
            (bif Nat.ble x 41 then 5 else 0)))
      else
        (bif Nat.ble x 46 then
          (bif Nat.ble x 44 then
            (bif Nat.ble x 43 then 19 else 0)
          else
            (bif Nat.ble x 45 then 65 else 0))
        else
          (bif Nat.ble x 48 then
            (bif Nat.ble x 47 then 55 else 0)
          else
            (bif Nat.ble x 49 then 25 else 0))))
    else
      (bif Nat.ble x 59 then
        (bif Nat.ble x 55 then
          (bif Nat.ble x 53 then
            (bif Nat.ble x 52 then (bif Nat.ble x 51 then 0 else 0) else 9)
          else
            (bif Nat.ble x 54 then 0 else 47))
        else
          (bif Nat.ble x 57 then
            (bif Nat.ble x 56 then 0 else 37)
          else
            (bif Nat.ble x 58 then 0 else 15)))
      else
        (bif Nat.ble x 63 then
          (bif Nat.ble x 61 then
            (bif Nat.ble x 60 then 0 else 29)
          else
            (bif Nat.ble x 62 then 0 else 27))
        else
          (bif Nat.ble x 65 then
            (bif Nat.ble x 64 then 0 else 45)
          else
            (bif Nat.ble x 66 then 0 else 67))))))

private lemma inv68_sound : InvSound 68 inv68 :=
  s56_invSound_of_check 68 inv68 (by decide +kernel)

private def uHalf68 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33]
private def uRest68 : List ℕ := [11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33]
private def uAll68 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 53, 55, 57, 59, 61, 63, 65, 67]
private def ps68 : List ℕ := [2, 17]
private def gs68 : List ℕ := [1, 2, 4]
private def wList68 : List Tuple6 := [
    (1, 18, 35, 38, 52, 60)]

private lemma chk_d68_g1_p0 :
    (genRange 68 1 3 5 7 9 1 1 40 true false
      inv68 [] [] uHalf68 uRest68).all
      (checkClosedBool 68 wList68 (1 :: uHalf68) uAll68) = true := by
  decide +kernel

private lemma chk_d68_g2_p0 :
    (genRange 68 2 3 5 7 9 1 2 40 false true
      (fun _ ↦ 0) [2, 17] ps68 uHalf68 uRest68).all
      (checkClosedBool 68 wList68 (1 :: uHalf68) uAll68) = true := by
  decide +kernel

private lemma chk_d68_g4_p0 :
    (genRange 68 4 3 5 7 9 1 4 40 false true
      (fun _ ↦ 0) [4, 17] ps68 uHalf68 uRest68).all
      (checkClosedBool 68 wList68 (1 :: uHalf68) uAll68) = true := by
  decide +kernel

private lemma prim_closed_d68 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 68 α →
      (∀ i j : Fin 6, α i + α j ≠ 68) → tupleGcd 68 α = 1 →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 68 α := by
  have hU : UnitsHalfSound 68 uHalf68 :=
    s56_unitsHalfSound_of_check 68 uHalf68 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest68, 1 ≤ t ∧ t < 68 ∧ Nat.Coprime t 68 := by decide +kernel
  have hUall : ∀ t ∈ uAll68, Nat.Coprime t 68 :=
    s56_uallCoprime_of_check 68 uAll68 (by decide +kernel)
  have hps : ∀ p ∈ ps68, 2 ≤ p ∧ p ∣ 68 := by decide +kernel
  have hW : ∀ w ∈ wList68, ∃ k ≤ 1,
      ClosesToPure33ByTwoPairSteps k 68 (toFin6 w) := by
    intro w hw
    simp only [wList68, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 18, 34, 38, 52, 60]) (v := ![1, 35, 34, 66])
        (c₁ := 34) (c₂ := 66) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_universal_closure_of_split (W := wList68) (U := uHalf68)
    (Uall := uAll68) (gs := gs68) (ps := ps68) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs68, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 68 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun _ ↦ ⟨rfl, inv68_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d68_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 68 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 68 2 [2, 17] :=
      s56_divsSound_of_check 68 2 [2, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d68_g2_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 68 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 68 4 [4, 17] :=
      s56_divsSound_of_check 68 4 [4, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d68_g4_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 111 (K = 0, witness = 0) ---
private def inv111 (x : Nat) : Nat :=
  (bif Nat.ble x 55 then
    (bif Nat.ble x 27 then
      (bif Nat.ble x 13 then
        (bif Nat.ble x 6 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 56 else 0))
          else
            (bif Nat.ble x 5 then (bif Nat.ble x 4 then 28 else 89) else 0))
        else
          (bif Nat.ble x 10 then
            (bif Nat.ble x 8 then
              (bif Nat.ble x 7 then 16 else 14)
            else
              (bif Nat.ble x 9 then 0 else 100))
          else
            (bif Nat.ble x 12 then (bif Nat.ble x 11 then 101 else 0) else 94)))
      else
        (bif Nat.ble x 20 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 15 then
              (bif Nat.ble x 14 then 8 else 0)
            else
              (bif Nat.ble x 16 then 7 else 98))
          else
            (bif Nat.ble x 19 then (bif Nat.ble x 18 then 0 else 76) else 50))
        else
          (bif Nat.ble x 24 then
            (bif Nat.ble x 22 then
              (bif Nat.ble x 21 then 0 else 106)
            else
              (bif Nat.ble x 23 then 29 else 0))
          else
            (bif Nat.ble x 26 then (bif Nat.ble x 25 then 40 else 47) else 0))))
    else
      (bif Nat.ble x 41 then
        (bif Nat.ble x 34 then
          (bif Nat.ble x 31 then
            (bif Nat.ble x 29 then
              (bif Nat.ble x 28 then 4 else 23)
            else
              (bif Nat.ble x 30 then 0 else 43))
          else
            (bif Nat.ble x 33 then (bif Nat.ble x 32 then 59 else 0) else 49))
        else
          (bif Nat.ble x 38 then
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then 92 else 0)
            else
              (bif Nat.ble x 37 then 0 else 38))
          else
            (bif Nat.ble x 40 then (bif Nat.ble x 39 then 0 else 25) else 65)))
      else
        (bif Nat.ble x 48 then
          (bif Nat.ble x 45 then
            (bif Nat.ble x 43 then
              (bif Nat.ble x 42 then 0 else 31)
            else
              (bif Nat.ble x 44 then 53 else 0))
          else
            (bif Nat.ble x 47 then (bif Nat.ble x 46 then 70 else 26) else 0))
        else
          (bif Nat.ble x 52 then
            (bif Nat.ble x 50 then
              (bif Nat.ble x 49 then 34 else 20)
            else
              (bif Nat.ble x 51 then 0 else 79))
          else
            (bif Nat.ble x 54 then (bif Nat.ble x 53 then 44 else 0) else 109)))))
  else
    (bif Nat.ble x 83 then
      (bif Nat.ble x 69 then
        (bif Nat.ble x 62 then
          (bif Nat.ble x 59 then
            (bif Nat.ble x 57 then
              (bif Nat.ble x 56 then 2 else 0)
            else
              (bif Nat.ble x 58 then 67 else 32))
          else
            (bif Nat.ble x 61 then (bif Nat.ble x 60 then 0 else 91) else 77))
        else
          (bif Nat.ble x 66 then
            (bif Nat.ble x 64 then
              (bif Nat.ble x 63 then 0 else 85)
            else
              (bif Nat.ble x 65 then 41 else 0))
          else
            (bif Nat.ble x 68 then (bif Nat.ble x 67 then 58 else 80) else 0)))
      else
        (bif Nat.ble x 76 then
          (bif Nat.ble x 73 then
            (bif Nat.ble x 71 then
              (bif Nat.ble x 70 then 46 else 86)
            else
              (bif Nat.ble x 72 then 0 else 73))
          else
            (bif Nat.ble x 75 then (bif Nat.ble x 74 then 0 else 0) else 19))
        else
          (bif Nat.ble x 80 then
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 62 else 0)
            else
              (bif Nat.ble x 79 then 52 else 68))
          else
            (bif Nat.ble x 82 then (bif Nat.ble x 81 then 0 else 88) else 107))))
    else
      (bif Nat.ble x 97 then
        (bif Nat.ble x 90 then
          (bif Nat.ble x 87 then
            (bif Nat.ble x 85 then
              (bif Nat.ble x 84 then 0 else 64)
            else
              (bif Nat.ble x 86 then 71 else 0))
          else
            (bif Nat.ble x 89 then (bif Nat.ble x 88 then 82 else 5) else 0))
        else
          (bif Nat.ble x 94 then
            (bif Nat.ble x 92 then
              (bif Nat.ble x 91 then 61 else 35)
            else
              (bif Nat.ble x 93 then 0 else 13))
          else
            (bif Nat.ble x 96 then (bif Nat.ble x 95 then 104 else 0) else 103)))
      else
        (bif Nat.ble x 104 then
          (bif Nat.ble x 101 then
            (bif Nat.ble x 99 then
              (bif Nat.ble x 98 then 17 else 0)
            else
              (bif Nat.ble x 100 then 10 else 11))
          else
            (bif Nat.ble x 103 then (bif Nat.ble x 102 then 0 else 97) else 95))
        else
          (bif Nat.ble x 107 then
            (bif Nat.ble x 106 then (bif Nat.ble x 105 then 0 else 22) else 83)
          else
            (bif Nat.ble x 109 then (bif Nat.ble x 108 then 0 else 55) else 110))))))

private lemma inv111_sound : InvSound 111 inv111 :=
  s56_invSound_of_check 111 inv111 (by decide +kernel)

private def uHalf111 : List ℕ := [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26,
    28, 29, 31, 32, 34, 35, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55]
private def uRest111 : List ℕ := [8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31,
    32, 34, 35, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55]
private def uAll111 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25,
    26, 28, 29, 31, 32, 34, 35, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61,
    62, 64, 65, 67, 68, 70, 71, 73, 76, 77, 79, 80, 82, 83, 85, 86, 88, 89, 91, 92, 94, 95, 97,
    98, 100, 101, 103, 104, 106, 107, 109, 110]
private def ps111 : List ℕ := [3, 37]
private def gs111 : List ℕ := [1, 3]
private def wList111 : List Tuple6 := []

private lemma chk_d111_g1_p0 :
    (genRange 111 1 2 4 5 7 2 1 31 true false
      inv111 [] [] uHalf111 uRest111).all
      (checkClosedBool 111 wList111 (1 :: uHalf111) uAll111) = true := by
  decide +kernel

private lemma chk_d111_g1_p1 :
    (genRange 111 1 2 4 5 7 2 32 66 true false
      inv111 [] [] uHalf111 uRest111).all
      (checkClosedBool 111 wList111 (1 :: uHalf111) uAll111) = true := by
  decide +kernel

private lemma chk_d111_g3_p0 :
    (genRange 111 3 2 4 5 7 2 3 66 false true
      (fun _ ↦ 0) [3, 37] ps111 uHalf111 uRest111).all
      (checkClosedBool 111 wList111 (1 :: uHalf111) uAll111) = true := by
  decide +kernel

private lemma prim_closed_d111 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 111 α →
      (∀ i j : Fin 6, α i + α j ≠ 111) → tupleGcd 111 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 111 α := by
  have hU : UnitsHalfSound 111 uHalf111 :=
    s56_unitsHalfSound_of_check 111 uHalf111 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest111, 1 ≤ t ∧ t < 111 ∧ Nat.Coprime t 111 := by decide +kernel
  have hUall : ∀ t ∈ uAll111, Nat.Coprime t 111 :=
    s56_uallCoprime_of_check 111 uAll111 (by decide +kernel)
  have hps : ∀ p ∈ ps111, 2 ≤ p ∧ p ∣ 111 := by decide +kernel
  have hW : ∀ w ∈ wList111, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 111 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList111, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList111) (U := uHalf111)
    (Uall := uAll111) (gs := gs111) (ps := ps111) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs111, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 111 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 31
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
        (fun _ ↦ ⟨rfl, inv111_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d111_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun _ ↦ ⟨rfl, inv111_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d111_g1_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 111 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 111 3 [3, 37] :=
      s56_divsSound_of_check 111 3 [3, 37] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d111_g3_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 119 (K = 0, witness = 0) ---
private def inv119 (x : Nat) : Nat :=
  (bif Nat.ble x 59 then
    (bif Nat.ble x 29 then
      (bif Nat.ble x 14 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 60 else 40))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 30 else 24)
            else
              (bif Nat.ble x 6 then 20 else 0)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 15 else 53)
            else
              (bif Nat.ble x 10 then 12 else 65))
          else
            (bif Nat.ble x 13 then (bif Nat.ble x 12 then 10 else 55) else 0)))
      else
        (bif Nat.ble x 22 then
          (bif Nat.ble x 18 then
            (bif Nat.ble x 16 then
              (bif Nat.ble x 15 then 8 else 67)
            else
              (bif Nat.ble x 17 then 0 else 86))
          else
            (bif Nat.ble x 20 then
              (bif Nat.ble x 19 then 94 else 6)
            else
              (bif Nat.ble x 21 then 0 else 92)))
        else
          (bif Nat.ble x 26 then
            (bif Nat.ble x 24 then
              (bif Nat.ble x 23 then 88 else 5)
            else
              (bif Nat.ble x 25 then 100 else 87))
          else
            (bif Nat.ble x 28 then (bif Nat.ble x 27 then 97 else 0) else 78))))
    else
      (bif Nat.ble x 44 then
        (bif Nat.ble x 37 then
          (bif Nat.ble x 33 then
            (bif Nat.ble x 31 then
              (bif Nat.ble x 30 then 4 else 96)
            else
              (bif Nat.ble x 32 then 93 else 101))
          else
            (bif Nat.ble x 35 then
              (bif Nat.ble x 34 then 0 else 0)
            else
              (bif Nat.ble x 36 then 43 else 74)))
        else
          (bif Nat.ble x 41 then
            (bif Nat.ble x 39 then
              (bif Nat.ble x 38 then 47 else 58)
            else
              (bif Nat.ble x 40 then 3 else 90))
          else
            (bif Nat.ble x 43 then (bif Nat.ble x 42 then 0 else 36) else 46)))
      else
        (bif Nat.ble x 52 then
          (bif Nat.ble x 48 then
            (bif Nat.ble x 46 then
              (bif Nat.ble x 45 then 82 else 44)
            else
              (bif Nat.ble x 47 then 38 else 62))
          else
            (bif Nat.ble x 50 then
              (bif Nat.ble x 49 then 0 else 50)
            else
              (bif Nat.ble x 51 then 0 else 103)))
        else
          (bif Nat.ble x 56 then
            (bif Nat.ble x 54 then
              (bif Nat.ble x 53 then 9 else 108)
            else
              (bif Nat.ble x 55 then 13 else 0))
          else
            (bif Nat.ble x 58 then (bif Nat.ble x 57 then 71 else 39) else 117)))))
  else
    (bif Nat.ble x 89 then
      (bif Nat.ble x 74 then
        (bif Nat.ble x 67 then
          (bif Nat.ble x 63 then
            (bif Nat.ble x 61 then
              (bif Nat.ble x 60 then 2 else 80)
            else
              (bif Nat.ble x 62 then 48 else 0))
          else
            (bif Nat.ble x 65 then
              (bif Nat.ble x 64 then 106 else 11)
            else
              (bif Nat.ble x 66 then 110 else 16)))
        else
          (bif Nat.ble x 71 then
            (bif Nat.ble x 69 then
              (bif Nat.ble x 68 then 0 else 69)
            else
              (bif Nat.ble x 70 then 0 else 57))
          else
            (bif Nat.ble x 73 then (bif Nat.ble x 72 then 81 else 75) else 37)))
      else
        (bif Nat.ble x 82 then
          (bif Nat.ble x 78 then
            (bif Nat.ble x 76 then
              (bif Nat.ble x 75 then 73 else 83)
            else
              (bif Nat.ble x 77 then 0 else 29))
          else
            (bif Nat.ble x 80 then
              (bif Nat.ble x 79 then 116 else 61)
            else
              (bif Nat.ble x 81 then 72 else 45)))
        else
          (bif Nat.ble x 86 then
            (bif Nat.ble x 84 then
              (bif Nat.ble x 83 then 76 else 0)
            else
              (bif Nat.ble x 85 then 0 else 18))
          else
            (bif Nat.ble x 88 then (bif Nat.ble x 87 then 26 else 23) else 115))))
    else
      (bif Nat.ble x 104 then
        (bif Nat.ble x 97 then
          (bif Nat.ble x 93 then
            (bif Nat.ble x 91 then
              (bif Nat.ble x 90 then 41 else 0)
            else
              (bif Nat.ble x 92 then 22 else 32))
          else
            (bif Nat.ble x 95 then
              (bif Nat.ble x 94 then 19 else 114)
            else
              (bif Nat.ble x 96 then 31 else 27)))
        else
          (bif Nat.ble x 101 then
            (bif Nat.ble x 99 then
              (bif Nat.ble x 98 then 0 else 113)
            else
              (bif Nat.ble x 100 then 25 else 33))
          else
            (bif Nat.ble x 103 then (bif Nat.ble x 102 then 0 else 52) else 111)))
      else
        (bif Nat.ble x 111 then
          (bif Nat.ble x 108 then
            (bif Nat.ble x 106 then
              (bif Nat.ble x 105 then 0 else 64)
            else
              (bif Nat.ble x 107 then 109 else 54))
          else
            (bif Nat.ble x 110 then (bif Nat.ble x 109 then 107 else 66) else 104))
        else
          (bif Nat.ble x 115 then
            (bif Nat.ble x 113 then
              (bif Nat.ble x 112 then 0 else 99)
            else
              (bif Nat.ble x 114 then 95 else 89))
          else
            (bif Nat.ble x 117 then (bif Nat.ble x 116 then 79 else 59) else 118))))))

private lemma inv119_sound : InvSound 119 inv119 :=
  s56_invSound_of_check 119 inv119 (by decide +kernel)

private def uHalf119 : List ℕ := [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22,
    23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50,
    52, 53, 54, 55, 57, 58, 59]
private def uRest119 : List ℕ := [6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24, 25,
    26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54,
    55, 57, 58, 59]
private def uAll119 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22,
    23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50,
    52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79,
    80, 81, 82, 83, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 106, 107,
    108, 109, 110, 111, 113, 114, 115, 116, 117, 118]
private def ps119 : List ℕ := [7, 17]
private def gs119 : List ℕ := [1, 7]
private def wList119 : List Tuple6 := []

private lemma chk_d119_g1_p0 :
    (genRange 119 1 2 3 4 5 0 1 36 true false
      inv119 [] [] uHalf119 uRest119).all
      (checkClosedBool 119 wList119 (1 :: uHalf119) uAll119) = true := by
  decide +kernel

private lemma chk_d119_g1_p1 :
    (genRange 119 1 2 3 4 5 0 37 71 true false
      inv119 [] [] uHalf119 uRest119).all
      (checkClosedBool 119 wList119 (1 :: uHalf119) uAll119) = true := by
  decide +kernel

private lemma chk_d119_g7_p0 :
    (genRange 119 7 2 3 4 5 0 7 70 false true
      (fun _ ↦ 0) [7, 17] ps119 uHalf119 uRest119).all
      (checkClosedBool 119 wList119 (1 :: uHalf119) uAll119) = true := by
  decide +kernel

private lemma prim_closed_d119 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 119 α →
      (∀ i j : Fin 6, α i + α j ≠ 119) → tupleGcd 119 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 119 α := by
  have hU : UnitsHalfSound 119 uHalf119 :=
    s56_unitsHalfSound_of_check 119 uHalf119 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest119, 1 ≤ t ∧ t < 119 ∧ Nat.Coprime t 119 := by decide +kernel
  have hUall : ∀ t ∈ uAll119, Nat.Coprime t 119 :=
    s56_uallCoprime_of_check 119 uAll119 (by decide +kernel)
  have hps : ∀ p ∈ ps119, 2 ≤ p ∧ p ∣ 119 := by decide +kernel
  have hW : ∀ w ∈ wList119, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 119 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList119, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList119) (U := uHalf119)
    (Uall := uAll119) (gs := gs119) (ps := ps119) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs119, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 119 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 36
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv119_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d119_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv119_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d119_g1_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 7 ≤ Nat.gcd (α i) 119 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 119 7 [7, 17] :=
      s56_divsSound_of_check 119 7 [7, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d119_g7_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 123 (K = 0, witness = 0) ---
private def inv123 (x : Nat) : Nat :=
  (bif Nat.ble x 61 then
    (bif Nat.ble x 30 then
      (bif Nat.ble x 15 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 62 else 0))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 31 else 74)
            else
              (bif Nat.ble x 6 then 0 else 88)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 77 else 0)
            else
              (bif Nat.ble x 10 then 37 else 56))
          else
            (bif Nat.ble x 13 then
              (bif Nat.ble x 12 then 0 else 19)
            else
              (bif Nat.ble x 14 then 44 else 0))))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 17 then
              (bif Nat.ble x 16 then 100 else 29)
            else
              (bif Nat.ble x 18 then 0 else 13))
          else
            (bif Nat.ble x 21 then
              (bif Nat.ble x 20 then 80 else 0)
            else
              (bif Nat.ble x 22 then 28 else 107)))
        else
          (bif Nat.ble x 27 then
            (bif Nat.ble x 25 then
              (bif Nat.ble x 24 then 0 else 64)
            else
              (bif Nat.ble x 26 then 71 else 0))
          else
            (bif Nat.ble x 29 then (bif Nat.ble x 28 then 22 else 17) else 0))))
    else
      (bif Nat.ble x 46 then
        (bif Nat.ble x 38 then
          (bif Nat.ble x 34 then
            (bif Nat.ble x 32 then
              (bif Nat.ble x 31 then 4 else 50)
            else
              (bif Nat.ble x 33 then 0 else 76))
          else
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then 116 else 0)
            else
              (bif Nat.ble x 37 then 10 else 68)))
        else
          (bif Nat.ble x 42 then
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 0 else 40)
            else
              (bif Nat.ble x 41 then 0 else 0))
          else
            (bif Nat.ble x 44 then
              (bif Nat.ble x 43 then 103 else 14)
            else
              (bif Nat.ble x 45 then 0 else 115))))
      else
        (bif Nat.ble x 54 then
          (bif Nat.ble x 50 then
            (bif Nat.ble x 48 then
              (bif Nat.ble x 47 then 89 else 0)
            else
              (bif Nat.ble x 49 then 118 else 32))
          else
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 0 else 97)
            else
              (bif Nat.ble x 53 then 65 else 0)))
        else
          (bif Nat.ble x 58 then
            (bif Nat.ble x 56 then
              (bif Nat.ble x 55 then 85 else 11)
            else
              (bif Nat.ble x 57 then 0 else 70))
          else
            (bif Nat.ble x 60 then (bif Nat.ble x 59 then 98 else 0) else 121)))))
  else
    (bif Nat.ble x 92 then
      (bif Nat.ble x 77 then
        (bif Nat.ble x 69 then
          (bif Nat.ble x 65 then
            (bif Nat.ble x 63 then
              (bif Nat.ble x 62 then 2 else 0)
            else
              (bif Nat.ble x 64 then 25 else 53))
          else
            (bif Nat.ble x 67 then
              (bif Nat.ble x 66 then 0 else 112)
            else
              (bif Nat.ble x 68 then 38 else 0)))
        else
          (bif Nat.ble x 73 then
            (bif Nat.ble x 71 then
              (bif Nat.ble x 70 then 58 else 26)
            else
              (bif Nat.ble x 72 then 0 else 91))
          else
            (bif Nat.ble x 75 then
              (bif Nat.ble x 74 then 5 else 0)
            else
              (bif Nat.ble x 76 then 34 else 8))))
      else
        (bif Nat.ble x 85 then
          (bif Nat.ble x 81 then
            (bif Nat.ble x 79 then
              (bif Nat.ble x 78 then 0 else 109)
            else
              (bif Nat.ble x 80 then 20 else 0))
          else
            (bif Nat.ble x 83 then
              (bif Nat.ble x 82 then 0 else 83)
            else
              (bif Nat.ble x 84 then 0 else 55)))
        else
          (bif Nat.ble x 89 then
            (bif Nat.ble x 87 then
              (bif Nat.ble x 86 then 113 else 0)
            else
              (bif Nat.ble x 88 then 7 else 47))
          else
            (bif Nat.ble x 91 then (bif Nat.ble x 90 then 0 else 73) else 119))))
    else
      (bif Nat.ble x 107 then
        (bif Nat.ble x 100 then
          (bif Nat.ble x 96 then
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 0 else 106)
            else
              (bif Nat.ble x 95 then 101 else 0))
          else
            (bif Nat.ble x 98 then
              (bif Nat.ble x 97 then 52 else 59)
            else
              (bif Nat.ble x 99 then 0 else 16)))
        else
          (bif Nat.ble x 104 then
            (bif Nat.ble x 102 then
              (bif Nat.ble x 101 then 95 else 0)
            else
              (bif Nat.ble x 103 then 43 else 110))
          else
            (bif Nat.ble x 106 then (bif Nat.ble x 105 then 0 else 94) else 23)))
      else
        (bif Nat.ble x 115 then
          (bif Nat.ble x 111 then
            (bif Nat.ble x 109 then
              (bif Nat.ble x 108 then 0 else 79)
            else
              (bif Nat.ble x 110 then 104 else 0))
          else
            (bif Nat.ble x 113 then
              (bif Nat.ble x 112 then 67 else 86)
            else
              (bif Nat.ble x 114 then 0 else 46)))
        else
          (bif Nat.ble x 119 then
            (bif Nat.ble x 117 then
              (bif Nat.ble x 116 then 35 else 0)
            else
              (bif Nat.ble x 118 then 49 else 92))
          else
            (bif Nat.ble x 121 then (bif Nat.ble x 120 then 0 else 61) else 122))))))

private lemma inv123_sound : InvSound 123 inv123 :=
  s56_invSound_of_check 123 inv123 (by decide +kernel)

private def uHalf123 : List ℕ := [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26,
    28, 29, 31, 32, 34, 35, 37, 38, 40, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61]
private def uRest123 : List ℕ := [8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31,
    32, 34, 35, 37, 38, 40, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61]
private def uAll123 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25,
    26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61,
    62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 83, 85, 86, 88, 89, 91, 92, 94, 95, 97,
    98, 100, 101, 103, 104, 106, 107, 109, 110, 112, 113, 115, 116, 118, 119, 121, 122]
private def ps123 : List ℕ := [3, 41]
private def gs123 : List ℕ := [1, 3]
private def wList123 : List Tuple6 := []

private lemma chk_d123_g1_p0 :
    (genRange 123 1 2 4 5 7 0 1 24 true false
      inv123 [] [] uHalf123 uRest123).all
      (checkClosedBool 123 wList123 (1 :: uHalf123) uAll123) = true := by
  decide +kernel

private lemma chk_d123_g1_p1 :
    (genRange 123 1 2 4 5 7 0 25 73 true false
      inv123 [] [] uHalf123 uRest123).all
      (checkClosedBool 123 wList123 (1 :: uHalf123) uAll123) = true := by
  decide +kernel

private lemma chk_d123_g3_p0 :
    (genRange 123 3 2 4 5 7 0 3 73 false true
      (fun _ ↦ 0) [3, 41] ps123 uHalf123 uRest123).all
      (checkClosedBool 123 wList123 (1 :: uHalf123) uAll123) = true := by
  decide +kernel

private lemma prim_closed_d123 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 123 α →
      (∀ i j : Fin 6, α i + α j ≠ 123) → tupleGcd 123 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 123 α := by
  have hU : UnitsHalfSound 123 uHalf123 :=
    s56_unitsHalfSound_of_check 123 uHalf123 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest123, 1 ≤ t ∧ t < 123 ∧ Nat.Coprime t 123 := by decide +kernel
  have hUall : ∀ t ∈ uAll123, Nat.Coprime t 123 :=
    s56_uallCoprime_of_check 123 uAll123 (by decide +kernel)
  have hps : ∀ p ∈ ps123, 2 ≤ p ∧ p ∣ 123 := by decide +kernel
  have hW : ∀ w ∈ wList123, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 123 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList123, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList123) (U := uHalf123)
    (Uall := uAll123) (gs := gs123) (ps := ps123) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs123, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 123 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 24
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv123_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d123_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv123_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d123_g1_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 123 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 123 3 [3, 41] :=
      s56_divsSound_of_check 123 3 [3, 41] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d123_g3_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 129 (K = 0, witness = 0) ---
private def inv129 (x : Nat) : Nat :=
  (bif Nat.ble x 64 then
    (bif Nat.ble x 32 then
      (bif Nat.ble x 16 then
        (bif Nat.ble x 8 then
          (bif Nat.ble x 4 then
            (bif Nat.ble x 2 then
              (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 65)
            else
              (bif Nat.ble x 3 then 0 else 97))
          else
            (bif Nat.ble x 6 then
              (bif Nat.ble x 5 then 26 else 0)
            else
              (bif Nat.ble x 7 then 37 else 113)))
        else
          (bif Nat.ble x 12 then
            (bif Nat.ble x 10 then
              (bif Nat.ble x 9 then 0 else 13)
            else
              (bif Nat.ble x 11 then 47 else 0))
          else
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 10 else 83)
            else
              (bif Nat.ble x 15 then 0 else 121))))
      else
        (bif Nat.ble x 24 then
          (bif Nat.ble x 20 then
            (bif Nat.ble x 18 then
              (bif Nat.ble x 17 then 38 else 0)
            else
              (bif Nat.ble x 19 then 34 else 71))
          else
            (bif Nat.ble x 22 then
              (bif Nat.ble x 21 then 0 else 88)
            else
              (bif Nat.ble x 23 then 101 else 0)))
        else
          (bif Nat.ble x 28 then
            (bif Nat.ble x 26 then
              (bif Nat.ble x 25 then 31 else 5)
            else
              (bif Nat.ble x 27 then 0 else 106))
          else
            (bif Nat.ble x 30 then
              (bif Nat.ble x 29 then 89 else 0)
            else
              (bif Nat.ble x 31 then 25 else 125)))))
    else
      (bif Nat.ble x 48 then
        (bif Nat.ble x 40 then
          (bif Nat.ble x 36 then
            (bif Nat.ble x 34 then
              (bif Nat.ble x 33 then 0 else 19)
            else
              (bif Nat.ble x 35 then 59 else 0))
          else
            (bif Nat.ble x 38 then
              (bif Nat.ble x 37 then 7 else 17)
            else
              (bif Nat.ble x 39 then 0 else 100)))
        else
          (bif Nat.ble x 44 then
            (bif Nat.ble x 42 then
              (bif Nat.ble x 41 then 107 else 0)
            else
              (bif Nat.ble x 43 then 0 else 44))
          else
            (bif Nat.ble x 46 then
              (bif Nat.ble x 45 then 0 else 115)
            else
              (bif Nat.ble x 47 then 11 else 0))))
      else
        (bif Nat.ble x 56 then
          (bif Nat.ble x 52 then
            (bif Nat.ble x 50 then
              (bif Nat.ble x 49 then 79 else 80)
            else
              (bif Nat.ble x 51 then 0 else 67))
          else
            (bif Nat.ble x 54 then
              (bif Nat.ble x 53 then 56 else 0)
            else
              (bif Nat.ble x 55 then 61 else 53)))
        else
          (bif Nat.ble x 60 then
            (bif Nat.ble x 58 then
              (bif Nat.ble x 57 then 0 else 109)
            else
              (bif Nat.ble x 59 then 35 else 0))
          else
            (bif Nat.ble x 62 then
              (bif Nat.ble x 61 then 55 else 77)
            else
              (bif Nat.ble x 63 then 0 else 127))))))
  else
    (bif Nat.ble x 96 then
      (bif Nat.ble x 80 then
        (bif Nat.ble x 72 then
          (bif Nat.ble x 68 then
            (bif Nat.ble x 66 then
              (bif Nat.ble x 65 then 2 else 0)
            else
              (bif Nat.ble x 67 then 52 else 74))
          else
            (bif Nat.ble x 70 then
              (bif Nat.ble x 69 then 0 else 94)
            else
              (bif Nat.ble x 71 then 20 else 0)))
        else
          (bif Nat.ble x 76 then
            (bif Nat.ble x 74 then
              (bif Nat.ble x 73 then 76 else 68)
            else
              (bif Nat.ble x 75 then 0 else 73))
          else
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 62 else 0)
            else
              (bif Nat.ble x 79 then 49 else 50))))
      else
        (bif Nat.ble x 88 then
          (bif Nat.ble x 84 then
            (bif Nat.ble x 82 then
              (bif Nat.ble x 81 then 0 else 118)
            else
              (bif Nat.ble x 83 then 14 else 0))
          else
            (bif Nat.ble x 86 then
              (bif Nat.ble x 85 then 85 else 0)
            else
              (bif Nat.ble x 87 then 0 else 22)))
        else
          (bif Nat.ble x 92 then
            (bif Nat.ble x 90 then
              (bif Nat.ble x 89 then 29 else 0)
            else
              (bif Nat.ble x 91 then 112 else 122))
          else
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 0 else 70)
            else
              (bif Nat.ble x 95 then 110 else 0)))))
    else
      (bif Nat.ble x 112 then
        (bif Nat.ble x 104 then
          (bif Nat.ble x 100 then
            (bif Nat.ble x 98 then
              (bif Nat.ble x 97 then 4 else 104)
            else
              (bif Nat.ble x 99 then 0 else 40))
          else
            (bif Nat.ble x 102 then
              (bif Nat.ble x 101 then 23 else 0)
            else
              (bif Nat.ble x 103 then 124 else 98)))
        else
          (bif Nat.ble x 108 then
            (bif Nat.ble x 106 then
              (bif Nat.ble x 105 then 0 else 28)
            else
              (bif Nat.ble x 107 then 41 else 0))
          else
            (bif Nat.ble x 110 then
              (bif Nat.ble x 109 then 58 else 95)
            else
              (bif Nat.ble x 111 then 0 else 91))))
      else
        (bif Nat.ble x 120 then
          (bif Nat.ble x 116 then
            (bif Nat.ble x 114 then
              (bif Nat.ble x 113 then 8 else 0)
            else
              (bif Nat.ble x 115 then 46 else 119))
          else
            (bif Nat.ble x 118 then
              (bif Nat.ble x 117 then 0 else 82)
            else
              (bif Nat.ble x 119 then 116 else 0)))
        else
          (bif Nat.ble x 124 then
            (bif Nat.ble x 122 then
              (bif Nat.ble x 121 then 16 else 92)
            else
              (bif Nat.ble x 123 then 0 else 103))
          else
            (bif Nat.ble x 126 then
              (bif Nat.ble x 125 then 32 else 0)
            else
              (bif Nat.ble x 127 then 64 else 128)))))))

private lemma inv129_sound : InvSound 129 inv129 :=
  s56_invSound_of_check 129 inv129 (by decide +kernel)

private def uHalf129 : List ℕ := [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26,
    28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62,
    64]
private def uRest129 : List ℕ := [8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31,
    32, 34, 35, 37, 38, 40, 41, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64]
private def uAll129 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25,
    26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61,
    62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 85, 88, 89, 91, 92, 94, 95, 97,
    98, 100, 101, 103, 104, 106, 107, 109, 110, 112, 113, 115, 116, 118, 119, 121, 122, 124, 125,
    127, 128]
private def ps129 : List ℕ := [3, 43]
private def gs129 : List ℕ := [1, 3]
private def wList129 : List Tuple6 := []

private lemma chk_d129_g1_p0 :
    (genRange 129 1 2 4 5 7 2 1 21 true false
      inv129 [] [] uHalf129 uRest129).all
      (checkClosedBool 129 wList129 (1 :: uHalf129) uAll129) = true := by
  decide +kernel

private lemma chk_d129_g1_p1 :
    (genRange 129 1 2 4 5 7 2 22 77 true false
      inv129 [] [] uHalf129 uRest129).all
      (checkClosedBool 129 wList129 (1 :: uHalf129) uAll129) = true := by
  decide +kernel

private lemma chk_d129_g3_p0 :
    (genRange 129 3 2 4 5 7 2 3 76 false true
      (fun _ ↦ 0) [3, 43] ps129 uHalf129 uRest129).all
      (checkClosedBool 129 wList129 (1 :: uHalf129) uAll129) = true := by
  decide +kernel

private lemma prim_closed_d129 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 129 α →
      (∀ i j : Fin 6, α i + α j ≠ 129) → tupleGcd 129 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 129 α := by
  have hU : UnitsHalfSound 129 uHalf129 :=
    s56_unitsHalfSound_of_check 129 uHalf129 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest129, 1 ≤ t ∧ t < 129 ∧ Nat.Coprime t 129 := by decide +kernel
  have hUall : ∀ t ∈ uAll129, Nat.Coprime t 129 :=
    s56_uallCoprime_of_check 129 uAll129 (by decide +kernel)
  have hps : ∀ p ∈ ps129, 2 ≤ p ∧ p ∣ 129 := by decide +kernel
  have hW : ∀ w ∈ wList129, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 129 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList129, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList129) (U := uHalf129)
    (Uall := uAll129) (gs := gs129) (ps := ps129) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs129, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 129 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 21
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
        (fun _ ↦ ⟨rfl, inv129_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d129_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun _ ↦ ⟨rfl, inv129_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d129_g1_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 129 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 129 3 [3, 43] :=
      s56_divsSound_of_check 129 3 [3, 43] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, by decide, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d129_g3_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 132 (K = 1, witness = 30) ---
private def inv132 (x : Nat) : Nat :=
  (bif Nat.ble x 65 then
    (bif Nat.ble x 32 then
      (bif Nat.ble x 16 then
        (bif Nat.ble x 8 then
          (bif Nat.ble x 4 then
            (bif Nat.ble x 2 then
              (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
            else
              (bif Nat.ble x 3 then 0 else 0))
          else
            (bif Nat.ble x 6 then
              (bif Nat.ble x 5 then 53 else 0)
            else
              (bif Nat.ble x 7 then 19 else 0)))
        else
          (bif Nat.ble x 12 then
            (bif Nat.ble x 10 then
              (bif Nat.ble x 9 then 0 else 0)
            else
              (bif Nat.ble x 11 then 0 else 0))
          else
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 61 else 0)
            else
              (bif Nat.ble x 15 then 0 else 0))))
      else
        (bif Nat.ble x 24 then
          (bif Nat.ble x 20 then
            (bif Nat.ble x 18 then
              (bif Nat.ble x 17 then 101 else 0)
            else
              (bif Nat.ble x 19 then 7 else 0))
          else
            (bif Nat.ble x 22 then
              (bif Nat.ble x 21 then 0 else 0)
            else
              (bif Nat.ble x 23 then 23 else 0)))
        else
          (bif Nat.ble x 28 then
            (bif Nat.ble x 26 then
              (bif Nat.ble x 25 then 37 else 0)
            else
              (bif Nat.ble x 27 then 0 else 0))
          else
            (bif Nat.ble x 30 then
              (bif Nat.ble x 29 then 41 else 0)
            else
              (bif Nat.ble x 31 then 115 else 0)))))
    else
      (bif Nat.ble x 49 then
        (bif Nat.ble x 41 then
          (bif Nat.ble x 37 then
            (bif Nat.ble x 35 then
              (bif Nat.ble x 34 then (bif Nat.ble x 33 then 0 else 0) else 83)
            else
              (bif Nat.ble x 36 then 0 else 25))
          else
            (bif Nat.ble x 39 then
              (bif Nat.ble x 38 then 0 else 0)
            else
              (bif Nat.ble x 40 then 0 else 29)))
        else
          (bif Nat.ble x 45 then
            (bif Nat.ble x 43 then
              (bif Nat.ble x 42 then 0 else 43)
            else
              (bif Nat.ble x 44 then 0 else 0))
          else
            (bif Nat.ble x 47 then
              (bif Nat.ble x 46 then 0 else 59)
            else
              (bif Nat.ble x 48 then 0 else 97))))
      else
        (bif Nat.ble x 57 then
          (bif Nat.ble x 53 then
            (bif Nat.ble x 51 then
              (bif Nat.ble x 50 then 0 else 0)
            else
              (bif Nat.ble x 52 then 0 else 5))
          else
            (bif Nat.ble x 55 then
              (bif Nat.ble x 54 then 0 else 0)
            else
              (bif Nat.ble x 56 then 0 else 0)))
        else
          (bif Nat.ble x 61 then
            (bif Nat.ble x 59 then
              (bif Nat.ble x 58 then 0 else 47)
            else
              (bif Nat.ble x 60 then 0 else 13))
          else
            (bif Nat.ble x 63 then
              (bif Nat.ble x 62 then 0 else 0)
            else
              (bif Nat.ble x 64 then 0 else 65))))))
  else
    (bif Nat.ble x 98 then
      (bif Nat.ble x 82 then
        (bif Nat.ble x 74 then
          (bif Nat.ble x 70 then
            (bif Nat.ble x 68 then
              (bif Nat.ble x 67 then (bif Nat.ble x 66 then 0 else 67) else 0)
            else
              (bif Nat.ble x 69 then 0 else 0))
          else
            (bif Nat.ble x 72 then
              (bif Nat.ble x 71 then 119 else 0)
            else
              (bif Nat.ble x 73 then 85 else 0)))
        else
          (bif Nat.ble x 78 then
            (bif Nat.ble x 76 then
              (bif Nat.ble x 75 then 0 else 0)
            else
              (bif Nat.ble x 77 then 0 else 0))
          else
            (bif Nat.ble x 80 then
              (bif Nat.ble x 79 then 127 else 0)
            else
              (bif Nat.ble x 81 then 0 else 0))))
      else
        (bif Nat.ble x 90 then
          (bif Nat.ble x 86 then
            (bif Nat.ble x 84 then
              (bif Nat.ble x 83 then 35 else 0)
            else
              (bif Nat.ble x 85 then 73 else 0))
          else
            (bif Nat.ble x 88 then
              (bif Nat.ble x 87 then 0 else 0)
            else
              (bif Nat.ble x 89 then 89 else 0)))
        else
          (bif Nat.ble x 94 then
            (bif Nat.ble x 92 then
              (bif Nat.ble x 91 then 103 else 0)
            else
              (bif Nat.ble x 93 then 0 else 0))
          else
            (bif Nat.ble x 96 then
              (bif Nat.ble x 95 then 107 else 0)
            else
              (bif Nat.ble x 97 then 49 else 0)))))
    else
      (bif Nat.ble x 115 then
        (bif Nat.ble x 107 then
          (bif Nat.ble x 103 then
            (bif Nat.ble x 101 then
              (bif Nat.ble x 100 then (bif Nat.ble x 99 then 0 else 0) else 17)
            else
              (bif Nat.ble x 102 then 0 else 91))
          else
            (bif Nat.ble x 105 then
              (bif Nat.ble x 104 then 0 else 0)
            else
              (bif Nat.ble x 106 then 0 else 95)))
        else
          (bif Nat.ble x 111 then
            (bif Nat.ble x 109 then
              (bif Nat.ble x 108 then 0 else 109)
            else
              (bif Nat.ble x 110 then 0 else 0))
          else
            (bif Nat.ble x 113 then
              (bif Nat.ble x 112 then 0 else 125)
            else
              (bif Nat.ble x 114 then 0 else 31))))
      else
        (bif Nat.ble x 123 then
          (bif Nat.ble x 119 then
            (bif Nat.ble x 117 then
              (bif Nat.ble x 116 then 0 else 0)
            else
              (bif Nat.ble x 118 then 0 else 71))
          else
            (bif Nat.ble x 121 then
              (bif Nat.ble x 120 then 0 else 0)
            else
              (bif Nat.ble x 122 then 0 else 0)))
        else
          (bif Nat.ble x 127 then
            (bif Nat.ble x 125 then
              (bif Nat.ble x 124 then 0 else 113)
            else
              (bif Nat.ble x 126 then 0 else 79))
          else
            (bif Nat.ble x 129 then
              (bif Nat.ble x 128 then 0 else 0)
            else
              (bif Nat.ble x 130 then 0 else 131)))))))

private lemma inv132_sound : InvSound 132 inv132 :=
  s56_invSound_of_check 132 inv132 (by decide +kernel)

private def uHalf132 : List ℕ := [5, 7, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53,
    59, 61, 65]
private def uRest132 : List ℕ := [19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 59, 61, 65]
private def uAll132 : List ℕ := [1, 5, 7, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53,
    59, 61, 65, 67, 71, 73, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 125,
    127, 131]
private def ps132 : List ℕ := [2, 3, 11]
private def gs132 : List ℕ := [1, 2, 3, 4, 6, 11, 12]
private def wList132 : List Tuple6 := [
    (1, 6, 21, 109, 129, 130),
    (1, 16, 67, 88, 100, 124),
    (1, 20, 67, 90, 92, 126),
    (1, 21, 46, 90, 109, 129),
    (1, 21, 69, 86, 89, 130),
    (1, 21, 69, 89, 90, 126),
    (1, 23, 67, 89, 90, 126),
    (1, 25, 67, 88, 91, 124),
    (1, 33, 50, 67, 121, 124),
    (1, 33, 67, 74, 100, 121),
    (1, 34, 67, 70, 100, 124),
    (1, 44, 50, 67, 110, 124),
    (1, 44, 67, 74, 100, 110),
    (1, 45, 46, 67, 111, 126),
    (1, 46, 48, 67, 108, 126),
    (1, 46, 63, 67, 90, 129),
    (1, 46, 67, 72, 90, 120),
    (1, 50, 67, 74, 88, 116),
    (2, 16, 33, 100, 121, 124),
    (2, 20, 27, 93, 126, 128),
    (2, 20, 45, 92, 111, 126),
    (2, 20, 54, 63, 128, 129),
    (2, 20, 63, 90, 92, 129),
    (2, 33, 50, 62, 121, 128),
    (2, 39, 68, 90, 92, 105),
    (2, 45, 46, 63, 111, 129),
    (2, 45, 46, 72, 111, 120),
    (2, 45, 68, 78, 92, 111),
    (2, 46, 48, 63, 108, 129),
    (3, 39, 68, 69, 105, 112)]

private lemma chk_d132_g1_p0 :
    (genRange 132 1 5 7 13 17 1 1 9 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p1 :
    (genRange 132 1 5 7 13 17 1 10 15 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p2 :
    (genRange 132 1 5 7 13 17 1 16 23 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p3 :
    (genRange 132 1 5 7 13 17 1 24 31 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p4 :
    (genRange 132 1 5 7 13 17 1 32 43 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p5 :
    (genRange 132 1 5 7 13 17 1 44 62 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g1_p6 :
    (genRange 132 1 5 7 13 17 1 63 79 true false
      inv132 [] [] uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g2_p0 :
    (genRange 132 2 5 7 13 17 1 2 14 false true
      (fun _ ↦ 0) [2, 3, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g2_p1 :
    (genRange 132 2 5 7 13 17 1 15 26 false true
      (fun _ ↦ 0) [2, 3, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g2_p2 :
    (genRange 132 2 5 7 13 17 1 27 39 false true
      (fun _ ↦ 0) [2, 3, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g2_p3 :
    (genRange 132 2 5 7 13 17 1 40 61 false true
      (fun _ ↦ 0) [2, 3, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g2_p4 :
    (genRange 132 2 5 7 13 17 1 62 78 false true
      (fun _ ↦ 0) [2, 3, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g3_p0 :
    (genRange 132 3 5 7 13 17 1 3 26 false true
      (fun _ ↦ 0) [3, 4, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g3_p1 :
    (genRange 132 3 5 7 13 17 1 27 78 false true
      (fun _ ↦ 0) [3, 4, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g4_p0 :
    (genRange 132 4 5 7 13 17 1 4 51 false true
      (fun _ ↦ 0) [4, 6, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g4_p1 :
    (genRange 132 4 5 7 13 17 1 52 78 false true
      (fun _ ↦ 0) [4, 6, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g6_p0 :
    (genRange 132 6 5 7 13 17 1 6 78 false true
      (fun _ ↦ 0) [6, 11] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g11_p0 :
    (genRange 132 11 5 7 13 17 1 11 77 false true
      (fun _ ↦ 0) [11, 12] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma chk_d132_g12_p0 :
    (genRange 132 12 5 7 13 17 1 12 76 false true
      (fun _ ↦ 0) [12, 22, 33] ps132 uHalf132 uRest132).all
      (checkClosedBool 132 wList132 (1 :: uHalf132) uAll132) = true := by
  decide +kernel

private lemma prim_closed_d132 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 132 α →
      (∀ i j : Fin 6, α i + α j ≠ 132) → tupleGcd 132 α = 1 →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 132 α := by
  have hU : UnitsHalfSound 132 uHalf132 :=
    s56_unitsHalfSound_of_check 132 uHalf132 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest132, 1 ≤ t ∧ t < 132 ∧ Nat.Coprime t 132 := by decide +kernel
  have hUall : ∀ t ∈ uAll132, Nat.Coprime t 132 :=
    s56_uallCoprime_of_check 132 uAll132 (by decide +kernel)
  have hps : ∀ p ∈ ps132, 2 ≤ p ∧ p ∣ 132 := by decide +kernel
  have hW : ∀ w ∈ wList132, ∃ k ≤ 1,
      ClosesToPure33ByTwoPairSteps k 132 (toFin6 w) := by
    intro w hw
    simp only [wList132, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 21, 65, 66, 109, 129]) (v := ![1, 130, 66, 67])
        (c₁ := 66) (c₂ := 67) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 16, 66, 88, 100, 124]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 20, 66, 90, 92, 126]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![21, 43, 46, 87, 90, 109]) (v := ![1, 129, 45, 89])
        (c₁ := 45) (c₂ := 89) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![21, 65, 66, 69, 86, 89]) (v := ![1, 130, 66, 67])
        (c₁ := 66) (c₂ := 67) (S₁ := {0, 1, 3})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![3, 21, 69, 87, 90, 126]) (v := ![1, 89, 45, 129])
        (c₁ := 45) (c₂ := 129) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 23, 66, 89, 90, 126]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 4, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 25, 66, 88, 91, 124]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 33, 50, 66, 121, 124]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 33, 66, 74, 100, 121]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 34, 66, 70, 100, 124]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 44, 50, 66, 110, 124]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 44, 66, 74, 100, 110]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 45, 46, 66, 111, 126]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 46, 48, 66, 108, 126]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 1, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 46, 63, 66, 90, 129]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 46, 66, 72, 90, 120]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 50, 66, 74, 88, 116]) (v := ![1, 67, 66, 130])
        (c₁ := 66) (c₂ := 130) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![16, 33, 44, 58, 121, 124]) (v := ![2, 100, 74, 88])
        (c₁ := 74) (c₂ := 88) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![20, 27, 64, 66, 93, 126]) (v := ![2, 128, 66, 68])
        (c₁ := 66) (c₂ := 68) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![20, 42, 45, 86, 92, 111]) (v := ![2, 126, 46, 90])
        (c₁ := 46) (c₂ := 90) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![20, 54, 63, 64, 66, 129]) (v := ![2, 128, 66, 68])
        (c₁ := 66) (c₂ := 68) (S₁ := {0, 1, 3})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 20, 63, 86, 92, 129]) (v := ![2, 90, 46, 126])
        (c₁ := 46) (c₂ := 126) (S₁ := {0, 2, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![8, 33, 44, 62, 121, 128]) (v := ![2, 50, 88, 124])
        (c₁ := 88) (c₂ := 124) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![4, 39, 66, 90, 92, 105]) (v := ![2, 68, 66, 128])
        (c₁ := 66) (c₂ := 128) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 42, 45, 63, 111, 129]) (v := ![2, 46, 90, 126])
        (c₁ := 90) (c₂ := 126) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 42, 45, 72, 111, 120]) (v := ![2, 46, 90, 126])
        (c₁ := 90) (c₂ := 126) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![4, 45, 66, 78, 92, 111]) (v := ![2, 68, 66, 128])
        (c₁ := 66) (c₂ := 128) (S₁ := {0, 3, 4})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 42, 48, 63, 108, 129]) (v := ![2, 46, 90, 126])
        (c₁ := 90) (c₂ := 126) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![6, 39, 66, 68, 105, 112]) (v := ![3, 69, 66, 126])
        (c₁ := 66) (c₂ := 126) (S₁ := {0, 3, 5})
        (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_universal_closure_of_split (W := wList132) (U := uHalf132)
    (Uall := uAll132) (gs := gs132) (ps := ps132) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs132, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0 | hg0 | hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 9
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    by_cases hc1 : α 1 ≤ 15
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p1
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc1)
    by_cases hc2 : α 1 ≤ 23
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p2
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc2)
    by_cases hc3 : α 1 ≤ 31
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p3
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc3)
    by_cases hc4 : α 1 ≤ 43
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p4
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc4)
    by_cases hc5 : α 1 ≤ 62
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p5
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc5)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun _ ↦ ⟨rfl, inv132_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d132_g1_p6
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 2 [2, 3, 11] :=
      s56_divsSound_of_check 132 2 [2, 3, 11] (by decide +kernel)
    by_cases hc0 : α 1 ≤ 14
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g2_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    by_cases hc1 : α 1 ≤ 26
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g2_p1
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc1)
    by_cases hc2 : α 1 ≤ 39
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g2_p2
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc2)
    by_cases hc3 : α 1 ≤ 61
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g2_p3
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc3)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g2_p4
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 3 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 3 [3, 4, 11] :=
      s56_divsSound_of_check 132 3 [3, 4, 11] (by decide +kernel)
    by_cases hc0 : α 1 ≤ 26
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g3_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g3_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 4 [4, 6, 11] :=
      s56_divsSound_of_check 132 4 [4, 6, 11] (by decide +kernel)
    by_cases hc0 : α 1 ≤ 51
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d132_g4_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g4_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 6 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 6 [6, 11] :=
      s56_divsSound_of_check 132 6 [6, 11] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g6_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 11 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 11 [11, 12] :=
      s56_divsSound_of_check 132 11 [11, 12] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g11_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 12 ≤ Nat.gcd (α i) 132 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 132 12 [12, 22, 33] :=
      s56_divsSound_of_check 132 12 [12, 22, 33] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d132_g12_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 133 (K = 0, witness = 0) ---
private def inv133 (x : Nat) : Nat :=
  (bif Nat.ble x 66 then
    (bif Nat.ble x 33 then
      (bif Nat.ble x 16 then
        (bif Nat.ble x 8 then
          (bif Nat.ble x 4 then
            (bif Nat.ble x 2 then
              (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 67)
            else
              (bif Nat.ble x 3 then 89 else 100))
          else
            (bif Nat.ble x 6 then
              (bif Nat.ble x 5 then 80 else 111)
            else
              (bif Nat.ble x 7 then 0 else 50)))
        else
          (bif Nat.ble x 12 then
            (bif Nat.ble x 10 then
              (bif Nat.ble x 9 then 74 else 40)
            else
              (bif Nat.ble x 11 then 121 else 122))
          else
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 41 else 0)
            else
              (bif Nat.ble x 15 then 71 else 25))))
      else
        (bif Nat.ble x 25 then
          (bif Nat.ble x 21 then
            (bif Nat.ble x 19 then
              (bif Nat.ble x 18 then (bif Nat.ble x 17 then 47 else 37) else 0)
            else
              (bif Nat.ble x 20 then 20 else 0))
          else
            (bif Nat.ble x 23 then
              (bif Nat.ble x 22 then 127 else 81)
            else
              (bif Nat.ble x 24 then 61 else 16)))
        else
          (bif Nat.ble x 29 then
            (bif Nat.ble x 27 then
              (bif Nat.ble x 26 then 87 else 69)
            else
              (bif Nat.ble x 28 then 0 else 78))
          else
            (bif Nat.ble x 31 then
              (bif Nat.ble x 30 then 102 else 103)
            else
              (bif Nat.ble x 32 then 79 else 129)))))
    else
      (bif Nat.ble x 50 then
        (bif Nat.ble x 42 then
          (bif Nat.ble x 38 then
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then (bif Nat.ble x 34 then 90 else 0) else 85)
            else
              (bif Nat.ble x 37 then 18 else 0))
          else
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 58 else 10)
            else
              (bif Nat.ble x 41 then 13 else 0)))
        else
          (bif Nat.ble x 46 then
            (bif Nat.ble x 44 then
              (bif Nat.ble x 43 then 99 else 130)
            else
              (bif Nat.ble x 45 then 68 else 107))
          else
            (bif Nat.ble x 48 then
              (bif Nat.ble x 47 then 17 else 97)
            else
              (bif Nat.ble x 49 then 0 else 8))))
      else
        (bif Nat.ble x 58 then
          (bif Nat.ble x 54 then
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 60 else 110)
            else
              (bif Nat.ble x 53 then 128 else 101))
          else
            (bif Nat.ble x 56 then
              (bif Nat.ble x 55 then 104 else 0)
            else
              (bif Nat.ble x 57 then 0 else 39)))
        else
          (bif Nat.ble x 62 then
            (bif Nat.ble x 60 then
              (bif Nat.ble x 59 then 124 else 51)
            else
              (bif Nat.ble x 61 then 24 else 118))
          else
            (bif Nat.ble x 64 then
              (bif Nat.ble x 63 then 0 else 106)
            else
              (bif Nat.ble x 65 then 88 else 131))))))
  else
    (bif Nat.ble x 99 then
      (bif Nat.ble x 83 then
        (bif Nat.ble x 75 then
          (bif Nat.ble x 71 then
            (bif Nat.ble x 69 then
              (bif Nat.ble x 68 then (bif Nat.ble x 67 then 2 else 45) else 27)
            else
              (bif Nat.ble x 70 then 0 else 15))
          else
            (bif Nat.ble x 73 then
              (bif Nat.ble x 72 then 109 else 82)
            else
              (bif Nat.ble x 74 then 9 else 94)))
        else
          (bif Nat.ble x 79 then
            (bif Nat.ble x 77 then
              (bif Nat.ble x 76 then 0 else 0)
            else
              (bif Nat.ble x 78 then 29 else 32))
          else
            (bif Nat.ble x 81 then
              (bif Nat.ble x 80 then 5 else 23)
            else
              (bif Nat.ble x 82 then 73 else 125))))
      else
        (bif Nat.ble x 91 then
          (bif Nat.ble x 87 then
            (bif Nat.ble x 85 then
              (bif Nat.ble x 84 then 0 else 36)
            else
              (bif Nat.ble x 86 then 116 else 26))
          else
            (bif Nat.ble x 89 then
              (bif Nat.ble x 88 then 65 else 3)
            else
              (bif Nat.ble x 90 then 34 else 0)))
        else
          (bif Nat.ble x 95 then
            (bif Nat.ble x 93 then
              (bif Nat.ble x 92 then 120 else 123)
            else
              (bif Nat.ble x 94 then 75 else 0))
          else
            (bif Nat.ble x 97 then
              (bif Nat.ble x 96 then 115 else 48)
            else
              (bif Nat.ble x 98 then 0 else 43)))))
    else
      (bif Nat.ble x 116 then
        (bif Nat.ble x 108 then
          (bif Nat.ble x 104 then
            (bif Nat.ble x 102 then
              (bif Nat.ble x 101 then (bif Nat.ble x 100 then 4 else 54) else 30)
            else
              (bif Nat.ble x 103 then 31 else 55))
          else
            (bif Nat.ble x 106 then
              (bif Nat.ble x 105 then 0 else 64)
            else
              (bif Nat.ble x 107 then 46 else 117)))
        else
          (bif Nat.ble x 112 then
            (bif Nat.ble x 110 then
              (bif Nat.ble x 109 then 72 else 52)
            else
              (bif Nat.ble x 111 then 6 else 0))
          else
            (bif Nat.ble x 114 then
              (bif Nat.ble x 113 then 113 else 0)
            else
              (bif Nat.ble x 115 then 96 else 86))))
      else
        (bif Nat.ble x 124 then
          (bif Nat.ble x 120 then
            (bif Nat.ble x 118 then
              (bif Nat.ble x 117 then 108 else 62)
            else
              (bif Nat.ble x 119 then 0 else 92))
          else
            (bif Nat.ble x 122 then
              (bif Nat.ble x 121 then 11 else 12)
            else
              (bif Nat.ble x 123 then 93 else 59)))
        else
          (bif Nat.ble x 128 then
            (bif Nat.ble x 126 then
              (bif Nat.ble x 125 then 83 else 0)
            else
              (bif Nat.ble x 127 then 22 else 53))
          else
            (bif Nat.ble x 130 then
              (bif Nat.ble x 129 then 33 else 44)
            else
              (bif Nat.ble x 131 then 66 else 132)))))))

private lemma inv133_sound : InvSound 133 inv133 :=
  s56_invSound_of_check 133 inv133 (by decide +kernel)

private def uHalf133 : List ℕ := [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22,
    23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50,
    51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 64, 65, 66]
private def uRest133 : List ℕ := [6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25,
    26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53,
    54, 55, 58, 59, 60, 61, 62, 64, 65, 66]
private def uAll133 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22,
    23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50,
    51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 78, 79,
    80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 106,
    107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128,
    129, 130, 131, 132]
private def ps133 : List ℕ := [7, 19]
private def gs133 : List ℕ := [1, 7]
private def wList133 : List Tuple6 := []

private lemma chk_d133_g1_p0 :
    (genRange 133 1 2 3 4 5 0 1 23 true false
      inv133 [] [] uHalf133 uRest133).all
      (checkClosedBool 133 wList133 (1 :: uHalf133) uAll133) = true := by
  decide +kernel

private lemma chk_d133_g1_p1 :
    (genRange 133 1 2 3 4 5 0 24 79 true false
      inv133 [] [] uHalf133 uRest133).all
      (checkClosedBool 133 wList133 (1 :: uHalf133) uAll133) = true := by
  decide +kernel

private lemma chk_d133_g7_p0 :
    (genRange 133 7 2 3 4 5 0 7 78 false true
      (fun _ ↦ 0) [7, 19] ps133 uHalf133 uRest133).all
      (checkClosedBool 133 wList133 (1 :: uHalf133) uAll133) = true := by
  decide +kernel

private lemma prim_closed_d133 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 133 α →
      (∀ i j : Fin 6, α i + α j ≠ 133) → tupleGcd 133 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 133 α := by
  have hU : UnitsHalfSound 133 uHalf133 :=
    s56_unitsHalfSound_of_check 133 uHalf133 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest133, 1 ≤ t ∧ t < 133 ∧ Nat.Coprime t 133 := by decide +kernel
  have hUall : ∀ t ∈ uAll133, Nat.Coprime t 133 :=
    s56_uallCoprime_of_check 133 uAll133 (by decide +kernel)
  have hps : ∀ p ∈ ps133, 2 ≤ p ∧ p ∣ 133 := by decide +kernel
  have hW : ∀ w ∈ wList133, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 133 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList133, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList133) (U := uHalf133)
    (Uall := uAll133) (gs := gs133) (ps := ps133) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs133, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 133 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 23
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv133_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d133_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv133_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d133_g1_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 7 ≤ Nat.gcd (α i) 133 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 133 7 [7, 19] :=
      s56_divsSound_of_check 133 7 [7, 19] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d133_g7_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

-- --- Divisor d = 134 (K = 0, witness = 0) ---
private def inv134 (x : Nat) : Nat :=
  (bif Nat.ble x 66 then
    (bif Nat.ble x 33 then
      (bif Nat.ble x 16 then
        (bif Nat.ble x 8 then
          (bif Nat.ble x 4 then
            (bif Nat.ble x 2 then
              (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
            else
              (bif Nat.ble x 3 then 45 else 0))
          else
            (bif Nat.ble x 6 then
              (bif Nat.ble x 5 then 27 else 0)
            else
              (bif Nat.ble x 7 then 115 else 0)))
        else
          (bif Nat.ble x 12 then
            (bif Nat.ble x 10 then
              (bif Nat.ble x 9 then 15 else 0)
            else
              (bif Nat.ble x 11 then 61 else 0))
          else
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 31 else 0)
            else
              (bif Nat.ble x 15 then 9 else 0))))
      else
        (bif Nat.ble x 25 then
          (bif Nat.ble x 21 then
            (bif Nat.ble x 19 then
              (bif Nat.ble x 18 then (bif Nat.ble x 17 then 71 else 0) else 127)
            else
              (bif Nat.ble x 20 then 0 else 83))
          else
            (bif Nat.ble x 23 then
              (bif Nat.ble x 22 then 0 else 35)
            else
              (bif Nat.ble x 24 then 0 else 59)))
        else
          (bif Nat.ble x 29 then
            (bif Nat.ble x 27 then
              (bif Nat.ble x 26 then 0 else 5)
            else
              (bif Nat.ble x 28 then 0 else 37))
          else
            (bif Nat.ble x 31 then
              (bif Nat.ble x 30 then 0 else 13)
            else
              (bif Nat.ble x 32 then 0 else 65)))))
    else
      (bif Nat.ble x 50 then
        (bif Nat.ble x 42 then
          (bif Nat.ble x 38 then
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then (bif Nat.ble x 34 then 0 else 23) else 0)
            else
              (bif Nat.ble x 37 then 29 else 0))
          else
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 55 else 0)
            else
              (bif Nat.ble x 41 then 85 else 0)))
        else
          (bif Nat.ble x 46 then
            (bif Nat.ble x 44 then
              (bif Nat.ble x 43 then 53 else 0)
            else
              (bif Nat.ble x 45 then 3 else 0))
          else
            (bif Nat.ble x 48 then
              (bif Nat.ble x 47 then 77 else 0)
            else
              (bif Nat.ble x 49 then 93 else 0))))
      else
        (bif Nat.ble x 58 then
          (bif Nat.ble x 54 then
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 113 else 0)
            else
              (bif Nat.ble x 53 then 43 else 0))
          else
            (bif Nat.ble x 56 then
              (bif Nat.ble x 55 then 39 else 0)
            else
              (bif Nat.ble x 57 then 87 else 0)))
        else
          (bif Nat.ble x 62 then
            (bif Nat.ble x 60 then
              (bif Nat.ble x 59 then 25 else 0)
            else
              (bif Nat.ble x 61 then 11 else 0))
          else
            (bif Nat.ble x 64 then
              (bif Nat.ble x 63 then 117 else 0)
            else
              (bif Nat.ble x 65 then 33 else 0))))))
  else
    (bif Nat.ble x 100 then
      (bif Nat.ble x 83 then
        (bif Nat.ble x 75 then
          (bif Nat.ble x 71 then
            (bif Nat.ble x 69 then
              (bif Nat.ble x 68 then (bif Nat.ble x 67 then 0 else 0) else 101)
            else
              (bif Nat.ble x 70 then 0 else 17))
          else
            (bif Nat.ble x 73 then
              (bif Nat.ble x 72 then 0 else 123)
            else
              (bif Nat.ble x 74 then 0 else 109)))
        else
          (bif Nat.ble x 79 then
            (bif Nat.ble x 77 then
              (bif Nat.ble x 76 then 0 else 47)
            else
              (bif Nat.ble x 78 then 0 else 95))
          else
            (bif Nat.ble x 81 then
              (bif Nat.ble x 80 then 0 else 91)
            else
              (bif Nat.ble x 82 then 0 else 21))))
      else
        (bif Nat.ble x 92 then
          (bif Nat.ble x 88 then
            (bif Nat.ble x 86 then
              (bif Nat.ble x 85 then (bif Nat.ble x 84 then 0 else 41) else 0)
            else
              (bif Nat.ble x 87 then 57 else 0))
          else
            (bif Nat.ble x 90 then
              (bif Nat.ble x 89 then 131 else 0)
            else
              (bif Nat.ble x 91 then 81 else 0)))
        else
          (bif Nat.ble x 96 then
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 49 else 0)
            else
              (bif Nat.ble x 95 then 79 else 0))
          else
            (bif Nat.ble x 98 then
              (bif Nat.ble x 97 then 105 else 0)
            else
              (bif Nat.ble x 99 then 111 else 0)))))
    else
      (bif Nat.ble x 117 then
        (bif Nat.ble x 109 then
          (bif Nat.ble x 105 then
            (bif Nat.ble x 103 then
              (bif Nat.ble x 102 then (bif Nat.ble x 101 then 69 else 0) else 121)
            else
              (bif Nat.ble x 104 then 0 else 97))
          else
            (bif Nat.ble x 107 then
              (bif Nat.ble x 106 then 0 else 129)
            else
              (bif Nat.ble x 108 then 0 else 75)))
        else
          (bif Nat.ble x 113 then
            (bif Nat.ble x 111 then
              (bif Nat.ble x 110 then 0 else 99)
            else
              (bif Nat.ble x 112 then 0 else 51))
          else
            (bif Nat.ble x 115 then
              (bif Nat.ble x 114 then 0 else 7)
            else
              (bif Nat.ble x 116 then 0 else 63))))
      else
        (bif Nat.ble x 125 then
          (bif Nat.ble x 121 then
            (bif Nat.ble x 119 then
              (bif Nat.ble x 118 then 0 else 125)
            else
              (bif Nat.ble x 120 then 0 else 103))
          else
            (bif Nat.ble x 123 then
              (bif Nat.ble x 122 then 0 else 73)
            else
              (bif Nat.ble x 124 then 0 else 119)))
        else
          (bif Nat.ble x 129 then
            (bif Nat.ble x 127 then
              (bif Nat.ble x 126 then 0 else 19)
            else
              (bif Nat.ble x 128 then 0 else 107))
          else
            (bif Nat.ble x 131 then
              (bif Nat.ble x 130 then 0 else 89)
            else
              (bif Nat.ble x 132 then 0 else 133)))))))

private lemma inv134_sound : InvSound 134 inv134 :=
  s56_invSound_of_check 134 inv134 (by decide +kernel)

private def uHalf134 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65]
private def uRest134 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65]
private def uAll134 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121,
    123, 125, 127, 129, 131, 133]
private def ps134 : List ℕ := [2, 67]
private def gs134 : List ℕ := [1, 2]
private def wList134 : List Tuple6 := []

private lemma chk_d134_g1_p0 :
    (genRange 134 1 3 5 7 9 0 1 15 true false
      inv134 [] [] uHalf134 uRest134).all
      (checkClosedBool 134 wList134 (1 :: uHalf134) uAll134) = true := by
  decide +kernel

private lemma chk_d134_g1_p1 :
    (genRange 134 1 3 5 7 9 0 16 29 true false
      inv134 [] [] uHalf134 uRest134).all
      (checkClosedBool 134 wList134 (1 :: uHalf134) uAll134) = true := by
  decide +kernel

private lemma chk_d134_g1_p2 :
    (genRange 134 1 3 5 7 9 0 30 80 true false
      inv134 [] [] uHalf134 uRest134).all
      (checkClosedBool 134 wList134 (1 :: uHalf134) uAll134) = true := by
  decide +kernel

private lemma chk_d134_g2_p0 :
    (genRange 134 2 3 5 7 9 0 2 47 false true
      (fun _ ↦ 0) [2, 67] ps134 uHalf134 uRest134).all
      (checkClosedBool 134 wList134 (1 :: uHalf134) uAll134) = true := by
  decide +kernel

private lemma chk_d134_g2_p1 :
    (genRange 134 2 3 5 7 9 0 48 80 false true
      (fun _ ↦ 0) [2, 67] ps134 uHalf134 uRest134).all
      (checkClosedBool 134 wList134 (1 :: uHalf134) uAll134) = true := by
  decide +kernel

private lemma prim_closed_d134 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 134 α →
      (∀ i j : Fin 6, α i + α j ≠ 134) → tupleGcd 134 α = 1 →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 134 α := by
  have hU : UnitsHalfSound 134 uHalf134 :=
    s56_unitsHalfSound_of_check 134 uHalf134 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest134, 1 ≤ t ∧ t < 134 ∧ Nat.Coprime t 134 := by decide +kernel
  have hUall : ∀ t ∈ uAll134, Nat.Coprime t 134 :=
    s56_uallCoprime_of_check 134 uAll134 (by decide +kernel)
  have hps : ∀ p ∈ ps134, 2 ≤ p ∧ p ∣ 134 := by decide +kernel
  have hW : ∀ w ∈ wList134, ∃ k ≤ 0,
      ClosesToPure33ByTwoPairSteps k 134 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList134, List.not_mem_nil] at hw
  refine s56_primitive_universal_closure_of_split (W := wList134) (U := uHalf134)
    (Uall := uAll134) (gs := gs134) (ps := ps134) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs134, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 134 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 15
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv134_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d134_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    by_cases hc1 : α 1 ≤ 29
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv134_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d134_g1_p1
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc1)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv134_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d134_g1_p2
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 134 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 134 2 [2, 67] :=
      s56_divsSound_of_check 134 2 [2, 67] (by decide +kernel)
    by_cases hc0 : α 1 ≤ 47
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d134_g2_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d134_g2_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)

-- --- Divisor d = 136 (K = 1, witness = 1) ---
private def inv136 (x : Nat) : Nat :=
  (bif Nat.ble x 67 then
    (bif Nat.ble x 33 then
      (bif Nat.ble x 16 then
        (bif Nat.ble x 8 then
          (bif Nat.ble x 4 then
            (bif Nat.ble x 2 then
              (bif Nat.ble x 1 then (bif Nat.ble x 0 then 0 else 1) else 0)
            else
              (bif Nat.ble x 3 then 91 else 0))
          else
            (bif Nat.ble x 6 then
              (bif Nat.ble x 5 then 109 else 0)
            else
              (bif Nat.ble x 7 then 39 else 0)))
        else
          (bif Nat.ble x 12 then
            (bif Nat.ble x 10 then
              (bif Nat.ble x 9 then 121 else 0)
            else
              (bif Nat.ble x 11 then 99 else 0))
          else
            (bif Nat.ble x 14 then
              (bif Nat.ble x 13 then 21 else 0)
            else
              (bif Nat.ble x 15 then 127 else 0))))
      else
        (bif Nat.ble x 25 then
          (bif Nat.ble x 21 then
            (bif Nat.ble x 19 then
              (bif Nat.ble x 18 then (bif Nat.ble x 17 then 0 else 0) else 43)
            else
              (bif Nat.ble x 20 then 0 else 13))
          else
            (bif Nat.ble x 23 then
              (bif Nat.ble x 22 then 0 else 71)
            else
              (bif Nat.ble x 24 then 0 else 49)))
        else
          (bif Nat.ble x 29 then
            (bif Nat.ble x 27 then
              (bif Nat.ble x 26 then 0 else 131)
            else
              (bif Nat.ble x 28 then 0 else 61))
          else
            (bif Nat.ble x 31 then
              (bif Nat.ble x 30 then 0 else 79)
            else
              (bif Nat.ble x 32 then 0 else 33)))))
    else
      (bif Nat.ble x 50 then
        (bif Nat.ble x 42 then
          (bif Nat.ble x 38 then
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then (bif Nat.ble x 34 then 0 else 35) else 0)
            else
              (bif Nat.ble x 37 then 125 else 0))
          else
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 7 else 0)
            else
              (bif Nat.ble x 41 then 73 else 0)))
        else
          (bif Nat.ble x 46 then
            (bif Nat.ble x 44 then
              (bif Nat.ble x 43 then 19 else 0)
            else
              (bif Nat.ble x 45 then 133 else 0))
          else
            (bif Nat.ble x 48 then
              (bif Nat.ble x 47 then 55 else 0)
            else
              (bif Nat.ble x 49 then 25 else 0))))
      else
        (bif Nat.ble x 59 then
          (bif Nat.ble x 55 then
            (bif Nat.ble x 53 then
              (bif Nat.ble x 52 then (bif Nat.ble x 51 then 0 else 0) else 77)
            else
              (bif Nat.ble x 54 then 0 else 47))
          else
            (bif Nat.ble x 57 then
              (bif Nat.ble x 56 then 0 else 105)
            else
              (bif Nat.ble x 58 then 0 else 83)))
        else
          (bif Nat.ble x 63 then
            (bif Nat.ble x 61 then
              (bif Nat.ble x 60 then 0 else 29)
            else
              (bif Nat.ble x 62 then 0 else 95))
          else
            (bif Nat.ble x 65 then
              (bif Nat.ble x 64 then 0 else 113)
            else
              (bif Nat.ble x 66 then 0 else 67))))))
  else
    (bif Nat.ble x 101 then
      (bif Nat.ble x 84 then
        (bif Nat.ble x 76 then
          (bif Nat.ble x 72 then
            (bif Nat.ble x 70 then
              (bif Nat.ble x 69 then (bif Nat.ble x 68 then 0 else 69) else 0)
            else
              (bif Nat.ble x 71 then 23 else 0))
          else
            (bif Nat.ble x 74 then
              (bif Nat.ble x 73 then 41 else 0)
            else
              (bif Nat.ble x 75 then 107 else 0)))
        else
          (bif Nat.ble x 80 then
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 53 else 0)
            else
              (bif Nat.ble x 79 then 31 else 0))
          else
            (bif Nat.ble x 82 then
              (bif Nat.ble x 81 then 89 else 0)
            else
              (bif Nat.ble x 83 then 59 else 0))))
      else
        (bif Nat.ble x 93 then
          (bif Nat.ble x 89 then
            (bif Nat.ble x 87 then
              (bif Nat.ble x 86 then (bif Nat.ble x 85 then 0 else 0) else 111)
            else
              (bif Nat.ble x 88 then 0 else 81))
          else
            (bif Nat.ble x 91 then
              (bif Nat.ble x 90 then 0 else 3)
            else
              (bif Nat.ble x 92 then 0 else 117)))
        else
          (bif Nat.ble x 97 then
            (bif Nat.ble x 95 then
              (bif Nat.ble x 94 then 0 else 63)
            else
              (bif Nat.ble x 96 then 0 else 129))
          else
            (bif Nat.ble x 99 then
              (bif Nat.ble x 98 then 0 else 11)
            else
              (bif Nat.ble x 100 then 0 else 101)))))
    else
      (bif Nat.ble x 118 then
        (bif Nat.ble x 110 then
          (bif Nat.ble x 106 then
            (bif Nat.ble x 104 then
              (bif Nat.ble x 103 then (bif Nat.ble x 102 then 0 else 103) else 0)
            else
              (bif Nat.ble x 105 then 57 else 0))
          else
            (bif Nat.ble x 108 then
              (bif Nat.ble x 107 then 75 else 0)
            else
              (bif Nat.ble x 109 then 5 else 0)))
        else
          (bif Nat.ble x 114 then
            (bif Nat.ble x 112 then
              (bif Nat.ble x 111 then 87 else 0)
            else
              (bif Nat.ble x 113 then 65 else 0))
          else
            (bif Nat.ble x 116 then
              (bif Nat.ble x 115 then 123 else 0)
            else
              (bif Nat.ble x 117 then 93 else 0))))
      else
        (bif Nat.ble x 127 then
          (bif Nat.ble x 123 then
            (bif Nat.ble x 121 then
              (bif Nat.ble x 120 then (bif Nat.ble x 119 then 0 else 0) else 9)
            else
              (bif Nat.ble x 122 then 0 else 115))
          else
            (bif Nat.ble x 125 then
              (bif Nat.ble x 124 then 0 else 37)
            else
              (bif Nat.ble x 126 then 0 else 15)))
        else
          (bif Nat.ble x 131 then
            (bif Nat.ble x 129 then
              (bif Nat.ble x 128 then 0 else 97)
            else
              (bif Nat.ble x 130 then 0 else 27))
          else
            (bif Nat.ble x 133 then
              (bif Nat.ble x 132 then 0 else 45)
            else
              (bif Nat.ble x 134 then 0 else 135)))))))

private lemma inv136_sound : InvSound 136 inv136 :=
  s56_invSound_of_check 136 inv136 (by decide +kernel)

private def uHalf136 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37,
    39, 41, 43, 45, 47, 49, 53, 55, 57, 59, 61, 63, 65, 67]
private def uRest136 : List ℕ := [11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43,
    45, 47, 49, 53, 55, 57, 59, 61, 63, 65, 67]
private def uAll136 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83,
    87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 121, 123, 125, 127,
    129, 131, 133, 135]
private def ps136 : List ℕ := [2, 17]
private def gs136 : List ℕ := [1, 2, 4, 8]
private def wList136 : List Tuple6 := [
    (1, 35, 69, 72, 103, 128)]

private lemma chk_d136_g1_p0 :
    (genRange 136 1 3 5 7 9 1 1 13 true false
      inv136 [] [] uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g1_p1 :
    (genRange 136 1 3 5 7 9 1 14 26 true false
      inv136 [] [] uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g1_p2 :
    (genRange 136 1 3 5 7 9 1 27 44 true false
      inv136 [] [] uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g1_p3 :
    (genRange 136 1 3 5 7 9 1 45 81 true false
      inv136 [] [] uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g2_p0 :
    (genRange 136 2 3 5 7 9 1 2 31 false true
      (fun _ ↦ 0) [2, 17] ps136 uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g2_p1 :
    (genRange 136 2 3 5 7 9 1 32 81 false true
      (fun _ ↦ 0) [2, 17] ps136 uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g4_p0 :
    (genRange 136 4 3 5 7 9 1 4 80 false true
      (fun _ ↦ 0) [4, 17] ps136 uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma chk_d136_g8_p0 :
    (genRange 136 8 3 5 7 9 1 8 80 false true
      (fun _ ↦ 0) [8, 17] ps136 uHalf136 uRest136).all
      (checkClosedBool 136 wList136 (1 :: uHalf136) uAll136) = true := by
  decide +kernel

private lemma prim_closed_d136 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 136 α →
      (∀ i j : Fin 6, α i + α j ≠ 136) → tupleGcd 136 α = 1 →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 136 α := by
  have hU : UnitsHalfSound 136 uHalf136 :=
    s56_unitsHalfSound_of_check 136 uHalf136 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest136, 1 ≤ t ∧ t < 136 ∧ Nat.Coprime t 136 := by decide +kernel
  have hUall : ∀ t ∈ uAll136, Nat.Coprime t 136 :=
    s56_uallCoprime_of_check 136 uAll136 (by decide +kernel)
  have hps : ∀ p ∈ ps136, 2 ≤ p ∧ p ∣ 136 := by decide +kernel
  have hW : ∀ w ∈ wList136, ∃ k ≤ 1,
      ClosesToPure33ByTwoPairSteps k 136 (toFin6 w) := by
    intro w hw
    simp only [wList136, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl, s56_close_one_hop
        (β := ![2, 35, 68, 72, 103, 128]) (v := ![1, 69, 68, 134])
        (c₁ := 68) (c₂ := 134) (S₁ := {0, 1, 4})
        (by decide +kernel) (by decide +kernel)⟩
  refine s56_primitive_universal_closure_of_split (W := wList136) (U := uHalf136)
    (Uall := uAll136) (gs := gs136) (ps := ps136) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs136, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0 | hg0
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 136 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hc0 : α 1 ≤ 13
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv136_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d136_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    by_cases hc1 : α 1 ≤ 26
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv136_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d136_g1_p1
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc1)
    by_cases hc2 : α 1 ≤ 44
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv136_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d136_g1_p2
        hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hc2)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun _ ↦ ⟨rfl, inv136_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d136_g1_p3
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 136 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 136 2 [2, 17] :=
      s56_divsSound_of_check 136 2 [2, 17] (by decide +kernel)
    by_cases hc0 : α 1 ≤ 31
    · exact s56_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun h ↦ by cases h) (fun _ ↦ hds)
        hps hU.1 hUrest chk_d136_g2_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hc0)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d136_g2_p1
      hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 136 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 136 4 [4, 17] :=
      s56_divsSound_of_check 136 4 [4, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d136_g4_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)
  · have hb := s56_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 8 ≤ Nat.gcd (α i) 136 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 136 8 [8, 17] :=
      s56_divsSound_of_check 136 8 [8, 17] (by decide +kernel)
    exact s56_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds)
      hps hU.1 hUrest chk_d136_g8_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 (hb.1) (hb.2)

/-- **`X₆₆⁴` PRIMITIVE (`75/75`, `≤ 2` STEPS!) UNIVERSAL `∀ α` CERTIFICATE
(`fermat_X66_primitive_exhaustive_universal_closure`)**:
All primitive opposite-pair-free Shioda–Hodge 6-tuples over `d = 66` (including
`(1, 25, 31, 37, 49, 55)`!) close to pure `3 + 3` in `X₆₆⁴` in at most `2` two-pair steps. -/
theorem fermat_X66_primitive_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 66 α → (∀ i j : Fin 6, α i + α j ≠ 66) →
      tupleGcd 66 α = 1 → ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 66 α :=
  prim_closed_d66

/-- **`X₁₁₁⁴` (`111 = 3 · 37`) ALL DIVISORS (`{3, 37, 111}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X111_exhaustive_universal_closure`)**. -/
theorem fermat_X111_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 111 α → (∀ i j : Fin 6, α i + α j ≠ 111) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 111 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 37, 111] : List ℕ) :=
    s56_mem_divisors_of_check 111 [3, 37, 111] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact prim_closed_d3 α' hsh' hopp' hprim'
  · exact prim_closed_d37 α' hsh' hopp' hprim'
  · exact prim_closed_d111 α' hsh' hopp' hprim'

/-- **`X₁₁₉⁴` (`119 = 7 · 17`) ALL DIVISORS (`{7, 17, 119}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X119_exhaustive_universal_closure`)**. -/
theorem fermat_X119_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 119 α → (∀ i j : Fin 6, α i + α j ≠ 119) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 119 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([7, 17, 119] : List ℕ) :=
    s56_mem_divisors_of_check 119 [7, 17, 119] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact prim_closed_d7 α' hsh' hopp' hprim'
  · exact prim_closed_d17 α' hsh' hopp' hprim'
  · exact prim_closed_d119 α' hsh' hopp' hprim'

/-- **`X₁₂₃⁴` (`123 = 3 · 41`) ALL DIVISORS (`{3, 41, 123}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X123_exhaustive_universal_closure`)**. -/
theorem fermat_X123_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 123 α → (∀ i j : Fin 6, α i + α j ≠ 123) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 123 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 41, 123] : List ℕ) :=
    s56_mem_divisors_of_check 123 [3, 41, 123] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact prim_closed_d3 α' hsh' hopp' hprim'
  · exact prim_closed_d41 α' hsh' hopp' hprim'
  · exact prim_closed_d123 α' hsh' hopp' hprim'

/-- **`X₁₂₉⁴` (`129 = 3 · 43`) ALL DIVISORS (`{3, 43, 129}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X129_exhaustive_universal_closure`)**. -/
theorem fermat_X129_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 129 α → (∀ i j : Fin 6, α i + α j ≠ 129) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 129 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 43, 129] : List ℕ) :=
    s56_mem_divisors_of_check 129 [3, 43, 129] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact prim_closed_d3 α' hsh' hopp' hprim'
  · exact prim_closed_d43 α' hsh' hopp' hprim'
  · exact prim_closed_d129 α' hsh' hopp' hprim'

/-- **`X₁₃₂⁴` (`132 = 2² · 3 · 11`) ALL 10 DIVISORS (`{3, 4, 6, 11, 12, 22, 33, 44, 66, 132}`)
UNIVERSAL `∀ α` CERTIFICATE (`≤ 2` STEPS, WITH FIRST `d = 33 → 132` LEVEL-LIFTING RESCUE!)
(`fermat_X132_exhaustive_universal_closure`)**:
At the divisor `d = 33`, although `α₃₃ = ![1, 4, 16, 22, 25, 31]` cannot close inside `X₃₃⁴` alone,
it is rescued in `1` step inside `X₁₃₂⁴` via `× 4` level-lifting (`prim_lifted_d33_in_X132`);
all other 9 divisors (including primitive `d = 66` with `75/75 ≤ 2` steps, primitive `d = 132` with `124/124 ≤ 1`
step) close directly by pullback! -/
theorem fermat_X132_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 132 α → (∀ i j : Fin 6, α i + α j ≠ 132) →
      ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 132 α := by
  refine s56_full_universal_of_all_divisors_lifted (by decide)
    fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([3, 4, 6, 11, 12, 22, 33, 44, 66, 132] : List ℕ) :=
    s56_mem_divisors_of_check 132 [3, 4, 6, 11, 12, 22, 33, 44, 66, 132]
      (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d3 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 44) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 33) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d6 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 22) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d11 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 12) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d12 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 11) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d22 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 6) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_lifted_d33_in_X132 α' hsh' hopp' hprim'
    exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d44 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 3) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d66 α' hsh' hopp' hprim'
    exact ⟨k, by omega, closesToPure33_divisorPullback (c := 2) (by decide) (by decide) h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d132 α' hsh' hopp' hprim'
    exact ⟨k, by omega, by simpa using h⟩

/-- **`X₁₃₃⁴` (`133 = 7 · 19`) ALL DIVISORS (`{7, 19, 133}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X133_exhaustive_universal_closure`)**. -/
theorem fermat_X133_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 133 α → (∀ i j : Fin 6, α i + α j ≠ 133) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 133 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([7, 19, 133] : List ℕ) :=
    s56_mem_divisors_of_check 133 [7, 19, 133] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact prim_closed_d7 α' hsh' hopp' hprim'
  · exact prim_closed_d19 α' hsh' hopp' hprim'
  · exact prim_closed_d133 α' hsh' hopp' hprim'

/-- **`X₁₃₄⁴` (`134 = 2 · 67`) ALL DIVISORS (`{67, 134}`) UNIVERSAL `∀ α` CERTIFICATE
(`0` STEPS — PURE `3 + 3`!) (`fermat_X134_exhaustive_universal_closure`)**. -/
theorem fermat_X134_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 134 α → (∀ i j : Fin 6, α i + α j ≠ 134) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 134 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([67, 134] : List ℕ) :=
    s56_mem_divisors_of_check 134 [67, 134] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact prim_closed_d67 α' hsh' hopp' hprim'
  · exact prim_closed_d134 α' hsh' hopp' hprim'

/-- **`X₁₃₆⁴` (`136 = 8 · 17`) ALL DIVISORS (`{4, 8, 17, 34, 68, 136}`) UNIVERSAL `∀ α` CERTIFICATE
(`≤ 1` STEP!) (`fermat_X136_exhaustive_universal_closure`)**. -/
theorem fermat_X136_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 136 α → (∀ i j : Fin 6, α i + α j ≠ 136) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 136 α := by
  refine s56_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 8, 17, 34, 68, 136] : List ℕ) :=
    s56_mem_divisors_of_check 136 [4, 8, 17, 34, 68, 136] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d8 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d17 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d34 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d68 α' hsh' hopp' hprim'
  · exact prim_closed_d136 α' hsh' hopp' hprim'

/-- **PHASE 56D MASTER SYNTHESIS: GENERAL FERMAT HYPERSURFACE SCHEME (`∀ n, d ≥ 1`) + `d = 70 #3*`
`m = 1..6` MULTI-LEVEL DEAD-END WALL + `d = 33 → X₁₃₂⁴` FIRST LEVEL-LIFTING RESCUE +
8 NEW (`17` TOTAL!) `m > 100` UNIVERSAL (`∀ α`) FERMAT 4-FOLD CERTIFICATES
(`fermat_phase56_general_scheme_d70_wall_and_eight_highDegree_master_synthesis`)**:
1. For every `n ≤ 3` and `d ≥ 1`, the formal Clay Hodge Conjecture holds unconditionally on the
   general smooth projective Fermat hypersurface scheme `fermatHypersurfaceToSpecC n d`,
2. For `d = 70 #3*`, across all levels `m ∈ {1, 2, 3, 4, 5, 6}` (`D ∈ {70, 140, 210, 280, 350, 420}`),
   two-pair pure `3 + 3` closure is impossible for all `k : ℕ`,
3. While `α₃₃ = ![1, 4, 16, 22, 25, 31]` cannot close inside `X₃₃⁴` for any `k : ℕ`, it is
   rescued to pure `3 + 3` in `X₁₃₂⁴` via `× 4` in exactly `1` step,
4. All `8` new high-degree (`m > 100`) Fermat 4-folds (`111, 119, 123, 129, 132, 133,
   134, 136`) — together with the `9` degrees from Phases 54–55, a total of **`17` degrees
   with `m > 100`**! — close universally `∀ α` across all their divisors! -/
theorem fermat_phase56_general_scheme_d70_wall_and_eight_highDegree_master_synthesis :
    (∀ (n d : ℕ), n ≤ 3 → ∀ (hd : 1 ≤ d),
      letI : SmoothOfRelativeDimension n (fermatHypersurfaceToSpecC.{0} n d) :=
        fermatHypersurface_smoothOfRelativeDimension.{0} n d hd
      SatisfiesClayHodgeConjecture n (fermatHypersurfaceToSpecC.{0} n d)) ∧
    (∀ m ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∀ k : ℕ,
      ¬ ClosesToPure33ByTwoPairSteps k (70 * m) (fun i ↦ m * ![1, 20, 24, 42, 61, 62] i)) ∧
    ((∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k 33 ![1, 4, 16, 22, 25, 31]) ∧
     ClosesToPure33ByTwoPairSteps 1 132 (fun i ↦ 4 * ![1, 4, 16, 22, 25, 31] i)) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 111 α → (∀ i j : Fin 6, α i + α j ≠ 111) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 111 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 119 α → (∀ i j : Fin 6, α i + α j ≠ 119) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 119 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 123 α → (∀ i j : Fin 6, α i + α j ≠ 123) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 123 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 129 α → (∀ i j : Fin 6, α i + α j ≠ 129) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 129 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 132 α → (∀ i j : Fin 6, α i + α j ≠ 132) →
      ∃ k ≤ 2, ClosesToPure33ByTwoPairSteps k 132 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 133 α → (∀ i j : Fin 6, α i + α j ≠ 133) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 133 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 134 α → (∀ i j : Fin 6, α i + α j ≠ 134) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 134 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 136 α → (∀ i j : Fin 6, α i + α j ≠ 136) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 136 α) :=
  ⟨fun n d hn hd ↦ fermatHypersurface_lowDim_clayHodge_unconditional.{0} n d hn hd,
   fermat_d70_thirdStar_multilevel_m1_to_m6_dead_end,
   fermat_d33_openOrbit_isolated_yet_rescued_in_X132,
   fermat_X111_exhaustive_universal_closure,
   fermat_X119_exhaustive_universal_closure,
   fermat_X123_exhaustive_universal_closure,
   fermat_X129_exhaustive_universal_closure,
   fermat_X132_exhaustive_universal_closure,
   fermat_X133_exhaustive_universal_closure,
   fermat_X134_exhaustive_universal_closure,
   fermat_X136_exhaustive_universal_closure⟩

end Phase56HighDegreeUniversalCompleteness

end HodgeConjecture.Research
