/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CanonicalExamples

/-!
# Red-Team Non-Vanishing & Non-Collapse of Canonical `hodgePiece` via the Fermat Quartic K3 Surface

This module establishes the red-team non-degeneracy and non-collapse theorems for the Phase 18–24
Hodge Conjecture formalization:

1. **Non-Vanishing of `cycleClassMap`**:
   - `exists_smoothProjective_cycleClassMap_ne_zero`:
     `∃ (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ), X.cycleClassMap p ≠ 0`.
   - `exists_canonicalCycleClassMap_ne_zero`: zero-free-field version for
     `smoothProjective_canonicalCycleClassMap`.
2. **Concrete Smooth Complex Projective Fermat Quartic K3 Surface**:
   $$S := V(X_0^4 + X_1^4 + X_2^4 + X_3^4) \subset \mathbb{P}^3_{\mathbb{C}}$$
   constructed as `fermatQuarticScheme : Scheme.{u}` with:
   - explicit closed immersion `fermatQuarticIncl : fermatQuarticScheme ⟶ ProjSpaceComplex 3`
     giving `IsProjectiveOverSpecC fermatQuarticToSpecC`,
   - explicit affine cover `D₊(X_i) ∩ D(4 t_a^3)` (`12` standard smooth charts via
     `submersive_add_relations`) giving `SmoothOfRelativeDimension 2 fermatQuarticToSpecC`.
3. **Global Nowhere-Vanishing Harmonic Holomorphic `(2, 0)`-Form `Ω` on `S(ℂ)`**:
   Constructed explicitly in every projective chart `(i, a)` (`Z_i ≠ 0, Z_{i.succAbove a} ≠ 0`) as
   the Poincaré residue
   $$\Omega = \frac{(-1)^{i + a}}{4 u_a^3} \, du_{b_0} \wedge du_{b_1},$$
   verified to be chart-independent, holomorphic (`ContDiffOn ℂ ω`), pure `(2, 0)`-bidegree,
   closed (`dΩ = 0`), `∂̄*`-closed (`∂̄*Ω = -⋆ ∂ (⋆ Ω) = 0` since `⋆Ω ∈ Ω^{2,0}` and `Ω^{3,0} = 0`),
   hence **harmonic** (`Ω ∈ CInfHarmonicForms g 2` via
   `cinfHarmonicDeRham_eq_harmonicDbar_and_del`),
   and **nonzero** at `[1 : e^{iπ/4} : 0 : 0] ∈ S(ℂ)`.
4. **Canonical `hodgePiece` Non-Collapse Theorems**:
   - `fermatQuartic_hodgePiece_2_0_ne_bot`: `H^{2, 0}(S) ≠ ⊥` (`r = 2 ≠ 1 = p`),
   - `fermatQuartic_hodgePiece_0_2_ne_bot`: `H^{0, 2}(S) ≠ ⊥` (`r = 0 ≠ 1 = p`),
   - `fermatQuartic_hodgePiece_1_1_ne_bot`: `H^{1, 1}(S) ≠ ⊥` (`r = 1 = p`),
   - `canonicalHodgePieceEven_not_collapsed_to_diagonal`: proves that the zero-free-field canonical
     `smoothProjective_canonicalPureHodgeStructureEven` does NOT collapse to a single `(p, p)`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Statement
open Topology Filter Function
open scoped Manifold ContDiff BigOperators Matrix TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

-- === BÖLÜM 1: Kırmızı Takım `cycleClassMap ≠ 0` Varlık Teoremleri ===

/-- **Red-Team Non-Vanishing Theorem (`SmoothProjectiveHodgePackage`)**:
there exists a genuine `SmoothProjectiveHodgePackage` `X` and codimension `p` with
`X.cycleClassMap p ≠ 0` (witnessed by `ℙ¹_ℂ` at `p = 1`). -/
theorem exists_smoothProjective_cycleClassMap_ne_zero :
    ∃ (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ), X.cycleClassMap p ≠ 0 := by
  refine ⟨projSpace1HodgePackage.{u}, 1, fun h0 ↦ ?_⟩
  have h1 := LinearMap.congr_fun h0 projSpace1_pointCycle.{u}
  exact projSpace1_pointCycle_cycleClassMap_ne_zero.{u} h1

/-- **Red-Team Non-Vanishing Theorem (Zero-Free-Field Canonical `cl_p`)**:
there exists a smooth complex projective variety `X / Spec ℂ` and codimension `p` such that
`smoothProjective_canonicalCycleClassMap p ≠ 0`. -/
theorem exists_canonicalCycleClassMap_ne_zero :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC) (p : ℕ),
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p ≠ 0 := by
  refine ⟨ProjSpaceComplex.{u} 1, 1, projSpaceToSpecC.{u} 1, inferInstance, inferInstance, 1,
    fun h0 ↦ ?_⟩
  have h1 := LinearMap.congr_fun h0 projSpace1_pointCycle.{u}
  exact projSpace1_pointCycle_cycleClassMap_ne_zero.{u} h1

-- === BÖLÜM 2: Fermat Kuartik K3 Yüzeyi `S = V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴) ⊂ ℙ³_ℂ` ===

/-- Homogeneous Fermat quartic polynomial `F = X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴ ∈ ℂ[X₀, X₁, X₂, X₃]`. -/
def fermatQuarticHomPoly : ProjRing.{u} 3 :=
  ∑ i : Fin 4, (MvPolynomial.X i) ^ 4

lemma fermatQuarticHomPoly_mem_grading : fermatQuarticHomPoly.{u} ∈ projGrading.{u} 3 4 := by
  dsimp only [fermatQuarticHomPoly]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hX : (MvPolynomial.X i : ProjRing.{u} 3).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i
  simpa using hX.pow 4

/-- Closed subset `V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴) ⊂ ℙ³_ℂ`. -/
def fermatQuarticClosed : TopologicalSpace.Closeds (ProjSpaceComplex.{u} 3) :=
  ⟨ProjectiveSpectrum.zeroLocus (projGrading.{u} 3) {fermatQuarticHomPoly.{u}},
    ProjectiveSpectrum.isClosed_zeroLocus (projGrading.{u} 3) {fermatQuarticHomPoly.{u}}⟩

/-- Vanishing ideal sheaf of the Fermat quartic in `ℙ³_ℂ`. -/
def fermatQuarticIdeal : (ProjSpaceComplex.{u} 3).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal fermatQuarticClosed.{u}

/-- The reduced closed subscheme `S = V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴) ⊂ ℙ³_ℂ`. -/
def fermatQuarticScheme : Scheme.{u} :=
  fermatQuarticIdeal.{u}.subscheme

/-- Closed immersion `ι : S ↪ ℙ³_ℂ`. -/
def fermatQuarticIncl : fermatQuarticScheme.{u} ⟶ ProjSpaceComplex.{u} 3 :=
  fermatQuarticIdeal.{u}.subschemeι

instance instIsClosedImmersionFermatQuarticIncl : IsClosedImmersion fermatQuarticIncl.{u} :=
  inferInstanceAs (IsClosedImmersion fermatQuarticIdeal.{u}.subschemeι)

/-- Structural morphism `S ⟶ Spec ℂ`. -/
def fermatQuarticToSpecC : fermatQuarticScheme.{u} ⟶ SpecComplex.{u} :=
  fermatQuarticIncl.{u} ≫ projSpaceToSpecC.{u} 3

/-- Canonical projective closed immersion `S ↪ ℙ³_ℂ` over `Spec ℂ`. -/
def fermatQuarticEmbedding : ProjectiveEmbedding fermatQuarticToSpecC.{u} where
  ambientDim := 3
  hom := fermatQuarticIncl.{u}
  isClosedImmersion := inferInstance
  comm := rfl

instance instIsProjectiveFermatQuartic : IsProjectiveOverSpecC fermatQuarticToSpecC.{u} :=
  ⟨⟨fermatQuarticEmbedding.{u}⟩⟩

/-- Affine dehomogenized Fermat quartic `1 + t₀⁴ + t₁⁴ + t₂⁴ ∈ ℂ[t₀, t₁, t₂]`. -/
def fermatAffPoly : MvPolynomial (Fin 3) (ULift.{u} ℂ) :=
  1 + (MvPolynomial.X 0) ^ 4 + (MvPolynomial.X 1) ^ 4 + (MvPolynomial.X 2) ^ 4

/-- `fermatAffPoly` is squarefree in `ℂ[t₀, t₁, t₂]` (elementary Bézout proof in `t₀`). -/
lemma squarefree_fermatAffPoly : Squarefree fermatAffPoly.{u} := by
  let A := MvPolynomial (Fin 2) (ULift.{u} ℂ)
  let e : MvPolynomial (Fin 3) (ULift.{u} ℂ) ≃ₐ[ULift.{u} ℂ] Polynomial A :=
    MvPolynomial.finSuccEquiv (ULift.{u} ℂ) 2
  let c : A := 1 + (MvPolynomial.X 0) ^ 4 + (MvPolynomial.X 1) ^ 4
  have he_f : e fermatAffPoly.{u} = Polynomial.X ^ 4 + Polynomial.C c := by
    dsimp only [fermatAffPoly, e, c]
    simp only [map_add, map_one, map_pow]
    rw [show (MvPolynomial.finSuccEquiv (ULift.{u} ℂ) 2) (MvPolynomial.X (0 : Fin 3)) =
        Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
      show (1 : Fin 3) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ,
      show (2 : Fin 3) = Fin.succ 1 from rfl, MvPolynomial.finSuccEquiv_X_succ]
    ring
  have hc_ne : (4 : A) * c ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ULift.{u} ℂ))) h0
    simp only [c, map_mul, map_add, map_one, map_pow, map_ofNat, MvPolynomial.eval_X,
      zero_pow (by decide : 4 ≠ 0), add_zero, mul_one, map_zero] at hev
    have h4 : (4 : ℂ) = 0 := congrArg ULift.down hev
    norm_num at h4
  have hmonic : (Polynomial.X ^ 4 + Polynomial.C c : Polynomial A).Monic := by
    have hdeg : (Polynomial.C c : Polynomial A).degree <
        (Polynomial.X ^ 4 : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact (Polynomial.monic_X_pow 4).add_of_left hdeg
  intro q hq
  have hq_dvd : e q * e q ∣ Polynomial.X ^ 4 + Polynomial.C c := by
    rw [← map_mul, ← he_f]
    exact map_dvd e hq
  rcases hq_dvd with ⟨r, hr⟩
  have hderiv : Polynomial.derivative (Polynomial.X ^ 4 + Polynomial.C c) =
      4 * Polynomial.X ^ 3 := by
    simp [Polynomial.derivative_pow, Polynomial.derivative_C, map_ofNat]
  have hdvd_d : e q ∣ (4 : Polynomial A) * Polynomial.X ^ 3 := by
    rw [← hderiv, hr]
    refine ⟨2 * Polynomial.derivative (e q) * r + e q * Polynomial.derivative r, ?_⟩
    simp only [Polynomial.derivative_mul]
    ring
  have hdvd_f : e q ∣ Polynomial.X ^ 4 + Polynomial.C c := ⟨e q * r, by rw [hr]; ring⟩
  have hdvd_C : e q ∣ Polynomial.C ((4 : A) * c) := by
    have hbez : Polynomial.C ((4 : A) * c) =
        4 * (Polynomial.X ^ 4 + Polynomial.C c) - Polynomial.X * (4 * Polynomial.X ^ 3) := by
      rw [map_mul, map_ofNat]; ring
    rcases hdvd_f with ⟨sf, hsf⟩
    rcases hdvd_d with ⟨sd, hsd⟩
    refine ⟨4 * sf - Polynomial.X * sd, ?_⟩
    rw [hbez, hsf, hsd]; ring
  have hC_ne : Polynomial.C ((4 : A) * c) ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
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
    rw [hq_C]
    exact (isUnit_of_dvd_one hl_dvd).map Polynomial.C
  rcases hu_e with ⟨u, hu⟩
  exact isUnit_iff_exists_inv.mpr ⟨e.symm u.inv, e.injective (by
    rw [map_mul, map_one, ← hu, e.apply_symm_apply]; exact u.val_inv)⟩

/-- `(Ideal.span {fermatAffPoly})` is a radical ideal in the UFD `ℂ[t₀, t₁, t₂]`. -/
lemma fermatAffPoly_radical :
    (Ideal.span ({fermatAffPoly.{u}} : Set (MvPolynomial (Fin 3) (ULift.{u} ℂ)))).radical =
      Ideal.span {fermatAffPoly.{u}} := by
  refine le_antisymm ?_ Ideal.le_radical
  intro g hg
  rw [Ideal.mem_radical_iff] at hg
  rcases hg with ⟨n, hgn⟩
  rw [Ideal.mem_span_singleton] at hgn ⊢
  suffices h : ∀ a : MvPolynomial (Fin 3) (ULift.{u} ℂ), Squarefree a → a ∣ g ^ n → a ∣ g from
    h fermatAffPoly.{u} squarefree_fermatAffPoly.{u} hgn
  intro a
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro _ h0
    have hgn0 : g ^ n = 0 := zero_dvd_iff.mp h0
    rw [eq_zero_of_pow_eq_zero hgn0]
  | h₂ u hu =>
    intro _ _
    exact hu.dvd
  | h₃ b p _ hp ih =>
    intro hsq hdvd
    have hsq_b : Squarefree b := fun x hx ↦ hsq x (hx.trans (dvd_mul_left b p))
    have hnot_pb : ¬ p ∣ b := fun hpb ↦ by
      have hpp : p * p ∣ p * b := mul_dvd_mul_left p hpb
      exact hp.not_isUnit (hsq p hpp)
    have hp_g : p ∣ g := hp.dvd_of_dvd_pow ((dvd_mul_right p b).trans hdvd)
    have hb_g : b ∣ g := ih hsq_b ((dvd_mul_left b p).trans hdvd)
    rcases hb_g with ⟨c, rfl⟩
    have hp_c : p ∣ c := (hp.dvd_mul.mp hp_g).resolve_left hnot_pb
    rcases hp_c with ⟨d, rfl⟩
    exact ⟨d, by ring⟩

/-- Standard affine chart index equivalence `Fin 3 ≃ { j : Fin 4 // j ≠ i }`. -/
def fermatChartIdxEquiv (i : Fin 4) : Fin 3 ≃ { j : Fin 4 // j ≠ i } where
  toFun k := ⟨i.succAbove k, Fin.succAbove_ne i k⟩
  invFun j := (Fin.exists_succAbove_eq j.prop).choose
  left_inv k :=
    Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne i k)).choose_spec
  right_inv j := Subtype.ext (Fin.exists_succAbove_eq j.prop).choose_spec

/-- Standard affine chart ring isomorphism `ℂ[t₀, t₁, t₂] ≃+* Γ(ℙ³_ℂ, D₊(X_i))`. -/
def fermatChartRingEquiv (i : Fin 4) :
    MvPolynomial (Fin 3) (ULift.{u} ℂ) ≃+* Γ(ProjSpaceComplex.{u} 3, projBasicOpen.{u} 3 i) :=
  ((MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatChartIdxEquiv i)).toRingEquiv.trans
    (mvPolyEquivAway.{u} 3 i)).trans
    (Proj.basicOpenIsoAway (projGrading.{u} 3) (MvPolynomial.X i)
      (mem_projGrading_X 3 i) Nat.zero_lt_one).commRingCatIsoToRingEquiv

/-- The element `F / X_i^4` in `HomogeneousLocalization.Away (projGrading 3) (X i)`. -/
def fermatAwayElem (i : Fin 4) :
    HomogeneousLocalization.Away (projGrading.{u} 3) (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    ⟨4, ⟨fermatQuarticHomPoly.{u}, fermatQuarticHomPoly_mem_grading.{u}⟩,
      ⟨(MvPolynomial.X i) ^ 4, by simpa using (MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i).pow 4⟩,
      ⟨4, rfl⟩⟩

/-- Helper: action of `mvPolyEquivAway 3 i` on generators `MvPolynomial.X j` (fast, via `symm`). -/
lemma fermat_mvPolyEquivAway_X (i : Fin 4) (j : { j : Fin 4 // j ≠ i }) :
    mvPolyEquivAway.{u} 3 i (MvPolynomial.X j) = coordRatio.{u} 3 i j.val := by
  have hsym : (mvPolyEquivAway.{u} 3 i).symm (coordRatio.{u} 3 i j.val) = MvPolynomial.X j := by
    change awayToMvPolyHom.{u} 3 i (coordRatio.{u} 3 i j.val) = MvPolynomial.X j
    rw [awayToMvPolyHom_coordRatio]
    simp [j.property]
  rw [← hsym, (mvPolyEquivAway.{u} 3 i).apply_symm_apply]

lemma mvPolyEquivAway_fermatAffPoly (i : Fin 4) :
    mvPolyEquivAway.{u} 3 i
        (MvPolynomial.rename (fermatChartIdxEquiv i) fermatAffPoly.{u}) =
      fermatAwayElem.{u} i := by
  ext
  let d4 : Submonoid.powers (MvPolynomial.X i : ProjRing.{u} 3) :=
    ⟨(MvPolynomial.X i) ^ 4, ⟨4, rfl⟩⟩
  let d1 : Submonoid.powers (MvPolynomial.X i : ProjRing.{u} 3) :=
    ⟨(MvPolynomial.X i) ^ 1, ⟨1, rfl⟩⟩
  have hren : MvPolynomial.rename (fermatChartIdxEquiv i) fermatAffPoly.{u} =
      1 + (MvPolynomial.X (fermatChartIdxEquiv i 0)) ^ 4 +
        (MvPolynomial.X (fermatChartIdxEquiv i 1)) ^ 4 +
        (MvPolynomial.X (fermatChartIdxEquiv i 2)) ^ 4 := by
    dsimp only [fermatAffPoly]
    simp only [map_add, map_one, map_pow, MvPolynomial.rename_X]
  have hcr : ∀ k : Fin 3,
      (mvPolyEquivAway.{u} 3 i (MvPolynomial.X (fermatChartIdxEquiv i k))).val =
        Localization.mk (MvPolynomial.X (i.succAbove k)) d1 := fun k ↦ by
    rw [fermat_mvPolyEquivAway_X.{u} i (fermatChartIdxEquiv i k), coordRatio,
      HomogeneousLocalization.Away.val_mk]
    rfl
  rw [hren]
  change (mvPolyEquivAway.{u} 3 i
      (1 + (MvPolynomial.X (fermatChartIdxEquiv i 0)) ^ 4 +
        (MvPolynomial.X (fermatChartIdxEquiv i 1)) ^ 4 +
        (MvPolynomial.X (fermatChartIdxEquiv i 2)) ^ 4)).val =
    Localization.mk fermatQuarticHomPoly.{u} d4
  simp only [map_add, map_one, map_pow, HomogeneousLocalization.val_add,
    HomogeneousLocalization.val_one, HomogeneousLocalization.val_pow]
  rw [hcr 0, hcr 1, hcr 2]
  have h1 : (1 : Localization.Away (MvPolynomial.X i : ProjRing.{u} 3)) =
      Localization.mk ((MvPolynomial.X i) ^ 4) d4 := (Localization.mk_self d4).symm
  have hpow : ∀ j : Fin 4,
      (Localization.mk (MvPolynomial.X j : ProjRing.{u} 3) d1) ^ 4 =
        Localization.mk ((MvPolynomial.X j) ^ 4) d4 := fun j ↦ by
    rw [Localization.mk_pow]
    congr 1
    apply Subtype.ext
    change ((MvPolynomial.X i : ProjRing.{u} 3) ^ 1) ^ 4 = (MvPolynomial.X i) ^ 4
    ring
  rw [h1, hpow, hpow, hpow]
  have hadd : ∀ a b : ProjRing.{u} 3,
      Localization.mk a d4 + Localization.mk b d4 = Localization.mk (a + b) d4 := fun a b ↦
    Localization.add_mk_self a d4 b
  rw [hadd, hadd, hadd]
  congr 1
  dsimp only [fermatQuarticHomPoly]
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_three]
  ring

/-- Helper: structural map `SpecComplex ⟶ ℙ³_ℂ` on chart `D₊(X_i)` matches `fermatChartRingEquiv i`
on constants `MvPolynomial.C c`. -/
lemma projSpaceToSpecC_appLE_C (i : Fin 4) (c : ULift.{u} ℂ) :
    ((projSpaceToSpecC.{u} 3).appLE ⊤ (projBasicOpen.{u} 3 i) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom c) =
      fermatChartRingEquiv.{u} i (MvPolynomial.C c) := by
  let Ui : (ProjSpaceComplex.{u} 3).Opens := Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i)
  have hUi_le : Ui ≤ (projSpaceToSpecC.{u} 3) ⁻¹ᵁ ⊤ := le_top
  let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
    Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let eUi : CommRingCat.of (HomogeneousLocalization.Away (projGrading.{u} 3)
      (MvPolynomial.X i)) ≅ Γ(ProjSpaceComplex.{u} 3, Ui) :=
    Proj.basicOpenIsoAway (projGrading.{u} 3) (MvPolynomial.X i)
      (mem_projGrading_X 3 i) Nat.zero_lt_one
  let awayι := Proj.awayι (projGrading.{u} 3) (MvPolynomial.X i)
    (mem_projGrading_X 3 i) Nat.zero_lt_one
  have hle_away : ⊤ ≤ awayι ⁻¹ᵁ Ui := fun pt _ ↦ by
    have hr := Proj.opensRange_awayι (projGrading.{u} 3) (MvPolynomial.X i)
      (mem_projGrading_X 3 i) Nat.zero_lt_one
    change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i)
    rw [← hr]; exact ⟨pt, rfl⟩
  have hcomp_scheme :
      awayι ≫ projSpaceToSpecC.{u} 3 =
        Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} 3 i)) := by
    dsimp [awayι, projSpaceToSpecC, complexToAwayHom]
    rw [Proj.awayι_toSpecZero_assoc (projGrading.{u} 3) (MvPolynomial.X i)
      (mem_projGrading_X 3 i) Nat.zero_lt_one, ← Spec.map_comp]
    rfl
  have hsq_cat :
      eTop.inv ≫ (projSpaceToSpecC.{u} 3).appLE ⊤ Ui hUi_le =
        CommRingCat.ofHom (complexToAwayHom.{u} 3 i) ≫ eUi.hom := by
    have happ_top :
        (projSpaceToSpecC.{u} 3).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
          (Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} 3 i))).appTop := by
      have hcomp_app :
          (projSpaceToSpecC.{u} 3).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
            (awayι ≫ projSpaceToSpecC.{u} 3).appLE ⊤ ⊤ le_top := by
        rw [Scheme.Hom.comp_appLE awayι (projSpaceToSpecC.{u} 3) ⊤ ⊤ le_top,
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
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (complexToAwayHom.{u} 3 i))
    have hcancel :
        (eTop.inv ≫ (projSpaceToSpecC.{u} 3).appLE ⊤ Ui hUi_le) ≫ awayι.appLE Ui ⊤ hle_away =
          (CommRingCat.ofHom (complexToAwayHom.{u} 3 i) ≫ eUi.hom) ≫
            awayι.appLE Ui ⊤ hle_away := by
      rw [Category.assoc, happ_top, ← hnat, Category.assoc]
      congr 1
      exact (awayToSection_comp_awayι_appLE.{u} 3 i).symm
    have : IsIso (awayι.appLE Ui ⊤ hle_away) := by
      have h1 := awayToSection_comp_awayι_appLE.{u} 3 i
      have : IsIso (Proj.awayToSection (projGrading.{u} 3) (MvPolynomial.X i)) :=
        inferInstanceAs (IsIso eUi.hom)
      have : IsIso (Proj.awayToSection (projGrading.{u} 3) (MvPolynomial.X i) ≫
          awayι.appLE Ui ⊤ hle_away) := by rw [h1]; infer_instance
      exact IsIso.of_isIso_comp_left
        (Proj.awayToSection (projGrading.{u} 3) (MvPolynomial.X i))
        (awayι.appLE Ui ⊤ hle_away)
    exact (cancel_mono (awayι.appLE Ui ⊤ hle_away)).mp hcancel
  have h1 := congrArg (fun m ↦ m.hom c) hsq_cat
  have hrenC : (MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatChartIdxEquiv i))
      (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ c
  change ((projSpaceToSpecC.{u} 3).appLE ⊤ Ui hUi_le).hom (eTop.inv.hom c) =
    eUi.hom.hom (mvPolyEquivAway.{u} 3 i
      ((MvPolynomial.renameEquiv (ULift.{u} ℂ) (fermatChartIdxEquiv i)) (MvPolynomial.C c)))
  rw [hrenC, mvPolyEquivAway_C]
  exact h1

/-- On every standard affine chart `U_i = D₊(X_i) ⊂ ℙ³_ℂ`, the vanishing ideal sheaf
`fermatQuarticIdeal` equals the principal ideal generated by `fermatChartRingEquiv i fermatAffPoly`.
-/
lemma fermatQuarticIdeal_on_chart (i : Fin 4) :
    let U : (ProjSpaceComplex.{u} 3).affineOpens :=
      ⟨projBasicOpen.{u} 3 i,
        Proj.isAffineOpen_basicOpen (projGrading.{u} 3) (MvPolynomial.X i)
          (mem_projGrading_X 3 i) Nat.zero_lt_one⟩
    fermatQuarticIdeal.{u}.ideal U =
      Ideal.span {fermatChartRingEquiv.{u} i fermatAffPoly.{u}} := by
  intro U
  have hU_aff : IsAffineOpen U.val := U.property
  -- Identify `hU_aff.fromSpec ⁻¹' fermatQuarticClosed` with `zeroLocus {e_i(fermatAffPoly)}`:
  have hpre : (hU_aff.fromSpec ⁻¹' (fermatQuarticClosed.{u} : Set _) :
        Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} 3, U.val))) =
      PrimeSpectrum.zeroLocus {fermatChartRingEquiv.{u} i fermatAffPoly.{u}} := by
    let eAway : CommRingCat.of
        (HomogeneousLocalization.Away (projGrading.{u} 3) (MvPolynomial.X i)) ≅
        Γ(ProjSpaceComplex.{u} 3, U.val) :=
      Proj.basicOpenIsoAway (projGrading.{u} 3) (MvPolynomial.X i)
        (mem_projGrading_X 3 i) Nat.zero_lt_one
    have hsec : fermatChartRingEquiv.{u} i fermatAffPoly.{u} =
        eAway.hom.hom (fermatAwayElem.{u} i) := by
      dsimp only [fermatChartRingEquiv, RingEquiv.trans_apply]
      rw [← mvPolyEquivAway_fermatAffPoly.{u} i]
      rfl
    ext q
    let qS : Spec Γ(ProjSpaceComplex.{u} 3, U.val) := q
    let y : U.val := ⟨hU_aff.fromSpec qS, by
      have hmem : hU_aff.fromSpec qS ∈ Set.range hU_aff.fromSpec := ⟨qS, rfl⟩
      rwa [hU_aff.range_fromSpec] at hmem⟩
    have hq_spec : U.val.toSpecΓ y = qS := by
      have h2 : hU_aff.isoSpec.hom (hU_aff.isoSpec.inv qS) = qS := by
        change (hU_aff.isoSpec.inv ≫ hU_aff.isoSpec.hom) qS = qS
        rw [hU_aff.isoSpec.inv_hom_id]; rfl
      have hy_iso : y = hU_aff.isoSpec.inv qS := Subtype.ext rfl
      rw [hy_iso]
      exact h2
    have htoSpec : (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} 3) (MvPolynomial.X i)).base y =
        (Spec.map eAway.hom) qS := by
      change (Spec.map eAway.hom).base (U.val.toSpecΓ.base y) = (Spec.map eAway.hom).base qS
      rw [hq_spec]
    have hmem_iff := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (projGrading.{u} 3) y
      ⟨4, ⟨fermatQuarticHomPoly.{u}, fermatQuarticHomPoly_mem_grading.{u}⟩,
        ⟨(MvPolynomial.X i) ^ 4,
          by simpa using (MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i).pow 4⟩,
        ⟨4, rfl⟩⟩
    rw [htoSpec] at hmem_iff
    have hLHS : q ∈ (hU_aff.fromSpec ⁻¹' (fermatQuarticClosed.{u} : Set _) :
          Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} 3, U.val))) ↔
        fermatQuarticHomPoly.{u} ∈ y.val.asHomogeneousIdeal := by
      let xP : ProjectiveSpectrum (projGrading.{u} 3) := hU_aff.fromSpec qS
      change xP ∈ ProjectiveSpectrum.zeroLocus (projGrading.{u} 3) {fermatQuarticHomPoly.{u}} ↔
        fermatQuarticHomPoly.{u} ∈ xP.asHomogeneousIdeal
      rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      rfl
    have hRHS : q ∈ PrimeSpectrum.zeroLocus {fermatChartRingEquiv.{u} i fermatAffPoly.{u}} ↔
        fermatChartRingEquiv.{u} i fermatAffPoly.{u} ∈ q.asIdeal := by
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    rw [hLHS, hRHS, hsec, ← hmem_iff]
    rfl
  change PrimeSpectrum.vanishingIdeal
    (hU_aff.fromSpec ⁻¹' (fermatQuarticClosed.{u} : Set _) :
      Set (PrimeSpectrum Γ(ProjSpaceComplex.{u} 3, U.val))) = _
  rw [hpre, ← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  let e := fermatChartRingEquiv.{u} i
  have hmap : Ideal.span {e fermatAffPoly.{u}} =
      (Ideal.span ({fermatAffPoly.{u}} : Set _)).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [hmap]
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [Ideal.mem_radical_iff, ← map_pow]
  have hmem_map : ∀ z : MvPolynomial (Fin 3) (ULift.{u} ℂ),
      e z ∈ (Ideal.span ({fermatAffPoly.{u}} : Set _)).map e.toRingHom ↔
        z ∈ Ideal.span ({fermatAffPoly.{u}} : Set _) := fun z ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  simp only [hmem_map]
  rw [← Ideal.mem_radical_iff, fermatAffPoly_radical.{u}]

/-- **Algebraic Smoothness of Every Affine Chart of the Fermat Quartic** (`d = 2`):
for every `a : Fin 3`, localizing `ℂ[t₀, t₁, t₂] / (1 + t₀⁴ + t₁⁴ + t₂⁴)` at `4 t_a³` is standard
smooth of relative dimension `2` over `ULift ℂ`, proved directly via `submersive_add_relations`! -/
lemma fermatQuartic_isStandardSmooth_away (a : Fin 3) :
    let I : Ideal (MvPolynomial (Fin 3) (ULift.{u} ℂ)) := Ideal.span {fermatAffPoly.{u}}
    Algebra.IsStandardSmoothOfRelativeDimension 2 (ULift.{u} ℂ)
      (Localization.Away (Ideal.Quotient.mk I (4 * (MvPolynomial.X a) ^ 3))) := by
  intro I
  let S := MvPolynomial (Fin 3) (ULift.{u} ℂ)
  let P : Algebra.SubmersivePresentation (ULift.{u} ℂ) S (Fin 3) PEmpty :=
    Algebra.SubmersivePresentation.mvPolynomial.{0, 0} (ULift.{u} ℂ) (Fin 3)
  have hdim : P.dimension = 3 :=
    (Algebra.Presentation.dimension_mvPolynomial (R := ULift.{u} ℂ) (ι := Fin 3)).trans (by simp)
  let g : Fin 1 → S := fun _ ↦ fermatAffPoly.{u}
  let G : Fin 1 → MvPolynomial (Fin 3) (ULift.{u} ℂ) := fun _ ↦ fermatAffPoly.{u}
  have hG : ∀ k : Fin 1, MvPolynomial.aeval P.val (G k) = g k := fun _ ↦
    AlgHom.congr_fun MvPolynomial.aeval_X_left fermatAffPoly.{u}
  -- Choose `idx : Fin 1 → Fin 3` so that `splitSubmersiveVars P hdim (Sum.inl (idx 0)) = a`:
  have hsurj := (splitSubmersiveVars P hdim).surjective a
  obtain ⟨s, hs⟩ := hsurj
  cases s with
  | inr j => exact j.elim
  | inl a0 =>
    let idx : Fin 1 → Fin 3 := fun _ ↦ a0
    have hidx : Function.Injective idx := fun x y _ ↦ Subsingleton.elim x y
    -- Explicit test `ℂ`-point `φ` with `t_a = exp(iπ/4)` and the other two coordinates `0`:
    let ζ : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)
    have hζ4 : ζ ^ 4 = -1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      have harg : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℂ) * Complex.I) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    let φ : S →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
      MvPolynomial.aeval (fun k : Fin 3 ↦ if k = a then ULift.up ζ else 0)
    have hg_ker : ∀ k : Fin 1, φ (g k) = 0 := fun _ ↦ by
      apply ULift.ext
      change (φ fermatAffPoly.{u}).down = 0
      dsimp only [fermatAffPoly, φ]
      simp only [map_add, map_one, map_pow]
      have hX : ∀ k : Fin 3, (MvPolynomial.aeval (R := ULift.{u} ℂ) (fun m : Fin 3 ↦
          if m = a then ULift.up ζ else (0 : ULift.{u} ℂ)) (MvPolynomial.X k)).down =
          if k = a then ζ else 0 := fun k ↦ by
        rw [MvPolynomial.aeval_X]; split_ifs <;> rfl
      simp only [ULift.add_down, ULift.one_down, ULift.pow_down, hX]
      fin_cases a <;> simp [hζ4]
    -- Compute the single partial derivative `pderiv a fermatAffPoly = 4 * X a ^ 3`:
    have hpderiv : MvPolynomial.pderiv a fermatAffPoly.{u} = 4 * (MvPolynomial.X a) ^ 3 := by
      dsimp only [fermatAffPoly]
      simp only [map_add, MvPolynomial.pderiv_one, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      fin_cases a <;> simp
    have hdet_mat :
        (Matrix.of fun i j : PEmpty ⊕ Fin 1 ↦
            MvPolynomial.pderiv (Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim
              (Sum.inl (idx k))) i) (Sum.elim P.relation G j)).det =
          4 * (MvPolynomial.X a) ^ 3 := by
      let e1 : Fin 1 ≃ PEmpty ⊕ Fin 1 :=
        { toFun := Sum.inr
          invFun := Sum.elim PEmpty.elim id
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by cases x with | inl j => exact j.elim | inr k => rfl }
      rw [← Matrix.det_reindex_self e1.symm]
      rw [Matrix.det_fin_one]
      change MvPolynomial.pderiv (splitSubmersiveVars P hdim (Sum.inl a0)) fermatAffPoly.{u} = _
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
        (MvPolynomial.pderiv (splitSubmersiveVars P hdim (Sum.inl a0)) fermatAffPoly.{u}))).down ≠ 0
      rw [hs, hpderiv, AlgHom.congr_fun MvPolynomial.aeval_X_left, AlgHom.id_apply]
      dsimp only [φ]
      rw [map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
      simp only [↓reduceIte]
      change (4 : ℂ) * ζ ^ 3 ≠ 0
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hζ_ne)
    have hsub := submersive_add_relations P hdim g G hG idx hidx φ hg_ker hdet_ne
    have hI_eq : Ideal.span (Set.range g) = I := by
      rw [Set.range_const]
    have hh_eq : MvPolynomial.aeval P.val
        (Matrix.of fun i j : PEmpty ⊕ Fin 1 ↦
          MvPolynomial.pderiv (Sum.elim P.map (fun k ↦ splitSubmersiveVars P hdim
            (Sum.inl (idx k))) i) (Sum.elim P.relation G j)).det =
        4 * (MvPolynomial.X a) ^ 3 := by
      rw [hdet_mat]
      exact AlgHom.congr_fun MvPolynomial.aeval_X_left _
    have hsm := hsub.2.1
    rw [hI_eq, hh_eq] at hsm
    exact hsm

/-- **UNCONDITIONAL SMOOTHNESS OF THE FERMAT QUARTIC K3 SURFACE (`SmoothOfRelativeDimension 2`)**:
`fermatQuarticToSpecC : fermatQuarticScheme ⟶ Spec ℂ` is smooth of relative dimension `2`! -/
instance instSmoothFermatQuartic : SmoothOfRelativeDimension 2 fermatQuarticToSpecC.{u} where
  exists_isStandardSmoothOfRelativeDimension x := by
    -- Step 1: Cover `ℙ³_ℂ` by `U_i = D₊(X_i)` so `fermatQuarticIncl x ∈ U_i`:
    have htop :
        ⨆ i : Fin 4, Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top' (projGrading.{u} 3) MvPolynomial.X
        (fun i ↦ ⟨1, mem_projGrading_X 3 i⟩) (adjoin_X_eq_top.{u} 3)
    have hx_mem : fermatQuarticIncl.{u} x ∈
        ⨆ i : Fin 4, Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) := by
      rw [htop]; trivial
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_mem
    let Ui : (ProjSpaceComplex.{u} 3).Opens := projBasicOpen.{u} 3 i
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} 3) (MvPolynomial.X i)
        (mem_projGrading_X 3 i) Nat.zero_lt_one
    let Ui_aff : (ProjSpaceComplex.{u} 3).affineOpens := ⟨Ui, hUi_aff⟩
    let Vi : fermatQuarticScheme.{u}.Opens := fermatQuarticIncl.{u} ⁻¹ᵁ Ui
    have hVi_aff : IsAffineOpen Vi := hUi_aff.preimage fermatQuarticIncl.{u}
    have hxVi : x ∈ Vi := hxi
    -- Step 2: Identify `Γ(S, Vi) ≃+* ℂ[t₀, t₁, t₂] ⧸ (1 + t₀⁴ + t₁⁴ + t₂⁴)` as `ULift ℂ`-algebras:
    let I : Ideal (MvPolynomial (Fin 3) (ULift.{u} ℂ)) := Ideal.span {fermatAffPoly.{u}}
    let eChart : MvPolynomial (Fin 3) (ULift.{u} ℂ) ≃+* Γ(ProjSpaceComplex.{u} 3, Ui) :=
      fermatChartRingEquiv.{u} i
    have hId : fermatQuarticIdeal.{u}.ideal Ui_aff = Ideal.span {eChart fermatAffPoly.{u}} :=
      fermatQuarticIdeal_on_chart.{u} i
    have hId_map : I.map eChart.toRingHom = fermatQuarticIdeal.{u}.ideal Ui_aff := by
      rw [hId]; dsimp only [I]; rw [Ideal.map_span, Set.image_singleton]; rfl
    let eQuot : (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) ≃+*
        (Γ(ProjSpaceComplex.{u} 3, Ui) ⧸ fermatQuarticIdeal.{u}.ideal Ui_aff) :=
      Ideal.quotientEquiv I (fermatQuarticIdeal.{u}.ideal Ui_aff) eChart hId_map.symm
    let eS₀ :=
      eQuot.trans (fermatQuarticIdeal.{u}.subschemeObjIso Ui_aff).symm.commRingCatIsoToRingEquiv
    let eS : (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) ≃+* Γ(fermatQuarticScheme.{u}, Vi) :=
      { toEquiv := eS₀.toEquiv
        map_mul' := eS₀.map_mul'
        map_add' := eS₀.map_add' }
    -- Step 3: Since `1 + t₀⁴ + t₁⁴ + t₂⁴ = 0` in `Γ(S, Vi)`, at `x` some `4 * t_a^3` is nonzero!
    let mkI := Ideal.Quotient.mk I
    let sec : Fin 3 → Γ(fermatQuarticScheme.{u}, Vi) :=
      fun a ↦ eS (mkI (4 * (MvPolynomial.X a) ^ 3))
    have hex_a : ∃ a : Fin 3, x ∈ fermatQuarticScheme.{u}.basicOpen (sec a) := by
      let qx : Spec Γ(fermatQuarticScheme.{u}, Vi) := hVi_aff.primeIdealOf ⟨x, hxVi⟩
      have hmem_basic : ∀ a : Fin 3,
          x ∈ fermatQuarticScheme.{u}.basicOpen (sec a) ↔ sec a ∉ qx.asIdeal := fun a ↦ by
        have h1 : x ∈ fermatQuarticScheme.{u}.basicOpen (sec a) ↔
            x ∈ hVi_aff.fromSpec ''ᵁ PrimeSpectrum.basicOpen (sec a) := by
          rw [hVi_aff.fromSpec_image_basicOpen (sec a)]
        have hfrom : hVi_aff.fromSpec qx = x := hVi_aff.fromSpec_primeIdealOf ⟨x, hxVi⟩
        rw [h1]
        constructor
        · rintro ⟨r, hr, hrx⟩
          have hrq : r = qx := hVi_aff.fromSpec.isOpenEmbedding.injective (hrx.trans hfrom.symm)
          exact hrq ▸ hr
        · intro hnot
          exact ⟨qx, hnot, hfrom⟩
      by_contra hall
      push Not at hall
      have hXa : ∀ a : Fin 3, eS (mkI (MvPolynomial.X a)) ∈ qx.asIdeal := fun a ↦ by
        have hnot : sec a ∈ qx.asIdeal := by
          have := (hmem_basic a).not.mp (hall a); exact not_not.mp this
        have h4 : eS (mkI (4 : MvPolynomial (Fin 3) (ULift.{u} ℂ))) *
            (eS (mkI (MvPolynomial.X a))) ^ 3 ∈ qx.asIdeal := by
          simpa [sec, map_mul, map_pow] using hnot
        have h4_not : eS (mkI (4 : MvPolynomial (Fin 3) (ULift.{u} ℂ))) ∉ qx.asIdeal := by
          intro h4m
          have hu : IsUnit (eS (mkI (4 : MvPolynomial (Fin 3) (ULift.{u} ℂ)))) := by
            have h4C : (4 : MvPolynomial (Fin 3) (ULift.{u} ℂ)) =
                MvPolynomial.C (ULift.up (4 : ℂ)) :=
              (map_ofNat MvPolynomial.C 4).symm
            rw [h4C]
            have huC : IsUnit (ULift.up (4 : ℂ)) :=
              isUnit_iff_ne_zero.mpr (fun h0 ↦ by have := congrArg ULift.down h0; norm_num at this)
            exact ((huC.map MvPolynomial.C).map mkI).map eS
          exact qx.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h4m hu)
        rcases qx.isPrime.mem_or_mem h4 with h4m | hpow
        · exact (h4_not h4m).elim
        · exact qx.isPrime.mem_of_pow_mem 3 hpow
      have h1_eq : (1 : Γ(fermatQuarticScheme.{u}, Vi)) =
          -((eS (mkI (MvPolynomial.X 0))) ^ 4 + (eS (mkI (MvPolynomial.X 1))) ^ 4 +
            (eS (mkI (MvPolynomial.X 2))) ^ 4) := by
        have h0 : eS (mkI fermatAffPoly.{u}) = 0 := by
          rw [show mkI fermatAffPoly.{u} = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
        dsimp only [fermatAffPoly] at h0
        simp only [map_add, map_one, map_pow] at h0
        exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h0)
      have h1_mem : (1 : Γ(fermatQuarticScheme.{u}, Vi)) ∈ qx.asIdeal := by
        rw [h1_eq]
        exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.pow_mem_of_mem _ (hXa 0) 4 (by omega))
          (Ideal.pow_mem_of_mem _ (hXa 1) 4 (by omega)))
          (Ideal.pow_mem_of_mem _ (hXa 2) 4 (by omega)))
      exact qx.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨a, hxa⟩ := hex_a
    -- Step 4: Transfer `IsStandardSmoothOfRelativeDimension 2` to `Γ(S, S.basicOpen (sec a))`!
    let Wa : fermatQuarticScheme.{u}.Opens := fermatQuarticScheme.{u}.basicOpen (sec a)
    have hWa_aff : IsAffineOpen Wa := hVi_aff.basicOpen (sec a)
    refine ⟨⊤, isAffineOpen_top SpecComplex.{u}, Wa, hWa_aff, hxa, le_top, ?_⟩
    -- Identify `Γ(SpecComplex, ⊤) ⟶ Γ(S, Wa)` with `ULift ℂ ⟶ Localization.Away (mkI (4 t_a³))`:
    let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
      Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let eR : ULift.{u} ℂ ≃+* Γ(SpecComplex.{u}, ⊤) := eTop.symm.commRingCatIsoToRingEquiv
    have hres_le : Wa ≤ Vi := fermatQuarticScheme.{u}.basicOpen_le (sec a)
    let res : Γ(fermatQuarticScheme.{u}, Vi) →+* Γ(fermatQuarticScheme.{u}, Wa) :=
      (fermatQuarticScheme.{u}.presheaf.map (homOfLE hres_le).op).hom
    let : Algebra Γ(fermatQuarticScheme.{u}, Vi) Γ(fermatQuarticScheme.{u}, Wa) :=
      res.toAlgebra
    have : IsLocalization.Away (sec a) Γ(fermatQuarticScheme.{u}, Wa) :=
      hVi_aff.isLocalization_basicOpen (sec a)
    let eLoc : Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3)) ≃+*
        Γ(fermatQuarticScheme.{u}, Wa) :=
      IsLocalization.ringEquivOfRingEquiv
        (R := MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I)
        (P := Γ(fermatQuarticScheme.{u}, Vi))
        (M := Submonoid.powers (mkI (4 * (MvPolynomial.X a) ^ 3)))
        (T := Submonoid.powers (sec a))
        (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3)))
        Γ(fermatQuarticScheme.{u}, Wa) eS
        (by
          rw [Submonoid.map_powers]; rfl)
    have hcomm :
        ((fermatQuarticToSpecC.{u}).appLE ⊤ Wa le_top).hom.comp eR.toRingHom =
          eLoc.toRingHom.comp
            (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3)))) := by
      ext c
      have hcomp_app : (fermatQuarticToSpecC.{u}).appLE ⊤ Wa le_top =
          (projSpaceToSpecC.{u} 3).appLE ⊤ Ui le_top ≫
            fermatQuarticIncl.{u}.app Ui ≫
            fermatQuarticScheme.{u}.presheaf.map (homOfLE hres_le).op := by
        dsimp only [fermatQuarticToSpecC]
        rw [Scheme.Hom.comp_appLE fermatQuarticIncl.{u} (projSpaceToSpecC.{u} 3) ⊤ Wa le_top]
        dsimp only [Scheme.Hom.appLE]
        rw [Category.assoc]
        have hnat := fermatQuarticIncl.{u}.naturality
          (homOfLE (show Ui ≤ (projSpaceToSpecC.{u} 3) ⁻¹ᵁ ⊤ from le_top)).op
        congr 1
        rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, hcomp_app]
      change res ((fermatQuarticIncl.{u}.app Ui).hom
        (((projSpaceToSpecC.{u} 3).appLE ⊤ (projBasicOpen.{u} 3 i) le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv.hom c))) =
        eLoc (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3))) c)
      rw [projSpaceToSpecC_appLE_C.{u} i c]
      have hsub_app := fermatQuarticIdeal.{u}.subschemeι_app Ui_aff
      change res ((fermatQuarticIdeal.{u}.subschemeι.app Ui_aff).hom
        (eChart (MvPolynomial.C c))) = _
      rw [hsub_app]
      have hloc_C : eLoc (algebraMap (ULift.{u} ℂ)
            (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3))) c) =
          res (eS (mkI (MvPolynomial.C c))) := by
        rw [IsScalarTower.algebraMap_apply (ULift.{u} ℂ) (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I)
          (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3))) c]
        have hq : algebraMap (ULift.{u} ℂ) (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) c =
            mkI (MvPolynomial.C c) :=
          IsScalarTower.algebraMap_apply (ULift.{u} ℂ) (MvPolynomial (Fin 3) (ULift.{u} ℂ))
            (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) c
        rw [hq]
        exact IsLocalization.ringEquivOfRingEquiv_eq _ (mkI (MvPolynomial.C c))
      rw [hloc_C]
      rfl
    have hsm_alg : RingHom.IsStandardSmoothOfRelativeDimension 2
        (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI (4 * (MvPolynomial.X a) ^ 3)))) := by
      rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
      exact fermatQuartic_isStandardSmooth_away.{u} a
    have hcomp_sm := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eLoc hsm_alg
    rw [← hcomm] at hcomp_sm
    have hfinal := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ eR.symm hcomp_sm
    have hcancel_eR :
        (((fermatQuarticToSpecC.{u}).appLE ⊤ Wa le_top).hom.comp eR.toRingHom).comp
          eR.symm.toRingHom =
          ((fermatQuarticToSpecC.{u}).appLE ⊤ Wa le_top).hom := by
      ext z; simp
    rwa [hcancel_eR] at hfinal

-- === BÖLÜM 3: Fermat Kuartik K3 Yüzeyi Üzerinde Global Holomorf `(2, 0)`-Formu `Ω` ===

section FermatHolomorphicTwoForm

/-- Helper: explicit base `ℂ`-point `p₀ = [1 : e^{iπ/4} : 0 : 0] ∈ S(ℂ)` on the Fermat quartic. -/
def fermatQuarticBasePoint : ComplexPoints fermatQuarticToSpecC.{u} := by
  let U0 : (ProjSpaceComplex.{u} 3).Opens := projBasicOpen.{u} 3 0
  have hU0 : IsAffineOpen U0 :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} 3) (MvPolynomial.X (0 : Fin 4))
      (mem_projGrading_X 3 0) Nat.zero_lt_one
  let U0_aff : (ProjSpaceComplex.{u} 3).affineOpens := ⟨U0, hU0⟩
  let V0 : fermatQuarticScheme.{u}.Opens := fermatQuarticIncl.{u} ⁻¹ᵁ U0
  have hV0 : IsAffineOpen V0 := hU0.preimage fermatQuarticIncl.{u}
  let I : Ideal (MvPolynomial (Fin 3) (ULift.{u} ℂ)) := Ideal.span {fermatAffPoly.{u}}
  let eChart := fermatChartRingEquiv.{u} 0
  have hId_map : I.map eChart.toRingHom = fermatQuarticIdeal.{u}.ideal U0_aff := by
    rw [fermatQuarticIdeal_on_chart.{u} 0]; dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eQuot := Ideal.quotientEquiv I (fermatQuarticIdeal.{u}.ideal U0_aff) eChart hId_map.symm
  let eS : (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) ≃+* Γ(fermatQuarticScheme.{u}, V0) :=
    eQuot.trans (fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).symm.commRingCatIsoToRingEquiv
  let ζ : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)
  have hζ4 : ζ ^ 4 = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
    have harg : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  let ev0 : MvPolynomial (Fin 3) (ULift.{u} ℂ) →+* ULift.{u} ℂ :=
    (MvPolynomial.aeval (fun k : Fin 3 ↦ if k = 0 then ULift.up ζ else 0)).toRingHom
  have hker : I ≤ RingHom.ker ev0 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ev0 fermatAffPoly.{u} = 0
    apply ULift.ext
    dsimp only [fermatAffPoly, ev0]
    simp [hζ4]
  let evQ : (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) →+* ULift.{u} ℂ :=
    Ideal.Quotient.lift I ev0 (fun _ hx ↦ hker hx)
  let φ : Γ(fermatQuarticScheme.{u}, V0) ⟶ CommRingCat.of (ULift.{u} ℂ) :=
    CommRingCat.ofHom (evQ.comp eS.symm.toRingHom)
  let pt : SpecComplex.{u} ⟶ fermatQuarticScheme.{u} := Spec.map φ ≫ hV0.fromSpec
  refine ⟨pt, ?_⟩
  -- Check `pt ≫ fermatQuarticToSpecC = 𝟙 SpecComplex`:
  let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
    Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let alg : CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(fermatQuarticScheme.{u}, V0) :=
    eTop.inv ≫ fermatQuarticToSpecC.{u}.appLE ⊤ V0 le_top
  have hV0_toSpec : hV0.fromSpec ≫ fermatQuarticToSpecC.{u} = Spec.map alg := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec fermatQuarticToSpecC.{u}
        (isAffineOpen_top SpecComplex.{u}) hV0 le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have halg_φ : alg ≫ φ = 𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro c
    have hcomp_app : fermatQuarticToSpecC.{u}.appLE ⊤ V0 le_top =
        (projSpaceToSpecC.{u} 3).appLE ⊤ U0 le_top ≫ fermatQuarticIncl.{u}.app U0 := by
      dsimp only [fermatQuarticToSpecC]
      rw [Scheme.Hom.comp_appLE fermatQuarticIncl.{u} (projSpaceToSpecC.{u} 3) ⊤ V0 le_top]
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc]
      have hnat := fermatQuarticIncl.{u}.naturality
        (homOfLE (show U0 ≤ (projSpaceToSpecC.{u} 3) ⁻¹ᵁ ⊤ from le_top)).op
      congr 1
      exact hnat.symm
    change evQ (eS.symm ((fermatQuarticToSpecC.{u}.appLE ⊤ V0 le_top).hom (eTop.inv.hom c))) = c
    rw [hcomp_app]
    change evQ (eS.symm ((fermatQuarticIncl.{u}.app U0).hom
      (((projSpaceToSpecC.{u} 3).appLE ⊤ U0 le_top).hom (eTop.inv.hom c)))) = c
    rw [projSpaceToSpecC_appLE_C.{u} 0 c]
    have hsub_app := fermatQuarticIdeal.{u}.subschemeι_app U0_aff
    change evQ (eS.symm ((fermatQuarticIdeal.{u}.subschemeι.app U0_aff).hom
      (eChart (MvPolynomial.C c)))) = c
    rw [hsub_app]
    have heq_eS : (fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).inv.hom
        (Ideal.Quotient.mk (fermatQuarticIdeal.{u}.ideal U0_aff) (eChart (MvPolynomial.C c))) =
        eS (Ideal.Quotient.mk I (MvPolynomial.C c)) := rfl
    change evQ (eS.symm ((fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).inv.hom
      (Ideal.Quotient.mk (fermatQuarticIdeal.{u}.ideal U0_aff) (eChart (MvPolynomial.C c))))) = c
    rw [heq_eS, eS.symm_apply_apply]
    change ev0 (MvPolynomial.C c) = c
    simp [ev0]
  dsimp only [pt]
  rw [Category.assoc, hV0_toSpec, ← Spec.map_comp, halg_φ, Spec.map_id]

instance instNonemptyFermatQuarticComplexPoints :
    Nonempty (ComplexPoints fermatQuarticToSpecC.{u}) :=
  ⟨fermatQuarticBasePoint.{u}⟩

/-- Every complex point `x ∈ S(ℂ)` lying in `D₊(X_i)` satisfies the affine Fermat quartic
equation `1 + u₀⁴ + u₁⁴ + u₂⁴ = 0` in the standard projective chart `projSpaceOpenChart 3 i`. -/
lemma fermatQuartic_chart_eq_zero (x : ComplexPoints fermatQuarticToSpecC.{u}) (i : Fin 4)
    (hx : (ComplexPoints.map fermatQuarticIncl.{u} rfl x) ∈ projChartSet.{u} 3 i) :
    let u := projSpaceOpenChart.{u} 3 i (ComplexPoints.map fermatQuarticIncl.{u} rfl x)
    1 + (u 0) ^ 4 + (u 1) ^ 4 + (u 2) ^ 4 = 0 := by
  intro u
  let p : ComplexPoints (projSpaceToSpecC.{u} 3) := ComplexPoints.map fermatQuarticIncl.{u} rfl x
  let hp : p.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) := hx
  have hmem_Z : p.toSchemePoint ∈ fermatQuarticClosed.{u} := by
    have hr : p.toSchemePoint ∈ Set.range fermatQuarticIdeal.{u}.subschemeι :=
      ⟨x.toSchemePoint, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at hr
    exact hr
  have hF_in : fermatQuarticHomPoly.{u} ∈ p.toSchemePoint.asHomogeneousIdeal := hmem_Z rfl
  let y : Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) := ⟨p.toSchemePoint, hp⟩
  have hker_away : fermatAwayElem.{u} i ∈
      ((ProjectiveSpectrum.Proj.toSpec (projGrading.{u} 3) (MvPolynomial.X i)).base y).asIdeal :=
    (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (projGrading.{u} 3) y _).mpr hF_in
  have hlift := projPointChartLift_awayι p i hp
  let awayι := Proj.awayι (projGrading.{u} 3) (MvPolynomial.X i)
    (mem_projGrading_X 3 i) Nat.zero_lt_one
  have hspec_eq : (Spec.map (CommRingCat.ofHom (projPointChartRingHom p i hp))).base default =
      (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} 3) (MvPolynomial.X i)).base y := by
    have h1 : awayι.base ((Spec.map (CommRingCat.ofHom (projPointChartRingHom p i hp))).base
        default) = y.val := by
      have hpre : Spec.map (CommRingCat.ofHom (projPointChartRingHom p i hp)) =
          projPointChartLift p i hp := Spec.map_preimage _
      rw [hpre]
      change (projPointChartLift p i hp ≫ awayι).base default = p.toSchemePoint
      rw [hlift]; rfl
    have h2 : awayι.base ((ProjectiveSpectrum.Proj.toSpec (projGrading.{u} 3)
        (MvPolynomial.X i)).base y) = y.val := by
      change ((Proj.basicOpenIsoSpec (projGrading.{u} 3) (MvPolynomial.X i)
          (mem_projGrading_X 3 i) Nat.zero_lt_one).hom ≫ awayι).base y = y.val
      dsimp only [awayι, Proj.awayι]
      rw [Iso.hom_inv_id_assoc]
      rfl
    exact awayι.isOpenEmbedding.injective (h1.trans h2.symm)
  rw [← hspec_eq] at hker_away
  have hdef : (default : SpecComplex.{u}).asIdeal = ⊥ := by
    have h0 : (default : SpecComplex.{u}) =
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u} ℂ)) := Subsingleton.elim _ _
    rw [h0]
  have hzero : projPointChartRingHom p i hp (fermatAwayElem.{u} i) = 0 := by
    change projPointChartRingHom p i hp (fermatAwayElem.{u} i) ∈
      (default : SpecComplex.{u}).asIdeal at hker_away
    rwa [hdef, Ideal.mem_bot] at hker_away
  rw [← mvPolyEquivAway_fermatAffPoly.{u} i] at hzero
  dsimp only [fermatAffPoly] at hzero
  simp only [map_add, map_one, map_pow, MvPolynomial.rename_X] at hzero
  have hu_eq : ∀ k : Fin 3,
      (projPointChartRingHom p i hp
        (mvPolyEquivAway.{u} 3 i (MvPolynomial.X (fermatChartIdxEquiv i k)))).down =
      u k := fun k ↦ by
    have hcr : mvPolyEquivAway.{u} 3 i (MvPolynomial.X (fermatChartIdxEquiv i k)) =
        coordRatio.{u} 3 i (i.succAbove k) := MvPolynomial.eval₂Hom_X' _ _ _
    rw [hcr]
    dsimp only [u, projSpaceOpenChart]
    rw [openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hx]
    rfl
  have hdown := congrArg ULift.down hzero
  simp only [ULift.add_down, ULift.one_down, ULift.pow_down, ULift.zero_down] at hdown
  rw [hu_eq 0, hu_eq 1, hu_eq 2] at hdown
  exact hdown

/-- At `fermatQuarticBasePoint`, the point lies in chart `i = 0` with coordinates
`u = (e^{iπ/4}, 0, 0)`! -/
lemma fermatQuarticBasePoint_chart0 :
    let p := ComplexPoints.map fermatQuarticIncl.{u} rfl fermatQuarticBasePoint.{u}
    ∃ _ : p ∈ projChartSet.{u} 3 0,
      projSpaceOpenChart.{u} 3 0 p 0 = Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) ∧
      projSpaceOpenChart.{u} 3 0 p 1 = 0 ∧
      projSpaceOpenChart.{u} 3 0 p 2 = 0 := by
  intro p
  let U0 : (ProjSpaceComplex.{u} 3).Opens := projBasicOpen.{u} 3 0
  have hU0 : IsAffineOpen U0 :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} 3) (MvPolynomial.X (0 : Fin 4))
      (mem_projGrading_X 3 0) Nat.zero_lt_one
  let U0_aff : (ProjSpaceComplex.{u} 3).affineOpens := ⟨U0, hU0⟩
  let V0 : fermatQuarticScheme.{u}.Opens := fermatQuarticIncl.{u} ⁻¹ᵁ U0
  have hV0 : IsAffineOpen V0 := hU0.preimage fermatQuarticIncl.{u}
  have hp_mem : p ∈ projChartSet.{u} 3 0 := by
    change fermatQuarticIncl.{u} fermatQuarticBasePoint.{u}.toSchemePoint ∈ U0
    change fermatQuarticBasePoint.{u}.toSchemePoint ∈ V0
    have hr : fermatQuarticBasePoint.{u}.toSchemePoint ∈ Set.range hV0.fromSpec :=
      ⟨_, rfl⟩
    rwa [hV0.range_fromSpec] at hr
  refine ⟨hp_mem, ?_⟩
  let I : Ideal (MvPolynomial (Fin 3) (ULift.{u} ℂ)) := Ideal.span {fermatAffPoly.{u}}
  let eChart := fermatChartRingEquiv.{u} 0
  have hId_map : I.map eChart.toRingHom = fermatQuarticIdeal.{u}.ideal U0_aff := by
    rw [fermatQuarticIdeal_on_chart.{u} 0]; dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eQuot := Ideal.quotientEquiv I (fermatQuarticIdeal.{u}.ideal U0_aff) eChart hId_map.symm
  let eS : (MvPolynomial (Fin 3) (ULift.{u} ℂ) ⧸ I) ≃+* Γ(fermatQuarticScheme.{u}, V0) :=
    eQuot.trans (fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).symm.commRingCatIsoToRingEquiv
  let ζ : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * Complex.I)
  have hζ4 : ζ ^ 4 = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
    have harg : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  let ev0 : MvPolynomial (Fin 3) (ULift.{u} ℂ) →+* ULift.{u} ℂ :=
    (MvPolynomial.aeval (fun k : Fin 3 ↦ if k = 0 then ULift.up ζ else 0)).toRingHom
  have hker : I ≤ RingHom.ker ev0 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ev0 fermatAffPoly.{u} = 0
    apply ULift.ext; dsimp only [fermatAffPoly, ev0]; simp [hζ4]
  let evQ := Ideal.Quotient.lift I ev0 (fun _ hx ↦ hker hx)
  let φ : Γ(fermatQuarticScheme.{u}, V0) ⟶ CommRingCat.of (ULift.{u} ℂ) :=
    CommRingCat.ofHom (evQ.comp eS.symm.toRingHom)
  let eUi := Proj.basicOpenIsoAway (projGrading.{u} 3) (MvPolynomial.X (0 : Fin 4))
    (mem_projGrading_X 3 0) Nat.zero_lt_one
  let awayι := Proj.awayι (projGrading.{u} 3) (MvPolynomial.X (0 : Fin 4))
    (mem_projGrading_X 3 0) Nat.zero_lt_one
  have hring : projPointChartRingHom p 0 hp_mem =
      (eUi.hom ≫ fermatQuarticIncl.{u}.app U0 ≫ φ).hom := by
    have h1 : Spec.map (eUi.hom ≫ fermatQuarticIncl.{u}.app U0 ≫ φ) ≫ awayι = p.val := by
      have hfrom_incl : hV0.fromSpec ≫ fermatQuarticIncl.{u} =
          Spec.map (fermatQuarticIncl.{u}.app U0) ≫ hU0.fromSpec := by
        have h := IsAffineOpen.SpecMap_appLE_fromSpec fermatQuarticIncl.{u} hU0 hV0 le_rfl
        have happ : fermatQuarticIncl.{u}.appLE U0 V0 le_rfl = fermatQuarticIncl.{u}.app U0 := by
          dsimp only [Scheme.Hom.appLE]
          change fermatQuarticIncl.{u}.app U0 ≫ fermatQuarticScheme.{u}.presheaf.map (𝟙 _) = _
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
        rw [happ] at h
        exact h.symm
      have hfrom_away : Spec.map eUi.hom ≫ awayι = hU0.fromSpec := by
        dsimp only [awayι, Proj.awayι, IsAffineOpen.fromSpec]
        rw [← Category.assoc]
        congr 1
        refine (CategoryTheory.Iso.comp_inv_eq
          (Proj.basicOpenIsoSpec (projGrading.{u} 3) (MvPolynomial.X (0 : Fin 4))
            (mem_projGrading_X 3 0) Nat.zero_lt_one)).mpr ?_
        change Spec.map eUi.hom = hU0.isoSpec.inv ≫ (hU0.isoSpec.hom ≫ Spec.map eUi.hom)
        rw [CategoryTheory.Iso.inv_hom_id_assoc]
        rfl
      calc
        Spec.map (eUi.hom ≫ fermatQuarticIncl.{u}.app U0 ≫ φ) ≫ awayι
          = (Spec.map (fermatQuarticIncl.{u}.app U0 ≫ φ) ≫ Spec.map eUi.hom) ≫ awayι := by
              rw [Spec.map_comp]; rfl
        _ = (Spec.map φ ≫ Spec.map (fermatQuarticIncl.{u}.app U0)) ≫
              (Spec.map eUi.hom ≫ awayι) := by
              rw [Spec.map_comp, Category.assoc]
        _ = Spec.map φ ≫ (Spec.map (fermatQuarticIncl.{u}.app U0) ≫ hU0.fromSpec) :=
              (congrArg (fun m ↦ (Spec.map φ ≫ Spec.map (fermatQuarticIncl.{u}.app U0)) ≫ m)
                hfrom_away).trans (Category.assoc _ _ _)
        _ = (Spec.map φ ≫ hV0.fromSpec) ≫ fermatQuarticIncl.{u} := by
              rw [← hfrom_incl, Category.assoc]
        _ = p.val := rfl
    have hlift_eq : projPointChartLift p 0 hp_mem =
        Spec.map (eUi.hom ≫ fermatQuarticIncl.{u}.app U0 ≫ φ) :=
      (cancel_mono awayι).mp ((projPointChartLift_awayι p 0 hp_mem).trans h1.symm)
    dsimp only [projPointChartRingHom]
    rw [hlift_eq, Spec.preimage_map]
  have hcoord : ∀ k : Fin 3,
      projSpaceOpenChart.{u} 3 0 p k = if k = 0 then ζ else 0 := fun k ↦ by
    dsimp only [projSpaceOpenChart]
    rw [openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hp_mem]
    change (projPointChartRingHom p 0 hp_mem
      (coordRatio.{u} 3 0 ((0 : Fin 4).succAbove k))).down = _
    rw [hring]
    have heChart_X : eUi.hom.hom (coordRatio.{u} 3 0 ((0 : Fin 4).succAbove k)) =
        eChart (MvPolynomial.X k) := by
      have hcr : mvPolyEquivAway.{u} 3 0 (MvPolynomial.X (fermatChartIdxEquiv 0 k)) =
          coordRatio.{u} 3 0 ((0 : Fin 4).succAbove k) :=
        fermat_mvPolyEquivAway_X.{u} 0 (fermatChartIdxEquiv 0 k)
      change eUi.hom.hom (coordRatio.{u} 3 0 ((0 : Fin 4).succAbove k)) =
        eUi.hom.hom (mvPolyEquivAway.{u} 3 0
          (MvPolynomial.rename (fermatChartIdxEquiv 0) (MvPolynomial.X k)))
      rw [MvPolynomial.rename_X, hcr]
    change (φ.hom ((fermatQuarticIncl.{u}.app U0).hom
      (eUi.hom.hom (coordRatio.{u} 3 0 ((0 : Fin 4).succAbove k))))).down = _
    rw [heChart_X]
    have hsub := fermatQuarticIdeal.{u}.subschemeι_app U0_aff
    change (φ.hom ((fermatQuarticIdeal.{u}.subschemeι.app U0_aff).hom
      (eChart (MvPolynomial.X k)))).down = _
    rw [hsub]
    have heq_eS : (fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).inv.hom
        (Ideal.Quotient.mk (fermatQuarticIdeal.{u}.ideal U0_aff) (eChart (MvPolynomial.X k))) =
        eS (Ideal.Quotient.mk I (MvPolynomial.X k)) := rfl
    change (evQ (eS.symm ((fermatQuarticIdeal.{u}.subschemeObjIso U0_aff).inv.hom
      (Ideal.Quotient.mk (fermatQuarticIdeal.{u}.ideal U0_aff) (eChart (MvPolynomial.X k)))))).down
      = _
    rw [heq_eS, eS.symm_apply_apply]
    change (ev0 (MvPolynomial.X k)).down = _
    dsimp only [ev0]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    split_ifs <;> rfl
  exact ⟨by simpa using hcoord 0, by simpa using hcoord 1, by simpa using hcoord 2⟩

/-- Every complex point of `S(ℂ)` has a chart `i : Fin 4` and coordinate `a : Fin 3` with
`projSpaceOpenChart 3 i (ι x) a ≠ 0`! -/
lemma fermatQuartic_exists_chart_coord_ne_zero (x : ComplexPoints fermatQuarticToSpecC.{u}) :
    ∃ (i : Fin 4) (a : Fin 3),
      ComplexPoints.map fermatQuarticIncl.{u} rfl x ∈ projChartSet.{u} 3 i ∧
      projSpaceOpenChart.{u} 3 i (ComplexPoints.map fermatQuarticIncl.{u} rfl x) a ≠ 0 := by
  let p := ComplexPoints.map fermatQuarticIncl.{u} rfl x
  have htop : ⨆ i : Fin 4, Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} 3) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X 3 i⟩) (adjoin_X_eq_top.{u} 3)
  have hmem : p.toSchemePoint ∈
      ⨆ i : Fin 4, Proj.basicOpen (projGrading.{u} 3) (MvPolynomial.X i) := by rw [htop]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  have hsum := fermatQuartic_chart_eq_zero.{u} x i hi
  by_contra h
  push Not at h
  have h0 := h i 0 hi
  have h1 := h i 1 hi
  have h2 := h i 2 hi
  simp only [h0, h1, h2, zero_pow (by decide : 4 ≠ 0), add_zero] at hsum
  exact one_ne_zero hsum

/-- Helper: standard `projSpaceOpenChart 3 i` belongs to the atlas of `ℙ³_ℂ(ℂ)`. -/
lemma projSpaceOpenChart_mem_atlas (i : Fin 4) :
    projSpaceOpenChart.{u} 3 i ∈
      atlas (Fin 3 → ℂ) (ComplexPoints (projSpaceToSpecC.{u} 3)) :=
  ⟨i, rfl⟩

/-- Helper: case split on `Fin 3` yielding literal `0`, `1`, `2`. -/
lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (a : Fin 3) : P a := by
  fin_cases a <;> assumption

/-- Helper: explicit values of `Fin.succAbove` on `Fin 3`. -/
lemma fin3_succAbove_0_0 : (0 : Fin 3).succAbove 0 = 1 := by decide
lemma fin3_succAbove_0_1 : (0 : Fin 3).succAbove 1 = 2 := by decide
lemma fin3_succAbove_1_0 : (1 : Fin 3).succAbove 0 = 0 := by decide
lemma fin3_succAbove_1_1 : (1 : Fin 3).succAbove 1 = 2 := by decide
lemma fin3_succAbove_2_0 : (2 : Fin 3).succAbove 0 = 0 := by decide
lemma fin3_succAbove_2_1 : (2 : Fin 3).succAbove 1 = 1 := by decide

/-- Elementary `2 × 2` alternating determinant form `du_{b₀} ∧ du_{b₁}` pulled back by an
`ℝ`-linear map `L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ)`. -/
def fermatDet2Form (L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ)) (b₀ b₁ : Fin 3) :
    (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  altWedge
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℂ) ℂ (0 : Fin 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₀).comp L))
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℂ) ℂ (0 : Fin 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₁).comp L))

lemma fermatDet2Form_apply (L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ)) (b₀ b₁ : Fin 3)
    (v : Fin 2 → Fin 2 → ℂ) :
    fermatDet2Form L b₀ b₁ v =
      L (v 0) b₀ * L (v 1) b₁ - L (v 1) b₀ * L (v 0) b₁ := by
  have h := altWedge_eq_perm_sum
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℂ) ℂ (0 : Fin 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₀).comp L))
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℂ) ℂ (0 : Fin 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₁).comp L)) v
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, one_mul] at h
  dsimp only [fermatDet2Form]
  rw [h, Fintype.sum_equiv (Equiv.permCongr (Equiv.refl (Fin 2))) _ _ (fun _ ↦ rfl)]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  rw [hperm, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp only [map_one, Units.val_one, one_smul, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.val_neg, neg_smul, Equiv.Perm.coe_one, id_eq]
  change L (v 0) b₀ * L (v 1) b₁ + -(L (v 1) b₀ * L (v 0) b₁) = _
  ring

/-- Helper: `L ↦ fermatDet2Form L b₀ b₁` is smooth (`ContDiff ℝ ∞`) as a quadratic map. -/
lemma fermatDet2Form_contDiff (b₀ b₁ : Fin 3) :
    ContDiff ℝ ∞ (fun L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ) ↦ fermatDet2Form L b₀ b₁) := by
  let P₀ : ((Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ)) →L[ℝ] ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin 2 → ℂ) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (Fin 2 → ℂ) (Fin 3 → ℂ) ℂ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₀))
  let P₁ : ((Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ)) →L[ℝ] ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin 2 → ℂ) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (Fin 2 → ℂ) (Fin 3 → ℂ) ℂ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) b₁))
  let W : ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ]
      ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous₂
      { toFun := fun α ↦
          { toFun := fun β ↦ altWedge α β
            map_add' := fun β₁ β₂ ↦ altWedge_add_right α β₁ β₂
            map_smul' := fun r β ↦ by
              change altWedge α (r • β) = r • altWedge α β
              ext v
              have hr : r • β = ((r : ℂ) • β) := rfl
              have hr2 : r • altWedge α β = ((r : ℂ) • altWedge α β) := rfl
              rw [hr, hr2, altWedge_smul_right] }
        map_add' := fun α₁ α₂ ↦ by
          ext β v
          exact congrArg (fun F ↦ F v) (altWedge_add_left α₁ α₂ β)
        map_smul' := fun r α ↦ by
          ext β v
          have hr : r • α = ((r : ℂ) • α) := rfl
          have hr2 : r • altWedge α β = ((r : ℂ) • altWedge α β) := rfl
          change altWedge (r • α) β v = (r • altWedge α β) v
          rw [hr, hr2, altWedge_smul_left] }
      (Fintype.card (Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)) : ℝ)
      (fun α β ↦ altWedge_norm_le α β)
  have hfun : (fun L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ) ↦ fermatDet2Form L b₀ b₁) =
      (fun p : ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) × ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) ↦ W p.1 p.2) ∘
        (fun L ↦ (P₀ L, P₁ L)) := by
    funext L
    ext v
    rfl
  rw [hfun]
  exact W.isBoundedBilinearMap.contDiff.comp (P₀.contDiff.prodMk P₁.contDiff)

/-- Local Poincaré residue `(2, 0)`-form in projective chart `(i, a)` (`b₀ = a.succAbove 0`,
`b₁ = a.succAbove 1`) pulled back to an arbitrary manifold chart `e` of `S(ℂ)` at `w`. -/
def fermatLocalForm (i : Fin 4) (a : Fin 3)
    (e : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      OpenPartialHomeomorph (ComplexPoints fermatQuarticToSpecC.{u}) (Fin 2 → ℂ))
    (w : Fin 2 → ℂ) : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  let fi : (Fin 2 → ℂ) → (Fin 3 → ℂ) := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
  let L : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ) := fderiv ℝ fi w
  (((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ))) / (4 * (fi w a) ^ 3)) •
    fermatDet2Form L (a.succAbove 0) (a.succAbove 1)

/-- Tangent Fermat quartic relation: for any chart `e` of `S(ℂ)`, `w ∈ e.target`, and
`ι(e.symm w) ∈ D₊(X_i)`, the differential `L = fderiv ℝ (e_i ∘ ι ∘ e.symm) w` satisfies
`(u 0)^3 * L v 0 + (u 1)^3 * L v 1 + (u 2)^3 * L v 2 = 0`! -/
lemma fermatLocalForm_tangent_rel (i : Fin 4)
    {e : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      OpenPartialHomeomorph (ComplexPoints fermatQuarticToSpecC.{u}) (Fin 2 → ℂ)}
    (he : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      e ∈ atlas (Fin 2 → ℂ) (ComplexPoints fermatQuarticToSpecC.{u}))
    {w : Fin 2 → ℂ} (hw : w ∈ e.target)
    (hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i)
    (v : Fin 2 → ℂ) :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
    let fi := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
    let u := fi w
    let L := fderiv ℝ fi w
    (u 0) ^ 3 * L v 0 + (u 1) ^ 3 * L v 1 + (u 2) ^ 3 * L v 2 = 0 := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  let fi : (Fin 2 → ℂ) → (Fin 3 → ℂ) := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
  let U : Set (Fin 2 → ℂ) := e.target ∩ e.symm ⁻¹' (ι.toFun ⁻¹' projChartSet.{u} 3 i)
  have hU_open : IsOpen U :=
    e.isOpen_inter_preimage_symm ((isOpen_projChartSet.{u} 3 i).preimage ι.contMDiff.continuous)
  have hwU : w ∈ U := ⟨hw, hi⟩
  have hch_mem : projSpaceOpenChart.{u} 3 i ∈
      atlas (Fin 3 → ℂ) (ComplexPoints (projSpaceToSpecC.{u} 3)) :=
    projSpaceOpenChart_mem_atlas.{u} i
  have hfi_cd : ContDiffAt ℂ ω fi w :=
    (ι.toHolomorphicMap.contDiffOn_inCharts he hch_mem).contDiffAt (hU_open.mem_nhds hwU)
  have hfi_diff : DifferentiableAt ℝ fi w :=
    (hfi_cd.differentiableAt (by simp)).restrictScalars ℝ
  let F : (Fin 2 → ℂ) → ℂ := fun t ↦ 1 + (fi t 0) ^ 4 + (fi t 1) ^ 4 + (fi t 2) ^ 4
  have hF_zero : F =ᶠ[𝓝 w] 0 := by
    filter_upwards [hU_open.mem_nhds hwU] with t ht
    exact fermatQuartic_chart_eq_zero.{u} (e.symm t) i ht.2
  have hcoord : ∀ k : Fin 3, HasFDerivAt (fun t ↦ fi t k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp (fderiv ℝ fi w)) w :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).hasFDerivAt.comp w
      hfi_diff.hasFDerivAt
  have hpow : ∀ k : Fin 3, HasFDerivAt (fun t ↦ (fi t k) ^ 4)
      ((4 * (fi w k) ^ 3) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp (fderiv ℝ fi w))) w :=
    fun k ↦ by
      have h1 := ((hasDerivAt_pow 4 (fi w k)).hasFDerivAt.restrictScalars ℝ).comp w (hcoord k)
      have heq : (((ContinuousLinearMap.toSpanSingleton ℂ
            ((4 : ℕ) * (fi w k) ^ (4 - 1))).restrictScalars ℝ).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp
              (fderiv ℝ fi w))) =
          (4 * (fi w k) ^ 3) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp
              (fderiv ℝ fi w)) := by
        ext u
        simp [mul_comm]
      rwa [heq] at h1
  have hF_deriv : HasFDerivAt F
      ((4 * (fi w 0) ^ 3) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0).comp (fderiv ℝ fi w)) +
        (4 * (fi w 1) ^ 3) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).comp (fderiv ℝ fi w)) +
        (4 * (fi w 2) ^ 3) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).comp (fderiv ℝ fi w)))
      w := by
    have h0 := (hasFDerivAt_const (1 : ℂ) w).add (hpow 0)
    rw [zero_add] at h0
    exact (h0.add (hpow 1)).add (hpow 2)
  have hF_fderiv0 : fderiv ℝ F w = 0 := by
    rw [hF_zero.fderiv_eq]
    exact fderiv_const_apply (0 : ℂ)
  have hev := congrArg (fun D : (Fin 2 → ℂ) →L[ℝ] ℂ ↦ D v) (hF_deriv.fderiv.symm.trans hF_fderiv0)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul] at hev
  have h4 : (4 : ℂ) * ((fi w 0) ^ 3 * fderiv ℝ fi w v 0 + (fi w 1) ^ 3 * fderiv ℝ fi w v 1 +
      (fi w 2) ^ 3 * fderiv ℝ fi w v 2) = 0 := by linear_combination hev
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- **Overlap Independence 1 (Same Projective Chart `i`, Any Two Nonzero Coordinates `a₁, a₂`)**. -/
lemma fermatLocalForm_indep_coord (i : Fin 4) (a₁ a₂ : Fin 3)
    {e : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      OpenPartialHomeomorph (ComplexPoints fermatQuarticToSpecC.{u}) (Fin 2 → ℂ)}
    (he : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      e ∈ atlas (Fin 2 → ℂ) (ComplexPoints fermatQuarticToSpecC.{u}))
    {w : Fin 2 → ℂ} (hw : w ∈ e.target)
    (hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i)
    (ha₁ : projSpaceOpenChart.{u} 3 i
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a₁ ≠ 0)
    (ha₂ : projSpaceOpenChart.{u} 3 i
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a₂ ≠ 0) :
    fermatLocalForm.{u} i a₁ e w = fermatLocalForm.{u} i a₂ e w := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  let fi := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
  let u := fi w
  let L := fderiv ℝ fi w
  ext v
  have hrel0 := fermatLocalForm_tangent_rel.{u} i he hw hi (v 0)
  have hrel1 := fermatLocalForm_tangent_rel.{u} i he hw hi (v 1)
  have h1 : (4 * (u a₁) ^ 3) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₁)
  have h2 : (4 * (u a₂) ^ 3) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₂)
  dsimp only [fermatLocalForm]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    fermatDet2Form_apply, fermatDet2Form_apply, smul_eq_mul, smul_eq_mul]
  change ((-1 : ℂ) ^ ((i : ℕ) + (a₁ : ℕ)) / (4 * (u a₁) ^ 3)) *
      (L (v 0) (a₁.succAbove 0) * L (v 1) (a₁.succAbove 1) -
        L (v 1) (a₁.succAbove 0) * L (v 0) (a₁.succAbove 1)) =
    ((-1 : ℂ) ^ ((i : ℕ) + (a₂ : ℕ)) / (4 * (u a₂) ^ 3)) *
      (L (v 0) (a₂.succAbove 0) * L (v 1) (a₂.succAbove 1) -
        L (v 1) (a₂.succAbove 0) * L (v 0) (a₂.succAbove 1))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h1 h2]
  change (u 0) ^ 3 * L (v 0) 0 + (u 1) ^ 3 * L (v 0) 1 + (u 2) ^ 3 * L (v 0) 2 = 0 at hrel0
  change (u 0) ^ 3 * L (v 1) 0 + (u 1) ^ 3 * L (v 1) 1 + (u 2) ^ 3 * L (v 1) 2 = 0 at hrel1
  clear h1 h2 ha₁ ha₂
  revert a₁ a₂
  refine fin3_cases ?_ ?_ ?_
  · refine fin3_cases ?_ ?_ ?_
    · rfl
    · simp only [Fin.val_zero, Fin.val_one, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_1_0, fin3_succAbove_1_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 1) 2 * hrel0 - L (v 0) 2 * hrel1)
    · simp only [Fin.val_zero, Fin.val_two, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 0) 1 * hrel1 - L (v 1) 1 * hrel0)
  · refine fin3_cases ?_ ?_ ?_
    · simp only [Fin.val_zero, Fin.val_one, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_1_0, fin3_succAbove_1_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 0) 2 * hrel1 - L (v 1) 2 * hrel0)
    · rfl
    · simp only [Fin.val_one, Fin.val_two, fin3_succAbove_1_0, fin3_succAbove_1_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 1) 0 * hrel0 - L (v 0) 0 * hrel1)
  · refine fin3_cases ?_ ?_ ?_
    · simp only [Fin.val_zero, Fin.val_two, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 1) 1 * hrel0 - L (v 0) 1 * hrel1)
    · simp only [Fin.val_one, Fin.val_two, fin3_succAbove_1_0, fin3_succAbove_1_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, pow_add]
      linear_combination (-1 : ℂ) ^ (i : ℕ) * 4 * (L (v 0) 0 * hrel1 - L (v 1) 0 * hrel0)
    · rfl

/-- **Overlap Independence 2 (Any Two Projective Charts `i₁, i₂`)**:
proves the Poincaré residue `(2, 0)`-form `fermatLocalForm` is independent of `(i, a)`. -/
lemma fermatLocalForm_indep_chart (i₁ i₂ : Fin 4) (a₁ a₂ : Fin 3)
    {e : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      OpenPartialHomeomorph (ComplexPoints fermatQuarticToSpecC.{u}) (Fin 2 → ℂ)}
    (he : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      e ∈ atlas (Fin 2 → ℂ) (ComplexPoints fermatQuarticToSpecC.{u}))
    {w : Fin 2 → ℂ} (hw : w ∈ e.target)
    (hi₁ : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i₁)
    (hi₂ : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i₂)
    (ha₁ : projSpaceOpenChart.{u} 3 i₁
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a₁ ≠ 0)
    (ha₂ : projSpaceOpenChart.{u} 3 i₂
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a₂ ≠ 0) :
    fermatLocalForm.{u} i₁ a₁ e w = fermatLocalForm.{u} i₂ a₂ e w := by
  by_cases heq : i₁ = i₂
  · subst heq
    exact fermatLocalForm_indep_coord.{u} i₁ a₁ a₂ he hw hi₁ ha₁ ha₂
  -- Choose `c₁, c₂ : Fin 3` with `i₁.succAbove c₁ = i₂` and `i₂.succAbove c₂ = i₁`:
  obtain ⟨c₁, hc₁⟩ := Fin.exists_succAbove_eq (Ne.symm heq)
  obtain ⟨c₂, hc₂⟩ := Fin.exists_succAbove_eq heq
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  let f₁ : (Fin 2 → ℂ) → (Fin 3 → ℂ) := projSpaceOpenChart.{u} 3 i₁ ∘ ι.toFun ∘ e.symm
  let f₂ : (Fin 2 → ℂ) → (Fin 3 → ℂ) := projSpaceOpenChart.{u} 3 i₂ ∘ ι.toFun ∘ e.symm
  have htr_w : f₁ w ∈ ((projSpaceOpenChart.{u} 3 i₁).symm.trans
      (projSpaceOpenChart.{u} 3 i₂)).source := by
    refine ⟨trivial, ?_⟩
    change (projSpaceOpenChart.{u} 3 i₁).symm ((projSpaceOpenChart.{u} 3 i₁) (ι.toFun (e.symm w))) ∈
      projChartSet.{u} 3 i₂
    change (projSpaceOpenChart.{u} 3 i₁).symm
        ((projSpaceOpenChart.{u} 3 i₁) (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w))) ∈
      projChartSet.{u} 3 i₂
    rw [(projSpaceOpenChart.{u} 3 i₁).left_inv hi₁]
    exact hi₂
  have htr_data := projSpaceOpenChart_transition_eq.{u} i₁ i₂ htr_w
  have ht_ne : f₁ w c₁ ≠ 0 := by
    have h1 := htr_data.1
    rw [← hc₁, Fin.insertNth_apply_succAbove] at h1
    exact h1
  have htr_w2 : f₂ w ∈ ((projSpaceOpenChart.{u} 3 i₂).symm.trans
      (projSpaceOpenChart.{u} 3 i₁)).source := by
    refine ⟨trivial, ?_⟩
    change (projSpaceOpenChart.{u} 3 i₂).symm
        ((projSpaceOpenChart.{u} 3 i₂) (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w))) ∈
      projChartSet.{u} 3 i₁
    rw [(projSpaceOpenChart.{u} 3 i₂).left_inv hi₂]
    exact hi₁
  have hs_ne : f₂ w c₂ ≠ 0 := by
    have h1 := (projSpaceOpenChart_transition_eq.{u} i₂ i₁ htr_w2).1
    rw [← hc₂, Fin.insertNth_apply_succAbove] at h1
    exact h1
  -- Reduce to comparing `(i₁, c₁)` with `(i₂, c₂)` via `fermatLocalForm_indep_coord`:
  rw [fermatLocalForm_indep_coord.{u} i₁ a₁ c₁ he hw hi₁ ha₁ ht_ne,
    fermatLocalForm_indep_coord.{u} i₂ a₂ c₂ he hw hi₂ ha₂ hs_ne]
  -- On a neighborhood of `w`, `f₂ = transition ∘ f₁`, so compute `f₂ w` and `fderiv ℝ f₂ w`:
  let U : Set (Fin 2 → ℂ) := e.target ∩ e.symm ⁻¹' (ι.toFun ⁻¹'
    (projChartSet.{u} 3 i₁ ∩ projChartSet.{u} 3 i₂))
  have hU_open : IsOpen U :=
    e.isOpen_inter_preimage_symm (((isOpen_projChartSet.{u} 3 i₁).inter
      (isOpen_projChartSet.{u} 3 i₂)).preimage ι.contMDiff.continuous)
  have hwU : w ∈ U := ⟨hw, hi₁, hi₂⟩
  have hf₁_diff : DifferentiableAt ℝ f₁ w := by
    have hcd : ContDiffAt ℂ ω f₁ w :=
      (ι.toHolomorphicMap.contDiffOn_inCharts he (projSpaceOpenChart_mem_atlas.{u} i₁)).contDiffAt
        ((e.isOpen_inter_preimage_symm
          ((isOpen_projChartSet.{u} 3 i₁).preimage ι.contMDiff.continuous)).mem_nhds ⟨hw, hi₁⟩)
    exact (hcd.differentiableAt (by simp)).restrictScalars ℝ
  have hf₂_eq : ∀ k : Fin 3,
      (fun t ↦ f₂ t k) =ᶠ[𝓝 w]
        fun t ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i₁ (1 : ℂ) (f₁ t)) (i₂.succAbove k) / f₁ t c₁ := by
    intro k
    filter_upwards [hU_open.mem_nhds hwU] with t ht
    have htr_t : f₁ t ∈ ((projSpaceOpenChart.{u} 3 i₁).symm.trans
        (projSpaceOpenChart.{u} 3 i₂)).source := by
      refine ⟨trivial, ?_⟩
      change (projSpaceOpenChart.{u} 3 i₁).symm ((projSpaceOpenChart.{u} 3 i₁)
        (ι.toFun (e.symm t))) ∈ projChartSet.{u} 3 i₂
      rw [(projSpaceOpenChart.{u} 3 i₁).left_inv ht.2.1]
      exact ht.2.2
    have h1 := congrFun (projSpaceOpenChart_transition_eq.{u} i₁ i₂ htr_t).2 k
    have hden : (Fin.insertNth (α := fun _ ↦ ℂ) i₁ (1 : ℂ) (f₁ t)) i₂ = f₁ t c₁ := by
      rw [← hc₁, Fin.insertNth_apply_succAbove]
    rw [hden] at h1
    change projSpaceOpenChart.{u} 3 i₂ (ι.toFun (e.symm t)) k = _
    rw [← (projSpaceOpenChart.{u} 3 i₁).left_inv ht.2.1]
    exact h1
  -- Show `(i₁.succAbove (c₁.succAbove m)) = (i₂.succAbove (c₂.succAbove m))` for `m : Fin 2`!
  have hpair_eq : ∀ m : Fin 2, i₁.succAbove (c₁.succAbove m) = i₂.succAbove (c₂.succAbove m) := by
    intro m
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (heq rfl).elim | (
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases m <;>
        first | (exfalso; revert hc₁; decide) | (exfalso; revert hc₂; decide) | decide)
  -- Sign parity: `(-1)^(i₂ + c₂) = - (-1)^(i₁ + c₁)` for ALL `i₁ ≠ i₂`!
  have hsign : (-1 : ℂ) ^ ((i₂ : ℕ) + (c₂ : ℕ)) = -((-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ))) := by
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (heq rfl).elim | (
      fin_cases c₁ <;> fin_cases c₂ <;>
        first | (exfalso; revert hc₁; decide) | (exfalso; revert hc₂; decide) | norm_num)
  -- Evaluate `f₂ w c₂ = 1 / f₁ w c₁`:
  have hf2_c2 : f₂ w c₂ = (f₁ w c₁)⁻¹ := by
    have h1 := (hf₂_eq c₂).self_of_nhds
    dsimp only at h1
    rw [hc₂, Fin.insertNth_apply_same, one_div] at h1
    exact h1
  -- Evaluate `fderiv ℝ f₂ w v (c₂.succAbove m)` via the quotient rule for `m = 0, 1`:
  let u := f₁ w
  let L₁ := fderiv ℝ f₁ w
  let L₂ := fderiv ℝ f₂ w
  let b₀ := c₁.succAbove 0
  let b₁ := c₁.succAbove 1
  have hL₂_quot : ∀ (m : Fin 2) (v : Fin 2 → ℂ),
      L₂ v (c₂.succAbove m) =
        (u c₁ * L₁ v (c₁.succAbove m) - u (c₁.succAbove m) * L₁ v c₁) / (u c₁) ^ 2 := by
    intro m v
    let numF : (Fin 2 → ℂ) → ℂ := fun t ↦ f₁ t (c₁.succAbove m)
    let denF : (Fin 2 → ℂ) → ℂ := fun t ↦ f₁ t c₁
    have hloc : (fun t ↦ f₂ t (c₂.succAbove m)) =ᶠ[𝓝 w] fun t ↦ numF t * (denF t)⁻¹ := by
      filter_upwards [hf₂_eq (c₂.succAbove m)] with t ht
      rw [ht, ← hpair_eq m, Fin.insertNth_apply_succAbove, div_eq_mul_inv]
    have hnum_d : HasFDerivAt numF
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) (c₁.succAbove m)).comp L₁)
        w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
        (c₁.succAbove m)).hasFDerivAt.comp w hf₁_diff.hasFDerivAt
    have hden_d : HasFDerivAt denF
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) c₁).comp L₁) w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) c₁).hasFDerivAt.comp w
        hf₁_diff.hasFDerivAt
    have hinv_d := ((hasDerivAt_inv ht_ne).hasFDerivAt.restrictScalars ℝ).comp w hden_d
    have hdiv_d := hnum_d.mul hinv_d
    have hf₂_diff : DifferentiableAt ℝ f₂ w := by
      have hcd : ContDiffAt ℂ ω f₂ w :=
        (ι.toHolomorphicMap.contDiffOn_inCharts he
          (projSpaceOpenChart_mem_atlas.{u} i₂)).contDiffAt
          ((e.isOpen_inter_preimage_symm
            ((isOpen_projChartSet.{u} 3 i₂).preimage ι.contMDiff.continuous)).mem_nhds ⟨hw, hi₂⟩)
      exact (hcd.differentiableAt (by simp)).restrictScalars ℝ
    have hL2_k : HasFDerivAt (fun t ↦ f₂ t (c₂.succAbove m))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) (c₂.succAbove m)).comp L₂)
        w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
        (c₂.succAbove m)).hasFDerivAt.comp w hf₂_diff.hasFDerivAt
    have hEq := (hL2_k.fderiv.symm.trans hloc.fderiv_eq).trans hdiv_d.fderiv
    have hev := congrArg (fun D : (Fin 2 → ℂ) →L[ℝ] ℂ ↦ D v) hEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul] at hev
    rw [hev]
    change numF w * (L₁ v c₁ * (-(denF w ^ 2)⁻¹)) + (denF w)⁻¹ * L₁ v (c₁.succAbove m) = _
    change u (c₁.succAbove m) * (L₁ v c₁ * (-(u c₁ ^ 2)⁻¹)) + (u c₁)⁻¹ * L₁ v (c₁.succAbove m) = _
    have hut_ne : u c₁ ≠ 0 := ht_ne
    field_simp [hut_ne]
    ring
  -- Now verify `fermatLocalForm i₁ c₁ e w = fermatLocalForm i₂ c₂ e w` by pure algebra!
  ext v
  dsimp only [fermatLocalForm]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    fermatDet2Form_apply, fermatDet2Form_apply, smul_eq_mul, smul_eq_mul]
  change ((-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) / (4 * (u c₁) ^ 3)) *
      (L₁ (v 0) b₀ * L₁ (v 1) b₁ - L₁ (v 1) b₀ * L₁ (v 0) b₁) =
    ((-1 : ℂ) ^ ((i₂ : ℕ) + (c₂ : ℕ)) / (4 * (f₂ w c₂) ^ 3)) *
      (L₂ (v 0) (c₂.succAbove 0) * L₂ (v 1) (c₂.succAbove 1) -
        L₂ (v 1) (c₂.succAbove 0) * L₂ (v 0) (c₂.succAbove 1))
  rw [hsign, hf2_c2, hL₂_quot 0 (v 0), hL₂_quot 1 (v 1), hL₂_quot 0 (v 1), hL₂_quot 1 (v 0)]
  have hsum_u : 1 + (u c₁) ^ 4 + (u b₀) ^ 4 + (u b₁) ^ 4 = 0 := by
    have h0 := fermatQuartic_chart_eq_zero.{u} (e.symm w) i₁ hi₁
    change 1 + (u 0) ^ 4 + (u 1) ^ 4 + (u 2) ^ 4 = 0 at h0
    dsimp only [b₀, b₁]
    refine fin3_cases (P := fun c ↦
      1 + (u c) ^ 4 + (u (c.succAbove 0)) ^ 4 + (u (c.succAbove 1)) ^ 4 = 0) ?_ ?_ ?_ c₁
    · simp only [fin3_succAbove_0_0, fin3_succAbove_0_1]; linear_combination h0
    · simp only [fin3_succAbove_1_0, fin3_succAbove_1_1]; linear_combination h0
    · simp only [fin3_succAbove_2_0, fin3_succAbove_2_1]; linear_combination h0
  have hrel0 : (u c₁) ^ 3 * L₁ (v 0) c₁ + (u b₀) ^ 3 * L₁ (v 0) b₀ +
      (u b₁) ^ 3 * L₁ (v 0) b₁ = 0 := by
    have h0 := fermatLocalForm_tangent_rel.{u} i₁ he hw hi₁ (v 0)
    change (u 0) ^ 3 * L₁ (v 0) 0 + (u 1) ^ 3 * L₁ (v 0) 1 + (u 2) ^ 3 * L₁ (v 0) 2 = 0 at h0
    dsimp only [b₀, b₁]
    refine fin3_cases (P := fun c ↦
      (u c) ^ 3 * L₁ (v 0) c + (u (c.succAbove 0)) ^ 3 * L₁ (v 0) (c.succAbove 0) +
        (u (c.succAbove 1)) ^ 3 * L₁ (v 0) (c.succAbove 1) = 0) ?_ ?_ ?_ c₁
    · simp only [fin3_succAbove_0_0, fin3_succAbove_0_1]; linear_combination h0
    · simp only [fin3_succAbove_1_0, fin3_succAbove_1_1]; linear_combination h0
    · simp only [fin3_succAbove_2_0, fin3_succAbove_2_1]; linear_combination h0
  have hrel1 : (u c₁) ^ 3 * L₁ (v 1) c₁ + (u b₀) ^ 3 * L₁ (v 1) b₀ +
      (u b₁) ^ 3 * L₁ (v 1) b₁ = 0 := by
    have h0 := fermatLocalForm_tangent_rel.{u} i₁ he hw hi₁ (v 1)
    change (u 0) ^ 3 * L₁ (v 1) 0 + (u 1) ^ 3 * L₁ (v 1) 1 + (u 2) ^ 3 * L₁ (v 1) 2 = 0 at h0
    dsimp only [b₀, b₁]
    refine fin3_cases (P := fun c ↦
      (u c) ^ 3 * L₁ (v 1) c + (u (c.succAbove 0)) ^ 3 * L₁ (v 1) (c.succAbove 0) +
        (u (c.succAbove 1)) ^ 3 * L₁ (v 1) (c.succAbove 1) = 0) ?_ ?_ ?_ c₁
    · simp only [fin3_succAbove_0_0, fin3_succAbove_0_1]; linear_combination h0
    · simp only [fin3_succAbove_1_0, fin3_succAbove_1_1]; linear_combination h0
    · simp only [fin3_succAbove_2_0, fin3_succAbove_2_1]; linear_combination h0
  have hut_ne : u c₁ ≠ 0 := ht_ne
  have h4u3 : (4 : ℂ) * (u c₁) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hut_ne)
  apply mul_left_cancel₀ h4u3
  have hLHS : (4 * (u c₁) ^ 3) *
      (((-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) / (4 * (u c₁) ^ 3)) *
        (L₁ (v 0) b₀ * L₁ (v 1) b₁ - L₁ (v 1) b₀ * L₁ (v 0) b₁)) =
      (-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) *
        (L₁ (v 0) b₀ * L₁ (v 1) b₁ - L₁ (v 1) b₀ * L₁ (v 0) b₁) := by
    field_simp [hut_ne]
  have hRHS : (4 * (u c₁) ^ 3) *
      ((-((-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ))) / (4 * ((u c₁)⁻¹) ^ 3)) *
        ((u c₁ * L₁ (v 0) b₀ - u b₀ * L₁ (v 0) c₁) / (u c₁) ^ 2 *
          ((u c₁ * L₁ (v 1) b₁ - u b₁ * L₁ (v 1) c₁) / (u c₁) ^ 2) -
         (u c₁ * L₁ (v 1) b₀ - u b₀ * L₁ (v 1) c₁) / (u c₁) ^ 2 *
          ((u c₁ * L₁ (v 0) b₁ - u b₁ * L₁ (v 0) c₁) / (u c₁) ^ 2))) =
      -((-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ))) * (u c₁) ^ 2 *
        ((u c₁ * L₁ (v 0) b₀ - u b₀ * L₁ (v 0) c₁) *
          (u c₁ * L₁ (v 1) b₁ - u b₁ * L₁ (v 1) c₁) -
         (u c₁ * L₁ (v 1) b₀ - u b₀ * L₁ (v 1) c₁) *
          (u c₁ * L₁ (v 0) b₁ - u b₁ * L₁ (v 0) c₁)) := by
    field_simp [hut_ne]
  rw [hLHS, hRHS]
  linear_combination
    (-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) *
      (L₁ (v 0) b₀ * L₁ (v 1) b₁ - L₁ (v 1) b₀ * L₁ (v 0) b₁) * hsum_u -
    (-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) *
      (u b₁ * L₁ (v 0) b₀ - u b₀ * L₁ (v 0) b₁) * hrel1 +
    (-1 : ℂ) ^ ((i₁ : ℕ) + (c₁ : ℕ)) *
      (u b₁ * L₁ (v 1) b₀ - u b₀ * L₁ (v 1) b₁) * hrel0

/-- **Global Nowhere-Vanishing Holomorphic `(2, 0)`-Form `Ω`** on the Fermat quartic K3 surface
`S(ℂ) = V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴)(ℂ)`. -/
def fermatHolomorphicTwoForm :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    CInfDifferentialForm 2 (ComplexPoints fermatQuarticToSpecC.{u}) 2 := by
  letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  classical
  refine
    { inChart := fun e _ w ↦
        if w ∈ e.target then
          let h := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w)
          fermatLocalForm.{u} h.choose h.choose_spec.choose e w
        else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he ↦ ?_
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ ?_ }
  · -- Local `C^ω` (hence `C^∞`) smoothness around every `w₀ ∈ e.target`:
    intro w₀ hw₀
    have hex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w₀)
    let i := hex.choose
    let a := hex.choose_spec.choose
    have hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w₀) ∈ projChartSet.{u} 3 i :=
      hex.choose_spec.choose_spec.1
    have ha : projSpaceOpenChart.{u} 3 i
        (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w₀)) a ≠ 0 :=
      hex.choose_spec.choose_spec.2
    let fi := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
    let U₁ : Set (Fin 2 → ℂ) := e.target ∩ e.symm ⁻¹' (ι.toFun ⁻¹' projChartSet.{u} 3 i)
    have hU₁_open : IsOpen U₁ :=
      e.isOpen_inter_preimage_symm ((isOpen_projChartSet.{u} 3 i).preimage ι.contMDiff.continuous)
    have hfi_cd : ContDiffOn ℂ ω fi U₁ :=
      ι.toHolomorphicMap.contDiffOn_inCharts he (projSpaceOpenChart_mem_atlas.{u} i)
    have hfi_cont : ContinuousAt (fun t ↦ fi t a) w₀ :=
      ((contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) a).contDiffAt.comp w₀
        (hfi_cd.contDiffAt (hU₁_open.mem_nhds ⟨hw₀, hi⟩))).continuousAt
    let U : Set (Fin 2 → ℂ) := U₁ ∩ {t | fi t a ≠ 0}
    have hU_nhds : U ∈ 𝓝 w₀ :=
      Filter.inter_mem (hU₁_open.mem_nhds ⟨hw₀, hi⟩)
        (hfi_cont.preimage_mem_nhds (isOpen_ne.mem_nhds ha))
    have hagree : (fun t ↦ if t ∈ e.target then
          let h := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm t)
          fermatLocalForm.{u} h.choose h.choose_spec.choose e t else 0) =ᶠ[𝓝 w₀]
        fun t ↦ fermatLocalForm.{u} i a e t := by
      filter_upwards [hU_nhds] with t ht
      simp only [ht.1.1, ↓reduceIte]
      have ht_ex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm t)
      exact fermatLocalForm_indep_chart.{u} ht_ex.choose i ht_ex.choose_spec.choose a he ht.1.1
        ht_ex.choose_spec.choose_spec.1 ht.1.2 ht_ex.choose_spec.choose_spec.2 ht.2
    -- Prove `t ↦ fermatLocalForm i a e t` is `ContDiffAt ℝ ∞` at `w₀`:
    have hfi_cdR : ContDiffAt ℝ ∞ fi w₀ :=
      ((hfi_cd.contDiffAt (hU₁_open.mem_nhds ⟨hw₀, hi⟩)).restrict_scalars ℝ).of_le (by simp)
    have hscalar_cd : ContDiffAt ℝ ∞
        (fun t ↦ ((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ))) / (4 * (fi t a) ^ 3)) w₀ := by
      have hcoord : ContDiffAt ℝ ∞ (fun t ↦ fi t a) w₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) a).contDiff.contDiffAt.comp
          w₀ hfi_cdR
      have hden_ne : (4 : ℂ) * (fi w₀ a) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
      have hnum_cd : ContDiffAt ℝ ∞ (fun _ : Fin 2 → ℂ ↦ (-1 : ℂ) ^ ((i : ℕ) + (a : ℕ))) w₀ :=
        contDiffAt_const
      have hden_cd : ContDiffAt ℝ ∞ (fun t : Fin 2 → ℂ ↦ (4 : ℂ) * (fi t a) ^ 3) w₀ :=
        (contDiffAt_const (c := (4 : ℂ))).mul (hcoord.pow 3)
      have hinv_cd : ContDiffAt ℝ ∞ (fun t : Fin 2 → ℂ ↦ ((4 : ℂ) * (fi t a) ^ 3)⁻¹) w₀ :=
        ((contDiffAt_inv (𝕜 := ℂ) hden_ne).restrict_scalars ℝ).comp w₀ hden_cd
      simpa only [div_eq_mul_inv] using hnum_cd.mul hinv_cd
    have hL_cd : ContDiffAt ℝ ∞ (fun t ↦ fderiv ℝ fi t) w₀ :=
      hfi_cdR.fderiv_right (by simp)
    have hdet_cd : ContDiffAt ℝ ∞
        (fun t ↦ fermatDet2Form (fderiv ℝ fi t) (a.succAbove 0) (a.succAbove 1)) w₀ :=
      (fermatDet2Form_contDiff (a.succAbove 0) (a.succAbove 1)).contDiffAt.comp w₀ hL_cd
    have hsm_cd : ContDiffAt ℝ ∞ (fun t ↦ fermatLocalForm.{u} i a e t) w₀ :=
      hscalar_cd.smul hdet_cd
    exact (hsm_cd.congr_of_eventuallyEq hagree).contDiffWithinAt
  · -- Pullback compatibility on overlaps `e₁.symm.trans e₂`:
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceIte]
    have hex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e₁.symm w)
    let i := hex.choose
    let a := hex.choose_spec.choose
    have hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e₁.symm w) ∈ projChartSet.{u} 3 i :=
      hex.choose_spec.choose_spec.1
    have ha : projSpaceOpenChart.{u} 3 i
        (ComplexPoints.map fermatQuarticIncl.{u} rfl (e₁.symm w)) a ≠ 0 :=
      hex.choose_spec.choose_spec.2
    have hex2 := fermatQuartic_exists_chart_coord_ne_zero.{u} (e₂.symm ((e₁.symm.trans e₂) w))
    rw [fermatLocalForm_indep_chart.{u} hex2.choose i hex2.choose_spec.choose a he₂ hw2
      hex2.choose_spec.choose_spec.1 (hpt.symm ▸ hi) hex2.choose_spec.choose_spec.2 (hpt.symm ▸ ha)]
    -- Apply chain rule `f_i ∘ e₁.symm = (f_i ∘ e₂.symm) ∘ (e₁.symm.trans e₂)` near `w`:
    let f₁ := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e₁.symm
    let f₂ := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e₂.symm
    let tr := (e₁.symm.trans e₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    have hchain_eq : f₁ =ᶠ[𝓝 w] f₂ ∘ tr := by
      filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with t ht
      have h2t : e₁.symm t ∈ e₂.source := ht.2
      change projSpaceOpenChart.{u} 3 i (ι.toFun (e₁.symm t)) =
        projSpaceOpenChart.{u} 3 i (ι.toFun (e₂.symm (e₂ (e₁.symm t))))
      rw [e₂.left_inv h2t]
    have hf₂_diff : DifferentiableAt ℝ f₂ (tr w) := by
      have hi2 : tr w ∈ e₂.symm ⁻¹' (ι.toFun ⁻¹' projChartSet.{u} 3 i) := by
        have hmem : ComplexPoints.map fermatQuarticIncl.{u} rfl (e₂.symm ((e₁.symm.trans e₂) w)) ∈
            projChartSet.{u} 3 i := by
          rw [hpt]; exact hi
        exact hmem
      have hcd : ContDiffAt ℂ ω f₂ (tr w) :=
        (ι.toHolomorphicMap.contDiffOn_inCharts he₂
          (projSpaceOpenChart_mem_atlas.{u} i)).contDiffAt
          ((e₂.isOpen_inter_preimage_symm
            ((isOpen_projChartSet.{u} 3 i).preimage ι.contMDiff.continuous)).mem_nhds ⟨hw2, hi2⟩)
      exact (hcd.differentiableAt (by simp)).restrictScalars ℝ
    have htr_diff : DifferentiableAt ℝ tr w := by
      have hcompat := (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, Fin 2 → ℂ))
        he₁ he₂).1
      have hcdOn : ContDiffOn ℂ ω tr (e₁.symm.trans e₂).source := fun x hx ↦ by
        have hx' : x ∈ (𝓘(ℂ, Fin 2 → ℂ)).symm ⁻¹' (e₁.symm.trans e₂).source ∩
            Set.range (𝓘(ℂ, Fin 2 → ℂ)) := ⟨hx, Set.mem_range_self x⟩
        have hc := hcompat x hx'
        simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id,
          Set.inter_univ] using hc
      have hcd : ContDiffAt ℂ ω tr w :=
        hcdOn.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hw)
      exact (hcd.differentiableAt (by simp)).restrictScalars ℝ
    have hfderiv_eq : fderiv ℝ f₁ w = (fderiv ℝ f₂ (tr w)).comp (fderiv ℝ tr w) := by
      rw [hchain_eq.fderiv_eq]
      exact fderiv_comp w hf₂_diff htr_diff
    ext v
    dsimp only [fermatLocalForm]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      fermatDet2Form_apply, fermatDet2Form_apply, smul_eq_mul, smul_eq_mul]
    have hval_eq : f₂ (tr w) a = f₁ w a := by
      have h2w : e₁.symm w ∈ e₂.source := hw.2
      change projSpaceOpenChart.{u} 3 i (ι.toFun (e₂.symm (e₂ (e₁.symm w)))) a =
        projSpaceOpenChart.{u} 3 i (ι.toFun (e₁.symm w)) a
      rw [e₂.left_inv h2w]
    change ((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ)) / (4 * (f₂ (tr w) a) ^ 3)) *
        (fderiv ℝ f₂ (tr w) (fderiv ℝ tr w (v 0)) (a.succAbove 0) *
          fderiv ℝ f₂ (tr w) (fderiv ℝ tr w (v 1)) (a.succAbove 1) -
         fderiv ℝ f₂ (tr w) (fderiv ℝ tr w (v 1)) (a.succAbove 0) *
          fderiv ℝ f₂ (tr w) (fderiv ℝ tr w (v 0)) (a.succAbove 1)) =
      ((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ)) / (4 * (f₁ w a) ^ 3)) *
        (fderiv ℝ f₁ w (v 0) (a.succAbove 0) * fderiv ℝ f₁ w (v 1) (a.succAbove 1) -
         fderiv ℝ f₁ w (v 1) (a.succAbove 0) * fderiv ℝ f₁ w (v 0) (a.succAbove 1))
    rw [hval_eq, hfderiv_eq]
    rfl

/-- Helper: on every chart `(e, w)` with `w ∈ e.target`, `fermatHolomorphicTwoForm.inChart e he w`
equals `fermatLocalForm i a e w` for any valid projective chart `(i, a)`. -/
lemma fermatHolomorphicTwoForm_inChart_eq
    {e : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      OpenPartialHomeomorph (ComplexPoints fermatQuarticToSpecC.{u}) (Fin 2 → ℂ)}
    (he : letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
      e ∈ atlas (Fin 2 → ℂ) (ComplexPoints fermatQuarticToSpecC.{u}))
    {w : Fin 2 → ℂ} (hw : w ∈ e.target) (i : Fin 4) (a : Fin 3)
    (hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i)
    (ha : projSpaceOpenChart.{u} 3 i
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a ≠ 0) :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u}.inChart e he w = fermatLocalForm.{u} i a e w := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  classical
  have hex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w)
  change (if w ∈ e.target then
    let h := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w)
    fermatLocalForm.{u} h.choose h.choose_spec.choose e w else 0) = _
  simp only [hw, ↓reduceIte]
  exact fermatLocalForm_indep_chart.{u} hex.choose i hex.choose_spec.choose a he hw
    hex.choose_spec.choose_spec.1 hi hex.choose_spec.choose_spec.2 ha

-- === BÖLÜM 4: `(2, 0)`-Çift Derece, Kapalılık, Harmoniklik ve Sıfırdan Farklılık ===

/-- `fermatHolomorphicTwoForm` has pure `(2, 0)`-bidegree (`∈ CInfBidegreeForms 2 S(ℂ) 2 2`). -/
lemma fermatHolomorphicTwoForm_mem_bidegree :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ∈
      CInfBidegreeForms 2 (ComplexPoints fermatQuarticToSpecC.{u}) 2 2 := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  rw [mem_cinfBidegreeForms_iff_z_smul (le_rfl : 2 ≤ 2)]
  intro e he w z v
  by_cases hw : w ∈ e.target
  · have hex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w)
    let i := hex.choose
    let a := hex.choose_spec.choose
    have hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i :=
      hex.choose_spec.choose_spec.1
    have ha : projSpaceOpenChart.{u} 3 i
        (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a ≠ 0 :=
      hex.choose_spec.choose_spec.2
    let fi := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
    have hcdC : ContDiffAt ℂ ω fi w :=
      (ι.toHolomorphicMap.contDiffOn_inCharts he (projSpaceOpenChart_mem_atlas.{u} i)).contDiffAt
        ((e.isOpen_inter_preimage_symm
          ((isOpen_projChartSet.{u} 3 i).preimage ι.contMDiff.continuous)).mem_nhds ⟨hw, hi⟩)
    have hL_C : ∀ u : Fin 2 → ℂ, fderiv ℝ fi w (z • u) = z • fderiv ℝ fi w u := fun u ↦ by
      have hfd : fderiv ℝ fi w = (fderiv ℂ fi w).restrictScalars ℝ :=
        ((hcdC.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd]
      exact (fderiv ℂ fi w).map_smul z u
    rw [fermatHolomorphicTwoForm_inChart_eq.{u} he hw i a hi ha]
    simp only [Nat.sub_self, pow_zero, mul_one, fermatLocalForm,
      ContinuousAlternatingMap.smul_apply, fermatDet2Form_apply, smul_eq_mul]
    rw [hL_C (v 0), hL_C (v 1)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [fermatHolomorphicTwoForm.{u}.zero_outside e he w hw]
    simp

/-- `fermatHolomorphicTwoForm` is closed (`dΩ = 0`) because `Ω` is holomorphic (`C^ω`), so `dΩ`
has pure bidegree `(3, 0)` on a complex `2`-manifold, which vanishes identically! -/
lemma fermatHolomorphicTwoForm_extDeriv_eq_zero :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    cinfExtDeriv 2 (ComplexPoints fermatQuarticToSpecC.{u}) 2 fermatHolomorphicTwoForm.{u} = 0 := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let M := ComplexPoints fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  -- Show `dΩ ∈ CInfBidegreeForms 2 M 3 3` via holomorphy of `Ω.inChart e he` at `w ∈ e.target`:
  have hd_bi : cinfExtDeriv 2 M 2 fermatHolomorphicTwoForm.{u} ∈ CInfBidegreeForms 2 M 3 3 := by
    rw [mem_cinfBidegreeForms_iff_z_smul (le_rfl : 3 ≤ 3)]
    intro e he w z v
    by_cases hw : w ∈ e.target
    · rw [cinfExtDeriv_inChart_of_mem _ e he hw]
      have hex := fermatQuartic_exists_chart_coord_ne_zero.{u} (e.symm w)
      let i := hex.choose
      let a := hex.choose_spec.choose
      have hi : ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w) ∈ projChartSet.{u} 3 i :=
        hex.choose_spec.choose_spec.1
      have ha : projSpaceOpenChart.{u} 3 i
          (ComplexPoints.map fermatQuarticIncl.{u} rfl (e.symm w)) a ≠ 0 :=
        hex.choose_spec.choose_spec.2
      let fi := projSpaceOpenChart.{u} 3 i ∘ ι.toFun ∘ e.symm
      let U₁ : Set (Fin 2 → ℂ) := e.target ∩ e.symm ⁻¹' (ι.toFun ⁻¹' projChartSet.{u} 3 i)
      have hU₁_open : IsOpen U₁ :=
        e.isOpen_inter_preimage_symm ((isOpen_projChartSet.{u} 3 i).preimage ι.contMDiff.continuous)
      have hfi_cdC : ContDiffOn ℂ ω fi U₁ :=
        ι.toHolomorphicMap.contDiffOn_inCharts he (projSpaceOpenChart_mem_atlas.{u} i)
      have hfi_atC : ContDiffAt ℂ ω fi w := hfi_cdC.contDiffAt (hU₁_open.mem_nhds ⟨hw, hi⟩)
      have hfi_cont : ContinuousAt (fun t ↦ fi t a) w :=
        ((contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) a).contDiffAt.comp w hfi_atC).continuousAt
      let U : Set (Fin 2 → ℂ) := U₁ ∩ {t | fi t a ≠ 0}
      have hU_nhds : U ∈ 𝓝 w :=
        Filter.inter_mem (hU₁_open.mem_nhds ⟨hw, hi⟩)
          (hfi_cont.preimage_mem_nhds (isOpen_ne.mem_nhds ha))
      -- Prove that for EVERY fixed `v' : Fin 2 → Fin 2 → ℂ`, `t ↦ (Ω.inChart e he t) v'` is
      -- `ℂ`-differentiable at `w`!
      have hval_diffC : ∀ v' : Fin 2 → Fin 2 → ℂ,
          DifferentiableAt ℂ (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v') w := by
        intro v'
        have hloc_v : (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v') =ᶠ[𝓝 w]
            fun t ↦ (((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ))) / (4 * (fi t a) ^ 3)) *
              (fderiv ℂ fi t (v' 0) (a.succAbove 0) * fderiv ℂ fi t (v' 1) (a.succAbove 1) -
               fderiv ℂ fi t (v' 1) (a.succAbove 0) * fderiv ℂ fi t (v' 0) (a.succAbove 1)) := by
          filter_upwards [hU_nhds] with t ht
          rw [fermatHolomorphicTwoForm_inChart_eq.{u} he ht.1.1 i a ht.1.2 ht.2]
          dsimp only [fermatLocalForm]
          rw [ContinuousAlternatingMap.smul_apply, fermatDet2Form_apply, smul_eq_mul]
          have hfd_t : fderiv ℝ fi t = (fderiv ℂ fi t).restrictScalars ℝ :=
            (((hfi_cdC.contDiffAt (hU₁_open.mem_nhds ht.1)).differentiableAt
              (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
          rw [hfd_t]; rfl
        have hscC : DifferentiableAt ℂ
            (fun t : Fin 2 → ℂ ↦ ((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ))) / (4 * (fi t a) ^ 3)) w := by
          have hcoord : DifferentiableAt ℂ (fun t ↦ fi t a) w :=
            ((contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) a).contDiffAt.comp w hfi_atC).differentiableAt
              (by simp)
          have hden : DifferentiableAt ℂ (fun t : Fin 2 → ℂ ↦ (4 : ℂ) * (fi t a) ^ 3) w :=
            (differentiableAt_const (4 : ℂ)).mul (hcoord.pow 3)
          have hden_ne : (4 : ℂ) * (fi w a) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
          have hinv : DifferentiableAt ℂ (fun t : Fin 2 → ℂ ↦ ((4 : ℂ) * (fi t a) ^ 3)⁻¹) w :=
            (hasDerivAt_inv hden_ne).differentiableAt.comp w hden
          simpa only [div_eq_mul_inv] using hinv.const_mul ((-1 : ℂ) ^ ((i : ℕ) + (a : ℕ)))
        have hfdC : DifferentiableAt ℂ (fun t ↦ fderiv ℂ fi t) w :=
          (hfi_atC.fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt one_ne_zero
        have htermC : ∀ (u₀ : Fin 2 → ℂ) (k : Fin 3),
            DifferentiableAt ℂ (fun t ↦ fderiv ℂ fi t u₀ k) w := fun u₀ k ↦
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp
            (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) u₀)).differentiableAt.comp w hfdC
        exact (hscC.mul (((htermC (v' 0) _).mul (htermC (v' 1) _)).sub
          ((htermC (v' 1) _).mul (htermC (v' 0) _)))).congr_of_eventuallyEq hloc_v
      have hfd_Ω : DifferentiableAt ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w :=
        ((fermatHolomorphicTwoForm.{u}.contDiffOn e he).contDiffAt
          (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hlin_C : ∀ (u₀ : Fin 2 → ℂ) (v' : Fin 2 → Fin 2 → ℂ),
          fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w (z • u₀) v' =
            z * fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w u₀ v' := fun u₀ v' ↦ by
        let ev : ((Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousAlternatingMap.apply ℝ (Fin 2 → ℂ) ℂ v'
        have hcomp : ∀ x : Fin 2 → ℂ,
            fderiv ℝ (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v') w x =
              fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w x v' := fun x ↦ by
          have hd := (ev.hasFDerivAt.comp w hfd_Ω.hasFDerivAt).fderiv
          exact congrArg (fun D : (Fin 2 → ℂ) →L[ℝ] ℂ ↦ D x) hd
        rw [← hcomp (z • u₀), ← hcomp u₀]
        have hfdC := ((hval_diffC v').hasFDerivAt.restrictScalars ℝ).fderiv
        rw [hfdC]
        exact (fderiv ℂ (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v') w).map_smul z u₀
      have hbi_2 : ∀ (u₀ : Fin 2 → ℂ) (v' : Fin 2 → Fin 2 → ℂ),
          fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w u₀ (fun j ↦ z • v' j) =
            z ^ 2 * fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w u₀ v' := fun u₀ v' ↦ by
        let ev₁ := ContinuousAlternatingMap.apply ℝ (Fin 2 → ℂ) ℂ (fun j ↦ z • v' j)
        let ev₂ := ContinuousAlternatingMap.apply ℝ (Fin 2 → ℂ) ℂ v'
        have hfn : (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t (fun j ↦ z • v' j)) =
            fun t ↦ z ^ 2 * fermatHolomorphicTwoForm.{u}.inChart e he t v' := by
          funext t
          have hmem := (mem_cinfBidegreeForms_iff_z_smul (le_rfl : 2 ≤ 2)).mp
            fermatHolomorphicTwoForm_mem_bidegree.{u} e he t z v'
          simpa using hmem
        have hcomp₁ : fderiv ℝ (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t
              (fun j ↦ z • v' j)) w u₀ =
            fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w u₀ (fun j ↦ z • v' j) :=
          congrArg (fun D : (Fin 2 → ℂ) →L[ℝ] ℂ ↦ D u₀)
            (ev₁.hasFDerivAt.comp w hfd_Ω.hasFDerivAt).fderiv
        have hcomp₂ : fderiv ℝ (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v') w u₀ =
            fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w u₀ v' :=
          congrArg (fun D : (Fin 2 → ℂ) →L[ℝ] ℂ ↦ D u₀)
            (ev₂.hasFDerivAt.comp w hfd_Ω.hasFDerivAt).fderiv
        rw [← hcomp₁, ← hcomp₂, hfn]
        have hd₂ : HasFDerivAt (fun t ↦ fermatHolomorphicTwoForm.{u}.inChart e he t v')
            (ev₂.comp (fderiv ℝ (fermatHolomorphicTwoForm.{u}.inChart e he) w)) w :=
          ev₂.hasFDerivAt.comp w hfd_Ω.hasFDerivAt
        rw [(hd₂.const_mul (z ^ 2)).fderiv, hd₂.fderiv]
        rfl
      dsimp only [extDeriv]
      simp only [Nat.sub_self, pow_zero, mul_one,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j.removeNth fun r ↦ z • v r) = fun k ↦ z • (j.removeNth v) k from rfl,
        hlin_C, hbi_2]
      simp only [zsmul_eq_mul]; ring
    · rw [(cinfExtDeriv 2 M 2 fermatHolomorphicTwoForm.{u}).zero_outside e he w hw]; simp
  have hbot := cinfBidegreeForms_eq_bot_of_gt (n := 2) (M := M) (k := 3) (p := 3)
    (Or.inl (by omega))
  rw [hbot, Submodule.mem_bot] at hd_bi
  exact hd_bi

/-- General Kähler harmonicity of closed `(k + 1, 0)`-forms on any complex `n`-manifold:
since `dΩ = 0 ⇒ ∂̄Ω = 0` and `(k + 1, 0)`-forms satisfy `∂̄*Ω = 0`, we get `Δ_{∂̄} Ω = 0`,
hence `Ω ∈ CInfHarmonicForms g (k + 1)` for every Kähler metric `g`. -/
lemma cinfClosed_holomorphic_mem_harmonic {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (Ω : CInfDifferentialForm n M (k + 1))
    (hΩ_bi : Ω ∈ CInfBidegreeForms n M (k + 1) (k + 1))
    (hΩ_d : cinfExtDeriv n M (k + 1) Ω = 0) :
    Ω ∈ CInfHarmonicForms g (k + 1) := by
  rw [(cinfHarmonicDeRham_eq_harmonicDbar_and_del g).1, LinearMap.mem_ker]
  have hdbar0 : cinfDbar n M (k + 1) Ω = 0 := by
    rw [cinfDbar_apply_bidegree (le_rfl : k + 1 ≤ k + 1) hΩ_bi, hΩ_d, map_zero]
  have hdbarStar0 : cinfDbarStar g k Ω = 0 :=
    (cinfDbarStar_mem_bidegreeForms (le_rfl : k + 1 ≤ k + 1) g hΩ_bi).1 rfl
  dsimp only [cinfLaplacianDbar]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hdbarStar0, hdbar0, map_zero, add_zero]

/-- **HARMONICITY OF `Ω` FOR EVERY KÄHLER METRIC ON THE FERMAT QUARTIC K3 SURFACE**:
since `Ω` is a closed `(2, 0)`-form, `Ω ∈ CInfHarmonicForms g 2`! -/
theorem fermatHolomorphicTwoForm_mem_harmonic :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ∈
      CInfHarmonicForms
        (smoothProjective_kahlerMetric (d := 2) (toSpecC := fermatQuarticToSpecC.{u})) 2 :=
  letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  cinfClosed_holomorphic_mem_harmonic (n := 2) (k := 1)
    (smoothProjective_kahlerMetric (d := 2) (toSpecC := fermatQuarticToSpecC.{u}))
    fermatHolomorphicTwoForm.{u}
    fermatHolomorphicTwoForm_mem_bidegree.{u}
    fermatHolomorphicTwoForm_extDeriv_eq_zero.{u}

/-- **NOWHERE-VANISHING / NONZERO WITNESS (`Ω ≠ 0`)**:
evaluated at `p₀ = [1 : e^{iπ/4} : 0 : 0] ∈ S(ℂ)`, `Ω(p₀) ≠ 0` because the immersion differential
into `ℂ³` has `dz₀ = 0` and injects `ℂ²` onto the `(z₁, z₂)`-plane! -/
theorem fermatHolomorphicTwoForm_ne_zero :
    letI := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
    letI := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
    fermatHolomorphicTwoForm.{u} ≠ 0 := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let M := ComplexPoints fermatQuarticToSpecC.{u}
  let ι := fermatQuarticEmbedding.{u}.holomorphicImmersion (d := 2)
  intro h0
  let p₀ := fermatQuarticBasePoint.{u}
  let e₀ := chartAt (Fin 2 → ℂ) p₀
  have he₀ : e₀ ∈ atlas (Fin 2 → ℂ) M := chart_mem_atlas _ p₀
  have hw₀ : e₀ p₀ ∈ e₀.target := e₀.map_source (mem_chart_source _ p₀)
  have hsym : e₀.symm (e₀ p₀) = p₀ := e₀.left_inv (mem_chart_source _ p₀)
  obtain ⟨hp0, hu0, hu1, hu2⟩ := fermatQuarticBasePoint_chart0.{u}
  have hζ_ne : Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hu0_ne : projSpaceOpenChart.{u} 3 0
      (ComplexPoints.map fermatQuarticIncl.{u} rfl (e₀.symm (e₀ p₀))) 0 ≠ 0 := by
    rw [hsym, hu0]; exact hζ_ne
  have hp0_sym : ComplexPoints.map fermatQuarticIncl.{u} rfl (e₀.symm (e₀ p₀)) ∈
      projChartSet.{u} 3 0 := by
    rw [hsym]; exact hp0
  have hΩ_eq : fermatHolomorphicTwoForm.{u}.inChart e₀ he₀ (e₀ p₀) =
      fermatLocalForm.{u} 0 0 e₀ (e₀ p₀) :=
    fermatHolomorphicTwoForm_inChart_eq.{u} he₀ hw₀ 0 0 hp0_sym hu0_ne
  have hΩ0 : fermatLocalForm.{u} 0 0 e₀ (e₀ p₀) = 0 := by
    rw [← hΩ_eq, h0]; rfl
  let f₀ := projSpaceOpenChart.{u} 3 0 ∘ ι.toFun ∘ e₀.symm
  let L := fderiv ℝ f₀ (e₀ p₀)
  -- Show `L v 0 = 0` for all `v : Fin 2 → ℂ` using the tangent Fermat relation at `p₀`:
  have hL0 : ∀ v : Fin 2 → ℂ, L v 0 = 0 := fun v ↦ by
    have hrel := fermatLocalForm_tangent_rel.{u} 0 he₀ hw₀ hp0_sym v
    change (f₀ (e₀ p₀) 0) ^ 3 * L v 0 + (f₀ (e₀ p₀) 1) ^ 3 * L v 1 +
      (f₀ (e₀ p₀) 2) ^ 3 * L v 2 = 0 at hrel
    have h0' : f₀ (e₀ p₀) 0 = Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) := by
      change projSpaceOpenChart.{u} 3 0 (ComplexPoints.map fermatQuarticIncl.{u} rfl
        (e₀.symm (e₀ p₀))) 0 = _
      rw [hsym]; exact hu0
    have h1' : f₀ (e₀ p₀) 1 = 0 := by
      change projSpaceOpenChart.{u} 3 0 (ComplexPoints.map fermatQuarticIncl.{u} rfl
        (e₀.symm (e₀ p₀))) 1 = _
      rw [hsym]; exact hu1
    have h2' : f₀ (e₀ p₀) 2 = 0 := by
      change projSpaceOpenChart.{u} 3 0 (ComplexPoints.map fermatQuarticIncl.{u} rfl
        (e₀.symm (e₀ p₀))) 2 = _
      rw [hsym]; exact hu2
    rw [h0', h1', h2'] at hrel
    simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hζ_ne)
  -- `L` is `ℂ`-linear and injective (`ι.fderiv_injective`), so `(v ↦ ![L v 1, L v 2])` is an
  -- injective `ℂ`-linear endomorphism of `Fin 2 → ℂ`, hence has nonzero determinant!
  have hcdC : ContDiffAt ℂ ω f₀ (e₀ p₀) :=
    (ι.toHolomorphicMap.contDiffOn_inCharts he₀ (projSpaceOpenChart_mem_atlas.{u} 0)).contDiffAt
      ((e₀.isOpen_inter_preimage_symm
        ((isOpen_projChartSet.{u} 3 0).preimage ι.contMDiff.continuous)).mem_nhds
        ⟨hw₀, hp0_sym⟩)
  have hL_C : ∀ (z : ℂ) (v : Fin 2 → ℂ), L (z • v) = z • L v := fun z v ↦ by
    have hfd : L = (fderiv ℂ f₀ (e₀ p₀)).restrictScalars ℝ :=
      ((hcdC.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfd]
    exact (fderiv ℂ f₀ (e₀ p₀)).map_smul z v
  have hL_inj : Function.Injective L :=
    ι.fderiv_injective e₀ he₀ (projSpaceOpenChart.{u} 3 0) (projSpaceOpenChart_mem_atlas.{u} 0)
      (e₀ p₀) hw₀ hp0_sym
  let π : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v ↦ ![L v 1, L v 2]
      map_add' := fun v₁ v₂ ↦ by ext j; fin_cases j <;> simp [map_add]
      map_smul' := fun z v ↦ by ext j; fin_cases j <;> simp [hL_C] }
  have hπ_inj : Function.Injective π := by
    intro v₁ v₂ h
    apply hL_inj
    ext k
    fin_cases k
    · change L v₁ 0 = L v₂ 0
      rw [hL0 v₁, hL0 v₂]
    · exact congrFun h 0
    · exact congrFun h 1
  let e₀vec : Fin 2 → ℂ := Pi.single 0 1
  let e₁vec : Fin 2 → ℂ := Pi.single 1 1
  have hdet_zero : L e₀vec 1 * L e₁vec 2 - L e₁vec 1 * L e₀vec 2 = 0 := by
    have hev := congrArg (fun F ↦ F ![e₀vec, e₁vec]) hΩ0
    dsimp only [fermatLocalForm] at hev
    rw [ContinuousAlternatingMap.smul_apply, fermatDet2Form_apply, smul_eq_mul] at hev
    change ((-1 : ℂ) ^ ((0 : ℕ) + (0 : ℕ)) / (4 * (f₀ (e₀ p₀) 0) ^ 3)) *
        (L e₀vec 1 * L e₁vec 2 - L e₁vec 1 * L e₀vec 2) = 0 at hev
    have hsc_ne : ((-1 : ℂ) ^ ((0 : ℕ) + (0 : ℕ)) / (4 * (f₀ (e₀ p₀) 0) ^ 3)) ≠ 0 := by
      refine div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 3 ?_))
      change projSpaceOpenChart.{u} 3 0 (ComplexPoints.map fermatQuarticIncl.{u} rfl
        (e₀.symm (e₀ p₀))) 0 ≠ 0
      exact hu0_ne
    exact (mul_eq_zero.mp hev).resolve_left hsc_ne
  -- A `2 × 2` matrix over `ℂ` with determinant `0` has a nonzero kernel vector!
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![L e₀vec 1, L e₁vec 1; L e₀vec 2, L e₁vec 2]
  have hA_mul : ∀ v : Fin 2 → ℂ, A.mulVec v = π v := fun v ↦ by
    have hv : v = v 0 • e₀vec + v 1 • e₁vec := by
      ext j; fin_cases j <;> simp [e₀vec, e₁vec]
    conv_rhs => rw [hv, map_add, map_smul, map_smul]
    ext j; fin_cases j <;> simp [A, π, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hA_ker : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.mulVec v = 0 := by
    by_cases hcol : L e₀vec 1 = 0 ∧ L e₀vec 2 = 0
    · refine ⟨e₀vec, ?_, ?_⟩
      · intro he0; have := congrFun he0 0; simp [e₀vec] at this
      · ext j; fin_cases j <;> simp [A, e₀vec, hcol.1, hcol.2, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · by_cases h1 : L e₀vec 1 ≠ 0
      · refine ⟨![-L e₁vec 1, L e₀vec 1], ?_, ?_⟩
        · intro h; exact h1 (congrFun h 1)
        · ext j; fin_cases j
          · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
              Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
            linear_combination hdet_zero
      · push Not at h1
        have h2 : L e₀vec 2 ≠ 0 := fun h2' ↦ hcol ⟨h1, h2'⟩
        refine ⟨![-L e₁vec 2, L e₀vec 2], ?_, ?_⟩
        · intro h; exact h2 (congrFun h 1)
        · ext j; fin_cases j
          · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
              Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
            linear_combination -hdet_zero
          · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  obtain ⟨v, hv_ne, hv_zero⟩ := hA_ker
  rw [hA_mul v] at hv_zero
  exact hv_ne (hπ_inj (hv_zero.trans (map_zero π).symm))

end FermatHolomorphicTwoForm

-- === BÖLÜM 5: Kanonik `hodgePiece` Çökmeme Teoremleri (H^{2,0} ≠ ⊥, H^{0,2} ≠ ⊥, H^{1,1} ≠ ⊥) ===

/-- General non-vanishing criterion: any nonzero harmonic `(r, 2p - r)`-form on a smooth projective
variety yields a strictly nonzero canonical Hodge piece `H^{r, 2p - r}(X) ≠ ⊥`. -/
lemma smoothProjective_hodgePiece_ne_bot_of_harmonic_bidegree
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {p r : ℕ}
    (Ω : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      CInfDifferentialForm d (ComplexPoints toSpecC) (2 * p))
    (hΩ_harm : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      Ω ∈ CInfHarmonicForms
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) (2 * p))
    (hΩ_bi : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      Ω ∈ CInfBidegreeForms d (ComplexPoints toSpecC) (2 * p) r)
    (hΩ_ne : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      Ω ≠ 0) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p).hodgePiece
      (r : ℤ) ≠ ⊥ := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let g := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
  let Ωh : CInfHarmonicForms g (2 * p) := ⟨Ω, hΩ_harm⟩
  let eH := cinfHarmonicToComplexSingularEquiv g (2 * p)
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) (2 * p)).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
  have hmem : eH Ωh ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p).hodgePiece
        (r : ℤ) :=
    cinfHarmonicBidegree_mem_canonicalHodgePiece g
      (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) (2 * p)).2
      (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
      (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) (2 * p))
      hΩ_bi
  have hne : eH Ωh ≠ 0 := by
    intro h0
    have hΩ0 : Ωh = 0 := eH.injective (h0.trans (map_zero eH).symm)
    exact hΩ_ne (congrArg Subtype.val hΩ0)
  intro hbot
  exact hne ((Submodule.mem_bot ℂ).mp (show eH Ωh ∈ (⊥ : Submodule ℂ _) from hbot ▸ hmem))

/-- **Non-Vanishing of `H^{2, 0}(S)` on the Fermat Quartic K3 Surface**:
the canonical Hodge piece at `p = 1, r = 2` (`r ≠ p`!) is strictly nonzero (`≠ ⊥`)! -/
theorem fermatQuartic_hodgePiece_2_0_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 2 ≠ ⊥ :=
  smoothProjective_hodgePiece_ne_bot_of_harmonic_bidegree (d := 2) (p := 1) (r := 2)
    fermatHolomorphicTwoForm.{u} fermatHolomorphicTwoForm_mem_harmonic.{u}
    fermatHolomorphicTwoForm_mem_bidegree.{u} fermatHolomorphicTwoForm_ne_zero.{u}

/-- **Non-Vanishing of `H^{0, 2}(S)` on the Fermat Quartic K3 Surface**:
the canonical Hodge piece at `p = 1, r = 0` (`r ≠ p`!) is strictly nonzero (`≠ ⊥`) by Hodge
conjugation symmetry! -/
theorem fermatQuartic_hodgePiece_0_2_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 0 ≠ ⊥ := by
  let H := smoothProjective_canonicalPureHodgeStructureEven (d := 2)
    (toSpecC := fermatQuarticToSpecC.{u}) 1
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ H.hodgePiece 2, x ≠ 0 := by
    by_contra h
    push Not at h
    exact fermatQuartic_hodgePiece_2_0_ne_bot.{u}
      ((Submodule.eq_bot_iff _).mpr fun y hy ↦ h y hy)
  have hconj_mem : complexificationConj _ x ∈ H.hodgePiece 0 := by
    have hs := H.hodgeSymmetry 2 x hx_mem
    simpa using hs
  have hconj_ne : complexificationConj _ x ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      have hinv := complexificationConj_involutive x
      rw [h0, map_zero] at hinv
      exact hinv.symm
    exact hx_ne hx0
  intro hbot
  rw [hbot, Submodule.mem_bot] at hconj_mem
  exact hconj_ne hconj_mem

/-- **Non-Vanishing of `H^{1, 1}(S)` on the Fermat Quartic K3 Surface**:
the canonical Hodge piece at `p = 1, r = 1` contains the nonzero hyperplane class
`1 ⊗ e^*(c₁(𝒪(1)))` (`≠ 0`), hence `H^{1, 1}(S) ≠ ⊥`! -/
theorem fermatQuartic_hodgePiece_1_1_ne_bot :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 1 ≠ ⊥ := by
  let _ := smoothProjectiveChartedSpace 2 fermatQuarticToSpecC.{u}
  let _ := smoothProjectiveIsManifold 2 fermatQuarticToSpecC.{u}
  let M := ComplexPoints fermatQuarticToSpecC.{u}
  let e := fermatQuarticEmbedding.{u}
  let ι := e.holomorphicImmersion (d := 2)
  have hmem_11 : complexificationMap _ e.hyperplaneClass ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgePiece 1 :=
    smoothProjective_hyperplaneClass_mem_hodgePiece (d := 2) e
  -- Prove `complexificationMap _ e.hyperplaneClass ≠ 0` via `∫_S ω_S² > 0`!
  have hne : complexificationMap _ e.hyperplaneClass ≠ 0 := by
    intro h0
    let uK : CInfDeRhamCohomology 2 M 2 :=
      deRhamToCInfDeRham 2 M 2 (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)
    have hK_sm : cinfDeRhamToSmoothSingular 2 M 2 uK = 0 := by
      have hK := smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := 2) e
      change cinfDeRhamToSmoothSingular 2 M 2 uK =
        (Real.pi : ℂ) • singularToSmoothSingular 2 M 2
          (complexificationMap _ e.hyperplaneClass) at hK
      rw [hK, h0, map_zero, smul_zero]
    have huK0 : uK = 0 :=
      (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2)
        (toSpecC := fermatQuarticToSpecC.{u}) 2).1 (hK_sm.trans (map_zero _).symm)
    have hvol_pos := inducedVolumeForm_integral_pos ι
    have hvol_eq : smoothManifoldIntegral 2 M ι.inducedVolumeForm =
        ((Nat.factorial 2 : ℂ)⁻¹) *
          cinfDeRhamTraceTop 2 M (cinfDeRhamWedge 2 M 2 2 uK uK) := by
      have h1 : cinfDeRhamTraceTop 2 M (deRhamToCInfDeRham 2 M 4
          (deRhamClass (globalTwoFormPower ι.inducedKahlerForm 2)
            (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed 2))) =
          smoothManifoldIntegral 2 M (globalTwoFormPower ι.inducedKahlerForm 2) := by
        have hcomp := LinearMap.congr_fun (cinfDeRhamTraceTop_comp_deRhamToCInfDeRham 2 M)
          (deRhamClass (globalTwoFormPower ι.inducedKahlerForm 2)
            (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed 2))
        simpa only [LinearMap.comp_apply, deRhamTraceTop_deRhamClass] using hcomp
      have hw : deRhamToCInfDeRham 2 M 4
          (deRhamClass (globalTwoFormPower ι.inducedKahlerForm 2)
            (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed 2)) =
          cinfDeRhamWedge 2 M 2 2 uK uK := by
        change cinfDeRhamClass _ _ = cinfDeRhamClass _ _
        congr 1
        apply CInfDifferentialForm.ext; intro c hc w; ext v
        simp only [cinfWedge_inChart]
        change (altWedge
          ((globalTwoFormPower ι.inducedKahlerForm 1).toCInf 2 |>.inChart c hc w)
          ((ι.inducedKahlerForm.toCInf 2).inChart c hc w)) v = _
        have hpow1 : (globalTwoFormPower ι.inducedKahlerForm 1).toCInf 2 =
            ι.inducedKahlerForm.toCInf 2 := by
          classical
          apply CInfDifferentialForm.ext; intro c' hc' w'
          by_cases hw' : w' ∈ c'.target
          · ext u
            change altWedge
              (if w' ∈ c'.target then
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 2 → ℂ) (Fin 0) (1 : ℂ) else 0)
              (ι.inducedKahlerForm.inChart c' hc' w') u =
              ι.inducedKahlerForm.inChart c' hc' w' u
            simp only [hw', ↓reduceIte]
            have hp := altWedge_eq_perm_sum
              (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 2 → ℂ) (Fin 0) (1 : ℂ))
              (ι.inducedKahlerForm.inChart c' hc' w') u
            simp only [Nat.factorial_zero, one_mul, ContinuousAlternatingMap.constOfIsEmpty_apply]
              at hp
            have hterm : ∀ τ : Equiv.Perm (Fin (0 + 2)),
                (Equiv.Perm.sign τ : ℤ) •
                  ι.inducedKahlerForm.inChart c' hc' w' (fun j : Fin 2 ↦ u (τ (Fin.natAdd 0 j))) =
                  ι.inducedKahlerForm.inChart c' hc' w' u := fun τ ↦ by
              have hmap : ι.inducedKahlerForm.inChart c' hc' w'
                  (fun j : Fin 2 ↦ u (τ (Fin.natAdd 0 j))) =
                  (Equiv.Perm.sign τ : ℤ) • ι.inducedKahlerForm.inChart c' hc' w' u := by
                have hfun : (fun j : Fin 2 ↦ u (τ (Fin.natAdd 0 j))) = u ∘ τ := by
                  ext j i; congr 2; apply Fin.ext; simp
                rw [hfun]
                exact (ι.inducedKahlerForm.inChart c' hc' w').map_perm u τ
              rw [hmap, ← mul_smul]
              rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
            have hsum : (∑ τ : Equiv.Perm (Fin (0 + 2)),
                (Equiv.Perm.sign τ : ℤ) •
                  ι.inducedKahlerForm.inChart c' hc' w' (fun j : Fin 2 ↦ u (τ (Fin.natAdd 0 j)))) =
                ((2 : ℕ).factorial : ℂ) * ι.inducedKahlerForm.inChart c' hc' w' u := by
              rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
                Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
            rw [hsum] at hp
            exact mul_left_cancel₀ (by norm_num : (((2 : ℕ).factorial : ℕ) : ℂ) ≠ 0) hp
          · rw [((globalTwoFormPower ι.inducedKahlerForm 1).toCInf 2).zero_outside c' hc' w' hw',
              (ι.inducedKahlerForm.toCInf 2).zero_outside c' hc' w' hw']
        rw [hpow1]
      rw [← hw, h1]
      change smoothManifoldIntegral 2 M (((Nat.factorial 2 : ℂ)⁻¹) •
          globalTwoFormPower ι.inducedKahlerForm 2) =
        ((Nat.factorial 2 : ℂ)⁻¹) •
          smoothManifoldIntegral 2 M (globalTwoFormPower ι.inducedKahlerForm 2)
      exact map_smul (smoothManifoldIntegral 2 M) _ _
    rw [huK0, map_zero, map_zero, mul_zero] at hvol_eq
    rw [hvol_eq, Complex.zero_re] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  intro hbot
  exact hne ((Submodule.mem_bot ℂ).mp
    (show complexificationMap _ e.hyperplaneClass ∈ (⊥ : Submodule ℂ _) from hbot ▸ hmem_11))

/-- **RED-TEAM NON-COLLAPSE THEOREM (`canonicalHodgePieceEven_not_collapsed_to_diagonal`)**:
the zero-free-field canonical Hodge decomposition `smoothProjective_canonicalPureHodgeStructureEven`
does NOT collapse to the single `(p, p)` diagonal piece! Witnessed unconditionally by the smooth
projective Fermat quartic K3 surface `S = V(X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴) ⊂ ℙ³_ℂ` at `p = 1`, where
`H^{2, 0}(S) ≠ ⊥` (`r = 2 ≠ 1`), `H^{1, 1}(S) ≠ ⊥`, and `H^{0, 2}(S) ≠ ⊥` simultaneously! -/
theorem canonicalHodgePieceEven_not_collapsed_to_diagonal :
    ∃ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension d toSpecC) (_ : IsProjectiveOverSpecC toSpecC)
      (p : ℕ) (r : ℤ),
      r ≠ (p : ℤ) ∧
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgePiece r ≠ ⊥ :=
  ⟨fermatQuarticScheme.{u}, 2, fermatQuarticToSpecC.{u}, inferInstance, inferInstance,
    1, 2, by decide, fermatQuartic_hodgePiece_2_0_ne_bot.{u}⟩

end HodgeConjecture.Cohomology
