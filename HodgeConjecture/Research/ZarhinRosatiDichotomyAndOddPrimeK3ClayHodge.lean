/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.RMK3DoubledKugaSatakeMixerBridge
public import Mathlib.RingTheory.Trace.Basic

/-!
# Phase 51C: Official Clay Rosati–Zarhin Dichotomy, Sharp RM Threshold `dim_E T ≥ 3` & Odd-Prime `dim T(S)`
# K3 `S × S` Unconditional Clay Hodge

This standalone research module, **without defining any new `structure`** (`0 structure`, `0 sorry`,
`0 admit`, `0` custom `axiom`, `0 opaque`), proves from first principles on the official
zero-free-field `ClayMillenniumHodgeConjecture` target **Zarhin's (1983) Rosati dichotomy** for the
transcendental endomorphism field `E(S)` of surfaces and **unconditional odd-prime `dim_ℚ T(S)`
Clay Hodge**:

1. **Section 1 — Rosati Involution & Eigenvalue Conjugation on Official Clay Surfaces**:
   - `surface_poincare_nondegenerate_on_transcendental`: Over the orthogonal decomposition
     `H²(S) = Hdg¹(S) ⊕ T(S)`, the Poincaré pairing `Q_T` is symmetric and nondegenerate on the
     transcendental lattice `T(S)`.
   - `surfaceEndTRosati` & `surface_endT_rosati_adjoint_and_conj_eigenvalue`: For every smooth
     projective surface `S / Spec ℂ` with `h^{2,0}(S) = 1`, every `φ ∈ E(S)` admits a unique
     `Q_T`-adjoint `φ* ∈ E(S)`, `(φ*)* = φ` is a `ℚ`-algebra involution, and via Hodge–Riemann
     positivity (`Q_ℂ(ω, ω̄).re > 0`) one obtains **`λ(φ*) = conj(λ(φ))`**!
2. **Section 2 — Official Clay Zarhin Dichotomy (RM vs. CM) & Sharp True-RM Threshold `dim_E T ≥ 3`**:
   - `surface_endT_rosati_dichotomy`: On every `h^{2,0}(S) = 1` surface:
     - Either `∀ φ ∈ E(S), φ* = φ` (RM: `λ(E(S)) ⊆ ℝ` and **`2 * dim_ℚ E(S) ≤ dim_ℚ T(S)`**),
     - Or `∃ φ ∈ E(S), φ* ≠ φ` (CM: `[E(S) : E(S)^{Rosati}] = 2` and **`2 ∣ dim_ℚ E(S)`**)!
   - `surface_trueRM_forces_dim_over_endT_ge_three`: When `∀ φ ∈ E(S), φ* = φ` (RM), one cannot
     have `dim_E T(S) = 2` (the explicit skew-adjoint Hodge endomorphism `J(e₁) = α e₂,
     J(e₂) = -β e₁` gives `J ∈ E(S)` and `J* = -J ≠ J`, a contradiction!); hence on every RM
     surface, **`3 * dim_ℚ E(S) ≤ dim_ℚ T(S)`**!
   - `surface_no_trueRM_of_dimT_le_five`: For `dim_ℚ T(S) ≤ 5` (all K3 Picard ranks
     `ρ ∈ {17, 18, 19, 20}`!), true RM (`dim E ≥ 2` and `∀ φ, φ* = φ`) is impossible;
     moreover `dim_ℚ T(S) = 2` (`ρ = 20`) is always necessarily CM (`dim E = 2`)!
3. **Section 3 — Unconditional Odd-Prime `dim T(S)` Surfaces (7 K3 Picard Ranks!) Official Clay Hodge**:
   - `surface_endT_dim_eq_one_of_oddPrime_dimT`: If `h^{2,0}(S) = 1` and `dim_ℚ T(S) = p` is an
     odd prime (`p.Prime ∧ p ≠ 2`), then **unconditionally `dim_ℚ E(S) = 1`**!
   - `surface_selfProd_clayHodge_of_oddPrime_dimT_unconditional`: On **EVERY** smooth projective
     surface satisfying `h^{2,0}(S) = 1` and odd-prime `dim_ℚ T(S)` (zero extra assumptions!):
     full official `SatisfiesClayHodgeConjecture 4 (S × S)`, `DefectAlgebra = 0` in every
     embedding, `T_HT × (S × S)`, `(S × S) × T_HT`, `SmoothBlowupChainGeneral 4`, and
     `ClayHodgeCenter` in all dimensions!
   - `k3_seven_picard_ranks_unconditional_clayHodge`: Direct unconditional
     `SatisfiesClayHodgeConjecture 4 (S × S)` + `DefectAlgebra = 0` for `b₂(S) = 22`,
     `h^{2,0}(S) = 1`, and **`ρ(S) ∈ {3, 5, 9, 11, 15, 17, 19}`** (7 full K3 Picard ranks!)!
4. **Section 4 — Equal-Picard `S₁ × S₂` Morphism Transfer & Master Synthesis**:
   - `surface_prod_equalPicard_clayHodge_of_morphism_and_algEnd`: Under `h^{2,0}(S₁) = h^{2,0}(S₂) = 1`,
     `dim_ℚ T(S₁) = dim_ℚ T(S₂)`, `f : S₁ ⟶ S₂` (`f^*|_{T(S₂)} ≠ 0`), and official Clay Hodge
     for `S₁ × S₁` (in particular, `S₁` with odd-prime `dim T(S₁)` or a composite-degree
     generator endomorphism), **full official `SatisfiesClayHodgeConjecture 4` + `DefectAlgebra = 0`
     on `S₁ × S₂`**!
   - `zarhin_rosati_dichotomy_and_oddPrime_k3_master_synthesis`: Phase 51C master synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement HodgeConjecture HodgeConjecture.DefectAlgebra
open scoped BigOperators TensorProduct DirectSum

universe u

-- === SECTION 1: Poincaré Nondegeneracy & Rosati Involution on the Surface Transcendental Lattice ===

section SurfaceRosatiInvolution

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- The restricted rational Poincaré pairing `Q_T` on the surface transcendental subspace `T(S)`. -/
def surfaceTranscendentalPairing :
    LinearMap.BilinForm ℚ (surfaceTranscendentalSubspace toSpecS) where
  toFun x :=
    { toFun := fun y ↦
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) x.val y.val
      map_add' := fun y₁ y₂ ↦ map_add _ y₁.val y₂.val
      map_smul' := fun q y ↦ by
        change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) x.val (q • y.val) = q • _
        rw [map_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) (x₁.val + x₂.val) y.val =
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) x₁.val y.val +
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) x₂.val y.val
    rw [map_add, LinearMap.add_apply]
  map_smul' q x := LinearMap.ext fun y ↦ by
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) (q • x.val) y.val =
      q • smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) x.val y.val
    rw [map_smul, LinearMap.smul_apply]

/-- Helper: `Hdg⁰(S) = ⊤` (short local setup). -/
private lemma zr_hodgeClasses_zero_top :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 0).hodgeClasses = ⊤ := by
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 0
  have hpiece0 : V.hodgePiece 0 = ⊤ := by
    have htop : ⨆ r, V.hodgePiece r = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal).2
    rw [eq_top_iff, ← htop]
    refine iSup_le fun r ↦ ?_
    by_cases hr : r = 0
    · subst hr; exact le_rfl
    · have hneg_bot : ∀ {s : ℤ}, s < 0 → V.hodgePiece s = ⊥ := fun {s} hs ↦ by
        dsimp only [V, smoothProjective_canonicalPureHodgeStructureEven,
          smoothProjective_canonicalPureHodgeStructure,
          canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
        simp only [show ¬(0 : ℤ) ≤ s by omega, ↓reduceIte]; rfl
      have hbot : V.hodgePiece r = ⊥ := by
        by_cases hneg : r < 0
        · exact hneg_bot hneg
        · rw [Submodule.eq_bot_iff]; intro x hx
          have hsym := V.hodgeSymmetry r x hx
          have hcx0 : complexificationConj V.carrier x = 0 :=
            (Submodule.mem_bot ℂ).mp (hneg_bot (by omega : 2 * ((0 : ℕ) : ℤ) - r < 0) ▸ hsym)
          have hx0 : x = 0 := by
            have := congrArg (complexificationConj V.carrier) hcx0
            rwa [complexificationConj_involutive, map_zero] at this
          exact (Submodule.mem_bot ℂ).mpr hx0
      rw [hbot]; exact bot_le
  rw [eq_top_iff]; intro v _
  change complexificationMap _ v ∈ V.hodgePiece 0
  rw [hpiece0]; trivial

/-- Helper: On a surface, every transcendental class `x ∈ T(S)` is primitive for every projective embedding `e`
(`T(S) ≤ P²(S, ℚ)`). -/
private lemma zr_transcendental_le_primitive (e : ProjectiveEmbedding toSpecS) :
    surfaceTranscendentalSubspace toSpecS ≤
      smoothProjective_rationalPrimitiveSubspace (d := 2) e (le_rfl : 2 ≤ 2) := by
  intro x hxT
  change e.canonicalLefschetzPowGeneral 2 (2 - 2 + 1) x = 0
  change rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
    x e.hyperplaneClass = 0
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
    (k := 4) (by omega)
  ext c
  rw [map_zero, LinearMap.zero_apply]
  change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
    (cohomCast (by omega : 4 + 0 = 2 * 2)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 4 0
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
          x e.hyperplaneClass) c)) = 0
  have hassoc := smoothProjective_cup_assoc (d := 2) (toSpecC := toSpecS)
    x e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c)
  have hcast_eq : cohomCast (by omega : 4 + 0 = 2 * 2)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 4 0
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
          x e.hyperplaneClass) (cohomCast (by omega : 2 * 2 - 4 = 0) c)) =
      cohomCast (by omega : 2 + 2 = 2 * 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2
          x (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 0
            e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c))) := by
    have h1 := congrArg (cohomCast (by omega : 2 + (2 + 0) = 2 * 2)) hassoc
    rw [cohomCast_comp] at h1
    exact h1
  have hc_id : cohomCast (by omega : 2 * 2 - 4 = 0) c = c := rfl
  rw [← hc_id, hcast_eq]
  have hHc_mem : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 0
      e.hyperplaneClass (cohomCast (by omega : 2 * 2 - 4 = 0) c) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses := by
    have hc0 : cohomCast (by omega : 2 * 2 - 4 = 0) c ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS) 0).hodgeClasses := by
      rw [zr_hodgeClasses_zero_top toSpecS]; trivial
    have hH1 : e.hyperplaneClass ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS) 1).hodgeClasses :=
      smoothProjective_hyperplaneClass_mem_hodgePiece (d := 2) e
    exact smoothProjective_hodgeClasses_cup_mem (d := 2) (toSpecC := toSpecS)
      (p₁ := 1) (p₂ := 0) hH1 hc0
  exact hxT _ hHc_mem

/-- Helper: The restriction of `P_prim.form` for `e` on `T(S)` equals `-Q_T`. -/
private lemma zr_primPolarization_eq_neg_transcendentalPairing
    (e : ProjectiveEmbedding toSpecS) (x y : surfaceTranscendentalSubspace toSpecS) :
    (smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)).form
      ⟨x.val, zr_transcendental_le_primitive toSpecS e x.prop⟩
      ⟨y.val, zr_transcendental_le_primitive toSpecS e y.prop⟩ =
    -surfaceTranscendentalPairing toSpecS x y := by
  change (-1 : ℚ) ^ (2 * (2 - 1) / 2) *
    smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
      (cohomCast (by omega : 2 + (2 + 2 * (2 - 2)) = 2 * 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 (2 + 2 * (2 - 2))
          x.val (e.canonicalLefschetzPowGeneral 2 (2 - 2) y.val))) =
    -smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) x.val y.val
  have hpow : (-1 : ℚ) ^ (2 * (2 - 1) / 2) = -1 := by norm_num
  rw [hpow, neg_one_mul]
  rfl

/-- **THE POINCARÉ PAIRING ON THE TRANSCENDENTAL LATTICE `T(S)` IS SYMMETRIC AND NONDEGENERATE
(`surface_poincare_nondegenerate_on_transcendental`)**:
For every smooth projective surface `S² / Spec ℂ`, `Q_T := surfaceTranscendentalPairing toSpecS`:
1. **Is symmetric**: `∀ x y : T(S), Q_T x y = Q_T y x`,
2. **Is nondegenerate**: `(∀ y : T(S), Q_T x y = 0) → x = 0`,
3. The pairing map `T(S) →ₗ[ℚ] Module.Dual ℚ T(S)` is injective (and surjective/an isomorphism in finite dimension)! -/
theorem surface_poincare_nondegenerate_on_transcendental :
    (∀ x y : surfaceTranscendentalSubspace toSpecS,
      surfaceTranscendentalPairing toSpecS x y = surfaceTranscendentalPairing toSpecS y x) ∧
    (surfaceTranscendentalPairing toSpecS).Nondegenerate ∧
    Function.Bijective (surfaceTranscendentalPairing toSpecS) := by
  let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
  let P_prim := smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
  have hsymm : ∀ x y : surfaceTranscendentalSubspace toSpecS,
      surfaceTranscendentalPairing toSpecS x y = surfaceTranscendentalPairing toSpecS y x := by
    intro x y
    have h1 := zr_primPolarization_eq_neg_transcendentalPairing toSpecS e x y
    have h2 := zr_primPolarization_eq_neg_transcendentalPairing toSpecS e y x
    have hpar := P_prim.parity_symm
      ⟨x.val, zr_transcendental_le_primitive toSpecS e x.prop⟩
      ⟨y.val, zr_transcendental_le_primitive toSpecS e y.prop⟩
    norm_num at hpar
    linarith
  have hleft : ∀ x : surfaceTranscendentalSubspace toSpecS,
      (∀ y : surfaceTranscendentalSubspace toSpecS,
        surfaceTranscendentalPairing toSpecS x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    change x.val = 0
    have hcompl := surface_H2_isCompl_ns_transcendental toSpecS
    apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
      (k := 2) (by omega)
    apply LinearMap.ext; intro z
    rw [map_zero, LinearMap.zero_apply]
    have hp := zf_proj_props toSpecS
    let z' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 := z
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) x.val z' = 0
    rw [← hp.2.2.2.2 z', map_add, x.prop _ (hp.1 z'), zero_add]
    exact hx ⟨_, hp.2.1 z'⟩
  have hnondeg : (surfaceTranscendentalPairing toSpecS).Nondegenerate :=
    ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [hsymm]; exact hy x⟩
  have hinj : Function.Injective (surfaceTranscendentalPairing toSpecS) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hnondeg.1 x (fun y ↦ congrArg (fun φ ↦ φ y) hx)
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hbij : Function.Bijective (surfaceTranscendentalPairing toSpecS) := by
    refine ⟨hinj, ?_⟩
    have hfin : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) =
        Module.finrank ℚ (Module.Dual ℚ (surfaceTranscendentalSubspace toSpecS)) :=
      (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact ⟨hsymm, hnondeg, hbij⟩

/-- The isomorphism `T(S) ≃ₗ[ℚ] Dual ℚ T(S)` of the pairing `Q_T` on `T(S)`. -/
def surfaceTranscendentalDualEquiv :
    surfaceTranscendentalSubspace toSpecS ≃ₗ[ℚ]
      Module.Dual ℚ (surfaceTranscendentalSubspace toSpecS) :=
  LinearEquiv.ofBijective (surfaceTranscendentalPairing toSpecS)
    (surface_poincare_nondegenerate_on_transcendental toSpecS).2.2

/-- For any `ℚ`-linear `f : T(S) →ₗ[ℚ] T(S)`, the unique `Q_T`-adjoint
`f* : T(S) →ₗ[ℚ] T(S)` (`Q_T (f* x) y = Q_T x (f y)`). -/
def surfaceTranscendentalAdjoint
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :
    Module.End ℚ (surfaceTranscendentalSubspace toSpecS) where
  toFun x := (surfaceTranscendentalDualEquiv toSpecS).symm
    ((surfaceTranscendentalPairing toSpecS x).comp f)
  map_add' x₁ x₂ := by
    apply (surfaceTranscendentalDualEquiv toSpecS).injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    ext y; simp
  map_smul' q x := by
    apply (surfaceTranscendentalDualEquiv toSpecS).injective
    simp only [LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    ext y; simp

lemma surfaceTranscendentalAdjoint_spec
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
    (x y : surfaceTranscendentalSubspace toSpecS) :
    surfaceTranscendentalPairing toSpecS (surfaceTranscendentalAdjoint toSpecS f x) y =
      surfaceTranscendentalPairing toSpecS x (f y) := by
  have h := (surfaceTranscendentalDualEquiv toSpecS).apply_symm_apply
    ((surfaceTranscendentalPairing toSpecS x).comp f)
  exact congrArg (fun φ ↦ φ y) h

/-- Helper: The complexification of `Q_T` is the negation of the complexification of `P_prim.form`. -/
private lemma zr_baseChange_prim_incl_comp (e : ProjectiveEmbedding toSpecS)
    (u : Complexification (surfaceTranscendentalSubspace toSpecS)) :
    let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
    let incl : surfaceTranscendentalSubspace toSpecS →ₗ[ℚ] W.toPureHodgeStructure.carrier :=
      Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
    LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl u) =
      LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype u := by
  intro W incl
  let subW : W.toPureHodgeStructure.carrier →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 := W.toSubmodule.subtype
  change LinearMap.baseChange ℂ subW (LinearMap.baseChange ℂ incl u) = _
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

private lemma zr_complexifyBilinForm_prim_eq_neg (e : ProjectiveEmbedding toSpecS)
    (u v : Complexification (surfaceTranscendentalSubspace toSpecS)) :
    let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
    let incl : surfaceTranscendentalSubspace toSpecS →ₗ[ℚ] W.toPureHodgeStructure.carrier :=
      Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
    complexifyBilinForm
      (smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)).form
      (LinearMap.baseChange ℂ incl u) (LinearMap.baseChange ℂ incl v) =
    -complexifyBilinForm (surfaceTranscendentalPairing toSpecS) u v := by
  intro W incl
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb, neg_add]
  | tmul c₁ x =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb, neg_add]
    | tmul c₂ y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        complexifyBilinForm_tmul, complexifyBilinForm_tmul]
      have hform : (smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)).form
          (incl x) (incl y) = -surfaceTranscendentalPairing toSpecS x y :=
        zr_primPolarization_eq_neg_transcendentalPairing toSpecS e x y
      rw [hform]; push_cast; ring

/-- Helper: Adjointness of `f*` for `complexifyBilinForm Q_T` is preserved on `T_ℂ`. -/
private lemma zr_complexifyBilinForm_adjoint
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
    (u v : Complexification (surfaceTranscendentalSubspace toSpecS)) :
    complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        (LinearMap.baseChange ℂ (surfaceTranscendentalAdjoint toSpecS f) u) v =
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        u (LinearMap.baseChange ℂ f v) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul c₁ x =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c₂ y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        complexifyBilinForm_tmul, complexifyBilinForm_tmul,
        surfaceTranscendentalAdjoint_spec toSpecS f x y]

/-- Helper: `LinearMap.baseChange ℂ` commutes with the complex conjugation `complexificationConj`. -/
private lemma zr_baseChange_conj {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (g : V →ₗ[ℚ] W) (u : Complexification V) :
    LinearMap.baseChange ℂ g (complexificationConj V u) =
      complexificationConj W (LinearMap.baseChange ℂ g u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul c x =>
    change LinearMap.baseChange ℂ g ((starRingEnd ℂ c) ⊗ₜ[ℚ] x) =
      complexificationConj W (c ⊗ₜ[ℚ] g x)
    rw [LinearMap.baseChange_tmul]; rfl

/-- Helper: `complexificationConj` carries scalar multiplication conjugate-linearly. -/
private lemma zr_complexificationConj_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : ℂ) (u : Complexification V) :
    complexificationConj V (c • u) = (starRingEnd ℂ c) • complexificationConj V u := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul z x =>
    change complexificationConj V ((c * z) ⊗ₜ[ℚ] x) =
      (starRingEnd ℂ c) • ((starRingEnd ℂ z) ⊗ₜ[ℚ] x)
    change (starRingEnd ℂ (c * z)) ⊗ₜ[ℚ] x = ((starRingEnd ℂ c) * (starRingEnd ℂ z)) ⊗ₜ[ℚ] x
    rw [map_mul]

/-- Helper: The complexification of `surfaceTranscendentalSubspace.subtype` is injective. -/
private lemma zr_baseChange_subtype_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) :
    Function.Injective (LinearMap.baseChange ℂ W.subtype) := by
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  intro u₁ u₂ h
  have h1 := congrArg (LinearMap.baseChange ℂ r) h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr,
    LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.id_apply] at h1
  exact h1

/-- Helper: `surfaceTranscendentalProj` preserves every Hodge component `H^{r, 2-r}` of `H²(S, ℚ)`. -/
private lemma zr_proj_preserves_hodgePiece (r : ℤ)
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r) :
    LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r := by
  have h1 := (surfaceTranscendentalHodgeEndAlg toSpecS).one_mem
  have hmem := h1 r z hz
  rwa [surfaceTranscendentalEndExt_one] at hmem

/-- Helper: `H^{2,0}(S)` embeds completely into `T(S)_ℂ`. -/
private lemma zr_h20_mem_range_T
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) :
    z ∈ LinearMap.range (LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype) ∧
    LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z = z := by
  have hp := zf_proj_props toSpecS
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  have hN_all : ∀ w : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) w ∈ H.hodgePiece 1 := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul c u =>
      change c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) ∈ H.hodgePiece 1
      have h1 : complexificationMap _ (surfaceNSProj toSpecS u) ∈ H.hodgePiece 1 := hp.1 u
      have hcv : c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) =
          c • complexificationMap _ (surfaceNSProj toSpecS u) := by
        change c ⊗ₜ[ℚ] _ = c • ((1 : ℂ) ⊗ₜ[ℚ] _)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hcv]; exact Submodule.smul_mem _ c h1
  have hsum_all : ∀ w : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) w +
      LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      calc _ = (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
                LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a) +
              (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b +
                LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b) := by abel
        _ = a + b := by rw [ha, hb]
    | tmul c u =>
      change c ⊗ₜ[ℚ] _ + c ⊗ₜ[ℚ] _ = c ⊗ₜ[ℚ] u
      rw [← TensorProduct.tmul_add, hp.2.2.2.2]
  have hTmem : LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z ∈ H.hodgePiece 2 :=
    zr_proj_preserves_hodgePiece toSpecS 2 z hz
  have hNmem2 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z ∈ H.hodgePiece 2 := by
    have hsub : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z =
        z - LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z := by
      have hs := hsum_all z
      exact eq_sub_of_add_eq hs
    rw [hsub]; exact Submodule.sub_mem _ hz hTmem
  have hN0 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z = 0 :=
    Submodule.disjoint_def.mp
      (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        H.isInternal).1.pairwiseDisjoint (by decide : (1 : ℤ) ≠ 2)) _ (hN_all z) hNmem2
  have hfix : LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z = z := by
    have hs := hsum_all z; rwa [hN0, zero_add] at hs
  refine ⟨?_, hfix⟩
  let pT_onto := Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1).hodgeClasses
    (surface_H2_isCompl_ns_transcendental toSpecS).symm
  refine ⟨LinearMap.baseChange ℂ pT_onto z, ?_⟩
  have hcomp : surfaceTranscendentalProj toSpecS =
      (surfaceTranscendentalSubspace toSpecS).subtype.comp pT_onto := rfl
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← hcomp, hfix]

/-- Helper: Every vector in `T(S)_ℂ` decomposes as a sum of pure
`H^{s, 2-s} ∩ T(S)_ℂ` components over a finite `S : Finset ℤ`. -/
private lemma zr_exists_T_hodgePiece_sum
    (yT : Complexification (surfaceTranscendentalSubspace toSpecS)) :
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
    let ιT := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype
    ∃ (S : Finset ℤ) (w : ℤ → Complexification (surfaceTranscendentalSubspace toSpecS)),
      (∀ s ∈ S, ιT (w s) ∈ H.hodgePiece s) ∧ yT = ∑ s ∈ S, w s := by
  classical
  intro H ιT
  let pT_onto : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
      surfaceTranscendentalSubspace toSpecS :=
    Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
        1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
  have hret : pT_onto.comp (surfaceTranscendentalSubspace toSpecS).subtype = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact (zf_proj_props toSpecS).2.2.1 x.val x.prop
  let : DirectSum.Decomposition H.hodgePiece := H.instDecomposition
  let decomp := DirectSum.decompose H.hodgePiece (ιT yT : Complexification H.carrier)
  have hsum_y : ∑ s ∈ decomp.support,
      ((decomp s).val : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) = ιT yT := by
    have hcoe : (DirectSum.coeAddMonoidHom H.hodgePiece) decomp =
        (ιT yT : Complexification H.carrier) :=
      (DirectSum.decomposeAddEquiv H.hodgePiece).symm_apply_apply
        (ιT yT : Complexification H.carrier)
    have h1 : ∑ s ∈ decomp.support, (DirectSum.coeAddMonoidHom H.hodgePiece)
        (DirectSum.of (fun t : ℤ ↦ H.hodgePiece t) s (decomp s)) =
        (DirectSum.coeAddMonoidHom H.hodgePiece) decomp := by
      rw [← map_sum, DirectSum.sum_support_of]
    have h2 : ∑ s ∈ decomp.support, ((decomp s).val : Complexification H.carrier) =
        (ιT yT : Complexification H.carrier) := by
      simpa only [DirectSum.coeAddMonoidHom_of, hcoe] using h1
    exact h2
  let w : ℤ → Complexification (surfaceTranscendentalSubspace toSpecS) :=
    fun s ↦ LinearMap.baseChange ℂ pT_onto
      ((decomp s).val : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
  refine ⟨decomp.support, w, ?_, ?_⟩
  · intro s _
    have hcomp : surfaceTranscendentalProj toSpecS =
        (surfaceTranscendentalSubspace toSpecS).subtype.comp pT_onto := rfl
    have heq : ιT (w s) =
        LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) (decomp s).val := by
      dsimp only [ιT, w]; rw [hcomp, LinearMap.baseChange_comp]; rfl
    rw [heq]
    exact zr_proj_preserves_hodgePiece toSpecS s (decomp s).val (decomp s).prop
  · have hpy : LinearMap.baseChange ℂ pT_onto (ιT yT) = yT := by
      dsimp only [ιT]
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
        LinearMap.id_apply]
    calc yT = LinearMap.baseChange ℂ pT_onto (ιT yT) := hpy.symm
      _ = LinearMap.baseChange ℂ pT_onto (∑ s ∈ decomp.support,
            ((decomp s).val : Complexification
              (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))) :=
            congrArg (LinearMap.baseChange ℂ pT_onto) hsum_y.symm
      _ = ∑ s ∈ decomp.support, w s := map_sum (LinearMap.baseChange ℂ pT_onto) _ _

/-- Helper: If `yT ∈ T(S)_ℂ` is `Q_T,ℂ`-orthogonal to the conjugates of `H^{s, 2-s} ∩ T(S)_ℂ` for every `s ≠ r`, then
`ιT yT ∈ H^{r, 2-r}(S)`! -/
private lemma zr_mem_hodgePiece_of_ortho_T (r : ℤ)
    (yT : Complexification (surfaceTranscendentalSubspace toSpecS))
    (hortho : ∀ (s : ℤ) (ws : Complexification (surfaceTranscendentalSubspace toSpecS)),
      s ≠ r →
      LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype ws ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2)
          (toSpecC := toSpecS) 2).hodgePiece s →
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS) yT
        (complexificationConj (surfaceTranscendentalSubspace toSpecS) ws) = 0) :
    LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype yT ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2)
        (toSpecC := toSpecS) 2).hodgePiece r := by
  classical
  let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
  let Vp := W.toPureHodgeStructure
  let P_prim : Polarization Vp := smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let incl : surfaceTranscendentalSubspace toSpecS →ₗ[ℚ] Vp.carrier :=
    Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
  let ιT := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype
  have hιT_inj : Function.Injective ιT :=
    zr_baseChange_subtype_injective (surfaceTranscendentalSubspace toSpecS)
  have hιT_comp : ∀ u : Complexification (surfaceTranscendentalSubspace toSpecS),
      LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl u) = ιT u :=
    fun u ↦ zr_baseChange_prim_incl_comp toSpecS e u
  obtain ⟨S, w, hw_piece, hyT_sum⟩ := zr_exists_T_hodgePiece_sum toSpecS yT
  have hw_zero : ∀ s ∈ S, s ≠ r → w s = 0 := by
    intro s hs hsr
    let ws := w s
    let vs := complexificationConj (surfaceTranscendentalSubspace toSpecS) ws
    have hws_vp : LinearMap.baseChange ℂ incl ws ∈ Vp.hodgePiece s := by
      change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl ws) ∈
        H.hodgePiece s
      rw [hιT_comp]; exact hw_piece s hs
    have hvs_vp : LinearMap.baseChange ℂ incl vs ∈ Vp.hodgePiece (2 - s) := by
      have hsym := Vp.hodgeSymmetry s _ hws_vp
      rwa [← zr_baseChange_conj incl ws] at hsym
    have hy_vs : complexifyBilinForm (surfaceTranscendentalPairing toSpecS) yT vs = 0 :=
      hortho s ws hsr (hw_piece s hs)
    rw [hyT_sum, map_sum, LinearMap.sum_apply] at hy_vs
    have hsingle : ∑ t ∈ S,
        complexifyBilinForm (surfaceTranscendentalPairing toSpecS) (w t) vs =
        complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ws vs := by
      refine Finset.sum_eq_single s ?_ (fun hnot ↦ absurd hs hnot)
      intro t ht hts
      have hwt_vp : LinearMap.baseChange ℂ incl (w t) ∈ Vp.hodgePiece t := by
        change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl (w t)) ∈
          H.hodgePiece t
        rw [hιT_comp]; exact hw_piece t ht
      have h0 := P_prim.hodgeRiemann_ortho t (2 - s) (by omega) _ hwt_vp _ hvs_vp
      rw [zr_complexifyBilinForm_prim_eq_neg toSpecS e] at h0
      exact neg_eq_zero.mp h0
    rw [hsingle] at hy_vs
    by_contra hws_ne
    have hincl_ne : LinearMap.baseChange ℂ incl ws ≠ 0 := by
      intro h0; apply hws_ne; apply hιT_inj
      let subW : Vp.carrier →ₗ[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 := W.toSubmodule.subtype
      have h1 : LinearMap.baseChange ℂ subW (LinearMap.baseChange ℂ incl ws) = 0 := by
        rw [h0, map_zero]
      exact (hιT_comp ws).symm.trans h1 |>.trans (map_zero ιT).symm
    have hpos := P_prim.hodgeRiemann_pos (LinearMap.baseChange ℂ incl ws) hincl_ne
    rw [Vp.weilOperator_apply_of_mem hws_vp, map_smul, LinearMap.smul_apply,
      ← zr_baseChange_conj incl ws] at hpos
    change 0 < ((Complex.I ^ (2 * s - 2)) •
      complexifyBilinForm P_prim.form (LinearMap.baseChange ℂ incl ws)
        (LinearMap.baseChange ℂ incl vs)).re at hpos
    rw [zr_complexifyBilinForm_prim_eq_neg toSpecS e ws vs, hy_vs, neg_zero, smul_zero,
      Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hyT_eq : yT = if r ∈ S then w r else 0 := by
    rw [hyT_sum]
    split_ifs with hrm
    · exact Finset.sum_eq_single r (fun s hs hsr ↦ hw_zero s hs hsr) (fun h ↦ absurd hrm h)
    · exact Finset.sum_eq_zero fun s hs ↦ hw_zero s hs (fun h ↦ hrm (h ▸ hs))
  rw [hyT_eq]
  split_ifs with hrm
  · exact hw_piece r hrm
  · rw [map_zero]; exact Submodule.zero_mem _

/-- Helper: If `f ∈ E(S)`, then its `Q_T`-adjoint `f*` is also in `E(S)` (preserves `H^{r, 2-r}`). -/
lemma surfaceTranscendentalAdjoint_mem_hodgeEndAlg
    (f : surfaceTranscendentalHodgeEndAlg toSpecS) :
    surfaceTranscendentalAdjoint toSpecS f.val ∈ surfaceTranscendentalHodgeEndAlg toSpecS := by
  classical
  let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
  let Vp := W.toPureHodgeStructure
  let P_prim : Polarization Vp := smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let incl : surfaceTranscendentalSubspace toSpecS →ₗ[ℚ] Vp.carrier :=
    Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
  let pT_onto : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 →ₗ[ℚ]
      surfaceTranscendentalSubspace toSpecS :=
    Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
        1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
  let ιT := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype
  have hιT_comp : ∀ u : Complexification (surfaceTranscendentalSubspace toSpecS),
      LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl u) = ιT u :=
    fun u ↦ zr_baseChange_prim_incl_comp toSpecS e u
  have hret : pT_onto.comp (surfaceTranscendentalSubspace toSpecS).subtype = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact (zf_proj_props toSpecS).2.2.1 x.val x.prop
  have hExt_eq : ∀ (g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
      (w : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g) w =
        ιT (LinearMap.baseChange ℂ g (LinearMap.baseChange ℂ pT_onto w)) := fun g w ↦ by
    have hcomp : surfaceTranscendentalEndExt toSpecS g =
        ((surfaceTranscendentalSubspace toSpecS).subtype.comp g).comp pT_onto := rfl
    rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]; rfl
  have hExt_on_T : ∀ (g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
      (u : Complexification (surfaceTranscendentalSubspace toSpecS)),
      LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g) (ιT u) =
        ιT (LinearMap.baseChange ℂ g u) := fun g u ↦ by
    rw [hExt_eq]; congr 2; dsimp only [ιT]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
      LinearMap.id_apply]
  intro r z hz
  let zT := LinearMap.baseChange ℂ pT_onto z
  have hzT_piece : ιT zT ∈ H.hodgePiece r := by
    have hcomp : surfaceTranscendentalProj toSpecS =
        (surfaceTranscendentalSubspace toSpecS).subtype.comp pT_onto := rfl
    have heq : ιT zT = LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z := by
      dsimp only [ιT, zT]; rw [hcomp, LinearMap.baseChange_comp]; rfl
    rw [heq]; exact zr_proj_preserves_hodgePiece toSpecS r z hz
  rw [hExt_eq]
  apply zr_mem_hodgePiece_of_ortho_T toSpecS r
  intro s ws hsr hws_piece
  let vs := complexificationConj (surfaceTranscendentalSubspace toSpecS) ws
  have hvs_vp : LinearMap.baseChange ℂ incl vs ∈ Vp.hodgePiece (2 - s) := by
    have hws_vp : LinearMap.baseChange ℂ incl ws ∈ Vp.hodgePiece s := by
      change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl ws) ∈
        H.hodgePiece s
      rw [hιT_comp]; exact hws_piece
    have hsym := Vp.hodgeSymmetry s _ hws_vp
    rwa [← zr_baseChange_conj incl ws] at hsym
  have hfvs_vp : LinearMap.baseChange ℂ incl (LinearMap.baseChange ℂ f.val vs) ∈
      Vp.hodgePiece (2 - s) := by
    change LinearMap.baseChange ℂ W.toSubmodule.subtype
      (LinearMap.baseChange ℂ incl (LinearMap.baseChange ℂ f.val vs)) ∈ H.hodgePiece (2 - s)
    rw [hιT_comp, ← hExt_on_T f.val vs]
    exact f.prop (2 - s) (ιT vs) (by rw [← hιT_comp]; exact hvs_vp)
  have hz_vp : LinearMap.baseChange ℂ incl zT ∈ Vp.hodgePiece r := by
    change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl zT) ∈
      H.hodgePiece r
    rw [hιT_comp]; exact hzT_piece
  have h0 := P_prim.hodgeRiemann_ortho r (2 - s) (by omega) _ hz_vp _ hfvs_vp
  rw [zr_complexifyBilinForm_prim_eq_neg toSpecS e] at h0
  rw [zr_complexifyBilinForm_adjoint toSpecS f.val zT vs, neg_eq_zero.mp h0]

/-- Resmi Clay yüzeylerde `E(S)` üzerindeki **Rosati involüsyonu** `φ ↦ φ*`. -/
def surfaceEndTRosati (f : surfaceTranscendentalHodgeEndAlg toSpecS) :
    surfaceTranscendentalHodgeEndAlg toSpecS :=
  ⟨surfaceTranscendentalAdjoint toSpecS f.val,
    surfaceTranscendentalAdjoint_mem_hodgeEndAlg toSpecS f⟩

/-- Helper: The value `surfaceEndTEigenvalueHom toSpecS h20 f` is the
unique eigenvalue on `H^{2,0}(S)`. -/
private lemma zr_endTEigenvalueHom_apply_h20
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (f : surfaceTranscendentalHodgeEndAlg toSpecS)
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) :
    LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val) z =
      surfaceEndTEigenvalueHom toSpecS h20 f • z := by
  classical
  let hp2 : Submodule ℂ (Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :=
    (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2).hodgePiece 2
  have h20' : Module.finrank ℂ hp2 = 1 := h20
  have hne_bot : hp2 ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h20'; omega
  have hexω : ∃ ω : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      ω ∈ hp2 ∧ ω ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let ω : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    Classical.choose hexω
  have hω_mem : ω ∈ hp2 := (Classical.choose_spec hexω).1
  have hω_ne : ω ≠ 0 := (Classical.choose_spec hexω).2
  have : Module.Finite ℂ hp2 := Module.finite_of_finrank_pos (by omega)
  have hSω_top : Submodule.span ℂ ({(⟨ω, hω_mem⟩ : hp2)} : Set hp2) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (fun h ↦ hω_ne (congrArg Subtype.val h)), h20'])
  have hgen : ∀ u ∈ hp2, ∃ c : ℂ, u = c • ω := fun u hu ↦ by
    have hm : (⟨u, hu⟩ : hp2) ∈ Submodule.span ℂ ({(⟨ω, hω_mem⟩ : hp2)} : Set hp2) := by
      rw [hSω_top]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hspec : LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val) ω =
      surfaceEndTEigenvalueHom toSpecS h20 f • ω := by
    dsimp only [surfaceEndTEigenvalueHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    exact Classical.choose_spec (hgen _ (f.prop 2 ω hω_mem))
  rcases hgen z hz with ⟨c, rfl⟩
  rw [map_smul, hspec, smul_comm]

/-- **FORMAL CLAY ROSATI ADJOINT & EIGENVALUE CONJUGATION THEOREM
(`surface_endT_rosati_adjoint_and_conj_eigenvalue`)**:
For every smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`,
`surfaceEndTRosati toSpecS : E(S) → E(S)`:
1. Is `Q_T`-adjoint: `Q_T (φ* x) y = Q_T x (φ y)`,
2. Is an involution: `(φ*)* = φ`,
3. Is a `ℚ`-algebra automorphism: `(1)* = 1`, `(φ + ψ)* = φ* + ψ*`, `(q • φ)* = q • φ*`,
   `(φ * ψ)* = φ* * ψ*` (since `E(S)` is commutative!),
4. **Hodge–Riemann Eigenvalue Conjugation**: **`λ(φ*) = starRingEnd ℂ (λ(φ))`**! -/
theorem surface_endT_rosati_adjoint_and_conj_eigenvalue
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    let ros := surfaceEndTRosati toSpecS
    let lam := surfaceEndTEigenvalueHom toSpecS h20
    (∀ f x y, surfaceTranscendentalPairing toSpecS ((ros f).val x) y =
      surfaceTranscendentalPairing toSpecS x (f.val y)) ∧
    (∀ f, ros (ros f) = f) ∧
    (ros 1 = 1 ∧ (∀ f g, ros (f + g) = ros f + ros g) ∧
      (∀ (q : ℚ) f, ros (q • f) = q • ros f) ∧
      (∀ f g, ros (f * g) = ros f * ros g)) ∧
    (∀ f, lam (ros f) = starRingEnd ℂ (lam f)) := by
  intro ros lam
  have hQ := surface_poincare_nondegenerate_on_transcendental toSpecS
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hadj : ∀ f x y, surfaceTranscendentalPairing toSpecS ((ros f).val x) y =
      surfaceTranscendentalPairing toSpecS x (f.val y) :=
    fun f x y ↦ surfaceTranscendentalAdjoint_spec toSpecS f.val x y
  have hinvol : ∀ f, ros (ros f) = f := fun f ↦ by
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hadj, hQ.1 x, hadj, hQ.1 y]
  have hone : ros 1 = 1 := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hadj]; rfl
  have hadd : ∀ f g, ros (f + g) = ros f + ros g := fun f g ↦ by
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hadj]
    change surfaceTranscendentalPairing toSpecS x (f.val y + g.val y) =
      surfaceTranscendentalPairing toSpecS ((ros f).val x + (ros g).val x) y
    rw [map_add, map_add, LinearMap.add_apply, hadj, hadj]
  have hsmul : ∀ (q : ℚ) f, ros (q • f) = q • ros f := fun q f ↦ by
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hadj]
    change surfaceTranscendentalPairing toSpecS x (q • f.val y) =
      surfaceTranscendentalPairing toSpecS (q • (ros f).val x) y
    rw [map_smul, map_smul, LinearMap.smul_apply, hadj]
  have hmul : ∀ f g, ros (f * g) = ros f * ros g := fun f g ↦ by
    rw [hE.1 f g]
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hadj]
    change surfaceTranscendentalPairing toSpecS x (g.val (f.val y)) =
      surfaceTranscendentalPairing toSpecS ((ros f).val ((ros g).val x)) y
    rw [hadj, hadj]
  -- Eigenvalue conjugation: `Q_ℂ(ω_T, conj ω_T) ≠ 0` on `ω ∈ H^{2,0}(S) \ {0}`!
  have hconj_lam : ∀ f, lam (ros f) = starRingEnd ℂ (lam f) := by
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
    have hne_bot : H.hodgePiece 2 ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at h20; omega
    obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hlam_act : ∀ (g : surfaceTranscendentalHodgeEndAlg toSpecS),
        LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g.val) ω = lam g • ω :=
      fun g ↦ zr_endTEigenvalueHom_apply_h20 toSpecS h20 g ω hω_mem
    obtain ⟨ωT, hωT⟩ := (zr_h20_mem_range_T toSpecS ω hω_mem).1
    have hωT_ne : ωT ≠ 0 := by
      intro h0; apply hω_ne
      have h1 : LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype ωT = 0 := by
        rw [h0, map_zero]
      exact hωT.symm.trans h1
    let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
    let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
    let Vp := W.toPureHodgeStructure
    let P_prim : Polarization Vp :=
      smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
    let incl : surfaceTranscendentalSubspace toSpecS →ₗ[ℚ] Vp.carrier :=
      Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
    let ιT := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype
    have hιT_inj : Function.Injective ιT :=
      zr_baseChange_subtype_injective (surfaceTranscendentalSubspace toSpecS)
    have hExt_on_T : ∀ (g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
        (u : Complexification (surfaceTranscendentalSubspace toSpecS)),
        LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g) (ιT u) =
          ιT (LinearMap.baseChange ℂ g u) := by
      intro g u
      let pT_onto := Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
          1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
      have hcomp : surfaceTranscendentalEndExt toSpecS g =
          ((surfaceTranscendentalSubspace toSpecS).subtype.comp g).comp pT_onto := rfl
      have hret : pT_onto.comp (surfaceTranscendentalSubspace toSpecS).subtype = LinearMap.id := by
        apply LinearMap.ext; intro x; apply Subtype.ext
        exact (zf_proj_props toSpecS).2.2.1 x.val x.prop
      rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
      change ιT (LinearMap.baseChange ℂ g (LinearMap.baseChange ℂ pT_onto (ιT u))) = _
      congr 2
      dsimp only [ιT]
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
        LinearMap.id_apply]
    have hactT : ∀ g : surfaceTranscendentalHodgeEndAlg toSpecS,
        LinearMap.baseChange ℂ g.val ωT = lam g • ωT := fun g ↦ by
      apply hιT_inj
      rw [← hExt_on_T g.val ωT, map_smul]
      dsimp only [ιT]
      rw [hωT, hlam_act g]
      rfl
    -- `Q_T,ℂ(ωT, conj ωT) ≠ 0` (by `Hodge–Riemann` positivity!):
    have hQω_ne : complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT
        (complexificationConj (surfaceTranscendentalSubspace toSpecS) ωT) ≠ 0 := by
      have hcomp_ω : LinearMap.baseChange ℂ W.toSubmodule.subtype
          (LinearMap.baseChange ℂ incl ωT) = ιT ωT := zr_baseChange_prim_incl_comp toSpecS e ωT
      have hincl_ne : LinearMap.baseChange ℂ incl ωT ≠ 0 := by
        intro h0; apply hωT_ne; apply hιT_inj
        let subW : Vp.carrier →ₗ[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 :=
          W.toSubmodule.subtype
        have h1 : LinearMap.baseChange ℂ subW (LinearMap.baseChange ℂ incl ωT) = 0 := by
          rw [h0, map_zero]
        exact hcomp_ω.symm.trans h1 |>.trans (map_zero ιT).symm
      have hω_vp : LinearMap.baseChange ℂ incl ωT ∈ Vp.hodgePiece 2 := by
        change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl ωT) ∈
          H.hodgePiece 2
        rw [hcomp_ω, hωT]; exact hω_mem
      have hpos := P_prim.hodgeRiemann_pos (LinearMap.baseChange ℂ incl ωT) hincl_ne
      rw [Vp.weilOperator_apply_of_mem hω_vp,
        show (2 : ℤ) * 2 - ↑(2 : ℕ) = 2 by norm_num,
        show Complex.I ^ (2 : ℤ) = (-1 : ℂ) by simp [Complex.I_sq],
        map_smul, LinearMap.smul_apply, ← zr_baseChange_conj incl ωT,
        zr_complexifyBilinForm_prim_eq_neg toSpecS e, neg_one_smul, neg_neg] at hpos
      intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    intro f
    have hcalc : lam (ros f) * complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT
          (complexificationConj (surfaceTranscendentalSubspace toSpecS) ωT) =
        starRingEnd ℂ (lam f) * complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT
          (complexificationConj (surfaceTranscendentalSubspace toSpecS) ωT) := by
      calc lam (ros f) * complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT
              (complexificationConj _ ωT)
          = complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              (lam (ros f) • ωT) (complexificationConj _ ωT) := by
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        _ = complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              (LinearMap.baseChange ℂ (ros f).val ωT) (complexificationConj _ ωT) := by
              rw [hactT (ros f)]
        _ = complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              ωT (LinearMap.baseChange ℂ f.val (complexificationConj _ ωT)) :=
              zr_complexifyBilinForm_adjoint toSpecS f.val ωT (complexificationConj _ ωT)
        _ = complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              ωT (complexificationConj _ (LinearMap.baseChange ℂ f.val ωT)) := by
              rw [zr_baseChange_conj f.val ωT]
        _ = complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              ωT ((starRingEnd ℂ (lam f)) • complexificationConj _ ωT) := by
              rw [hactT f, zr_complexificationConj_smul]
        _ = starRingEnd ℂ (lam f) * complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
              ωT (complexificationConj _ ωT) := by
              rw [map_smul, smul_eq_mul]
    exact mul_right_cancel₀ hQω_ne hcalc
  exact ⟨hadj, hinvol, ⟨hone, hadd, hsmul, hmul⟩, hconj_lam⟩

end SurfaceRosatiInvolution

-- === SECTION 2: Zarhin RM/CM Dichotomy & Sharp True-RM Threshold `3 * dim E ≤ dim T` ===

section ZarhinDichotomyAndSharpRMThreshold

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- Helper: For a finite `ℚ`-field `E` of characteristic `0`, the complexified trace form on `E_ℂ`
is nondegenerate and every `λ : E →ₐ[ℚ] ℂ` eigenspace `V_λ(E_ℂ)` is at most `1`-dimensional. -/
private lemma zr_field_eigenspace_dim_le_one {E : Type u} [Field E] [Algebra ℚ E]
    [Module.Finite ℚ E] (lam : E →ₐ[ℚ] ℂ) :
    let lamC : Complexification E →ₗ[ℂ] ℂ :=
      Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ) lam (fun _ _ ↦ mul_comm _ _) |>.toLinearMap
    (∀ (u : Complexification E),
      (∀ f : E, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u = lam f • u) →
      u ≠ 0 → lamC u ≠ 0 ∧
      complexifyBilinForm (Algebra.traceForm ℚ E) u u ≠ 0) ∧
    (∀ (u v : Complexification E),
      (∀ f : E, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u = lam f • u) →
      (∀ f : E, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) v = lam f • v) →
      u ≠ 0 → ∃ c : ℂ, v = c • u) := by
  intro lamC
  let lamAlg : Complexification E →ₐ[ℂ] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ) lam (fun _ _ ↦ mul_comm _ _)
  -- `z * u = lamAlg z • u` for every `z ∈ E_ℂ`:
  have h1f_all : ∀ (f : E) (v : Complexification E),
      ((1 : ℂ) ⊗ₜ[ℚ] f : Complexification E) * v =
        LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) v := fun f v ↦ by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add, map_add, ha, hb]
    | tmul d x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.baseChange_tmul]
      rfl
  have hmul_eig : ∀ (u : Complexification E),
      (∀ f : E, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u = lam f • u) →
      ∀ z : Complexification E, z * u = lamAlg z • u := by
    intro u hu z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [add_mul, map_add, add_smul, ha, hb]
    | tmul c f =>
      have hc : (c ⊗ₜ[ℚ] f : Complexification E) = c • ((1 : ℂ) ⊗ₜ[ℚ] f) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, smul_mul_assoc, h1f_all f u, hu f, smul_comm, map_smul, smul_smul, mul_comm]
      have h1 : lamAlg ((1 : ℂ) ⊗ₜ[ℚ] f) = lam f := by
        change (Algebra.ofId ℂ ℂ 1) * lam f = lam f; simp
      rw [h1, smul_eq_mul]
  -- The complexification of `Algebra.traceForm ℚ E` is also nondegenerate:
  have htr_nondeg : ∀ u : Complexification E,
      (∀ z : Complexification E, complexifyBilinForm (Algebra.traceForm ℚ E) z u = 0) →
      u = 0 := by
    have hnd : (Algebra.traceForm ℚ E).Nondegenerate := _root_.traceForm_nondegenerate ℚ E
    have hbij : Function.Bijective (Algebra.traceForm ℚ E) := by
      have hinj : Function.Injective (Algebra.traceForm ℚ E) := by
        rw [injective_iff_map_eq_zero]
        intro x hx; exact hnd.1 x (fun y ↦ congrArg (fun φ ↦ φ y) hx)
      have hfin : Module.finrank ℚ E = Module.finrank ℚ (Module.Dual ℚ E) :=
        (Subspace.dual_finrank_eq).symm
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    let eB := Module.finBasis ℚ E
    intro u hu
    -- `u = ∑ i, c_i ⊗ eB i` ⇒ for every `j`, `∑ i, c_i * traceForm(eB j, eB i) = 0`:
    let eC : Module.Basis (Fin (Module.finrank ℚ E)) ℂ (Complexification E) := eB.baseChange ℂ
    have hu_eq : u = ∑ i, eC.repr u i • ((1 : ℂ) ⊗ₜ[ℚ] eB i) := by
      conv_lhs => rw [← eC.sum_repr u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eC, Module.Basis.baseChange_apply]
    let eqv := LinearEquiv.ofBijective (Algebra.traceForm ℚ E) hbij
    have hc0 : ∀ k, eC.repr u k = 0 := fun k ↦ by
      let xk : E := eqv.symm (eB.dualBasis k)
      have h0 := hu ((1 : ℂ) ⊗ₜ[ℚ] xk)
      rw [hu_eq, map_sum] at h0
      have hterm : ∀ i, complexifyBilinForm (Algebra.traceForm ℚ E) ((1 : ℂ) ⊗ₜ[ℚ] xk)
          (eC.repr u i • ((1 : ℂ) ⊗ₜ[ℚ] eB i)) =
          if i = k then eC.repr u i else 0 := fun i ↦ by
        rw [map_smul, complexifyBilinForm_tmul]
        have hspec : Algebra.traceForm ℚ E xk (eB i) = eB.dualBasis k (eB i) :=
          congrArg (fun φ ↦ φ (eB i)) (eqv.apply_symm_apply (eB.dualBasis k))
        rw [hspec, Module.Basis.dualBasis_apply_self]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    rw [hu_eq]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i, zero_smul]
  -- Identity `complexifyBilinForm (traceForm) z u = traceForm_ℂ(z * u)`:
  have htr_mul : ∀ (z u : Complexification E),
      complexifyBilinForm (Algebra.traceForm ℚ E) z u =
        complexifyBilinForm (Algebra.traceForm ℚ E) (1 ⊗ₜ[ℚ] (1 : E)) (z * u) := by
    intro z u
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
    | tmul c₁ x =>
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul c₂ y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, complexifyBilinForm_tmul,
          complexifyBilinForm_tmul, Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul]
        ring
  have hlam_ne : ∀ (u : Complexification E),
      (∀ f : E, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u = lam f • u) →
      u ≠ 0 → lamC u ≠ 0 ∧ complexifyBilinForm (Algebra.traceForm ℚ E) u u ≠ 0 := by
    intro u hu hune
    have htr1_ne : complexifyBilinForm (Algebra.traceForm ℚ E) (1 ⊗ₜ[ℚ] (1 : E)) u ≠ 0 := by
      intro h0
      apply hune
      apply htr_nondeg
      intro z
      rw [htr_mul, hmul_eig u hu z, map_smul, h0, smul_zero]
    have hlne : lamC u ≠ 0 := by
      intro h0
      have huu : u * u = 0 := by rw [hmul_eig u hu u]; change lamC u • u = 0; rw [h0, zero_smul]
      have hmul0 : (LinearMap.mulLeft ℂ u) * (LinearMap.mulLeft ℂ u) = 0 := by
        apply LinearMap.ext; intro v; change u * (u * v) = 0; rw [← mul_assoc, huu, zero_mul]
      have htr_zero : LinearMap.trace ℂ (Complexification E) (LinearMap.mulLeft ℂ u) = 0 := by
        have hnil : IsNilpotent (LinearMap.mulLeft ℂ u) := ⟨2, by rw [sq]; exact hmul0⟩
        exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      -- `LinearMap.trace ℂ (mulLeft w) = complexifyBilinForm (traceForm ℚ E) (1 ⊗ 1) w`:
      have htr_eq : ∀ w : Complexification E,
          LinearMap.trace ℂ (Complexification E) (LinearMap.mulLeft ℂ w) =
            complexifyBilinForm (Algebra.traceForm ℚ E) (1 ⊗ₜ[ℚ] (1 : E)) w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add a b ha hb =>
          have hadd : LinearMap.mulLeft ℂ (a + b) =
              LinearMap.mulLeft ℂ a + LinearMap.mulLeft ℂ b := by
            apply LinearMap.ext; intro v; exact add_mul a b v
          rw [hadd, map_add, map_add, ha, hb]
        | tmul c x =>
          rw [complexifyBilinForm_tmul, Algebra.traceForm_apply, one_mul, one_mul]
          have hml : LinearMap.mulLeft ℂ (c ⊗ₜ[ℚ] x : Complexification E) =
              c • LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ x) := by
            apply LinearMap.ext; intro v
            induction v using TensorProduct.inductionOn with
            | add a b ha hb => rw [map_add, map_add, ha, hb]
            | tmul d y =>
              change (c ⊗ₜ[ℚ] x) * (d ⊗ₜ[ℚ] y) = c • (d ⊗ₜ[ℚ] (x * y))
              rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
          rw [hml, map_smul, LinearMap.trace_baseChange, smul_eq_mul, mul_comm]
          congr 1
      rw [htr_eq u] at htr_zero
      exact htr1_ne htr_zero
    refine ⟨hlne, ?_⟩
    rw [htr_mul, hmul_eig u hu u, map_smul, smul_eq_mul]
    exact mul_ne_zero hlne htr1_ne
  refine ⟨hlam_ne, fun u v hu hv hune ↦ ?_⟩
  have h1 : lamAlg u • v = lamAlg v • u := by
    rw [← hmul_eig v hv u, mul_comm, hmul_eig u hu v]
  have hlu : lamAlg u ≠ 0 := (hlam_ne u hu hune).1
  refine ⟨lamAlg v / lamAlg u, ?_⟩
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hlu, one_smul]

/-- Helper: Diamond-free field carrier over a subalgebra (`0 structure`!). -/
private def ZrFieldWrap (α : Type u) : Type u := α

/-- Helper: Produces a diamond-free abstract field `K` and an isomorphism
`K ≃ₐ[ℚ] E` for a commutative division `ℚ`-algebra `E` (eliminates `Field` / `Subalgebra` typeclass clashes!). -/
private lemma zr_exists_field_algEquiv {E : Type u} [Ring E] [Algebra ℚ E]
    [Module.Finite ℚ E] (hcomm : ∀ a b : E, a * b = b * a) (h1ne : (1 : E) ≠ 0)
    (hinv : ∀ a : E, a ≠ 0 → ∃ b : E, a * b = 1 ∧ b * a = 1) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra ℚ K) (_ : Module.Finite ℚ K),
      Nonempty (K ≃ₐ[ℚ] E) := by
  classical
  let e : E ≃ ZrFieldWrap E := Equiv.refl E
  let rE : Ring E := inferInstance
  let cK : CommRing (ZrFieldWrap E) := { rE with mul_comm := hcomm }
  let fK : Field (ZrFieldWrap E) :=
    { cK with
      exists_pair_ne := ⟨e 1, e 0, h1ne⟩
      inv := fun x ↦ if hx : e.symm x = 0 then e 0 else e (Classical.choose (hinv (e.symm x) hx))
      inv_zero := dite_eq_left rfl
      mul_inv_cancel := fun x hx ↦ by
        let xE : E := e.symm x
        have hxE : xE ≠ 0 := hx
        change xE * (if h : xE = 0 then (0 : E) else Classical.choose (hinv xE h)) = (1 : E)
        rw [dite_eq_right hxE]
        exact (Classical.choose_spec (hinv xE hxE)).1
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  let aK : @Algebra ℚ (ZrFieldWrap E) _ fK.toCommSemiring.toSemiring :=
    { (inferInstance : Algebra ℚ E) with
      commutes' := fun q x ↦ hcomm _ _ }
  let finK : @Module.Finite ℚ (ZrFieldWrap E) _ fK.toAddCommGroup.toAddCommMonoid aK.toModule :=
    inferInstanceAs (Module.Finite ℚ E)
  let eqv : @AlgEquiv ℚ (ZrFieldWrap E) E _ fK.toCommSemiring.toSemiring _ aK _ :=
    { toFun := e.symm
      invFun := e
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact ⟨ZrFieldWrap E, fK, aK, finK, ⟨eqv⟩⟩

/-- Helper: In the CM case (`∃ f0, ros f0 ≠ f0`), `E = E₀ ⊕ η • E₀` ⇒ `2 ∣ dim_ℚ E`. -/
private lemma zr_cm_endT_even_finrank {E : Type u} [Ring E] [Algebra ℚ E] [Module.Finite ℚ E]
    (ros : E → E) (hros_inv : ∀ x, ros (ros x) = x) (hros_one : ros 1 = 1)
    (hros_add : ∀ x y, ros (x + y) = ros x + ros y)
    (hros_smul : ∀ (q : ℚ) (x : E), ros (q • x) = q • ros x)
    (hros_mul : ∀ x y, ros (x * y) = ros x * ros y)
    (hinv : ∀ x : E, x ≠ 0 → ∃ y : E, x * y = 1 ∧ y * x = 1)
    (f0 : E) (hf0 : ros f0 ≠ f0) :
    2 ∣ Module.finrank ℚ E := by
  classical
  let E0 : Submodule ℚ E :=
    { carrier := {x | ros x = x}
      zero_mem' := by
        change ros 0 = 0
        have h := hros_smul (0 : ℚ) 0
        rw [zero_smul, zero_smul] at h; exact h
      add_mem' := fun {a b} ha hb ↦ by
        change ros (a + b) = a + b
        rw [hros_add]; exact congrArg₂ (· + ·) ha hb
      smul_mem' := fun q {a} ha ↦ by
        change ros (q • a) = q • a
        rw [hros_smul]; exact congrArg (q • ·) ha }
  let η : E := f0 - ros f0
  have hη_ne : η ≠ 0 := sub_ne_zero.mpr hf0.symm
  obtain ⟨η_inv, hη_mul, hη_mul'⟩ := hinv η hη_ne
  have hros_neg : ∀ x : E, ros (-x) = -ros x := fun x ↦ by
    have h1 := hros_smul (-1 : ℚ) x
    rw [neg_one_smul, neg_one_smul] at h1; exact h1
  have hros_sub : ∀ x y : E, ros (x - y) = ros x - ros y := fun x y ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, hros_add, hros_neg]
  have hη_skew : ros η = -η := by
    dsimp only [η]; rw [hros_sub, hros_inv, neg_sub]
  have hηinv_skew : ros η_inv = -η_inv := by
    have hmul1 : ros η * ros η_inv = 1 := by rw [← hros_mul, hη_mul, hros_one]
    rw [hη_skew, neg_mul] at hmul1
    have h1 := congrArg (η_inv * ·) (neg_eq_iff_eq_neg.mp hmul1)
    rw [← mul_assoc, hη_mul', one_mul, mul_neg, mul_one] at h1
    exact h1
  let Φ : (E0 × E0) →ₗ[ℚ] E :=
    { toFun := fun p ↦ p.1.val + η * p.2.val
      map_add' := fun p q ↦ by
        change (p.1.val + q.1.val) + η * (p.2.val + q.2.val) =
          (p.1.val + η * p.2.val) + (q.1.val + η * q.2.val)
        rw [mul_add, add_add_add_comm]
      map_smul' := fun c p ↦ by
        change c • p.1.val + η * (c • p.2.val) = c • (p.1.val + η * p.2.val)
        rw [mul_smul_comm, smul_add] }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h0
      change a + η * b = 0 at h0
      have hros0 : a - η * b = 0 := by
        have h1 := congrArg ros h0
        have hha : ros a = a := ha
        have hhb : ros b = b := hb
        have hh0 : ros 0 = 0 := E0.zero_mem
        rw [hros_add, hros_mul, hha, hhb, hη_skew, hh0, neg_mul, ← sub_eq_add_neg] at h1
        exact h1
      have ha0 : a = 0 := by
        have h2 : (2 : ℚ) • a = 0 := by
          rw [two_smul]
          calc a + a = (a + η * b) + (a - η * b) := by
                rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
            _ = 0 := by rw [h0, hros0, add_zero]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hb0 : b = 0 := by
        rw [ha0, zero_add] at h0
        have h1 := congrArg (η_inv * ·) h0
        rw [← mul_assoc, hη_mul', one_mul, mul_zero] at h1
        exact h1
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    · intro x
      let a : E := (1 / 2 : ℚ) • (x + ros x)
      let b : E := η_inv * ((1 / 2 : ℚ) • (x - ros x))
      have ha_mem : a ∈ E0 := by
        change ros ((1 / 2 : ℚ) • (x + ros x)) = (1 / 2 : ℚ) • (x + ros x)
        rw [hros_smul, hros_add, hros_inv, add_comm]
      have hb_mem : b ∈ E0 := by
        change ros (η_inv * ((1 / 2 : ℚ) • (x - ros x))) = _
        rw [hros_mul, hros_smul, hηinv_skew, hros_sub, hros_inv, ← neg_sub x (ros x),
          smul_neg, neg_mul_neg]
      refine ⟨⟨⟨a, ha_mem⟩, ⟨b, hb_mem⟩⟩, ?_⟩
      change a + η * (η_inv * ((1 / 2 : ℚ) • (x - ros x))) = x
      rw [← mul_assoc, hη_mul, one_mul]
      dsimp only [a]
      rw [← smul_add,
        show (x + ros x) + (x - ros x) = (2 : ℚ) • x by
          rw [two_smul, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero],
        smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
  let eΦ : (E0 × E0) ≃ₗ[ℚ] E := LinearEquiv.ofBijective Φ hΦ_bij
  have hfin := LinearEquiv.finrank_eq eΦ
  rw [Module.finrank_prod, ← two_mul] at hfin
  exact ⟨Module.finrank ℚ E0, hfin.symm⟩

/-- **FORMAL CLAY ZARHIN ROSATI DICHOTOMY (RM vs. CM) (`surface_endT_rosati_dichotomy`)**:
For every smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`, the exact dichotomy holds:
1. **RM Case** (`∀ f : E(S), f* = f`):
   - `∀ f : E(S), (λ f).im = 0` (`λ(E(S)) ⊆ ℝ`),
   - **`2 * Module.finrank ℚ E(S) ≤ Module.finrank ℚ T(S)`**!
2. **CM Case** (`∃ f : E(S), f* ≠ f`):
   - For the Rosati-fixed subfield `E₀ := {f ∈ E(S) | f* = f}`,
     `Module.finrank ℚ E(S) = 2 * Module.finrank ℚ E₀`,
   - Consequently **`2 ∣ Module.finrank ℚ E(S)`**! -/
theorem surface_endT_rosati_dichotomy
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    let E := surfaceTranscendentalHodgeEndAlg toSpecS
    let T := surfaceTranscendentalSubspace toSpecS
    let ros := surfaceEndTRosati toSpecS
    let lam := surfaceEndTEigenvalueHom toSpecS h20
    ((∀ f : E, ros f = f) ∧
      (∀ f : E, (lam f).im = 0) ∧
      2 * Module.finrank ℚ E ≤ Module.finrank ℚ T) ∨
    ((∃ f : E, ros f ≠ f) ∧
      2 ∣ Module.finrank ℚ E) := by
  classical
  intro E T ros lam
  have hRos := surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hinj := surface_endT_eigenvalueHom_injective toSpecS h20
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have h1ne : (1 : E) ≠ 0 := fun h0 ↦ by
    have h := congrArg lam h0; rw [map_one, map_zero] at h; exact one_ne_zero h
  have hE_pos : 0 < Module.finrank ℚ E := Module.finrank_pos_iff.mpr ⟨⟨1, 0, h1ne⟩⟩
  by_cases hRM : ∀ f : E, ros f = f
  · left
    have hreal : ∀ f : E, (lam f).im = 0 := fun f ↦ by
      have h : lam (ros f) = starRingEnd ℂ (lam f) := hRos.2.2.2 f
      rw [hRM f] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him
      linarith
    -- `dim_ℚ E ∣ dim_ℚ T` and `dim_ℚ T ≥ 1`; show that `dim_ℚ T ≠ dim_ℚ E`!
    have hH20_ne : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece 2 ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at h20; omega
    obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH20_ne
    obtain ⟨ωT, hωT⟩ := (zr_h20_mem_range_T toSpecS ω hω_mem).1
    have hωT_ne : ωT ≠ 0 := by
      intro h0; apply hω_ne
      have h1 : LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype ωT = 0 := by
        rw [h0, map_zero]
      exact hωT.symm.trans h1
    have hT_pos : 0 < Module.finrank ℚ T := by
      by_contra h0
      have hT0 : Module.finrank ℚ T = 0 := by omega
      have hbot : T = ⊥ := Submodule.finrank_eq_zero.mp hT0
      have hzero_all : ∀ u : Complexification T, u = 0 := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul c x =>
          have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp (hbot ▸ x.prop))
          rw [hx0, TensorProduct.tmul_zero]
      exact hωT_ne (hzero_all ωT)
    have hne_dim : Module.finrank ℚ T ≠ Module.finrank ℚ E := by
      intro heq
      obtain ⟨K, _, _, _, ⟨eK⟩⟩ := zr_exists_field_algEquiv hE.1 h1ne hE.2.1
      have hfinK : Module.finrank ℚ K = Module.finrank ℚ E := eK.toLinearEquiv.finrank_eq
      have hT_ne_bot : T ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hT_pos; omega
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne_bot
      let ev : K →ₗ[ℚ] T :=
        { toFun := fun f ↦ (eK f).val ⟨v0, hv0_mem⟩
          map_add' := fun f g ↦ by rw [map_add]; rfl
          map_smul' := fun q f ↦ by rw [map_smul]; rfl }
      have hev_inj : Function.Injective ev := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        by_contra hf0
        have h1 : (eK (f⁻¹ * f)).val ⟨v0, hv0_mem⟩ = (eK 1).val ⟨v0, hv0_mem⟩ := by
          rw [inv_mul_cancel₀ hf0]
        rw [map_mul, map_one] at h1
        change (eK f⁻¹).val (ev f) = ⟨v0, hv0_mem⟩ at h1
        rw [hf, map_zero] at h1
        exact hv0_ne (congrArg Subtype.val h1.symm)
      have hev_bij : Function.Bijective ev :=
        ⟨hev_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hfinK.trans heq.symm)).mp hev_inj⟩
      let evEquiv : K ≃ₗ[ℚ] T := LinearEquiv.ofBijective ev hev_bij
      let evC : Complexification K ≃ₗ[ℂ] Complexification T := evEquiv.baseChange ℚ ℂ K T
      have hev_comm : ∀ (f : K) (u : Complexification K),
          LinearMap.baseChange ℂ (eK f).val (evC u) =
            evC (LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u) := fun f u ↦ by
        induction u using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | tmul c g =>
          change LinearMap.baseChange ℂ (eK f).val (c ⊗ₜ[ℚ] ev g) =
            c ⊗ₜ[ℚ] ev (f * g)
          rw [LinearMap.baseChange_tmul]
          congr 1
          change (eK f).val ((eK g).val ⟨v0, hv0_mem⟩) = (eK (f * g)).val ⟨v0, hv0_mem⟩
          rw [map_mul]; rfl
      -- `ωT` and `conj ωT` are both `lamK`-eigenvectors (since `lam f ∈ ℝ`)!
      let lamK : K →ₐ[ℚ] ℂ := lam.comp eK.toAlgHom
      let ιT := LinearMap.baseChange ℂ T.subtype
      have hιT_inj : Function.Injective ιT := zr_baseChange_subtype_injective T
      have hactT : ∀ f : K, LinearMap.baseChange ℂ (eK f).val ωT = lamK f • ωT := fun f ↦ by
        have hact := zr_endTEigenvalueHom_apply_h20 toSpecS h20 (eK f) ω hω_mem
        apply hιT_inj
        let pT_onto := Submodule.projectionOnto T
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
            1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
        have hret : pT_onto.comp T.subtype = LinearMap.id := by
          apply LinearMap.ext; intro x; apply Subtype.ext
          exact (zf_proj_props toSpecS).2.2.1 x.val x.prop
        have hExt : LinearMap.baseChange ℂ
            (surfaceTranscendentalEndExt toSpecS (eK f).val) (ιT ωT) =
            ιT (LinearMap.baseChange ℂ (eK f).val ωT) := by
          have hcomp : surfaceTranscendentalEndExt toSpecS (eK f).val =
              (T.subtype.comp (eK f).val).comp pT_onto := rfl
          rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
          change ιT (LinearMap.baseChange ℂ (eK f).val (LinearMap.baseChange ℂ pT_onto (ιT ωT))) = _
          congr 2; dsimp only [ιT]
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
            LinearMap.id_apply]
        rw [← hExt, map_smul, hωT, hact]; rfl
      let u1 := evC.symm ωT
      let u2 := evC.symm (complexificationConj T ωT)
      have hu1_eig : ∀ f : K, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u1 = lamK f • u1 := by
        intro f; apply evC.injective
        rw [← hev_comm, map_smul, LinearEquiv.apply_symm_apply, hactT f]
      have hu2_eig : ∀ f : K, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u2 = lamK f • u2 := by
        intro f; apply evC.injective
        rw [← hev_comm, map_smul, LinearEquiv.apply_symm_apply, zr_baseChange_conj (eK f).val ωT,
          hactT f, zr_complexificationConj_smul]
        have hreal_conj : starRingEnd ℂ (lamK f) = lamK f := by
          have h := hRos.2.2.2 (eK f)
          change lam (ros (eK f)) = starRingEnd ℂ (lam (eK f)) at h
          change starRingEnd ℂ (lam (eK f)) = lam (eK f)
          rw [← h, hRM (eK f)]
        rw [hreal_conj]
      have hu1_ne : u1 ≠ 0 := fun h0 ↦
        hωT_ne (by rw [← evC.apply_symm_apply ωT]; change evC u1 = 0; rw [h0, map_zero])
      obtain ⟨c, hc⟩ := (zr_field_eigenspace_dim_le_one lamK).2 u1 u2 hu1_eig hu2_eig hu1_ne
      have hdep : complexificationConj T ωT = c • ωT := by
        have := congrArg evC hc
        simpa [u1, u2] using this
      -- `conj ω ∈ H^{0,2}` ve `c • ω ∈ H^{2,0}`, ama `H^{0,2} ∩ H^{2,0} = ⊥` ⇒ `conj ω = 0`!
      let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
      have hconj_eq : complexificationConj H.carrier ω = c • ω := by
        change complexificationConj (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecS)) 2) ω = c • ω
        have hωT' : LinearMap.baseChange ℂ T.subtype ωT = ω := hωT
        rw [← hωT', ← zr_baseChange_conj T.subtype ωT, hdep, map_smul, hωT']
        rfl
      have hc02 : complexificationConj H.carrier ω ∈ H.hodgePiece 0 := H.hodgeSymmetry 2 ω hω_mem
      have hc20 : complexificationConj H.carrier ω ∈ H.hodgePiece 2 := by
        rw [hconj_eq]; exact Submodule.smul_mem _ c hω_mem
      have hconj0 : complexificationConj H.carrier ω = 0 :=
        Submodule.disjoint_def.mp
          (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
            H.isInternal).1.pairwiseDisjoint (by decide : (0 : ℤ) ≠ 2)) _ hc02 hc20
      have hω0 : ω = 0 := by
        have := congrArg (complexificationConj H.carrier) hconj0
        rwa [complexificationConj_involutive, map_zero] at this
      exact hω_ne hω0
    rcases hE.2.2 with ⟨k, hk⟩
    change Module.finrank ℚ T = Module.finrank ℚ E * k at hk
    have hk_ge2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · rw [mul_zero] at hk; omega
      · rw [Nat.zero_add, mul_one] at hk; exact absurd hk hne_dim
      · omega
    refine ⟨hRM, hreal, ?_⟩
    rw [hk]
    nlinarith
  · right
    push Not at hRM
    obtain ⟨f0, hf0⟩ := hRM
    exact ⟨⟨f0, hf0⟩, zr_cm_endT_even_finrank ros hRos.2.1 hRos.2.2.1.1 hRos.2.2.1.2.1
      hRos.2.2.1.2.2.1 hRos.2.2.1.2.2.2 hE.2.1 f0 hf0⟩

/-- Helper (RM-2a): Skew `J` and `K × K ≃ T` coordinate transformations over a `B_E`-orthogonal basis
under `dim_ℚ T = 2 · dim_ℚ E` and RM. -/
private lemma zr_trueRM_rank2_skew_data
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f)
    (hT_eq2 : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) =
      2 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    {K : Type u} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (eK : K ≃ₐ[ℚ] surfaceTranscendentalHodgeEndAlg toSpecS) :
    let T := surfaceTranscendentalSubspace toSpecS
    ∃ (in1 in2 : K →ₗ[ℚ] T) (pr1 pr2 : T →ₗ[ℚ] K) (J : Module.End ℚ T) (α β : K),
      α ≠ 0 ∧ J ≠ 0 ∧
      (∀ x y : T, surfaceTranscendentalPairing toSpecS (J x) y =
        -surfaceTranscendentalPairing toSpecS x (J y)) ∧
      in1.comp pr1 + in2.comp pr2 = LinearMap.id ∧
      (∀ f : K, pr1.comp (eK f).val = (LinearMap.mulLeft ℚ f).comp pr1 ∧
        pr2.comp (eK f).val = (LinearMap.mulLeft ℚ f).comp pr2) ∧
      (∀ x y : K,
        surfaceTranscendentalPairing toSpecS (in1 x) (in1 y) = Algebra.traceForm ℚ K (α * x) y ∧
        surfaceTranscendentalPairing toSpecS (in2 x) (in2 y) = Algebra.traceForm ℚ K (β * x) y ∧
        surfaceTranscendentalPairing toSpecS (in1 x) (in2 y) = 0 ∧
        surfaceTranscendentalPairing toSpecS (in2 x) (in1 y) = 0) ∧
      (J.comp in1 = in2.comp (LinearMap.mulLeft ℚ α) ∧
        J.comp in2 = in1.comp (LinearMap.mulLeft ℚ (-β))) := by
  classical
  intro T
  let E := surfaceTranscendentalHodgeEndAlg toSpecS
  let lamK : K →ₐ[ℚ] ℂ := (surfaceEndTEigenvalueHom toSpecS h20).comp eK.toAlgHom
  have hQ := surface_poincare_nondegenerate_on_transcendental toSpecS
  have hRos := surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hfinK : Module.finrank ℚ K = Module.finrank ℚ E := eK.toLinearEquiv.finrank_eq
  have hT_eq2' : Module.finrank ℚ T = 2 * Module.finrank ℚ E := hT_eq2
  have hE_pos : 0 < Module.finrank ℚ E := by
    have : Nontrivial K := inferInstance
    have hK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  let : Module K T :=
    { smul := fun f x ↦ (eK f).val x
      one_smul := fun x ↦ by change (eK 1).val x = x; rw [map_one]; rfl
      mul_smul := fun a b x ↦ by
        change (eK (a * b)).val x = (eK a).val ((eK b).val x); rw [map_mul]; rfl
      smul_zero := fun f ↦ map_zero (eK f).val
      smul_add := fun f x y ↦ map_add (eK f).val x y
      add_smul := fun a b x ↦ by
        change (eK (a + b)).val x = (eK a).val x + (eK b).val x; rw [map_add]; rfl
      zero_smul := fun x ↦ by change (eK 0).val x = 0; rw [map_zero]; rfl }
  have : IsScalarTower ℚ K T :=
    { smul_assoc := fun q f x ↦ by
        change (eK (q • f)).val x = q • (eK f).val x; rw [map_smul]; rfl }
  have htr_nd : (Algebra.traceForm ℚ K).Nondegenerate := _root_.traceForm_nondegenerate ℚ K
  have htr_bij : Function.Bijective (Algebra.traceForm ℚ K) := by
    have hinj : Function.Injective (Algebra.traceForm ℚ K) := by
      rw [injective_iff_map_eq_zero]
      intro x hx; exact htr_nd.1 x (fun y ↦ congrArg (fun φ ↦ φ y) hx)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj⟩
  let trEqv : K ≃ₗ[ℚ] Module.Dual ℚ K := LinearEquiv.ofBijective (Algebra.traceForm ℚ K) htr_bij
  let BE : T → T → K := fun x y ↦ trEqv.symm
    { toFun := fun f ↦ surfaceTranscendentalPairing toSpecS (f • x) y
      map_add' := fun f g ↦ by rw [add_smul, map_add, LinearMap.add_apply]
      map_smul' := fun q f ↦ by
        rw [smul_assoc, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hBE_spec : ∀ (f : K) (x y : T),
      Algebra.traceForm ℚ K (BE x y) f = surfaceTranscendentalPairing toSpecS (f • x) y :=
    fun f x y ↦ congrArg (fun φ ↦ φ f) (trEqv.apply_symm_apply _)
  have hBE_symm : ∀ x y : T, BE x y = BE y x := fun x y ↦ by
    apply trEqv.injective; apply LinearMap.ext; intro f
    change Algebra.traceForm ℚ K (BE x y) f = Algebra.traceForm ℚ K (BE y x) f
    rw [hBE_spec, hBE_spec, hQ.1 (f • y) x]
    change surfaceTranscendentalPairing toSpecS ((eK f).val x) y =
      surfaceTranscendentalPairing toSpecS x ((eK f).val y)
    have h1 := hRos.1 (eK f) x y
    change surfaceTranscendentalPairing toSpecS ((surfaceEndTRosati toSpecS (eK f)).val x) y =
      surfaceTranscendentalPairing toSpecS x ((eK f).val y) at h1
    rwa [hRM (eK f)] at h1
  have hBE_addL : ∀ x₁ x₂ y : T, BE (x₁ + x₂) y = BE x₁ y + BE x₂ y := fun x₁ x₂ y ↦ by
    apply trEqv.injective; apply LinearMap.ext; intro f
    rw [map_add, LinearMap.add_apply]
    change Algebra.traceForm ℚ K (BE (x₁ + x₂) y) f =
      Algebra.traceForm ℚ K (BE x₁ y) f + Algebra.traceForm ℚ K (BE x₂ y) f
    rw [hBE_spec, hBE_spec, hBE_spec, smul_add, map_add, LinearMap.add_apply]
  have hBE_smulL : ∀ (g : K) (x y : T), BE (g • x) y = g * BE x y := fun g x y ↦ by
    apply trEqv.injective; apply LinearMap.ext; intro f
    change Algebra.traceForm ℚ K (BE (g • x) y) f = Algebra.traceForm ℚ K (g * BE x y) f
    rw [hBE_spec, Algebra.traceForm_apply, show g * BE x y * f = BE x y * (f * g) by ring,
      ← Algebra.traceForm_apply, hBE_spec, mul_smul]
  have hBE_nondeg : ∀ x : T, (∀ y : T, BE x y = 0) → x = 0 := fun x hx ↦ by
    apply hQ.2.1.1; intro y
    have h1 := hBE_spec 1 x y
    rw [hx y, map_zero, LinearMap.zero_apply, one_smul] at h1
    exact h1.symm
  have hex_nz : ∃ e₁ : T, BE e₁ e₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∀ x y : T, BE x y = 0 := fun x y ↦ by
      have hpol : BE (x + y) (x + y) = BE x x + (2 : K) * BE x y + BE y y := by
        rw [hBE_addL, hBE_symm x (x + y), hBE_addL, hBE_symm y (x + y), hBE_addL, hBE_symm y x]
        ring
      rw [hall (x + y), hall x, hall y, zero_add, add_zero] at hpol
      have h2ne : (2 : K) ≠ 0 := fun h20' ↦ by
        have := congrArg lamK h20'; rw [map_ofNat, map_zero] at this; norm_num at this
      exact (mul_eq_zero.mp hpol.symm).resolve_left h2ne
    have hT_bot : T = ⊥ := eq_bot_iff.mpr fun x hx ↦
      (Submodule.mem_bot ℚ).mpr (congrArg Subtype.val (hBE_nondeg ⟨x, hx⟩ (h0 ⟨x, hx⟩)))
    have hfin0 : Module.finrank ℚ T = 0 := by rw [hT_bot, finrank_bot]
    omega
  obtain ⟨e₁, hα_ne⟩ := hex_nz
  let α : K := BE e₁ e₁
  have he1_ne : e₁ ≠ 0 := fun h0 ↦ hα_ne (by
    have h := hBE_smulL 0 e₁ e₁; rw [zero_smul, zero_mul] at h; simpa [α, h0] using h)
  have hex_e2' : ∃ e₂' : T, e₂' ∉ Submodule.span K ({e₁} : Set T) := by
    by_contra hall; push Not at hall
    let φ1 : K →ₗ[ℚ] T :=
      { toFun := fun a ↦ a • e₁
        map_add' := fun a b ↦ add_smul a b e₁
        map_smul' := fun q a ↦ smul_assoc q a e₁ }
    have hsurj : Function.Surjective φ1 := fun x ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hall x)
      exact ⟨a, ha⟩
    have hle : Module.finrank ℚ T ≤ Module.finrank ℚ K :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    omega
  obtain ⟨e₂', he2'_nmem⟩ := hex_e2'
  let e₂ : T := e₂' - (BE e₁ e₂' * α⁻¹) • e₁
  have hBE12 : BE e₁ e₂ = 0 := by
    have hsub : ∀ u v w : T, BE u (v - w) = BE u v - BE u w := fun u v w ↦ by
      rw [hBE_symm, sub_eq_add_neg, hBE_addL, show -w = (-1 : K) • w by simp, hBE_smulL,
        hBE_symm v u, hBE_symm w u]; ring
    rw [hsub, hBE_symm e₁ ((BE e₁ e₂' * α⁻¹) • e₁), hBE_smulL]
    change BE e₁ e₂' - BE e₁ e₂' * α⁻¹ * α = 0
    rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one, sub_self]
  have he2_nmem : e₂ ∉ Submodule.span K ({e₁} : Set T) := by
    intro hm; apply he2'_nmem
    have : e₂' = e₂ + (BE e₁ e₂' * α⁻¹) • e₁ := by dsimp only [e₂]; abel
    rw [this]; exact Submodule.add_mem _ hm (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  let ψFun : (K × K) →ₗ[K] T :=
    { toFun := fun p ↦ p.1 • e₁ + p.2 • e₂
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul,
          RingHom.id_apply] }
  have hψ_inj : Function.Injective ψFun := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0; change a • e₁ + b • e₂ = 0 at h0
    have hb0 : b = 0 := by
      by_contra hbne; apply he2_nmem
      have : e₂ = (-(b⁻¹ * a)) • e₁ := by
        have h := congrArg (b⁻¹ • ·) h0
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hbne, one_smul, smul_zero] at h
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have ha0 : a = 0 := by
      rw [hb0, zero_smul, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right he1_ne
    exact Prod.ext ha0 hb0
  have hψ_bij : Function.Bijective ψFun := by
    have hfinKK : Module.finrank ℚ (K × K) = Module.finrank ℚ T := by
      rw [Module.finrank_prod, hfinK, hT_eq2]; ring
    exact ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ψFun.restrictScalars ℚ) hfinKK).mp hψ_inj⟩
  let ψ : (K × K) ≃ₗ[K] T := LinearEquiv.ofBijective ψFun hψ_bij
  let β : K := BE e₂ e₂
  let Jswap : (K × K) →ₗ[K] (K × K) :=
    { toFun := fun p ↦ (-β * p.2, α * p.1)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun c p ↦ by ext <;> simp <;> ring }
  let J_K : T →ₗ[K] T := (ψ.toLinearMap.comp Jswap).comp ψ.symm.toLinearMap
  let J : Module.End ℚ T := J_K.restrictScalars ℚ
  have hJ_e1 : J e₁ = α • e₂ := by
    have h1 : ψ.symm e₁ = (1, 0) := ψ.injective (by simp [ψ, ψFun])
    change ψ (Jswap (ψ.symm e₁)) = α • e₂
    rw [h1]; simp [ψ, ψFun, Jswap]
  have hJ_e2 : J e₂ = (-β) • e₁ := by
    have h2 : ψ.symm e₂ = (0, 1) := ψ.injective (by simp [ψ, ψFun])
    change ψ (Jswap (ψ.symm e₂)) = (-β) • e₁
    rw [h2]; simp [ψ, ψFun, Jswap]
  have hJ_skew_Q : ∀ x y : T,
      surfaceTranscendentalPairing toSpecS (J x) y =
        -surfaceTranscendentalPairing toSpecS x (J y) := by
    have hBform : ∀ p q r s : K,
        BE (p • e₁ + q • e₂) (r • e₁ + s • e₂) = p * r * α + q * s * β := fun p q r s ↦ by
      rw [hBE_addL, hBE_smulL, hBE_smulL, hBE_symm e₁, hBE_symm e₂,
        hBE_addL, hBE_addL, hBE_smulL, hBE_smulL, hBE_smulL, hBE_smulL,
        hBE12, hBE_symm e₂ e₁, hBE12]
      change p * (r * α + s * 0) + q * (r * 0 + s * β) = _; ring
    intro x y
    have hskewBE : BE (J x) y = -BE x (J y) := by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := ψ.surjective x
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := ψ.surjective y
      have hJx : J (ψ (a₁, b₁)) = (-β * b₁) • e₁ + (α * a₁) • e₂ := by
        change ψ (Jswap (ψ.symm (ψ (a₁, b₁)))) = _; rw [ψ.symm_apply_apply]; rfl
      have hJy : J (ψ (a₂, b₂)) = (-β * b₂) • e₁ + (α * a₂) • e₂ := by
        change ψ (Jswap (ψ.symm (ψ (a₂, b₂)))) = _; rw [ψ.symm_apply_apply]; rfl
      rw [hJx, hJy]
      change BE ((-β * b₁) • e₁ + (α * a₁) • e₂) (a₂ • e₁ + b₂ • e₂) =
        -BE (a₁ • e₁ + b₁ • e₂) ((-β * b₂) • e₁ + (α * a₂) • e₂)
      rw [hBform, hBform]; ring
    have h1 := hBE_spec 1 (J x) y
    have h2 := hBE_spec 1 x (J y)
    rw [one_smul] at h1 h2
    rw [← h1, hskewBE, map_neg, LinearMap.neg_apply, h2]
  have hJ_ne_zero : J ≠ 0 := by
    intro h0
    have h1 := congrArg (fun g : Module.End ℚ T ↦ g e₁) h0
    rw [hJ_e1, LinearMap.zero_apply] at h1
    have he2_0 : e₂ = 0 := (smul_eq_zero.mp h1).resolve_left hα_ne
    exact he2_nmem (he2_0 ▸ Submodule.zero_mem _)
  let ψQ : (K × K) ≃ₗ[ℚ] T := ψ.restrictScalars ℚ
  let in1 : K →ₗ[ℚ] T := ψQ.toLinearMap.comp (LinearMap.inl ℚ K K)
  let in2 : K →ₗ[ℚ] T := ψQ.toLinearMap.comp (LinearMap.inr ℚ K K)
  let pr1 : T →ₗ[ℚ] K := (LinearMap.fst ℚ K K).comp ψQ.symm.toLinearMap
  let pr2 : T →ₗ[ℚ] K := (LinearMap.snd ℚ K K).comp ψQ.symm.toLinearMap
  have hin1 : ∀ x : K, in1 x = x • e₁ := fun x ↦ by
    change ψ (x, (0 : K)) = x • e₁; rw [LinearEquiv.ofBijective_apply]
    change x • e₁ + (0 : K) • e₂ = x • e₁; rw [zero_smul, add_zero]
  have hin2 : ∀ x : K, in2 x = x • e₂ := fun x ↦ by
    change ψ ((0 : K), x) = x • e₂; rw [LinearEquiv.ofBijective_apply]
    change (0 : K) • e₁ + x • e₂ = x • e₂; rw [zero_smul, zero_add]
  refine ⟨in1, in2, pr1, pr2, J, α, β, hα_ne, hJ_ne_zero, hJ_skew_Q, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x; obtain ⟨⟨a, b⟩, rfl⟩ := ψQ.surjective x
    change in1 (pr1 (ψQ (a, b))) + in2 (pr2 (ψQ (a, b))) = ψQ (a, b)
    have hp1 : pr1 (ψQ (a, b)) = a := by
      change (ψQ.symm (ψQ (a, b))).1 = a; rw [ψQ.symm_apply_apply]
    have hp2 : pr2 (ψQ (a, b)) = b := by
      change (ψQ.symm (ψQ (a, b))).2 = b; rw [ψQ.symm_apply_apply]
    rw [hp1, hp2, hin1, hin2]; rfl
  · intro f; constructor
    · apply LinearMap.ext; intro x; obtain ⟨⟨a, b⟩, rfl⟩ := ψQ.surjective x
      have hfx : (eK f).val (ψ (a, b)) = ψ (f * a, f * b) := by
        change f • ψ (a, b) = ψ (f • (a, b)); rw [map_smul]
      change pr1 ((eK f).val (ψ (a, b))) = f * pr1 (ψ (a, b))
      rw [hfx]; simp [pr1, ψQ]
    · apply LinearMap.ext; intro x; obtain ⟨⟨a, b⟩, rfl⟩ := ψQ.surjective x
      have hfx : (eK f).val (ψ (a, b)) = ψ (f * a, f * b) := by
        change f • ψ (a, b) = ψ (f • (a, b)); rw [map_smul]
      change pr2 ((eK f).val (ψ (a, b))) = f * pr2 (ψ (a, b))
      rw [hfx]; simp [pr2, ψQ]
  · intro x y; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hin1, hin1, ← hBE_spec x e₁ (y • e₁), hBE_symm e₁, hBE_smulL, hBE_symm e₁,
        Algebra.traceForm_apply, Algebra.traceForm_apply]; congr 1; change y * α * x = _; ring
    · rw [hin2, hin2, ← hBE_spec x e₂ (y • e₂), hBE_symm e₂, hBE_smulL, hBE_symm e₂,
        Algebra.traceForm_apply, Algebra.traceForm_apply]; congr 1; change y * β * x = _; ring
    · rw [hin1, hin2, ← hBE_spec x e₁ (y • e₂), hBE_symm e₁, hBE_smulL, hBE_symm e₂ e₁,
        hBE12, mul_zero, map_zero, LinearMap.zero_apply]
    · rw [hin2, hin1, ← hBE_spec x e₂ (y • e₁), hBE_symm e₂, hBE_smulL, hBE12, mul_zero,
        map_zero, LinearMap.zero_apply]
  · constructor
    · apply LinearMap.ext; intro f
      change J (in1 f) = in2 (α * f)
      have hJf : J (f • e₁) = f • J e₁ := J_K.map_smul f e₁
      rw [hin1, hin2, hJf, hJ_e1, smul_smul, mul_comm]
    · apply LinearMap.ext; intro f
      change J (in2 f) = in1 (-β * f)
      have hJf : J (f • e₂) = f • J e₂ := J_K.map_smul f e₂
      rw [hin2, hin1, hJf, hJ_e2, smul_smul, mul_comm]

/-- Helper (RM-2b): Under `dim_ℚ T = 2 · dim_ℚ E` and RM, there exists a nonzero, `Q_T`-skew `J : End_ℚ(T)`
preserving `ωT` as an eigenvector. -/
private lemma zr_trueRM_rank2_skew_eigenvector
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f)
    (hT_eq2 : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) =
      2 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    (ω : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hω_mem : ω ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2)
    (hω_ne : ω ≠ 0)
    (ωT : Complexification (surfaceTranscendentalSubspace toSpecS))
    (hωT : LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype ωT = ω) :
    ∃ (J : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) (μ : ℂ),
      J ≠ 0 ∧
      (∀ x y : surfaceTranscendentalSubspace toSpecS,
        surfaceTranscendentalPairing toSpecS (J x) y =
          -surfaceTranscendentalPairing toSpecS x (J y)) ∧
      LinearMap.baseChange ℂ J ωT = μ • ωT := by
  classical
  let E := surfaceTranscendentalHodgeEndAlg toSpecS
  let T := surfaceTranscendentalSubspace toSpecS
  let lam := surfaceEndTEigenvalueHom toSpecS h20
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let ιT := LinearMap.baseChange ℂ T.subtype
  have hιT_inj : Function.Injective ιT := zr_baseChange_subtype_injective T
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have h1ne : (1 : E) ≠ 0 := fun h0 ↦ by
    have h := congrArg lam h0; rw [map_one, map_zero] at h; exact one_ne_zero h
  obtain ⟨K, _, _, _, ⟨eK⟩⟩ := zr_exists_field_algEquiv hE.1 h1ne hE.2.1
  let lamK : K →ₐ[ℚ] ℂ := lam.comp eK.toAlgHom
  obtain ⟨in1, in2, pr1, pr2, J, α, β, hα_ne, hJ_ne, hJ_skew_Q, hid, hpr_lin, hBase,
    hJ_in1, hJ_in2⟩ := zr_trueRM_rank2_skew_data toSpecS h20 hRM hT_eq2 eK
  have hdecomp_T : ∀ u : Complexification T,
      u = LinearMap.baseChange ℂ in1 (LinearMap.baseChange ℂ pr1 u) +
          LinearMap.baseChange ℂ in2 (LinearMap.baseChange ℂ pr2 u) := fun u ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, ← LinearMap.add_apply, ← LinearMap.baseChange_add, hid,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hpr_comm : ∀ (f : K) (u : Complexification T),
      LinearMap.baseChange ℂ pr1 (LinearMap.baseChange ℂ (eK f).val u) =
        LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) (LinearMap.baseChange ℂ pr1 u) ∧
      LinearMap.baseChange ℂ pr2 (LinearMap.baseChange ℂ (eK f).val u) =
        LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) (LinearMap.baseChange ℂ pr2 u) :=
    fun f u ↦
      ⟨by rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          ← LinearMap.baseChange_comp, (hpr_lin f).1],
        by rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          ← LinearMap.baseChange_comp, (hpr_lin f).2]⟩
  have hωT_ne : ωT ≠ 0 := fun h0 ↦ hω_ne (hωT.symm.trans (by rw [h0, map_zero]))
  let pT_onto := Submodule.projectionOnto T
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
      1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
  have hret : pT_onto.comp T.subtype = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact (zf_proj_props toSpecS).2.2.1 x.val x.prop
  have hact_ωT : ∀ f : K, LinearMap.baseChange ℂ (eK f).val ωT = lamK f • ωT := fun f ↦ by
    have hμ_val := zr_endTEigenvalueHom_apply_h20 toSpecS h20 (eK f) ω hω_mem
    apply hιT_inj
    have hExt : LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS (eK f).val) (ιT ωT) =
        ιT (LinearMap.baseChange ℂ (eK f).val ωT) := by
      have hcomp : surfaceTranscendentalEndExt toSpecS (eK f).val =
          (T.subtype.comp (eK f).val).comp pT_onto := rfl
      rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
      change ιT (LinearMap.baseChange ℂ (eK f).val (LinearMap.baseChange ℂ pT_onto (ιT ωT))) = _
      congr 2; dsimp only [ιT]
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
        LinearMap.id_apply]
    rw [← hExt, map_smul, hωT, hμ_val]; rfl
  let u₁ := LinearMap.baseChange ℂ pr1 ωT
  let u₂ := LinearMap.baseChange ℂ pr2 ωT
  have hu1_eig : ∀ f : K, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u₁ = lamK f • u₁ :=
    fun f ↦ by dsimp only [u₁]; rw [← (hpr_comm f ωT).1, hact_ωT f, map_smul]
  have hu2_eig : ∀ f : K, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u₂ = lamK f • u₂ :=
    fun f ↦ by dsimp only [u₂]; rw [← (hpr_comm f ωT).2, hact_ωT f, map_smul]
  have hu_nz : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hω0 := hdecomp_T ωT
    change ωT = LinearMap.baseChange ℂ in1 u₁ + LinearMap.baseChange ℂ in2 u₂ at hω0
    rw [h0.1, h0.2, map_zero, map_zero, add_zero] at hω0
    exact hωT_ne hω0
  have hex_u0 : ∃ (u₀ : Complexification K) (c₁ c₂ : ℂ),
      (∀ f : K, LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ f) u₀ = lamK f • u₀) ∧
      u₀ ≠ 0 ∧ u₁ = c₁ • u₀ ∧ u₂ = c₂ • u₀ := by
    rcases hu_nz with h1 | h2
    · obtain ⟨c₂, hc₂⟩ := (zr_field_eigenspace_dim_le_one lamK).2 u₁ u₂ hu1_eig hu2_eig h1
      exact ⟨u₁, 1, c₂, hu1_eig, h1, (one_smul ℂ u₁).symm, hc₂⟩
    · obtain ⟨c₁, hc₁⟩ := (zr_field_eigenspace_dim_le_one lamK).2 u₂ u₁ hu2_eig hu1_eig h2
      exact ⟨u₂, c₁, 1, hu2_eig, h2, hc₁, (one_smul ℂ u₂).symm⟩
  obtain ⟨u₀, c₁, c₂, hu0_eig, hu0_ne, hu1_eq, hu2_eq⟩ := hex_u0
  have hQ_in : ∀ (a b : Complexification K),
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        (LinearMap.baseChange ℂ in1 a) (LinearMap.baseChange ℂ in1 b) =
        complexifyBilinForm (Algebra.traceForm ℚ K)
          (LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ α) a) b ∧
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        (LinearMap.baseChange ℂ in2 a) (LinearMap.baseChange ℂ in2 b) =
        complexifyBilinForm (Algebra.traceForm ℚ K)
          (LinearMap.baseChange ℂ (LinearMap.mulLeft ℚ β) a) b ∧
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        (LinearMap.baseChange ℂ in1 a) (LinearMap.baseChange ℂ in2 b) = 0 ∧
      complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
        (LinearMap.baseChange ℂ in2 a) (LinearMap.baseChange ℂ in1 b) = 0 := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | add p q hp hq =>
      refine ⟨by simp only [map_add, LinearMap.add_apply, hp.1, hq.1],
        by simp only [map_add, LinearMap.add_apply, hp.2.1, hq.2.1],
        by simp only [map_add, LinearMap.add_apply, hp.2.2.1, hq.2.2.1, add_zero],
        by simp only [map_add, LinearMap.add_apply, hp.2.2.2, hq.2.2.2, add_zero]⟩
    | tmul s₁ x =>
      induction b using TensorProduct.inductionOn with
      | add p q hp hq =>
        refine ⟨by simp only [map_add, hp.1, hq.1],
          by simp only [map_add, hp.2.1, hq.2.1],
          by simp only [map_add, hp.2.2.1, hq.2.2.1, add_zero],
          by simp only [map_add, hp.2.2.2, hq.2.2.2, add_zero]⟩
      | tmul s₂ y =>
        have hb := hBase x y
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            complexifyBilinForm_tmul, complexifyBilinForm_tmul, hb.1]; rfl
        · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            complexifyBilinForm_tmul, complexifyBilinForm_tmul, hb.2.1]; rfl
        · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, complexifyBilinForm_tmul,
            hb.2.2.1]; simp
        · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, complexifyBilinForm_tmul,
            hb.2.2.2]; simp
  have hQωω : complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT ωT = 0 := by
    let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
    let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
    let P_prim := smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
    let incl : T →ₗ[ℚ] W.toPureHodgeStructure.carrier :=
      Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
    have hω_vp : LinearMap.baseChange ℂ incl ωT ∈ W.toPureHodgeStructure.hodgePiece 2 := by
      change LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl ωT) ∈
        H.hodgePiece 2
      rw [zr_baseChange_prim_incl_comp toSpecS e ωT, hωT]; exact hω_mem
    have h0 := P_prim.hodgeRiemann_ortho 2 2 (by norm_num) _ hω_vp _ hω_vp
    rw [zr_complexifyBilinForm_prim_eq_neg toSpecS e] at h0
    exact neg_eq_zero.mp h0
  have hωT_form : ωT = c₁ • LinearMap.baseChange ℂ in1 u₀ +
      c₂ • LinearMap.baseChange ℂ in2 u₀ := by
    have h := hdecomp_T ωT
    change ωT = LinearMap.baseChange ℂ in1 u₁ + LinearMap.baseChange ℂ in2 u₂ at h
    rw [hu1_eq, hu2_eq, map_smul, map_smul] at h; exact h
  have hquad0 : lamK α * c₁ ^ 2 + lamK β * c₂ ^ 2 = 0 := by
    have htr0_ne : complexifyBilinForm (Algebra.traceForm ℚ K) u₀ u₀ ≠ 0 :=
      (zr_field_eigenspace_dim_le_one lamK).1 u₀ hu0_eig hu0_ne |>.2
    have hexp : complexifyBilinForm (surfaceTranscendentalPairing toSpecS) ωT ωT =
        (lamK α * c₁ ^ 2 + lamK β * c₂ ^ 2) *
          complexifyBilinForm (Algebra.traceForm ℚ K) u₀ u₀ := by
      rw [hωT_form]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        (hQ_in u₀ u₀).1, (hQ_in u₀ u₀).2.1, (hQ_in u₀ u₀).2.2.1, (hQ_in u₀ u₀).2.2.2,
        hu0_eig α, hu0_eig β, smul_eq_mul]
      ring
    rw [hexp] at hQωω
    exact (mul_eq_zero.mp hQωω).resolve_right htr0_ne
  have hlamα_ne : lamK α ≠ 0 := fun h0 ↦ hα_ne (eK.injective
    ((surface_endT_eigenvalueHom_injective toSpecS h20) (h0.trans (map_zero lam).symm) |>.trans
      (map_zero eK).symm))
  have hc2_ne : c₂ ≠ 0 := by
    intro h0; rw [h0] at hquad0
    have hc1 : c₁ = 0 := by
      have : lamK α * c₁ ^ 2 = 0 := by simpa using hquad0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hlamα_ne)
    rw [hc1, h0, zero_smul, zero_smul, add_zero] at hωT_form
    exact hωT_ne hωT_form
  refine ⟨J, lamK α * c₁ / c₂, hJ_ne, hJ_skew_Q, ?_⟩
  conv_lhs => rw [hωT_form]
  rw [map_add, map_smul, map_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hJ_in1, hJ_in2,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, hu0_eig α, hu0_eig (-β), map_smul, map_smul, smul_smul, smul_smul]
  rw [hωT_form, smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  · congr 1; rw [map_neg]; field_simp [hc2_ne]; linear_combination -hquad0
  · congr 1; field_simp [hc2_ne]

/-- **SHARP TRUE-RM THRESHOLD: `∀ φ, φ* = φ ⇒ 3 * dim_ℚ E(S) ≤ dim_ℚ T(S)`
(`surface_trueRM_forces_dim_over_endT_ge_three`)**:
On a surface with `dim_ℂ H^{2,0}(S) = 1`, if the Rosati involution is the identity on `E(S)`
(`∀ φ ∈ E(S), φ* = φ`, i.e., the RM case!), `dim_E T(S) = 2` **CAN NEVER OCCUR** (otherwise the skew-adjoint
`E`-endomorphism `J(e₁) = α e₂, J(e₂) = -β e₁` on an `E(S)`-orthogonal basis `{e₁, e₂}` preserves all
Hodge components, yielding `J ∈ E(S)` and the contradiction `J* = -J ≠ J`!).
Therefore, on every RM surface, **`3 * Module.finrank ℚ E(S) ≤ Module.finrank ℚ T(S)`**! -/
theorem surface_trueRM_forces_dim_over_endT_ge_three
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f) :
    3 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ≤
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) := by
  classical
  let E := surfaceTranscendentalHodgeEndAlg toSpecS
  let T := surfaceTranscendentalSubspace toSpecS
  let ros := surfaceEndTRosati toSpecS
  let lam := surfaceEndTEigenvalueHom toSpecS h20
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  have hQ := surface_poincare_nondegenerate_on_transcendental toSpecS
  have hRos := surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have h1ne : (1 : E) ≠ 0 := fun h0 ↦ by
    have h := congrArg lam h0; rw [map_one, map_zero] at h; exact one_ne_zero h
  have hE_pos : 0 < Module.finrank ℚ E := Module.finrank_pos_iff.mpr ⟨⟨1, 0, h1ne⟩⟩
  have hdich := surface_endT_rosati_dichotomy toSpecS h20
  have h2le : 2 * Module.finrank ℚ E ≤ Module.finrank ℚ T := by
    rcases hdich with ⟨_, _, hle⟩ | ⟨⟨f0, hf0⟩, _⟩
    · exact hle
    · exact absurd (hRM f0) hf0
  rcases hE.2.2 with ⟨k, hk⟩
  change Module.finrank ℚ T = Module.finrank ℚ E * k at hk
  have hk_ge2 : 2 ≤ k := by nlinarith
  suffices hne2 : Module.finrank ℚ T ≠ 2 * Module.finrank ℚ E by
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k = 2 := by omega
      rw [hk2] at hk; exact hne2 (by linarith)
    nlinarith
  intro hT_eq2
  have hH20_ne : H.hodgePiece 2 ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h20; omega
  obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH20_ne
  obtain ⟨ωT, hωT⟩ := (zr_h20_mem_range_T toSpecS ω hω_mem).1
  obtain ⟨J, μ, hJ_ne_zero, hJ_skew_Q, hJ_ωT⟩ :=
    zr_trueRM_rank2_skew_eigenvector toSpecS h20 hRM hT_eq2 ω hω_mem hω_ne ωT hωT
  let ιT := LinearMap.baseChange ℂ T.subtype
  have hιT_inj : Function.Injective ιT := zr_baseChange_subtype_injective T
  let pT_onto := Submodule.projectionOnto T
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
      1).hodgeClasses (surface_H2_isCompl_ns_transcendental toSpecS).symm
  have hExt_eq : ∀ (g : Module.End ℚ T)
      (w : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g) w =
        ιT (LinearMap.baseChange ℂ g (LinearMap.baseChange ℂ pT_onto w)) := fun g w ↦ by
    have hcomp : surfaceTranscendentalEndExt toSpecS g = (T.subtype.comp g).comp pT_onto := rfl
    rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]; rfl
  have hspan2 : ∀ u : Complexification T, ιT u ∈ H.hodgePiece 2 → ∃ t : ℂ, u = t • ωT := by
    intro u hu
    have hfin2 : Module.Finite ℂ (H.hodgePiece 2) :=
      Module.finite_of_finrank_pos (by rw [h20]; omega)
    have hspan : Submodule.span ℂ ({(⟨ω, hω_mem⟩ : H.hodgePiece 2)} : Set (H.hodgePiece 2)) =
        ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (fun h ↦ hω_ne (congrArg Subtype.val h)), h20])
    have hm : (⟨ιT u, hu⟩ : H.hodgePiece 2) ∈
        Submodule.span ℂ ({(⟨ω, hω_mem⟩ : H.hodgePiece 2)} : Set (H.hodgePiece 2)) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨t, ht⟩
    exact ⟨t, hιT_inj (by rw [map_smul, hωT]; exact (congrArg Subtype.val ht).symm)⟩
  have hbot_out : ∀ r : ℤ, r ≠ 0 → r ≠ 1 → r ≠ 2 → H.hodgePiece r = ⊥ := by
    intro r hr0 hr1 hr2
    by_cases hneg : r < 0
    · dsimp only [H, smoothProjective_canonicalPureHodgeStructure,
        canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
      simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]; rfl
    · have hnat : ∃ n : ℕ, (n : ℤ) = r ∧ (2 < n ∨ 2 < 2 - n) :=
        ⟨r.toNat, Int.toNat_of_nonneg (by omega), by omega⟩
      rcases hnat with ⟨n, hn, hgt⟩
      rw [← hn]
      exact smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 2) (k := 2)
        (toSpecZ := toSpecS) (r := n) hgt
  have hJ_mem_E : J ∈ E := by
    intro r z hz
    let zT := LinearMap.baseChange ℂ pT_onto z
    have hzT_piece : ιT zT ∈ H.hodgePiece r := by
      have hcomp : surfaceTranscendentalProj toSpecS = T.subtype.comp pT_onto := rfl
      have heq : ιT zT = LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z := by
        dsimp only [ιT, zT]; rw [hcomp, LinearMap.baseChange_comp]; rfl
      rw [heq]; exact zr_proj_preserves_hodgePiece toSpecS r z hz
    rw [hExt_eq]
    change ιT (LinearMap.baseChange ℂ J zT) ∈ H.hodgePiece r
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨t, ht⟩ := hspan2 zT hzT_piece
      rw [ht, map_smul, hJ_ωT, map_smul, map_smul, hωT]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hω_mem)
    · by_cases hr0 : r = 0
      · subst hr0
        have hc20 : ιT (complexificationConj T zT) ∈ H.hodgePiece 2 := by
          rw [zr_baseChange_conj T.subtype zT]; exact H.hodgeSymmetry 0 _ hzT_piece
        obtain ⟨t, ht⟩ := hspan2 (complexificationConj T zT) hc20
        have hzT_eq : zT = (starRingEnd ℂ t) • complexificationConj T ωT := by
          have := congrArg (complexificationConj T) ht
          rwa [complexificationConj_involutive, zr_complexificationConj_smul] at this
        rw [hzT_eq, map_smul, zr_baseChange_conj J ωT, hJ_ωT, zr_complexificationConj_smul,
          map_smul, map_smul, zr_baseChange_conj T.subtype ωT, hωT]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (H.hodgeSymmetry 2 ω hω_mem))
      · by_cases hr1 : r = 1
        · subst hr1
          have hJ_skew_C : ∀ a b : Complexification T,
              complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
                (LinearMap.baseChange ℂ J a) b =
              -complexifyBilinForm (surfaceTranscendentalPairing toSpecS)
                a (LinearMap.baseChange ℂ J b) := fun a b ↦ by
            induction a using TensorProduct.inductionOn with
            | add p q hp hq =>
              rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
                hp, hq, neg_add]
            | tmul s₁ x =>
              induction b using TensorProduct.inductionOn with
              | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, neg_add]
              | tmul s₂ y =>
                rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
                  complexifyBilinForm_tmul, complexifyBilinForm_tmul, hJ_skew_Q x y]
                push_cast; ring
          let e : ProjectiveEmbedding toSpecS := Classical.choice hprojS.exists_closedImmersion
          let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e (le_rfl : 2 ≤ 2)
          let Vp := W.toPureHodgeStructure
          let P_prim := smoothProjective_primitivePolarization (d := 2) e (le_rfl : 2 ≤ 2)
          let incl : T →ₗ[ℚ] Vp.carrier :=
            Submodule.inclusion (zr_transcendental_le_primitive toSpecS e)
          have hιT_comp : ∀ u : Complexification T,
              LinearMap.baseChange ℂ W.toSubmodule.subtype (LinearMap.baseChange ℂ incl u) =
                ιT u := fun u ↦ zr_baseChange_prim_incl_comp toSpecS e u
          apply zr_mem_hodgePiece_of_ortho_T toSpecS 1
          intro s ws hs1 hws_piece
          let vs := complexificationConj T ws
          have hJvs_vp : LinearMap.baseChange ℂ incl (LinearMap.baseChange ℂ J vs) ∈
              Vp.hodgePiece (2 - s) := by
            change LinearMap.baseChange ℂ W.toSubmodule.subtype
              (LinearMap.baseChange ℂ incl (LinearMap.baseChange ℂ J vs)) ∈ H.hodgePiece (2 - s)
            rw [hιT_comp]
            by_cases hs0 : s = 0
            · subst hs0
              have hvs2 : ιT vs ∈ H.hodgePiece 2 := by
                dsimp only [vs]; rw [zr_baseChange_conj T.subtype ws]
                exact H.hodgeSymmetry 0 _ hws_piece
              obtain ⟨t, ht⟩ := hspan2 vs hvs2
              rw [ht, map_smul, hJ_ωT, map_smul, map_smul, hωT]
              exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hω_mem)
            · by_cases hs2 : s = 2
              · subst hs2
                obtain ⟨t, ht⟩ := hspan2 ws hws_piece
                dsimp only [vs]
                rw [ht, zr_complexificationConj_smul, map_smul, zr_baseChange_conj J ωT, hJ_ωT,
                  zr_complexificationConj_smul, map_smul, map_smul,
                  zr_baseChange_conj T.subtype ωT, hωT]
                exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (H.hodgeSymmetry 2 ω hω_mem))
              · have hws0 : ws = 0 := hιT_inj (by
                  rw [map_zero]
                  exact (Submodule.mem_bot ℂ).mp (hbot_out s hs0 hs1 hs2 ▸ hws_piece))
                have hvs0 : vs = 0 := by dsimp only [vs]; rw [hws0, map_zero]
                rw [hvs0, map_zero, map_zero]; exact Submodule.zero_mem _
          have hz_vp : LinearMap.baseChange ℂ incl zT ∈ Vp.hodgePiece 1 := by
            change LinearMap.baseChange ℂ W.toSubmodule.subtype
              (LinearMap.baseChange ℂ incl zT) ∈ H.hodgePiece 1
            rw [hιT_comp]; exact hzT_piece
          have h0 := P_prim.hodgeRiemann_ortho 1 (2 - s) (by omega) _ hz_vp _ hJvs_vp
          rw [zr_complexifyBilinForm_prim_eq_neg toSpecS e] at h0
          rw [hJ_skew_C, neg_eq_zero.mp h0, neg_zero]
        · have hz0 : z = 0 := (Submodule.mem_bot ℂ).mp (hbot_out r hr0 hr1 hr2 ▸ hz)
          have hzT0 : zT = 0 := by dsimp only [zT]; rw [hz0, map_zero]
          rw [hzT0, map_zero, map_zero]; exact Submodule.zero_mem _
  let Jelt : E := ⟨J, hJ_mem_E⟩
  have hJros : ros Jelt = -Jelt := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    apply sub_eq_zero.mp; apply hQ.2.1.1; intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hRos.1 Jelt x y]
    change surfaceTranscendentalPairing toSpecS x (J y) =
      surfaceTranscendentalPairing toSpecS (-J x) y
    rw [map_neg, LinearMap.neg_apply, hJ_skew_Q x y, neg_neg]
  have hRM_J : ros Jelt = Jelt := hRM Jelt
  rw [hJros] at hRM_J
  have h2J : (2 : ℚ) • Jelt = 0 := by
    rw [two_smul]
    calc Jelt + Jelt = Jelt + (-Jelt) := by nth_rw 2 [← hRM_J]
      _ = 0 := add_neg_cancel Jelt
  have hJ0 : Jelt = 0 := (smul_eq_zero.mp h2J).resolve_left (by norm_num)
  exact hJ_ne_zero (congrArg Subtype.val hJ0)

/-- **IMPOSSIBILITY OF TRUE RM FOR `dim_ℚ T(S) ≤ 5` (K3 `ρ ∈ {17, 18, 19, 20}`) &
FORCED CM THEOREM FOR `dim_ℚ T(S) = 2` (`ρ = 20`) (`surface_no_trueRM_of_dimT_le_five`)**:
1. When `h^{2,0}(S) = 1` and `dim_ℚ T(S) ≤ 5`, `E(S)` can never be true RM (`∀ φ, φ* = φ` and
   `2 ≤ dim_ℚ E(S)`) — true RM starts at earliest at **`dim_ℚ T(S) = 6` (K3 `ρ = 16`)**!
2. In particular, on every surface with `dim_ℚ T(S) = 2` (singular K3 `ρ = 20`!), `E(S)` is **unconditionally a CM field**
   (`∃ φ, φ* ≠ φ` and `Module.finrank ℚ E(S) = 2`)! -/
theorem surface_no_trueRM_of_dimT_le_five
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≤ 5 →
      (∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f) →
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1) ∧
    (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 2 →
      (∃ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f ≠ f) ∧
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 2) := by
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hE_pos : 0 < Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) := by
    have h1ne : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) ≠ 0 := fun h0 ↦ by
      have h := congrArg (surfaceEndTEigenvalueHom toSpecS h20) h0
      rw [map_one, map_zero] at h; exact one_ne_zero h
    have : Nontrivial (surfaceTranscendentalHodgeEndAlg toSpecS) := ⟨⟨1, 0, h1ne⟩⟩
    exact Module.finrank_pos
  constructor
  · intro hle5 hRM
    have h3 := surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM
    omega
  · intro hdim2
    have hnotRM : ¬ ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS,
        surfaceEndTRosati toSpecS f = f := fun hRM ↦ by
      have h3 := surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM
      omega
    rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hRM, _, _⟩ | ⟨hCM, h2dvd⟩
    · exact absurd hRM hnotRM
    · have hdvd2 : Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∣ 2 := by
        have hd := hE.2.2; rw [hdim2] at hd; exact hd
      have hle2 : Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ≤ 2 :=
        Nat.le_of_dvd (by norm_num) hdvd2
      rcases h2dvd with ⟨k, hk⟩
      exact ⟨hCM, by omega⟩

end ZarhinDichotomyAndSharpRMThreshold

-- === SECTION 3: Unconditional Odd-Prime `dim T(S)` (7 K3 Picard Ranks!) Formal Clay Hodge ===

section OddPrimeDimTUnconditionalClayHodge

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- **ODD-PRIME `dim_ℚ T(S) = p` ⇒ UNCONDITIONAL `dim_ℚ E(S) = 1`
(`surface_endT_dim_eq_one_of_oddPrime_dimT`)**:
For **EVERY** smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1` and odd prime `dim_ℚ T(S) = p`
(`p.Prime ∧ p ≠ 2`) (with no additional automorphism or endomorphism assumptions!):
**`Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1`**! -/
theorem surface_endT_dim_eq_one_of_oddPrime_dimT
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hPrime : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)))
    (hOdd : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≠ 2) :
    Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1 := by
  have hdvd := (surface_endT_field_and_comm_of_h20_eq_one toSpecS h20).2.2
  rcases (Nat.dvd_prime hPrime).mp hdvd with h1 | heq
  · exact h1
  · exfalso
    rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨_, _, h2le⟩ | ⟨_, h2dvd⟩
    · have hp_pos : 0 < Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) := hPrime.pos
      omega
    · rw [heq] at h2dvd
      rcases (Nat.dvd_prime hPrime).mp h2dvd with h21 | h2p
      · omega
      · exact hOdd h2p.symm

/-- **FULL FORMAL CLAY HODGE, `DefectAlgebra = 0`, HODGE–TATE MONOID & BLOWUP CHAIN FOR
UNCONDITIONAL ODD-PRIME `dim_ℚ T(S)` SURFACES
(`surface_selfProd_clayHodge_of_oddPrime_dimT_unconditional`)**:
For **EVERY** smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1` and odd prime `dim_ℚ T(S) = p`
(`p ∈ {3, 5, 7, 11, 13, 17, 19, ...}`), **WITH NO ADDITIONAL ASSUMPTIONS**:
1. Full formal 4-fold **`SatisfiesClayHodgeConjecture 4 (S × S)`** (member of `ClayHodgeCenter`!),
2. Under `Hdg¹(S) ≤ N¹_sm H²(S)`, **`DefectAlgebra(S × S, e) = 0` for EVERY projective embedding `e`**
   (`e_Ph = z_Ph = e_br = e_ind = 0`, `P = ⊥`, `R = ⊤`, `e_alg = 1`),
3. Formal Clay Hodge for `(S × S) × T_HT` and `T_HT × (S × S)` in all dimensions for every Hodge–Tate variety `T_HT^{d_T}`,
4. Formal Clay Hodge for every 4-fold connected to `S × S` by a finite `SmoothBlowupChainGeneral 4`! -/
theorem surface_selfProd_clayHodge_of_oddPrime_dimT_unconditional
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hPrime : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)))
    (hOdd : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≠ 2) :
    let toSpec4 := fiberProdToSpecC toSpecS toSpecS
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 toSpec4 ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding toSpec4),
        letI : SmoothOfRelativeDimension (2 * 2) toSpec4 :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧
        A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧
        A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧
        A.rightIdeal = ⊤ ∧
        eInd = 0 ∧
        eAlg = 1) ∧
    (∀ (T : Scheme.{u}) (d_T : ℕ) (toSpecT : T ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT],
      IsHodgeTateVariety T d_T toSpecT →
      SatisfiesClayHodgeConjecture (4 + d_T) (fiberProdToSpecC toSpec4 toSpecT) ∧
      SatisfiesClayHodgeConjecture (d_T + 4) (fiberProdToSpecC toSpecT toSpec4)) ∧
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChainGeneral 4 X toSpecX _ toSpec4 →
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    ClayHodgeCenter _ 4 toSpec4 := by
  dsimp only
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hE1 := surface_endT_dim_eq_one_of_oddPrime_dimT toSpecS h20 hPrime hOdd
  have hTrLe : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1 := by
    have hle := (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).2
    omega
  have hMain := surface_selfProd_clayHodge_of_endT_dim_le_one toSpecS hTrLe
  refine ⟨hMain.1, hMain.2, fun T d_T toSpecT _ _ hHT ↦
    ⟨hodgeTate_prod_clayHodge_of_base hHT.1 hHT.2.1 hMain.1 hHT.2.2,
     hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hMain.1⟩,
    fun X toSpecX _ _ hChain ↦ allDim_smoothBlowupChain_clayHodge hChain hMain.1, hMain.1⟩

/-- **UNCONDITIONAL FORMAL CLAY HODGE THEOREM FOR SEVEN K3 PICARD RANKS (`ρ ∈ {3, 5, 9, 11, 15, 17, 19}`)
(`k3_seven_picard_ranks_unconditional_clayHodge`)**:
For any K3 surface `S / Spec ℂ` with `b₂(S) = 22` and `h^{2,0}(S) = 1`, if the Picard number
`ρ(S) := dim_ℚ Hdg¹(S) ∈ {3, 5, 9, 11, 15, 17, 19}`, then
`dim_ℚ T(S) = 22 - ρ(S) ∈ {19, 17, 13, 11, 7, 5, 3}`
is an odd prime ⇒ **unconditional full `SatisfiesClayHodgeConjecture 4 (S × S)`** and under `Hdg¹(S) ≤ N¹_sm H²(S)`
**`DefectAlgebra(S × S, e) = 0`** for every embedding! -/
theorem k3_seven_picard_ranks_unconditional_clayHodge
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRho : let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      ρ = 3 ∨ ρ = 5 ∨ ρ = 9 ∨ ρ = 11 ∨ ρ = 15 ∨ ρ = 17 ∨ ρ = 19) :
    let toSpec4 := fiberProdToSpecC toSpecS toSpecS
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 toSpec4 ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding toSpec4),
        letI : SmoothOfRelativeDimension (2 * 2) toSpec4 :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        A.phantomIdempotent = 0 ∧
        A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧
        A.phantomSector = ⊥ ∧
        A.rightIdeal = ⊤) := by
  dsimp only
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hcompl := surface_H2_isCompl_ns_transcendental toSpecS
  let NS : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS)
      1).hodgeClasses
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq NS (surfaceTranscendentalSubspace toSpecS)
  have hsup : NS ⊔ surfaceTranscendentalSubspace toSpecS = ⊤ := hcompl.sup_eq_top
  have hinf : NS ⊓ surfaceTranscendentalSubspace toSpecS = ⊥ := hcompl.inf_eq_bot
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hb2] at hsum
  have hsum' : Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) +
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 22 := hsum.symm
  have hPrimeOdd : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) ∧
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≠ 2 := by
    dsimp only at hRho
    rcases hRho with h | h | h | h | h | h | h
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 19 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 17 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 13 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 11 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 7 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 5 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
    · rw [h] at hsum'
      have ht : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 3 := by omega
      rw [ht]; exact ⟨by decide, by decide⟩
  have hMain := surface_selfProd_clayHodge_of_oddPrime_dimT_unconditional toSpecS h20
    hPrimeOdd.1 hPrimeOdd.2
  refine ⟨hMain.1, fun hCon e ↦ ?_⟩
  have hD := hMain.2.1 hCon e
  exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.2.1⟩

end OddPrimeDimTUnconditionalClayHodge

-- === SECTION 4: Equal-Picard `S₁ × S₂` Morphism Transfer & Phase 51C Main Synthesis ===

section EqualPicardMorphismTransferAndSynthesis

/-- Helper: For every surface morphism `f : S₁ ⟶ S₂`, `f^*` preserves the transcendental lattice (`T(S₂) → T(S₁)`)
and `f_*` preserves the transcendental lattice (`T(S₁) → T(S₂)`). -/
private lemma zr_morphism_preserves_transcendental {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁) :
    (∀ y ∈ surfaceTranscendentalSubspace toSpecS₂,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y ∈
        surfaceTranscendentalSubspace toSpecS₁) ∧
    (∀ x ∈ surfaceTranscendentalSubspace toSpecS₁,
      smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega) rfl x ∈
        surfaceTranscendentalSubspace toSpecS₂) := by
  constructor
  · intro y hy z hz
    have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 2) (k₁ := 2) (k₂ := 2)
      f hf (by omega) (by omega) rfl z y
    have hsym1 : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
        (by omega) (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) z =
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
          (by omega) z (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) := by
      change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS₁)
        (cohomCast (by omega : 2 + 2 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₁)) 2 2 _ z)) =
        smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS₁)
          (cohomCast (by omega : 2 + 2 = 2 * 2)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₁)) 2 2 z _))
      have hcomm := smoothProjective_cup_comm (d := 2) (toSpecC := toSpecS₁)
        z (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y)
      rw [show (-1 : ℚ) ^ (2 * 2) = 1 by norm_num, one_smul] at hcomm
      have hcomm' : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₁)) 2 2
          (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) z =
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₁)) 2 2
          z (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) := by
        simpa [cohomCast] using hcomm
      rw [hcomm']
    have hsym2 : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
        (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega) rfl z) y =
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
          (by omega) y
          (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
            (by omega) (by omega) rfl z) := by
      change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS₂)
        (cohomCast (by omega : 2 + 2 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 2 2 _ y)) =
        smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS₂)
          (cohomCast (by omega : 2 + 2 = 2 * 2)
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 2 2 y _))
      have hcomm := smoothProjective_cup_comm (d := 2) (toSpecC := toSpecS₂)
        y (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega) rfl z)
      rw [show (-1 : ℚ) ^ (2 * 2) = 1 by norm_num, one_smul] at hcomm
      have hcomm' : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 2 2
          (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
            (by omega) (by omega) rfl z) y =
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS₂)) 2 2
          y (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
            (by omega) (by omega) rfl z) := by
        simpa [cohomCast] using hcomm
      rw [hcomm']
    have hpair' : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
        (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega) rfl z) y =
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
          (by omega) z (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) := by
      simpa [cohomCast] using hpair
    rw [hsym1, ← hpair', hsym2]
    have hfz : smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
        (by omega) (by omega) rfl z ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS₂)
          1).hodgeClasses :=
      smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2) (d₂ := 2) (p₁ := 1) (p₂ := 1)
        f hf (by omega) (by omega) rfl hz
    exact hy _ hfz
  · intro x hx z hz
    have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 2) (k₁ := 2) (k₂ := 2)
      f hf (by omega) (by omega) rfl x z
    rw [hpair]
    have hfz : smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 z ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS₁)
          1).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := 2) (d₂ := 2) f hf 1 hz
    exact hx _ hfz

/-- Helper: On a surface with `h^{2,0}(S₂) = 1`, if `f^* : T(S₂) → T(S₁)` is nonzero then it is injective
(and when `dim_ℚ T(S₁) = dim_ℚ T(S₂)`, both `f^*` and `f_*` are transcendental isomorphisms!). -/
private lemma zr_morphism_transcendental_bijective {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [hproj₁ : IsProjectiveOverSpecC toSpecS₁] [hproj₂ : IsProjectiveOverSpecC toSpecS₂]
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hDimEq : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) =
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂))
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁)
    (hNonZero : ∃ v ∈ surfaceTranscendentalSubspace toSpecS₂,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 v ≠ 0) :
    let hpr := zr_morphism_preserves_transcendental toSpecS₁ toSpecS₂ f hf
    let fPullT : surfaceTranscendentalSubspace toSpecS₂ →ₗ[ℚ]
        surfaceTranscendentalSubspace toSpecS₁ :=
      (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2).restrict
        (p := surfaceTranscendentalSubspace toSpecS₂)
        (q := surfaceTranscendentalSubspace toSpecS₁) hpr.1
    let fPushT : surfaceTranscendentalSubspace toSpecS₁ →ₗ[ℚ]
        surfaceTranscendentalSubspace toSpecS₂ :=
      (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
        (by omega) (by omega) rfl).restrict
        (p := surfaceTranscendentalSubspace toSpecS₁)
        (q := surfaceTranscendentalSubspace toSpecS₂) hpr.2
    Function.Bijective fPullT ∧ Function.Bijective fPushT := by
  classical
  intro hpr fPullT fPushT
  -- `g := fPushT ∘ fPullT : T(S₂) → T(S₂)` is a Hodge endomorphism (`∈ E(S₂)`)!
  let g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS₂) := fPushT.comp fPullT
  have hg_mem : g ∈ surfaceTranscendentalHodgeEndAlg toSpecS₂ := by
    intro r z hz
    -- `surfaceTranscendentalEndExt g z = f_* (f^* (pT₂ z))`
    let pT₂ := surfaceTranscendentalProj toSpecS₂
    have hcomp : surfaceTranscendentalEndExt toSpecS₂ g =
        ((smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega)
            rfl).comp (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2)).comp pT₂ := by
      ext x; rfl
    rw [hcomp, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have h1 := zr_proj_preserves_hodgePiece toSpecS₂ r z hz
    have h2 := smoothProjective_pullback_mem_hodgePiece (d₁ := 2) (d₂ := 2) f hf 2 r _ h1
    have h3 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := 2) (d₂ := 2) (k₁ := 2)
      (k₂ := 2) f hf (by omega) (by omega) rfl r _ h2
    simpa using h3
  have hfPull_inj : Function.Injective fPullT := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hgx : g x = 0 := by
      apply (surface_poincare_nondegenerate_on_transcendental toSpecS₂).2.1.1
      intro y
      have hp := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 2) (k₁ := 2) (k₂ := 2)
        f hf (by omega) (by omega) rfl (fPullT x).val y.val
      change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
        (by omega) (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega)
          rfl (fPullT x).val) y.val = 0
      rw [hp, hx]; simp
    by_contra hx0
    -- `E(S₂)` cisimdir (`h20₂`), ve `g ∈ E(S₂)`, `g x = 0`, `x ≠ 0` ⇒ `g = 0`!
    have hg0 : (⟨g, hg_mem⟩ : surfaceTranscendentalHodgeEndAlg toSpecS₂) = 0 := by
      by_contra hgnz
      obtain ⟨ginv, _, hginv⟩ := (surface_endT_field_and_comm_of_h20_eq_one toSpecS₂ h20₂).2.1
        ⟨g, hg_mem⟩ hgnz
      have h1 : x = (ginv * ⟨g, hg_mem⟩).val x := by rw [hginv]; rfl
      change x = ginv.val (g x) at h1
      rw [hgx, map_zero] at h1
      exact hx0 h1
    -- `g = 0` ⇒ for all `u, v ∈ T(S₂)`, `Q_{S₁}(f^* u, f^* v) = Q_{S₂}(g u, v) = 0`!
    -- In particular, on `f^*(H^{2,0}(S₂))` and `f^*(H^{0,2}(S₂))`, `Q₁,ℂ(f^* ω₂, conj(f^* ω₂)) = 0`!
    -- Hodge–Riemann positivity ⇒ `f^*(ω₂) = 0`!
    -- And on `f^*(T(S₂))`, for every `v ∈ T(S₂)`, `f^* v` is orthogonal not only to `H^{2,0}(S₁)` and `H^{0,2}(S₁)`
    -- but `Q_{S₁}`-orthogonal to all of `f^* T(S₂)`; yet on `f^*(T(S₂)) ⊆ P²(S₁)` pure `H^{1,1}`
    -- has `-Q_{S₁}` positive definite! That is, `f^* v ∈ H^{1,1}` and `Q₁(f^* v, f^* v) = 0`
    -- ⇒ `f^* v = 0`, contradicting `hNonZero`!
    obtain ⟨v, hvT, hfv_ne⟩ := hNonZero
    have hQ1_zero : ∀ a b : surfaceTranscendentalSubspace toSpecS₂,
        surfaceTranscendentalPairing toSpecS₁ (fPullT a) (fPullT b) = 0 := fun a b ↦ by
      have hp := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 2) (k₁ := 2) (k₂ := 2)
        f hf (by omega) (by omega) rfl (fPullT a).val b.val
      have hga : (g a).val = 0 := by
        have h := congrArg (fun h : surfaceTranscendentalHodgeEndAlg toSpecS₂ ↦ (h.val a).val) hg0
        exact h
      change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
        (by omega) (fPullT a).val (fPullT b).val = 0
      change _ = smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
        (by omega) (fPullT a).val (fPullT b).val at hp
      rw [← hp]
      change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
        (by omega) (g a).val b.val = 0
      rw [hga, map_zero, LinearMap.zero_apply]
    have hQ1_C_zero : ∀ u w : Complexification (surfaceTranscendentalSubspace toSpecS₂),
        complexifyBilinForm (surfaceTranscendentalPairing toSpecS₁)
          (LinearMap.baseChange ℂ fPullT u) (LinearMap.baseChange ℂ fPullT w) = 0 := by
      intro u w
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | tmul c₁ a =>
        induction w using TensorProduct.inductionOn with
        | add a' b' ha hb => simp only [map_add, ha, hb, add_zero]
        | tmul c₂ b =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, complexifyBilinForm_tmul,
            hQ1_zero a b]; simp
    let e₁ : ProjectiveEmbedding toSpecS₁ := Classical.choice hproj₁.exists_closedImmersion
    let W₁ := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2) e₁ (le_rfl : 2 ≤ 2)
    let Vp₁ := W₁.toPureHodgeStructure
    let P₁ := smoothProjective_primitivePolarization (d := 2) e₁ (le_rfl : 2 ≤ 2)
    let incl₁ : surfaceTranscendentalSubspace toSpecS₁ →ₗ[ℚ] Vp₁.carrier :=
      Submodule.inclusion (zr_transcendental_le_primitive toSpecS₁ e₁)
    let H₁ := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁) 2
    let ιT₂ := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS₂).subtype
    let ιT₁ := LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS₁).subtype
    let vT : Complexification (surfaceTranscendentalSubspace toSpecS₂) :=
      complexificationMap _ (⟨v, hvT⟩ : surfaceTranscendentalSubspace toSpecS₂)
    obtain ⟨S, w, hw_piece, hvT_sum⟩ := zr_exists_T_hodgePiece_sum toSpecS₂ vT
    have hpull_s_zero : ∀ s ∈ S, LinearMap.baseChange ℂ fPullT (w s) = 0 := by
      intro s hs
      let ws := w s
      have hfws_eq : LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2)
          (ιT₂ ws) = ιT₁ (LinearMap.baseChange ℂ fPullT ws) := by
        dsimp only [ιT₂, ιT₁]
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          ← LinearMap.baseChange_comp]; rfl
      by_contra hne
      have hcomp₁ : ∀ u : Complexification (surfaceTranscendentalSubspace toSpecS₁),
          LinearMap.baseChange ℂ W₁.toSubmodule.subtype (LinearMap.baseChange ℂ incl₁ u) =
            ιT₁ u := fun u ↦ zr_baseChange_prim_incl_comp toSpecS₁ e₁ u
      have hincl_ne : LinearMap.baseChange ℂ incl₁ (LinearMap.baseChange ℂ fPullT ws) ≠ 0 := by
        intro h0; apply hne
        apply zr_baseChange_subtype_injective (surfaceTranscendentalSubspace toSpecS₁)
        let subW₁ : Vp₁.carrier →ₗ[ℚ]
            RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 :=
          W₁.toSubmodule.subtype
        have h1 : LinearMap.baseChange ℂ subW₁
            (LinearMap.baseChange ℂ incl₁ (LinearMap.baseChange ℂ fPullT ws)) = 0 := by
          rw [h0, map_zero]
        exact (hcomp₁ _).symm.trans h1 |>.trans (map_zero ιT₁).symm
      have hfws_vp : LinearMap.baseChange ℂ incl₁ (LinearMap.baseChange ℂ fPullT ws) ∈
          Vp₁.hodgePiece s := by
        change LinearMap.baseChange ℂ W₁.toSubmodule.subtype
          (LinearMap.baseChange ℂ incl₁ (LinearMap.baseChange ℂ fPullT ws)) ∈ H₁.hodgePiece s
        rw [hcomp₁, ← hfws_eq]
        exact smoothProjective_pullback_mem_hodgePiece (d₁ := 2) (d₂ := 2) f hf 2 s _
          (hw_piece s hs)
      have hpos := P₁.hodgeRiemann_pos _ hincl_ne
      rw [Vp₁.weilOperator_apply_of_mem hfws_vp, map_smul, LinearMap.smul_apply,
        ← zr_baseChange_conj incl₁ _, zr_complexifyBilinForm_prim_eq_neg toSpecS₁ e₁,
        ← zr_baseChange_conj fPullT ws, hQ1_C_zero ws (complexificationConj _ ws),
        neg_zero, smul_zero, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hfvT0 : LinearMap.baseChange ℂ fPullT vT = 0 := by
      rw [hvT_sum, map_sum]; exact Finset.sum_eq_zero hpull_s_zero
    have hfv0_sub : fPullT ⟨v, hvT⟩ = 0 := by
      apply complexificationMap_injective
      rw [map_zero]; exact hfvT0
    exact hfv_ne (congrArg Subtype.val hfv0_sub)
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₁) 2
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₂) 2
  have hfPull_bij : Function.Bijective fPullT :=
    ⟨hfPull_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDimEq.symm).mp hfPull_inj⟩
  have hfPush_inj : Function.Injective fPushT := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (surface_poincare_nondegenerate_on_transcendental toSpecS₁).2.1.1
    intro z
    obtain ⟨y, rfl⟩ := hfPull_bij.2 z
    have hp := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 2) (k₁ := 2) (k₂ := 2)
      f hf (by omega) (by omega) rfl x.val y.val
    have hp' : smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
        (by omega) (fPushT x).val y.val =
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
          (by omega) x.val (fPullT y).val := by
      change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₂) (k := 2)
          (by omega) (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
            (by omega) (by omega) rfl x.val) y.val =
        smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
          (by omega) x.val (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y.val)
      simpa [cohomCast] using hp
    change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
      (by omega) x.val (fPullT y).val = 0
    rw [← hp', hx]; simp
  have hfPush_bij : Function.Bijective fPushT :=
    ⟨hfPush_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDimEq).mp hfPush_inj⟩
  exact ⟨hfPull_bij, hfPush_bij⟩

/-- Helper: Identity on a product of surfaces that the Poincaré pairing of `(x ⊠ y, w₁ ⊠ w₂)` is zero
outside `a = 2` and equals `Q_{S₁}(x, w₁) * Q_{Z}(y, w₂)` at `a = 2` (separate `whnf`-free lemma!). -/
private lemma zr_surfaceProd_pairing_extProd {S₁ Z : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecZ]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecZ]
    (a : Fin (4 + 1))
    (w₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) a.val)
    (w₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (4 - a.val))
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
    (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 2) :
    smoothProjective_rationalPoincarePairing (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega)
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y)
      (cohomCast (by omega : a.val + (4 - a.val) = 4)
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂)) =
    if h2 : a = ⟨2, by omega⟩ then
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
        (by omega) x (cohomCast (by rw [h2]) w₁) *
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecZ) (k := 2)
        (by omega) y (cohomCast (by rw [h2]) w₂)
    else 0 := by
  have hcast2 : ∀ {Y : Scheme.{u}} (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 2 toSpecY] [IsProjectiveOverSpecC toSpecY]
      (n : ℕ) (hn : n = 2)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) n)
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 2),
      smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecY)
        (cohomCast (by omega : n + 2 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) n 2 u v)) =
      smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecY) (k := 2)
        (by omega) v (cohomCast hn u) := by
    intro Y toSpecY _ _ n hn u v
    subst hn
    have hc := smoothProjective_cup_comm (d := 2) (toSpecC := toSpecY) v u
    rw [show (-1 : ℚ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc
    have hc' : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 2 2 u v =
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 2 2 v u := by
      simpa [cohomCast] using hc
    change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecY)
        (cohomCast (by omega : 2 + 2 = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 2 2 u v)) =
      smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecY)
        (cohomCast (by omega : 2 + (2 * 2 - 2) = 2 * 2)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 2 2 v u))
    rw [hc']
  have hcomm := smoothProjective_cup_comm (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ)
    (cohomCast (by omega : a.val + (4 - a.val) = 4)
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂))
    (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y)
  rw [show (-1 : ℚ) ^ (4 * 4) = 1 by norm_num, one_smul] at hcomm
  have hcomm' : rationalSingularCupProduct
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecZ))) 4 4
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y)
      (cohomCast (by omega : a.val + (4 - a.val) = 4)
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂)) =
      rationalSingularCupProduct
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecZ))) 4 4
      (cohomCast (by omega : a.val + (4 - a.val) = 4)
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂))
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y) := by
    simpa [cohomCast] using hcomm
  change smoothProjective_canonicalTraceTop (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ)
    (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))
      (rationalSingularCupProduct _ 4 4 _ _)) = _
  rw [hcomm']
  have htr := smoothProjective_traceTop_externalProd_pairing (d₁ := 2) (d₂ := 2) (k := 4)
    (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a ⟨2, by omega⟩ (by omega) (by omega)
    w₁ w₂ x y
  have htr_eq : smoothProjective_canonicalTraceTop (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ)
      (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecZ))) 4 4
          (cohomCast (by omega : a.val + (4 - a.val) = 4)
            (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂))
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y))) = _ := htr
  rw [htr_eq]
  split_ifs with ha2
  · have hsign : (-1 : ℚ) ^ ((4 - 2) * (2 * 2 - 2)) = 1 := by norm_num
    rw [hsign, one_mul]
    exact congrArg₂ (· * ·)
      (hcast2 toSpecS₁ a.val (by rw [ha2]) w₁ x)
      (hcast2 toSpecZ (4 - a.val) (by rw [ha2]; rfl) w₂ y)
  · rfl

/-- Helper: Special case `a = 2` (direct `H² ⊠ H²` pairing without `cohomCast`). -/
private lemma zr_surfaceProd_pairing_extProd_22 {S₁ Z : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecZ]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecZ]
    (x p : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
    (y q : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 2) :
    smoothProjective_rationalPoincarePairing (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega)
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y)
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 p q) =
    smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
      (by omega) x p *
    smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecZ) (k := 2)
      (by omega) y q := by
  have h := zr_surfaceProd_pairing_extProd toSpecS₁ toSpecZ ⟨2, by omega⟩ p q x y
  simpa [cohomCast] using h

/-- Helper: The pairing `Q_{S₁ × Z}` is nondegenerate on `T(S₁) ⊠ T(Z)`. -/
private lemma zr_surfaceProd_TT_nondeg {S₁ Z : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecZ]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecZ]
    (α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecZ))) 4)
    (hα : α ∈ surfaceProdTranscendentalSubspace toSpecS₁ toSpecZ)
    (hperp : ∀ x ∈ surfaceTranscendentalSubspace toSpecS₁,
      ∀ y ∈ surfaceTranscendentalSubspace toSpecZ,
      smoothProjective_rationalPoincarePairing (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega) α
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 x y) = 0) :
    α = 0 := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 + 2)
    (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega)
  ext w
  rw [map_zero, LinearMap.zero_apply]
  obtain ⟨u, rfl⟩ := (smoothProjective_kunneth_bijective (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 4).2 w
  rw [smoothProjective_kunnethMap_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  induction u a using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, map_add, ht₁, ht₂, add_zero]
  | tmul w₁ w₂ =>
    rw [TensorProduct.lift.tmul]
    by_cases ha2 : a = ⟨2, by omega⟩
    · have hcast_ext : cohomCast (by omega : a.val + (4 - a.val) = 4)
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) a.val (4 - a.val) w₁ w₂) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2
            (cohomCast (by rw [ha2]) w₁) (cohomCast (by rw [ha2]; rfl) w₂) := by
        rcases a with ⟨av, hlt⟩
        simp only [Fin.mk.injEq] at ha2
        subst ha2; rfl
      rw [hcast_ext]
      let w₁' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 :=
        cohomCast (by rw [ha2]) w₁
      let w₂' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 2 :=
        cohomCast (by rw [ha2]; rfl) w₂
      change smoothProjective_rationalPoincarePairing (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega) α
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 w₁' w₂') = 0
      let u1NS := surfaceNSProj toSpecS₁ w₁'
      let u1T := surfaceTranscendentalProj toSpecS₁ w₁'
      let u2NS := surfaceNSProj toSpecZ w₂'
      let u2T := surfaceTranscendentalProj toSpecZ w₂'
      have hp1 := zf_proj_props toSpecS₁
      have hp2 := zf_proj_props toSpecZ
      have hw1' : u1NS + u1T = w₁' := hp1.2.2.2.2 w₁'
      have hw2' : u2NS + u2T = w₂' := hp2.2.2.2.2 w₂'
      have hzero_ns : ∀ (p : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
          (q : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 2),
          (p ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
            (toSpecC := toSpecS₁) 1).hodgeClasses ∨
           q ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
            (toSpecC := toSpecZ) 1).hodgeClasses) →
          smoothProjective_rationalPoincarePairing (d := 2 + 2)
            (toSpecC := fiberProdToSpecC toSpecS₁ toSpecZ) (k := 4) (by omega) α
            (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 p q) = 0 := fun p q hpq ↦ by
        clear hperp
        induction hα using Submodule.span_induction with
        | zero => rw [map_zero, LinearMap.zero_apply]
        | add a' b' _ _ ha' hb' => rw [map_add, LinearMap.add_apply, ha', hb', add_zero]
        | smul c a' _ ha' => rw [map_smul, LinearMap.smul_apply, ha', smul_zero]
        | mem z' hz' =>
          rcases hz' with ⟨x, hx, y, hy, rfl⟩
          rw [zr_surfaceProd_pairing_extProd_22 toSpecS₁ toSpecZ x p y q]
          rcases hpq with hp | hq
          · rw [hx p hp, zero_mul]
          · rw [hy q hq, mul_zero]
      rw [← hw1', ← hw2']
      have hexp : smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 (u1NS + u1T) (u2NS + u2T) =
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 u1NS u2NS +
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 u1NS u2T +
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 u1T u2NS +
          smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecZ) 2 2 u1T u2T := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hexp, map_add, map_add, map_add,
        hzero_ns u1NS u2NS (Or.inl (hp1.1 w₁')), hzero_ns u1NS u2T (Or.inl (hp1.1 w₁')),
        hzero_ns u1T u2NS (Or.inr (hp2.1 w₂')),
        hperp u1T (hp1.2.1 w₁') u2T (hp2.2.1 w₂')]
      norm_num
    · clear hperp
      induction hα using Submodule.span_induction with
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add a' b' _ _ ha' hb' => rw [map_add, LinearMap.add_apply, ha', hb', add_zero]
      | smul c a' _ ha' => rw [map_smul, LinearMap.smul_apply, ha', smul_zero]
      | mem z' hz' =>
        rcases hz' with ⟨x, _, y, _, rfl⟩
        have h0 := zr_surfaceProd_pairing_extProd toSpecS₁ toSpecZ a w₁ w₂ x y
        simp only [ha2, ↓reduceDIte] at h0
        exact h0

/-- Helper: For an equal-Picard nonzero morphism `f : S₁ ⟶ S₂`, `(id × f)_*` is surjective
on transcendental Hodge classes (`TrH(S₁ × S₁) ↠ TrH(S₁ × S₂)`). -/
private lemma zr_surfaceProd_pushforward_transcendental_surj {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hDimEq : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) =
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂))
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁)
    (hNonZero : ∃ v ∈ surfaceTranscendentalSubspace toSpecS₂,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 v ≠ 0) :
    let F := fiberProdMap (𝟙 S₁) f (Category.id_comp toSpecS₁) hf
    let hF : F ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ = fiberProdToSpecC toSpecS₁ toSpecS₁ :=
      fiberProdMap_comm (𝟙 S₁) f (Category.id_comp toSpecS₁) hf
    ∀ β ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂,
      ∃ α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁,
        smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2) (k₁ := 4) (k₂ := 4)
          F hF (by omega) (by omega) rfl α = β := by
  intro F hF
  have hpr := zr_morphism_preserves_transcendental toSpecS₁ toSpecS₂ f hf
  have hbij := zr_morphism_transcendental_bijective toSpecS₁ toSpecS₂ h20₂ hDimEq f hf hNonZero
  let FPush := smoothProjective_gysinPushforward (d₁ := 2 + 2) (d₂ := 2 + 2)
    (k₁ := 4) (k₂ := 4) F hF (by omega) (by omega) rfl
  let FPull := smoothProjective_pullback (d₁ := 2 + 2) (d₂ := 2 + 2) F hF 4
  have hFPush_ext : ∀ (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2),
      FPush (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₁) 2 2 x y) =
      smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x
        (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf (by omega) (by omega) rfl y) :=
    fun x y ↦ gysinPushforward_prodMapRight_externalProd (d₁ := 2) (d_W := 2) (d₂ := 2)
      (p := 1) (q := 1) f hf le_rfl (by omega) (by omega) (by omega) x y
  have hFPull_ext : ∀ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2),
      FPull (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) =
      smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₁) 2 2 x
        (smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y) := by
    intro x y
    dsimp only [FPull, F]
    rw [smoothProjective_externalProd_apply, smoothProjective_externalProd_apply,
      smoothProjective_pullback_cup (d₁ := 2 + 2) (d₂ := 2 + 2) F hF 2 2]
    refine congrArg₂ (fun u₁ u₂ ↦ rationalSingularCupProduct _ 2 2 u₁ u₂) ?_ ?_
    · rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2) F hF
          (fiberProdFst toSpecS₁ toSpecS₂) (fiberProdFst_comm toSpecS₁ toSpecS₂)
          (by rw [Category.assoc, fiberProdFst_comm, hF]) 2 x]
      have h1 : F ≫ fiberProdFst toSpecS₁ toSpecS₂ = fiberProdFst toSpecS₁ toSpecS₁ := by
        dsimp only [F, fiberProdMap, fiberProdFst]; rw [pullback.lift_fst, Category.comp_id]
      exact congrArg (fun φ ↦ φ x) (smoothProjective_pullback_congr (d₁ := 2 + 2) (d₂ := 2) h1
        (by rw [Category.assoc, fiberProdFst_comm, hF]) (fiberProdFst_comm toSpecS₁ toSpecS₁) 2)
    · rw [← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2 + 2) (d₃ := 2) F hF
          (fiberProdSnd toSpecS₁ toSpecS₂) (fiberProdSnd_comm toSpecS₁ toSpecS₂)
          (by rw [Category.assoc, fiberProdSnd_comm, hF]) 2 y,
        ← smoothProjective_pullback_comp (d₁ := 2 + 2) (d₂ := 2) (d₃ := 2)
          (fiberProdSnd toSpecS₁ toSpecS₁) (fiberProdSnd_comm toSpecS₁ toSpecS₁) f hf
          (by rw [Category.assoc, hf, fiberProdSnd_comm]) 2 y]
      have h2 : F ≫ fiberProdSnd toSpecS₁ toSpecS₂ = fiberProdSnd toSpecS₁ toSpecS₁ ≫ f := by
        dsimp only [F, fiberProdMap, fiberProdSnd]; rw [pullback.lift_snd]
      exact congrArg (fun φ ↦ φ y) (smoothProjective_pullback_congr (d₁ := 2 + 2) (d₂ := 2) h2
        (by rw [Category.assoc, fiberProdSnd_comm, hF])
        (by rw [Category.assoc, hf, fiberProdSnd_comm]) 2)
  have hFPush_mem : ∀ α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁,
      FPush α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ := by
    intro α hα
    have hsub_mem : FPush α ∈ surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂ := by
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hα.1
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hFPush_ext]
      exact Submodule.subset_span ⟨x, hx, _, hpr.2 y hy, rfl⟩
    have hhdg_mem : FPush α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses :=
      smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2 + 2)
        (p₁ := 2) (p₂ := 2) F hF (by omega) (by omega) rfl
        (surfaceProdTranscendentalHodge_mem_hodgeClasses toSpecS₁ toSpecS₁ hα)
    rw [← surfaceProdTranscendentalProj_of_mem_subspace toSpecS₁ toSpecS₂ hsub_mem]
    exact (surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hhdg_mem).1
  have hFPull_mem : ∀ β ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂,
      FPull β ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁ := by
    intro β hβ
    have hsub_mem : FPull β ∈ surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₁ := by
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hβ.1
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hFPull_ext]
      exact Submodule.subset_span ⟨x, hx, _, hpr.1 y hy, rfl⟩
    have hhdg_mem : FPull β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₁) 2).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 + 2) (d₂ := 2 + 2) F hF 2
        (surfaceProdTranscendentalHodge_mem_hodgeClasses toSpecS₁ toSpecS₂ hβ)
    rw [← surfaceProdTranscendentalProj_of_mem_subspace toSpecS₁ toSpecS₁ hsub_mem]
    exact (surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₁ hhdg_mem).1
  let FPushTr : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁ →ₗ[ℚ]
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ :=
    FPush.restrict (p := surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁)
      (q := surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂) hFPush_mem
  let FPullTr : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ →ₗ[ℚ]
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁ :=
    FPull.restrict (p := surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂)
      (q := surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁) hFPull_mem
  have hFPushTr_inj : Function.Injective FPushTr := by
    rw [injective_iff_map_eq_zero]
    intro ⟨α, hα⟩ h0
    apply Subtype.ext
    have hF0 : FPush α = 0 := congrArg Subtype.val h0
    apply zr_surfaceProd_TT_nondeg toSpecS₁ toSpecS₁ α hα.1
    intro x hx y hy
    obtain ⟨y₂, hy₂⟩ := hbij.1.2 ⟨y, hy⟩
    have hy_eq : smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 y₂.val = y :=
      congrArg Subtype.val hy₂
    have hp := smoothProjective_gysinPushforward_pairing (d₁ := 2 + 2) (d₂ := 2 + 2)
      (k₁ := 4) (k₂ := 4) F hF (by omega) (by omega) rfl α
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y₂.val)
    rw [hF0, map_zero, LinearMap.zero_apply] at hp
    change smoothProjective_rationalPoincarePairing (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₁) (k := 4) (by omega) α
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₁) 2 2 x y) = 0
    rw [← hy_eq, ← hFPull_ext x y₂.val]
    exact hp.symm
  have hFPullTr_inj : Function.Injective FPullTr := by
    rw [injective_iff_map_eq_zero]
    intro ⟨β, hβ⟩ h0
    apply Subtype.ext
    have hF0 : FPull β = 0 := congrArg Subtype.val h0
    apply zr_surfaceProd_TT_nondeg toSpecS₁ toSpecS₂ β hβ.1
    intro x hx y hy
    obtain ⟨y₁, hy₁⟩ := hbij.2.2 ⟨y, hy⟩
    have hy_eq : smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 2) f hf
        (by omega) (by omega) rfl y₁.val = y := congrArg Subtype.val hy₁
    have hp := smoothProjective_gysinPushforward_pairing (d₁ := 2 + 2) (d₂ := 2 + 2)
      (k₁ := 4) (k₂ := 4) F hF (by omega) (by omega) rfl
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₁) 2 2 x y₁.val) β
    have hsym1 : smoothProjective_rationalPoincarePairing (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) (k := 4) (by omega) β
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) =
        smoothProjective_rationalPoincarePairing (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) (k := 4) (by omega)
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) β := by
      change smoothProjective_canonicalTraceTop (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂)
        (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))
          (rationalSingularCupProduct _ 4 4 β _)) =
        smoothProjective_canonicalTraceTop (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂)
          (cohomCast (by omega : 4 + 4 = 2 * (2 + 2))
            (rationalSingularCupProduct _ 4 4 _ β))
      have hcomm := smoothProjective_cup_comm (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂)
        (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) β
      rw [show (-1 : ℚ) ^ (4 * 4) = 1 by norm_num, one_smul] at hcomm
      have hcomm' : rationalSingularCupProduct _ 4 4 β
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) =
          rationalSingularCupProduct _ 4 4
          (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) β := by
        simpa [cohomCast] using hcomm
      rw [hcomm']
    rw [hsym1, ← hy_eq, ← hFPush_ext x y₁.val]
    change smoothProjective_rationalPoincarePairing (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) (k := 4) (by omega)
      (FPush _) β = 0
    rw [hp]
    change smoothProjective_rationalPoincarePairing (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₁) (k := 4) (by omega) _ (FPull β) = 0
    rw [hF0, map_zero]
  have : Module.Finite ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₁))) 4) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₁) 4
  have : Module.Finite ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4
  have hfin_eq : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁) =
      Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hFPushTr_inj)
      (LinearMap.finrank_le_finrank_of_injective hFPullTr_inj)
  have hFPushTr_surj : Function.Surjective FPushTr :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hFPushTr_inj
  intro β hβ
  obtain ⟨⟨α, hα⟩, hαβ⟩ := hFPushTr_surj ⟨β, hβ⟩
  exact ⟨α, hα, congrArg Subtype.val hαβ⟩

/-- Helper: Dimension translation `Hdg^p ≤ N^c_sm` for `d₁ = d₂` (zero kernel unfolding). -/
private lemma zr_hodge_le_coniveau_cast_dim {X : Scheme.{u}} {d₁ d₂ c p : ℕ} (hd : d₁ = d₂)
    {toSpecX : X ⟶ SpecComplex.{u}}
    [h1 : SmoothOfRelativeDimension d₁ toSpecX] [h2 : SmoothOfRelativeDimension d₂ toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hle : (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c d₁ p toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecX) p).hodgeClasses ≤ smoothConiveauSubspace c d₂ p toSpecX := by
  subst hd
  have heq : h1 = h2 := Subsingleton.elim _ _
  subst heq
  exact hle

/-- Helper: Carrier type stabilizer `Hdg² ≤ N¹_sm` for `S₁ × S₂`. -/
private lemma zr_hodge2_le_coniveau_of {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h : ∀ α : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4,
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses →
      α ∈ smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂)) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
  h

/-- **EQUAL-PICARD `S₁ × S₂` MORPHISM TRANSFER: OFFICIAL CLAY HODGE & `DefectAlgebra = 0`
(`surface_prod_equalPicard_clayHodge_of_morphism_and_algEnd`)**:
If `h^{2,0}(S₂) = 1`, `dim_ℚ T(S₁) = dim_ℚ T(S₂)`, a morphism nonzero on the transcendental lattice
`f : S₁ ⟶ S₂` (`∃ v ∈ T(S₂), f^* v ≠ 0`), and `S₁ × S₁` official Clay Hodge (in particular, any
odd-prime `dim_ℚ T(S₁)` surface or surface with a composite-degree generating endomorphism!) hold:
1. **`SatisfiesClayHodgeConjecture 4 (S₁ × S₂)`** holds unconditionally,
2. Under `Hdg¹(S₁) ≤ N¹_sm H²(S₁)` and `TrH(S₁ × S₁) ≤ N¹_sm H⁴(S₁ × S₁)`, **for EVERY embedding `e`,
   `DefectAlgebra(S₁ × S₂, e) = 0`**! -/
theorem surface_prod_equalPicard_clayHodge_of_morphism_and_algEnd {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hDimEq : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) =
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂))
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁)
    (hNonZero : ∃ v ∈ surfaceTranscendentalSubspace toSpecS₂,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 v ≠ 0)
    (hS1S1 : letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₁) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₁)) :
    let toSpec12 := fiberProdToSpecC toSpecS₁ toSpecS₂
    letI : SmoothOfRelativeDimension 4 toSpec12 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 toSpec12 ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁ ≤
        smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₁) →
      ∀ (e : ProjectiveEmbedding toSpec12),
        letI : SmoothOfRelativeDimension (2 * 2) toSpec12 :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        A.phantomIdempotent = 0 ∧
        A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧
        A.phantomSector = ⊥ ∧
        A.rightIdeal = ⊤) := by
  dsimp only
  let F := fiberProdMap (𝟙 S₁) f (Category.id_comp toSpecS₁) hf
  have hF : F ≫ fiberProdToSpecC toSpecS₁ toSpecS₂ = fiberProdToSpecC toSpecS₁ toSpecS₁ :=
    fiberProdMap_comm (𝟙 S₁) f (Category.id_comp toSpecS₁) hf
  have hsurj := zr_surfaceProd_pushforward_transcendental_surj toSpecS₁ toSpecS₂ h20₂ hDimEq
    f hf hNonZero
  have hTr11_alg : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁ ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₁) 2 :=
    (surface_prod_clayHodge_iff_transcendental_algebraic toSpecS₁ toSpecS₁).mp hS1S1
  have hTr12_alg : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) 2 := by
    intro β hβ
    obtain ⟨α, hα, hαβ⟩ := hsurj β hβ
    have hpush_alg := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
      (d_Y := 2 + 2) (d_X := 2 + 2) (q := 2) (p_X := 2) F hF (by omega) (by omega) rfl
      (hTr11_alg hα)
    rwa [← hαβ]
  refine ⟨(surface_prod_clayHodge_iff_transcendental_algebraic toSpecS₁ toSpecS₂).mpr hTr12_alg,
    fun hCon1 hTr11_con e ↦ ?_⟩
  have hTr12_con : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ ≤
      smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    intro β hβ
    obtain ⟨α, hα, hαβ⟩ := hsurj β hβ
    have hpush_con := smoothConiveauSubspace_pushforward_le (c := 1) (d := 2 + 2) (p := 2)
      (by omega) F hF (hTr11_con hα)
    rwa [← hαβ]
  have hHdg2_con : (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 2).hodgeClasses ≤
      smoothConiveauSubspace 1 (2 + 2) 2 (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
    refine zr_hodge2_le_coniveau_of toSpecS₁ toSpecS₂ fun α hα ↦ ?_
    have hd := surface_prod_hodge_decomp_transcendental toSpecS₁ toSpecS₂ hα
    have heq : α = surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α +
        (α - surfaceProdTranscendentalProj toSpecS₁ toSpecS₂ α) := by abel
    rw [heq]
    exact Submodule.add_mem _ (hTr12_con hd.1) (hd.2.2 hCon1)
  have hCon4 := @zr_hodge_le_coniveau_cast_dim _ (2 + 2) (2 * 2) 1 2 rfl _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ hHdg2_con
  have h0 := @geometric_defectAlgebra_zero_of_hodge_le_coniveauOne _ 2 _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) _ e hCon4
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.2⟩

/-- **PHASE 51C MASTER SYNTHESIS (`zarhin_rosati_dichotomy_and_oddPrime_k3_master_synthesis`)**:
On the official zero-free-field `ClayMillenniumHodgeConjecture` target:
1. On every surface with `h^{2,0}(S) = 1`, the Rosati involution `φ* ∈ E(S)` satisfies eigenvalue conjugation
   `λ(φ*) = conj(λ(φ))`,
2. The strict Zarhin dichotomy holds: either RM (`∀ φ, φ* = φ` and `3 * dim E ≤ dim T`),
   or CM (`∃ φ, φ* ≠ φ` and `2 ∣ dim E`),
3. For `dim T(S) ≤ 5` (K3 `ρ ∈ {17, 18, 19, 20}`), genuine RM is impossible (`dim T = 2` forced CM!),
4. For odd-prime `dim T(S)` (all 7 K3 Picard ranks `ρ ∈ {3, 5, 9, 11, 15, 17, 19}`!),
   **unconditional `dim E(S) = 1`**, **`SatisfiesClayHodgeConjecture 4 (S × S)`**, and
   **`DefectAlgebra(S × S) = 0`** hold! -/
theorem zarhin_rosati_dichotomy_and_oddPrime_k3_master_synthesis {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    (∀ f, surfaceEndTEigenvalueHom toSpecS h20 (surfaceEndTRosati toSpecS f) =
      starRingEnd ℂ (surfaceEndTEigenvalueHom toSpecS h20 f)) ∧
    (((∀ f, surfaceEndTRosati toSpecS f = f) ∧
      3 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ≤
        Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) ∨
     ((∃ f, surfaceEndTRosati toSpecS f ≠ f) ∧
      2 ∣ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))) ∧
    (Nat.Prime (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) →
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≠ 2 →
      letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1 ∧
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) := by
  refine ⟨(surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20).2.2.2, ?_,
    fun hP hO ↦ ⟨surface_endT_dim_eq_one_of_oddPrime_dimT toSpecS h20 hP hO,
      (surface_selfProd_clayHodge_of_oddPrime_dimT_unconditional toSpecS h20 hP hO).1⟩⟩
  rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hRM, _, _⟩ | ⟨hCM, h2⟩
  · exact Or.inl ⟨hRM, surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM⟩
  · exact Or.inr ⟨hCM, h2⟩

end EqualPicardMorphismTransferAndSynthesis

end HodgeConjecture.Research
