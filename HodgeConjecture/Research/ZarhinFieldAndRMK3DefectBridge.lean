/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.TranscendentalSimplicityK3AndSurfaceProducts
public import HodgeConjecture.Research.K3CMvsRM
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Phase 49B: Official Clay Zarhin Field Theorem, Prime-Degree `S × S` & RM K3 `DefectAlgebra` Wall

This standalone module, **without defining any new `structure`** (`0 structure`, `0 sorry`, `0 admit`,
`0 axiom`, `0 opaque`), combines Phase 47D's official Clay transcendental simplicity engine
(`surface_transcendental_simple_of_h20_eq_one`), the `K3CMvsRM` Rosati/Cayley dichotomy, and
Phase 48C's cross-sector mixer theory (`GeometricBridgeAndKunnethMixing`):

1. **Section 1 — Official Clay Zarhin Field Theorem (`End_HS(T(S))`)**:
   - `surface_endT_eigenvalueHom_injective`: For every smooth complex projective surface
     `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`, the `H^{2,0}(S)` eigenvalue map
     `λ : End_HS(T(S)) →ₐ[ℚ] ℂ` is injective.
   - `surface_endT_field_and_comm_of_h20_eq_one`: The official Clay algebra `E(S) := End_HS(T(S))`
     is commutative, is a field (`∀ f ≠ 0, ∃ g, f * g = 1 ∧ g * f = 1`), and satisfies the
     divisibility `dim_ℚ E(S) ∣ dim_ℚ T(S)`.
   - `surface_endT_subalgebra_finrank_dvd`: Every `ℚ`-subalgebra `A ≤ E(S)` is inverse-closed
     and satisfies `dim_ℚ A ∣ dim_ℚ E(S)`.
   - `surface_transcendentalHodge_finrank_le_endT_finrank`: The Poincaré correspondence action
     injectively embeds the subspace `TrH(S × S) := (T(S) ⊠ T(S)) ∩ Hdg²(S × S)` into `E(S)`,
     hence `dim_ℚ TrH(S × S) ≤ dim_ℚ E(S)`.

2. **Section 2 — Prime-Degree Equal-Picard `S × S` Unconditional Clay Hodge & `DefectAlgebra = 0`**:
   - `surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor`: If `dim_ℂ H^{2,0}(S) = 1`,
     `Nat.Prime (dim_ℚ E(S))` (`p = 2, 3, 5, 7, ...`, arbitrary `dim_ℚ T(S)`!), and there exists a
     single morphism `σ : S ⟶ S` that is non-scalar on `T(S)`, then `S × S` unconditionally
     satisfies full 4-fold Clay Hodge, `H^{4,0} ≠ ⊥`, `¬ HasCohomologicalDiagonalDecomposition`,
     and (under `Hdg¹(S) ≤ N¹_sm`) `DefectAlgebra(S × S, e) = 0`!
   - `surface_selfProd_clayHodge_of_prime_endT_and_alg_subalgebra`: General algebraic subalgebra
     version (`A ≤ E(S)` in the image of algebraic correspondences and `1 < dim_ℚ A`).
   - `primeEndT_surface_selfProd_hodgeTate_and_blowupChain_clayHodge`: All `S × S × T_HT`,
     `T_HT × (S × S)` higher-dimensional lifts, blowup chains, and `ClayHodgeCenter`!

3. **Section 3 — CM Buskin–Cayley vs. RM Pure Central Phantom & Non-Commutative Ambient Necessity**:
   - `cm_hodgeEnd_isometry_subalgebra_defect_zero`: Under CM K3 (`α₀† = -α₀`), every subalgebra
     containing the Buskin isometries is full (`A = ⊤`) and gives `ConiveauStarAlgebra` defect = 0!
   - `rm_isometry_collapse_and_commutative_pure_central_phantom`: In every commutative
     `ConiveauStarAlgebra` (in particular over the Zarhin field `E(S)`!), `e_br = 0`, `z_Ph = e_Ph`,
     `peirce12 = ⊥` — all phantom is 100% pure central; in the RM case, isometries collapse to `{±1}`!
   - `commutative_phantom_escape_forces_noncomm_ambient_mixer`: **ORIGINAL PHASE 49B THEOREM**:
     Under any `IsConiveauStarHom A B f` from a commutative `ConiveauStarAlgebra A` (e.g. RM K3
     Zarhin field `E(S)`) into any ambient `B` (`e_con(B) * zB = 0`), the escape of the central
     phantom (`z_Ph(B) * zB ≠ zB`, equivalently `e_br(B) * zB ≠ 0`) **NECESSARILY** requires both
     the existence of a cross-sector mixer `T` and that **`B.hdgSub` IS NON-COMMUTATIVE**
     (`∃ x y : B.hdgSub, x * y ≠ y * x`)!
   - `zarhin_field_and_rm_k3_defect_master_synthesis`: Phase 49B master synthesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeConjecture HodgeConjecture.Cohomology
  HodgeConjecture.Cycles HodgeConjecture.Statement HodgeConjecture.DefectAlgebra
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Official Clay Zarhin Field Theorem (`End_HS(T(S))`) ===

section OfficialClayZarhinField

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]

/-- Helper: Basic properties of the `NS(S)` and `T(S)` projections on `H²(S, ℚ)`. -/
lemma zf_proj_props :
    let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
    let NS : Submodule ℚ H2 :=
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses
    let T := surfaceTranscendentalSubspace toSpecS
    (∀ x, surfaceNSProj toSpecS x ∈ NS) ∧
    (∀ x, surfaceTranscendentalProj toSpecS x ∈ T) ∧
    (∀ x ∈ T, surfaceTranscendentalProj toSpecS x = x) ∧
    (∀ x ∈ NS, surfaceTranscendentalProj toSpecS x = 0) ∧
    (∀ x, surfaceNSProj toSpecS x + surfaceTranscendentalProj toSpecS x = x) := by
  intro H2 NS T
  let hc : IsCompl NS T := surface_H2_isCompl_ns_transcendental toSpecS
  have h1 : ∀ x, surfaceNSProj toSpecS x ∈ NS := fun x ↦ (Submodule.projectionOnto NS T hc x).prop
  have h2 : ∀ x, surfaceTranscendentalProj toSpecS x ∈ T := fun x ↦
    (Submodule.projectionOnto T NS hc.symm x).prop
  have h3 : ∀ x ∈ T, surfaceTranscendentalProj toSpecS x = x := fun x hx ↦ by
    change (Submodule.projectionOnto T NS hc.symm x).val = x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc.symm ⟨x, hx⟩)
  have h4 : ∀ x ∈ NS, surfaceTranscendentalProj toSpecS x = 0 := fun x hx ↦ by
    change (Submodule.projectionOnto T NS hc.symm x).val = 0
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hc.symm ⟨x, hx⟩)
  have h5 : ∀ x, surfaceNSProj toSpecS x + surfaceTranscendentalProj toSpecS x = x := by
    let f : H2 →ₗ[ℚ] H2 := surfaceNSProj toSpecS + surfaceTranscendentalProj toSpecS
    have hNS_le : NS ≤ LinearMap.eqLocus f LinearMap.id := fun u hu ↦ by
      change surfaceNSProj toSpecS u + surfaceTranscendentalProj toSpecS u = u
      have hNS : surfaceNSProj toSpecS u = u := by
        change (Submodule.projectionOnto NS T hc u).val = u
        exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨u, hu⟩)
      rw [hNS, h4 u hu, add_zero]
    have hT_le : T ≤ LinearMap.eqLocus f LinearMap.id := fun v hv ↦ by
      change surfaceNSProj toSpecS v + surfaceTranscendentalProj toSpecS v = v
      have hNS0 : surfaceNSProj toSpecS v = 0 := by
        change (Submodule.projectionOnto NS T hc v).val = 0
        exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hc ⟨v, hv⟩)
      rw [hNS0, h3 v hv, zero_add]
    have htop : (⊤ : Submodule ℚ H2) ≤ LinearMap.eqLocus f LinearMap.id := by
      rw [← hc.codisjoint.eq_top]
      exact sup_le hNS_le hT_le
    intro x
    exact htop (Submodule.mem_top (x := x))
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Helper: Complex Poincaré pairing `H²(S, ℂ) × H²(S, ℂ) → ℂ` on the surface. -/
private def zfComplexPoincare :
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) →ₗ[ℂ]
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) →ₗ[ℂ]
    ℂ :=
  let trC : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 4) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ TensorProduct.rid ℚ ℂ
        (LinearMap.baseChange ℂ
          (smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)) z)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c z ↦ by
        rw [map_smul]
        induction LinearMap.baseChange ℂ
            (smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)) z using
            TensorProduct.inductionOn with
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
        | tmul d q =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.rid_tmul,
            TensorProduct.rid_tmul, Rat.smul_def, Rat.smul_def, RingHom.id_apply, smul_eq_mul]
          ring }
  (LinearMap.llcomp ℂ _ _ _ trC).comp
    (complexSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2)

private lemma zfComplexPoincare_tmul (c₁ c₂ : ℂ)
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    zfComplexPoincare toSpecS (c₁ ⊗ₜ[ℚ] u) (c₂ ⊗ₜ[ℚ] v) =
      c₁ * c₂ * ((smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) u v : ℚ) : ℂ) := by
  dsimp only [zfComplexPoincare, LinearMap.comp_apply, LinearMap.llcomp_apply]
  rw [complexSingularCupProduct_tmul]
  change TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ
    (smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS))
    ((c₁ * c₂) ⊗ₜ[ℚ] rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 u v)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, Rat.smul_def, mul_comm]
  rfl

private lemma zf_rationalPoincare_symm
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2) (by omega)
      u v =
    smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2) (by omega)
      v u := by
  change smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
      (cohomCast (by omega : 2 + 2 = 2 * 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 u v)) =
    smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS)
      (cohomCast (by omega : 2 + 2 = 2 * 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 v u))
  congr 1
  have hc := smoothProjective_cup_comm (d := 2) (toSpecC := toSpecS) u v
  have hpow : (-1 : ℚ) ^ (2 * 2) = 1 := by norm_num
  rw [hpow, one_smul] at hc
  have h1 := congrArg (cohomCast (by omega : 2 + 2 = 2 * 2)) hc
  rw [cohomCast_comp] at h1
  exact h1.symm

private lemma zfComplexPoincare_eq_zero_of_ne {r₁ r₂ : ℤ} (hsum : r₁ + r₂ ≠ 2)
    {x y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r₁)
    (hy : y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r₂) :
    zfComplexPoincare toSpecS x y = 0 := by
  let H2 := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  have hneg : ∀ q : ℤ, q < 0 → H2.hodgePiece q = ⊥ := fun q hq ↦ by
    dsimp only [H2, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
  have hgt : ∀ q : ℤ, 2 < q → H2.hodgePiece q = ⊥ := fun q hq ↦ by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hzc := H2.hodgeSymmetry q z hz
    have hzc0 : complexificationConj H2.carrier z = 0 :=
      (Submodule.mem_bot ℂ).mp (hneg ((2 : ℕ) - q) (by omega) ▸ hzc)
    have h1 := congrArg (complexificationConj H2.carrier) hzc0
    rw [complexificationConj_involutive, map_zero] at h1
    exact (Submodule.mem_bot ℂ).mpr h1
  by_cases hr₁ : r₁ < 0 ∨ 2 < r₁
  · have hx0 : x = 0 := by
      rcases hr₁ with hlt | hgt'
      · exact (Submodule.mem_bot ℂ).mp (hneg r₁ hlt ▸ hx)
      · exact (Submodule.mem_bot ℂ).mp (hgt r₁ hgt' ▸ hx)
    rw [hx0, map_zero, LinearMap.zero_apply]
  by_cases hr₂ : r₂ < 0 ∨ 2 < r₂
  · have hy0 : y = 0 := by
      rcases hr₂ with hlt | hgt'
      · exact (Submodule.mem_bot ℂ).mp (hneg r₂ hlt ▸ hy)
      · exact (Submodule.mem_bot ℂ).mp (hgt r₂ hgt' ▸ hy)
    rw [hy0, map_zero]
  push Not at hr₁ hr₂
  let p₁ : ℕ := r₁.toNat
  let p₂ : ℕ := r₂.toNat
  have hp₁ : (p₁ : ℤ) = r₁ := Int.toNat_of_nonneg hr₁.1
  have hp₂ : (p₂ : ℤ) = r₂ := Int.toNat_of_nonneg hr₂.1
  let := smoothProjectiveChartedSpace 2 toSpecS
  let := smoothProjectiveIsManifold 2 toSpecS
  have hcup := canonicalHodgePiece_cup_mem
    (smoothProjective_kahlerMetric (d := 2) (toSpecC := toSpecS))
    (by omega : p₁ ≤ 2) (by omega : p₂ ≤ 2)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
    (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
    (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 2)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 4)
    (smoothProjective_singularToSmoothSingular_bijective (d := 2) (toSpecC := toSpecS) 4)
    (hp₁.symm ▸ hx) (hp₂.symm ▸ hy)
  have hbot4 : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      4).hodgePiece ((p₁ + p₂ : ℕ) : ℤ) = ⊥ :=
    smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 2) (k := 4) (r := p₁ + p₂)
      (toSpecZ := toSpecS) (by omega)
  have hcup0 : complexSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 x y = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot4 ▸ hcup)
  dsimp only [zfComplexPoincare, LinearMap.comp_apply, LinearMap.llcomp_apply]
  rw [hcup0, map_zero]

private lemma zfComplexPoincare_nondegenerate
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)}
    (hx : ∀ y, zfComplexPoincare toSpecS x y = 0) :
    x = 0 := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
  have : Module.Finite ℚ H2 :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  let b := Module.finBasis ℚ H2
  have hexp : ∀ z : Complexification H2,
      z = ∑ i, (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) z)) ⊗ₜ[ℚ] b i := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_add, TensorProduct.add_tmul]
    | tmul c u =>
      conv_lhs => rw [← b.sum_repr u]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c ⊗ₜ[ℚ] ((b.coord i u) • b i) =
        (TensorProduct.rid ℚ ℂ (c ⊗ₜ[ℚ] b.coord i u)) ⊗ₜ[ℚ] b i
      rw [TensorProduct.tmul_smul, TensorProduct.rid_tmul, TensorProduct.smul_tmul']
  let c : Fin (Module.finrank ℚ H2) → ℂ := fun i ↦
    TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)
  have hx_sum : x = ∑ i, c i ⊗ₜ[ℚ] b i := hexp x
  let P := smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
    (by omega)
  have hP_bij : Function.Bijective P := by
    have hinj : Function.Injective P := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      exact smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
        (k := 2) (by omega) (hu.trans (map_zero _).symm)
    have hfr : Module.finrank ℚ H2 = Module.finrank ℚ (Module.Dual ℚ H2) :=
      (Subspace.dual_finrank_eq (K := ℚ) (V := H2)).symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
  rw [hx_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨vj, hvj⟩ := hP_bij.2 (b.coord j)
  have h0 := hx (complexificationMap H2 vj)
  rw [hx_sum, map_sum, LinearMap.sum_apply] at h0
  have hterm : ∀ i, zfComplexPoincare toSpecS (c i ⊗ₜ[ℚ] b i)
      (complexificationMap H2 vj) = if i = j then c i else 0 := fun i ↦ by
    change zfComplexPoincare toSpecS (c i ⊗ₜ[ℚ] b i) ((1 : ℂ) ⊗ₜ[ℚ] vj) = _
    rw [zfComplexPoincare_tmul, mul_one]
    have hPij : P (b i) vj = if i = j then 1 else 0 := by
      rw [zf_rationalPoincare_symm toSpecS (b i) vj]
      change P vj (b i) = _
      rw [hvj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    change c i * ((P (b i) vj : ℚ) : ℂ) = _
    rw [hPij]
    split_ifs <;> simp
  simp_rw [hterm] at h0
  rw [Finset.sum_ite_eq' Finset.univ j c] at h0
  simp only [Finset.mem_univ, ↓reduceIte] at h0
  rw [h0, TensorProduct.zero_tmul]

private lemma zf_H2_decomp_three
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
    ∃ (z₂ z₁ z₀ :
        Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      z₂ ∈ H.hodgePiece 2 ∧ z₁ ∈ H.hodgePiece 1 ∧ z₀ ∈ H.hodgePiece 0 ∧
      z = z₂ + z₁ + z₀ := by
  intro H
  have hneg : ∀ q : ℤ, q < 0 → H.hodgePiece q = ⊥ := fun q hq ↦ by
    dsimp only [H, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ q by omega, ↓reduceIte]; rfl
  have hgt : ∀ q : ℤ, 2 < q → H.hodgePiece q = ⊥ := fun q hq ↦ by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hzc := H.hodgeSymmetry q u hu
    have hzc0 : complexificationConj H.carrier u = 0 :=
      (Submodule.mem_bot ℂ).mp (hneg ((2 : ℕ) - q) (by omega) ▸ hzc)
    have h1 := congrArg (complexificationConj H.carrier) hzc0
    rw [complexificationConj_involutive, map_zero] at h1
    exact (Submodule.mem_bot ℂ).mpr h1
  have htop : H.hodgePiece 2 ⊔ H.hodgePiece 1 ⊔ H.hodgePiece 0 = ⊤ := by
    have hi := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      H.isInternal).2
    rw [eq_top_iff, ← hi]
    refine iSup_le fun r ↦ ?_
    by_cases h2 : r = 2
    · subst h2; exact le_trans le_sup_left le_sup_left
    by_cases h1 : r = 1
    · subst h1; exact le_trans le_sup_right le_sup_left
    by_cases h0 : r = 0
    · subst h0; exact le_sup_right
    · by_cases hlt : r < 0
      · rw [hneg r hlt]; exact bot_le
      · rw [hgt r (by omega)]; exact bot_le
  let z' : Complexification H.carrier := z
  have hz : z' ∈ H.hodgePiece 2 ⊔ H.hodgePiece 1 ⊔ H.hodgePiece 0 := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hz with ⟨z₂₁, hz₂₁, z₀, hz₀, heq1⟩
  rcases Submodule.mem_sup.mp hz₂₁ with ⟨z₂, hz₂, z₁, hz₁, heq2⟩
  refine ⟨z₂, z₁, z₀, hz₂, hz₁, hz₀, ?_⟩
  exact heq1.symm.trans (congrArg (· + z₀) heq2.symm)

private lemma zf_proj_preserves_hodgePiece (r : ℤ)
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r) :
    LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r ∧
    LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r := by
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  have hp := zf_proj_props toSpecS
  have hsum_all : ∀ w : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) w +
      LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      calc (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b) +
            (LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b)
          = (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a) +
            (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b) := by abel
        _ = a + b := by rw [ha, hb]
    | tmul c u =>
      change c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u) +
        c ⊗ₜ[ℚ] (surfaceTranscendentalProj toSpecS u) = c ⊗ₜ[ℚ] u
      rw [← TensorProduct.tmul_add, hp.2.2.2.2]
  have hsum := hsum_all z
  have hzN_h1 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z ∈ H.hodgePiece 1 := by
    have hall : ∀ w : Complexification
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
    exact hall z
  by_cases hr : r = 1
  · subst hr
    have hzT_h1 :
        LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z ∈ H.hodgePiece 1 := by
      have heq : LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z =
          z - LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z := eq_sub_of_add_eq' hsum
      rw [heq]; exact Submodule.sub_mem _ hz hzN_h1
    exact ⟨hzN_h1, hzT_h1⟩
  · have hzN0 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z = 0 := by
      apply zfComplexPoincare_nondegenerate toSpecS
      intro y
      have hT_orth_NS : ∀ w : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
          ∀ (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
          v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
            (toSpecC := toSpecS) 1).hodgeClasses →
          zfComplexPoincare toSpecS (LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w)
            (complexificationMap _ v) = 0 := by
        intro w v hv
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
        | tmul c u =>
          change zfComplexPoincare toSpecS (c ⊗ₜ[ℚ] (surfaceTranscendentalProj toSpecS u))
            ((1 : ℂ) ⊗ₜ[ℚ] v) = 0
          rw [zfComplexPoincare_tmul, hp.2.1 u v hv, Rat.cast_zero, mul_zero]
      have hN_orth_T : ∀ w : Complexification
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
          ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
          zfComplexPoincare toSpecS (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) w)
            (complexificationMap _ v) = 0 := by
        intro w v hv
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
        | tmul c u =>
          change zfComplexPoincare toSpecS (c ⊗ₜ[ℚ] (surfaceNSProj toSpecS u))
            ((1 : ℂ) ⊗ₜ[ℚ] v) = 0
          rw [zfComplexPoincare_tmul, zf_rationalPoincare_symm toSpecS, hv _ (hp.1 u),
            Rat.cast_zero, mul_zero]
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | tmul c v =>
        have hv_add : surfaceNSProj toSpecS v + surfaceTranscendentalProj toSpecS v = v :=
          hp.2.2.2.2 v
        rw [← hv_add, TensorProduct.tmul_add, map_add]
        have hsm : ∀ (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
            c ⊗ₜ[ℚ] u = c • complexificationMap _ u := fun u ↦ by
          change c ⊗ₜ[ℚ] u = c • ((1 : ℂ) ⊗ₜ[ℚ] u)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm (surfaceNSProj toSpecS v), hsm (surfaceTranscendentalProj toSpecS v),
          map_smul, map_smul, hN_orth_T z _ (hp.2.1 v), smul_zero, add_zero]
        have hz_orth : zfComplexPoincare toSpecS z
            (complexificationMap _ (surfaceNSProj toSpecS v)) = 0 :=
          zfComplexPoincare_eq_zero_of_ne toSpecS (by omega : r + 1 ≠ 2) hz (hp.1 v)
        rw [← hsum, map_add, LinearMap.add_apply, hT_orth_NS z _ (hp.1 v), add_zero] at hz_orth
        rw [hz_orth, smul_zero]
    rw [hzN0]
    have hzT : LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z = z := by
      rwa [hzN0, zero_add] at hsum
    rw [hzT]
    exact ⟨Submodule.zero_mem _, hz⟩

/-- Canonical extension `fExt : End_ℚ(H²(S, ℚ))` of any linear endomorphism on `T(S)` to
`H²(S, ℚ)` by setting it to `0` on `NS(S)`. -/
def surfaceTranscendentalEndExt
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :
    Module.End ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
  (surfaceTranscendentalSubspace toSpecS).subtype.comp
    (f.comp (Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses
      (surface_H2_isCompl_ns_transcendental toSpecS).symm))

lemma surfaceTranscendentalEndExt_apply_mem
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS))
    (v : surfaceTranscendentalSubspace toSpecS) :
    surfaceTranscendentalEndExt toSpecS f v.val = (f v).val := by
  dsimp only [surfaceTranscendentalEndExt, LinearMap.comp_apply, Submodule.coe_subtype]
  have h := Submodule.projectionOnto_apply_left
    (surface_H2_isCompl_ns_transcendental toSpecS).symm v
  change (f (Submodule.projectionOnto _ _ _ v.val)).val = (f v).val
  rw [h]

lemma surfaceTranscendentalEndExt_one :
    surfaceTranscendentalEndExt toSpecS 1 = surfaceTranscendentalProj toSpecS := rfl

lemma surfaceTranscendentalEndExt_mul
    (f g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :
    surfaceTranscendentalEndExt toSpecS (f * g) =
      surfaceTranscendentalEndExt toSpecS f * surfaceTranscendentalEndExt toSpecS g := by
  apply LinearMap.ext; intro x
  change (f (g (Submodule.projectionOnto _ _ _ x))).val =
    (f (Submodule.projectionOnto _ _ _ (g (Submodule.projectionOnto _ _ _ x)).val)).val
  have h := Submodule.projectionOnto_apply_left
    (surface_H2_isCompl_ns_transcendental toSpecS).symm
    (g (Submodule.projectionOnto _ _
      (surface_H2_isCompl_ns_transcendental toSpecS).symm x))
  change (f (g (Submodule.projectionOnto _ _ _ x))).val =
    (f (Submodule.projectionOnto _ _ _ _)).val
  rw [h]

lemma surfaceTranscendentalEndExt_add
    (f g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :
    surfaceTranscendentalEndExt toSpecS (f + g) =
      surfaceTranscendentalEndExt toSpecS f + surfaceTranscendentalEndExt toSpecS g := by
  apply LinearMap.ext; intro x; rfl

lemma surfaceTranscendentalEndExt_smul (q : ℚ)
    (f : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :
    surfaceTranscendentalEndExt toSpecS (q • f) = q • surfaceTranscendentalEndExt toSpecS f := by
  apply LinearMap.ext; intro x; rfl

/-- **OFFICIAL CLAY TRANSCENDENTAL HODGE ENDOMORPHISM ALGEBRA (`surfaceTranscendentalHodgeEndAlg`)**:
The subalgebra `E(S) := End_HS(T(S)) ≤ End_ℚ(T(S))` of all `ℚ`-endomorphisms on `T(S)`
preserving the Hodge components `H²(S, ℂ) = H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}` (`0 structure`). -/
def surfaceTranscendentalHodgeEndAlg :
    Subalgebra ℚ (Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) where
  carrier := { f | ∀ (r : ℤ)
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
    z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece r →
    LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f) z ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2).hodgePiece r }
  one_mem' r z hz := by
    rw [surfaceTranscendentalEndExt_one]
    exact (zf_proj_preserves_hodgePiece toSpecS r z hz).2
  mul_mem' {f g} hf hg r z hz := by
    rw [surfaceTranscendentalEndExt_mul]
    have hcomp : LinearMap.baseChange ℂ
        (surfaceTranscendentalEndExt toSpecS f * surfaceTranscendentalEndExt toSpecS g) z =
        LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f)
          (LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g) z) := by
      change LinearMap.baseChange ℂ ((surfaceTranscendentalEndExt toSpecS f).comp
        (surfaceTranscendentalEndExt toSpecS g)) z = _
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    rw [hcomp]
    exact hf r _ (hg r z hz)
  zero_mem' r z _ := by
    have hz0 : surfaceTranscendentalEndExt toSpecS 0 = 0 := by apply LinearMap.ext; intro x; rfl
    rw [hz0, LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  add_mem' {f g} hf hg r z hz := by
    rw [surfaceTranscendentalEndExt_add, LinearMap.baseChange_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hf r z hz) (hg r z hz)
  algebraMap_mem' q r z hz := by
    rw [Algebra.algebraMap_eq_smul_one, surfaceTranscendentalEndExt_smul,
      surfaceTranscendentalEndExt_one]
    have hsm : ∀ w : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
        LinearMap.baseChange ℂ (q • surfaceTranscendentalProj toSpecS) w =
          (q : ℂ) • LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb]
      | tmul c u =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def,
          TensorProduct.smul_tmul', smul_eq_mul]
    rw [hsm]
    exact Submodule.smul_mem _ _ (zf_proj_preserves_hodgePiece toSpecS r z hz).2

private lemma zf_h20_ne_bot (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1) :
    (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2 ≠ ⊥ := by
  intro hb; rw [hb, finrank_bot] at h20; omega

private lemma zf_h20_le_T_complex (z : Complexification
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hz : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) :
    z ∈ LinearMap.range (LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype) ∧
    LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z = z := by
  have hp := zf_proj_props toSpecS
  have hpr := zf_proj_preserves_hodgePiece toSpecS 2 z hz
  have hN0 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z = 0 := by
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
    have hN1 : LinearMap.baseChange ℂ (surfaceNSProj toSpecS) z ∈ H.hodgePiece 1 := by
      have hall : ∀ w : Complexification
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
      exact hall z
    exact Submodule.disjoint_def.mp
      (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        H.isInternal).1.pairwiseDisjoint (by decide : (1 : ℤ) ≠ 2)) _ hN1 hpr.1
  have hsum_all : ∀ w : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      LinearMap.baseChange ℂ (surfaceNSProj toSpecS) w +
      LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      calc (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b) +
            (LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b)
          = (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) a +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) a) +
            (LinearMap.baseChange ℂ (surfaceNSProj toSpecS) b +
              LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) b) := by abel
        _ = a + b := by rw [ha, hb]
    | tmul c u =>
      change c ⊗ₜ[ℚ] _ + c ⊗ₜ[ℚ] _ = c ⊗ₜ[ℚ] u
      rw [← TensorProduct.tmul_add, hp.2.2.2.2]
  have hsum := hsum_all z
  have hfix : LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) z = z := by
    rwa [hN0, zero_add] at hsum
  refine ⟨?_, hfix⟩
  let pT_onto := Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1).hodgeClasses
    (surface_H2_isCompl_ns_transcendental toSpecS).symm
  have hcomp : surfaceTranscendentalProj toSpecS =
      (surfaceTranscendentalSubspace toSpecS).subtype.comp pT_onto := rfl
  refine ⟨LinearMap.baseChange ℂ pT_onto z, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← hcomp, hfix]

/-- Eigenvalue algebra homomorphism `E(S) →ₐ[ℚ] ℂ` (`f ↦ λ(f)`) under `dim_ℂ H^{2,0}(S) = 1`. -/
def surfaceEndTEigenvalueHom (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1) :
    surfaceTranscendentalHodgeEndAlg toSpecS →ₐ[ℚ] ℂ := by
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
  have hgen : ∀ z ∈ hp2, ∃ c : ℂ, z = c • ω := fun z hz ↦ by
    have hm : (⟨z, hz⟩ : hp2) ∈ Submodule.span ℂ ({(⟨ω, hω_mem⟩ : hp2)} : Set hp2) := by
      rw [hSω_top]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hlam : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS,
      ∃ c : ℂ, LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val) ω = c • ω :=
    fun f ↦ hgen _ (f.prop 2 ω hω_mem)
  let lam : surfaceTranscendentalHodgeEndAlg toSpecS → ℂ := fun f ↦ Classical.choose (hlam f)
  have hlam_spec : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS,
      LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val) ω = lam f • ω :=
    fun f ↦ Classical.choose_spec (hlam f)
  have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • ω = c₂ • ω → c₁ = c₂ := fun {c₁ c₂} h ↦ by
    have hsub : (c₁ - c₂) • ω = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hω_ne)
  exact
    { toFun := lam
      map_one' := hsmul_inj (by
        rw [← hlam_spec 1, one_smul]
        change LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS 1) ω = ω
        rw [surfaceTranscendentalEndExt_one]
        exact (zf_h20_le_T_complex toSpecS ω hω_mem).2)
      map_mul' := fun f g ↦ hsmul_inj (by
        rw [← hlam_spec (f * g), mul_smul, ← hlam_spec g]
        change LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS (f.val * g.val)) ω = _
        rw [surfaceTranscendentalEndExt_mul]
        have hcomp : LinearMap.baseChange ℂ
            (surfaceTranscendentalEndExt toSpecS f.val *
              surfaceTranscendentalEndExt toSpecS g.val) ω =
            LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val)
              (LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS g.val) ω) := by
          change LinearMap.baseChange ℂ ((surfaceTranscendentalEndExt toSpecS f.val).comp
            (surfaceTranscendentalEndExt toSpecS g.val)) ω = _
          rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
        rw [hcomp, hlam_spec g, map_smul, hlam_spec f, smul_comm])
      map_zero' := hsmul_inj (by
        rw [← hlam_spec 0, zero_smul]
        change LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS 0) ω = 0
        have hz0 : surfaceTranscendentalEndExt toSpecS 0 = 0 := by
          apply LinearMap.ext; intro x; rfl
        rw [hz0, LinearMap.baseChange_zero, LinearMap.zero_apply])
      map_add' := fun f g ↦ hsmul_inj (by
        rw [← hlam_spec (f + g), add_smul, ← hlam_spec f, ← hlam_spec g]
        change LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS (f.val + g.val)) ω = _
        rw [surfaceTranscendentalEndExt_add, LinearMap.baseChange_add, LinearMap.add_apply])
      commutes' := fun q ↦ hsmul_inj (by
        rw [← hlam_spec (algebraMap ℚ _ q)]
        change LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS
          (q • (1 : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)))) ω = (q : ℂ) • ω
        rw [surfaceTranscendentalEndExt_smul, surfaceTranscendentalEndExt_one]
        have hsm : ∀ w : Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
            LinearMap.baseChange ℂ (q • surfaceTranscendentalProj toSpecS) w =
              (q : ℂ) • LinearMap.baseChange ℂ (surfaceTranscendentalProj toSpecS) w := fun w ↦ by
          induction w using TensorProduct.inductionOn with
          | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb]
          | tmul c u =>
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def,
              TensorProduct.smul_tmul', smul_eq_mul]
        rw [hsm ω, (zf_h20_le_T_complex toSpecS ω hω_mem).2]) }

private lemma surfaceEndTEigenvalueHom_apply_h20 (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1)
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

private lemma zf_ker_hodge_split (f : surfaceTranscendentalHodgeEndAlg toSpecS) :
    let T := surfaceTranscendentalSubspace toSpecS
    let fExt := surfaceTranscendentalEndExt toSpecS f.val
    let K := T ⊓ LinearMap.ker fExt
    let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
    let KC := LinearMap.range (LinearMap.baseChange ℂ K.subtype)
    (∀ z, z ∈ KC ↔
      z ∈ LinearMap.range (LinearMap.baseChange ℂ T.subtype) ∧
      LinearMap.baseChange ℂ fExt z = 0) ∧
    KC ≤ (KC ⊓ H.hodgePiece 2) ⊔ (KC ⊓ H.hodgePiece 1) ⊔ (KC ⊓ H.hodgePiece 0) := by
  intro T fExt K H KC
  have hKC_eq : ∀ z : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      z ∈ KC ↔
      z ∈ LinearMap.range (LinearMap.baseChange ℂ T.subtype) ∧
      LinearMap.baseChange ℂ fExt z = 0 := by
    intro z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        | tmul c u =>
          rw [LinearMap.baseChange_tmul]
          exact ⟨c ⊗ₜ[ℚ] ⟨u.val, u.prop.1⟩, by rw [LinearMap.baseChange_tmul]; rfl⟩
      · induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
        | tmul c u =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          change c ⊗ₜ[ℚ] fExt u.val = 0
          rw [LinearMap.mem_ker.mp u.prop.2, TensorProduct.tmul_zero]
    · rintro ⟨hzT, hfz⟩
      have : Module.Finite ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
        smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
      let K' : Submodule ℚ T := K.comap T.subtype
      obtain ⟨L', hKL'⟩ := Submodule.exists_isCompl K'
      rcases hzT with ⟨u, rfl⟩
      let pK := Submodule.projectionOnto K' L' hKL'
      let pL := Submodule.projectionOnto L' K' hKL'.symm
      have hu_eq : ∀ w : Complexification T,
          w = LinearMap.baseChange ℂ (K'.subtype.comp pK) w +
            LinearMap.baseChange ℂ (L'.subtype.comp pL) w := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ =>
          calc u₁ + u₂ =
                (LinearMap.baseChange ℂ (K'.subtype.comp pK) u₁ +
                  LinearMap.baseChange ℂ (L'.subtype.comp pL) u₁) +
                (LinearMap.baseChange ℂ (K'.subtype.comp pK) u₂ +
                  LinearMap.baseChange ℂ (L'.subtype.comp pL) u₂) := congrArg₂ (· + ·) h₁ h₂
            _ = LinearMap.baseChange ℂ (K'.subtype.comp pK) (u₁ + u₂) +
                LinearMap.baseChange ℂ (L'.subtype.comp pL) (u₁ + u₂) := by
                  rw [map_add, map_add]; abel
        | tmul c v =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
          congr 1
          have hsum_id : K'.subtype.comp pK + L'.subtype.comp pL = LinearMap.id := by
            let sumF : T →ₗ[ℚ] T := K'.subtype.comp pK + L'.subtype.comp pL
            have hK_le : K' ≤ LinearMap.eqLocus sumF LinearMap.id := fun a ha ↦ by
              change (pK a).val + (pL a).val = a
              have h1 : (pK a).val = a :=
                congrArg Subtype.val (Submodule.projectionOnto_apply_left hKL' ⟨a, ha⟩)
              have h2 : (pL a).val = 0 :=
                congrArg Subtype.val (Submodule.projectionOnto_apply_right hKL'.symm ⟨a, ha⟩)
              rw [h1, h2, add_zero]
            have hL_le : L' ≤ LinearMap.eqLocus sumF LinearMap.id := fun b hb ↦ by
              change (pK b).val + (pL b).val = b
              have h1 : (pK b).val = 0 :=
                congrArg Subtype.val (Submodule.projectionOnto_apply_right hKL' ⟨b, hb⟩)
              have h2 : (pL b).val = b :=
                congrArg Subtype.val (Submodule.projectionOnto_apply_left hKL'.symm ⟨b, hb⟩)
              rw [h1, h2, zero_add]
            have htop : (⊤ : Submodule ℚ T) ≤ LinearMap.eqLocus sumF LinearMap.id := by
              rw [← hKL'.codisjoint.eq_top]
              exact sup_le hK_le hL_le
            apply LinearMap.ext; intro x
            exact htop (Submodule.mem_top (x := x))
          exact (LinearMap.congr_fun hsum_id v).symm
      let gL : L' →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2 :=
        (fExt.comp T.subtype).comp L'.subtype
      have hgL_inj : Function.Injective gL := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hvK : v.val ∈ K' := ⟨v.val.prop, hv⟩
        exact Subtype.ext (Submodule.disjoint_def.mp hKL'.disjoint v.val hvK v.prop)
      obtain ⟨gL_inv, hgL_inv⟩ := LinearMap.exists_leftInverse_of_injective gL
        (LinearMap.ker_eq_bot.mpr hgL_inj)
      have hbc : ∀ {A B C : Type u} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
          [Module ℚ B] [AddCommGroup C] [Module ℚ C] (g1 : B →ₗ[ℚ] C) (g2 : A →ₗ[ℚ] B)
          (w : Complexification A),
          LinearMap.baseChange ℂ g1 (LinearMap.baseChange ℂ g2 w) =
            LinearMap.baseChange ℂ (g1.comp g2) w := fun g1 g2 w ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have hL0 : LinearMap.baseChange ℂ pL u = 0 := by
        have hfg : LinearMap.baseChange ℂ gL (LinearMap.baseChange ℂ pL u) = 0 := by
          have h1 : LinearMap.baseChange ℂ fExt (LinearMap.baseChange ℂ T.subtype
              (LinearMap.baseChange ℂ (K'.subtype.comp pK) u)) = 0 := by
            have hcomp : ((fExt.comp T.subtype).comp K'.subtype).comp pK = 0 := by
              apply LinearMap.ext; intro v
              change fExt (pK v).val.val = 0
              exact LinearMap.mem_ker.mp (pK v).prop.2
            rw [hbc, hbc, ← LinearMap.comp_assoc, hcomp, LinearMap.baseChange_zero,
              LinearMap.zero_apply]
          have h2 : LinearMap.baseChange ℂ fExt (LinearMap.baseChange ℂ T.subtype
              (LinearMap.baseChange ℂ (L'.subtype.comp pL) u)) =
              LinearMap.baseChange ℂ gL (LinearMap.baseChange ℂ pL u) := by
            rw [hbc, hbc, hbc]; rfl
          rw [hu_eq u, map_add, map_add, h1, zero_add, h2] at hfz
          exact hfz
        have h3 := congrArg (LinearMap.baseChange ℂ gL_inv) hfg
        rw [hbc, hgL_inv, LinearMap.baseChange_id, LinearMap.id_apply, map_zero] at h3
        exact h3
      have hu_K : u = LinearMap.baseChange ℂ (K'.subtype.comp pK) u := by
        calc u = LinearMap.baseChange ℂ (K'.subtype.comp pK) u +
              LinearMap.baseChange ℂ (L'.subtype.comp pL) u := hu_eq u
          _ = LinearMap.baseChange ℂ (K'.subtype.comp pK) u := by
              rw [← hbc L'.subtype pL, hL0, map_zero, add_zero]
      rw [hu_K]
      let incl : K' →ₗ[ℚ] K :=
        { toFun := fun v ↦ ⟨v.val.val, v.prop⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hincl : K.subtype.comp (incl.comp pK) = T.subtype.comp (K'.subtype.comp pK) := rfl
      refine ⟨LinearMap.baseChange ℂ (incl.comp pK) u, ?_⟩
      rw [hbc, hbc, hincl]
  refine ⟨hKC_eq, fun z hz ↦ ?_⟩
  obtain ⟨hzT, hfz⟩ := (hKC_eq z).mp hz
  obtain ⟨z₂, z₁, z₀, hz₂, hz₁, hz₀, hz_eq⟩ := zf_H2_decomp_three toSpecS z
  have hz₂T : z₂ ∈ LinearMap.range (LinearMap.baseChange ℂ T.subtype) :=
    (zf_h20_le_T_complex toSpecS z₂ hz₂).1
  have hz₀T : z₀ ∈ LinearMap.range (LinearMap.baseChange ℂ T.subtype) := by
    let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
    have hzc : complexificationConj H2 z₀ ∈ H.hodgePiece 2 := H.hodgeSymmetry 0 z₀ hz₀
    rcases (zf_h20_le_T_complex toSpecS _ hzc).1 with ⟨t, ht⟩
    have hconj : ∀ w : Complexification T,
        complexificationConj H2 (LinearMap.baseChange ℂ T.subtype w) ∈
          LinearMap.range (LinearMap.baseChange ℂ T.subtype) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      | tmul c u =>
        rw [LinearMap.baseChange_tmul, complexificationConj_tmul]
        exact ⟨(starRingEnd ℂ c) ⊗ₜ[ℚ] u, by rw [LinearMap.baseChange_tmul]⟩
    have h1 := hconj t
    rw [ht, complexificationConj_involutive] at h1
    exact h1
  have hz₁T : z₁ ∈ LinearMap.range (LinearMap.baseChange ℂ T.subtype) := by
    have h1 : z₁ = z - z₂ - z₀ := by rw [hz_eq]; abel
    rw [h1]; exact Submodule.sub_mem _ (Submodule.sub_mem _ hzT hz₂T) hz₀T
  let w₂ : Complexification H.carrier := LinearMap.baseChange ℂ fExt z₂
  let w₁ : Complexification H.carrier := LinearMap.baseChange ℂ fExt z₁
  let w₀ : Complexification H.carrier := LinearMap.baseChange ℂ fExt z₀
  have hfz₂ : w₂ ∈ H.hodgePiece 2 := f.prop 2 z₂ hz₂
  have hfz₁ : w₁ ∈ H.hodgePiece 1 := f.prop 1 z₁ hz₁
  have hfz₀ : w₀ ∈ H.hodgePiece 0 := f.prop 0 z₀ hz₀
  rw [hz_eq, map_add, map_add] at hfz
  have hfz_w : w₂ + w₁ + w₀ = 0 := hfz
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    H.isInternal).1
  have hfz₂0 : LinearMap.baseChange ℂ fExt z₂ = 0 := by
    have hmem_other : w₂ ∈ ⨆ (q : ℤ) (_ : q ≠ 2), H.hodgePiece q := by
      have heq : w₂ = -(w₁ + w₀) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hfz_w
      rw [heq]
      refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) hfz₁)
      · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide) hfz₀)
    exact Submodule.disjoint_def.mp (hind 2) w₂ hfz₂ hmem_other
  have hfz₁0 : LinearMap.baseChange ℂ fExt z₁ = 0 := by
    have hmem_other : w₁ ∈ ⨆ (q : ℤ) (_ : q ≠ 1), H.hodgePiece q := by
      have heq : w₁ = -w₀ := by
        rw [show w₂ = 0 from hfz₂0, zero_add] at hfz_w
        exact eq_neg_of_add_eq_zero_left hfz_w
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.mem_iSup_of_mem 0
        (Submodule.mem_iSup_of_mem (by decide) hfz₀))
    exact Submodule.disjoint_def.mp (hind 1) w₁ hfz₁ hmem_other
  have hfz₀0 : LinearMap.baseChange ℂ fExt z₀ = 0 := by
    rwa [show w₂ = 0 from hfz₂0, show w₁ = 0 from hfz₁0, zero_add, zero_add] at hfz_w
  rw [hz_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨(hKC_eq z₂).mpr ⟨hz₂T, hfz₂0⟩, hz₂⟩)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨(hKC_eq z₁).mpr ⟨hz₁T, hfz₁0⟩, hz₁⟩)
  · exact Submodule.mem_sup_right ⟨(hKC_eq z₀).mpr ⟨hz₀T, hfz₀0⟩, hz₀⟩

/-- **OFFICIAL CLAY ZARHIN EIGENVALUE INJECTIVITY (`surface_endT_eigenvalueHom_injective`)**:
For every smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`, the eigenvalue map
`surfaceEndTEigenvalueHom : E(S) →ₐ[ℚ] ℂ` is **INJECTIVE**! -/
theorem surface_endT_eigenvalueHom_injective (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1) :
    Function.Injective (surfaceEndTEigenvalueHom toSpecS h20) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf0
  let hp2 : Submodule ℂ (Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :=
    (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2).hodgePiece 2
  have hne_bot : hp2 ≠ ⊥ := zf_h20_ne_bot toSpecS h20
  obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hfω : LinearMap.baseChange ℂ (surfaceTranscendentalEndExt toSpecS f.val) ω = 0 := by
    rw [surfaceEndTEigenvalueHom_apply_h20 toSpecS h20 f ω hω_mem, hf0, zero_smul]
  let K := surfaceTranscendentalSubspace toSpecS ⊓
    LinearMap.ker (surfaceTranscendentalEndExt toSpecS f.val)
  have hsplit := zf_ker_hodge_split toSpecS f
  have hsimp := surface_transcendental_simple_of_h20_eq_one toSpecS h20 K inf_le_left hsplit.2
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have hωK : ω ∈ LinearMap.range (LinearMap.baseChange ℂ K.subtype) :=
      (hsplit.1 ω).mpr ⟨(zf_h20_le_T_complex toSpecS ω hω_mem).1, hfω⟩
    rcases hωK with ⟨t, ht⟩
    have ht0_all : ∀ t' : Complexification K, t' = 0 := fun t' ↦ by
      induction t' using TensorProduct.inductionOn with
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul c u =>
        have hu0 : u = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp (hbot ▸ u.prop))
        rw [hu0, TensorProduct.tmul_zero]
    rw [ht0_all t, map_zero] at ht
    exact hω_ne ht.symm
  have hK_top : K = surfaceTranscendentalSubspace toSpecS := hsimp.resolve_left hK_ne_bot
  apply Subtype.ext; apply LinearMap.ext; intro v
  apply Subtype.ext
  have hvK : v.val ∈ K := by rw [hK_top]; exact v.prop
  have h0 : surfaceTranscendentalEndExt toSpecS f.val v.val = 0 := LinearMap.mem_ker.mp hvK.2
  rw [surfaceTranscendentalEndExt_apply_mem] at h0
  exact h0

/-- Helper: If a finite-dimensional `ℚ`-algebra `K` with the division ring property acts unitally on a
finite-dimensional `ℚ`-vector space `V`, then `dim_ℚ K ∣ dim_ℚ V` (no `Field` diamond!). -/
private lemma zf_finrank_dvd_of_field_action {K V : Type u}
    [Ring K] [Algebra ℚ K] [Module.Finite ℚ K]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h1ne : (1 : K) ≠ 0)
    (hinv : ∀ a : K, a ≠ 0 → ∃ b : K, a * b = 1 ∧ b * a = 1)
    (act : K →ₗ[ℚ] Module.End ℚ V)
    (hact1 : ∀ v : V, act 1 v = v)
    (hact_mul : ∀ a b : K, ∀ v : V, act (a * b) v = act a (act b v)) :
    Module.finrank ℚ K ∣ Module.finrank ℚ V := by
  have hKpos : 0 < Module.finrank ℚ K :=
    Module.finrank_pos_iff.mpr ⟨⟨1, 0, h1ne⟩⟩
  suffices hstep : ∀ (n : ℕ) (W : Submodule ℚ V),
      (∀ a : K, ∀ w ∈ W, act a w ∈ W) →
      Module.finrank ℚ V - Module.finrank ℚ W = n →
      Module.finrank ℚ K ∣ Module.finrank ℚ W →
      Module.finrank ℚ K ∣ Module.finrank ℚ V by
    exact hstep (Module.finrank ℚ V) ⊥
      (fun a w hw ↦ by rw [(Submodule.mem_bot ℚ).mp hw, map_zero]; exact Submodule.zero_mem _)
      (by rw [finrank_bot, Nat.sub_zero])
      (by rw [finrank_bot]; exact dvd_zero _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hW hdiff hdvdW
    by_cases htop : W = ⊤
    · rwa [htop, finrank_top] at hdvdW
    · have hne : ∃ v : V, v ∉ W := by
        by_contra hall; push Not at hall
        exact htop (eq_top_iff.mpr fun v _ ↦ hall v)
      obtain ⟨v, hv⟩ := hne
      let φ : K →ₗ[ℚ] V :=
        { toFun := fun a ↦ act a v
          map_add' := fun a b ↦ by rw [map_add, LinearMap.add_apply]
          map_smul' := fun q a ↦ by rw [map_smul, LinearMap.smul_apply]; rfl }
      have hdisj : Disjoint W (LinearMap.range φ) := by
        rw [Submodule.disjoint_def]
        rintro x hxW ⟨a, rfl⟩
        by_cases ha : a = 0
        · change act a v = 0; rw [ha, map_zero, LinearMap.zero_apply]
        · obtain ⟨b, _, hba⟩ := hinv a ha
          have hvW : v ∈ W := by
            have hbW := hW b (act a v) hxW
            rwa [← hact_mul b a v, hba, hact1] at hbW
          exact absurd hvW hv
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        by_contra ha0
        obtain ⟨b, _, hba⟩ := hinv a ha0
        have hv0 : v = 0 := by
          have h1 := congrArg (act b) ha
          change act b (act a v) = act b 0 at h1
          rw [← hact_mul b a v, hba, hact1, map_zero] at h1
          exact h1
        exact hv (hv0 ▸ Submodule.zero_mem W)
      let W' : Submodule ℚ V := W ⊔ LinearMap.range φ
      have hW'_inv : ∀ a : K, ∀ u ∈ W', act a u ∈ W' := by
        intro a u hu
        rcases Submodule.mem_sup.mp hu with ⟨w, hw, _, ⟨c, rfl⟩, rfl⟩
        rw [map_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (hW a w hw))
          (Submodule.mem_sup_right ⟨a * c, ?_⟩)
        exact hact_mul a c v
      have hfin_ran : Module.finrank ℚ (LinearMap.range φ) = Module.finrank ℚ K :=
        LinearMap.finrank_range_of_inj hφ_inj
      have hfin_W' : Module.finrank ℚ W' = Module.finrank ℚ W + Module.finrank ℚ K := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range φ)
        rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_ran] at h
        exact h
      have hle_V : Module.finrank ℚ W' ≤ Module.finrank ℚ V := Submodule.finrank_le W'
      have hlt : Module.finrank ℚ V - Module.finrank ℚ W' < n := by omega
      exact ih (Module.finrank ℚ V - Module.finrank ℚ W') hlt W' hW'_inv rfl
        (hfin_W' ▸ dvd_add hdvdW (dvd_refl _))

/-- **OFFICIAL CLAY ZARHIN FIELD & DIVISIBILITY THEOREM
(`surface_endT_field_and_comm_of_h20_eq_one`)**:
For every smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`,
`E(S) := surfaceTranscendentalHodgeEndAlg toSpecS`:
1. **Is commutative**: `∀ f g : E(S), f * g = g * f`,
2. **Is a field**: `∀ f : E(S), f ≠ 0 → ∃ g : E(S), f * g = 1 ∧ g * f = 1`,
3. Satisfies the divisibility **`dim_ℚ E(S) ∣ dim_ℚ T(S)`**! -/
theorem surface_endT_field_and_comm_of_h20_eq_one (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1) :
    (∀ f g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = g * f) ∧
    (∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, f ≠ 0 →
      ∃ g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = 1 ∧ g * f = 1) ∧
    Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∣
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) := by
  classical
  have hinj := surface_endT_eigenvalueHom_injective toSpecS h20
  let φ := surfaceEndTEigenvalueHom toSpecS h20
  have hcomm : ∀ f g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = g * f := fun f g ↦
    hinj (by rw [map_mul, map_mul, mul_comm])
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hinv : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, f ≠ 0 →
      ∃ g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = 1 ∧ g * f = 1 := by
    intro f hf
    let mulF : surfaceTranscendentalHodgeEndAlg toSpecS →ₗ[ℚ]
        surfaceTranscendentalHodgeEndAlg toSpecS :=
      { toFun := fun x ↦ f * x
        map_add' := fun x y ↦ mul_add f x y
        map_smul' := fun q x ↦ by simp }
    have hmul_inj : Function.Injective mulF := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      change f * x = 0 at hx
      apply hinj
      have h0 : φ f * φ x = 0 := by rw [← map_mul, hx, map_zero]
      have hfφ : φ f ≠ 0 := fun h ↦ hf (hinj (h.trans (map_zero φ).symm))
      rw [map_zero]
      exact (mul_eq_zero.mp h0).resolve_left hfφ
    have hsurj : Function.Surjective mulF :=
      (LinearMap.injective_iff_surjective (f := mulF)).mp hmul_inj
    obtain ⟨g, hg⟩ := hsurj 1
    exact ⟨g, hg, (hcomm g f).trans hg⟩
  have h1ne : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) ≠ 0 := by
    intro h10
    have h := congrArg φ h10
    rw [map_one, map_zero] at h
    exact one_ne_zero h
  let actT : surfaceTranscendentalHodgeEndAlg toSpecS →ₗ[ℚ]
      Module.End ℚ (surfaceTranscendentalSubspace toSpecS) :=
    { toFun := fun f ↦ f.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdvd : Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∣
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) :=
    zf_finrank_dvd_of_field_action h1ne hinv actT (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨hcomm, hinv, hdvd⟩

/-- **SUBFIELD DIVISIBILITY (`surface_endT_subalgebra_finrank_dvd`)**:
When `dim_ℂ H^{2,0}(S) = 1`, **EVERY** `ℚ`-subalgebra `A ≤ E(S)` inside `E(S)` is an
inverse-closed subfield and satisfies **`dim_ℚ A ∣ dim_ℚ E(S)`**! -/
theorem surface_endT_subalgebra_finrank_dvd (h20 : Module.finrank ℂ
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece 2) = 1)
    (A : Subalgebra ℚ (Module.End ℚ (surfaceTranscendentalSubspace toSpecS)))
    (hA : A ≤ surfaceTranscendentalHodgeEndAlg toSpecS) :
    (∀ a ∈ A, a ≠ 0 → ∃ b ∈ A, a * b = 1 ∧ b * a = 1) ∧
    Module.finrank ℚ A ∣ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) := by
  classical
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hAinv : ∀ a ∈ A, a ≠ 0 → ∃ b ∈ A, a * b = 1 ∧ b * a = 1 := by
    intro a ha ha0
    have haE : (⟨a, hA ha⟩ : surfaceTranscendentalHodgeEndAlg toSpecS) ≠ 0 :=
      fun h ↦ ha0 (congrArg Subtype.val h)
    obtain ⟨aInv, _, haL⟩ := hE.2.1 ⟨a, hA ha⟩ haE
    have haL_val : aInv.val * a = 1 := congrArg Subtype.val haL
    let mulA : A →ₗ[ℚ] A :=
      { toFun := fun x ↦ ⟨a * x.val, A.mul_mem ha x.prop⟩
        map_add' := fun x y ↦ Subtype.ext (mul_add a x.val y.val)
        map_smul' := fun q x ↦ Subtype.ext (by simp) }
    have hinj : Function.Injective mulA := by
      intro x y hxy
      apply Subtype.ext
      have h1 : aInv.val * (a * x.val) = aInv.val * (a * y.val) :=
        congrArg (fun t ↦ aInv.val * t) (congrArg Subtype.val hxy)
      rw [← mul_assoc, ← mul_assoc, haL_val, one_mul, one_mul] at h1
      exact h1
    obtain ⟨⟨b, hb⟩, hbe⟩ :=
      (LinearMap.injective_iff_surjective (f := mulA)).mp hinj ⟨1, A.one_mem⟩
    have hab : a * b = 1 := congrArg Subtype.val hbe
    have hcomm_ba : b * a = a * b :=
      congrArg Subtype.val (hE.1 ⟨b, hA hb⟩ ⟨a, hA ha⟩)
    exact ⟨b, hb, hab, hcomm_ba.trans hab⟩
  have h1ne : (1 : A) ≠ 0 := by
    intro h10
    have h1_end : (1 : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) = 0 :=
      congrArg Subtype.val h10
    have h : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) = 0 := Subtype.ext h1_end
    have hφ := congrArg (surfaceEndTEigenvalueHom toSpecS h20) h
    rw [map_one, map_zero] at hφ
    exact one_ne_zero hφ
  have hAinv' : ∀ a : A, a ≠ 0 → ∃ b : A, a * b = 1 ∧ b * a = 1 := fun a ha ↦ by
    obtain ⟨b, hb, h1, h2⟩ := hAinv a.val a.prop (fun hv ↦ ha (Subtype.ext hv))
    exact ⟨⟨b, hb⟩, Subtype.ext h1, Subtype.ext h2⟩
  let actE : A →ₗ[ℚ] Module.End ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) :=
    { toFun := fun a ↦
        { toFun := fun x ↦ ⟨a.val * x.val,
            (surfaceTranscendentalHodgeEndAlg toSpecS).mul_mem (hA a.prop) x.prop⟩
          map_add' := fun x y ↦ Subtype.ext (mul_add a.val x.val y.val)
          map_smul' := fun q x ↦ Subtype.ext (by simp) }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext (add_mul a.val b.val x.val)
      map_smul' := fun q a ↦ LinearMap.ext fun x ↦ Subtype.ext (smul_mul_assoc q a.val x.val) }
  have hdvd : Module.finrank ℚ A ∣ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) :=
    zf_finrank_dvd_of_field_action h1ne hAinv' actE
      (fun x ↦ Subtype.ext (one_mul x.val))
      (fun a b x ↦ Subtype.ext (mul_assoc a.val b.val x.val))
  exact ⟨hAinv, hdvd⟩

/-- Helper: `correspondenceAction (u ⊠ v) x = P(u, x) • v` on `S × S`. -/
private lemma zf_correspondenceAction_externalProd
    (u v x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u v) x =
    (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
      (by omega) u x) • v := by
  have h := externalProdClass_correspondenceAction (m := 1) (toSpecX := toSpecS) u v x
  rw [zf_rationalPoincare_symm toSpecS u x]
  exact h

lemma zf_correspondenceAction_transcendental_props
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4}
    (hα : α ∈ surfaceProdTranscendentalHodge toSpecS toSpecS) :
    let act := correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) α
    (∀ x, act x ∈ surfaceTranscendentalSubspace toSpecS) ∧
    (∀ x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses, act x = 0) ∧
    ((∀ x ∈ surfaceTranscendentalSubspace toSpecS, act x = 0) → α = 0) ∧
    (∀ (r : ℤ) (z : Complexification
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r →
      LinearMap.baseChange ℂ act z ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
          2).hodgePiece r) := by
  intro act
  have hran : ∀ x, act x ∈ surfaceTranscendentalSubspace toSpecS := by
    intro x
    refine Submodule.span_induction
      (p := fun z _ ↦ correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) z x ∈
        surfaceTranscendentalSubspace toSpecS)
      ?_ (by rw [correspondenceAction_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by
        rw [correspondenceAction_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by
        rw [correspondenceAction_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ q h) hα.1
    rintro _ ⟨u, _, v, hv, rfl⟩
    rw [zf_correspondenceAction_externalProd]
    exact Submodule.smul_mem _ _ hv
  have hNS : ∀ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses → act x = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun z _ ↦ correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) z x =
        0)
      ?_ (by rw [correspondenceAction_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h₁ h₂ ↦ by
        rw [correspondenceAction_add, LinearMap.add_apply, h₁, h₂, add_zero])
      (fun q _ _ h ↦ by
        rw [correspondenceAction_smul, LinearMap.smul_apply, h, smul_zero]) hα.1
    rintro _ ⟨u, hu, v, _, rfl⟩
    rw [zf_correspondenceAction_externalProd, hu x hx, zero_smul]
  have hinj : (∀ x ∈ surfaceTranscendentalSubspace toSpecS, act x = 0) → α = 0 := by
    intro hT0
    have hall0 : act = 0 := by
      apply LinearMap.ext; intro x
      have hp := zf_proj_props toSpecS
      rw [← hp.2.2.2.2 x, map_add, hNS _ (hp.1 x), hT0 _ (hp.2.1 x), add_zero]; rfl
    let K := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS) 4
    have hsingle : α = K (Pi.single (2 : Fin 5) (K.symm α (2 : Fin 5))) := by
      refine Submodule.span_induction
        (p := fun z _ ↦ z = K (Pi.single (2 : Fin 5) (K.symm z (2 : Fin 5))))
        ?_ (by rw [map_zero, Pi.zero_apply, Pi.single_zero, map_zero])
        (fun z₁ z₂ _ _ h₁ h₂ ↦ by
          conv_lhs => rw [h₁, h₂]
          rw [← map_add, ← Pi.single_add, map_add, Pi.add_apply])
        (fun q z _ h ↦ by
          conv_lhs => rw [h]
          rw [← map_smul, ← Pi.single_smul, map_smul, Pi.smul_apply]) hα.1
      rintro _ ⟨u, _, v, _, rfl⟩
      have hK : K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u v) =
          Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v) := by
        apply K.injective; rw [K.apply_symm_apply]
        change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 4 (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v))
        rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
        · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hK, Pi.single_eq_same, ← hK, K.apply_symm_apply]
    let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
    have : Module.Finite ℚ H2 :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
    let b := Module.finBasis ℚ H2
    let t : H2 ⊗[ℚ] H2 := K.symm α (2 : Fin 5)
    have hcoeff : ∀ w : H2 ⊗[ℚ] H2,
        w = ∑ i, (TensorProduct.rid ℚ H2
          (TensorProduct.map (LinearMap.id : H2 →ₗ[ℚ] H2) (b.coord i) w)) ⊗ₜ[ℚ] b i := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ =>
        conv_lhs => rw [h₁, h₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, map_add, TensorProduct.add_tmul]
      | tmul u v =>
        conv_lhs => rw [← b.sum_repr v]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change u ⊗ₜ[ℚ] (b.coord i v • b i) = (b.coord i v • u) ⊗ₜ[ℚ] b i
        exact (TensorProduct.smul_tmul _ _ _).symm
    have hact_eq : ∀ w : H2 ⊗[ℚ] H2, ∀ x : H2,
        correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
          (K (Pi.single (2 : Fin 5) w)) x =
        ∑ i, smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) (TensorProduct.rid ℚ H2
            (TensorProduct.map (LinearMap.id : H2 →ₗ[ℚ] H2) (b.coord i) w)) x • b i := by
      intro w x
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ =>
        rw [Pi.single_add, map_add, correspondenceAction_add, LinearMap.add_apply, h₁, h₂,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, map_add, map_add, LinearMap.add_apply, add_smul]
      | tmul u v =>
        have hK : K (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v)) =
            smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u v := by
          change smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS) (toSpecY := toSpecS) 4 (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v)) = _
          rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
          · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
          · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hK, zf_correspondenceAction_externalProd]
        conv_lhs => rw [← b.sum_repr v]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) u x) • ((b.coord i v) • b i) =
          (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
            (by omega) ((b.coord i v) • u) x) • b i
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm]
    have ht0 : t = 0 := by
      rw [hcoeff t]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hu0 : TensorProduct.rid ℚ H2
          (TensorProduct.map (LinearMap.id : H2 →ₗ[ℚ] H2) (b.coord i) t) = 0 := by
        apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS)
          (k := 2) (by omega)
        ext x
        have hx0 : b.coord i (correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2)
            (by omega) α x) = 0 := by
          have h := congrArg (b.coord i) (LinearMap.congr_fun hall0 x)
          simpa only [LinearMap.zero_apply, map_zero] using h
        rw [hsingle] at hx0
        change b.coord i (correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2)
          (by omega) (K (Pi.single (2 : Fin 5) t)) x) = 0 at hx0
        rw [hact_eq t x, map_sum] at hx0
        have hsum_i : ∑ j, smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS)
            (k := 2) (by omega) (TensorProduct.rid ℚ H2
              (TensorProduct.map (LinearMap.id : H2 →ₗ[ℚ] H2) (b.coord j) t)) x *
            b.coord i (b j) = 0 := by
          simpa only [map_smul, smul_eq_mul] using hx0
        rw [Finset.sum_eq_single i] at hsum_i
        · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            mul_one] at hsum_i
          simpa only [map_zero, LinearMap.zero_apply] using hsum_i
        · intro j _ hji
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm,
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hu0, TensorProduct.zero_tmul]
    rw [hsingle]
    change K (Pi.single (2 : Fin 5) t) = 0
    rw [ht0, Pi.single_zero, map_zero]
  have hHodge : ∀ (r : ℤ) (z : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)),
      z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
        2).hodgePiece r →
      LinearMap.baseChange ℂ act z ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
          2).hodgePiece r := by
    intro r z hz
    let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
    let H4 := RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4
    let corrL : H4 →ₗ[ℚ] H2 →ₗ[ℚ] H2 :=
      { toFun := fun γ ↦ correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) γ
        map_add' := fun γ₁ γ₂ ↦ correspondenceAction_add (d := 2) (toSpecX := toSpecS) (k := 2)
          (by omega) γ₁ γ₂
        map_smul' := fun q γ ↦ correspondenceAction_smul (d := 2) (toSpecX := toSpecS) (k := 2)
          (by omega) q γ }
    have hbc_smul : ∀ (q : ℚ) (g : H2 →ₗ[ℚ] H2) (y : Complexification H2),
        LinearMap.baseChange ℂ (q • g) y = q • LinearMap.baseChange ℂ g y := by
      intro q g y
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb]
      | tmul d w =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
          TensorProduct.tmul_smul]
    let evalH4 : Complexification H4 →ₗ[ℂ] Complexification H2 →ₗ[ℂ] Complexification H2 :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun c : ℂ ↦
            { toFun := fun γ : H4 ↦ c • LinearMap.baseChange ℂ (corrL γ)
              map_add' := fun γ₁ γ₂ ↦ by rw [map_add, LinearMap.baseChange_add, smul_add]
              map_smul' := fun q γ ↦ by
                apply LinearMap.ext; intro y
                change c • LinearMap.baseChange ℂ (corrL (q • γ)) y =
                  q • (c • LinearMap.baseChange ℂ (corrL γ) y)
                rw [map_smul, hbc_smul, smul_comm] }
          map_add' := fun c₁ c₂ ↦ by
            apply LinearMap.ext; intro γ; apply LinearMap.ext; intro y
            exact add_smul c₁ c₂ _
          map_smul' := fun c₁ c₂ ↦ by
            apply LinearMap.ext; intro γ; apply LinearMap.ext; intro y
            exact mul_smul c₁ c₂ _ }
    have heval_ext : ∀ (u v y : Complexification H2),
        evalH4 (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
          (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
            (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u v)) y =
        (zfComplexPoincare toSpecS u y) • v := by
      intro u v y
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h₁, h₂,
          map_add, LinearMap.add_apply, add_smul]
      | tmul c₁ u₁ =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, smul_add]
        | tmul c₂ v₂ =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, add_smul]
          | tmul c₃ y₃ =>
            have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] v₂) =
                (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                  (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u₁ v₂ := by
              dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
                LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
              exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
            have hid : cohomCast (T := TopCat.of (ComplexPoints
                (fiberProdToSpecC toSpecS toSpecS))) (by omega : 2 + 2 = 4) = LinearMap.id := rfl
            rw [hce, hid, LinearMap.baseChange_id, LinearMap.id_apply]
            dsimp only [evalH4]
            rw [TensorProduct.AlgebraTensorModule.lift_tmul]
            change ((c₁ * c₂) •
              LinearMap.baseChange ℂ (corrL (smoothProjective_externalProd 2 2 u₁ v₂)))
              (c₃ ⊗ₜ[ℚ] y₃) = _
            rw [LinearMap.smul_apply, LinearMap.baseChange_tmul]
            change (c₁ * c₂) • (c₃ ⊗ₜ[ℚ] correspondenceAction (d := 2) (toSpecX := toSpecS)
              (k := 2) (by omega) (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u₁ v₂) y₃) = _
            rw [zf_correspondenceAction_externalProd, zfComplexPoincare_tmul,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
              TensorProduct.smul_tmul', Rat.smul_def, smul_eq_mul, smul_eq_mul]
            congr 1; ring
    have heval_self : evalH4 (complexificationMap H4 α) z = LinearMap.baseChange ℂ act z := by
      change evalH4 ((1 : ℂ) ⊗ₜ[ℚ] α) z = _
      dsimp only [evalH4]
      rw [TensorProduct.AlgebraTensorModule.lift_tmul]
      simp [corrL, act]
    rw [← heval_self]
    let Ez : Complexification H4 →ₗ[ℂ] Complexification H2 := (LinearMap.applyₗ z).comp evalH4
    let target : Submodule ℂ (Complexification H2) :=
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2).hodgePiece r
    have hle : surfaceProdKunneth2HodgePieceC toSpecS toSpecS ≤ Submodule.comap Ez target := by
      refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      let u' : Complexification H2 := u
      let v' : Complexification H2 := v
      change evalH4 (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u' v')) z ∈ target
      rw [heval_ext u' v' z]
      by_cases hsum : r₁ + r = 2
      · have hr₂ : 2 - r₁ = r := by omega
        rw [hr₂] at hv
        exact Submodule.smul_mem _ _ hv
      · rw [zfComplexPoincare_eq_zero_of_ne toSpecS hsum hu hz, zero_smul]
        exact Submodule.zero_mem _
    exact hle hα.2
  exact ⟨hran, hNS, hinj, hHodge⟩

/-- Helper: Linear correspondence endomorphism on `T(S)` for `α ∈ TrH(S × S)`. -/
def surfaceTranscendentalHodgeToEndFun
    (α : surfaceProdTranscendentalHodge toSpecS toSpecS) :
    Module.End ℚ (surfaceTranscendentalSubspace toSpecS) where
  toFun v := ⟨correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) α.val v.val,
    (zf_correspondenceAction_transcendental_props toSpecS α.prop).1 v.val⟩
  map_add' u v := Subtype.ext (map_add _ u.val v.val)
  map_smul' q u := Subtype.ext (map_smul _ q u.val)

lemma surfaceTranscendentalHodgeToEndFun_mem
    (α : surfaceProdTranscendentalHodge toSpecS toSpecS) :
    surfaceTranscendentalHodgeToEndFun toSpecS α ∈ surfaceTranscendentalHodgeEndAlg toSpecS := by
  have h := zf_correspondenceAction_transcendental_props toSpecS α.prop
  intro r z hz
  have hfExt : surfaceTranscendentalEndExt toSpecS
      (surfaceTranscendentalHodgeToEndFun toSpecS α) =
      correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega) α.val := by
    apply LinearMap.ext; intro x
    have hp := zf_proj_props toSpecS
    dsimp only [surfaceTranscendentalEndExt, surfaceTranscendentalHodgeToEndFun,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype]
    have hx_eq : ((Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS)
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS) 1).hodgeClasses
        (surface_H2_isCompl_ns_transcendental toSpecS).symm x) :
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) =
        surfaceTranscendentalProj toSpecS x := rfl
    rw [hx_eq]
    conv_rhs => rw [← hp.2.2.2.2 x]
    rw [map_add, h.2.1 _ (hp.1 x), zero_add]
  rw [hfExt]
  exact h.2.2.2 r z hz

/-- Canonical Poincaré correspondence embedding `TrH(S × S) →ₗ[ℚ] E(S)`. -/
def surfaceTranscendentalHodgeToEnd :
    surfaceProdTranscendentalHodge toSpecS toSpecS →ₗ[ℚ]
    surfaceTranscendentalHodgeEndAlg toSpecS where
  toFun α := ⟨surfaceTranscendentalHodgeToEndFun toSpecS α,
    surfaceTranscendentalHodgeToEndFun_mem toSpecS α⟩
  map_add' α β := Subtype.ext (LinearMap.ext fun v ↦ Subtype.ext (by
    dsimp only [surfaceTranscendentalHodgeToEndFun, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, Submodule.coe_add]
    exact LinearMap.congr_fun (correspondenceAction_add (d := 2) (toSpecX := toSpecS) (k := 2)
      (by omega) α.val β.val) v.val))
  map_smul' q α := Subtype.ext (LinearMap.ext fun v ↦ Subtype.ext (by
    dsimp only [surfaceTranscendentalHodgeToEndFun, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply]
    exact LinearMap.congr_fun (correspondenceAction_smul (d := 2) (toSpecX := toSpecS) (k := 2)
      (by omega) q α.val) v.val))

/-- **INJECTIVE EMBEDDING OF TRANSCENDENTAL HODGE CLASSES INTO `E(S)`
(`surface_transcendentalHodge_finrank_le_endT_finrank`)**:
1. `surfaceTranscendentalHodgeToEnd : TrH(S × S) →ₗ[ℚ] E(S)` is injective,
2. Consequently `dim_ℚ ((T(S) ⊠ T(S)) ∩ Hdg²(S × S)) ≤ dim_ℚ E(S)`! -/
theorem surface_transcendentalHodge_finrank_le_endT_finrank :
    Function.Injective (surfaceTranscendentalHodgeToEnd toSpecS) ∧
    Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) := by
  have hinj : Function.Injective (surfaceTranscendentalHodgeToEnd toSpecS) := by
    rw [injective_iff_map_eq_zero]
    intro α hα0
    apply Subtype.ext
    refine (zf_correspondenceAction_transcendental_props toSpecS α.prop).2.2.1 fun v hv ↦ ?_
    have h1 := LinearMap.congr_fun (congrArg Subtype.val hα0) ⟨v, hv⟩
    exact congrArg Subtype.val h1
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  exact ⟨hinj, LinearMap.finrank_le_finrank_of_injective hinj⟩

end OfficialClayZarhinField

-- === SECTION 2: Prime-Degree Equal-Picard `S × S` Unconditional Clay Hodge & `DefectAlgebra = 0` ===

section PrimeDegreeSelfProductClayHodge

private lemma zf_selfProd_h40_ne_bot {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS toSpecS) := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
  obtain ⟨ω0, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (zf_h20_ne_bot toSpecS h20)
  let ω : Complexification H2 := ω0
  let z := smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 ω ω
  have hz_mem : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4).hodgePiece 4 := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS) 4 4]
    refine Submodule.mem_iSup_of_mem (2 : Fin 5)
      (Submodule.mem_iSup_of_mem (2 : ℤ) (Submodule.subset_span ⟨ω, hω_mem, ω, hω_mem, ?_⟩))
    have hid : cohomCast (T := TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS)))
        (by omega : (2 : Fin 5).val + (4 - (2 : Fin 5).val) = 4) = LinearMap.id := rfl
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hz_ne : z ≠ 0 := by
    have : Module.Finite ℚ H2 :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
    let b := Module.finBasis ℚ H2
    have hex : ∃ i, TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) ω) ≠ 0 := by
      by_contra hall; push Not at hall; apply hω_ne
      have hexp : ∀ x : Complexification H2,
          x = ∑ i, (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)) ⊗ₜ[ℚ] b i := by
        intro x
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ h₁ h₂ =>
          conv_lhs => rw [h₁, h₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, map_add, TensorProduct.add_tmul]
        | tmul c u =>
          conv_lhs => rw [← b.sum_repr u]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change c ⊗ₜ[ℚ] ((b.coord i u) • b i) =
            (TensorProduct.rid ℚ ℂ (c ⊗ₜ[ℚ] b.coord i u)) ⊗ₜ[ℚ] b i
          rw [TensorProduct.tmul_smul, TensorProduct.rid_tmul, TensorProduct.smul_tmul']
      change ω = 0; rw [hexp ω]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul]
    obtain ⟨i, hi⟩ := hex
    let K := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS) (toSpecY := toSpecS) 4
    let proj2 : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4 →ₗ[ℚ] (H2 ⊗[ℚ] H2) :=
      (LinearMap.proj (2 : Fin 5)).comp K.symm.toLinearMap
    let mulB := TensorProduct.lift
      ((LinearMap.mul ℚ ℚ).comp (b.coord i) |>.compl₂ (b.coord i))
    let ψ : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4) →ₗ[ℚ] ℂ :=
      ((TensorProduct.rid ℚ ℂ).toLinearMap.comp
        ((LinearMap.baseChange ℂ mulB).restrictScalars ℚ)).comp
        ((LinearMap.baseChange ℂ proj2).restrictScalars ℚ)
    have hψ_ext : ∀ (x y : Complexification H2),
        ψ (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 x y) =
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)) *
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) y)) := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂, add_mul]
      | tmul c₁ u₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, mul_add]
        | tmul c₂ u₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          have hK : K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) 2 2 u₁ u₂) =
              Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂) := by
            apply K.injective; rw [K.apply_symm_apply]
            change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS) (toSpecY := toSpecS) 4 (Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂))
            rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
            · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
            · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hce]
          dsimp only [ψ, proj2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul, LinearMap.proj_apply]
          rw [hK, Pi.single_eq_same]
          have hmulB : mulB (u₁ ⊗ₜ[ℚ] u₂) = b.coord i u₁ * b.coord i u₂ := by
            dsimp only [mulB]
            rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
              LinearMap.mul_apply']
          rw [hmulB, TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
            Rat.smul_def, Rat.smul_def, Rat.smul_def, Rat.cast_mul]
          ring
    intro h0
    have h1 := congrArg ψ h0
    dsimp only [z] at h1
    rw [map_zero, hψ_ext] at h1
    exact mul_ne_zero hi hi h1
  have h40 : (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4).hodgePiece 4 ≠ ⊥ :=
    fun hbot ↦ hz_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hz_mem))
  have hnd : ¬ HasCohomologicalDiagonalDecomposition (d := 2 + 2)
      (fiberProdToSpecC toSpecS toSpecS) :=
    not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 2 + 2)
      (fiberProdToSpecC toSpecS toSpecS) h40
  have hcast : ∀ {a b : ℕ} (hab : a = b)
      (ha : SmoothOfRelativeDimension a (fiberProdToSpecC toSpecS toSpecS))
      (hb : SmoothOfRelativeDimension b (fiberProdToSpecC toSpecS toSpecS)),
      ((@smoothProjective_canonicalPureHodgeStructure _ a (fiberProdToSpecC toSpecS toSpecS)
        ha _ 4).hodgePiece 4 ≠ ⊥ ∧
        ¬ @HasCohomologicalDiagonalDecomposition _ a
            (fiberProdToSpecC toSpecS toSpecS) ha _) →
      ((@smoothProjective_canonicalPureHodgeStructure _ b (fiberProdToSpecC toSpecS toSpecS)
        hb _ 4).hodgePiece 4 ≠ ⊥ ∧
        ¬ @HasCohomologicalDiagonalDecomposition _ b
            (fiberProdToSpecC toSpecS toSpecS) hb _) := by
    rintro _ _ rfl ha hb h; rw [Subsingleton.elim hb ha]; exact h
  exact hcast (a := 2 + 2) (b := 4) rfl
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) ⟨h40, hnd⟩

/-- **PRIME-DEGREE `E(S)` + ALGEBRAIC NON-SCALAR SUBALGEBRA → FULL CLAY HODGE
(`surface_selfProd_clayHodge_of_prime_endT_and_alg_subalgebra`)**:
For any surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1` and `Nat.Prime (dim_ℚ E(S))`:
if any `ℚ`-subalgebra `A ≤ E(S)` containing a non-scalar element (`1 < dim_ℚ A`) lies entirely
in the correspondence image of algebraic classes `TrH(S × S) ∩ Alg²(S × S)`, then
`S × S` unconditionally satisfies full 4-fold `SatisfiesClayHodgeConjecture 4 (S × S)`! -/
theorem surface_selfProd_clayHodge_of_prime_endT_and_alg_subalgebra {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hPrime : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)))
    (A : Subalgebra ℚ (Module.End ℚ (surfaceTranscendentalSubspace toSpecS)))
    (hA : A ≤ surfaceTranscendentalHodgeEndAlg toSpecS)
    (hgt1 : 1 < Module.finrank ℚ A)
    (hAlg : ∀ f ∈ A, ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
      α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
      (surfaceTranscendentalHodgeToEnd toSpecS α).val = f) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS toSpecS) := by
  have hdvd := (surface_endT_subalgebra_finrank_dvd toSpecS h20 A hA).2
  have hEqDim : Module.finrank ℚ A =
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) := by
    rcases (Nat.dvd_prime hPrime).mp hdvd with h1 | hEq
    · omega
    · exact hEq
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hAeq : Subalgebra.toSubmodule A =
      Subalgebra.toSubmodule (surfaceTranscendentalHodgeEndAlg toSpecS) :=
    Submodule.eq_of_le_of_finrank_eq hA hEqDim
  have hΦ := surface_transcendentalHodge_finrank_le_endT_finrank toSpecS
  have hTrAlg : surfaceProdTranscendentalHodge toSpecS toSpecS ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 := by
    intro α hα
    let f := surfaceTranscendentalHodgeToEnd toSpecS ⟨α, hα⟩
    have hfA : f.val ∈ A := by
      change f.val ∈ Subalgebra.toSubmodule A
      rw [hAeq]; exact f.prop
    obtain ⟨β, hβAlg, hβEq⟩ := hAlg f.val hfA
    have hβα : β = ⟨α, hα⟩ := hΦ.1 (Subtype.ext hβEq)
    have hval : β.val = α := congrArg Subtype.val hβα
    rwa [← hval]
  have h40 := zf_selfProd_h40_ne_bot toSpecS h20
  exact ⟨(surface_prod_clayHodge_iff_transcendental_algebraic toSpecS toSpecS).mpr hTrAlg,
    h40.1, h40.2⟩

/-- Helper: `n`-fold composition `σ^[n] : S ⟶ S` of a scheme endomorphism. -/
private def iterateSurfaceEnd {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS) : ℕ → { g : S ⟶ S // g ≫ toSpecS = toSpecS }
  | 0 => ⟨𝟙 S, Category.id_comp toSpecS⟩
  | n + 1 => ⟨σ ≫ (iterateSurfaceEnd toSpecS σ hσ n).val, by
      rw [Category.assoc, (iterateSurfaceEnd toSpecS σ hσ n).property, hσ]⟩

/-- **PRIME-DEGREE EQUAL-PICARD `S × S` + NON-SCALAR MORPHISM → UNCONDITIONAL CLAY HODGE &
`DefectAlgebra = 0` (`surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor`)**:
**FOR ARBITRARY `dim_ℚ T(S)` AND ALL PRIME ENDOMORPHISM DEGREES `p = 2, 3, 5, 7, ...`**:
For **EVERY** smooth projective surface `S² / Spec ℂ` with `dim_ℂ H^{2,0}(S) = 1`,
`Nat.Prime (dim_ℚ E(S))`, and a single morphism `σ : S ⟶ S` that is non-scalar on `T(S)`
(`¬ ∃ q : ℚ, ∀ v ∈ T(S), σ^* v = q • v`):
1. Unconditional full 4-fold `SatisfiesClayHodgeConjecture 4 (S × S)` (`H^{4,0} ≠ ⊥`,
   `¬ HasCohomologicalDiagonalDecomposition`!),
2. Under `Hdg¹(S) ≤ N¹_sm H²(S)`, **`DefectAlgebra(S × S, e) = 0` for EVERY embedding `e`**! -/
theorem surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hPrime : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)))
    (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS)
    (hNonScalar : ¬ ∃ q : ℚ, ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = q • v) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS toSpecS) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS toSpecS) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS toSpecS)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS toSpecS) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) := by
  let gPow (n : ℕ) := iterateSurfaceEnd toSpecS σ hσ n
  let γPow (n : ℕ) : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4 :=
    surfaceProdTranscendentalProj toSpecS toSpecS
      (morphismTransposeGraphClass (d := 2) toSpecS toSpecS (gPow n).val (gPow n).property)
  have hγ_mem : ∀ n : ℕ, γPow n ∈ surfaceProdTranscendentalHodge toSpecS toSpecS := fun n ↦
    (transcendental_part_mem_algebraic_and_coniveauOne toSpecS toSpecS
      (morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
        toSpecS toSpecS (gPow n).val (gPow n).property).1).1
  let fPow (n : ℕ) : surfaceTranscendentalHodgeEndAlg toSpecS :=
    surfaceTranscendentalHodgeToEnd toSpecS ⟨γPow n, hγ_mem n⟩
  have hfPow_apply : ∀ (n : ℕ) (v : surfaceTranscendentalSubspace toSpecS),
      ((fPow n).val v).val =
        smoothProjective_pullback (d₁ := 2) (d₂ := 2) (gPow n).val (gPow n).property 2 v.val := by
    intro n v
    change correspondenceAction (d := 2) (toSpecX := toSpecS) (k := 2) (by omega)
      (γPow n) v.val = _
    have htr_hdg : morphismTransposeGraphClass (d := 2) toSpecS toSpecS (gPow n).val
        (gPow n).property ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 2)
          (toSpecC := fiberProdToSpecC toSpecS toSpecS) 2).hodgeClasses :=
      canonicalAlgebraicClasses_le_hodgeClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2
        (morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
          toSpecS toSpecS (gPow n).val (gPow n).property).1
    rw [surface_selfProd_transcendentalProj_correspondenceAction toSpecS htr_hdg v.prop]
    exact morphismTransposeGraphClass_correspondenceAction_eq_pullback (d := 2) (k := 2)
      toSpecS (by omega) (gPow n).val (gPow n).property v.val
  have hpb1_eq : ∀ x,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) (gPow 1).val (gPow 1).property 2 x =
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 x := fun x ↦ by
    change smoothProjective_pullback (d₁ := 2) (d₂ := 2) (σ ≫ 𝟙 S) (gPow 1).property 2 x = _
    rw [smoothProjective_pullback_comp (d₁ := 2) (d₂ := 2) (d₃ := 2) σ hσ (𝟙 S)
      (Category.id_comp toSpecS) (gPow 1).property 2 x, smoothProjective_pullback_id]
  have hfPow_eq : ∀ n : ℕ, fPow n = (fPow 1) ^ n := by
    intro n
    induction n with
    | zero =>
      apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext
      rw [pow_zero, hfPow_apply 0 v]
      exact smoothProjective_pullback_id (d := 2) (toSpecX := toSpecS) 2 v.val
    | succ m ih =>
      apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext
      rw [pow_succ', hfPow_apply (m + 1) v]
      change smoothProjective_pullback (d₁ := 2) (d₂ := 2) (σ ≫ (gPow m).val) _ 2 v.val =
        ((fPow 1).val (((fPow 1) ^ m).val v)).val
      rw [← ih, hfPow_apply 1, hfPow_apply m v, hpb1_eq]
      exact smoothProjective_pullback_comp (d₁ := 2) (d₂ := 2) (d₃ := 2) σ hσ (gPow m).val
        (gPow m).property (gPow (m + 1)).property 2 v.val
  let A : Subalgebra ℚ (Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) :=
    Algebra.adjoin ℚ {(fPow 1).val}
  have hA : A ≤ surfaceTranscendentalHodgeEndAlg toSpecS :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (fPow 1).prop)
  let M : Submodule ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecS))) 4) :=
    Submodule.span ℚ
      ({z | ∃ (f : S ⟶ S) (hf : f ≫ toSpecS = toSpecS),
          z = surfaceProdTranscendentalProj toSpecS toSpecS
            (morphismGraphClass (d := 2) toSpecS toSpecS f hf)} ∪
       {z | ∃ (g : S ⟶ S) (hg : g ≫ toSpecS = toSpecS),
          z = surfaceProdTranscendentalProj toSpecS toSpecS
            (morphismTransposeGraphClass (d := 2) toSpecS toSpecS g hg)})
  have hA_in_M : ∀ f ∈ A, ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
      α.val ∈ M ∧ (surfaceTranscendentalHodgeToEnd toSpecS α).val = f := by
    intro f hf
    have hpow_M : ∀ n : ℕ, ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ M ∧ (surfaceTranscendentalHodgeToEnd toSpecS α).val = (fPow 1).val ^ n :=
      fun n ↦
        ⟨⟨γPow n, hγ_mem n⟩,
          Submodule.subset_span (Or.inr ⟨(gPow n).val, (gPow n).property, rfl⟩),
          congrArg Subtype.val (hfPow_eq n)⟩
    have hspan_le : ∀ x ∈ A, x ∈ Submodule.span ℚ (Set.range fun n : ℕ ↦ (fPow 1).val ^ n) := by
      intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · rintro _ rfl; exact Submodule.subset_span ⟨1, pow_one _⟩
      · intro q
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ q (Submodule.subset_span ⟨0, pow_zero _⟩)
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro u v _ _ hu hv
        refine Submodule.span_induction
          (p := fun a _ ↦ a * v ∈ Submodule.span ℚ (Set.range fun n : ℕ ↦ (fPow 1).val ^ n)) ?_
          (by rw [zero_mul]; exact Submodule.zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun q a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ha) hu
        rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction
          (p := fun b _ ↦ (fPow 1).val ^ i * b ∈
            Submodule.span ℚ (Set.range fun n : ℕ ↦ (fPow 1).val ^ n))
          ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
          (fun q a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q ha) hv
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨i + j, pow_add (fPow 1).val i j⟩
    refine Submodule.span_induction
      (p := fun x _ ↦ ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ M ∧ (surfaceTranscendentalHodgeToEnd toSpecS α).val = x) ?_
      ⟨0, Submodule.zero_mem _, by rw [map_zero]; rfl⟩
      (fun _ _ _ _ ⟨α, hαM, hαE⟩ ⟨β, hβM, hβE⟩ ↦
        ⟨α + β, Submodule.add_mem _ hαM hβM, by rw [map_add]; exact congrArg₂ (· + ·) hαE hβE⟩)
      (fun q _ _ ⟨α, hαM, hαE⟩ ↦
        ⟨q • α, Submodule.smul_mem _ q hαM, by rw [map_smul]; exact congrArg (q • ·) hαE⟩)
      (hspan_le f hf)
    rintro _ ⟨n, rfl⟩
    exact hpow_M n
  have hf1_nonscalar : ∀ q : ℚ,
      (fPow 1).val ≠ q • (1 : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) := by
    intro q hq
    apply hNonScalar
    refine ⟨q, fun v hv ↦ ?_⟩
    have h1 := congrArg (fun g : Module.End ℚ (surfaceTranscendentalSubspace toSpecS) ↦
      (g ⟨v, hv⟩).val) hq
    rw [hfPow_apply 1 ⟨v, hv⟩, hpb1_eq] at h1
    exact h1
  have h1ne : (1 : Module.End ℚ (surfaceTranscendentalSubspace toSpecS)) ≠ 0 := by
    intro h10
    have h : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) = 0 := Subtype.ext h10
    have hφ := congrArg (surfaceEndTEigenvalueHom toSpecS h20) h
    rw [map_one, map_zero] at hφ; exact one_ne_zero hφ
  have hgt1 : 1 < Module.finrank ℚ A := by
    have : Module.Finite ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
    let S1 : Submodule ℚ A := Submodule.span ℚ {(1 : A)}
    have hfin1 : Module.finrank ℚ S1 = 1 :=
      finrank_span_singleton (fun h ↦ h1ne (congrArg Subtype.val h))
    have hne_top : S1 ≠ ⊤ := by
      intro htop
      have hmem : (⟨(fPow 1).val, Algebra.subset_adjoin rfl⟩ : A) ∈ S1 := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      exact hf1_nonscalar q (congrArg Subtype.val hq.symm)
    have hlt := Submodule.finrank_lt hne_top
    omega
  have hdvd := (surface_endT_subalgebra_finrank_dvd toSpecS h20 A hA).2
  have hEqDim : Module.finrank ℚ A =
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) := by
    rcases (Nat.dvd_prime hPrime).mp hdvd with h1 | hEq
    · omega
    · exact hEq
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hAeq : Subalgebra.toSubmodule A =
      Subalgebra.toSubmodule (surfaceTranscendentalHodgeEndAlg toSpecS) :=
    Submodule.eq_of_le_of_finrank_eq hA hEqDim
  have hΦ := surface_transcendentalHodge_finrank_le_endT_finrank toSpecS
  have hSpan : surfaceProdTranscendentalHodge toSpecS toSpecS ≤ M := by
    intro α hα
    let f := surfaceTranscendentalHodgeToEnd toSpecS ⟨α, hα⟩
    have hfA : f.val ∈ A := by
      change f.val ∈ Subalgebra.toSubmodule A
      rw [hAeq]; exact f.prop
    obtain ⟨β, hβM, hβE⟩ := hA_in_M f.val hfA
    have hβα : β = ⟨α, hα⟩ := hΦ.1 (Subtype.ext hβE)
    have hval : β.val = α := congrArg Subtype.val hβα
    rwa [← hval]
  have hmain := surface_prod_clayHodge_of_transcendental_morphism_span toSpecS toSpecS hSpan
  have h40 := zf_selfProd_h40_ne_bot toSpecS h20
  exact ⟨hmain.1, h40.1, h40.2, hmain.2⟩

/-- **PRIME-DEGREE `S × S` HODGE–TATE MONOID, BLOWUP CHAIN AND `ClayHodgeCenter` LIFTING
(`primeEndT_surface_selfProd_hodgeTate_and_blowupChain_clayHodge`)**:
For every surface `S` within the scope of `surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor`
and every Hodge–Tate variety `T_HT^{d_T}`:
1. `(S × S) × T_HT` and `T_HT × (S × S)` satisfy full Clay Hodge in all dimensions (`4 + d_T`),
2. Every 4-fold connected to `S × S` by a finite `SmoothBlowupChainGeneral 4` satisfies full Clay Hodge,
3. `S × S` is unconditionally a member of `ClayHodgeCenter`! -/
theorem primeEndT_surface_selfProd_hodgeTate_and_blowupChain_clayHodge {S T : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hPrime : Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)))
    (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS)
    (hNonScalar : ¬ ∃ q : ℚ, ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = q • v)
    (d_T : ℕ) (toSpecT : T ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT]
    (hHT : IsHodgeTateVariety T d_T toSpecT) :
    let toSpec4 := fiberProdToSpecC toSpecS toSpecS
    letI : SmoothOfRelativeDimension 4 toSpec4 :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture (4 + d_T) (fiberProdToSpecC toSpec4 toSpecT) ∧
    SatisfiesClayHodgeConjecture (d_T + 4) (fiberProdToSpecC toSpecT toSpec4) ∧
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SmoothBlowupChainGeneral 4 X toSpecX _ toSpec4 →
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    ClayHodgeCenter _ 4 toSpec4 := by
  dsimp only
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hSS := (surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor toSpecS h20 hPrime
    σ hσ hNonScalar).1
  exact ⟨hodgeTate_prod_clayHodge_of_base hHT.1 hHT.2.1 hSS hHT.2.2,
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 hSS,
    fun _ _ _ _ hChain ↦ allDim_smoothBlowupChain_clayHodge hChain hSS, hSS⟩

end PrimeDegreeSelfProductClayHodge

-- === SECTION 3: CM Buskin–Cayley vs. RM Pure Central Phantom & Non-Commutative Ambient Wall ===

section CMRMDefectAlgebraBridge

/-- **CM BUSKIN–CAYLEY `DefectAlgebra = 0` BRIDGE
(`cm_hodgeEnd_isometry_subalgebra_defect_zero`)**:
If `End_HS(V)` is commutative on a simple polarized Hodge structure `V` and there is a
nonzero Rosati skew-adjoint CM element `α₀† = -α₀`: any subalgebra `A ≤ End_HS(V)` containing
all Hodge isometries (`A = ⊤`), when transferred as a `rightIdeal` into any `ConiveauStarAlgebra`,
forces `e_Ph = 0`! -/
theorem cm_hodgeEnd_isometry_subalgebra_defect_zero {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (hcomm : ∀ x y : HodgeEndSubalgebra V.toPureHodgeStructure, x * y = y * x)
    (α₀ : HodgeEndSubalgebra V.toPureHodgeStructure) (hα₀_ne : α₀ ≠ 0)
    (hα₀_skew : rosatiAdjoint V α₀ = -α₀)
    (A : Subalgebra ℚ (HodgeEndSubalgebra V.toPureHodgeStructure))
    (hIso : ∀ u : HodgeEndSubalgebra V.toPureHodgeStructure,
      IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u) → u ∈ A)
    (C : ConiveauStarAlgebra.{u})
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure →ₐ[ℚ] C.hdgSub)
    (hφ : ∀ x ∈ A, φ x ∈ C.rightIdeal) :
    A = ⊤ ∧ C.phantomIdempotent = 0 ∧ C.phantomSector = ⊥ := by
  have hAtop : A = ⊤ :=
    cm_subalgebra_eq_top_of_isometries V hV hcomm α₀ hα₀_ne hα₀_skew A hIso
  have h1R : (1 : C.hdgSub) ∈ C.rightIdeal := by
    have h1A : (1 : HodgeEndSubalgebra V.toPureHodgeStructure) ∈ A := A.one_mem
    have h := hφ 1 h1A
    rwa [map_one] at h
  have hp0 : C.phantomIdempotent = 0 := C.phantomSector_eq_bot_iff.2.2.1.mpr h1R
  exact ⟨hAtop, hp0, C.phantomSector_eq_bot_iff.1.mpr hp0⟩

/-- **COMMUTATIVE `ConiveauStarAlgebra` PURE CENTRAL PHANTOM & RM ISOMETRY COLLAPSE
(`rm_isometry_collapse_and_commutative_pure_central_phantom`)**:
1. In **EVERY** `ConiveauStarAlgebra C` whose `hdgSub` is commutative (in particular over the
   Zarhin field `E(S)`!), the bridgeable phantom is **IDENTICALLY ZERO**:
   `e_br(C) = 0`, `z_Ph(C) = e_Ph(C)`, `C.peirce12 = ⊥`, and `C.peirce21 = ⊥`!
2. In an RM polarized Hodge structure with trivial Rosati involution (`∀ φ, φ† = φ`), the
   subalgebra generated by all Hodge isometries collapses to `⊥ = ℚ · 1`; therefore, when
   `1 ∉ C.rightIdeal`, its pure central phantom `z_Ph(C) ≠ 0` persists! -/
theorem rm_isometry_collapse_and_commutative_pure_central_phantom {k : ℤ}
    (V : PolarizedHodgeStructure k) [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (hV : PureHodgeStructure.IsSimple V.toPureHodgeStructure)
    (hRM : ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, rosatiAdjoint V φ = φ)
    (C : ConiveauStarAlgebra.{u}) (hComm : ∀ x y : C.hdgSub, x * y = y * x) :
    Algebra.adjoin ℚ
      {u : HodgeEndSubalgebra V.toPureHodgeStructure |
        IsHodgeIsometry (V := V) (W := V) (hodgeEndToMorphism u)} = ⊥ ∧
    C.bridgeablePhantomIdempotent = 0 ∧
    C.centralPhantomIdempotent = C.phantomIdempotent ∧
    C.peirce12 = ⊥ ∧
    C.peirce21 = ⊥ ∧
    ((1 : C.hdgSub) ∉ C.rightIdeal → C.centralPhantomIdempotent ≠ 0) := by
  have hIsoBot := rm_isometry_subalgebra_eq_bot V hV hRM
  have hdec := C.central_and_bridgeable_phantom_decomp
  have hbr0 : C.bridgeablePhantomIdempotent = 0 :=
    hdec.2.2.2.2.2.1.mpr fun x ↦ hComm x C.phantomIdempotent
  have hzEq : C.centralPhantomIdempotent = C.phantomIdempotent := by
    have hsum := hdec.2.2.2.2.1.1
    rw [hbr0, add_zero] at hsum
    exact hsum.symm
  have hp12 : C.peirce12 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx1 : C.coniveauIdempotent * x = x :=
      (C.mem_rightIdeal_iff_coniveauIdempotent_mul x).mp hx.1
    have hx2 : x * C.phantomIdempotent = x :=
      (C.mem_starOrtho_leftIdeal_iff_mul_phantomIdempotent x).mp hx.2
    have h0 : C.coniveauIdempotent * C.phantomIdempotent = 0 :=
      C.phantomIdempotent_properties.2.1.2.2.2
    calc x = C.coniveauIdempotent * x := hx1.symm
      _ = C.coniveauIdempotent * (x * C.phantomIdempotent) := by rw [hx2]
      _ = (C.coniveauIdempotent * C.phantomIdempotent) * x := by
          rw [hComm x C.phantomIdempotent, mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  have hp21 : C.peirce21 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx1 : C.phantomIdempotent * x = x :=
      (C.mem_starOrtho_rightIdeal_iff_phantomIdempotent_mul x).mp hx.2
    have hx2 : x * C.coniveauIdempotent = x :=
      (C.mem_leftIdeal_iff_mul_coniveauIdempotent x).mp hx.1
    have h0 : C.phantomIdempotent * C.coniveauIdempotent = 0 :=
      C.phantomIdempotent_properties.2.1.2.2.1
    calc x = C.phantomIdempotent * x := hx1.symm
      _ = C.phantomIdempotent * (x * C.coniveauIdempotent) := by rw [hx2]
      _ = (C.phantomIdempotent * C.coniveauIdempotent) * x := by
          rw [hComm x C.coniveauIdempotent, mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  have hne : (1 : C.hdgSub) ∉ C.rightIdeal → C.centralPhantomIdempotent ≠ 0 := by
    intro hnot hz0
    rw [hzEq] at hz0
    exact hnot (C.phantomSector_eq_bot_iff.2.2.1.mp hz0)
  exact ⟨hIsoBot, hbr0, hzEq, hp12, hp21, hne⟩

/-- **ORIGINAL PHASE 49B THEOREM — COMMUTATIVE PHANTOM ESCAPE FORCES NON-COMMUTATIVE AMBIENT
(`commutative_phantom_escape_forces_noncomm_ambient_mixer`)**:
For any commutative `ConiveauStarAlgebra A` (in particular the RM K3 Zarhin field `E(S)`!):
1. Inside `A`, `e_br(A) = 0` and `z_Ph(A) = e_Ph(A)` — intrinsic bridging is impossible;
2. Under any `IsConiveauStarHom A B f` into any larger ambient `ConiveauStarAlgebra B`
   (`zB := pushCentralPhantom f hf`, `e_con(B) * zB = 0`):
   - `z_Ph(B) * zB ≠ zB ↔ e_br(B) * zB ≠ 0 ↔ ∃ T : B.hdgSub, e_con(B) * T * zB ≠ 0`,
   - AND if this escape occurs (`z_Ph(B) * zB ≠ zB`), **`B.hdgSub` CANNOT BE COMMUTATIVE**
     (`∃ x y : B.hdgSub, x * y ≠ y * x`)!
That is, the RM K3 phantom cannot be bridged in any commutative ambient — a non-commutative
higher-dimensional ambient (cross-sector mixer `T`) is necessarily required! -/
theorem commutative_phantom_escape_forces_noncomm_ambient_mixer
    (A B : ConiveauStarAlgebra.{u})
    (hCommA : ∀ x y : A.hdgSub, x * y = y * x)
    (f : A.carrier →ₐ[ℚ] B.carrier) (hf : ConiveauStarAlgebra.IsConiveauStarHom A B f)
    (hOrtho : B.coniveauIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf = 0) :
    let zB := ConiveauStarAlgebra.pushCentralPhantom f hf
    A.bridgeablePhantomIdempotent = 0 ∧
    A.centralPhantomIdempotent = A.phantomIdempotent ∧
    (B.centralPhantomIdempotent * zB ≠ zB ↔
      ∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) ∧
    (B.bridgeablePhantomIdempotent * zB ≠ 0 ↔
      ∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) ∧
    (B.centralPhantomIdempotent * zB ≠ zB → ∃ x y : B.hdgSub, x * y ≠ y * x) := by
  intro zB
  have hdecA := A.central_and_bridgeable_phantom_decomp
  have hbrA : A.bridgeablePhantomIdempotent = 0 :=
    hdecA.2.2.2.2.2.1.mpr fun x ↦ hCommA x A.phantomIdempotent
  have hzA : A.centralPhantomIdempotent = A.phantomIdempotent := by
    have hsum := hdecA.2.2.2.2.1.1
    rw [hbrA, add_zero] at hsum
    exact hsum.symm
  have hesc := ConiveauStarAlgebra.central_phantom_escape_iff_exists_cross_sector_mixer f hf
  have htobr := ConiveauStarAlgebra.central_to_bridgeable_iff_exists_cross_sector_mixer f hf hOrtho
  have hnoncomm : B.centralPhantomIdempotent * zB ≠ zB → ∃ x y : B.hdgSub, x * y ≠ y * x := by
    intro hne
    obtain ⟨T, hT⟩ := hesc.mp hne
    refine ⟨B.coniveauIdempotent, T, fun hcomm ↦ hT ?_⟩
    rw [hcomm, mul_assoc, hOrtho, mul_zero]
  exact ⟨hbrA, hzA, hesc, htobr, hnoncomm⟩

/-- **PHASE 49B MASTER SYNTHESIS (`zarhin_field_and_rm_k3_defect_master_synthesis`)**:
On an official Clay surface `S² / Spec ℂ` (`h^{2,0}(S) = 1`):
1. `E(S) := surfaceTranscendentalHodgeEndAlg toSpecS` is a commutative field and satisfies
   `dim_ℚ TrH(S × S) ≤ dim_ℚ E(S) ∣ dim_ℚ T(S)`,
2. If `Nat.Prime (dim_ℚ E(S))` and there is a non-scalar `σ : S ⟶ S` on `T(S)`, then `S × S`
   satisfies unconditional full 4-fold Clay Hodge (`H^{4,0} ≠ ⊥`, no diagonal decomposition!)
   and `DefectAlgebra = 0`,
3. In any commutative `ConiveauStarAlgebra A`, the phantom is 100% pure central (`e_br = 0`),
   and a non-commutative cross-sector mixer is forced for escape in an ambient `B`! -/
theorem zarhin_field_and_rm_k3_defect_master_synthesis {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    (∀ f g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = g * f) ∧
    (∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, f ≠ 0 →
      ∃ g : surfaceTranscendentalHodgeEndAlg toSpecS, f * g = 1 ∧ g * f = 1) ∧
    Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∧
    Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∣
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ∧
    (Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)) →
      ∀ (σ : S ⟶ S) (hσ : σ ≫ toSpecS = toSpecS),
        (¬ ∃ q : ℚ, ∀ v ∈ surfaceTranscendentalSubspace toSpecS,
          smoothProjective_pullback (d₁ := 2) (d₂ := 2) σ hσ 2 v = q • v) →
        letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∧
    (∀ (A B : ConiveauStarAlgebra.{u}),
      (∀ x y : A.hdgSub, x * y = y * x) →
      ∀ (f : A.carrier →ₐ[ℚ] B.carrier) (hf : ConiveauStarAlgebra.IsConiveauStarHom A B f),
        B.coniveauIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf = 0 →
        B.centralPhantomIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf ≠
          ConiveauStarAlgebra.pushCentralPhantom f hf →
        ∃ x y : B.hdgSub, x * y ≠ y * x) := by
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hΦ := surface_transcendentalHodge_finrank_le_endT_finrank toSpecS
  refine ⟨hE.1, hE.2.1, hΦ.2, hE.2.2, fun hP σ hσ hNS ↦
    (surface_selfProd_clayHodge_of_prime_endT_dim_and_nonscalar_mor toSpecS h20 hP σ hσ hNS).1,
    fun A B hCommA f hf hOrtho hEsc ↦
      (commutative_phantom_escape_forces_noncomm_ambient_mixer A B hCommA f hf hOrtho).2.2.2.2
        hEsc⟩

end CMRMDefectAlgebraBridge

end HodgeConjecture.Research
