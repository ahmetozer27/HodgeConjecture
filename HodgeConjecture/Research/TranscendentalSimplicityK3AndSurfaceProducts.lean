/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.SurfaceProductTranscendentalClayHodge
public import HodgeConjecture.Research.HigherDimHodgeTateAndNonUniruledProducts

/-!
# Phase 47D — Formal `T(S)` Transcendental Simplicity, Distinct-Picard `K3 × K3` & `K3 × (E₁ × E₂)`

With `0` new `structure` definitions, this module proves the following foundational results on the formal
embedding-independent transcendental subspace `surfaceTranscendentalSubspace toSpecS`:

1. **Section 1 — Formal Polarized Transcendental Subspace `T(S)` Simplicity & Schur Closure**:
   - `surface_transcendental_simple_of_h20_eq_one`: For **EVERY** smooth projective surface `S²`
     (K3, Abelian, Horikawa!) satisfying `dim_ℂ H^{2, 0}(S) = 1`, the formal subspace `T(S)` is
     **simple** (it has no proper nonzero `ℚ`-Hodge substructure!).
   - `surface_prod_transcendentalHodge_eq_bot_of_simple_dim_lt`: `h^{2,0}(S₁) = 1` and
     `dim_ℚ T(S₂) < dim_ℚ T(S₁)` (with arbitrary `p_g(S₂)`!) `⇒ (T(S₁) ⊠ T(S₂)) ∩ Hdg² = ⊥`.
   - `surface_prod_transcendentalHodge_eq_bot_of_h20_one_diff_dim`: `h^{2,0}(S₁) = h^{2,0}(S₂) = 1`
     and `dim_ℚ T(S₁) ≠ dim_ℚ T(S₂)` `⇒ (T(S₁) ⊠ T(S₂)) ∩ Hdg² = ⊥`.
2. **Section 2 — New Unconditional Non-One-Way 4-Fold Families (`h^{4,0} > 0`)**:
   - `surface_prod_clayHodge_of_simple_transcendental_dim_lt`
   - `surface_prod_clayHodge_of_h20_one_diff_transcendental_dim` (all pairs `K3₁ × K3₂` with
     distinct Picard numbers!)
   - `k3_prod_ellipticSurface_clayHodge_of_transcendental_dim_ge_five` (every K3 with `ρ(K3) ≤ 17` ×
     every `E₁ × E₂`!)
   - `surface_prod_clayHodge_of_h20_one_morphism_and_dim_le_one`
3. **Section 3 — Higher-Dimensional Hodge–Tate Lifts & Concrete Fermat Quartic `X₄² × S`**:
   - `hodgeTate_prod_diffPicard_k3Prod_clayHodge`
   - `fermatQuartic_prod_surface_clayHodge_of_h20_one_diff_dim`
   - `fermatQuartic_prod_surface_clayHodge_of_smaller_transcendental`
   - `fermatQuartic_prod_surface_clayHodge_of_larger_simple_transcendental`
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra
open scoped TensorProduct BigOperators DirectSum

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Formal Transcendental Subspace `T(S)` Simplicity & Schur Closure ===

section SurfaceTranscendentalSimplicity

/-- Helper: The sum of the `projectionOnto` projections onto two complementary subspaces is the identity. -/
private lemma isCompl_projectionOnto_add {V : Type u} [AddCommGroup V] [Module ℚ V]
    {A B : Submodule ℚ V} (h : IsCompl A B) (x : V) :
    (Submodule.projectionOnto A B h x).val +
      (Submodule.projectionOnto B A h.symm x).val = x := by
  have hx : x ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, map_add]
  have ha1 : (Submodule.projectionOnto A B h a).val = a := by
    have := Submodule.projectionOnto_apply_left h ⟨a, ha⟩; exact congrArg Subtype.val this
  have hb1 : (Submodule.projectionOnto A B h b).val = 0 := by
    have := Submodule.projectionOnto_apply_right h ⟨b, hb⟩; exact congrArg Subtype.val this
  have ha2 : (Submodule.projectionOnto B A h.symm a).val = 0 := by
    have := Submodule.projectionOnto_apply_right h.symm ⟨a, ha⟩
    exact congrArg Subtype.val this
  have hb2 : (Submodule.projectionOnto B A h.symm b).val = b := by
    have := Submodule.projectionOnto_apply_left h.symm ⟨b, hb⟩
    exact congrArg Subtype.val this
  change ((Submodule.projectionOnto A B h a).val + (Submodule.projectionOnto A B h b).val) +
    ((Submodule.projectionOnto B A h.symm a).val + (Submodule.projectionOnto B A h.symm b).val) =
    a + b
  rw [ha1, hb1, ha2, hb2, add_zero, zero_add]

/-- Helper: Symmetry of the rational Poincaré pairing on a surface (`d = 2`) (`⟨u, v⟩ = ⟨v, u⟩`). -/
private lemma surface_rationalPoincarePairing_symm {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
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

/-- Helper: Complexified Poincaré pairing on `H²(S, ℂ)` for a surface (`d = 2`). -/
private def surfaceComplexPoincarePairing {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS] :
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) →ₗ[ℂ]
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) →ₗ[ℂ] ℂ :=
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

/-- Helper: Value of the complex Poincaré pairing on pure tensors. -/
private lemma surfaceComplexPoincarePairing_tmul {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (c₁ c₂ : ℂ)
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :
    surfaceComplexPoincarePairing toSpecS (c₁ ⊗ₜ[ℚ] u) (c₂ ⊗ₜ[ℚ] v) =
      c₁ * c₂ *
        ((smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) u v : ℚ) : ℂ) := by
  dsimp only [surfaceComplexPoincarePairing, LinearMap.comp_apply, LinearMap.llcomp_apply]
  rw [complexSingularCupProduct_tmul]
  change TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ
    (smoothProjective_canonicalTraceTop (d := 2) (toSpecC := toSpecS))
    ((c₁ * c₂) ⊗ₜ[ℚ] rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecS)) 2 2 u v)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, Rat.smul_def, mul_comm]
  rfl

/-- Helper: On a surface, the pairing between `H^{r₁, 2 - r₁}(S)` and `H^{r₂, 2 - r₂}(S)` is zero when
`r₁ + r₂ ≠ 2`! -/
private lemma surfaceComplexPoincarePairing_eq_zero_of_ne {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {r₁ r₂ : ℤ} (hsum : r₁ + r₂ ≠ 2)
    {x y : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r₁)
    (hy : y ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS)
      2).hodgePiece r₂) :
    surfaceComplexPoincarePairing toSpecS x y = 0 := by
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
  dsimp only [surfaceComplexPoincarePairing, LinearMap.comp_apply, LinearMap.llcomp_apply]
  rw [hcup0, map_zero]

/-- Helper: The complexified Poincaré pairing is nondegenerate on `H²(S, ℂ)`. -/
private lemma surfaceComplexPoincarePairing_nondegenerate {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)}
    (hx : ∀ y, surfaceComplexPoincarePairing toSpecS x y = 0) :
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
  have hterm : ∀ i, surfaceComplexPoincarePairing toSpecS (c i ⊗ₜ[ℚ] b i)
      (complexificationMap H2 vj) = if i = j then c i else 0 := fun i ↦ by
    change surfaceComplexPoincarePairing toSpecS (c i ⊗ₜ[ℚ] b i) ((1 : ℂ) ⊗ₜ[ℚ] vj) = _
    rw [surfaceComplexPoincarePairing_tmul, mul_one]
    have hPij : P (b i) vj = if i = j then 1 else 0 := by
      rw [surface_rationalPoincarePairing_symm toSpecS (b i) vj]
      change P vj (b i) = _
      rw [hvj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    change c i * ((P (b i) vj : ℚ) : ℂ) = _
    rw [hPij]
    split_ifs <;> simp
  simp_rw [hterm] at h0
  rw [Finset.sum_ite_eq' Finset.univ j c] at h0
  simp only [Finset.mem_univ, ↓reduceIte] at h0
  rw [h0, TensorProduct.zero_tmul]

/-- Helper: On a surface, `H²(S, ℂ) = H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}` (three-piece decomposition). -/
private lemma surface_H2_decomp_three {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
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

/-- Helper: The subspace `W_ℂ := range (baseChange ℂ W.subtype)` is closed under
`complexificationConj`. -/
private lemma baseChange_range_conj_mem {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) {z : Complexification V}
    (hz : z ∈ LinearMap.range (LinearMap.baseChange ℂ W.subtype)) :
    complexificationConj V z ∈ LinearMap.range (LinearMap.baseChange ℂ W.subtype) := by
  rcases hz with ⟨u, rfl⟩
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul c w =>
    rw [LinearMap.baseChange_tmul, complexificationConj_tmul]
    exact ⟨(starRingEnd ℂ c) ⊗ₜ[ℚ] w, by rw [LinearMap.baseChange_tmul]⟩

/-- Helper: The Poincaré pairing is nondegenerate on `T(S)`, and for every `W ≤ T(S)`,
`W^⊥_T = ⊥ → W = T(S)`. -/
private lemma surface_transcendental_orth_eq_bot_imp_eq {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hWT : W ≤ surfaceTranscendentalSubspace toSpecS)
    (horth : ∀ x ∈ surfaceTranscendentalSubspace toSpecS,
      (∀ w ∈ W, smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
        (by omega) x w = 0) → x = 0) :
    W = surfaceTranscendentalSubspace toSpecS := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
  let T := surfaceTranscendentalSubspace toSpecS
  have : Module.Finite ℚ H2 :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  let res : T →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun x ↦
        { toFun := fun w ↦
            smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
              (by omega) x.val w.val
          map_add' := fun a b ↦ map_add _ a.val b.val
          map_smul' := fun q a ↦ by
            change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
              (by omega) x.val (q • a.val) = q • _
            rw [map_smul] }
      map_add' := fun x₁ x₂ ↦ by
        apply LinearMap.ext; intro w
        change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) (x₁.val + x₂.val) w.val = _
        rw [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun q x ↦ by
        apply LinearMap.ext; intro w
        change smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS) (k := 2)
          (by omega) (q • x.val) w.val = _
        rw [map_smul, LinearMap.smul_apply]; rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    exact horth x.val x.prop fun w hw ↦ LinearMap.congr_fun hx ⟨w, hw⟩
  have hle : Module.finrank ℚ T ≤ Module.finrank ℚ W := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Subspace.dual_finrank_eq] at h1
  exact Submodule.eq_of_le_of_finrank_eq hWT (le_antisymm (Submodule.finrank_mono hWT) hle)

/-- **FORMAL POLARIZED TRANSCENDENTAL SUBSPACE `T(S)` SIMPLICITY THEOREM
(`surface_transcendental_simple_of_h20_eq_one`)**:
For **EVERY** smooth projective surface `S² / Spec ℂ` (K3, Abelian, Horikawa!) satisfying
`dim_ℂ H^{2, 0}(S) = 1`, the formal embedding-independent transcendental subspace
`T(S) := surfaceTranscendentalSubspace S` is **simple**: **EVERY** `ℚ`-subspace `W ≤ T(S)` whose
complexification `W_ℂ := range (baseChange ℂ W.subtype)` splits into `H^{2,0} ⊕ H^{1,1} ⊕ H^{0,2}`
pieces is either `⊥` or all of `T(S)`! -/
theorem surface_transcendental_simple_of_h20_eq_one {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    (hWT : W ≤ surfaceTranscendentalSubspace toSpecS)
    (hHodge :
      let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
      let WC := LinearMap.range (LinearMap.baseChange ℂ W.subtype)
      WC ≤ (WC ⊓ H.hodgePiece 2) ⊔ (WC ⊓ H.hodgePiece 1) ⊔ (WC ⊓ H.hodgePiece 0)) :
    W = ⊥ ∨ W = surfaceTranscendentalSubspace toSpecS := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
  let H := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS) 2
  let hp : ℤ → Submodule ℂ (Complexification H2) := fun r ↦ H.hodgePiece r
  let WC : Submodule ℂ (Complexification H2) :=
    LinearMap.range (LinearMap.baseChange ℂ W.subtype)
  by_cases hW20 : WC ⊓ hp 2 = ⊥
  · left
    have hW02 : WC ⊓ hp 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z ⟨hzW, hz0⟩
      have hzc2 : complexificationConj H2 z ∈ hp 2 := H.hodgeSymmetry 0 z hz0
      have hzcW : complexificationConj H2 z ∈ WC := baseChange_range_conj_mem W hzW
      have h0 : complexificationConj H2 z = 0 :=
        (Submodule.mem_bot ℂ).mp (hW20 ▸ show complexificationConj H2 z ∈
          WC ⊓ hp 2 from ⟨hzcW, hzc2⟩)
      have h1 := congrArg (complexificationConj H2) h0
      rw [complexificationConj_involutive, map_zero] at h1
      exact (Submodule.mem_bot ℂ).mpr h1
    have hWC_le_11 : WC ≤ hp 1 := by
      have hH' : WC ≤ (WC ⊓ hp 2) ⊔ (WC ⊓ hp 1) ⊔ (WC ⊓ hp 0) := hHodge
      refine le_trans hH' ?_
      rw [hW20, hW02, bot_sup_eq, sup_bot_eq]
      exact inf_le_right
    rw [Submodule.eq_bot_iff]; intro w hw
    have hw_NS : w ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses := by
      have hwC : complexificationMap H2 w ∈ WC :=
        ⟨(1 : ℂ) ⊗ₜ[ℚ] ⟨w, hw⟩, by rw [LinearMap.baseChange_tmul]; rfl⟩
      exact hWC_le_11 hwC
    exact Submodule.disjoint_def.mp (surface_H2_isCompl_ns_transcendental toSpecS).disjoint
      w hw_NS (hWT hw)
  · right
    have h20_le_WC : hp 2 ≤ WC := by
      let sub : Submodule ℂ (hp 2) := (WC ⊓ hp 2).comap (hp 2).subtype
      have hne : sub ≠ ⊥ := by
        obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW20
        intro hbot
        have hm : (⟨z, hz.2⟩ : hp 2) ∈ sub := hz
        have h0 : (⟨z, hz.2⟩ : hp 2) = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hm)
        exact hzne (congrArg Subtype.val h0)
      have h20' : Module.finrank ℂ (hp 2) = 1 := h20
      have : Module.Finite ℂ (hp 2) :=
        Module.finite_of_finrank_pos (by omega)
      have hpos : 0 < Module.finrank ℂ sub :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hle_top : sub = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by omega))
      intro z hz
      have hm : (⟨z, hz⟩ : hp 2) ∈ sub := by rw [hle_top]; trivial
      exact hm.1
    have h02_le_WC : hp 0 ≤ WC := by
      intro z hz
      have hzc2 : complexificationConj H2 z ∈ hp 2 := H.hodgeSymmetry 0 z hz
      have hzcW : complexificationConj H2 z ∈ WC := h20_le_WC hzc2
      have h1 := baseChange_range_conj_mem W hzcW
      rwa [complexificationConj_involutive] at h1
    apply surface_transcendental_orth_eq_bot_imp_eq toSpecS W hWT
    intro x hxT hxW
    have hxWC : ∀ u : Complexification H2,
        u ∈ WC → surfaceComplexPoincarePairing toSpecS (complexificationMap H2 x) u = 0 := by
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
      | tmul c w =>
        rw [LinearMap.baseChange_tmul]
        change surfaceComplexPoincarePairing toSpecS ((1 : ℂ) ⊗ₜ[ℚ] x) (c ⊗ₜ[ℚ] w.val) = 0
        rw [surfaceComplexPoincarePairing_tmul, hxW w.val w.prop, Rat.cast_zero, mul_zero]
    obtain ⟨x₂, x₁, x₀, hx₂, hx₁, hx₀, hx_eq⟩ := surface_H2_decomp_three toSpecS
      (complexificationMap _ x)
    have hx₂0 : x₂ = 0 := by
      apply surfaceComplexPoincarePairing_nondegenerate toSpecS
      intro y
      obtain ⟨y₂, y₁, y₀, hy₂, hy₁, hy₀, rfl⟩ := surface_H2_decomp_three toSpecS y
      rw [map_add, map_add]
      have h22 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (2 : ℤ) + 2 ≠ 2)
        hx₂ hy₂
      have h21 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (2 : ℤ) + 1 ≠ 2)
        hx₂ hy₁
      have h10 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (1 : ℤ) + 0 ≠ 2)
        hx₁ hy₀
      have h00 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (0 : ℤ) + 0 ≠ 2)
        hx₀ hy₀
      have htot := hxWC y₀ (h02_le_WC hy₀)
      rw [hx_eq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h10, h00,
        add_zero, add_zero] at htot
      rw [h22, h21, htot, add_zero, add_zero]
    have hx₀0 : x₀ = 0 := by
      apply surfaceComplexPoincarePairing_nondegenerate toSpecS
      intro y
      obtain ⟨y₂, y₁, y₀, hy₂, hy₁, hy₀, rfl⟩ := surface_H2_decomp_three toSpecS y
      rw [map_add, map_add]
      have h01 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (0 : ℤ) + 1 ≠ 2)
        hx₀ hy₁
      have h00 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (0 : ℤ) + 0 ≠ 2)
        hx₀ hy₀
      have h12 := surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS (by omega : (1 : ℤ) + 2 ≠ 2)
        hx₁ hy₂
      have htot := hxWC y₂ (h20_le_WC hy₂)
      rw [hx_eq, hx₂0, zero_add, map_add, LinearMap.add_apply, h12, zero_add] at htot
      rw [htot, h01, h00, add_zero, add_zero]
    have hx_NS : x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses := by
      change complexificationMap _ x ∈ H.hodgePiece 1
      rw [hx_eq, hx₂0, hx₀0, zero_add, add_zero]; exact hx₁
    exact Submodule.disjoint_def.mp (surface_H2_isCompl_ns_transcendental toSpecS).disjoint
      x hx_NS hxT

/-- Helper: Bilinear Poincaré kernel `H²(S₁) × H²(S₂) → (H²(S₁) →ₗ[ℚ] H²(S₂))`. -/
private def surfaceProdKunnethBil {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 →ₗ[ℚ]
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2 →ₗ[ℚ]
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 →ₗ[ℚ]
     RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :=
  let P1 := smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
    (by omega)
  { toFun := fun u ↦
      { toFun := fun v ↦
          { toFun := fun x ↦ P1 u x • v
            map_add' := fun x₁ x₂ ↦ by rw [map_add, add_smul]
            map_smul' := fun q x ↦ by
              change P1 u (q • x) • v = q • (P1 u x • v)
              rw [map_smul, smul_eq_mul, mul_smul] }
        map_add' := fun v₁ v₂ ↦ by apply LinearMap.ext; intro x; exact smul_add _ v₁ v₂
        map_smul' := fun q v ↦ by apply LinearMap.ext; intro x; exact smul_comm _ q v }
    map_add' := fun u₁ u₂ ↦ by
      apply LinearMap.ext; intro v; apply LinearMap.ext; intro x
      change P1 (u₁ + u₂) x • v = P1 u₁ x • v + P1 u₂ x • v
      rw [map_add, LinearMap.add_apply, add_smul]
    map_smul' := fun q u ↦ by
      apply LinearMap.ext; intro v; apply LinearMap.ext; intro x
      change P1 (q • u) x • v = q • (P1 u x • v)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul] }

/-- Helper: Poincaré correspondence `H²(S₁) →ₗ[ℚ] H²(S₂)` from the `H²(S₁) ⊗ H²(S₂)` Künneth component. -/
private def surfaceProdKunnethToHom {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂] :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 →ₗ[ℚ]
    (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2 →ₗ[ℚ]
     RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :=
  let proj2 := (LinearMap.proj (2 : Fin 5)).comp
    (smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4).symm.toLinearMap
  (TensorProduct.lift (surfaceProdKunnethBil toSpecS₁ toSpecS₂)).comp proj2

/-- Helper: On an external product `u ⊠ v`, `surfaceProdKunnethToHom` yields `x ↦ ⟨u, x⟩ • v`. -/
private lemma surfaceProdKunnethToHom_externalProd {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2)
    (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :
    surfaceProdKunnethToHom toSpecS₁ toSpecS₂
      (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u v) x =
      (smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
        (by omega) u x) • v := by
  let K := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
  have hK : K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u v) =
      Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v) := by
    apply K.injective; rw [K.apply_symm_apply]
    change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v))
    rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
    · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (TensorProduct.lift (surfaceProdKunnethBil toSpecS₁ toSpecS₂)
    (K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u v) (2 : Fin 5))) x = _
  rw [hK, Pi.single_eq_same, TensorProduct.lift.tmul]
  rfl

/-- Helper: For `α` in `surfaceProdTranscendentalSubspace`, `surfaceProdKunnethToHom α` vanishes on
`T(S₁)` only when `α = 0`, and its image lies in `T(S₂)`! -/
private lemma surfaceProdKunnethToHom_transcendental_props {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ surfaceProdTranscendentalSubspace toSpecS₁ toSpecS₂) :
    (∀ x, surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x ∈ surfaceTranscendentalSubspace toSpecS₂) ∧
    (∀ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2),
      x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses →
      surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x = 0) ∧
    ((∀ x ∈ surfaceTranscendentalSubspace toSpecS₁,
        surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x = 0) → α = 0) := by
  have hran : ∀ x, surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x ∈
      surfaceTranscendentalSubspace toSpecS₂ := by
    intro x
    refine Submodule.span_induction
      (p := fun z _ ↦ surfaceProdKunnethToHom toSpecS₁ toSpecS₂ z x ∈
        surfaceTranscendentalSubspace toSpecS₂)
      ?_ (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
      (fun q _ _ h ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ q h) hα
    rintro _ ⟨u, _, v, hv, rfl⟩
    rw [surfaceProdKunnethToHom_externalProd]
    exact Submodule.smul_mem _ _ hv
  have hNS : ∀ (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2),
      x ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses →
      surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun z _ ↦ surfaceProdKunnethToHom toSpecS₁ toSpecS₂ z x = 0)
      ?_ (by rw [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
      (fun q _ _ h ↦ by rw [map_smul, LinearMap.smul_apply, h, smul_zero]) hα
    rintro _ ⟨u, hu, v, _, rfl⟩
    rw [surfaceProdKunnethToHom_externalProd, hu x hx, zero_smul]
  refine ⟨hran, hNS, fun hT0 ↦ ?_⟩
  have hall0 : surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α = 0 := by
    apply LinearMap.ext; intro x
    let NS₁ : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :=
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses
    have hc1 : IsCompl NS₁ (surfaceTranscendentalSubspace toSpecS₁) :=
      surface_H2_isCompl_ns_transcendental toSpecS₁
    let x₁ := Submodule.projectionOnto NS₁ (surfaceTranscendentalSubspace toSpecS₁) hc1 x
    let x₂ := Submodule.projectionOnto (surfaceTranscendentalSubspace toSpecS₁) NS₁ hc1.symm x
    have hx_add : x₁.val + x₂.val = x := isCompl_projectionOnto_add hc1 x
    rw [← hx_add, map_add, hNS x₁.val x₁.prop, hT0 x₂.val x₂.prop, add_zero]; rfl
  let K := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
  have hsingle : α = K (Pi.single (2 : Fin 5) (K.symm α (2 : Fin 5))) := by
    refine Submodule.span_induction
      (p := fun z _ ↦ z = K (Pi.single (2 : Fin 5) (K.symm z (2 : Fin 5))))
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by
        conv_lhs => rw [h₁, h₂]
        rw [← map_add, ← Pi.single_add, map_add, Pi.add_apply])
      (fun q z _ h ↦ by
        conv_lhs => rw [h]
        rw [← map_smul, ← Pi.single_smul, map_smul, Pi.smul_apply]) hα
    rintro _ ⟨u, _, v, _, rfl⟩
    have hK : K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u v) =
        Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v) := by
      apply K.injective; rw [K.apply_symm_apply]
      change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (2 : Fin 5) (u ⊗ₜ[ℚ] v))
      rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
      · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hK, Pi.single_eq_same, ← hK, K.apply_symm_apply]
  let H1 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2
  have : Module.Finite ℚ H2 :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₂) 2
  let b := Module.finBasis ℚ H2
  let t : H1 ⊗[ℚ] H2 := K.symm α (2 : Fin 5)
  have hexp : ∀ w : H1 ⊗[ℚ] H2,
      w = ∑ j, (TensorProduct.rid ℚ H1 (LinearMap.lTensor H1 (b.coord j) w)) ⊗ₜ[ℚ] b j := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, TensorProduct.add_tmul]
    | tmul u v =>
      conv_lhs => rw [← b.sum_repr v]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      rfl
  have ht0 : t = 0 := by
    rw [hexp t]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let u_j : H1 := TensorProduct.rid ℚ H1 (LinearMap.lTensor H1 (b.coord j) t)
    have hu_j0 : u_j = 0 := by
      apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2) (toSpecC := toSpecS₁)
        (k := 2) (by omega)
      apply LinearMap.ext; intro x
      have h0 : b.coord j (surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α x) = 0 := by
        rw [hall0, LinearMap.zero_apply, map_zero]
      have heval : ∀ w : H1 ⊗[ℚ] H2,
          b.coord j (TensorProduct.lift (surfaceProdKunnethBil toSpecS₁ toSpecS₂) w x) =
          smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁) (k := 2)
            (by omega) (TensorProduct.rid ℚ H1 (LinearMap.lTensor H1 (b.coord j) w)) x := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, map_add, map_add,
            LinearMap.add_apply]
        | tmul u v =>
          rw [TensorProduct.lift.tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
          change b.coord j ((smoothProjective_rationalPoincarePairing (d := 2) (toSpecC := toSpecS₁)
            (k := 2) (by omega) u x) • v) = _
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [map_zero, LinearMap.zero_apply, ← heval t]
      exact h0
    change u_j ⊗ₜ[ℚ] b j = 0
    rw [hu_j0, TensorProduct.zero_tmul]
  rw [hsingle]
  change K (Pi.single (2 : Fin 5) t) = 0
  rw [ht0, Pi.single_zero, map_zero]

/-- Helper: For `α ∈ surfaceProdTranscendentalHodge S₁ S₂`, `baseChange ℂ (kunnethToHom α)` maps the
piece `H^{r, 2 - r}(S₁)` into `H^{r, 2 - r}(S₂)` for every `r : ℤ`! -/
private lemma surfaceProdKunnethToHom_preserves_hodgePiece {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂)
    (r : ℤ)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2)}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece r) :
    LinearMap.baseChange ℂ (surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α) x ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂)
        2).hodgePiece r := by
  let H1 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2
  let H4 := RationalSingularCohomology
    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4
  let bilQ : H4 →ₗ[ℚ] H1 →ₗ[ℚ] H2 := surfaceProdKunnethToHom toSpecS₁ toSpecS₂
  have hbc_smul : ∀ (q : ℚ) (g : H1 →ₗ[ℚ] H2) (y : Complexification H1),
      LinearMap.baseChange ℂ (q • g) y = q • LinearMap.baseChange ℂ g y := by
    intro q g y
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb]
    | tmul d w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
        TensorProduct.tmul_smul]
  let evalH4 : Complexification H4 →ₗ[ℂ] Complexification H1 →ₗ[ℂ] Complexification H2 :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : ℂ ↦
          { toFun := fun z : H4 ↦ c • LinearMap.baseChange ℂ (bilQ z)
            map_add' := fun z₁ z₂ ↦ by rw [map_add, LinearMap.baseChange_add, smul_add]
            map_smul' := fun q z ↦ by
              apply LinearMap.ext; intro y
              change c • LinearMap.baseChange ℂ (bilQ (q • z)) y =
                q • (c • LinearMap.baseChange ℂ (bilQ z) y)
              rw [map_smul, hbc_smul, smul_comm] }
        map_add' := fun c₁ c₂ ↦ by
          apply LinearMap.ext; intro z; apply LinearMap.ext; intro y
          exact add_smul c₁ c₂ _
        map_smul' := fun c₁ c₂ ↦ by
          apply LinearMap.ext; intro z; apply LinearMap.ext; intro y
          exact mul_smul c₁ c₂ _ }
  have heval_ext : ∀ (u : Complexification H1) (v : Complexification H2) (y : Complexification H1),
      evalH4 (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
        (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u v)) y =
      (surfaceComplexPoincarePairing toSpecS₁ u y) • v := by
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
        | add y₁ y₂ h₁ h₂ =>
          rw [map_add, h₁, h₂, map_add, add_smul]
        | tmul c₃ y₃ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] v₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u₁ v₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          have hid : cohomCast (T := TopCat.of (ComplexPoints
              (fiberProdToSpecC toSpecS₁ toSpecS₂))) (by omega : 2 + 2 = 4) = LinearMap.id := rfl
          rw [hce, hid, LinearMap.baseChange_id, LinearMap.id_apply]
          dsimp only [evalH4]
          rw [TensorProduct.AlgebraTensorModule.lift_tmul]
          change ((c₁ * c₂) •
            LinearMap.baseChange ℂ (bilQ (smoothProjective_externalProd 2 2 u₁ v₂)))
            (c₃ ⊗ₜ[ℚ] y₃) = _
          rw [LinearMap.smul_apply, LinearMap.baseChange_tmul]
          change (c₁ * c₂) • (c₃ ⊗ₜ[ℚ] surfaceProdKunnethToHom toSpecS₁ toSpecS₂
            (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u₁ v₂) y₃) = _
          rw [surfaceProdKunnethToHom_externalProd, surfaceComplexPoincarePairing_tmul,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
            TensorProduct.smul_tmul', Rat.smul_def, smul_eq_mul, smul_eq_mul]
          congr 1; ring
  have heval_self : evalH4 (complexificationMap H4 α) x =
      LinearMap.baseChange ℂ (surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α) x := by
    change evalH4 ((1 : ℂ) ⊗ₜ[ℚ] α) x = _
    dsimp only [evalH4]
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    simp [bilQ]
  rw [← heval_self]
  let Ex : Complexification H4 →ₗ[ℂ] Complexification H2 :=
    (LinearMap.applyₗ x).comp evalH4
  let target : Submodule ℂ (Complexification H2) :=
    (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂) 2).hodgePiece r
  have hle : surfaceProdKunneth2HodgePieceC toSpecS₁ toSpecS₂ ≤
      Submodule.comap Ex target := by
    refine iSup_le fun r₁ ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    let u' : Complexification H1 := u
    let v' : Complexification H2 := v
    change evalH4 (LinearMap.baseChange ℂ (cohomCast (by omega : 2 + 2 = 4))
      (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
        (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u' v')) x ∈ target
    rw [heval_ext u' v' x]
    by_cases hsum : r₁ + r = 2
    · have hr₂ : 2 - r₁ = r := by omega
      rw [hr₂] at hv
      exact Submodule.smul_mem _ _ hv
    · rw [surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS₁ hsum hu hx, zero_smul]
      exact Submodule.zero_mem _
  exact hle hα.2

/-- Helper: On a surface, `T(S)_ℂ := range (baseChange ℂ T(S).subtype)` is precisely the set of elements
complex Poincaré-orthogonal to `NS(S)`. -/
private lemma surface_transcendental_complex_iff_orth_NS {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) :
    z ∈ LinearMap.range (LinearMap.baseChange ℂ (surfaceTranscendentalSubspace toSpecS).subtype) ↔
    ∀ (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2),
      y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses →
      surfaceComplexPoincarePairing toSpecS z (complexificationMap _ y) = 0 := by
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2
  let NS : Submodule ℚ H2 :=
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1).hodgeClasses
  let T := surfaceTranscendentalSubspace toSpecS
  constructor
  · rintro ⟨t, rfl⟩ y hy
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | tmul c u =>
      rw [LinearMap.baseChange_tmul]
      change surfaceComplexPoincarePairing toSpecS (c ⊗ₜ[ℚ] u.val) ((1 : ℂ) ⊗ₜ[ℚ] y) = 0
      rw [surfaceComplexPoincarePairing_tmul, u.prop y hy, Rat.cast_zero, mul_zero]
  · intro hz
    have hcompl := surface_H2_isCompl_ns_transcendental toSpecS
    let pNS := surfaceNSProj toSpecS
    let pT := surfaceTranscendentalProj toSpecS
    have hdecomp_all : ∀ w : Complexification H2,
        w = LinearMap.baseChange ℂ pNS w + LinearMap.baseChange ℂ pT w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        calc z₁ + z₂ = (LinearMap.baseChange ℂ pNS z₁ + LinearMap.baseChange ℂ pT z₁) +
              (LinearMap.baseChange ℂ pNS z₂ + LinearMap.baseChange ℂ pT z₂) :=
                congrArg₂ (· + ·) h₁ h₂
          _ = LinearMap.baseChange ℂ pNS (z₁ + z₂) + LinearMap.baseChange ℂ pT (z₁ + z₂) := by
                rw [map_add, map_add]; abel
      | tmul c u =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
        congr 1
        exact (isCompl_projectionOnto_add hcompl u).symm
    have hdecomp : z = LinearMap.baseChange ℂ pNS z + LinearMap.baseChange ℂ pT z :=
      hdecomp_all z
    have hpNS_in : LinearMap.baseChange ℂ pNS z ∈
        LinearMap.range (LinearMap.baseChange ℂ NS.subtype) := by
      have hp_eq : pNS = NS.subtype.comp (Submodule.projectionOnto NS T hcompl) := rfl
      rw [hp_eq, LinearMap.baseChange_comp]
      exact ⟨LinearMap.baseChange ℂ (Submodule.projectionOnto NS T hcompl) z, rfl⟩
    have hpT_zero_all : ∀ (w : Complexification H2), ∀ y ∈ NS,
        surfaceComplexPoincarePairing toSpecS (LinearMap.baseChange ℂ pT w)
          (complexificationMap _ y) = 0 := by
      intro w y hy
      induction w using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
      | tmul c u =>
        rw [LinearMap.baseChange_tmul]
        change surfaceComplexPoincarePairing toSpecS (c ⊗ₜ[ℚ] pT u) ((1 : ℂ) ⊗ₜ[ℚ] y) = 0
        have hpTu : pT u ∈ T := (Submodule.projectionOnto T NS hcompl.symm u).prop
        rw [surfaceComplexPoincarePairing_tmul, hpTu y hy, Rat.cast_zero, mul_zero]
    have hpT_zero : ∀ y ∈ NS,
        surfaceComplexPoincarePairing toSpecS (LinearMap.baseChange ℂ pT z)
          (complexificationMap _ y) = 0 := hpT_zero_all z
    have hpNS_zero : LinearMap.baseChange ℂ pNS z = 0 := by
      have hzero_NS : ∀ y ∈ NS,
          surfaceComplexPoincarePairing toSpecS (LinearMap.baseChange ℂ pNS z)
            (complexificationMap _ y) = 0 := by
        intro y hy
        have h1 := hz y hy
        rw [hdecomp, map_add, LinearMap.add_apply, hpT_zero y hy, add_zero] at h1
        exact h1
      have hzero_T : ∀ y ∈ T,
          surfaceComplexPoincarePairing toSpecS (LinearMap.baseChange ℂ pNS z)
            (complexificationMap _ y) = 0 := by
        intro y hy
        have hpair : ∀ w : Complexification NS,
            surfaceComplexPoincarePairing toSpecS (LinearMap.baseChange ℂ NS.subtype w)
              (complexificationMap _ y) = 0 := by
          intro w
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
          | tmul c u =>
            rw [LinearMap.baseChange_tmul]
            change surfaceComplexPoincarePairing toSpecS (c ⊗ₜ[ℚ] u.val) ((1 : ℂ) ⊗ₜ[ℚ] y) = 0
            rw [surfaceComplexPoincarePairing_tmul,
              surface_rationalPoincarePairing_symm toSpecS u.val y, hy u.val u.prop,
              Rat.cast_zero, mul_zero]
        rcases hpNS_in with ⟨w, hw⟩
        rw [← hw]
        exact hpair w
      apply surfaceComplexPoincarePairing_nondegenerate toSpecS
      intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | tmul c v =>
        have hv_add : pNS v + pT v = v := isCompl_projectionOnto_add hcompl v
        have hv₁ : pNS v ∈ NS := (Submodule.projectionOnto NS T hcompl v).prop
        have hv₂ : pT v ∈ T := (Submodule.projectionOnto T NS hcompl.symm v).prop
        rw [← hv_add, TensorProduct.tmul_add, map_add]
        have hsm : ∀ u : H2, c ⊗ₜ[ℚ] u = c • complexificationMap H2 u := fun u ↦ by
          change c ⊗ₜ[ℚ] u = c • ((1 : ℂ) ⊗ₜ[ℚ] u)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm (pNS v), hsm (pT v), map_smul, map_smul, hzero_NS (pNS v) hv₁,
          hzero_T (pT v) hv₂, smul_zero, add_zero]
    rw [hdecomp, hpNS_zero, zero_add]
    have hp_eq : pT = T.subtype.comp (Submodule.projectionOnto T NS hcompl.symm) := rfl
    rw [hp_eq, LinearMap.baseChange_comp]
    exact ⟨LinearMap.baseChange ℂ (Submodule.projectionOnto T NS hcompl.symm) z, rfl⟩

/-- Helper: Kernel/image compatibility of `W_ℂ := range (baseChange ℂ W.subtype)` with `H^{r, 2 - r}` —
for `α ∈ surfaceProdTranscendentalHodge`, `ker(T_α)` and `range(T_α)` are each Hodge substructures! -/
private lemma surfaceProdTranscendentalHodge_ker_and_range_hodge {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    {α : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4}
    (hα : α ∈ surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂) :
    let f := surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α
    let T₁ := surfaceTranscendentalSubspace toSpecS₁
    let T₂ := surfaceTranscendentalSubspace toSpecS₂
    let K := T₁ ⊓ LinearMap.ker f
    let R := LinearMap.range f
    let H₁ := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁) 2
    let H₂ := smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂) 2
    let KC := LinearMap.range (LinearMap.baseChange ℂ K.subtype)
    let RC := LinearMap.range (LinearMap.baseChange ℂ R.subtype)
    (K ≤ T₁) ∧ (R ≤ T₂) ∧
    (KC ≤ (KC ⊓ H₁.hodgePiece 2) ⊔ (KC ⊓ H₁.hodgePiece 1) ⊔ (KC ⊓ H₁.hodgePiece 0)) ∧
    (RC ≤ (RC ⊓ H₂.hodgePiece 2) ⊔ (RC ⊓ H₂.hodgePiece 1) ⊔ (RC ⊓ H₂.hodgePiece 0)) := by
  intro f T₁ T₂ K R H₁ H₂ KC RC
  have hprops := surfaceProdKunnethToHom_transcendental_props toSpecS₁ toSpecS₂ hα.1
  have hRle : R ≤ T₂ := by rintro _ ⟨x, rfl⟩; exact hprops.1 x
  have hKC_eq : ∀ z : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2),
      z ∈ KC ↔
      z ∈ LinearMap.range (LinearMap.baseChange ℂ T₁.subtype) ∧
      LinearMap.baseChange ℂ f z = 0 := by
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
          change c ⊗ₜ[ℚ] f u.val = 0
          rw [LinearMap.mem_ker.mp u.prop.2, TensorProduct.tmul_zero]
    · rintro ⟨hzT, hfz⟩
      have : Module.Finite ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :=
        smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₁) 2
      let K' : Submodule ℚ T₁ := K.comap T₁.subtype
      obtain ⟨L', hKL'⟩ := Submodule.exists_isCompl K'
      rcases hzT with ⟨u, rfl⟩
      let pK := Submodule.projectionOnto K' L' hKL'
      let pL := Submodule.projectionOnto L' K' hKL'.symm
      have hu_eq_all : ∀ w : Complexification T₁,
          w = LinearMap.baseChange ℂ (K'.subtype.comp pK) w +
            LinearMap.baseChange ℂ (L'.subtype.comp pL) w := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ =>
          calc u₁ + u₂ =
                (LinearMap.baseChange ℂ (K'.subtype.comp pK) u₁ +
                  LinearMap.baseChange ℂ (L'.subtype.comp pL) u₁) +
                (LinearMap.baseChange ℂ (K'.subtype.comp pK) u₂ +
                  LinearMap.baseChange ℂ (L'.subtype.comp pL) u₂) :=
                  congrArg₂ (· + ·) h₁ h₂
            _ = LinearMap.baseChange ℂ (K'.subtype.comp pK) (u₁ + u₂) +
                LinearMap.baseChange ℂ (L'.subtype.comp pL) (u₁ + u₂) := by
                  rw [map_add, map_add]; abel
        | tmul c v =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
          congr 1
          exact (isCompl_projectionOnto_add hKL' v).symm
      have hu_eq := hu_eq_all u
      let gL : L' →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2 :=
        (f.comp T₁.subtype).comp L'.subtype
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
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | tmul c x => simp [LinearMap.baseChange_tmul]
      have hL0 : LinearMap.baseChange ℂ pL u = 0 := by
        have hfg : LinearMap.baseChange ℂ gL (LinearMap.baseChange ℂ pL u) = 0 := by
          have h1 : LinearMap.baseChange ℂ f (LinearMap.baseChange ℂ T₁.subtype
              (LinearMap.baseChange ℂ (K'.subtype.comp pK) u)) = 0 := by
            have hcomp : ((f.comp T₁.subtype).comp K'.subtype).comp pK = 0 := by
              apply LinearMap.ext; intro v
              change f (pK v).val.val = 0
              exact LinearMap.mem_ker.mp (pK v).prop.2
            rw [hbc, hbc, ← LinearMap.comp_assoc, hcomp, LinearMap.baseChange_zero,
              LinearMap.zero_apply]
          have h2 : LinearMap.baseChange ℂ f (LinearMap.baseChange ℂ T₁.subtype
              (LinearMap.baseChange ℂ (L'.subtype.comp pL) u)) =
              LinearMap.baseChange ℂ gL (LinearMap.baseChange ℂ pL u) := by
            rw [hbc, hbc, hbc]; rfl
          rw [hu_eq, map_add, map_add, h1, zero_add, h2] at hfz
          exact hfz
        have h3 := congrArg (LinearMap.baseChange ℂ gL_inv) hfg
        rw [hbc, hgL_inv, LinearMap.baseChange_id, LinearMap.id_apply, map_zero] at h3
        exact h3
      have hu_K : u = LinearMap.baseChange ℂ (K'.subtype.comp pK) u := by
        calc u = LinearMap.baseChange ℂ (K'.subtype.comp pK) u +
              LinearMap.baseChange ℂ (L'.subtype.comp pL) u := hu_eq
          _ = LinearMap.baseChange ℂ (K'.subtype.comp pK) u := by
              rw [← hbc L'.subtype pL, hL0, map_zero, add_zero]
      rw [hu_K]
      let incl : K' →ₗ[ℚ] K :=
        { toFun := fun v ↦ ⟨v.val.val, v.prop⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hincl_all : ∀ w : Complexification T₁,
          LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ (incl.comp pK) w) =
            LinearMap.baseChange ℂ T₁.subtype (LinearMap.baseChange ℂ (K'.subtype.comp pK) w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
        | tmul c v => simp [LinearMap.baseChange_tmul, incl]
      exact ⟨LinearMap.baseChange ℂ (incl.comp pK) u, hincl_all u⟩
  have hKC_hodge :
      KC ≤ (KC ⊓ H₁.hodgePiece 2) ⊔ (KC ⊓ H₁.hodgePiece 1) ⊔ (KC ⊓ H₁.hodgePiece 0) := by
    intro z hz
    obtain ⟨hzT, hfz⟩ := (hKC_eq z).mp hz
    obtain ⟨z₂, z₁, z₀, hz₂, hz₁, hz₀, hz_eq⟩ := surface_H2_decomp_three toSpecS₁ z
    have hz₂T : z₂ ∈ LinearMap.range (LinearMap.baseChange ℂ T₁.subtype) :=
      (surface_transcendental_complex_iff_orth_NS toSpecS₁ z₂).mpr fun y hy ↦
        surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS₁ (by omega : (2 : ℤ) + 1 ≠ 2) hz₂ hy
    have hz₀T : z₀ ∈ LinearMap.range (LinearMap.baseChange ℂ T₁.subtype) :=
      (surface_transcendental_complex_iff_orth_NS toSpecS₁ z₀).mpr fun y hy ↦
        surfaceComplexPoincarePairing_eq_zero_of_ne toSpecS₁ (by omega : (0 : ℤ) + 1 ≠ 2) hz₀ hy
    have hz₁T : z₁ ∈ LinearMap.range (LinearMap.baseChange ℂ T₁.subtype) := by
      have h1 : z₁ = z - z₂ - z₀ := by rw [hz_eq]; abel
      rw [h1]; exact Submodule.sub_mem _ (Submodule.sub_mem _ hzT hz₂T) hz₀T
    let w₂ : Complexification H₂.carrier := LinearMap.baseChange ℂ f z₂
    let w₁ : Complexification H₂.carrier := LinearMap.baseChange ℂ f z₁
    let w₀ : Complexification H₂.carrier := LinearMap.baseChange ℂ f z₀
    have hfz₂ : w₂ ∈ H₂.hodgePiece 2 :=
      surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 2 hz₂
    have hfz₁ : w₁ ∈ H₂.hodgePiece 1 :=
      surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 1 hz₁
    have hfz₀ : w₀ ∈ H₂.hodgePiece 0 :=
      surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 0 hz₀
    rw [hz_eq, map_add, map_add] at hfz
    have hfz_w : w₂ + w₁ + w₀ = 0 := hfz
    have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      H₂.isInternal).1
    have hfz₂0 : LinearMap.baseChange ℂ f z₂ = 0 := by
      have hmem_other : w₂ ∈ ⨆ (q : ℤ) (_ : q ≠ 2), H₂.hodgePiece q := by
        have heq : w₂ = -(w₁ + w₀) := by
          rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hfz_w
        rw [heq]
        refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
        · exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) hfz₁)
        · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide) hfz₀)
      exact Submodule.disjoint_def.mp (hind 2) w₂ hfz₂ hmem_other
    have hfz₁0 : LinearMap.baseChange ℂ f z₁ = 0 := by
      have hmem_other : w₁ ∈ ⨆ (q : ℤ) (_ : q ≠ 1), H₂.hodgePiece q := by
        have heq : w₁ = -w₀ := by
          rw [show w₂ = 0 from hfz₂0, zero_add] at hfz_w
          exact eq_neg_of_add_eq_zero_left hfz_w
        rw [heq]
        exact Submodule.neg_mem _ (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem (by decide) hfz₀))
      exact Submodule.disjoint_def.mp (hind 1) w₁ hfz₁ hmem_other
    have hfz₀0 : LinearMap.baseChange ℂ f z₀ = 0 := by
      rwa [show w₂ = 0 from hfz₂0, show w₁ = 0 from hfz₁0, zero_add, zero_add] at hfz_w
    change z ∈ _
    rw [hz_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨(hKC_eq z₂).mpr ⟨hz₂T, hfz₂0⟩, hz₂⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨(hKC_eq z₁).mpr ⟨hz₁T, hfz₁0⟩, hz₁⟩)
    · exact Submodule.mem_sup_right ⟨(hKC_eq z₀).mpr ⟨hz₀T, hfz₀0⟩, hz₀⟩
  have hRC_eq : RC = LinearMap.range (LinearMap.baseChange ℂ f) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul c y =>
        rw [LinearMap.baseChange_tmul]
        rcases y.prop with ⟨x, hx⟩
        refine ⟨c ⊗ₜ[ℚ] x, ?_⟩
        rw [LinearMap.baseChange_tmul, hx]; rfl
    · rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul c x =>
        rw [LinearMap.baseChange_tmul]
        refine ⟨c ⊗ₜ[ℚ] ⟨f x, x, rfl⟩, ?_⟩
        rw [LinearMap.baseChange_tmul]; rfl
  have hRC_hodge :
      RC ≤ (RC ⊓ H₂.hodgePiece 2) ⊔ (RC ⊓ H₂.hodgePiece 1) ⊔ (RC ⊓ H₂.hodgePiece 0) := by
    intro w hw
    rw [hRC_eq] at hw
    rcases hw with ⟨x, rfl⟩
    obtain ⟨x₂, x₁, x₀, hx₂, hx₁, hx₀, hx_eq⟩ := surface_H2_decomp_three toSpecS₁ x
    rw [hx_eq, map_add, map_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        ⟨hRC_eq.symm ▸ ⟨x₂, rfl⟩,
          surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 2 hx₂⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨hRC_eq.symm ▸ ⟨x₁, rfl⟩,
          surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 1 hx₁⟩)
    · exact Submodule.mem_sup_right
        ⟨hRC_eq.symm ▸ ⟨x₀, rfl⟩,
          surfaceProdKunnethToHom_preserves_hodgePiece toSpecS₁ toSpecS₂ hα 0 hx₀⟩
  exact ⟨inf_le_left, hRle, hKC_hodge, hRC_hodge⟩

/-- **SCHUR CLOSURE I (`surface_prod_transcendentalHodge_eq_bot_of_simple_dim_lt`)**:
For **EVERY** pair of smooth projective surfaces `(S₁, S₂)` satisfying `dim_ℂ H^{2, 0}(S₁) = 1`
(`T(S₁)` simple!) and `dim_ℚ T(S₂) < dim_ℚ T(S₁)` (with arbitrary `p_g(S₂)`!):
`(T(S₁) ⊠ T(S₂)) ∩ Hdg²(S₁ × S₂) = ⊥`! -/
theorem surface_prod_transcendentalHodge_eq_bot_of_simple_dim_lt {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (hdim : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) <
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁)) :
    surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro α hα
  let f := surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α
  let T₁ := surfaceTranscendentalSubspace toSpecS₁
  let T₂ := surfaceTranscendentalSubspace toSpecS₂
  have hKR := surfaceProdTranscendentalHodge_ker_and_range_hodge toSpecS₁ toSpecS₂ hα
  have hprops := surfaceProdKunnethToHom_transcendental_props toSpecS₁ toSpecS₂ hα.1
  have hsimp := surface_transcendental_simple_of_h20_eq_one toSpecS₁ h20 (T₁ ⊓ LinearMap.ker f)
    hKR.1 hKR.2.2.1
  have hne_bot : T₁ ⊓ LinearMap.ker f ≠ ⊥ := by
    intro hbot
    let fT : T₁ →ₗ[ℚ] T₂ :=
      { toFun := fun x ↦ ⟨f x.val, hprops.1 x.val⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add f x₁.val x₂.val)
        map_smul' := fun q x ↦ Subtype.ext (map_smul f q x.val) }
    have hinj : Function.Injective fT := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      have hxK : x.val ∈ T₁ ⊓ LinearMap.ker f := ⟨x.prop, congrArg Subtype.val hx⟩
      rw [hbot, Submodule.mem_bot] at hxK; exact hxK
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2) :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₂) 2
    have hle : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) ≤
        Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hKeq : T₁ ⊓ LinearMap.ker f = T₁ := hsimp.resolve_left hne_bot
  exact hprops.2.2 fun x hx ↦ by
    have hm : x ∈ T₁ ⊓ LinearMap.ker f := hKeq.symm ▸ hx
    exact LinearMap.mem_ker.mp hm.2

/-- **SCHUR CLOSURE II (`surface_prod_transcendentalHodge_eq_bot_of_h20_one_diff_dim`)**:
For **ANY** two smooth projective surfaces satisfying `dim_ℂ H^{2, 0}(S₁) = dim_ℂ H^{2, 0}(S₂) = 1`
and `dim_ℚ T(S₁) ≠ dim_ℚ T(S₂)` (any two K3 surfaces with `ρ(K3₁) ≠ ρ(K3₂)`!):
`(T(S₁) ⊠ T(S₂)) ∩ Hdg²(S₁ × S₂) = ⊥`! -/
theorem surface_prod_transcendentalHodge_eq_bot_of_h20_one_diff_dim {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₁ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hne : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) ≠
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂)) :
    surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂ = ⊥ := by
  by_cases hlt : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) <
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁)
  · exact surface_prod_transcendentalHodge_eq_bot_of_simple_dim_lt toSpecS₁ toSpecS₂ h20₁ hlt
  · have hlt' : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) <
        Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) := by omega
    rw [Submodule.eq_bot_iff]; intro α hα
    let f := surfaceProdKunnethToHom toSpecS₁ toSpecS₂ α
    let T₁ := surfaceTranscendentalSubspace toSpecS₁
    let T₂ := surfaceTranscendentalSubspace toSpecS₂
    have hKR := surfaceProdTranscendentalHodge_ker_and_range_hodge toSpecS₁ toSpecS₂ hα
    have hprops := surfaceProdKunnethToHom_transcendental_props toSpecS₁ toSpecS₂ hα.1
    have hsimp := surface_transcendental_simple_of_h20_eq_one toSpecS₂ h20₂ (LinearMap.range f)
      hKR.2.1 hKR.2.2.2
    have hne_top : LinearMap.range f ≠ T₂ := by
      intro heq
      let fT : T₁ →ₗ[ℚ] T₂ :=
        { toFun := fun x ↦ ⟨f x.val, hprops.1 x.val⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add f x₁.val x₂.val)
          map_smul' := fun q x ↦ Subtype.ext (map_smul f q x.val) }
      have hsurj : Function.Surjective fT := by
        intro y
        have hyR : y.val ∈ LinearMap.range f := heq.symm ▸ y.prop
        rcases hyR with ⟨x, hx⟩
        let NS₁ : Submodule ℚ
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :=
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
            (toSpecC := toSpecS₁) 1).hodgeClasses
        have hc1 : IsCompl NS₁ T₁ := surface_H2_isCompl_ns_transcendental toSpecS₁
        let x₁ := Submodule.projectionOnto NS₁ T₁ hc1 x
        let x₂ := Submodule.projectionOnto T₁ NS₁ hc1.symm x
        have hx_add : x₁.val + x₂.val = x := isCompl_projectionOnto_add hc1 x
        refine ⟨⟨x₂.val, x₂.prop⟩, Subtype.ext ?_⟩
        change f x₂.val = y.val
        rw [← hx_add, map_add, hprops.2.1 x₁.val x₁.prop, zero_add] at hx
        exact hx
      have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) :=
        smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₁) 2
      have hle : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) ≤
          Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      omega
    have hRbot : LinearMap.range f = ⊥ := hsimp.resolve_right hne_top
    exact hprops.2.2 fun x _ ↦ by
      have hm : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [hRbot, Submodule.mem_bot] at hm; exact hm

end SurfaceTranscendentalSimplicity

-- === SECTION 2: Distinct-Picard `K3 × K3`, `K3 × (E₁ × E₂)` and New Non-One-Way 4-Folds ===

section DiffPicardAndK3EllipticProducts

/-- Helper: On two surfaces `S₁, S₂`, if `H^{2,0}(S₁) ≠ ⊥` and `H^{2,0}(S₂) ≠ ⊥`, then
`H^{4,0}(S₁ × S₂) ≠ ⊥` and `¬ HasCohomologicalDiagonalDecomposition (d := 4) (S₁ × S₂)`! -/
private lemma surface_prod_hodgePiece_4_0_ne_bot_of_h20_ne_bot {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h₁ : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece 2 ≠ ⊥)
    (h₂ : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂)
      2).hodgePiece 2 ≠ ⊥) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS₁ toSpecS₂) := by
  let H1 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₂)) 2
  obtain ⟨ω₁₀, hω₁_mem, hω₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
  obtain ⟨ω₂₀, hω₂_mem, hω₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂
  let ω₁ : Complexification H1 := ω₁₀
  let ω₂ : Complexification H2 := ω₂₀
  let z := smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
    (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 ω₁ ω₂
  have hz_mem : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 4 := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 4]
    refine Submodule.mem_iSup_of_mem (2 : Fin 5)
      (Submodule.mem_iSup_of_mem (2 : ℤ) (Submodule.subset_span ⟨ω₁, hω₁_mem, ω₂, hω₂_mem, ?_⟩))
    have hid : cohomCast (T := TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂)))
        (by omega : (2 : Fin 5).val + (4 - (2 : Fin 5).val) = 4) = LinearMap.id := rfl
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hz_ne : z ≠ 0 := by
    have : Module.Finite ℚ H1 :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₁) 2
    have : Module.Finite ℚ H2 :=
      smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS₂) 2
    let b₁ := Module.finBasis ℚ H1
    let b₂ := Module.finBasis ℚ H2
    have hex : ∀ {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
        (b : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V) {w : Complexification V},
        w ≠ 0 → ∃ i, TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) w) ≠ 0 := by
      intro V _ _ _ b w hw
      by_contra hall; push Not at hall; apply hw
      have hexp : ∀ x : Complexification V,
          x = ∑ i, (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)) ⊗ₜ[ℚ] b i := by
        intro x
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ h₁' h₂' =>
          conv_lhs => rw [h₁', h₂']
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
      rw [hexp w]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul]
    obtain ⟨i₁, hi₁⟩ := hex b₁ (show ω₁ ≠ 0 from hω₁_ne)
    obtain ⟨i₂, hi₂⟩ := hex b₂ (show ω₂ ≠ 0 from hω₂_ne)
    let K := smoothProjective_kunneth_equiv (d₁ := 2) (d₂ := 2)
      (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4
    let proj2 : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4 →ₗ[ℚ] (H1 ⊗[ℚ] H2) :=
      (LinearMap.proj (2 : Fin 5)).comp K.symm.toLinearMap
    let mulB := TensorProduct.lift
      ((LinearMap.mul ℚ ℚ).comp (b₁.coord i₁) |>.compl₂ (b₂.coord i₂))
    let ψ : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) →ₗ[ℚ] ℂ :=
      ((TensorProduct.rid ℚ ℂ).toLinearMap.comp
        ((LinearMap.baseChange ℂ mulB).restrictScalars ℚ)).comp
        ((LinearMap.baseChange ℂ proj2).restrictScalars ℚ)
    have hψ_ext : ∀ (x : Complexification H1) (y : Complexification H2),
        ψ (smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
          (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 x y) =
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b₁.coord i₁) x)) *
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b₂.coord i₂) y)) := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁' h₂' =>
        simp only [map_add, LinearMap.add_apply]; rw [h₁', h₂', add_mul]
      | tmul c₁ u₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁' h₂' => simp only [map_add]; rw [h₁', h₂', mul_add]
        | tmul c₂ u₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
                (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          have hK : K.symm (smoothProjective_externalProd (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 2 2 u₁ u₂) =
              Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂) := by
            apply K.injective; rw [K.apply_symm_apply]
            change _ = smoothProjective_kunnethMap (d₁ := 2) (d₂ := 2)
              (toSpecX := toSpecS₁) (toSpecY := toSpecS₂) 4 (Pi.single (2 : Fin 5) (u₁ ⊗ₜ[ℚ] u₂))
            rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (2 : Fin 5)]
            · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
            · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hce]
          dsimp only [ψ, mulB, proj2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul, LinearMap.proj_apply]
          change TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ _
            ((c₁ * c₂) ⊗ₜ[ℚ] (K.symm _ (2 : Fin 5)))) = _
          rw [hK, Pi.single_eq_same]
          change ((b₁.coord i₁ u₁ * b₂.coord i₂ u₂ : ℚ) • (c₁ * c₂)) =
            ((b₁.coord i₁ u₁) • c₁) * ((b₂.coord i₂ u₂) • c₂)
          rw [Rat.smul_def, Rat.smul_def, Rat.smul_def, Rat.cast_mul]; ring
    intro h0
    have h1 := congrArg ψ h0
    dsimp only [z] at h1
    rw [map_zero, hψ_ext] at h1
    exact mul_ne_zero hi₁ hi₂ h1
  have h40 : (smoothProjective_canonicalPureHodgeStructure (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 4 ≠ ⊥ := by
    intro hbot
    exact hz_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hz_mem))
  have hnd : ¬ HasCohomologicalDiagonalDecomposition (d := 2 + 2)
      (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
    not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 2 + 2)
      (fiberProdToSpecC toSpecS₁ toSpecS₂) h40
  have hcast : ∀ {a b : ℕ} (hab : a = b)
      (ha : SmoothOfRelativeDimension a (fiberProdToSpecC toSpecS₁ toSpecS₂))
      (hb : SmoothOfRelativeDimension b (fiberProdToSpecC toSpecS₁ toSpecS₂)),
      ((@smoothProjective_canonicalPureHodgeStructure _ a (fiberProdToSpecC toSpecS₁ toSpecS₂)
        ha _ 4).hodgePiece 4 ≠ ⊥ ∧
        ¬ @HasCohomologicalDiagonalDecomposition _ a
            (fiberProdToSpecC toSpecS₁ toSpecS₂) ha _) →
      ((@smoothProjective_canonicalPureHodgeStructure _ b (fiberProdToSpecC toSpecS₁ toSpecS₂)
        hb _ 4).hodgePiece 4 ≠ ⊥ ∧
        ¬ @HasCohomologicalDiagonalDecomposition _ b
            (fiberProdToSpecC toSpecS₁ toSpecS₂) hb _) := by
    rintro _ _ rfl ha hb h; rw [Subsingleton.elim hb ha]; exact h
  exact hcast (a := 2 + 2) (b := 4) rfl
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2))
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)) ⟨h40, hnd⟩

/-- **4-FOLD CLAY HODGE & `DefectAlgebra = 0` FOR SIMPLE `T(S₁)` AND `dim T(S₂) < dim T(S₁)`
(`surface_prod_clayHodge_of_simple_transcendental_dim_lt`)**:
For **ANY** two smooth projective surfaces satisfying `dim_ℂ H^{2, 0}(S₁) = 1` and
`dim_ℚ T(S₂) < dim_ℚ T(S₁)` (`S₂` with arbitrary `p_g(S₂)`!):
1. Unconditional full `SatisfiesClayHodgeConjecture 4 (S₁ × S₂)`,
2. Under `Hdg¹(S₁) ≤ N¹_sm H²(S₁)`, `DefectAlgebra(S₁ × S₂, e) = 0` for every embedding `e`,
3. If `H^{2, 0}(S₂) ≠ ⊥`, then `H^{4, 0}(S₁ × S₂) ≠ ⊥` and no diagonal decomposition! -/
theorem surface_prod_clayHodge_of_simple_transcendental_dim_lt {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (hdim : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂) <
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS₁ toSpecS₂)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) ∧
    ((smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂)
        2).hodgePiece 2 ≠ ⊥ →
      (smoothProjective_canonicalPureHodgeStructure (d := 4)
        (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 4 ≠ ⊥ ∧
      ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  have hbot := surface_prod_transcendentalHodge_eq_bot_of_simple_dim_lt toSpecS₁ toSpecS₂ h20 hdim
  have hmain := surface_prod_clayHodge_of_transcendental_morphism_span toSpecS₁ toSpecS₂
    (by rw [hbot]; exact bot_le)
  have h20_ne : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece 2 ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h20; omega
  exact ⟨hmain.1, hmain.2, fun h₂ ↦
    surface_prod_hodgePiece_4_0_ne_bot_of_h20_ne_bot toSpecS₁ toSpecS₂ h20_ne h₂⟩

/-- **UNCONDITIONAL FULL CLAY HODGE, `H^{4,0} ≠ ⊥` & `DefectAlgebra = 0` FOR THE PRODUCT OF ANY TWO
`K3` (AND `h^{2,0} = 1`) SURFACES WITH DISTINCT PICARD NUMBERS
(`surface_prod_clayHodge_of_h20_one_diff_transcendental_dim`)**:
The product `S₁ × S₂` of **ANY** two surfaces satisfying `dim_ℂ H^{2, 0}(S₁) = dim_ℂ H^{2, 0}(S₂) = 1`
and `dim_ℚ T(S₁) ≠ dim_ℚ T(S₂)` (in particular, any two K3 surfaces with distinct Picard numbers
`ρ(S₁) ≠ ρ(S₂)`!):
1. Satisfies unconditional full `SatisfiesClayHodgeConjecture 4 (S₁ × S₂)`,
2. Satisfies `H^{4, 0}(S₁ × S₂) ≠ ⊥` and `¬ HasCohomologicalDiagonalDecomposition`,
3. Under `Hdg¹(S₁) ≤ N¹_sm H²(S₁)`, `DefectAlgebra(S₁ × S₂, e) = 0` for every embedding `e`! -/
theorem surface_prod_clayHodge_of_h20_one_diff_transcendental_dim {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₁ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hne : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) ≠
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS₁ toSpecS₂)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) := by
  have hbot := surface_prod_transcendentalHodge_eq_bot_of_h20_one_diff_dim toSpecS₁ toSpecS₂
    h20₁ h20₂ hne
  have hmain := surface_prod_clayHodge_of_transcendental_morphism_span toSpecS₁ toSpecS₂
    (by rw [hbot]; exact bot_le)
  have hne₁ : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₁)
      2).hodgePiece 2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at h20₁; omega
  have hne₂ : (smoothProjective_canonicalPureHodgeStructure (d := 2) (toSpecC := toSpecS₂)
      2).hodgePiece 2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at h20₂; omega
  have h40 := surface_prod_hodgePiece_4_0_ne_bot_of_h20_ne_bot toSpecS₁ toSpecS₂ hne₁ hne₂
  exact ⟨hmain.1, h40.1, h40.2, hmain.2⟩

/-- Helper: The external product of two Hodge classes is a Hodge class
(`Hdg^p(X) ⊠ Hdg^q(Y) ⊆ Hdg^{p+q}`). -/
private lemma prod_externalProd_mem_hodgeClasses {X Y : Scheme.{u}} {d₁ d₂ p q : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    {u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    {v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hu : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
      (toSpecC := toSpecX) p).hodgeClasses)
    (hv : v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) q).hodgeClasses) :
    cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
      (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) u v) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) (p + q)).hodgeClasses := by
  let Hprod := RationalSingularCohomology
    (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * (p + q))
  have hmem_iSup : complexificationMap Hprod
      (cohomCast (by omega : 2 * p + 2 * q = 2 * (p + q))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * q) u v)) ∈
      ⨆ a : Fin (2 * (p + q) + 1), ⨆ r₁ : ℤ, Submodule.span ℂ
        {z : Complexification Hprod |
          ∃ x ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁) (toSpecC := toSpecX)
              a.val).hodgePiece r₁,
          ∃ y ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂) (toSpecC := toSpecY)
              (2 * (p + q) - a.val)).hodgePiece (((p + q : ℕ) : ℤ) - r₁),
          z = LinearMap.baseChange ℂ (cohomCast (by omega : a.val + (2 * (p + q) - a.val) =
              2 * (p + q)))
            (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) a.val (2 * (p + q) - a.val) x y)} := by
    let a : Fin (2 * (p + q) + 1) := ⟨2 * p, by omega⟩
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (p : ℤ) ?_)
    refine Submodule.subset_span ⟨complexificationMap _ u, hu,
      complexificationMap _ (cohomCast (by dsimp [a]; omega : 2 * q = 2 * (p + q) - a.val) v),
      ?_, ?_⟩
    · have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₁) (r₁ r₂ : ℤ)
          (hr : r₁ = r₂),
          complexificationMap _ w ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₂)
            (toSpecC := toSpecY) k₁).hodgePiece r₁ →
          complexificationMap _ (cohomCast hk w) ∈ (smoothProjective_canonicalPureHodgeStructure
            (d := d₂) (toSpecC := toSpecY) k₂).hodgePiece r₂ := by
        rintro _ _ rfl _ _ _ rfl hw; exact hw
      exact hcast (by dsimp [a]; omega) v (q : ℤ) (((p + q : ℕ) : ℤ) - (p : ℤ)) (by omega) hv
    · have haux : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : 2 * p + k₁ = 2 * (p + q))
          (h2 : 2 * p + k₂ = 2 * (p + q))
          (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k₁),
          complexificationMap _ (cohomCast h1 (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁ u w)) =
          LinearMap.baseChange ℂ (cohomCast h2)
            (smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₂
              (complexificationMap _ u) (complexificationMap _ (cohomCast hk w))) := by
        rintro k₁ _ rfl _ _ w
        change (1 : ℂ) ⊗ₜ[ℚ] cohomCast _ _ =
          LinearMap.baseChange ℂ (cohomCast _) (smoothProjective_complexExternalProd _ _
            ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] w))
        have hce : smoothProjective_complexExternalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁
            ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] w) =
            (1 : ℂ) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
              (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) k₁ u w := by
          dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
            LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
          rw [complexSingularCupProduct_tmul, mul_one]
        rw [hce, LinearMap.baseChange_tmul]
      exact haux (by dsimp [a]; omega) _ _ v
  change complexificationMap _ _ ∈ (smoothProjective_canonicalPureHodgeStructure (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY) (2 * (p + q))).hodgePiece ((p + q : ℕ) : ℤ)
  rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * (p + q)) ((p + q : ℕ) : ℤ)]
  exact hmem_iSup

/-- Helper: On a curve (`d = 1`), even-degree cohomology (`q ≤ 1`) is purely Hodge. -/
private lemma curve_evenCohom_hodgeClasses_eq_top {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (q : ℕ) (hq : q ≤ 1) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 1) (toSpecC := toSpecE)
      q).hodgeClasses = ⊤ := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) (2 * q)
  have hneg : ∀ r : ℤ, r < 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
    dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
      canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
    simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]; rfl
  have hgt1 : ∀ r : ℤ, (1 : ℤ) < r → V.hodgePiece r = ⊥ := fun r hr ↦ by
    have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := 1) (k := 2 * q)
      (r := r.toNat) (toSpecZ := toSpecE) (Or.inl (by omega))
    have heq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rwa [heq] at hbot
  have hsym_kill : ∀ r : ℤ, V.hodgePiece ((2 * q : ℕ) - r) = ⊥ → V.hodgePiece r = ⊥ := by
    intro r hb; rw [Submodule.eq_bot_iff]; intro z hz
    have hzc := V.hodgeSymmetry r z hz
    have h0 : complexificationConj V.carrier z = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ hzc)
    have h1 := congrArg (complexificationConj V.carrier) h0
    rw [complexificationConj_involutive, map_zero] at h1
    exact (Submodule.mem_bot ℂ).mpr h1
  have htop : V.hodgePiece (q : ℤ) = ⊤ := by
    have hi := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      V.isInternal).2
    rw [eq_top_iff, ← hi]; refine iSup_le fun s ↦ ?_
    by_cases hs : s = (q : ℤ)
    · subst hs; exact le_rfl
    · have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl
      · by_cases hlt : s < 0
        · rw [hneg s hlt]; exact bot_le
        · rw [hsym_kill s (hneg _ (by omega))]; exact bot_le
      · by_cases hlt : s < 0
        · rw [hneg s hlt]; exact bot_le
        by_cases hgt : (1 : ℤ) < s
        · rw [hgt1 s hgt]; exact bot_le
        · rw [hsym_kill s (hgt1 _ (by omega))]; exact bot_le
  rw [eq_top_iff]; intro v _; change complexificationMap V.carrier v ∈ V.hodgePiece (q : ℤ)
  rw [htop]; trivial

/-- Helper: For any two elliptic curves `E₁, E₂` (`finrank H¹ = 2`), `dim_ℚ T(E₁ × E₂) ≤ 4`. -/
private lemma ellipticProdSurface_transcendental_finrank_le_four {E₁ E₂ : Scheme.{u}}
    (toSpecE₁ : E₁ ⟶ SpecComplex.{u}) (toSpecE₂ : E₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE₁] [SmoothOfRelativeDimension 1 toSpecE₂]
    [IsProjectiveOverSpecC toSpecE₁] [IsProjectiveOverSpecC toSpecE₂]
    [hSm : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE₁ toSpecE₂)]
    (hdim₁ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1) = 2)
    (hdim₂ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1) = 2) :
    Module.finrank ℚ (surfaceTranscendentalSubspace (fiberProdToSpecC toSpecE₁ toSpecE₂)) ≤ 4 := by
  let K := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 2
  let proj11 : surfaceTranscendentalSubspace (fiberProdToSpecC toSpecE₁ toSpecE₂) →ₗ[ℚ]
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1 ⊗[ℚ]
       RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1) :=
    ((LinearMap.proj (1 : Fin 3)).comp K.symm.toLinearMap).comp
      (surfaceTranscendentalSubspace (fiberProdToSpecC toSpecE₁ toSpecE₂)).subtype
  have hcast_hdg : ∀ {a b p₁ p₂ : ℕ} (hab : a = b) (hp : p₁ = p₂)
      (ha : SmoothOfRelativeDimension a (fiberProdToSpecC toSpecE₁ toSpecE₂))
      (hb : SmoothOfRelativeDimension b (fiberProdToSpecC toSpecE₁ toSpecE₂))
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints
        (fiberProdToSpecC toSpecE₁ toSpecE₂))) (2 * p₁)),
      z ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ a
        (fiberProdToSpecC toSpecE₁ toSpecE₂) ha _ p₁).hodgeClasses →
      cohomCast (by rw [hp]) z ∈ (@smoothProjective_canonicalPureHodgeStructureEven _ b
        (fiberProdToSpecC toSpecE₁ toSpecE₂) hb _ p₂).hodgeClasses := by
    rintro _ _ _ _ rfl rfl ha hb _ hz; rw [Subsingleton.elim hb ha]; exact hz
  have hproj_inj : Function.Injective proj11 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hsum : x.val =
        kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE₁ toSpecE₂ 2 0 (K.symm x.val 0) +
        kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE₁ toSpecE₂ 2 1 (K.symm x.val 1) +
        kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE₁ toSpecE₂ 2 2 (K.symm x.val 2) := by
      have hd := kunneth_decomp_sum (d₁ := 1) (d₂ := 1) toSpecE₁ toSpecE₂ 2 x.val
      rw [Fin.sum_univ_three] at hd; exact hd
    have h10 : K.symm x.val 1 = 0 := hx
    rw [h10, map_zero, add_zero] at hsum
    have hmem_even : ∀ (i : Fin 3) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1)
        (hi : i.val = 2 * p) (hi' : 2 - i.val = 2 * q) (hpq : p + q = 1)
        (t : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) i.val ⊗[ℚ]
             RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) (2 - i.val)),
        kunnethSummandMap (d₁ := 1) (d₂ := 1) toSpecE₁ toSpecE₂ 2 i t ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
            (toSpecC := fiberProdToSpecC toSpecE₁ toSpecE₂) 1).hodgeClasses := by
      intro i p q hp hq hi hi' hpq t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul u v =>
        simp only [kunnethSummandMap, LinearMap.comp_apply, TensorProduct.lift.tmul,
          LinearEquiv.coe_toLinearMap, cohomCastEquiv_apply]
        let u' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) (2 * p) :=
          cohomCast hi u
        let v' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) (2 * q) :=
          cohomCast hi' v
        have hu : u' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
            (toSpecC := toSpecE₁) p).hodgeClasses := by
          rw [curve_evenCohom_hodgeClasses_eq_top toSpecE₁ p hp]; trivial
        have hv : v' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 1)
            (toSpecC := toSpecE₂) q).hodgeClasses := by
          rw [curve_evenCohom_hodgeClasses_eq_top toSpecE₂ q hq]; trivial
        have hprod := prod_externalProd_mem_hodgeClasses (d₁ := 1) (d₂ := 1) (p := p) (q := q) hu hv
        have hcast := hcast_hdg (a := 1 + 1) (b := 2) (p₁ := p + q) (p₂ := 1) rfl hpq
          (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hSm _ hprod
        have heq_ext : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (h1 : a₁ + b₁ = 2) (h2 : a₂ + b₂ = 2 * (p + q)) (h3 : 2 * (p + q) = 2)
            (x0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) a₁)
            (y0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) b₁),
            cohomCast h3 (cohomCast h2 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) a₂ b₂
              (cohomCast ha x0) (cohomCast hb y0))) =
            cohomCast h1 (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) a₁ b₁ x0 y0) := by
          rintro _ _ _ _ rfl rfl _ _ _ _ _; rw [cohomCast_comp]; rfl
        rw [heq_ext hi hi' _ _ _ u v] at hcast
        exact hcast
    have hx_NS : x.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE₁ toSpecE₂) 1).hodgeClasses := by
      rw [hsum]
      exact Submodule.add_mem _
        (hmem_even 0 0 1 (by omega) (by omega) rfl rfl rfl _)
        (hmem_even 2 1 0 (by omega) (by omega) rfl rfl rfl _)
    exact Submodule.disjoint_def.mp
      (surface_H2_isCompl_ns_transcendental (fiberProdToSpecC toSpecE₁ toSpecE₂)).disjoint
      x.val hx_NS x.prop
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE₁) 1
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1) :=
    smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE₂) 1
  have hle := LinearMap.finrank_le_finrank_of_injective hproj_inj
  rw [Module.finrank_tensorProduct, hdim₁, hdim₂] at hle
  exact hle

/-- Helper: For any two elliptic curves `E₁, E₂` (`finrank H¹ = 2`), `H^{2, 0}(E₁ × E₂) ≠ ⊥`. -/
private lemma ellipticProdSurface_hodgePiece_2_0_ne_bot {E₁ E₂ : Scheme.{u}}
    (toSpecE₁ : E₁ ⟶ SpecComplex.{u}) (toSpecE₂ : E₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE₁] [SmoothOfRelativeDimension 1 toSpecE₂]
    [IsProjectiveOverSpecC toSpecE₁] [IsProjectiveOverSpecC toSpecE₂]
    [hSm : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE₁ toSpecE₂)]
    (hdim₁ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1) = 2)
    (hdim₂ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1) = 2) :
    (smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := fiberProdToSpecC toSpecE₁ toSpecE₂) 2).hodgePiece 2 ≠ ⊥ := by
  let H1 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1
  let H2 := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1
  have h10_ne : ∀ {E : Scheme.{u}} (toSpecE : E ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE],
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2 →
      (smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE)
        1).hodgePiece 1 ≠ ⊥ := by
    intro E toSpecE _ _ hd hbot1
    let V := smoothProjective_canonicalPureHodgeStructure (d := 1) (toSpecC := toSpecE) 1
    have hneg : ∀ r : ℤ, r < 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
      dsimp only [V, smoothProjective_canonicalPureHodgeStructure,
        canonicalPureHodgeStructureOfCInfHarmonics, canonicalHodgePieceOfCInfHarmonics]
      simp only [show ¬(0 : ℤ) ≤ r by omega, ↓reduceIte]; rfl
    have hbot0 : V.hodgePiece 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      have hzc : complexificationConj V.carrier z ∈ V.hodgePiece 1 := V.hodgeSymmetry 0 z hz
      have h0 : complexificationConj V.carrier z = 0 := (Submodule.mem_bot ℂ).mp (hbot1 ▸ hzc)
      have h1 := congrArg (complexificationConj V.carrier) h0
      rw [complexificationConj_involutive, map_zero] at h1
      exact (Submodule.mem_bot ℂ).mpr h1
    have htop_bot : (⊤ : Submodule ℂ (Complexification V.carrier)) = ⊥ := by
      rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal).2,
        iSup_eq_bot]
      intro r
      by_cases h1 : r = 1
      · subst h1; exact hbot1
      by_cases h0 : r = 0
      · subst h0; exact hbot0
      by_cases hlt : r < 0
      · exact hneg r hlt
      · rw [Submodule.eq_bot_iff]; intro z hz
        have hzc := V.hodgeSymmetry r z hz
        have h0' : complexificationConj V.carrier z = 0 :=
          (Submodule.mem_bot ℂ).mp (hneg ((1 : ℕ) - r) (by omega) ▸ hzc)
        have h1' := congrArg (complexificationConj V.carrier) h0'
        rw [complexificationConj_involutive, map_zero] at h1'
        exact (Submodule.mem_bot ℂ).mpr h1'
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) :=
      smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE) 1
    have hpos : 0 < Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) := by omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hvC : complexificationMap V.carrier v = 0 :=
      (Submodule.mem_bot ℂ).mp (htop_bot ▸ Submodule.mem_top)
    exact hv (@complexificationMap_injective
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) _ _ v 0
      (hvC.trans (map_zero _).symm))
  obtain ⟨ω₁₀, hω₁_mem, hω₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h10_ne toSpecE₁ hdim₁)
  obtain ⟨ω₂₀, hω₂_mem, hω₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h10_ne toSpecE₂ hdim₂)
  let ω₁ : Complexification H1 := ω₁₀
  let ω₂ : Complexification H2 := ω₂₀
  let z := smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
    (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 1 1 ω₁ ω₂
  have hz_mem : z ∈ (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
      (toSpecC := fiberProdToSpecC toSpecE₁ toSpecE₂) 2).hodgePiece 2 := by
    rw [smoothProjective_kunneth_hodgePiece_eq (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 2 2]
    refine Submodule.mem_iSup_of_mem (1 : Fin 3)
      (Submodule.mem_iSup_of_mem (1 : ℤ) (Submodule.subset_span ⟨ω₁, hω₁_mem, ω₂, hω₂_mem, ?_⟩))
    have hid : cohomCast (T := TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE₁ toSpecE₂)))
        (by omega : (1 : Fin 3).val + (2 - (1 : Fin 3).val) = 2) = LinearMap.id := rfl
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]; rfl
  have hz_ne : z ≠ 0 := by
    have : Module.Finite ℚ H1 :=
      smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE₁) 1
    have : Module.Finite ℚ H2 :=
      smoothProjective_rationalSingularCohomology_finite (d := 1) (toSpecC := toSpecE₂) 1
    let b₁ := Module.finBasis ℚ H1
    let b₂ := Module.finBasis ℚ H2
    have hex : ∀ {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
        (b : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V) {w : Complexification V},
        w ≠ 0 → ∃ i, TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) w) ≠ 0 := by
      intro V _ _ _ b w hw
      by_contra hall; push Not at hall; apply hw
      have hexp : ∀ x : Complexification V,
          x = ∑ i, (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b.coord i) x)) ⊗ₜ[ℚ] b i := by
        intro x
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ h₁' h₂' =>
          conv_lhs => rw [h₁', h₂']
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
      rw [hexp w]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, TensorProduct.zero_tmul]
    obtain ⟨i₁, hi₁⟩ := hex b₁ (show ω₁ ≠ 0 from hω₁_ne)
    obtain ⟨i₂, hi₂⟩ := hex b₂ (show ω₂ ≠ 0 from hω₂_ne)
    let K := smoothProjective_kunneth_equiv (d₁ := 1) (d₂ := 1)
      (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 2
    let proj1 : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE₁ toSpecE₂))) 2 →ₗ[ℚ]
        (H1 ⊗[ℚ] H2) :=
      (LinearMap.proj (1 : Fin 3)).comp K.symm.toLinearMap
    let mulB := TensorProduct.lift
      ((LinearMap.mul ℚ ℚ).comp (b₁.coord i₁) |>.compl₂ (b₂.coord i₂))
    let ψ : Complexification (RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecE₁ toSpecE₂))) 2) →ₗ[ℚ] ℂ :=
      ((TensorProduct.rid ℚ ℂ).toLinearMap.comp
        ((LinearMap.baseChange ℂ mulB).restrictScalars ℚ)).comp
        ((LinearMap.baseChange ℂ proj1).restrictScalars ℚ)
    have hψ_ext : ∀ (x : Complexification H1) (y : Complexification H2),
        ψ (smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
          (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 1 1 x y) =
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b₁.coord i₁) x)) *
        (TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ (b₂.coord i₂) y)) := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁' h₂' =>
        simp only [map_add, LinearMap.add_apply]; rw [h₁', h₂', add_mul]
      | tmul c₁ u₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁' h₂' => simp only [map_add]; rw [h₁', h₂', mul_add]
        | tmul c₂ u₂ =>
          have hce : smoothProjective_complexExternalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 1 1 (c₁ ⊗ₜ[ℚ] u₁) (c₂ ⊗ₜ[ℚ] u₂) =
              (c₁ * c₂) ⊗ₜ[ℚ] smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
                (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 1 1 u₁ u₂ := by
            dsimp only [smoothProjective_complexExternalProd, smoothProjective_externalProd,
              LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
            exact complexSingularCupProduct_tmul _ _ _ _ _ _ _
          have hK : K.symm (smoothProjective_externalProd (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 1 1 u₁ u₂) =
              Pi.single (1 : Fin 3) (u₁ ⊗ₜ[ℚ] u₂) := by
            apply K.injective; rw [K.apply_symm_apply]
            change _ = smoothProjective_kunnethMap (d₁ := 1) (d₂ := 1)
              (toSpecX := toSpecE₁) (toSpecY := toSpecE₂) 2 (Pi.single (1 : Fin 3) (u₁ ⊗ₜ[ℚ] u₂))
            rw [smoothProjective_kunnethMap_apply, Finset.sum_eq_single (1 : Fin 3)]
            · rw [Pi.single_eq_same, TensorProduct.lift.tmul]; rfl
            · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, map_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hce]
          dsimp only [ψ, mulB, proj1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul, LinearMap.proj_apply]
          change TensorProduct.rid ℚ ℂ (LinearMap.baseChange ℂ _
            ((c₁ * c₂) ⊗ₜ[ℚ] (K.symm _ (1 : Fin 3)))) = _
          rw [hK, Pi.single_eq_same]
          change ((b₁.coord i₁ u₁ * b₂.coord i₂ u₂ : ℚ) • (c₁ * c₂)) =
            ((b₁.coord i₁ u₁) • c₁) * ((b₂.coord i₂ u₂) • c₂)
          rw [Rat.smul_def, Rat.smul_def, Rat.smul_def, Rat.cast_mul]; ring
    intro h0
    have h1 := congrArg ψ h0
    dsimp only [z] at h1
    rw [map_zero, hψ_ext] at h1
    exact mul_ne_zero hi₁ hi₂ h1
  have h20 : (smoothProjective_canonicalPureHodgeStructure (d := 1 + 1)
      (toSpecC := fiberProdToSpecC toSpecE₁ toSpecE₂) 2).hodgePiece 2 ≠ ⊥ := fun hbot ↦
    hz_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hz_mem))
  have hcast : ∀ {a b : ℕ} (hab : a = b)
      (ha : SmoothOfRelativeDimension a (fiberProdToSpecC toSpecE₁ toSpecE₂))
      (hb : SmoothOfRelativeDimension b (fiberProdToSpecC toSpecE₁ toSpecE₂)),
      (@smoothProjective_canonicalPureHodgeStructure _ a
        (fiberProdToSpecC toSpecE₁ toSpecE₂) ha _ 2).hodgePiece 2 ≠ ⊥ →
      (@smoothProjective_canonicalPureHodgeStructure _ b
        (fiberProdToSpecC toSpecE₁ toSpecE₂) hb _ 2).hodgePiece 2 ≠ ⊥ := by
    rintro _ _ rfl ha hb h; rw [Subsingleton.elim hb ha]; exact h
  exact hcast (a := 1 + 1) (b := 2) rfl
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hSm h20

/-- **UNCONDITIONAL FULL CLAY HODGE & `DefectAlgebra = 0` FOR EVERY `K3` SURFACE WITH `ρ(K3) ≤ 17`
(`dim_ℚ T(S) ≥ 5`) × EVERY `E₁ × E₂`
(`k3_prod_ellipticSurface_clayHodge_of_transcendental_dim_ge_five`)**:
For **EVERY** surface `S²` satisfying `dim_ℂ H^{2, 0}(S) = 1` and `5 ≤ dim_ℚ T(S)` (in particular,
**EVERY** K3 surface with Picard number `ρ(S) ≤ 17`!) and the product `E₁ × E₂` of **ANY TWO
elliptic curves**, the 4-fold `S × (E₁ × E₂)`:
1. Satisfies unconditional full `SatisfiesClayHodgeConjecture 4 (S × (E₁ × E₂))`,
2. Satisfies `H^{4, 0}(S × (E₁ × E₂)) ≠ ⊥` and `¬ HasCohomologicalDiagonalDecomposition`,
3. Under `Hdg¹(S) ≤ N¹_sm H²(S)`, `DefectAlgebra(S × (E₁ × E₂), e) = 0` for every embedding `e`! -/
theorem k3_prod_ellipticSurface_clayHodge_of_transcendental_dim_ge_five {S E₁ E₂ : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    (toSpecE₁ : E₁ ⟶ SpecComplex.{u}) (toSpecE₂ : E₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 1 toSpecE₁] [IsProjectiveOverSpecC toSpecE₁]
    [SmoothOfRelativeDimension 1 toSpecE₂] [IsProjectiveOverSpecC toSpecE₂]
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hdimS : 5 ≤ Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS))
    (hdim₁ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₁)) 1) = 2)
    (hdim₂ : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE₂)) 1) = 2) :
    let toSpecEE := fiberProdToSpecC toSpecE₁ toSpecE₂
    letI : SmoothOfRelativeDimension 2 toSpecEE :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecEE) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecEE) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS toSpecEE) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) (fiberProdToSpecC toSpecS toSpecEE) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS toSpecEE)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS toSpecEE) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) := by
  dsimp only
  have hEE_le : Module.finrank ℚ
      (@surfaceTranscendentalSubspace _ (fiberProdToSpecC toSpecE₁ toSpecE₂)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _) ≤ 4 :=
    @ellipticProdSurface_transcendental_finrank_le_four _ _ toSpecE₁ toSpecE₂ _ _ _ _
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hdim₁ hdim₂
  have hEE_ne : (@smoothProjective_canonicalPureHodgeStructure _ 2
      (fiberProdToSpecC toSpecE₁ toSpecE₂)
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ 2).hodgePiece 2 ≠ ⊥ :=
    @ellipticProdSurface_hodgePiece_2_0_ne_bot _ _ toSpecE₁ toSpecE₂ _ _ _ _
      (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) hdim₁ hdim₂
  have hmain := @surface_prod_clayHodge_of_simple_transcendental_dim_lt _ _
    toSpecS (fiberProdToSpecC toSpecE₁ toSpecE₂) _
    (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _ _ h20
    (by omega : Module.finrank ℚ
      (@surfaceTranscendentalSubspace _ (fiberProdToSpecC toSpecE₁ toSpecE₂)
        (instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)) _) <
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS))
  have h40 := hmain.2.2 hEE_ne
  exact ⟨hmain.1, h40.1, h40.2, hmain.2.1⟩

/-- **`dim ((T(S₁) ⊠ T(S₂)) ∩ Hdg²) ≤ 1` ON TWO DISTINCT SURFACES AND A SINGLE NONZERO MORPHISM →
CLAY HODGE (`surface_prod_clayHodge_of_h20_one_morphism_and_dim_le_one`)**:
For any two surfaces `S₁, S₂`, if `dim_ℚ ((T(S₁) ⊠ T(S₂)) ∩ Hdg²) ≤ 1` and there is a single
morphism `f : S₁ ⟶ S₂` (or `g : S₂ ⟶ S₁`) with nonzero `T`-component, then `S₁ × S₂` satisfies
unconditional full 4-fold Clay Hodge and (under `Hdg¹(S₁) ≤ N¹_sm`) `DefectAlgebra = 0`! -/
theorem surface_prod_clayHodge_of_h20_one_morphism_and_dim_le_one {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (hdim : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂) ≤ 1)
    (hmor :
      (∃ (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁),
        surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
          (morphismGraphClass (d := 2) toSpecS₁ toSpecS₂ f hf) ≠ 0) ∨
      (∃ (g : S₂ ⟶ S₁) (hg : g ≫ toSpecS₁ = toSpecS₂),
        surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
          (morphismTransposeGraphClass (d := 2) toSpecS₂ toSpecS₁ g hg) ≠ 0)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS₁) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS₁ →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS₁ toSpecS₂)),
        letI : SmoothOfRelativeDimension (2 * 2) (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) := by
  let TrH := surfaceProdTranscendentalHodge toSpecS₁ toSpecS₂
  let M := Submodule.span ℚ
    ({z | ∃ (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁),
        z = surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
          (morphismGraphClass (d := 2) toSpecS₁ toSpecS₂ f hf)} ∪
     {z | ∃ (g : S₂ ⟶ S₁) (hg : g ≫ toSpecS₁ = toSpecS₂),
        z = surfaceProdTranscendentalProj toSpecS₁ toSpecS₂
          (morphismTransposeGraphClass (d := 2) toSpecS₂ toSpecS₁ g hg)})
  have : Module.Finite ℚ (RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS₁ toSpecS₂))) 4) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 + 2)
      (toSpecC := fiberProdToSpecC toSpecS₁ toSpecS₂) 4
  have hex : ∃ z, z ∈ TrH ∧ z ∈ M ∧ z ≠ 0 := by
    rcases hmor with ⟨f, hf, hne⟩ | ⟨g, hg, hne⟩
    · have hgf := morphismGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
        toSpecS₁ toSpecS₂ f hf
      refine ⟨_, (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂ hgf.1).1,
        Submodule.subset_span (Or.inl ⟨f, hf, rfl⟩), hne⟩
    · have hgf := morphismTransposeGraphClass_mem_algebraic_and_coniveauOne (d := 2) (by omega)
        toSpecS₂ toSpecS₁ g hg
      refine ⟨_, (transcendental_part_mem_algebraic_and_coniveauOne toSpecS₁ toSpecS₂ hgf.1).1,
        Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩), hne⟩
  rcases hex with ⟨z, hzTr, hzM, hzne⟩
  have hle : TrH ≤ M := by
    let sub : Submodule ℚ TrH := (TrH ⊓ M).comap TrH.subtype
    have hne_bot : sub ≠ ⊥ := by
      intro hb
      have hm : (⟨z, hzTr⟩ : TrH) ∈ sub := ⟨hzTr, hzM⟩
      rw [hb, Submodule.mem_bot] at hm
      exact hzne (congrArg Subtype.val hm)
    have hpos : 0 < Module.finrank ℚ sub :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
    have hfin_le : Module.finrank ℚ sub ≤ Module.finrank ℚ TrH := Submodule.finrank_le sub
    have htop : sub = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm hfin_le (by have hTr : Module.finrank ℚ TrH ≤ 1 := hdim; omega))
    intro w hw
    have hm : (⟨w, hw⟩ : TrH) ∈ sub := by rw [htop]; trivial
    exact hm.2
  exact surface_prod_clayHodge_of_transcendental_morphism_span toSpecS₁ toSpecS₂ hle

end DiffPicardAndK3EllipticProducts

-- === SECTION 3: Higher-Dimensional Hodge–Tate Lifts & Fermat Quartic `X₄² × S` ===

section HigherDimHodgeTateAndFermatQuarticProducts

/-- **HODGE–TATE MONOID × DISTINCT-PICARD `K3₁ × K3₂` AND BLOWUP CHAIN
(`hodgeTate_prod_diffPicard_k3Prod_clayHodge`)**:
For every pair of surfaces `(S₁, S₂)` satisfying `dim_ℂ H^{2, 0}(S₁) = dim_ℂ H^{2, 0}(S₂) = 1`,
`dim_ℚ T(S₁) ≠ dim_ℚ T(S₂)` and every `IsHodgeTateVariety T_HT^{d_T}` (`ℙ^r`, Enriques / Del Pezzo /
Godeaux / rational surfaces and their products!):
1. `(S₁ × S₂) × T_HT` and `T_HT × (S₁ × S₂)` satisfy full Clay Hodge in all dimensions (`4 + d_T`),
2. Every 4-fold connected to `S₁ × S₂` by a finite `SmoothBlowupChainGeneral 4` satisfies full Clay Hodge,
3. `S₁ × S₂` is unconditionally a member of `ClayHodgeCenter`! -/
theorem hodgeTate_prod_diffPicard_k3Prod_clayHodge {S₁ S₂ T : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₁ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hne : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) ≠
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂))
    (d_T : ℕ) (toSpecT : T ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_T toSpecT] [IsProjectiveOverSpecC toSpecT]
    (hHT : IsHodgeTateVariety T d_T toSpecT) :
    let toSpec4 := fiberProdToSpecC toSpecS₁ toSpecS₂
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
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have h4 := (surface_prod_clayHodge_of_h20_one_diff_transcendental_dim toSpecS₁ toSpecS₂
    h20₁ h20₂ hne).1
  exact ⟨hodgeTate_prod_clayHodge_of_base hHT.1 hHT.2.1 h4 hHT.2.2,
    hodgeTate_left_prod_clayHodge_of_base hHT.1 hHT.2.1 hHT.2.2 h4,
    fun _ _ _ _ hChain ↦ allDim_smoothBlowupChain_clayHodge hChain h4,
    h4⟩

/-- **CONCRETE FERMAT QUARTIC `X₄² × S` (`h^{2,0} = 1` SURFACES OF DISTINCT TRANSCENDENTAL DIMENSION)
(`fermatQuartic_prod_surface_clayHodge_of_h20_one_diff_dim`)**:
For the concrete Fermat quartic K3 surface `X₄²` and any `h^{2,0}(S) = 1` surface of distinct
transcendental dimension, the product `X₄² × S` satisfies full Clay Hodge + `H^{4, 0} ≠ ⊥` + no
diagonal decomposition + `DefectAlgebra = 0`! -/
theorem fermatQuartic_prod_surface_clayHodge_of_h20_one_diff_dim {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20_X4 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 2).hodgePiece 2) = 1)
    (h20_S : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hne : Module.finrank ℚ (surfaceTranscendentalSubspace fermatQuarticToSpecC.{u}) ≠
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4)
      (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 fermatQuarticToSpecC.{u} →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS)),
        letI : SmoothOfRelativeDimension (2 * 2)
            (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) :=
  surface_prod_clayHodge_of_h20_one_diff_transcendental_dim fermatQuarticToSpecC.{u} toSpecS
    h20_X4 h20_S hne

/-- **CONCRETE FERMAT QUARTIC `X₄² × S` (ANY SURFACE `S` OF SMALLER TRANSCENDENTAL DIMENSION)
(`fermatQuartic_prod_surface_clayHodge_of_smaller_transcendental`)**:
For any smooth projective surface `S` satisfying `dim_ℚ T(S) < dim_ℚ T(X₄²)`, `X₄² × S` satisfies
full Clay Hodge and `DefectAlgebra = 0`! -/
theorem fermatQuartic_prod_surface_clayHodge_of_smaller_transcendental {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20_X4 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := fermatQuarticToSpecC.{u}) 2).hodgePiece 2) = 1)
    (hdim : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) <
      Module.finrank ℚ (surfaceTranscendentalSubspace fermatQuarticToSpecC.{u})) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fermatQuarticToSpecC.{u}) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 fermatQuarticToSpecC.{u} →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS)),
        letI : SmoothOfRelativeDimension (2 * 2)
            (fiberProdToSpecC fermatQuarticToSpecC.{u} toSpecS) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) :=
  let h := surface_prod_clayHodge_of_simple_transcendental_dim_lt fermatQuarticToSpecC.{u} toSpecS
    h20_X4 hdim
  ⟨h.1, h.2.1⟩

/-- **ZERO `X₄²`-HYPOTHESIS FERMAT QUARTIC `S × X₄²` THEOREM
(`fermatQuartic_prod_surface_clayHodge_of_larger_simple_transcendental`)**:
With **NO additional assumption** on the concrete Fermat quartic K3 surface `X₄²`
(`fermatQuartic_hodgePiece_2_0_ne_bot` is already unconditionally proved!), for **EVERY** surface `S`
satisfying `h^{2, 0}(S) = 1` and `dim_ℚ T(X₄²) < dim_ℚ T(S)` (e.g., all K3 surfaces with `ρ(S) ≤ 19`!),
`S × X₄²` satisfies unconditional full Clay Hodge + `H^{4, 0}(S × X₄²) ≠ ⊥` + no diagonal
decomposition + `DefectAlgebra = 0`! -/
theorem fermatQuartic_prod_surface_clayHodge_of_larger_simple_transcendental {S : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (h20_S : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hdim : Module.finrank ℚ (surfaceTranscendentalSubspace fermatQuarticToSpecC.{u}) <
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u}) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u}) ∧
    (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u}) 4).hodgePiece 4 ≠ ⊥ ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4)
      (fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u}) ∧
    ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses ≤ smoothConiveauSubspace 1 2 1 toSpecS →
      ∀ (e : ProjectiveEmbedding (fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u})),
        letI : SmoothOfRelativeDimension (2 * 2)
            (fiberProdToSpecC toSpecS fermatQuarticToSpecC.{u}) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
        let A := geometricConiveauStarAlgebra (m := 2) e
        let I_alg := primConiveauAlgRightIdeal (m := 2) e
        let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 2) e)
        let eInd := A.coniveauIdempotent - eAlg
        A.phantomIdempotent = 0 ∧ A.centralPhantomIdempotent = 0 ∧
        A.bridgeablePhantomIdempotent = 0 ∧ A.phantomSector = ⊥ ∧
        A.hdgTr A.phantomIdempotent = 0 ∧ A.rightIdeal = ⊤ ∧ eInd = 0 ∧ eAlg = 1) := by
  have h := surface_prod_clayHodge_of_simple_transcendental_dim_lt toSpecS fermatQuarticToSpecC.{u}
    h20_S hdim
  have h40 := h.2.2 fermatQuartic_hodgePiece_2_0_ne_bot.{u}
  exact ⟨h.1, h40.1, h40.2, h.2.1⟩

end HigherDimHodgeTateAndFermatQuarticProducts

end HodgeConjecture.Research
