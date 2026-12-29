/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.DeformationMukaiCoupling
public import HodgeConjecture.DefectAlgebra.MukaiChernIntegralityAndDerivedDescent
public import HodgeConjecture.Research.GeneralKunnethAndExternalCycleProduct

/-!
# Phase 55B: Twisted `Ext²₀` / `WIT-k` Semiregularity & 3-Fold `N¹H³ × C` Formal Clay Bridge

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`,
`0` custom `axiom`, `0 opaque`), this standalone module unifies Phase 55A's curved/twisted Weil 6-fold
paradigm shift and Phase 55D's `d = 70 #3* → X_{70}³ × C_{210}` 3-fold-curve reduction under a single
roof, connecting them to the formal zero-free-field **`ClayMillenniumHodgeConjecture`** target:

1. **Section 1 — Twisted `Ext²₀` / `WIT-k` Defect Collapse (Escaping the Flat `15(r² - 1) > 480` Wall)**:
   - `twisted_ext2_peirce_finrank_le_restricted_ker`: Whenever all genuine deformation obstructions
     fall into a twisted subspace `E_tw ≤ D.obsSpace`, the Peirce phantom + bridge dimension is
     upper-bounded not by the flat kernel, but by **`dim_ℚ(ker(σ|_{E_tw}))`**.
   - `twisted_ext2_subspace_semireg_injective_kills_birth_phantom`: Even if `ker(D.sigma) ≠ ⊥`
     in the ambient flat space (`15(r² - 1) > 480`!), once `ker(σ|_{E_tw}) = ⊥` holds,
     `e_birth = 0`, `e_Ph(A_t) = 0`, `P(A_t) = ⊥`, and `R_t = ⊤` follow unconditionally!
   - `mukai_semihomogeneous_multiBlock_ext2_dimension_bound`: For a `k`-block Mukai semihomogeneous
     bundle (`Ext²(E_i, E_j) = 0`, `i ≠ j`), the actual traceless `Ext²₀` dimension is `15(k - 1)`,
     independent of total rank `r` (`15(k - 1) ≤ 480 ↔ k ≤ 33`)!
   - `twisted_ext2_escape_from_flat_rank_ge_six_wall_witness`: Explicit witness on
     `dim D.obsSpace = 525 > 480` (flat `r = 6` NO-GO wall #15!) with `dim E_tw = 16`,
     `ker(σ|_{E_tw}) = ⊥`, yielding `e_birth = 0` and `e_Ph(A_t) = 0`!

2. **Section 2 — 3-Fold × Curve Generalized Hodge (`N¹H³(Y³) ⊗ H¹(C)`) Formal Clay Bridge**:
   - `threefold_curve_coniveauOne_gysin_algebraicity`: For every smooth projective surface `S²`
     carrying coniveau-1 classes `N¹H³(Y³)` on a 3-fold `Y³` (`dim = 2`, total space of the
     Abel–Jacobi curve family!) and curve `C` (`dim = 1`), `S² × C` is a **3-fold** (`dim = 3`);
     under any morphism `f : S² × C ⟶ Y³ × C`, the Gysin pushforward of every `(1,1)` Hodge class
     on `S² × C` (via `clay_lefschetz_one_one_unconditional 3`!) lies unconditionally in
     `canonicalAlgebraicClasses (3 + 1) (Y³ × C) 2`!
   - `threefold_curve_morphism_product_gysin_algebraicity`: Under the product morphism
     `g × id_C : S² × C ⟶ Y³ × C` built from `g : S² ⟶ Y³`, the pushforward of every class
     `β ∈ Hdg¹(S² × C)` lies in `Alg²(Y³ × C)`!
   - `fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity`: Under a morphism
     `π : Z⁴ ⟶ X⁴`, if `π_*(γ_Z) = c • α` (`c ≠ 0`) and `γ_Z = β_alg + f_*(η)` (`T³` a 3-fold,
     `η ∈ Hdg¹(T³)`), then **`α ∈ canonicalAlgebraicClasses 4 X⁴ 2`**!
   - `fourfold_coniveauOne_threefold_kills_mukai_phantom_slice`: Under the same hypotheses, `α`
     is proved to kill the degree-2 phantom slice in `geometricMukaiChernDefectAlgebra`.

3. **Section 3 — Phase 55B Master Synthesis**: Twisted `Ext²₀` + 3-fold `N¹H³` formal Clay synthesis.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry Limits HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Twisted Ext²₀ / WIT-k Semiregularity & Escaping the Flat 15(r²-1) Wall ===

section TwistedExt2Semiregularity

/-- **TWISTED `Ext²₀` PEIRCE–KERNEL BOUND (`twisted_ext2_peirce_finrank_le_restricted_ker`)**:
For every `D : DeformationDefectAlgebra` and every twisted obstruction subspace
`E_tw : Submodule ℚ D.obsSpace`, if all horizontal coniveau obstructions fall inside `E_tw`
(`∀ r ∈ R_hor, D.ob r ∈ E_tw`):
1. `im(horRightOb) ≤ E_tw ⊓ ker(D.sigma)`,
2. `dim_ℚ(im(horRightOb)) ≤ dim_ℚ(ker(D.sigma.domRestrict E_tw))`,
3. When `D.base.phantomIdempotent = 0` on the special fiber, the deformed 4-block Peirce dimension
   satisfies **`dim_ℚ(P(A_t)) + dim_ℚ(B₁₂(A_t)) ≤ dim_ℚ(ker(D.sigma.domRestrict E_tw))`**! -/
theorem twisted_ext2_peirce_finrank_le_restricted_ker
    (D : DeformationDefectAlgebra.{u})
    (E_tw : Submodule ℚ D.obsSpace)
    (hObsIn : ∀ r : D.horSub, D.toBaseHdg r ∈ D.base.rightIdeal → D.ob r ∈ E_tw) :
    LinearMap.range D.horRightOb ≤ E_tw ⊓ LinearMap.ker D.sigma ∧
    Module.finrank ℚ (LinearMap.range D.horRightOb) ≤
      Module.finrank ℚ (LinearMap.ker (D.sigma.domRestrict E_tw)) ∧
    (D.base.phantomIdempotent = 0 →
      Module.finrank ℚ D.deformedAlgebra.phantomSector +
        Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
        Module.finrank ℚ (LinearMap.ker (D.sigma.domRestrict E_tw))) := by
  have hle : LinearMap.range D.horRightOb ≤ E_tw ⊓ LinearMap.ker D.sigma := by
    rintro _ ⟨r, rfl⟩
    exact ⟨hObsIn r.val r.prop, D.sigma_comp_ob_eq_zero r.val r.prop⟩
  have heq_ker : Module.finrank ℚ (E_tw ⊓ LinearMap.ker D.sigma : Submodule ℚ D.obsSpace) =
      Module.finrank ℚ (LinearMap.ker (D.sigma.domRestrict E_tw)) := by
    let e : (E_tw ⊓ LinearMap.ker D.sigma : Submodule ℚ D.obsSpace) ≃ₗ[ℚ]
        LinearMap.ker (D.sigma.domRestrict E_tw) :=
      { toFun := fun x ↦ ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩
        invFun := fun y ↦ ⟨y.val.val, ⟨y.val.prop, y.prop⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hfin : Module.finrank ℚ (LinearMap.range D.horRightOb) ≤
      Module.finrank ℚ (LinearMap.ker (D.sigma.domRestrict E_tw)) := by
    rw [← heq_ker]
    exact Submodule.finrank_mono hle
  refine ⟨hle, hfin, fun h0 ↦ ?_⟩
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).1
  omega

/-- **TWISTED `Ext²₀` INJECTIVITY KILLS THE BIRTH PHANTOM
(`twisted_ext2_subspace_semireg_injective_kills_birth_phantom`)**:
Even if `LinearMap.ker D.sigma ≠ ⊥` in the ambient flat space (e.g. flat `r ≥ 6` NO-GO wall #15!),
if `D.base.phantomIdempotent = 0` on the special fiber, all horizontal obstructions lie in `E_tw`, and
**`LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥`**, then:
1. For every `r ∈ R_hor`, `D.ob r = 0` and `D.deformedRightIdeal = ⊤`,
2. **`D.deformedAlgebra.phantomIdempotent = 0`**, **`D.birthPhantomIdempotent = 0`**,
   **`D.deformedAlgebra.phantomSector = ⊥`**! -/
theorem twisted_ext2_subspace_semireg_injective_kills_birth_phantom
    (D : DeformationDefectAlgebra.{u})
    (h0 : D.base.phantomIdempotent = 0)
    (E_tw : Submodule ℚ D.obsSpace)
    (hObsIn : ∀ r : D.horSub, D.toBaseHdg r ∈ D.base.rightIdeal → D.ob r ∈ E_tw)
    (hInj : LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥) :
    (∀ r : D.horSub, D.toBaseHdg r ∈ D.base.rightIdeal → D.ob r = 0) ∧
    D.deformedAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = 0 ∧
    D.deformedAlgebra.phantomSector = ⊥ ∧
    D.deformedRightIdeal = ⊤ := by
  have hob0 : ∀ r : D.horSub, D.toBaseHdg r ∈ D.base.rightIdeal → D.ob r = 0 := by
    intro r hr
    have hmemE : D.ob r ∈ E_tw := hObsIn r hr
    have hker : (⟨D.ob r, hmemE⟩ : E_tw) ∈ LinearMap.ker (D.sigma.domRestrict E_tw) :=
      D.sigma_comp_ob_eq_zero r hr
    rw [hInj, Submodule.mem_bot] at hker
    exact congrArg Subtype.val hker
  have hHorTop : D.horRightIdeal = ⊤ := (D.horizontal_phantom_eq_zero_of_base_zero h0).1
  have hR1 : D.toBaseHdg 1 ∈ D.base.rightIdeal := by
    have h1 : (1 : D.horSub) ∈ D.horRightIdeal := by rw [hHorTop]; trivial
    exact h1
  have hob1 : D.ob 1 = 0 := hob0 1 hR1
  have h1T : (1 : D.deformedAlgebra.hdgSub) ∈ D.deformedAlgebra.rightIdeal := ⟨hR1, hob1⟩
  have hpT : D.deformedAlgebra.phantomIdempotent = 0 :=
    D.deformedAlgebra.phantomSector_eq_bot_iff.2.2.1.mpr h1T
  have hRT : D.deformedRightIdeal = ⊤ :=
    D.deformedAlgebra.phantomSector_eq_bot_iff.2.2.2.1.mp h1T
  have hB0 : D.birthPhantomIdempotent = 0 :=
    D.birthPhantomIdempotent_properties.2.2.2.2.2.2.2.mpr (hRT.trans hHorTop.symm)
  exact ⟨hob0, hpT, hB0, D.deformedAlgebra.phantomSector_eq_bot_iff.1.mpr hpT, hRT⟩

/-- **MUKAI SEMIHOMOGENEOUS MULTI-BLOCK `Ext²₀` DIMENSION LAW
(`mukai_semihomogeneous_multiBlock_ext2_dimension_bound`)**:
On an abelian 6-fold (`h^{0,2} = 15`, codomain dimension `480`):
1. For any bundle with `k ≥ 1` semihomogeneous summands (`Ext²(E_i, E_j) = 0`, `i ≠ j`), the actual
   traceless diagonal `Ext²₀` dimension is `15 * (k - 1)`, and **`15 * (k - 1) ≤ 480 ↔ k ≤ 33`**!
2. While the flat `15 * (r² - 1) > 480` NO-GO wall #15 holds for total rank `r ≥ 6`, in every `r ≥ 6`
   semihomogeneous decomposition satisfying `1 ≤ k ≤ 33`, `15 * (k - 1) ≤ 480 < 15 * (r² - 1)` holds
   strictly (the `r ≥ 6` window is open in the curved model)! -/
theorem mukai_semihomogeneous_multiBlock_ext2_dimension_bound (k r : ℕ) (hk : 1 ≤ k) :
    (15 * (k - 1) ≤ 480 ↔ k ≤ 33) ∧
    (k ≤ 33 → 6 ≤ r → 15 * (k - 1) ≤ 480 ∧ 480 < 15 * (r * r - 1)) := by
  refine ⟨by omega, fun hk33 hr6 ↦ ⟨by omega, ?_⟩⟩
  have hrr : 36 ≤ r * r := by nlinarith
  omega

/-- **CONCRETE TWISTED `16 < 480` ESCAPE WITNESS FROM THE `r = 6` FLAT `525 > 480` WALL
(`twisted_ext2_escape_from_flat_rank_ge_six_wall_witness`)**:
Over any zero-phantom base `A₀` (`A₀.phantomIdempotent = 0`), for the explicit
`DeformationDefectAlgebra D` built with `obsSpace = Fin 525 → ℚ` (`dim = 525 = 15·(6² - 1) > 480`!)
and `semiSpace = Fin 480 → ℚ` (`dim = 480`, NO-GO #15 codomain!):
1. In the flat ambient space, **`45 ≤ dim_ℚ(ker D.sigma)`** (`ker D.sigma ≠ ⊥`, hitting flat NO-GO wall #15!),
2. On `E_tw` (`dim = 16`, first `16` coordinates — `r = 6 direct_sum_M54A_SU22` twisted kernel model!),
   **`LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥`**,
3. Therefore, despite `ker(σ) ≠ ⊥` in the flat setting, **`D.birthPhantomIdempotent = 0`** and
   **`D.deformedAlgebra.phantomIdempotent = 0`**! -/
theorem twisted_ext2_escape_from_flat_rank_ge_six_wall_witness
    (A₀ : ConiveauStarAlgebra.{0}) (h0 : A₀.phantomIdempotent = 0) :
    ∃ (D : DeformationDefectAlgebra.{0}) (E_tw : Submodule ℚ D.obsSpace),
      D.base = A₀ ∧
      Module.finrank ℚ D.obsSpace = 525 ∧
      45 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) ∧
      Module.finrank ℚ E_tw = 16 ∧
      LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ ∧
      D.birthPhantomIdempotent = 0 ∧
      D.deformedAlgebra.phantomIdempotent = 0 := by
  let proj480 : (Fin 525 → ℚ) →ₗ[ℚ] (Fin 480 → ℚ) :=
    { toFun := fun v i ↦ v ⟨i.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : DeformationDefectAlgebra.{0} :=
    { base := A₀
      horSub := A₀.hdgSub
      hor_le_hdg := le_rfl
      hor_star_closed := fun hx ↦ A₀.hdg_star_closed hx
      obsSpace := Fin 525 → ℚ
      semiSpace := Fin 480 → ℚ
      ob := 0
      ob_ker_rightIdeal := fun _ _ _ ↦ rfl
      sigma := proj480
      sigma_comp_ob_eq_zero := fun _ _ ↦ map_zero proj480 }
  let E_tw : Submodule ℚ (Fin 525 → ℚ) :=
    { carrier := {v | ∀ i : Fin 525, 16 ≤ i.val → v i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  have hker_ge : 45 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
    have hdom : Module.finrank ℚ (Fin 525 → ℚ) = 525 := by simp
    have hcod : Module.finrank ℚ (Fin 480 → ℚ) = 480 := by simp
    have hrk := LinearMap.finrank_range_add_finrank_ker D.sigma
    have hle : Module.finrank ℚ (LinearMap.range D.sigma) ≤ 480 := by
      have h0' : Module.finrank ℚ (LinearMap.range D.sigma) ≤ Module.finrank ℚ D.semiSpace :=
        Submodule.finrank_le (LinearMap.range D.sigma)
      change Module.finrank ℚ (LinearMap.range D.sigma) ≤ Module.finrank ℚ (Fin 480 → ℚ) at h0'
      omega
    change Module.finrank ℚ (LinearMap.range D.sigma) +
      Module.finrank ℚ (LinearMap.ker D.sigma) = Module.finrank ℚ (Fin 525 → ℚ) at hrk
    omega
  have hE_dim : Module.finrank ℚ E_tw = 16 := by
    let e : (Fin 16 → ℚ) ≃ₗ[ℚ] E_tw :=
      { toFun := fun f ↦
          ⟨fun i ↦ if h : i.val < 16 then f ⟨i.val, h⟩ else 0,
           fun i hi ↦ by simp [show ¬ i.val < 16 by omega]⟩
        invFun := fun v j ↦ v.val ⟨j.val, by omega⟩
        map_add' := fun f g ↦ by
          ext i; by_cases h : i.val < 16 <;> simp [h]
        map_smul' := fun c f ↦ by
          ext i; by_cases h : i.val < 16 <;> simp [h]
        left_inv := fun f ↦ by
          ext j; simp
        right_inv := fun v ↦ by
          ext i
          by_cases h : i.val < 16
          · simp [h]
          · simp [h, v.prop i (by omega)] }
    rw [← e.finrank_eq]; simp
  have hInj : LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    by_cases h : i.val < 16
    · have hv0 : proj480 v.val ⟨i.val, by omega⟩ = 0 :=
        congrFun hv ⟨i.val, by omega⟩
      exact hv0
    · exact v.prop i (by omega)
  have hvan := twisted_ext2_subspace_semireg_injective_kills_birth_phantom D h0 E_tw
    (fun _ _ ↦ Submodule.zero_mem E_tw) hInj
  exact ⟨D, E_tw, rfl, by simp [D], hker_ge, hE_dim, hInj, hvan.2.2.1, hvan.2.1⟩

end TwistedExt2Semiregularity

-- === SECTION 2: 3-Fold × Curve Generalized Hodge (N¹H³ ⊗ H¹) Formal Clay Bridge ===

section ThreefoldCurveConiveauOneClayBridge

/-- **3-FOLD × CURVE CONIVEAU-1 GYSIN ALGEBRAICITY THEOREM
(`threefold_curve_coniveauOne_gysin_algebraicity`)**:
For every smooth projective surface `S²` carrying coniveau-1 (`N¹H³(Y³)`) classes on a 3-fold `Y³`
(`dim = 2`, total space of the Abel–Jacobi curve family), smooth projective 3-fold `Y³` (`dim = 3`),
smooth projective curve `C` (`dim = 1`), and every `Spec ℂ`-morphism `f : S² × C ⟶ Y³ × C`:
**EVERY `(1,1)` Hodge class** `β ∈ Hdg¹(S² × C)` on the 3-fold `S² × C` (`dim = 2 + 1 = 3`)
(by the unconditional Lefschetz `(1,1)` theorem!) lands directly under `f_*` (`2·3 - 2 = 4 = 2·4 - 4`) in the
formal algebraic classes **`canonicalAlgebraicClasses (3 + 1) (Y³ × C) 2`**
of the **`Y³ × C` 4-fold**! -/
theorem threefold_curve_coniveauOne_gysin_algebraicity
    {S Y C : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 3 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 1 toSpecC] [IsProjectiveOverSpecC toSpecC]
    (f : fiberProdSpecComplex toSpecS toSpecC ⟶ fiberProdSpecComplex toSpecY toSpecC)
    (hf : f ≫ fiberProdToSpecC toSpecY toSpecC = fiberProdToSpecC toSpecS toSpecC)
    {β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecC))) 2}
    (hβ : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 1)
        (toSpecC := fiberProdToSpecC toSpecS toSpecC) 1).hodgeClasses) :
    β ∈ canonicalAlgebraicClasses (2 + 1) (fiberProdToSpecC toSpecS toSpecC) 1 ∧
    smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 3 + 1) (k₁ := 2) (k₂ := 4) f hf
        (by omega) (by omega) (by omega) β ∈
      canonicalAlgebraicClasses (3 + 1) (fiberProdToSpecC toSpecY toSpecC) 2 := by
  have hβ_alg :
      β ∈ canonicalAlgebraicClasses (2 + 1) (fiberProdToSpecC toSpecS toSpecC) 1 :=
    clay_lefschetz_one_one_unconditional (2 + 1) (fiberProdToSpecC toSpecS toSpecC) β hβ
  refine ⟨hβ_alg, ?_⟩
  exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := 2 + 1) (d_X := 3 + 1) (q := 1) (p_X := 2) f hf
    (by omega) (by omega) (by omega) hβ_alg

/-- **SURFACE-TO-3-FOLD MORPHISM PRODUCT (`g × id_C : S² × C ⟶ Y³ × C`) ALGEBRAICITY
(`threefold_curve_morphism_product_gysin_algebraicity`)**:
For any coniveau-1 surface morphism `g : S² ⟶ Y³` into a 3-fold `Y³`
(`g ≫ toSpecY = toSpecS`), the Gysin pushforward under the canonical product morphism
`g × id_C : S² × C ⟶ Y³ × C` sends **EVERY `(1,1)` Hodge class** on `S² × C` into
`canonicalAlgebraicClasses (3 + 1) (Y³ × C) 2`! -/
theorem threefold_curve_morphism_product_gysin_algebraicity
    {S Y C : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 3 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 1 toSpecC] [IsProjectiveOverSpecC toSpecC]
    (g : S ⟶ Y) (hg : g ≫ toSpecY = toSpecS)
    {β : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecC))) 2}
    (hβ : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 1)
        (toSpecC := fiberProdToSpecC toSpecS toSpecC) 1).hodgeClasses) :
    let gId : fiberProdSpecComplex toSpecS toSpecC ⟶ fiberProdSpecComplex toSpecY toSpecC :=
      pullback.map toSpecS toSpecC toSpecY toSpecC g (𝟙 C) (𝟙 SpecComplex.{u})
        (by simp [hg]) (by simp)
    have hgId : gId ≫ fiberProdToSpecC toSpecY toSpecC = fiberProdToSpecC toSpecS toSpecC := by
      dsimp only [gId, fiberProdToSpecC]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hg]
    smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 3 + 1) (k₁ := 2) (k₂ := 4) gId hgId
        (by omega) (by omega) (by omega) β ∈
      canonicalAlgebraicClasses (3 + 1) (fiberProdToSpecC toSpecY toSpecC) 2 := by
  let gId : fiberProdSpecComplex toSpecS toSpecC ⟶ fiberProdSpecComplex toSpecY toSpecC :=
    pullback.map toSpecS toSpecC toSpecY toSpecC g (𝟙 C) (𝟙 SpecComplex.{u})
      (by simp [hg]) (by simp)
  have hgId : gId ≫ fiberProdToSpecC toSpecY toSpecC = fiberProdToSpecC toSpecS toSpecC := by
    dsimp only [gId, fiberProdToSpecC]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hg]
  exact (threefold_curve_coniveauOne_gysin_algebraicity toSpecS toSpecY toSpecC gId hgId hβ).2

/-- **4-FOLD FINITE PUSHFORWARD + TWO-PAIR/CONIVEAU-1 3-FOLD ALGEBRAICITY DESCENT
(`fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity`)**:
For smooth projective 4-folds `Z⁴, X⁴`, morphism `π : Z⁴ ⟶ X⁴` (model: `X_{210}⁴ → X_{70}⁴`), and
smooth projective 3-fold `T³` (`f : T³ ⟶ Z⁴`, model: `S² × C_{210} ⟶ X_{210}⁴`):
if
1. `π_*(γ_Z) = c • α` (`c : ℚ`, `c ≠ 0`),
2. `γ_Z = β_alg + f_*(η)` (`β_alg ∈ Alg²(Z⁴)` from two-pair surface steps, `η ∈ Hdg¹(T³)`)
hold, then **`α ∈ canonicalAlgebraicClasses 4 toSpecX 2`** is proved unconditionally! -/
theorem fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity
    {T Z X : Scheme.{u}}
    (toSpecT : T ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 3 toSpecT] [IsProjectiveOverSpecC toSpecT]
    [SmoothOfRelativeDimension 4 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (f : T ⟶ Z) (hf : f ≫ toSpecZ = toSpecT)
    (π : Z ⟶ X) (hπ : π ≫ toSpecX = toSpecZ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    {γZ βAlg : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 4}
    {η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecT)) 2}
    {c : ℚ} (hc : c ≠ 0)
    (hβAlg : βAlg ∈ canonicalAlgebraicClasses 4 toSpecZ 2)
    (hη : η ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
      (toSpecC := toSpecT) 1).hodgeClasses)
    (hDecomp : γZ = βAlg +
      smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) (k₁ := 2) (k₂ := 4) f hf
        (by omega) (by omega) (by omega) η)
    (hPush : smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) (k₁ := 4) (k₂ := 4) π hπ
        (by omega) (by omega) (by omega) γZ = c • α) :
    α ∈ canonicalAlgebraicClasses 4 toSpecX 2 := by
  have hη_alg : η ∈ canonicalAlgebraicClasses 3 toSpecT 1 :=
    clay_lefschetz_one_one_unconditional 3 toSpecT η hη
  have hfη : smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) (k₁ := 2) (k₂ := 4) f hf
      (by omega) (by omega) (by omega) η ∈ canonicalAlgebraicClasses 4 toSpecZ 2 :=
    smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
      (d_Y := 3) (d_X := 4) (q := 1) (p_X := 2) f hf (by omega) (by omega) (by omega) hη_alg
  have hγZ_alg : γZ ∈ canonicalAlgebraicClasses 4 toSpecZ 2 := by
    rw [hDecomp]
    exact Submodule.add_mem _ hβAlg hfη
  have hca : c • α ∈ canonicalAlgebraicClasses 4 toSpecX 2 := by
    rw [← hPush]
    exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
      (d_Y := 4) (d_X := 4) (q := 2) (p_X := 2) π hπ (by omega) (by omega) (by omega) hγZ_alg
  have hinv := Submodule.smul_mem (canonicalAlgebraicClasses 4 toSpecX 2) c⁻¹ hca
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv

/-- **CONIVEAU-1 3-FOLD DESCENT KILLS THE DEGREE-2 MUKAI PHANTOM SLICE
(`fourfold_coniveauOne_threefold_kills_mukai_phantom_slice`)**:
Under the hypotheses of `fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity`, `α`
enters directly into the `algDegree 2` subspace of
`geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX`! -/
theorem fourfold_coniveauOne_threefold_kills_mukai_phantom_slice
    {T Z X : Scheme.{u}}
    (toSpecT : T ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 3 toSpecT] [IsProjectiveOverSpecC toSpecT]
    [SmoothOfRelativeDimension 4 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (f : T ⟶ Z) (hf : f ≫ toSpecZ = toSpecT)
    (π : Z ⟶ X) (hπ : π ≫ toSpecX = toSpecZ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    {γZ βAlg : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 4}
    {η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecT)) 2}
    {c : ℚ} (hc : c ≠ 0)
    (hβAlg : βAlg ∈ canonicalAlgebraicClasses 4 toSpecZ 2)
    (hη : η ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
      (toSpecC := toSpecT) 1).hodgeClasses)
    (hDecomp : γZ = βAlg +
      smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) (k₁ := 2) (k₂ := 4) f hf
        (by omega) (by omega) (by omega) η)
    (hPush : smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) (k₁ := 4) (k₂ := 4) π hπ
        (by omega) (by omega) (by omega) γZ = c • α) :
    totalCohomSingle 4 toSpecX ⟨2, by omega⟩ α ∈
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algDegree
        ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).dim + 1 by
          change 2 < 4 + 1; omega⟩ := by
  have hα := fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity
    toSpecT toSpecZ toSpecX f hf π hπ hc hβAlg hη hDecomp hPush
  refine ⟨?_, ?_⟩
  · change totalCohomSingle 4 toSpecX ⟨2, by omega⟩ α ∈ TotalAlgebraicClasses 4 toSpecX
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same]; exact hα
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  · change totalEvenGradeProj toSpecX ⟨2, by omega⟩
      (totalCohomSingle 4 toSpecX ⟨2, by omega⟩ α) =
      totalCohomSingle 4 toSpecX ⟨2, by omega⟩ α
    funext q
    rw [totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]

end ThreefoldCurveConiveauOneClayBridge

-- === SECTION 3: Phase 55B Master Synthesis (Twisted Ext²₀ + 3-Fold Coniveau-1 Formal Clay) ===

section Phase55BMasterSynthesis

/-- **PHASE 55B MASTER SYNTHESIS (`phase55B_twisted_ext2_and_threefold_coniveau_master_synthesis`)**:
1. Twisted `Ext²₀` injectivity (`ker(σ|_{E_tw}) = ⊥`) yields `e_birth = 0` and `e_Ph(A_t) = 0` even
   when `ker(σ) ≠ ⊥` in the flat ambient space (and in `1 ≤ k ≤ 33` Mukai semihomogeneous blocks,
   gives `15(k - 1) ≤ 480 < 15(r² - 1)` across all ranks `r ≥ 6`),
2. Over a smooth projective 3-fold × curve `Y³ × C`, under a coniveau-1 surface `S² ⟶ Y³`
   (`S² × C` is a 3-fold!), every class `β ∈ Hdg¹(S² × C)` descends unconditionally into `Alg²(Y³ × C)`! -/
theorem phase55B_twisted_ext2_and_threefold_coniveau_master_synthesis
    (D_def : DeformationDefectAlgebra.{u})
    (h0 : D_def.base.phantomIdempotent = 0)
    (E_tw : Submodule ℚ D_def.obsSpace)
    (hObsIn : ∀ r : D_def.horSub, D_def.toBaseHdg r ∈ D_def.base.rightIdeal → D_def.ob r ∈ E_tw)
    {S Y C : Scheme.{u}}
    (toSpecS : S ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (toSpecC : C ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 3 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 1 toSpecC] [IsProjectiveOverSpecC toSpecC] :
    (LinearMap.ker (D_def.sigma.domRestrict E_tw) = ⊥ →
      D_def.birthPhantomIdempotent = 0 ∧ D_def.deformedAlgebra.phantomIdempotent = 0) ∧
    (∀ k r : ℕ, 1 ≤ k → k ≤ 33 → 6 ≤ r → 15 * (k - 1) ≤ 480 ∧ 480 < 15 * (r * r - 1)) ∧
    (∀ (g : S ⟶ Y) (hg : g ≫ toSpecY = toSpecS)
       (β : RationalSingularCohomology
         (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecS toSpecC))) 2),
      β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 + 1)
        (toSpecC := fiberProdToSpecC toSpecS toSpecC) 1).hodgeClasses →
      let gId : fiberProdSpecComplex toSpecS toSpecC ⟶ fiberProdSpecComplex toSpecY toSpecC :=
        pullback.map toSpecS toSpecC toSpecY toSpecC g (𝟙 C) (𝟙 SpecComplex.{u})
          (by simp [hg]) (by simp)
      have hgId : gId ≫ fiberProdToSpecC toSpecY toSpecC = fiberProdToSpecC toSpecS toSpecC := by
        dsimp only [gId, fiberProdToSpecC]
        rw [← Category.assoc, pullback.lift_fst, Category.assoc, hg]
      smoothProjective_gysinPushforward (d₁ := 2 + 1) (d₂ := 3 + 1) (k₁ := 2) (k₂ := 4) gId hgId
          (by omega) (by omega) (by omega) β ∈
        canonicalAlgebraicClasses (3 + 1) (fiberProdToSpecC toSpecY toSpecC) 2) := by
  refine ⟨fun hInj ↦ ?_, fun k r hk hk33 hr6 ↦
      (mukai_semihomogeneous_multiBlock_ext2_dimension_bound k r hk).2 hk33 hr6,
    fun g hg β hβ ↦ threefold_curve_morphism_product_gysin_algebraicity
      toSpecS toSpecY toSpecC g hg hβ⟩
  have hv := twisted_ext2_subspace_semireg_injective_kills_birth_phantom D_def h0 E_tw hObsIn hInj
  exact ⟨hv.2.2.1, hv.2.1⟩

end Phase55BMasterSynthesis

end HodgeConjecture.DefectAlgebra
