/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HigherDimDefectAndLefschetzPencilFrontier

/-!
# Phase 28: Coniveau-1 Induction in General Even Dimensions and the Phantom Projector Obstruction
# (`GeneralConiveauInduction`)

Without touching any existing file of Phase 27, this standalone research module lifts the 4-fold
mechanism to **all even dimensions (`d = 2m ≥ 4`)** using only the precompiled Phase 27 API and
directly isolates the open Clay Millennium core obstruction:

1. **Right-Supported Coniveau-1 Projector Equivalence in All Even Dimensions (`d = 2m ≥ 4`) (`SECTION 1`)**:
   - `smoothConiveauOneMiddleSubspace m toSpecX` ($N^1_{\mathrm{sm}} H^{2m}(X, \mathbb{Q})$) is
     defined, and on every irreducible $2m$-fold ($m \ge 2$)
     **`hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom`** is proved:
     $$\mathrm{HasRightConiveauOneHodgeProjector}(m, e)
       \iff \mathrm{NoEvenDimPrimitivePhantom}(m, X).$$
   - This property is shown to be independent of the projective embedding $e$
     (`hasRightConiveauOneHodgeProjector_iff_of_embedding`).
2. **`2m → 2m - 2` Inductive Coniveau-1 Descent (Based on `d ≤ 3`) and the Millennium Bridge (`SECTION 2`)**:
   - **$m = 2$ base step** (`fourfold_and_allDim_surfaceClasses_of_rightConiveauOneProjector`):
     Without requiring the Lefschetz Standard Conjecture $B$, the condition
     `HasRightConiveauOneHodgeProjector (m := 2)` on all irreducible 4-folds yields the official Clay
     Hodge Conjecture on all (including reducible) 4-folds and for surface classes (`p = d - 2`) in
     all dimensions (`d ≥ 4`).
   - **General `2m → 2m - 2` induction**
     (`clayMillennium_of_evenDim_rightConiveauOneProjector_and_lefschetzB`):
     For $m \ge 3$, the $(2m - 1)$-fold Gysin pushforward produces pairs $(Y^{d_Y}, q = d_Y - m)$
     lying in the lower half (`2q < d_Y`); Bertini upper-half collapse lowers the class
     $L_Y^{d_Y - 2q}(\alpha)$ strictly into the even dimension `2q ≤ 2m - 2`, and the final step
     closes precisely via Grothendieck's **Lefschetz Standard Conjecture $B$**
     (`HardLefschetzReflectsAlgebraicity`) (which is also proved to be a direct consequence of
     `ClayMillenniumHodgeConjecture` via `hardLefschetzReflectsAlgebraicity_of_clayMillennium`).
3. **Canonical Orthogonal Decomposition of the Open Core Obstruction: $\Pi_{\mathrm{Hdg}^m_{\mathrm{prim}}} =
   \Pi_{N^1} + \Pi_{\mathrm{Phantom}}$ (`SECTION 3`)**:
   - By polarized Hodge semisimplicity (`PolarizedHodgeStructure.orthogonalHodgeSubstructure`) and
     the Bertini inclusion $\mathrm{im}(L) \le N^1_{\mathrm{sm}}$, on every irreducible $2m$-fold
     ($m \ge 2$) we have the exact orthogonal direct sum decomposition
     (`isCompl_coniveauOnePrimitiveHodge_phantom`):
     $$P^{2m}(X, \mathbb{Q}) \cap \mathrm{Hdg}^m(X)
       \;=\; \bigl(N^1_{\mathrm{sm}} \cap P^{2m}(X) \cap \mathrm{Hdg}^m(X)\bigr)
       \;\oplus_\perp\; \mathrm{Phantom}_{2m}(X, e).$$
   - Projector decomposition (`canonicalPrimitiveHodgeProjector_action_eq_add`):
     $(\Pi_{\mathrm{Hdg}^m_{\mathrm{prim}}})_* = (\Pi_{N^1})_* + (\Pi_{\mathrm{Phantom}})_*$.
   - $\Pi_{N^1}$ is always realized by an explicit right-supported coniveau-1 correspondence
     (`coniveauOnePrimitiveProjector_realizable`), whereas the open obstruction is precisely the
     condition $(\Pi_{\mathrm{Phantom}})_* = 0$
     (`hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero`);
     $\Pi_{\mathrm{Phantom}}$ is orthogonal to all right-supported lower-dimensional correspondences
     and vanishes on $H^{2m, 0}(X)$ (`primitivePhantomProjector_baseChange_kills_topHolomorphic`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Right-Supported Coniveau-1 Projector Equivalence in All Even Dimensions (d = 2m ≥ 4) ===

section GeneralEvenDimRightConiveauProjector

/-- **Smooth Coniveau-1 Middle Cohomology Subspace** `N^1_sm H^{2m}(X, ℚ)`:
the `ℚ`-subspace of `H^{2m}(X, ℚ)` spanned by all Gysin pushforwards
`f_* : H^{2(d_Y - m)}(Y, ℚ) → H^{2m}(X, ℚ)` from smooth projective varieties `Y` of strictly
smaller dimension `m ≤ d_Y < 2 * m`. -/
def smoothConiveauOneMiddleSubspace {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
  Submodule.span ℚ
    (Set.ofPred fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : m ≤ d_Y) (_ : d_Y < 2 * m)
        (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (d_Y - m))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η = β)

/-- Helper: `smoothProjective_middlePairing` agrees with `rationalPoincarePairing`. -/
private lemma gci_middlePairing_eq_rationalPoincarePairing {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) x y =
      smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) x
        (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) y) := by
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 1
  have haux : ∀ {b : ℕ} (hb : 2 * m = b) (hsum : 2 * m + b = 2 * (2 * m)),
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) x y) =
      cohomCast hsum
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) b x
          (cohomCast hb y)) := by
    rintro _ rfl hsum; rfl
  exact haux (by omega) _

/-- Helper: `correspondenceAction` commutes with finite sums of correspondences. -/
private lemma gci_correspondenceAction_sum {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) {ι : Type*} (s : Finset ι)
    (f : ι → RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (∑ i ∈ s, f i) =
      ∑ i ∈ s, correspondenceAction (d := d) (toSpecX := toSpecX) hk (f i) :=
  map_sum (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk) f s

/-- Helper: membership in a summand implies membership in a finite sum of submodules. -/
private lemma gci_submodule_le_finset_sum_of_mem {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {s : Finset ι} {F : ι → Submodule ℚ V} {i : ι} (hi : i ∈ s) {x : V} (hx : x ∈ F i) :
    x ∈ ∑ j ∈ s, F j := by
  classical
  have hle : F i ≤ ∑ j ∈ s, F j := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.notMem_empty i hi).elim
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Submodule.add_eq_sup]
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact le_sup_left
      · exact le_trans (ih hit) le_sup_right
  exact hle hx

/-- Helper: if a middle cohomology class `γ ∈ H^{2m}(X, ℚ)` (`m ≥ 2`) on an irreducible `2m`-fold
`X` is killed by pullback along every smooth projective `(2m - 1)`-fold morphism `i : Y ⟶ X`,
then `γ` is primitive with respect to ANY projective embedding `e` of `X`. -/
private lemma gci_bertini_pullback_zero_implies_primitive {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hkill : ∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
      (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ = 0) :
    γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) := by
  have hbert : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecX]
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) d),
      (∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
        (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY),
        smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := d) i hi d u = 0) →
      u ∈ smoothProjective_rationalPrimitiveSubspace (d := d) e (le_rfl : d ≤ d) := by
    rintro _ rfl _ u hu
    obtain ⟨Y_b, i_b, _, _, _, hi_b_fund⟩ :=
      exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecX) e
    exact bertini_pullback_zero_implies_primitive (d' := 2 * m - 1) (by omega) e i_b rfl
      hi_b_fund (hu Y_b (i_b ≫ toSpecX) i_b rfl)
  exact hbert (2 * m) (by omega) γ hkill

/-- Helper: Poincaré orthogonality of `γ ∈ H^{2m}(X, ℚ)` to a single Gysin range `im(f_*)`
(`m ≤ d_Y < 2m`) forces `f^* γ = 0`. -/
private lemma gci_pullback_eq_zero_of_ortho_gysin {Y X : Scheme.{u}} {m d_Y : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (hlo : m ≤ d_Y) (hhi : d_Y < 2 * m)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hortho : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
        (2 * (d_Y - m)),
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η) γ = 0) :
    smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0 := by
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi b (cohomCast hab u) =
        cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi a u) := by
    rintro a _ rfl u; rfl
  have hpair0 : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
      (2 * (d_Y - m)),
      smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) η
        (cohomCast (by omega : 2 * m = 2 * d_Y - 2 * (d_Y - m))
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
    intro η
    have h1 := hortho η
    rw [gci_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hi
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega),
      hpb_cast, cohomCast_comp] at h1
    exact h1
  have hlin0 : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - (d_Y - m)) ≤ 2 * d_Y)
      (cohomCast (by omega : 2 * m = 2 * (d_Y - (d_Y - m)))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ)) = 0 := by
    apply LinearMap.ext; intro u
    have hu := hpair0 (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) =
      2 * (d_Y - m)) u)
    have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY)
      (by omega : d_Y - m ≤ d_Y)
      (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - (d_Y - m)) = 2 * (d_Y - m)) u)
      (cohomCast (by omega : 2 * m = 2 * (d_Y - (d_Y - m)))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ))
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
      cohomCast_comp, cohomCast_comp, cohomCast_comp] at hs
    have hself : cohomCast (rfl : 2 * d_Y - 2 * (d_Y - (d_Y - m)) =
        2 * d_Y - 2 * (d_Y - (d_Y - m))) u = u := rfl
    rw [hself] at hs
    rw [← hs]
    exact hu
  have h0c := smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y)
    (toSpecC := toSpecY) (by omega : 2 * (d_Y - (d_Y - m)) ≤ 2 * d_Y)
    (hlin0.trans (map_zero _).symm)
  have hback := congrArg (cohomCast (by omega : 2 * (d_Y - (d_Y - m)) = 2 * m)) h0c
  rw [cohomCast_comp, map_zero] at hback
  exact hback

/-- Helper: if `f^* γ = 0` for every smooth projective `f : Y^{d_Y} ⟶ X^{2m}` (`m ≤ d_Y < 2m`),
then `γ` is Poincaré-orthogonal to all of `smoothConiveauOneMiddleSubspace m toSpecX`. -/
private lemma gci_ortho_smoothConiveauOne_of_pullback_eq_zero {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hkill : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
      m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ = 0)
    {u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hu : u ∈ smoothConiveauOneMiddleSubspace m toSpecX) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u γ = 0 := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨Y, d_Y, toSpecY, _, _, f, hi, hlo, hhi, η, rfl⟩
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi b (cohomCast hab z) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi a z) := by
      rintro a _ rfl z; rfl
    rw [gci_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hi
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega),
      hpb_cast, hkill Y d_Y toSpecY f hi hlo hhi, map_zero, map_zero, map_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add w₁ w₂ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul c w _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

/-- **Coniveau-1 Containment of Middle Hodge Classes from Phantom Vanishing**:
On EVERY irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`),
`NoEvenDimPrimitivePhantom m toSpecX` implies that EVERY middle Hodge class lies in the smooth
coniveau-1 subspace `smoothConiveauOneMiddleSubspace m toSpecX` (`Hdg^m(X) ≤ N^1_sm H^{2m}(X)`). -/
theorem hodgeClasses_le_smoothConiveauOneMiddleSubspace_of_noEvenDimPrimitivePhantom
    {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [hprojX : IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (hNoPrim : NoEvenDimPrimitivePhantom m toSpecX) :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses ≤
      smoothConiveauOneMiddleSubspace m toSpecX := by
  classical
  intro α hα
  have hle : m ≤ 2 * m := by omega
  let GenSet : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    Set.ofPred fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : m ≤ d_Y) (_ : d_Y < 2 * m)
        (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (d_Y - m))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η = β
  let S := smoothConiveauOneMiddleSubspace m toSpecX
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  obtain ⟨F, hF_eq⟩ := IsNoetherian.noetherian S
  have hF_fin : ∀ x ∈ F, ∃ t : Finset
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
      (t : Set _) ⊆ GenSet ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hxF ↦ by
    have hxS : x ∈ Submodule.span ℚ GenSet := by
      have : x ∈ S := by rw [← hF_eq]; exact Submodule.subset_span hxF
      exact this
    rw [Submodule.mem_span_set] at hxS
    obtain ⟨c, hc_supp, hc_sum⟩ := hxS
    refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
    rw [← hc_sum, Finsupp.sum]
    exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
  choose t_of ht_sub ht_mem using hF_fin
  let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    F.attach.biUnion fun x ↦ t_of x.val x.prop
  have hT_sub : (T : Set _) ⊆ GenSet := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hy_tx⟩
    exact ht_sub x.val x.prop hy_tx
  have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
    apply le_antisymm
    · rw [← hF_eq, Submodule.span_le]
      intro x hxF
      have hsub : t_of x hxF ⊆ T := fun y hy ↦
        Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
    · exact Submodule.span_mono hT_sub
  have hprobe_ex : ∀ β : T,
      ∃ P : SmoothGysinProbe (2 * m) toSpecX m,
        β.val ∈ P.gysinRange hle ∧ P.gysinRange hle ≤ S := by
    intro ⟨β, hβT⟩
    rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hlo, hhi, η, hη⟩
    let P : SmoothGysinProbe (2 * m) toSpecX m :=
      { src := Y, dimSrc := d_Y, toSpecSrc := toSpecY, isSmoothSrc := hsm, isProjSrc := hpr,
        hom := f, comm := hi, codimSrc := d_Y - m, hq := by omega, hdeg := by omega }
    refine ⟨P, ⟨η, hη⟩, ?_⟩
    rintro _ ⟨η', rfl⟩
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hlo, hhi, η', rfl⟩
  choose P_of hP_mem hP_le using hprobe_ex
  have hS_eq_sum : S = ∑ b ∈ T.attach, (P_of b).gysinRange hle := by
    apply le_antisymm
    · rw [hS_eq_spanT, Submodule.span_le]
      intro β hβT
      exact gci_submodule_le_finset_sum_of_mem
        (F := fun b ↦ (P_of b).gysinRange hle)
        (Finset.mem_attach T ⟨β, hβT⟩) (hP_mem ⟨β, hβT⟩)
    · have hsum_le : ∀ (t : Finset {x // x ∈ T}),
          (∑ b ∈ t, (P_of b).gysinRange hle) ≤ S := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact bot_le
        | @insert b₀ t' hb₀ ih =>
          rw [Finset.sum_insert hb₀, Submodule.add_eq_sup]
          exact sup_le (hP_le b₀) ih
      exact hsum_le T.attach
  let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) := α
  change α' ∈ S
  rw [hS_eq_sum, mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses hle T.attach P_of hα]
  intro γ hγ_hdg hγ_T
  have hγ_S : ∀ u ∈ S,
      smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX) hle u γ = 0 := by
    intro u hu
    rw [hS_eq_sum] at hu
    have hrec : ∀ (t : Finset {x // x ∈ T}),
        (∀ b ∈ t, smoothProjective_pullback (d₁ := (P_of b).dimSrc) (d₂ := 2 * m)
          (P_of b).hom (P_of b).comm (2 * (2 * m - m)) γ = 0) →
        ∀ v ∈ (∑ b ∈ t, (P_of b).gysinRange hle),
          smoothProjective_poincareFunctional (d := 2 * m) (toSpecC := toSpecX) hle v γ = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ v hv
        simp only [Finset.sum_empty] at hv
        rw [(Submodule.mem_bot ℚ).mp hv, map_zero, LinearMap.zero_apply]
      | @insert b₀ t' hb₀ ih =>
        intro ht v hv
        rw [Finset.sum_insert hb₀, Submodule.add_eq_sup, Submodule.mem_sup] at hv
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [map_add, LinearMap.add_apply]
        have h1 :=
          (mem_range_gysinPushforward_iff_ortho_ker_pullback (P_of b₀).hom (P_of b₀).comm
            (P_of b₀).hq hle (P_of b₀).hdeg v₁).mp hv₁ γ
            (ht b₀ (Finset.mem_insert_self b₀ t'))
        have h2 := ih (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)) v₂ hv₂
        rw [h1, h2, add_zero]
    exact hrec T.attach hγ_T u hu
  let γ' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    cohomCast (by omega : 2 * (2 * m - m) = 2 * m) γ
  have hγ'_hdg : γ' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses := by
    have haux : ∀ {a : ℕ} (ha : a = m)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * a)),
        u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) a).hodgeClasses →
        cohomCast (by omega : 2 * a = 2 * m) u ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
            (toSpecC := toSpecX) m).hodgeClasses := by
      rintro _ rfl u hu; exact hu
    exact haux (by omega : 2 * m - m = m) γ hγ_hdg
  have hγ'_ortho : ∀ u ∈ S,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u γ' = 0 := by
    intro u hu
    have h1 := hγ_S u hu
    rw [smoothProjective_poincareFunctional_apply] at h1
    rw [gci_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX)]
    dsimp only [γ']
    rw [cohomCast_comp]
    exact h1
  have hkill : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY), m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ' = 0 := by
    intro Y d_Y toSpecY _ _ f hi hlo hhi
    exact gci_pullback_eq_zero_of_ortho_gysin f hi hlo hhi fun η ↦
      hγ'_ortho _ (Submodule.subset_span
        ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hlo, hhi, η, rfl⟩)
  obtain ⟨e⟩ := hprojX.exists_closedImmersion
  have hγ'_prim : γ' ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m) :=
    gci_bertini_pullback_zero_implies_primitive hm e fun Y toSpecY _ _ i hi ↦
      hkill Y (2 * m - 1) toSpecY i hi (by omega) (by omega)
  have hγ'0 : γ' = 0 := hNoPrim e γ' hγ'_prim hγ'_hdg hkill
  have hγ0 : γ = 0 := by
    have hback := congrArg (cohomCast (by omega : 2 * m = 2 * (2 * m - m))) hγ'0
    dsimp only [γ'] at hback
    rw [cohomCast_comp, map_zero] at hback
    exact hback
  rw [hγ0, map_zero]

/-- **Künneth-Free Right-Coniveau-1 Realization of External Products**:
For ANY `m : ℕ`, ANY `u ∈ H^{2m}(X, ℚ)`, and ANY `v ∈ smoothConiveauOneMiddleSubspace m toSpecX`,
there exists an explicit right-supported lower-dimensional Gysin correspondence
`Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX` whose action on `H^{2m}(X, ℚ)` equals
`(u ⊠ v)_*`. -/
theorem externalProdClass_rightRealizable_of_mem_smoothConiveauOne {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))
    {v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hv : v ∈ smoothConiveauOneMiddleSubspace m toSpecX) :
    ∃ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (externalProdClass (m := m) toSpecX u v) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨W, d_W, toSpecW, hsmW, hprW, g, hg, hlo, hhi, η, rfl⟩
    let toSpecXW := fiberProdToSpecC toSpecX toSpecW
    let Γtilde : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXW)) (2 * d_W) :=
      cohomCast (by omega : 2 * m + 2 * (d_W - m) = 2 * d_W)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXW)) (2 * m) (2 * (d_W - m))
          (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := 2 * m)
            (fiberProdFst toSpecX toSpecW) (fiberProdFst_comm toSpecX toSpecW) (2 * m) u)
          (smoothProjective_pullback (d₁ := 2 * m + d_W) (d₂ := d_W)
            (fiberProdSnd toSpecX toSpecW) (fiberProdSnd_comm toSpecX toSpecW)
            (2 * (d_W - m)) η))
    refine ⟨rightGysinCorr (d := 2 * m) g hg (Nat.le_of_lt hhi) Γtilde,
      Submodule.subset_span ⟨W, d_W, toSpecW, hsmW, hprW, g, hg, hhi, Γtilde, rfl⟩, ?_⟩
    exact rightGysinCorr_externalProd_action_eq (m := m) g hg hlo hhi u η
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    ext α
    rw [correspondenceAction_zero, LinearMap.zero_apply,
      externalProdClass_correspondenceAction (m := m), smul_zero]
  | add w₁ w₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hΓ₁, hact₁⟩
    rcases ih₂ with ⟨Γ₂, hΓ₂, hact₂⟩
    refine ⟨Γ₁ + Γ₂, Submodule.add_mem _ hΓ₁ hΓ₂, ?_⟩
    ext α
    rw [correspondenceAction_add, LinearMap.add_apply, hact₁, hact₂,
      externalProdClass_correspondenceAction (m := m),
      externalProdClass_correspondenceAction (m := m),
      externalProdClass_correspondenceAction (m := m), smul_add]
  | smul c w _ ih =>
    rcases ih with ⟨Γ₁, hΓ₁, hact₁⟩
    refine ⟨c • Γ₁, Submodule.smul_mem _ c hΓ₁, ?_⟩
    ext α
    rw [correspondenceAction_smul, LinearMap.smul_apply, hact₁,
      externalProdClass_correspondenceAction (m := m),
      externalProdClass_correspondenceAction (m := m), smul_comm]

/-- **ALL-EVEN-DIMENSIONAL RIGHT-CONIVEAU-1 HODGE PROJECTOR EQUIVALENCE
(`hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom`)**:
Lifts Phase 27C's fourfold equivalence to **EVERY even dimension `d = 2m ≥ 4`** (`m ≥ 2`):
on EVERY irreducible smooth complex projective `2m`-fold `X / Spec ℂ` with projective embedding `e`,
the canonical primitive Hodge projector `Π_{Hdg^m_prim}(e)` admits a right-supported coniveau-1
realization **IF AND ONLY IF** `NoEvenDimPrimitivePhantom m toSpecX` holds on `X`! -/
theorem hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom
    {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    HasRightConiveauOneHodgeProjector (m := m) e ↔ NoEvenDimPrimitivePhantom m toSpecX := by
  constructor
  · rintro ⟨Γ, hΓ_mem, hΓ_eq⟩ e' γ _ hγ_hdg hkill
    have hγ_prim_e : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m) :=
      gci_bertini_pullback_zero_implies_primitive hm e fun Y toSpecY _ _ i hi ↦
        hkill Y (2 * m - 1) toSpecY i hi (by omega) (by omega)
    have hkill_all : ∀ (W : Scheme.{u}) (d_W : ℕ) (toSpecW : W ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
        (g : W ⟶ X) (hg : g ≫ toSpecX = toSpecW), d_W < 2 * m →
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg (2 * m) γ = 0 := by
      intro W d_W toSpecW _ _ g hg hd_lt
      by_cases hlo : m ≤ d_W
      · exact hkill W d_W toSpecW g hg hlo hd_lt
      · have _ : Subsingleton (RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecW)) (2 * m)) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_W)
            (toSpecC := toSpecW) (by omega)
        exact Subsingleton.elim _ _
    rw [primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e hγ_prim_e hγ_hdg]
    have hself_eq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ γ =
        smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m))
          (correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
            (by omega : 2 * m ≤ 2 * (2 * m)) Γ γ)
          (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) γ) := by
      rw [hΓ_eq, canonicalPrimitiveHodgeProjector_action_of_mem (m := m) e ⟨hγ_prim_e, hγ_hdg⟩,
        gci_middlePairing_eq_rationalPoincarePairing]
    rw [hself_eq]
    refine rightLowerDimCorr_action_ortho (d := 2 * m) (k := 2 * m) (by omega) hΓ_mem γ ?_
    intro W d_W toSpecW _ _ g hg hd_lt
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * m = 2 * (2 * m) - 2 * m),
      hkill_all W d_W toSpecW g hg hd_lt, map_zero]
  · intro hNoPrim
    have hle_N1 := hodgeClasses_le_smoothConiveauOneMiddleSubspace_of_noEvenDimPrimitivePhantom
      hm toSpecX hNoPrim
    let hData := primitiveMiddleHodgeOrthoBasisData (m := m) e
    let n := hData.choose
    let b := hData.choose_spec.choose
    choose Γ_of hΓ_mem hΓ_act using fun i : Fin n ↦
      externalProdClass_rightRealizable_of_mem_smoothConiveauOne (m := m)
        (b i).val (hle_N1 (b i).prop.2)
    let Γ_tot := ∑ i : Fin n,
      (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val)⁻¹ •
        Γ_of i
    refine ⟨Γ_tot, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hΓ_mem i), ?_⟩
    dsimp only [Γ_tot, canonicalPrimitiveHodgeProjector]
    rw [gci_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
      gci_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [correspondenceAction_smul, correspondenceAction_smul]
    exact congrArg (_ • ·) (hΓ_act i)

/-- **Embedding Independence of `HasRightConiveauOneHodgeProjector`**:
On any irreducible smooth projective `2m`-fold `X` (`m ≥ 2`), realizability of the primitive Hodge
projector by a right-supported coniveau-1 correspondence does not depend on the choice of
projective embedding `e`. -/
theorem hasRightConiveauOneHodgeProjector_iff_of_embedding {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (e₁ e₂ : ProjectiveEmbedding toSpecX) :
    HasRightConiveauOneHodgeProjector (m := m) e₁ ↔
      HasRightConiveauOneHodgeProjector (m := m) e₂ := by
  rw [hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecX e₁,
    hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecX e₂]

end GeneralEvenDimRightConiveauProjector

-- === SECTION 2: 2m → 2m - 2 Inductive Coniveau-1 Descent (Based on d ≤ 3) and Millennium Bridge ===

section InductiveConiveauDescent

/-- **Global Even-Dimensional Right-Coniveau-1 Hodge Projector Hypothesis**:
for EVERY `m ≥ 2`, EVERY irreducible smooth complex projective `2m`-fold `X / Spec ℂ`, and EVERY
projective embedding `e`, the canonical primitive middle Hodge projector `Π_{Hdg^m_prim}(e)` admits
a right-supported coniveau-1 realization. -/
def EvenDimRightConiveauOneProjector : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
      [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX),
      HasRightConiveauOneHodgeProjector (m := m) e

/-- **Grothendieck's Lefschetz Standard Conjecture `B` (`HardLefschetzReflectsAlgebraicity`)**:
for EVERY smooth complex projective variety `Y^d`, embedding `e`, and lower-half codimension
`2 * q ≤ d`, if `L_e^{d - 2q}(α) ∈ Alg^{d - q}(Y)` then `α ∈ Alg^q(Y)`.
This is the exact bridge required to descend lower-half classes `(Y^{d_Y}, q)` (`2q < d_Y`, e.g.
`(Y^5, q = 2)` at `m = 3`) from `2m` strictly down to `2q ≤ 2m - 2` via Bertini upper-half
collapse! -/
def HardLefschetzReflectsAlgebraicity : Prop :=
  ∀ (Y : Scheme.{u}) (d : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecY] [IsProjectiveOverSpecC toSpecY]
    (e : ProjectiveEmbedding toSpecY) (q : ℕ) (hq : 2 * q ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)),
    cohomCast (by omega : 2 * (q + (d - 2 * q)) = 2 * (d - q))
      (e.canonicalLefschetzPow q (d - 2 * q) α) ∈
        canonicalAlgebraicClasses d toSpecY (d - q) →
    α ∈ canonicalAlgebraicClasses d toSpecY q

/-- **Necessity of `HardLefschetzReflectsAlgebraicity`**:
Grothendieck's Lefschetz Standard Conjecture `B` is NOT an external assumption — it is an
immediate unconditional consequence of `ClayMillenniumHodgeConjecture.{u}`! -/
theorem hardLefschetzReflectsAlgebraicity_of_clayMillennium
    (hClay : ClayMillenniumHodgeConjecture.{u}) :
    HardLefschetzReflectsAlgebraicity.{u} := by
  intro Y d toSpecY _ _ e q hq α hLα_alg
  have hLα_hdg : cohomCast (by omega : 2 * (q + (d - 2 * q)) = 2 * (d - q))
      (e.canonicalLefschetzPow q (d - 2 * q) α) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecY) (d - q)).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses d toSpecY (d - q) hLα_alg
  have hbijHdg := smoothProjective_hardLefschetz_hodgeClasses_bijective (d := d)
    (toSpecC := toSpecY) e hq
  obtain ⟨⟨β, hβ_hdg⟩, hLβ⟩ := hbijHdg.2 ⟨_, hLα_hdg⟩
  have hval : cohomCast (by omega : 2 * (q + (d - 2 * q)) = 2 * (d - q))
        (e.canonicalLefschetzPow q (d - 2 * q) β) =
      cohomCast (by omega : 2 * (q + (d - 2 * q)) = 2 * (d - q))
        (e.canonicalLefschetzPow q (d - 2 * q) α) :=
    congrArg Subtype.val hLβ
  have hcast_eq : ∀ x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      cohomCast (by omega : 2 * (q + (d - 2 * q)) = 2 * (d - q))
        (e.canonicalLefschetzPow q (d - 2 * q) x) =
      cohomCast (by omega : 2 * q + 2 * (d - 2 * q) = 2 * (d - q))
        (e.canonicalLefschetzPowGeneral (2 * q) (d - 2 * q) x) := by
    intro x
    rw [← ProjectiveEmbedding.canonicalLefschetzPowGeneral_even]
    exact cohomCast_comp _ _ _
  rw [hcast_eq β, hcast_eq α, ← cohomCastEquiv_apply, ← cohomCastEquiv_apply] at hval
  have hβα : β = α :=
    (smoothProjective_hardLefschetz_bijective (d := d) e (k := 2 * q) hq).1
      ((cohomCastEquiv _).injective hval)
  subst hβα
  exact hClay Y d toSpecY q β hβ_hdg

/-- **Single-Dimension Even Middle-Codimension Step (Including Reducible `X^{2m}`)**:
For ANY fixed `m ≥ 2`, if lower codimensions `q < m` hold on all lower-dimensional smooth
projective varieties `d_Y < 2m` and EVERY irreducible `2m`-fold admits a right-supported
coniveau-1 primitive Hodge projector, then **EVERY** smooth projective `2m`-fold (even reducible!)
satisfies `SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m`. -/
theorem evenDim_middle_of_rightConiveauOneProjector_of_lower_codim {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hLower : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY] (q : ℕ),
      d_Y < 2 * m → q < m → SatisfiesClayHodgeConjectureAt d_Y toSpecY q)
    (hProj_m : ∀ (Z : Scheme.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      [IrreducibleSpace Z] (e : ProjectiveEmbedding toSpecZ),
      HasRightConiveauOneHodgeProjector (m := m) e) :
    SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m := by
  refine satisfiesClayHodgeConjectureAt_of_irreducible (d := 2 * m) (p := m)
    (toSpecC := toSpecX) ?_
  intro Z toSpecZ _ hprojZ _
  obtain ⟨e⟩ := hprojZ.exists_closedImmersion
  exact evenDim_middle_of_no_primitive_phantom_of_lower_codim hm toSpecZ hLower
    ((hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecZ e).mp
      (hProj_m Z toSpecZ e))

/-- **UNCONDITIONAL `m = 2` BASE STEP (ZERO LEFSCHETZ `B` REQUIRED!)**:
If EVERY irreducible smooth complex projective fourfold admits `HasRightConiveauOneHodgeProjector
(m := 2) e`, then:
1. **EVERY** smooth complex projective fourfold (including reducible ones!) satisfies the **FULL**
   official Clay Hodge Conjecture (`SatisfiesClayHodgeConjecture 4 toSpecX`), AND
2. **EVERY** smooth complex projective variety of **EVERY dimension `d ≥ 4`** satisfies the Clay
   Hodge Conjecture for **ALL algebraic surface classes (`p = d - 2`)**! -/
theorem fourfold_and_allDim_surfaceClasses_of_rightConiveauOneProjector
    (hProj4 : ∀ (Z : Scheme.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      [IrreducibleSpace Z] (e : ProjectiveEmbedding toSpecZ),
      HasRightConiveauOneHodgeProjector (m := 2) e) :
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    (∀ (X : Scheme.{u}) (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX],
      4 ≤ d → SatisfiesClayHodgeConjectureAt d toSpecX (d - 2)) := by
  have hFourMid : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt 4 toSpecW 2 := by
    intro W toSpecW _ _
    refine evenDim_middle_of_rightConiveauOneProjector_of_lower_codim (m := 2) (by omega)
      toSpecW ?_ hProj4
    intro Y d_Y toSpecY _ _ q _ hq_lt
    by_cases hq0 : q = 0
    · subst hq0; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
    · have hq1 : q = 1 := by omega
      subst hq1; exact clay_lefschetz_one_one_unconditional d_Y toSpecY
  refine ⟨fun X toSpecX _ _ p ↦ ?_, fun X d toSpecX _ _ hd ↦
    surfaceClasses_allDims_of_fourfold_hodge hFourMid d toSpecX hd⟩
  by_cases hp0 : p = 0
  · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecX
  by_cases hp1 : p = 1
  · subst hp1; exact clay_lefschetz_one_one_unconditional 4 toSpecX
  by_cases hp2 : p = 2
  · subst hp2; exact hFourMid X toSpecX
  by_cases hp3 : p = 3
  · subst hp3; exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecX (by omega)
  by_cases hp4 : p = 4
  · subst hp4; exact satisfiesClayHodgeConjectureAt_dim 4 toSpecX
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecX (by omega)

/-- **EXACT `2m → 2m - 2` INDUCTIVE CONIVEAU-1 DESCENT TO EVEN MIDDLE HODGE
(`evenDimMiddle_of_rightConiveauOneProjector_and_lefschetzB`)**:
By strong induction strictly on `m` (reducing `2m` to `2q ≤ 2m - 2` and anchored unconditionally
at `d ≤ 3` for `m ∈ {0, 1}`), `EvenDimRightConiveauOneProjector` together with Grothendieck's
`HardLefschetzReflectsAlgebraicity` implies `EvenDimMiddleHodgeConjecture.{u}`! -/
theorem evenDimMiddle_of_rightConiveauOneProjector_and_lefschetzB
    (hProj : EvenDimRightConiveauOneProjector.{u})
    (hLefB : HardLefschetzReflectsAlgebraicity.{u}) :
    EvenDimMiddleHodgeConjecture.{u} := by
  have hall : ∀ (m : ℕ) (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro X toSpecX _ _
      by_cases hm2 : m < 2
      · -- Unconditional `d ≤ 3` base case (`2 * m ∈ {0, 2} ≤ 3`)!
        exact clayHodgeConjecture_of_dim_le_three_unconditional (2 * m) toSpecX (by omega) m
      · have hm : 2 ≤ m := by omega
        refine evenDim_middle_of_rightConiveauOneProjector_of_lower_codim hm toSpecX ?_
          (hProj m hm)
        intro Y d_Y toSpecY _ hprojY q hd_lt hq_lt
        by_cases hq_gt : d_Y < q
        · exact satisfiesClayHodgeConjectureAt_of_gt_dim d_Y toSpecY hq_gt
        by_cases hd3 : d_Y ≤ 3
        · exact clayHodgeConjecture_of_dim_le_three_unconditional d_Y toSpecY hd3 q
        by_cases hq0 : q = 0
        · subst hq0; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
        by_cases hq1 : q = 1
        · subst hq1; exact clay_lefschetz_one_one_unconditional d_Y toSpecY
        by_cases hupper : d_Y < 2 * q
        · -- Upper half: Bertini drops directly to `2 * (d_Y - q) ≤ 2m - 2`!
          refine satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle toSpecY (by omega)
            hupper ?_
          intro W toSpecW _ _
          exact ih (d_Y - q) (by omega) W toSpecW
        by_cases hmid : d_Y = 2 * q
        · -- Exact lower middle dimension `2q ≤ 2m - 2`: direct IH!
          have haux : ∀ {d₁ : ℕ} (hd : d₁ = 2 * q) [SmoothOfRelativeDimension d₁ toSpecY],
              SatisfiesClayHodgeConjectureAt d₁ toSpecY q := by
            rintro _ rfl _; exact ih q hq_lt Y toSpecY
          exact haux hmid
        · -- Strict lower half `2q < d_Y`: Hard Lefschetz lifts to upper half `d_Y - q`,
          -- Bertini drops `d_Y - q` strictly to `2q ≤ 2m - 2` (IH!), and Lefschetz `B` reflects!
          have hdual_alg : SatisfiesClayHodgeConjectureAt d_Y toSpecY (d_Y - q) := by
            refine satisfiesClayHodgeConjectureAt_of_gt_half_dim_of_evenMiddle toSpecY (by omega)
              (by omega) ?_
            intro W toSpecW _ _
            have hq_sub : d_Y - (d_Y - q) = q := by omega
            have haux : ∀ {a : ℕ} (ha : a = q) [SmoothOfRelativeDimension (2 * a) toSpecW],
                SatisfiesClayHodgeConjectureAt (2 * a) toSpecW a := by
              rintro a rfl _; exact ih a hq_lt W toSpecW
            exact haux hq_sub
          obtain ⟨e_Y⟩ := hprojY.exists_closedImmersion
          intro α hα
          have hL_hdg : cohomCast (by omega : 2 * (q + (d_Y - 2 * q)) = 2 * (d_Y - q))
              (e_Y.canonicalLefschetzPow q (d_Y - 2 * q) α) ∈
                (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
                  (toSpecC := toSpecY) (d_Y - q)).hodgeClasses := by
            have hmem := smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := d_Y) e_Y q
              (d_Y - 2 * q) hα
            have hcast_h : ∀ {a b : ℕ} (hab : a = b)
                (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a)),
                z ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
                  (toSpecC := toSpecY) a).hodgeClasses →
                cohomCast (by omega : 2 * a = 2 * b) z ∈
                  (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
                    (toSpecC := toSpecY) b).hodgeClasses := by
              rintro a _ rfl z hz; exact hz
            exact hcast_h (by omega : q + (d_Y - 2 * q) = d_Y - q) _ hmem
          exact hLefB Y d_Y toSpecY e_Y q (by omega) α (hdual_alg _ hL_hdg)
  intro m _ X toSpecX _ _
  exact hall m X toSpecX

/-- **MASTER INDUCTIVE CONIVEAU-1 MILLENNIUM THEOREM
(`clayMillennium_of_evenDim_rightConiveauOneProjector_and_lefschetzB`)**:
The FULL official zero-free-field `ClayMillenniumHodgeConjecture.{u}` follows from:
1. `EvenDimRightConiveauOneProjector.{u}` (right-supported coniveau-1 realization of the primitive
   Hodge projector `Π_{Hdg^m_prim}` on every irreducible `2m`-fold `m ≥ 2`), AND
2. `HardLefschetzReflectsAlgebraicity.{u}` (Grothendieck's Lefschetz Standard Conjecture `B`),
via `2m → 2m - 2` induction anchored at our unconditional `d ≤ 3` theorem and Phase 27B's master
equivalence `clayMillennium_iff_evenDim_middleCodim`! -/
theorem clayMillennium_of_evenDim_rightConiveauOneProjector_and_lefschetzB
    (hProj : EvenDimRightConiveauOneProjector.{u})
    (hLefB : HardLefschetzReflectsAlgebraicity.{u}) :
    ClayMillenniumHodgeConjecture.{u} :=
  clayMillennium_iff_evenDim_middleCodim.mpr
    (evenDimMiddle_of_rightConiveauOneProjector_and_lefschetzB hProj hLefB)

end InductiveConiveauDescent

-- === SECTION 3: Decomposition of the Open Core Obstruction (Π_{Hdg^m_prim} = Π_{N^1} + Π_{Phantom}) ===

section CoreObstructionDecomposition

/-- The coniveau-1 part of primitive middle Hodge classes:
`N^1_sm H^{2m}(X) ∩ P^{2m}(X) ∩ Hdg^m(X)` inside `primitiveMiddleHodgeSubspace e`. -/
def coniveauOnePrimitiveHodge {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e) :=
  (smoothConiveauOneMiddleSubspace m toSpecX).comap
    (primitiveMiddleHodgeSubspace (m := m) e).subtype

/-- **The Primitive Middle Phantom Subspace** `Phantom_{2m}(X, e)`:
primitive middle Hodge classes `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` annihilated by pullback along EVERY
smooth projective morphism `f : Y^{d_Y} ⟶ X^{2m}` (`m ≤ d_Y < 2m`). -/
def primitivePhantomSubspace {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e) where
  carrier := { γ |
    ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
      m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ.val = 0 }
  add_mem' := fun {a b} ha hb Y d_Y toSpecY _ _ f hi hlo hhi ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) (a.val + b.val) = 0
    rw [map_add, ha Y d_Y toSpecY f hi hlo hhi, hb Y d_Y toSpecY f hi hlo hhi, add_zero]
  zero_mem' := fun Y d_Y toSpecY _ _ f hi _ _ ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) 0 = 0
    exact map_zero _
  smul_mem' := fun q {a} ha Y d_Y toSpecY _ _ f hi hlo hhi ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) (q • a.val) = 0
    rw [map_smul, ha Y d_Y toSpecY f hi hlo hhi, smul_zero]

/-- **Exact Orthogonality Characterization of Phantom Classes**:
`γ ∈ Phantom_{2m}(X, e)` holds **IF AND ONLY IF** `γ` is Poincaré-orthogonal to the entire
smooth coniveau-1 subspace `smoothConiveauOneMiddleSubspace m toSpecX`. -/
theorem mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (γ : primitiveMiddleHodgeSubspace (m := m) e) :
    γ ∈ primitivePhantomSubspace (m := m) e ↔
      ∀ u ∈ smoothConiveauOneMiddleSubspace m toSpecX,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u γ.val = 0 := by
  constructor
  · intro hγ u hu
    exact gci_ortho_smoothConiveauOne_of_pullback_eq_zero hγ hu
  · intro hortho Y d_Y toSpecY _ _ f hi hlo hhi
    exact gci_pullback_eq_zero_of_ortho_gysin f hi hlo hhi fun η ↦
      hortho _ (Submodule.subset_span
        ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hlo, hhi, η, rfl⟩)

/-- **Exact Correspondence-Theoretic Characterization of Phantom Classes**:
`γ ∈ Phantom_{2m}(X, e)` holds **IF AND ONLY IF** `γ` is Poincaré-orthogonal to the image of
**EVERY** right-supported lower-dimensional correspondence `Γ ∈ rightLowerDimCorrSubmodule`! -/
theorem mem_primitivePhantomSubspace_iff_ortho_all_rightLowerDimCorr {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (γ : primitiveMiddleHodgeSubspace (m := m) e) :
    γ ∈ primitivePhantomSubspace (m := m) e ↔
      ∀ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
        ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
              (by omega : 2 * m ≤ 2 * (2 * m)) Γ α) γ.val = 0 := by
  constructor
  · intro hγ Γ hΓ α
    rw [gci_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX)]
    refine rightLowerDimCorr_action_ortho (d := 2 * m) (k := 2 * m) (by omega) hΓ α ?_
    intro W d_W toSpecW _ _ g hg hd_lt
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg b (cohomCast hab u) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg a u) := by
      rintro a _ rfl u; rfl
    rw [hpb_cast (by omega : 2 * m = 2 * (2 * m) - 2 * m)]
    by_cases hlo : m ≤ d_W
    · rw [hγ W d_W toSpecW g hg hlo hd_lt, map_zero]
    · have _ : Subsingleton (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecW)) (2 * m)) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_W)
          (toSpecC := toSpecW) (by omega)
      rw [Subsingleton.elim (smoothProjective_pullback (d₁ := d_W) (d₂ := 2 * m) g hg (2 * m) γ.val)
        0, map_zero]
  · intro hortho
    rw [mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne]
    intro u hu
    by_cases hγ0 : γ.val = 0
    · rw [hγ0, map_zero]
    · obtain ⟨Γ, hΓ_mem, hΓ_act⟩ :=
        externalProdClass_rightRealizable_of_mem_smoothConiveauOne (m := m) γ.val hu
      have h0 := hortho Γ hΓ_mem γ.val
      rw [hΓ_act, externalProdClass_correspondenceAction (m := m),
        map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ.val γ.val ≠
          0 := by
        intro hzero
        exact hγ0 ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e γ.prop.1
          γ.prop.2).mpr hzero)
      exact (mul_eq_zero.mp h0).resolve_left hself_ne

/-- Helper: `smoothConiveauOneMiddleSubspace m toSpecX` is a `HodgeSubstructure` of `H^{2m}(X)`. -/
private def smoothConiveauOneHodgeSubstructure {X : Scheme.{u}} (m : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    HodgeSubstructure
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)) := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let S := smoothConiveauOneMiddleSubspace m toSpecX
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  have hsup_sub : ∀ (A B : HodgeSubstructure V),
      ∃ U : HodgeSubstructure V, U.toSubmodule = A.toSubmodule ⊔ B.toSubmodule := by
    intro A B
    refine ⟨⟨A.toSubmodule ⊔ B.toSubmodule, ?_⟩, rfl⟩
    have hceq : complexifySubmodule (A.toSubmodule ⊔ B.toSubmodule) =
        complexifySubmodule A.toSubmodule ⊔ complexifySubmodule B.toSubmodule := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_sup] at hv
        rcases hv with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup
          (complexificationMap_mem_complexifySubmodule ha)
          (complexificationMap_mem_complexifySubmodule hb)
      · exact sup_le (complexifySubmodule_mono le_sup_left)
          (complexifySubmodule_mono le_sup_right)
    intro z hz r
    rw [hceq] at hz ⊢
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have hdec_add : (DirectSum.decompose V.hodgePiece (a + b) r : Complexification V.carrier) =
        (DirectSum.decompose V.hodgePiece a r : Complexification V.carrier) +
        (DirectSum.decompose V.hodgePiece b r : Complexification V.carrier) := by
      change (DirectSum.decomposeLinearEquiv V.hodgePiece (a + b) r :
        Complexification V.carrier) = _
      rw [map_add]; rfl
    rw [hdec_add]
    exact Submodule.add_mem_sup (A.hodge_decomp a ha r) (B.hodge_decomp b hb r)
  have hfin_sub : ∀ (s : Finset (HodgeSubstructure V)),
      ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ s, W.toSubmodule := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨⊥, fun z hz r ↦ ?_⟩, by simp⟩
      have hbot : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
        apply le_antisymm
        · rw [complexifySubmodule, Submodule.span_le]
          rintro _ ⟨v, hv, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_bot] at hv
          subst hv; simp
        · exact bot_le
      rw [hbot, Submodule.mem_bot] at hz ⊢
      subst hz; simp
    | @insert A s' hA ih =>
      obtain ⟨U', hU'⟩ := ih
      obtain ⟨U, hU⟩ := hsup_sub A U'
      refine ⟨U, ?_⟩
      rw [Finset.sum_insert hA, hU, hU', Submodule.add_eq_sup]
  have hex : ∃ U : HodgeSubstructure V, U.toSubmodule = S := by
    let GenSet : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
      Set.ofPred fun β ↦
        ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
          (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (_ : m ≤ d_Y) (_ : d_Y < 2 * m)
          (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (d_Y - m))),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
            (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
            (by omega) η = β
    obtain ⟨F, hF_eq⟩ := IsNoetherian.noetherian S
    have hF_fin : ∀ x ∈ F, ∃ t : Finset
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
        (t : Set _) ⊆ GenSet ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hxF ↦ by
      have hxS : x ∈ Submodule.span ℚ GenSet := by
        have : x ∈ S := by rw [← hF_eq]; exact Submodule.subset_span hxF
        exact this
      rw [Submodule.mem_span_set] at hxS
      obtain ⟨c, hc_supp, hc_sum⟩ := hxS
      refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
      rw [← hc_sum, Finsupp.sum]
      exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
    choose t_of ht_sub ht_mem using hF_fin
    let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
      F.attach.biUnion fun x ↦ t_of x.val x.prop
    have hT_sub : (T : Set _) ⊆ GenSet := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, _, hy_tx⟩
      exact ht_sub x.val x.prop hy_tx
    have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
      apply le_antisymm
      · rw [← hF_eq, Submodule.span_le]
        intro x hxF
        have hsub : t_of x hxF ⊆ T := fun y hy ↦
          Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
        exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
      · exact Submodule.span_mono hT_sub
    have hW_ex : ∀ β : T, ∃ W : HodgeSubstructure V, β.val ∈ W.toSubmodule ∧ W.toSubmodule ≤ S := by
      intro ⟨β, hβT⟩
      rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, _, _, f, hi, hlo, hhi, η, hη⟩
      let gMap : (smoothProjective_canonicalPureHodgeStructure (d := d_Y)
          (toSpecC := toSpecY) (2 * (d_Y - m))).carrier →ₗ[ℚ] V.carrier :=
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
      let W : HodgeSubstructure V :=
        hodgeSubstructure_range_of_shift gMap (((2 * m : ℕ) : ℤ) - (d_Y : ℤ))
          (fun r y hy ↦
            smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y) (d₂ := 2 * m) f hi
              (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
              (by omega) r y hy)
      refine ⟨W, ⟨η, hη⟩, ?_⟩
      rintro _ ⟨η', rfl⟩
      change smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) η' ∈ S
      exact Submodule.subset_span
        ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hlo, hhi, η', rfl⟩
    choose W_of hW_mem hW_le using hW_ex
    let sW : Finset (HodgeSubstructure V) := T.attach.image W_of
    obtain ⟨U, hU_eq⟩ := hfin_sub sW
    refine ⟨U, le_antisymm ?_ ?_⟩
    · rw [hU_eq]
      have hsum_le : ∀ (s : Finset (HodgeSubstructure V)),
          (∀ W ∈ s, W.toSubmodule ≤ S) → (∑ W ∈ s, W.toSubmodule) ≤ S := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty]; exact bot_le
        | @insert A s' hA ih =>
          intro hs
          rw [Finset.sum_insert hA, Submodule.add_eq_sup]
          exact sup_le (hs A (Finset.mem_insert_self A s'))
            (ih fun W hW ↦ hs W (Finset.mem_insert_of_mem hW))
      exact hsum_le sW fun W hW ↦ by
        rcases Finset.mem_image.mp hW with ⟨b, _, rfl⟩
        exact hW_le b
    · intro x hx
      have hx' : x ∈ Submodule.span ℚ
          (T : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))) := by
        rwa [← hS_eq_spanT]
      clear hx
      induction hx' using Submodule.span_induction with
      | mem β hβT =>
        have hWβ : W_of ⟨β, hβT⟩ ∈ sW :=
          Finset.mem_image.mpr ⟨⟨β, hβT⟩, Finset.mem_attach _ _, rfl⟩
        rw [hU_eq]
        exact gci_submodule_le_finset_sum_of_mem (F := fun W : HodgeSubstructure V ↦ W.toSubmodule)
          hWβ (hW_mem ⟨β, hβT⟩)
      | zero => exact U.toSubmodule.zero_mem
      | add a b _ _ ha hb => exact U.toSubmodule.add_mem ha hb
      | smul c a _ ha => exact U.toSubmodule.smul_mem c ha
  exact ⟨S, fun z hz r ↦ by
    have hEq := hex.choose_spec
    rw [← hEq] at hz ⊢
    exact hex.choose.hodge_decomp z hz r⟩

/-- Helper: on an irreducible `2m`-fold (`m ≥ 2`), EVERY Lefschetz multiple
`e.canonicalLefschetzStep (m - 1) β = β ⌣ H` (`β ∈ H^{2m - 2}(X, ℚ)`) lies in
`smoothConiveauOneMiddleSubspace m toSpecX` via a smooth Bertini section `i_*(i^* β)`. -/
private lemma gci_lefschetzStep_mem_smoothConiveauOne {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1))) :
    cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β) ∈
      smoothConiveauOneMiddleSubspace m toSpecX := by
  have haux : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecX]
      (β₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1))),
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY)
        (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (m - 1))),
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := d) i hi
          (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1))
          (by omega : 2 * ((m - 1) + 1) ≤ 2 * d) (by omega) η =
        e.canonicalLefschetzStep (m - 1) β₀ := by
    rintro _ rfl _ β₀
    obtain ⟨Y, i, _, hsmY, hprY, hi_fund⟩ :=
      exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecX) e
    let toSpecY := i ≫ toSpecX
    let iβ := smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := (2 * m - 1) + 1) i rfl
      (2 * (m - 1)) β₀
    refine ⟨Y, toSpecY, hsmY, hprY, i, rfl, iβ, ?_⟩
    have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * m - 1)
      (d₂ := (2 * m - 1) + 1) (k₁ := 0) (k₂ := 2) (m := 2 * (m - 1)) i rfl
      (by omega) (by omega) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) β₀
    rw [hi_fund] at hproj
    have hone : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * (m - 1))
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) iβ =
        cohomCast (by omega : 2 * (m - 1) = 0 + 2 * (m - 1)) iβ := by
      have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecY))
        (2 * (m - 1)) iβ
      have hback := congrArg (cohomCast (by omega : 2 * (m - 1) = 0 + 2 * (m - 1))) h0
      rw [cohomCast_comp] at hback
      exact hback
    rw [show smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := (2 * m - 1) + 1) i rfl
        (2 * (m - 1)) β₀ = iβ from rfl, hone] at hproj
    have hcomm := smoothProjective_cup_comm (d := (2 * m - 1) + 1) (toSpecC := toSpecX)
      e.hyperplaneClass β₀
    have hev : Even (2 * (2 * (m - 1))) := ⟨2 * (m - 1), by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have h1 := congrArg (cohomCast (by omega : 2 + 2 * (m - 1) = 2 * ((m - 1) + 1))) hcomm
    rw [cohomCast_comp] at h1
    have h2 : cohomCast (by omega : 2 + 2 * (m - 1) = 2 * ((m - 1) + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * (m - 1))
          e.hyperplaneClass β₀) =
        cohomCast (by omega : 2 + 2 * (m - 1) = 2 * ((m - 1) + 1))
          (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := (2 * m - 1) + 1) i rfl
            (by omega) (by omega) (by omega)
            (cohomCast (by omega : 2 * (m - 1) = 0 + 2 * (m - 1)) iβ)) :=
      congrArg (cohomCast (by omega : 2 + 2 * (m - 1) = 2 * ((m - 1) + 1))) hproj.symm
    have hcast_push : ∀ {a b : ℕ} (ha : a = 2 * (m - 1)) (hb : b = 2 * ((m - 1) + 1))
        (h1a : a ≤ 2 * (2 * m - 1)) (h2b : b ≤ 2 * ((2 * m - 1) + 1))
        (hdeg : 2 * (2 * m - 1) - a = 2 * ((2 * m - 1) + 1) - b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
        cohomCast hb (smoothProjective_gysinPushforward (d₁ := 2 * m - 1)
            (d₂ := (2 * m - 1) + 1) i rfl h1a h2b hdeg u) =
          smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := (2 * m - 1) + 1) i rfl
            (by omega : 2 * (m - 1) ≤ 2 * (2 * m - 1))
            (by omega : 2 * ((m - 1) + 1) ≤ 2 * ((2 * m - 1) + 1)) (by omega)
            (cohomCast ha u) := by
      rintro _ _ rfl rfl h1a h2b hdeg u; rfl
    rw [hcast_push (by omega : 0 + 2 * (m - 1) = 2 * (m - 1))
      (by omega : 2 + 2 * (m - 1) = 2 * ((m - 1) + 1)), cohomCast_comp] at h2
    exact (h1.trans h2).symm
  obtain ⟨Y, toSpecY, hsmY, hprY, i, hi, η, hpush⟩ := haux (2 * m) (by omega) β
  have hcast_eq :
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi
          (by omega : 2 * (2 * m - 1 - m) ≤ 2 * (2 * m - 1))
          (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
          (cohomCast (by omega : 2 * (m - 1) = 2 * (2 * m - 1 - m)) η) =
        cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β) := by
    rw [← hpush]
    have hcp : ∀ {a b c d' : ℕ} (hab : a = b) (hcd : c = d')
        (ha : a ≤ 2 * (2 * m - 1)) (hb : b ≤ 2 * (2 * m - 1))
        (hc : c ≤ 2 * (2 * m)) (hd' : d' ≤ 2 * (2 * m))
        (h1 : 2 * (2 * m - 1) - a = 2 * (2 * m) - c)
        (h2 : 2 * (2 * m - 1) - b = 2 * (2 * m) - d')
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi hb hd' h2
            (cohomCast hab u) =
          cohomCast hcd (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi
            ha hc h1 u) := by
      rintro a _ c _ rfl rfl ha hb hc hd' h1 h2 u; rfl
    exact hcp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) η
  exact Submodule.subset_span
    ⟨Y, 2 * m - 1, toSpecY, hsmY, hprY, i, hi, by omega, by omega,
      cohomCast (by omega : 2 * (m - 1) = 2 * (2 * m - 1 - m)) η, hcast_eq⟩

/-- Helper: every Lefschetz multiple `β ⌣ H` (`β ∈ H^{2m - 2}(X)`) is Poincaré-orthogonal to every
primitive class `γ ∈ P^{2m}(X)`. -/
private lemma gci_lefschetzStep_ortho_primitive {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1)))
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)) γ =
      0 := by
  have hLγ : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2 γ
      e.hyperplaneClass = 0 := by
    have hpow : e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m + 1) γ = 0 := hγ
    have h1 : 2 * m - 2 * m + 1 = 1 := by omega
    have haux : ∀ {s : ℕ} (hs : s = 1),
        e.canonicalLefschetzPowGeneral (2 * m) s γ = 0 →
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2 γ
          e.hyperplaneClass = 0 := by
      rintro _ rfl h; exact h
    exact haux h1 hpow
  have hHγ : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * m)
      e.hyperplaneClass γ = 0 := by
    have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) e.hyperplaneClass γ
    have hev : Even (2 * (2 * m)) := ⟨2 * m, by ring⟩
    rw [hev.neg_one_pow, one_smul, hLγ, map_zero] at hcomm
    exact hcomm.symm
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ = 0
  have hcup0 : cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
        (cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β))
        γ) = 0 := by
    have hstep : cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β) =
      cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1)) 2 β
          e.hyperplaneClass) := rfl
    rw [hstep]
    have haux : ∀ {a : ℕ} (ha : 2 * (m - 1) + 2 = a) (hsum : a + 2 * m = 2 * (2 * m)),
        cohomCast hsum
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a (2 * m)
            (cohomCast ha (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
              (2 * (m - 1)) 2 β e.hyperplaneClass)) γ) = 0 := by
      rintro _ rfl hsum
      change cohomCast hsum
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1) + 2) (2 * m)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * (m - 1)) 2 β e.hyperplaneClass) γ) = 0
      have hassoc :=
        smoothProjective_cup_assoc (d := 2 * m) (toSpecC := toSpecX) β e.hyperplaneClass γ
      rw [hHγ, map_zero] at hassoc
      have h0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
          (2 * (m - 1) + 2) (2 * m)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * (m - 1)) 2 β e.hyperplaneClass) γ = 0 := by
        have hback := congrArg (cohomCast (by omega :
          2 * (m - 1) + (2 + 2 * m) = 2 * (m - 1) + 2 + 2 * m)) hassoc
        rw [cohomCast_comp, map_zero] at hback
        exact hback
      rw [h0, map_zero]
    exact haux (by omega) (by omega)
  rw [hcup0, map_zero]

/-- Helper: middle Lefschetz decomposition of `H^{2m}(X, ℚ)` into `P^{2m}(X) + im(L)`. -/
private lemma gci_middle_lefschetz_decomp {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    ∃ β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (m - 1)),
      u - cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β) ∈
        smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m) := by
  have hbij := smoothProjective_hardLefschetz_bijective (d := 2 * m) e (k := 2 * (m - 1))
    (by omega : 2 * (m - 1) ≤ 2 * m)
  obtain ⟨β, hβ⟩ := hbij.2
    (cohomCast (by omega : 2 * m + 2 = 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)))
      (e.canonicalLefschetzOpGeneral (2 * m) u))
  refine ⟨β, ?_⟩
  -- Show `e.canonicalLefschetzPowGeneral (2 * m) 1 (u - L β) = 0`:
  have hpow1 : 2 * m - 2 * m + 1 = 1 := by omega
  have hL_step : e.canonicalLefschetzOpGeneral (2 * m)
      (cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)) =
      cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) = 2 * m + 2)
        (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β) := by
    have hstep : cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β) =
      cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
        (e.canonicalLefschetzOpGeneral (2 * (m - 1)) β) := rfl
    rw [hstep]
    have htwo : 2 * m - 2 * (m - 1) = 2 := by omega
    have haux : ∀ {s : ℕ} (hs : s = 2)
        (h1 : 2 * (m - 1) + 2 = 2 * m) (h2 : 2 * (m - 1) + 2 * s = 2 * m + 2),
        e.canonicalLefschetzOpGeneral (2 * m)
          (cohomCast h1 (e.canonicalLefschetzOpGeneral (2 * (m - 1)) β)) =
        cohomCast h2 (e.canonicalLefschetzPowGeneral (2 * (m - 1)) s β) := by
      rintro _ rfl h1 h2
      have hcastOp : ∀ {a b : ℕ} (hab : a = b) (hsum : a + 2 = b + 2)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          e.canonicalLefschetzOpGeneral b (cohomCast hab y) =
            cohomCast hsum (e.canonicalLefschetzOpGeneral a y) := by
        rintro a _ rfl hsum y; rfl
      exact hcastOp h1 h2 (e.canonicalLefschetzOpGeneral (2 * (m - 1)) β)
    exact haux htwo (by omega) (by omega)
  have hOp_eq : e.canonicalLefschetzOpGeneral (2 * m)
      (u - cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β)) = 0 := by
    rw [map_sub, hL_step, hβ, cohomCast_comp]
    exact sub_self _
  have hfin : ∀ {s : ℕ} (hs : s = 1)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
      e.canonicalLefschetzOpGeneral (2 * m) x = 0 →
      e.canonicalLefschetzPowGeneral (2 * m) s x = 0 := by
    rintro _ rfl x hx; exact hx
  exact hfin hpow1 _ hOp_eq

/-- Helper: universe-polymorphic orthogonal Hodge complement of a Hodge substructure `W` under
any polarization `P` on `V : PureHodgeStructure.{u} k`. -/
private lemma gci_polarization_orthogonal_hodgeSubstructure {k : ℤ} {V : PureHodgeStructure.{u} k}
    (P : Polarization V) (W : HodgeSubstructure V) :
    ∃ Wperp : HodgeSubstructure V,
      Wperp.toSubmodule = P.form.orthogonal W.toSubmodule ∧
      IsCompl W.toSubmodule Wperp.toSubmodule := by
  have hdisj : Disjoint W.toSubmodule (P.form.orthogonal W.toSubmodule) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxPerp
    by_contra hx0
    let u : Complexification V.carrier := complexificationMap V.carrier x
    have hu0 : u ≠ 0 := fun h ↦ hx0 (complexificationMap_injective V.carrier (by simpa [u] using h))
    have huW : u ∈ complexifySubmodule W.toSubmodule :=
      complexificationMap_mem_complexifySubmodule hxW
    have hCuW : V.weilOperator u ∈ complexifySubmodule W.toSubmodule := W.weilOperator_mem huW
    have huPerp : u ∈ (complexifyBilinForm P.form).orthogonal
        (complexifySubmodule W.toSubmodule) := by
      rw [← complexifySubmodule_orthogonal_eq]
      exact complexificationMap_mem_complexifySubmodule hxPerp
    have hzero : complexifyBilinForm P.form (V.weilOperator u)
        (complexificationConj V.carrier u) = 0 := by
      rw [complexificationConj_complexificationMap]
      exact huPerp _ hCuW
    have hpos := P.hodgeRiemann_pos u hu0
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  have hcompl : IsCompl W.toSubmodule (P.form.orthogonal W.toSubmodule) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint P.isRefl).mpr hdisj
  refine ⟨⟨P.form.orthogonal W.toSubmodule, ?_⟩, rfl, hcompl⟩
  classical
  intro z hz p
  rw [complexifySubmodule_orthogonal_eq] at hz ⊢
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  let dw := DirectSum.decompose V.hodgePiece w
  have hwsum : w = ∑ r ∈ dw.support, (dw r : Complexification V.carrier) :=
    (DirectSum.sum_support_decompose V.hodgePiece w).symm
  conv_lhs => rw [hwsum]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hrp : r + p = k
  · let dz := DirectSum.decompose V.hodgePiece z
    have hzsum : z = ∑ q ∈ dz.support, (dz q : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece z).symm
    have hpair_z : complexifyBilinForm P.form (dw r : Complexification V.carrier) z = 0 :=
      hz _ (W.hodge_decomp w hw r)
    rw [hzsum, map_sum] at hpair_z
    have hsingle :
        (∑ q ∈ dz.support,
          complexifyBilinForm P.form (dw r : Complexification V.carrier)
            (dz q : Complexification V.carrier)) =
          complexifyBilinForm P.form (dw r : Complexification V.carrier)
            (dz p : Complexification V.carrier) := by
      by_cases hp : p ∈ dz.support
      · refine Finset.sum_eq_single p ?_ (fun h ↦ absurd hp h)
        intro q _ hqp
        exact P.hodgeRiemann_ortho r q (by omega) _ (dw r).property _ (dz q).property
      · have hzp : (dz p : Complexification V.carrier) = 0 := by
          have : dz p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
          simp [this]
        rw [hzp, map_zero]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        exact P.hodgeRiemann_ortho r q (fun hEq ↦ hp (by rwa [show p = q by omega]))
          _ (dw r).property _ (dz q).property
    rw [← hsingle]; exact hpair_z
  · exact P.hodgeRiemann_ortho r p hrp (dw r) (dw r).property
      (DirectSum.decompose V.hodgePiece z p) (DirectSum.decompose V.hodgePiece z p).property

/-- **EXACT ORTHOGONAL COMPLEMENT THEOREM (`primitiveMiddleHodgeOrtho_coniveauOne_eq_phantom`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X / Spec ℂ` (`m ≥ 2`) with embedding
`e`, the Poincaré-orthogonal complement of `N^1_sm ∩ P^{2m}(X) ∩ Hdg^m(X)` inside
`P^{2m}(X) ∩ Hdg^m(X)` is **EXACTLY** the primitive phantom subspace `Phantom_{2m}(X, e)`! -/
theorem primitiveMiddleHodgeOrtho_coniveauOne_eq_phantom {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    primitiveMiddleHodgeOrtho (m := m) e (coniveauOnePrimitiveHodge (m := m) e) =
      primitivePhantomSubspace (m := m) e := by
  apply le_antisymm
  · intro γ hγ_ortho
    rw [mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne]
    -- Build the polarized primitive Hodge structure `Vp = P^{2m}(X)` and its Hodge substructure
    -- `W_prim = N^1_sm ∩ P^{2m}(X)`:
    let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)
    let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)
    let Vp := P_sub.toPureHodgeStructure
    let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
    let N1_sub := smoothConiveauOneHodgeSubstructure m toSpecX
    let subP : Vp.carrier →ₗ[ℚ] V.carrier := P_sub.toSubmodule.subtype
    let ι : Complexification Vp.carrier →ₗ[ℂ] Complexification V.carrier :=
      LinearMap.baseChange ℂ subP
    let W_mod : Submodule ℚ Vp.carrier := N1_sub.toSubmodule.comap subP
    have hretract_ι : ∀ (π : ℂ →ₗ[ℚ] ℚ) (z : Complexification Vp.carrier),
        complexificationRetract π (ι z) = subP (complexificationRetract π z) :=
      fun π z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          change complexificationRetract π (c ⊗ₜ[ℚ] subP v) =
            subP (complexificationRetract π (c ⊗ₜ[ℚ] v))
          simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hι_mem_iff : ∀ z : Complexification Vp.carrier,
        z ∈ complexifySubmodule W_mod ↔ ι z ∈ complexifySubmodule N1_sub.toSubmodule := by
      intro z
      rw [mem_complexifySubmodule_iff_forall_retract, mem_complexifySubmodule_iff_forall_retract]
      constructor
      · intro hz π; rw [hretract_ι π z]; exact hz π
      · intro hz π; have h := hz π; rwa [hretract_ι π z] at h
    have hι_decomp : ∀ (z : Complexification Vp.carrier) (r : ℤ),
        ι (DirectSum.decompose Vp.hodgePiece z r : Complexification Vp.carrier) =
          (DirectSum.decompose V.hodgePiece (ι z) r : Complexification V.carrier) := by
      classical
      intro z r
      let dz := DirectSum.decompose Vp.hodgePiece z
      have hzsum : z = ∑ s ∈ dz.support, (dz s : Complexification Vp.carrier) :=
        (DirectSum.sum_support_decompose Vp.hodgePiece z).symm
      have hιsum : ι z = ∑ s ∈ dz.support, ι (dz s : Complexification Vp.carrier) := by
        conv_lhs => rw [hzsum]; exact map_sum ι _ _
      have hdec_sum : DirectSum.decompose V.hodgePiece (ι z) =
          ∑ s ∈ dz.support, DirectSum.decompose V.hodgePiece
            (ι (dz s : Complexification Vp.carrier)) := by
        rw [hιsum]
        exact map_sum (DirectSum.decomposeLinearEquiv V.hodgePiece) _ _
      have hterm : ∀ s ∈ dz.support,
          (DirectSum.decompose V.hodgePiece (ι (dz s : Complexification Vp.carrier)) r :
            Complexification V.carrier) =
            if s = r then ι (dz s : Complexification Vp.carrier) else 0 := by
        intro s _
        have hmem : ι (dz s : Complexification Vp.carrier) ∈ V.hodgePiece s := (dz s).prop
        rw [DirectSum.decompose_of_mem V.hodgePiece hmem]
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [hsr, ↓reduceIte]
          have h0 : DirectSum.of (fun i ↦ V.hodgePiece i) s ⟨ι (dz s : _), hmem⟩ r = 0 :=
            DirectSum.of_eq_of_ne s r _ (Ne.symm hsr)
          rw [h0]; rfl
      have hval_r : (DirectSum.decompose V.hodgePiece (ι z) r : Complexification V.carrier) =
          ∑ s ∈ dz.support, (DirectSum.decompose V.hodgePiece
            (ι (dz s : Complexification Vp.carrier)) r : Complexification V.carrier) := by
        rw [hdec_sum]
        have hcoe : ∀ (u : Finset ℤ) (f : ℤ → DirectSum ℤ fun j ↦ V.hodgePiece j),
            ((∑ s ∈ u, f s) r : Complexification V.carrier) =
              ∑ s ∈ u, ((f s) r : Complexification V.carrier) := by
          intro u f
          induction u using Finset.induction_on with
          | empty => simp
          | @insert a u' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply,
              Submodule.coe_add, ih]
        exact hcoe _ _
      rw [hval_r]
      by_cases hr : r ∈ dz.support
      · rw [Finset.sum_eq_single r]
        · rw [hterm r hr]; simp; rfl
        · intro s hs hsr; rw [hterm s hs]; simp [hsr]
        · intro hnot; exact (hnot hr).elim
      · have hzr : (dz r : Complexification Vp.carrier) = 0 := by
          have : dz r = 0 := by simpa [DFinsupp.mem_support_toFun] using hr
          simp [this]
        rw [hzr, map_zero]
        symm
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne : s ≠ r := fun h ↦ hr (h ▸ hs)
        rw [hterm s hs]; simp [hne]
    let W_prim : HodgeSubstructure Vp :=
      { toSubmodule := W_mod
        hodge_decomp := fun z hz r ↦ by
          rw [hι_mem_iff] at hz ⊢
          rw [hι_decomp z r]
          exact N1_sub.hodge_decomp (ι z) hz r }
    obtain ⟨Wperp, hWperp_eq, hcompl⟩ :=
      gci_polarization_orthogonal_hodgeSubstructure P_prim W_prim
    have hdisj : Disjoint W_prim.toSubmodule Wperp.toSubmodule := hcompl.disjoint
    have hcodisj : W_prim.toSubmodule ⊔ Wperp.toSubmodule = ⊤ := hcompl.sup_eq_top
    -- Decompose `γ_p ∈ Vp` as `w + z` (`w ∈ W_prim`, `z ∈ Wperp`):
    let γ_p : Vp.carrier := ⟨γ.val, γ.prop.1⟩
    have hmem_sup : γ_p ∈ W_prim.toSubmodule ⊔ Wperp.toSubmodule := by rw [hcodisj]; trivial
    rcases Submodule.mem_sup.mp hmem_sup with ⟨w, hwW, z, hzPerp, hwz⟩
    -- Prove `w.val ∈ Hdg^m(X)` using Hodge decomposition of `W_prim` and `Wperp`!
    have hw_hdg : w.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecX) m).hodgeClasses := by
      have hdisj_C : ∀ x : Complexification Vp.carrier,
          x ∈ complexifySubmodule W_prim.toSubmodule →
          x ∈ complexifySubmodule Wperp.toSubmodule → x = 0 := by
        intro x hxW hxP
        have hbot : x ∈ complexifySubmodule (⊥ : Submodule ℚ Vp.carrier) := by
          rw [mem_complexifySubmodule_iff_forall_retract] at hxW hxP ⊢
          intro π
          exact (Submodule.disjoint_def.mp hdisj) _ (hxW π) (hxP π)
        have hbot_eq : complexifySubmodule (⊥ : Submodule ℚ Vp.carrier) = ⊥ := by
          apply le_antisymm
          · rw [complexifySubmodule, Submodule.span_le]
            rintro _ ⟨v, hv, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_bot] at hv; subst hv; simp
          · exact bot_le
        rwa [hbot_eq, Submodule.mem_bot] at hbot
      have hγ_piece : complexificationMap Vp.carrier γ_p ∈ Vp.hodgePiece (m : ℤ) := by
        change ι ((1 : ℂ) ⊗ₜ[ℚ] γ_p) ∈ V.hodgePiece (m : ℤ)
        dsimp only [ι]; rw [LinearMap.baseChange_tmul]; exact γ.prop.2
      have hdec_r : ∀ r : ℤ, r ≠ (m : ℤ) →
          (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier w) r :
            Complexification Vp.carrier) = 0 := by
        intro r hr
        have hsum_0 :
            (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier w) r :
              Complexification Vp.carrier) +
            (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier z) r :
              Complexification Vp.carrier) = 0 := by
          have hadd :
              (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier w) r :
                Complexification Vp.carrier) +
              (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier z) r :
                Complexification Vp.carrier) =
              (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier γ_p) r :
                Complexification Vp.carrier) := by
            rw [← hwz, map_add]
            change _ = (DirectSum.decomposeLinearEquiv Vp.hodgePiece
              (complexificationMap Vp.carrier w + complexificationMap Vp.carrier z) r :
              Complexification Vp.carrier)
            rw [map_add]; rfl
          rw [hadd, DirectSum.decompose_of_mem Vp.hodgePiece hγ_piece]
          have h0 : DirectSum.of (fun i ↦ Vp.hodgePiece i) (m : ℤ) ⟨_, hγ_piece⟩ r = 0 :=
            DirectSum.of_eq_of_ne (m : ℤ) r _ hr
          rw [h0]; rfl
        have hmemW := W_prim.hodge_decomp _ (complexificationMap_mem_complexifySubmodule hwW) r
        have hmemP := Wperp.hodge_decomp _ (complexificationMap_mem_complexifySubmodule hzPerp) r
        have hneg : (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier w) r :
            Complexification Vp.carrier) =
          -(DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier z) r :
            Complexification Vp.carrier) := eq_neg_of_add_eq_zero_left hsum_0
        exact hdisj_C _ hmemW (hneg ▸ Submodule.neg_mem _ hmemP)
      have hw_piece : complexificationMap Vp.carrier w ∈ Vp.hodgePiece (m : ℤ) := by
        classical
        let dw := DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier w)
        have hsum := (DirectSum.sum_support_decompose Vp.hodgePiece
          (complexificationMap Vp.carrier w)).symm
        rw [hsum]
        by_cases hm_mem : (m : ℤ) ∈ dw.support
        · rw [Finset.sum_eq_single (m : ℤ)]
          · exact (dw (m : ℤ)).prop
          · intro r _ hrm; exact hdec_r r hrm
          · intro hnot; exact (hnot hm_mem).elim
        · have h0 : ∑ r ∈ dw.support, (dw r : Complexification Vp.carrier) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ hdec_r r (fun h ↦ hm_mem (h ▸ hr))
          rw [h0]; exact Submodule.zero_mem _
      have hsub_w : ι (complexificationMap Vp.carrier w) = complexificationMap V.carrier w.val := by
        dsimp only [ι]; rw [complexificationMap_apply, LinearMap.baseChange_tmul]; rfl
      change complexificationMap V.carrier w.val ∈ V.hodgePiece (m : ℤ)
      rw [← hsub_w]; exact hw_piece
    -- Translate `P_prim.form` to a nonzero sign multiple of `smoothProjective_middlePairing`:
    have hP_eq : ∀ a b : Vp.carrier,
        P_prim.form a b =
          (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) a.val b.val := by
      intro a b
      change (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + (2 * m + 2 * (2 * m - 2 * m)) = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m + 2 * (2 * m - 2 * m))
                a.val (e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m) b.val))) =
        (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
            (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m) a.val b.val))
      congr 2
      have haux : ∀ {s : ℕ} (hs : s = 0)
          (h1 : 2 * m + (2 * m + 2 * s) = 2 * (2 * m)),
          cohomCast h1
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * m) (2 * m + 2 * s)
                a.val (e.canonicalLefschetzPowGeneral (2 * m) s b.val)) =
            cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
                a.val b.val) := by
        rintro _ rfl h1; rfl
      exact haux (Nat.sub_self (2 * m)) _
    have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    -- Show `w = 0` from `⟨w, γ⟩_X = 0` and `⟨w, z⟩_X = 0`!
    have hzPerp' : z ∈ P_prim.form.orthogonal W_prim.toSubmodule := by
      rwa [← hWperp_eq]
    have hw_pair_z : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val z.val =
        0 := by
      have h0 : P_prim.form w z = 0 := hzPerp' w hwW
      rw [hP_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_left hsign_ne
    have hw_pair_γ : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val γ.val =
        0 :=
      hγ_ortho ⟨w.val, w.prop, hw_hdg⟩ hwW
    have hw_self :
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w.val w.val = 0 := by
      let w_val : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) := w.val
      let z_val : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) := z.val
      have hγ_val : γ.val = w_val + z_val := (congrArg Subtype.val hwz).symm
      have h1 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w_val
          (w_val + z_val) = 0 := hγ_val ▸ hw_pair_γ
      rw [map_add] at h1
      have hz0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w_val z_val = 0 :=
        hw_pair_z
      rw [hz0, add_zero] at h1
      exact h1
    have hw0 : w.val = 0 :=
      (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e w.prop hw_hdg).mpr hw_self
    have hγ_eq_z : γ_p = z := by
      have hw0' : w = 0 := Subtype.ext hw0
      rw [← hwz, hw0', zero_add]
    -- Now `γ` is orthogonal to ALL of `W_prim = N^1_sm ∩ P^{2m}` AND to `im(L)`, hence to `N^1_sm`!
    intro u hu
    obtain ⟨β, hu_prim⟩ := gci_middle_lefschetz_decomp hm e u
    let Lβ := cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)
    have hLβ_mem : Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
      gci_lefschetzStep_mem_smoothConiveauOne hm e β
    have hu0_mem : u - Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
      Submodule.sub_mem _ hu hLβ_mem
    let u₀ : Vp.carrier := ⟨u - Lβ, hu_prim⟩
    have hu₀_W : u₀ ∈ W_prim.toSubmodule := hu0_mem
    have hpair_u0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (u - Lβ) γ.val =
        0 := by
      have h0 : P_prim.form u₀ z = 0 := hzPerp' u₀ hu₀_W
      rw [← hγ_eq_z, hP_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_left hsign_ne
    have hpair_Lβ : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) Lβ γ.val = 0 :=
      gci_lefschetzStep_ortho_primitive hm e β γ.prop.1
    have hu_split : u = (u - Lβ) + Lβ := (sub_add_cancel u Lβ).symm
    rw [hu_split, map_add, LinearMap.add_apply, hpair_u0, hpair_Lβ, add_zero]
  · intro γ hγ_ph w hw
    exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e γ).mp hγ_ph w.val hw

/-- **EXACT ORTHOGONAL DIRECT-SUM SPLITTING OF PRIMITIVE MIDDLE HODGE CLASSES
(`isCompl_coniveauOnePrimitiveHodge_phantom`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`),
$$P^{2m}(X, \mathbb{Q}) \cap \mathrm{Hdg}^m(X)
  \;=\; \bigl(N^1_{\mathrm{sm}} \cap P^{2m}(X) \cap \mathrm{Hdg}^m(X)\bigr)
  \;\oplus_\perp\; \mathrm{Phantom}_{2m}(X, e)!$$ -/
theorem isCompl_coniveauOnePrimitiveHodge_phantom {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    IsCompl (coniveauOnePrimitiveHodge (m := m) e) (primitivePhantomSubspace (m := m) e) := by
  rw [← primitiveMiddleHodgeOrtho_coniveauOne_eq_phantom hm e]
  exact primitiveMiddleHodge_isCompl_ortho (m := m) e (coniveauOnePrimitiveHodge (m := m) e)

/-- Self-contained finite-dimensional Gram–Schmidt over `ℚ` for any positive-definite symmetric
bilinear form (used to construct exact orthogonal projectors on subspaces `U ≤ P^{2m} ∩ Hdg^m`). -/
private theorem gci_exists_orthogonal_basis_of_posDef {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (B : LinearMap.BilinForm ℚ V)
    (hSymm : ∀ u v : V, B u v = B v u) (hPos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    ∃ (n : ℕ) (b : Fin n → V),
      (∀ i : Fin n, b i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → B (b i) (b j) = 0) ∧
      (∀ v : V, v = ∑ i : Fin n, (B v (b i) / B (b i) (b i)) • b i) := by
  classical
  suffices hSub : ∀ (k : ℕ) (W : Submodule ℚ V), Module.finrank ℚ W = k →
      ∃ (b : Fin k → V),
        (∀ i : Fin k, b i ∈ W) ∧ (∀ i : Fin k, b i ≠ 0) ∧
        (∀ i j : Fin k, i ≠ j → B (b i) (b j) = 0) ∧
        (∀ v ∈ W, v = ∑ i : Fin k, (B v (b i) / B (b i) (b i)) • b i) by
    obtain ⟨b, _, hne, horth, hspan⟩ := hSub (Module.finrank ℚ V) ⊤ (finrank_top ℚ V)
    exact ⟨Module.finrank ℚ V, b, hne, horth, fun v ↦ hspan v Submodule.mem_top⟩
  intro k
  induction k with
  | zero =>
    intro W hW0
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v hv ↦ ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    rw [hbot, Submodule.mem_bot] at hv; simp [hv]
  | succ k ih =>
    intro W hWk
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hWk; exact Nat.succ_ne_zero k hWk.symm
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hBv₀_ne : B v₀ v₀ ≠ 0 := (hPos v₀ hv₀_ne).ne'
    let ℓ : W →ₗ[ℚ] ℚ :=
      { toFun := fun u ↦ B u.val v₀
        map_add' := fun u₁ u₂ ↦ by simp [map_add]
        map_smul' := fun c u ↦ by simp [map_smul] }
    let W' : Submodule ℚ V := (LinearMap.ker ℓ).map W.subtype
    have hW'_le : W' ≤ W := by rintro _ ⟨u, _, rfl⟩; exact u.prop
    have hℓ_surj : Function.Surjective ℓ := fun q ↦
      ⟨(q / B v₀ v₀) • (⟨v₀, hv₀W⟩ : W), by
        dsimp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower]
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ q hBv₀_ne]⟩
    have hrank_ker : Module.finrank ℚ (LinearMap.ker ℓ) = k := by
      have hr := LinearMap.finrank_range_add_finrank_ker ℓ
      rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self, hWk] at hr
      omega
    have hrank_W' : Module.finrank ℚ W' = k := by
      have hker_iso : LinearMap.ker ℓ ≃ₗ[ℚ] W' :=
        LinearEquiv.ofInjective (W.subtype.comp (LinearMap.ker ℓ).subtype)
          ((Submodule.injective_subtype W).comp (Submodule.injective_subtype _)) |>.trans
          (LinearEquiv.ofEq _ _ (by ext x; simp [W', LinearMap.mem_range]))
      rw [← hker_iso.finrank_eq, hrank_ker]
    obtain ⟨b', hb'_mem, hb'_ne, hb'_orth, hb'_span⟩ := ih W' hrank_W'
    have hb'_ortho_v₀ : ∀ i : Fin k, B (b' i) v₀ = 0 := fun i ↦ by
      rcases hb'_mem i with ⟨u, hu_ker, hu_eq⟩
      rw [← hu_eq]; exact hu_ker
    let b : Fin (k + 1) → V := Fin.cons v₀ b'
    refine ⟨b, fun i ↦ Fin.cases hv₀W (fun j ↦ hW'_le (hb'_mem j)) i,
      fun i ↦ Fin.cases hv₀_ne hb'_ne i, ?_, ?_⟩
    · intro i j hij
      revert j hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        rw [hSymm, hb'_ortho_v₀ j']
      · intro j
        refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
        · simp only [b, Fin.cons_zero, Fin.cons_succ]; exact hb'_ortho_v₀ i'
        · simp only [b, Fin.cons_succ]
          exact hb'_orth i' j' fun h ↦ hne (congrArg Fin.succ h)
    · intro v hvW
      let c₀ : ℚ := B v v₀ / B v₀ v₀
      let w : V := v - c₀ • v₀
      have hw_mem : w ∈ W' := by
        refine ⟨⟨w, W.sub_mem hvW (W.smul_mem c₀ hv₀W)⟩, ?_, rfl⟩
        change B (v - c₀ • v₀) v₀ = 0
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hBv₀_ne, sub_self]
      have hw_span := hb'_span w hw_mem
      have hcoef : ∀ i : Fin k, B w (b' i) = B v (b' i) := fun i ↦ by
        dsimp only [w]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hSymm v₀ (b' i),
          hb'_ortho_v₀ i, smul_zero, sub_zero]
      rw [Fin.sum_univ_succ]
      simp only [b, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq : (∑ i : Fin k, (B v (b' i) / B (b' i) (b' i)) • b' i) = w := by
        conv_rhs => rw [hw_span]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcoef i]
      rw [hsum_eq]; dsimp only [w, c₀]; abel

/-- Positive-definite orthogonal basis for ANY subspace `U ≤ P^{2m}(X) ∩ Hdg^m(X)`. -/
theorem subspaceOrthoBasisData {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e)) :
    ∃ (n : ℕ) (b : Fin n → U),
      (∀ i : Fin n, b i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → primitiveMiddleHodgePosForm e (b i).val (b j).val = 0) ∧
      (∀ v : U, v = ∑ i : Fin n,
        (primitiveMiddleHodgePosForm e v.val (b i).val /
          primitiveMiddleHodgePosForm e (b i).val (b i).val) • b i) := by
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let B : LinearMap.BilinForm ℚ U :=
    { toFun := fun u ↦
        { toFun := fun v ↦ primitiveMiddleHodgePosForm (m := m) e u.val v.val
          map_add' := fun v₁ v₂ ↦ map_add _ v₁.val v₂.val
          map_smul' := fun c v ↦ by simp [map_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        change primitiveMiddleHodgePosForm (m := m) e (u₁.val + u₂.val) v.val = _
        rw [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        change primitiveMiddleHodgePosForm (m := m) e (c • u.val) v.val = _
        rw [map_smul, LinearMap.smul_apply]; rfl }
  exact gci_exists_orthogonal_basis_of_posDef B
    (fun u v ↦ primitiveMiddleHodgePosForm_symm e u.val v.val)
    (fun v hv ↦ primitiveMiddleHodgePosForm_pos e v.val fun h0 ↦ hv (Subtype.ext h0))

/-- **Canonical Orthogonal Projector Correspondence onto ANY Subspace `U ≤ P^{2m}(X) ∩ Hdg^m(X)`**:
`Π_U := ∑_i ⟨e_i, e_i⟩_X⁻¹ • (e_i ⊠ e_i) ∈ H^{4m}(X × X, ℚ)`. -/
def subspaceOrthoProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e)) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  let hData := subspaceOrthoBasisData (m := m) e U
  let n := hData.choose
  let b := hData.choose_spec.choose
  ∑ i : Fin n,
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val.val (b i).val.val)⁻¹ •
      externalProdClass toSpecX (b i).val.val (b i).val.val

/-- `Π_U` is unconditionally a middle Hodge class in `Hdg^{2m}(X × X)`! -/
theorem subspaceOrthoProjector_mem_hodgeClasses {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e)) :
    subspaceOrthoProjector (m := m) e U ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses := by
  dsimp only [subspaceOrthoProjector]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  let b := (subspaceOrthoBasisData (m := m) e U).choose_spec.choose
  exact externalProdClass_mem_hodgeClasses (b i).val.prop.2 (b i).val.prop.2

/-- Exact action formula of `Π_U` on any `α ∈ H^{2m}(X, ℚ)`. -/
lemma subspaceOrthoProjector_action_eq_sum {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    let hData := subspaceOrthoBasisData (m := m) e U
    let n := hData.choose
    let b := hData.choose_spec.choose
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (subspaceOrthoProjector (m := m) e U) α =
      ∑ i : Fin n,
        (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α (b i).val.val /
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (b i).val.val (b i).val.val) • (b i).val.val := by
  dsimp only [subspaceOrthoProjector]
  let hData := subspaceOrthoBasisData (m := m) e U
  let n := hData.choose
  let b := hData.choose_spec.choose
  rw [gci_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [correspondenceAction_smul, LinearMap.smul_apply,
    externalProdClass_correspondenceAction, smul_smul, div_eq_inv_mul]

/-- `Π_U` acts as the identity on every `γ ∈ U`! -/
theorem subspaceOrthoProjector_action_of_mem {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    {γ : primitiveMiddleHodgeSubspace (m := m) e} (hγ : γ ∈ U) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (subspaceOrthoProjector (m := m) e U) γ.val = γ.val := by
  rw [subspaceOrthoProjector_action_eq_sum]
  let hData := subspaceOrthoBasisData (m := m) e U
  let n := hData.choose
  let b := hData.choose_spec.choose
  have hspan := hData.choose_spec.choose_spec.2.2 ⟨γ, hγ⟩
  have hval := congrArg (fun x : U ↦ x.val.val) hspan
  have hmap_sum : ∀ (s : Finset (Fin n)) (f : Fin n → U),
      (∑ i ∈ s, f i).val.val = ∑ i ∈ s, (f i).val.val := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).val.val + (∑ i ∈ t, f i).val.val = _
      rw [ih]
  rw [hmap_sum] at hval
  conv_rhs => rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ • (b i).val.val = _ • (b i).val.val
  congr 1
  dsimp only [primitiveMiddleHodgePosForm, LinearMap.coe_mk, AddHom.coe_mk]
  have hsign_ne : ((-1 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  exact (mul_div_mul_left _ _ hsign_ne).symm

/-- `Π_U` annihilates every class Poincaré-orthogonal to `U`! -/
theorem subspaceOrthoProjector_action_of_ortho {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hα : ∀ u ∈ U, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α u.val = 0) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (subspaceOrthoProjector (m := m) e U) α = 0 := by
  rw [subspaceOrthoProjector_action_eq_sum]
  let b := (subspaceOrthoBasisData (m := m) e U).choose_spec.choose
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hα (b i).val (b i).prop, zero_div, zero_smul]

/-- For ANY subspace `U ≤ P^{2m}(X) ∩ Hdg^m(X)`, `(Π_U)_{*, ℂ}` annihilates `H^{2m, 0}(X)`! -/
theorem subspaceOrthoProjector_baseChange_kills_topHolomorphic {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (U : Submodule ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)) :
    LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (subspaceOrthoProjector (m := m) e U)) x = 0 := by
  -- Factor `(Π_U)_* = (Π_U)_* ∘ (Π_{Hdg^m_prim})_*` and invoke Phase 27C's vanishing theorem!
  have hcomp :
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (subspaceOrthoProjector (m := m) e U)).comp
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (canonicalPrimitiveHodgeProjector (m := m) e)) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (subspaceOrthoProjector (m := m) e U) := by
    apply LinearMap.ext; intro α
    rw [LinearMap.comp_apply, subspaceOrthoProjector_action_eq_sum,
      subspaceOrthoProjector_action_eq_sum]
    let b := (subspaceOrthoBasisData (m := m) e U).choose_spec.choose
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    -- Show `⟨(Π_{Hdg^m_prim})_* α, b_i⟩_X = ⟨α, b_i⟩_X` using symmetry of `middlePairing`!
    have hdiff_ortho : ∀ γ ∈ primitiveMiddleHodgeSubspace (m := m) e,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (α - correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
            (by omega : 2 * m ≤ 2 * (2 * m))
            (canonicalPrimitiveHodgeProjector (m := m) e) α) γ = 0 := by
      intro γ hγ
      have hsymm : ∀ u v : RationalSingularCohomology
            (TopCat.of (ComplexPoints toSpecX)) (2 * m),
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v =
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) v u := by
        intro u v
        change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
          smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
        congr 1
        have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) u v
        have hev : Even (2 * m * (2 * m)) := ⟨m * (2 * m), by ring⟩
        rw [hev.neg_one_pow, one_smul] at hcomm
        have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
        rw [cohomCast_comp] at h1
        exact h1.symm
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      -- Expand `⟨(Π)_* α, γ⟩ = ∑_j (⟨α, e_j⟩ / ⟨e_j, e_j⟩) ⟨e_j, γ⟩ = ⟨α, (Π)_* γ⟩ = ⟨α, γ⟩`!
      rw [canonicalPrimitiveHodgeProjector_action_eq_sum, map_sum, LinearMap.sum_apply]
      have hγ_eq := canonicalPrimitiveHodgeProjector_action_of_mem (m := m) e hγ
      conv_lhs => rw [← hγ_eq, canonicalPrimitiveHodgeProjector_action_eq_sum, map_sum]
      let b0 := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hsymm γ (b0 j).val]
      ring
    have h0 := hdiff_ortho (b i).val.val (b i).val.prop
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0.symm
  rw [← hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    canonicalPrimitiveHodgeProjector_baseChange_kills_topHolomorphic hm e hx, map_zero]

/-- **The Coniveau-1 Primitive Hodge Projector** `Π_{N^1}(e) ∈ Hdg^{2m}(X × X)`:
orthogonal projector onto `N^1_sm H^{2m}(X) ∩ P^{2m}(X) ∩ Hdg^m(X)`. -/
def coniveauOnePrimitiveProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  subspaceOrthoProjector (m := m) e (coniveauOnePrimitiveHodge (m := m) e)

/-- **The Primitive Phantom Hodge Projector** `Π_{Phantom}(e) ∈ Hdg^{2m}(X × X)`:
orthogonal projector onto `Phantom_{2m}(X, e)` — the exact irreducible core obstruction! -/
def primitivePhantomProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  subspaceOrthoProjector (m := m) e (primitivePhantomSubspace (m := m) e)

/-- **UNCONDITIONAL REALIZABILITY OF `Π_{N^1}`**:
On **EVERY** smooth projective `2m`-fold `X` (without ANY conjecture!), the coniveau-1 projector
`Π_{N^1}(e)` is realized by an explicit right-supported lower-dimensional Gysin correspondence
`Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX`! -/
theorem coniveauOnePrimitiveProjector_realizable {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    ∃ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (coniveauOnePrimitiveProjector (m := m) e) := by
  let hData := subspaceOrthoBasisData (m := m) e (coniveauOnePrimitiveHodge (m := m) e)
  let n := hData.choose
  let b := hData.choose_spec.choose
  choose Γ_of hΓ_mem hΓ_act using fun i : Fin n ↦
    externalProdClass_rightRealizable_of_mem_smoothConiveauOne (m := m)
      (b i).val.val (b i).prop
  let Γ_tot := ∑ i : Fin n,
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val.val (b i).val.val)⁻¹ •
      Γ_of i
  refine ⟨Γ_tot, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hΓ_mem i), ?_⟩
  dsimp only [Γ_tot, coniveauOnePrimitiveProjector, subspaceOrthoProjector]
  rw [gci_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
    gci_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [correspondenceAction_smul, correspondenceAction_smul]
  exact congrArg (_ • ·) (hΓ_act i)

/-- **CANONICAL PROJECTOR SPLITTING (`canonicalPrimitiveHodgeProjector_action_eq_add`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), the action of the
canonical primitive Hodge projector splits orthogonally as:
$$(\Pi_{\mathrm{Hdg}^m_{\mathrm{prim}}}(e))_*
  \;=\; (\Pi_{N^1}(e))_* \;+\; (\Pi_{\mathrm{Phantom}}(e))_*!$$ -/
theorem canonicalPrimitiveHodgeProjector_action_eq_add {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (canonicalPrimitiveHodgeProjector (m := m) e) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (coniveauOnePrimitiveProjector (m := m) e) +
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) := by
  apply LinearMap.ext; intro α
  rw [LinearMap.add_apply]
  have hsymm : ∀ u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m),
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) v u := by
    intro u v
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
    congr 1
    have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) u v
    have hev : Even (2 * m * (2 * m)) := ⟨m * (2 * m), by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
    rw [cohomCast_comp] at h1
    exact h1.symm
  -- Let `p_α := (Π_{Hdg^m_prim})_* α ∈ P^{2m}(X) ∩ Hdg^m(X)` and split `p_α = u + v`:
  have hp_mem : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (canonicalPrimitiveHodgeProjector (m := m) e) α ∈
      primitiveMiddleHodgeSubspace (m := m) e := by
    rw [canonicalPrimitiveHodgeProjector_action_eq_sum]
    let b0 := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b0 j).prop
  let p_α : primitiveMiddleHodgeSubspace (m := m) e := ⟨_, hp_mem⟩
  have hcompl := isCompl_coniveauOnePrimitiveHodge_phantom hm e
  have hmem_sup : p_α ∈ coniveauOnePrimitiveHodge (m := m) e ⊔
      primitivePhantomSubspace (m := m) e := by rw [hcompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem_sup with ⟨u, huN1, v, hvPh, huv⟩
  -- Residual `r := α - p_α` is orthogonal to ALL of `P^{2m}(X) ∩ Hdg^m(X)`:
  let r := α - p_α.val
  have hr_ortho : ∀ γ ∈ primitiveMiddleHodgeSubspace (m := m) e,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) r γ = 0 := by
    intro γ hγ
    dsimp only [r, p_α]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, canonicalPrimitiveHodgeProjector_action_eq_sum,
      map_sum, LinearMap.sum_apply]
    have hγ_eq := canonicalPrimitiveHodgeProjector_action_of_mem (m := m) e hγ
    conv_lhs => rw [← hγ_eq, canonicalPrimitiveHodgeProjector_action_eq_sum, map_sum]
    let b0 := (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hsymm γ (b0 j).val]
    ring
  have hα_eq : α = u.val + (v.val + r) := by
    have hp_val : p_α.val = u.val + v.val := (congrArg Subtype.val huv).symm
    dsimp only [r]; rw [hp_val]; abel
  have hN1_v : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (coniveauOnePrimitiveProjector (m := m) e) v.val = 0 := by
    refine subspaceOrthoProjector_action_of_ortho e (coniveauOnePrimitiveHodge (m := m) e) ?_
    intro w hwN1
    rw [hsymm]
    exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e v).mp hvPh w.val hwN1
  have hN1_r : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (coniveauOnePrimitiveProjector (m := m) e) r = 0 :=
    subspaceOrthoProjector_action_of_ortho e (coniveauOnePrimitiveHodge (m := m) e)
      fun w _ ↦ hr_ortho w.val w.prop
  have hPh_u : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) u.val = 0 :=
    subspaceOrthoProjector_action_of_ortho e (primitivePhantomSubspace (m := m) e)
      fun w hwPh ↦ (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e w).mp hwPh u.val huN1
  have hPh_r : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) r = 0 :=
    subspaceOrthoProjector_action_of_ortho e (primitivePhantomSubspace (m := m) e)
      fun w _ ↦ hr_ortho w.val w.prop
  have hN1_α : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (coniveauOnePrimitiveProjector (m := m) e) α = u.val := by
    conv_lhs => rw [hα_eq]
    rw [map_add, map_add, hN1_v, hN1_r, add_zero, add_zero]
    exact subspaceOrthoProjector_action_of_mem e (coniveauOnePrimitiveHodge (m := m) e) huN1
  have hPh_α : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) α = v.val := by
    conv_lhs => rw [hα_eq]
    rw [map_add, map_add, hPh_u, hPh_r, zero_add, add_zero]
    exact subspaceOrthoProjector_action_of_mem e (primitivePhantomSubspace (m := m) e) hvPh
  rw [hN1_α, hPh_α]
  exact (congrArg Subtype.val huv).symm

/-- **EXACT EQUIVALENCE WITH VANISHING OF THE PHANTOM PROJECTOR
(`hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), the following three
conditions are **EXACTLY EQUIVALENT**:
1. `HasRightConiveauOneHodgeProjector (m := m) e`,
2. `(Π_{Phantom}(e))_* = 0`,
3. `Subsingleton (primitivePhantomSubspace (m := m) e)`. -/
theorem hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    (HasRightConiveauOneHodgeProjector (m := m) e ↔
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0) ∧
    (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0 ↔
      Subsingleton (primitivePhantomSubspace (m := m) e)) := by
  have h23 :
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (primitivePhantomProjector (m := m) e) = 0 ↔
        Subsingleton (primitivePhantomSubspace (m := m) e) := by
    constructor
    · intro h0
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
      have h1 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) a.val = a.val :=
        subspaceOrthoProjector_action_of_mem (m := m) e (primitivePhantomSubspace (m := m) e) ha
      have h2 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) b.val = b.val :=
        subspaceOrthoProjector_action_of_mem (m := m) e (primitivePhantomSubspace (m := m) e) hb
      rw [h0, LinearMap.zero_apply] at h1 h2
      rw [← h1, ← h2]
    · intro hsub
      apply LinearMap.ext; intro α
      rw [LinearMap.zero_apply]
      refine subspaceOrthoProjector_action_of_ortho e (primitivePhantomSubspace (m := m) e) ?_
      intro u hu
      have hu0 : (⟨u, hu⟩ : primitivePhantomSubspace (m := m) e) = 0 := Subsingleton.elim _ _
      have huval : u.val = 0 := congrArg (fun x : primitivePhantomSubspace (m := m) e ↦ x.val.val)
        hu0
      rw [huval, map_zero]
  refine ⟨?_, h23⟩
  constructor
  · intro hProj
    rw [h23]
    have hNoPrim :=
      (hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecX e).mp hProj
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
    have ha0 : a.val = 0 := hNoPrim e a.val a.prop.1 a.prop.2 ha
    have hb0 : b.val = 0 := hNoPrim e b.val b.prop.1 b.prop.2 hb
    rw [ha0, hb0]
  · intro hPh0
    obtain ⟨Γ, hΓ_mem, hΓ_act⟩ := coniveauOnePrimitiveProjector_realizable (m := m) e
    refine ⟨Γ, hΓ_mem, ?_⟩
    rw [canonicalPrimitiveHodgeProjector_action_eq_add hm e, hPh0, add_zero, hΓ_act]

/-- **Strict Invisibility of `Π_{Phantom}` to Every Right-Supported Lower-Dim Correspondence**:
For EVERY `Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX` and EVERY `α, β ∈ H^{2m}(X, ℚ)`,
`⟨Γ_* α, (Π_{Phantom})_* β⟩_X = 0`. -/
theorem primitivePhantomProjector_ortho_all_rightLowerDimCorr {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))}
    (hΓ : Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX)
    (α β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        Γ α)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) β) = 0 := by
  dsimp only [primitivePhantomProjector]
  rw [subspaceOrthoProjector_action_eq_sum, map_sum]
  let hData := subspaceOrthoBasisData (m := m) e (primitivePhantomSubspace (m := m) e)
  let b := hData.choose_spec.choose
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, (mem_primitivePhantomSubspace_iff_ortho_all_rightLowerDimCorr e (b i).val).mp
    (b i).prop Γ hΓ α, smul_zero]

/-- **`Π_{Phantom}` Escapes the `H^{2m, 0}` Wall**:
On EVERY smooth projective `2m`-fold `X` (`m ≥ 1`), `(Π_{Phantom})_{*, ℂ}` vanishes identically on
`H^{2m, 0}(X)` — isolating the open obstruction strictly inside the `(m, m)` Hodge locus. -/
theorem primitivePhantomProjector_baseChange_kills_topHolomorphic {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)) :
    LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (primitivePhantomProjector (m := m) e)) x = 0 :=
  subspaceOrthoProjector_baseChange_kills_topHolomorphic hm e
    (primitivePhantomSubspace (m := m) e) hx

/-- **Direct Link to the `b_2 = 1` Global `ℚ`-Factorial Defect Frontier**:
On ANY irreducible smooth projective `2m`-fold `X` (`m ≥ 2`) with `b_2(X) = 1` (covering EVERY
smooth hypersurface `X_D ⊂ ℙ^{2m+1}`!), `Π_{Phantom}(e) = 0` holds **IF AND ONLY IF** every
nonzero primitive middle Hodge class `γ ∈ P^{2m}(X) ∩ Hdg^m(X)` is detected either by a
codimension-`≥ 2` smooth morphism (`m ≤ d_Y ≤ 2m - 2`) OR by a `(2m - 1)`-fold morphism with
**STRICTLY NONTRIVIAL `GlobalQFactorialDefectAt m f hi`**! -/
theorem phantomProjector_zero_iff_lower_or_defective_of_finrank_H2_eq_one {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0 ↔
      ∀ (e' : ProjectiveEmbedding toSpecX)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)),
        γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e' (le_rfl : 2 * m ≤ 2 * m) →
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) m).hodgeClasses →
        γ ≠ 0 →
        (∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
            (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            m ≤ d_Y ∧ d_Y ≤ 2 * m - 2 ∧
            smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0) ∨
        (∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecY)
            (_ : IsProjectiveOverSpecC toSpecY) (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
            Nontrivial (GlobalQFactorialDefectAt m f hi) ∧
            smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) f hi (2 * m) γ ≠ 0) := by
  rw [← (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).1,
    hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecX e,
    noEvenDimPrimitivePhantom_iff_lower_or_defective_of_finrank_H2_eq_one hm toSpecX hb2]

end CoreObstructionDecomposition

end HodgeConjecture.Research
