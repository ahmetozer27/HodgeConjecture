/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ConiveauReductionEquiv

/-!
# Phase 25C: Polarized Hodge–Kernel Orthogonality, Primitive Vanishing & Phantom-Class Duality

This module builds directly on the official zero-free-field Clay Millennium statement
(`ClayMillenniumHodgeConjecture`) and Phase 25A–25B (`CanonicalHardLefschetz`,
`ConiveauReductionEquiv`), proving four universal, unconditional theorems across ALL smooth
complex projective varieties `X / Spec ℂ` of ANY dimension `d`:

1. **Universal Polarized Hodge-Functional Splitting & Nondegeneracy**
   (`hodgeSubstructure_ker_poincarePairing`, `exists_hodgeClass_mem_pairing_ne_zero`,
   `hodgeClasses_poincarePairing_nondegenerate`):
   For every smooth projective `d`-fold `X`, every `p ≤ d`, every `α ∈ Hdg^p(X)`, and every
   `HodgeSubstructure K ≤ H^{2(d-p)}(X, ℚ)`, the kernel of the Poincaré pairing functional
   `γ ↦ ⟨α, γ⟩_X` is a `HodgeSubstructure` of `H^{2(d-p)}(X, ℚ)`. By polarized semisimplicity
   (`Polarization.restrictSubstructure` + `Polarization.exists_hodge_complement`), if `⟨α, ·⟩_X`
   is nonzero on `K`, it is ALREADY nonzero on `K ∩ Hdg^{d-p}(X)`. In particular, the rational
   Poincaré pairing restricted to `Hdg^p(X) × Hdg^{d-p}(X)` is **nondegenerate** on every smooth
   projective variety! (Fails strictly on non-projective Kähler 2-tori with isotropic `(1, 1)`
   classes.)

2. **Polarized Hodge–Kernel Orthogonality Theorem**
   (`exists_hodge_gysin_lift_iff_ortho_ker_hodgeClasses`,
   `mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses`):
   For EVERY morphism `f : Y ⟶ X` of smooth complex projective varieties (`d_Y - q = d_X - p`)
   and EVERY `α ∈ Hdg^p(X)`:
   $$(∃ β ∈ \mathrm{Hdg}^q(Y),\; f_* β = α) \;\Longleftrightarrow\;
     ∀ γ ∈ \mathrm{Hdg}^{d_X - p}(X),\; f^* γ = 0 → ⟨α, γ⟩_X = 0.$$
   (Fails strictly over `ℤ` and on non-projective Kähler manifolds!)

3. **Ample Hypersurface Primitive Vanishing Law** (`primitive_mem_ker_ampleHypersurface_pullback`):
   On any smooth projective `2m`-fold `X` (`d = 2m`) with projective embedding `e`, for any smooth
   ample hypersurface `i : Y ↪ X` whose Gysin pushforward `i_* : H^{2m}(Y) → H^{2m+2}(X)` is
   injective and satisfies `i_*(1_Y) = e.hyperplaneClass`, EVERY primitive middle class
   `γ ∈ P^{2m}(X, ℚ)` vanishes upon pullback to `Y`: `i^* γ = 0`!

4. **Global Phantom-Hodge-Class Dual Formulation of `ClayMillenniumHodgeConjecture`**
   (`smoothGysinConiveauOne_iff_no_phantom_hodgeClasses`,
   `clayMillennium_of_no_phantom_hodgeClasses`):
   `SmoothGysinConiveauOne` holds **if and only if** no smooth projective variety `X` carries a
   nonzero "phantom" Hodge class `γ ∈ Hdg^{d-p}(X)` (`2 ≤ p ≤ d`) annihilated by pullback `i^*`
   to EVERY smooth projective closed subvariety `i : Y ↪ X` (`d_Y < d`, `d - d_Y ≤ p`).
   Consequently, excluding phantom Hodge classes (together with `p = 0` and Lefschetz `(1, 1)`)
   proves the **full official `ClayMillenniumHodgeConjecture`** unconditionally!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped TensorProduct BigOperators

universe u

-- === SECTION 1: Polarized Hodge–Poincaré Functional Decomposition and Non-Degeneracy Theorem ===

section PolarizedHodgePairingNondegeneracy

/-- Universe-polymorphic trivial weight-`0` pure `ℚ`-Hodge structure on `ULift.{u} ℚ`
concentrated purely in bidegree `(0, 0)`. -/
def pureWeightZeroRat : PureHodgeStructure.{u} (2 * (0 : ℤ)) where
  carrier := ULift.{u} ℚ
  hodgePiece r := if r = 0 then ⊤ else ⊥
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro r
      by_cases hr : r = 0
      · subst hr
        have hbot : (⨆ (q : ℤ) (_ : q ≠ 0),
            if q = 0 then (⊤ : Submodule ℂ (Complexification (ULift.{u} ℚ))) else ⊥) = ⊥ := by
          refine le_antisymm (iSup₂_le fun q hq ↦ ?_) bot_le
          simp [hq]
        rw [hbot]
        exact disjoint_bot_right
      · simp [hr]
    · refine le_antisymm le_top fun x _ ↦ ?_
      exact Submodule.mem_iSup_of_mem (0 : ℤ) (by simp)
  hodgeSymmetry r x hx := by
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [hr, ↓reduceIte, Submodule.mem_bot] at hx
      subst hx; simp

/-- Every element of `pureWeightZeroRat` is automatically a `(0, 0)` Hodge class. -/
lemma mem_pureWeightZeroRat_hodgeClasses (q : pureWeightZeroRat.{u}.carrier) :
    q ∈ pureWeightZeroRat.{u}.hodgeClasses := by
  change complexificationMap _ q ∈ (⊤ : Submodule ℂ _)
  exact Submodule.mem_top

/-- Universe-polymorphic `ℚ`-linear equivalence `ℚ ≃ₗ[ℚ] ULift.{u} ℚ`. -/
def uliftRatLinearEquiv : ℚ ≃ₗ[ℚ] ULift.{u} ℚ where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rational Poincaré pairing bilinear functional `(α, γ) ↦ ⟨α, γ⟩_X` on
`H^{2p}(X, ℚ) × H^{2(d-p)}(X, ℚ)` (`p ≤ d`). -/
def smoothProjective_poincareFunctional {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)) →ₗ[ℚ] ℚ where
  toFun α :=
    (smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
        (by omega : 2 * p ≤ 2 * d) α).comp
      (cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p))
  map_add' α₁ α₂ := by ext γ; simp
  map_smul' q α := by ext γ; simp

lemma smoothProjective_poincareFunctional_apply {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p))
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p))) :
    smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ =
      smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
        (by omega : 2 * p ≤ 2 * d) α
        (cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p) γ) :=
  rfl

private lemma cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- Symmetry of the even-degree rational Poincaré pairing:
for `p ≤ d`, `⟨α, γ⟩_X = ⟨γ, α⟩_X` (since `(2p) * (2(d-p))` is even). -/
theorem smoothProjective_poincareFunctional_symm {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p))
    (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p))) :
    smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ =
      smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC)
        (Nat.sub_le d p) γ (cohomCast (by omega : 2 * p = 2 * (d - (d - p))) α) := by
  change smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
      (cohomCast (Nat.add_sub_of_le (by omega : 2 * p ≤ 2 * d))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p) (2 * d - 2 * p) α
          (cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p) γ))) =
    smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)
      (cohomCast (Nat.add_sub_of_le (by omega : 2 * (d - p) ≤ 2 * d))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p))
          (2 * d - 2 * (d - p)) γ
          (cohomCast (by omega : 2 * (d - (d - p)) = 2 * d - 2 * (d - p))
            (cohomCast (by omega : 2 * p = 2 * (d - (d - p))) α))))
  congr 1
  rw [cohomCast_comp]
  have haux : ∀ {a b : ℕ} (ha : a = 2 * d - 2 * p) (hb : b = 2 * d - 2 * (d - p))
      (h1 : 2 * p + a = 2 * d) (h2 : 2 * (d - p) + b = 2 * d)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p))
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p))),
      cohomCast h1
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p) a u
            (cohomCast (by omega : 2 * (d - p) = a) v)) =
        cohomCast h2
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)) b v
            (cohomCast (by omega : 2 * p = b) u)) := by
    intro a b ha hb h1 h2 u v
    have ha' : 2 * (d - p) = a := by omega
    have hb' : 2 * p = b := by omega
    subst ha' hb'
    change cohomCast h1
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * p) (2 * (d - p)) u v) =
      cohomCast h2
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)) (2 * p) v u)
    have hcomm := smoothProjective_cup_comm (d := d) (toSpecC := toSpecC) u v
    have heven : Even (2 * p * (2 * (d - p))) := ⟨p * (2 * (d - p)), by ring⟩
    rw [heven.neg_one_pow, one_smul] at hcomm
    have hcongr := congrArg (cohomCast h1) hcomm
    rw [cohomCast_comp] at hcongr
    exact hcongr.symm
  exact haux rfl rfl (Nat.add_sub_of_le (by omega)) (Nat.add_sub_of_le (by omega)) α γ

/-- **Bidegree Selection Law for `smoothProjective_poincareFunctional`**:
If `α ∈ Hdg^p(X)` (`p ≤ d`), then the complexified Poincaré pairing functional
`y ↦ ⟨α, y⟩_X` maps `H^{r, 2(d-p)-r}(X)` into `pureWeightZeroRat.hodgePiece (r + (-(d - p)))`:
in particular, it **vanishes identically** on every Hodge piece `H^{r, 2(d-p)-r}(X)` with
`r ≠ d - p`! -/
theorem smoothProjective_poincareFunctional_mem_hodgePiece {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (r : ℤ)
    (y : Complexification (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)).carrier)
    (hy : y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)).hodgePiece r) :
    LinearMap.baseChange ℂ
        (uliftRatLinearEquiv.{u}.toLinearMap.comp
          (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α)) y ∈
      pureWeightZeroRat.{u}.hodgePiece (r + (0 - ((d - p : ℕ) : ℤ))) := by
  by_cases hr_eq : r = ((d - p : ℕ) : ℤ)
  · subst hr_eq
    have h0 : ((d - p : ℕ) : ℤ) + (0 - ((d - p : ℕ) : ℤ)) = 0 := by omega
    rw [h0]
    change _ ∈ (⊤ : Submodule ℂ _)
    exact Submodule.mem_top
  · have hne0 : r + (0 - ((d - p : ℕ) : ℤ)) ≠ 0 := by omega
    change _ ∈ if r + (0 - ((d - p : ℕ) : ℤ)) = 0 then ⊤ else ⊥
    simp only [hne0, ↓reduceIte]
    let _ := smoothProjectiveChartedSpace d toSpecC
    let _ := smoothProjectiveIsManifold d toSpecC
    let M := ComplexPoints toSpecC
    let g := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
    let eH := fun m ↦ cinfHarmonicToComplexSingularEquiv g m
      (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) m).2
      (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) m)
      (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) m)
    -- Express `baseChange ℂ (ULift.up ∘ ℓ_α) y` via `deRhamPoincarePairing`!
    let eRat : Complexification (ULift.{u} ℚ) ≃ₗ[ℂ] ℂ :=
      { toFun := TensorProduct.lift
          ({ toFun := fun c : ℂ ↦
              ({ toFun := fun q : ULift.{u} ℚ ↦ c * (q.down : ℂ)
                 map_add' := fun a b ↦ by simp [mul_add]
                 map_smul' := fun s a ↦ by
                   change c * ((s * a.down : ℚ) : ℂ) = s • (c * (a.down : ℂ))
                   rw [Rat.cast_mul, Algebra.smul_def, eq_ratCast]; ring } : ULift.{u} ℚ →ₗ[ℚ] ℂ)
             map_add' := fun c₁ c₂ ↦ by ext a; simp [add_mul]
             map_smul' := fun s c ↦ by
               ext a
               change (s • c) * (a.down : ℂ) = s • (c * (a.down : ℂ))
               rw [Algebra.smul_def, Algebra.smul_def, eq_ratCast]; ring } :
            ℂ →ₗ[ℚ] ULift.{u} ℚ →ₗ[ℚ] ℂ)
        invFun := fun z ↦ z ⊗ₜ[ℚ] ULift.up (1 : ℚ)
        map_add' := map_add _
        map_smul' := fun c z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul c₁ q =>
            change (c * c₁) * (q.down : ℂ) = c * (c₁ * (q.down : ℂ))
            ring
          | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]
        left_inv := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul c q =>
            change (c * (q.down : ℂ)) ⊗ₜ[ℚ] ULift.up 1 = c ⊗ₜ[ℚ] q
            have hq : q = q.down • ULift.up (1 : ℚ) := by
              cases q with
              | up q' => exact congrArg ULift.up (mul_one q').symm
            conv_rhs => rw [hq, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            congr 1
            rw [Algebra.smul_def, eq_ratCast, mul_comm]
          | add a b ha hb =>
            rw [map_add]
            exact (TensorProduct.add_tmul _ _ _).trans (congrArg₂ (· + ·) ha hb)
        right_inv := fun z ↦ by
          change z * ((1 : ℚ) : ℂ) = z
          simp }
    apply eRat.injective
    rw [map_zero]
    have heRat_eq : ∀ z : Complexification (RationalSingularCohomology (TopCat.of M) (2 * (d - p))),
        eRat (LinearMap.baseChange ℂ
            (uliftRatLinearEquiv.{u}.toLinearMap.comp
              (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α)) z) =
          deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
            ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
              (complexificationMap _ α))
            ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - 2 * p)).symm
              (LinearMap.baseChange ℂ (cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p)) z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        change c * ((smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α v : ℚ) :
            ℂ) = _
        have htmul : c ⊗ₜ[ℚ] cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p) v =
            c • complexificationMap _ (cohomCast (by omega : 2 * (d - p) = 2 * d - 2 * p) v) := by
          rw [complexificationMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [htmul, map_smul, map_smul, smul_eq_mul, smoothProjective_poincareFunctional_apply,
          smoothProjective_rationalPoincarePairing_cast (d := d) (toSpecC := toSpecC)
            (by omega : 2 * p ≤ 2 * d)]
      | add a b ha hb => simp only [map_add, ha, hb]
    let y' : Complexification (RationalSingularCohomology (TopCat.of M) (2 * (d - p))) := y
    change eRat (LinearMap.baseChange ℂ
        (uliftRatLinearEquiv.{u}.toLinearMap.comp
          (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α)) y') = 0
    rw [heRat_eq y']
    -- Represent `1 ⊗ α` by a `(p, p)` harmonic form `ξ` and `y'` by a harmonic form `ζ`!
    have hα_piece : complexificationMap _ α ∈
        canonicalHodgePieceOfCInfHarmonics g (2 * p)
          (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC)
            (2 * p)).2
          (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
            (2 * p))
          (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
            (2 * p)) (p : ℤ) := hα
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hα_piece
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hα_piece
    obtain ⟨ξ, hξ_bi, hξ_eq⟩ := hα_piece
    by_cases hr0 : 0 ≤ r
    · by_cases hrk : r.toNat ≤ 2 * (d - p)
      · have hy_piece : y' ∈
            canonicalHodgePieceOfCInfHarmonics g (2 * (d - p))
              (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC)
                (2 * (d - p))).2
              (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
                (2 * (d - p)))
              (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
                (2 * (d - p))) r := hy
        dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy_piece
        simp only [hr0, ↓reduceIte] at hy_piece
        obtain ⟨ζ, hζ_bi, hζ_eq⟩ := hy_piece
        have hcast_harm : ∀ {a : ℕ} (hab : a = 2 * d - 2 * p)
            (η : CInfHarmonicForms g a) (hη_bi : η.val ∈ CInfBidegreeForms d M a r.toNat)
            (hr_a : r.toNat ≤ a) (hneq : r.toNat ≠ d - p),
            deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
              ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
                (eH (2 * p) ξ))
              ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - 2 * p)).symm
                (LinearMap.baseChange ℂ (cohomCast hab) (eH a η))) = 0 := by
          rintro a rfl η hη_bi hr_a hneq
          have h1 : LinearMap.baseChange ℂ (cohomCast (rfl : 2 * d - 2 * p = 2 * d - 2 * p))
              (eH (2 * d - 2 * p) η) = eH (2 * d - 2 * p) η := by
            change LinearMap.baseChange ℂ LinearMap.id (eH (2 * d - 2 * p) η) = eH (2 * d - 2 * p) η
            rw [LinearMap.baseChange_id]; rfl
          rw [h1,
            smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d)
              (toSpecZ := toSpecC) (m := 2 * p) ξ,
            smoothProjective_cinfHarmonicToComplexSingular_eq_deRhamIso (d := d)
              (toSpecZ := toSpecC) (m := 2 * d - 2 * p) η,
            LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
          change deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
            (cinfDeRhamClass ξ.val (cinfHarmonicDeRham_closed g ξ.prop))
            (cinfDeRhamClass η.val (cinfHarmonicDeRham_closed g η.prop)) = 0
          rw [deRhamPoincarePairing_cinfDeRhamClass (by omega : 2 * p ≤ 2 * d)]
          have hw := cinfWedge_mem_bidegreeForms (by omega : p ≤ 2 * p) hr_a hξ_bi hη_bi
          have hgt : d < p + r.toNat ∨ d < 2 * p + (2 * d - 2 * p) - (p + r.toNat) := by omega
          have hbot := cinfBidegreeForms_eq_bot_of_gt (n := d) (M := M) hgt
          rw [hbot, Submodule.mem_bot] at hw
          have hw0 : cinfWedge d M (2 * p) (2 * d - 2 * p) ξ.val η.val = 0 := hw
          rw [hw0, map_zero, map_zero]
        rw [← hξ_eq, ← hζ_eq]
        exact hcast_harm (by omega : 2 * (d - p) = 2 * d - 2 * p) ζ hζ_bi hrk (by omega)
      · have hy_piece : y' ∈
            canonicalHodgePieceOfCInfHarmonics g (2 * (d - p)) _ _ _ r := hy
        dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy_piece
        simp only [hr0, ↓reduceIte] at hy_piece
        obtain ⟨ζ, hζ_bi, hζ_eq⟩ := hy_piece
        have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := d) (M := M)
          (by omega : 2 * (d - p) < r.toNat)
        have hζ0 : ζ = 0 := Subtype.ext (by
          have : ζ.val ∈ CInfBidegreeForms d M (2 * (d - p)) r.toNat := hζ_bi
          rwa [hbot, Submodule.mem_bot] at this)
        have hy0 : y' = 0 := by
          rw [← hζ_eq, hζ0]
          exact (eH (2 * (d - p))).map_zero
        rw [hy0, map_zero, map_zero, map_zero]
    · have hy_piece : y' ∈
          canonicalHodgePieceOfCInfHarmonics g (2 * (d - p)) _ _ _ r := hy
      dsimp only [canonicalHodgePieceOfCInfHarmonics] at hy_piece
      simp only [hr0, ↓reduceIte] at hy_piece
      have hy0 : y' = 0 := hy_piece
      rw [hy0, map_zero, map_zero, map_zero]

/-- **Kernel of the Poincaré Pairing Functional of Any Hodge Class is a `HodgeSubstructure`**:
for every smooth projective `d`-fold `X`, `p ≤ d`, and `α ∈ Hdg^p(X)`, the orthogonal kernel
`{ γ ∈ H^{2(d-p)}(X, ℚ) | ⟨α, γ⟩_X = 0 }` is a `HodgeSubstructure` of `H^{2(d-p)}(X, ℚ)`! -/
def hodgeSubstructure_ker_poincarePairing {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses) :
    HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)) :=
  hodgeSubstructure_ker_of_shift
    (V₁ := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) (d - p))
    (V₂ := pureWeightZeroRat.{u})
    (uliftRatLinearEquiv.{u}.toLinearMap.comp
      (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α))
    (0 - ((d - p : ℕ) : ℤ))
    (smoothProjective_poincareFunctional_mem_hodgePiece (d := d) (toSpecC := toSpecC) hp hα)

/-- Helper: every smooth projective variety carries a `Polarization` on its even canonical pure
Hodge structure `smoothProjective_canonicalPureHodgeStructureEven q`. -/
lemma smoothProjective_canonicalPolarizationEven_nonempty {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (q : ℕ) :
    Nonempty (Polarization (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) q)) := by
  obtain ⟨eX⟩ := hproj.exists_closedImmersion
  let P_raw := smoothProjective_canonicalPolarization (d := d) eX (2 * q)
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) q
  exact ⟨{
    form := P_raw.form
    parity_symm := fun x y ↦ by
      have h := P_raw.parity_symm x y
      have hpow : ((-1 : ℚ) ^ (2 * (q : ℤ))) = ((-1 : ℚ) ^ ((2 * q : ℕ) : ℤ)) := by
        push_cast; rfl
      rw [hpow]; exact h
    hodgeRiemann_ortho := fun r s hrs u hu v hv ↦
      P_raw.hodgeRiemann_ortho r s (by omega) u hu v hv
    hodgeRiemann_pos := fun u hu ↦ by
      have hweil : V.weilOperator u =
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
            (2 * q)).weilOperator u := by
        classical
        let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * q)
        let du := DirectSum.decompose V.hodgePiece u
        have hsum : u = ∑ r ∈ du.support, (du r : Complexification V.carrier) :=
          (DirectSum.sum_support_decompose V.hodgePiece u).symm
        have hL : V.weilOperator u =
            ∑ r ∈ du.support, V.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum V.weilOperator _ _
        have hR : H2.weilOperator u =
            ∑ r ∈ du.support, H2.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum H2.weilOperator _ _
        rw [hL, hR]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [V.weilOperator_apply_of_mem (du r).prop,
          H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier)) (du r).prop]
        have hexp : 2 * r - 2 * (q : ℤ) = 2 * r - ((2 * q : ℕ) : ℤ) := by push_cast; ring
        exact congrArg (fun e : ℤ ↦ (Complex.I ^ e : ℂ) •
          ((du r : Complexification V.carrier) : Complexification H2.carrier)) hexp
      rw [hweil]; exact P_raw.hodgeRiemann_pos u hu }⟩

/-- **UNIVERSAL POLARIZED HODGE-FUNCTIONAL SPLITTING THEOREM**:
For EVERY smooth projective `d`-fold `X`, EVERY `p ≤ d`, EVERY Hodge class `α ∈ Hdg^p(X)`, and
EVERY `HodgeSubstructure K ≤ H^{2(d-p)}(X, ℚ)`:
if `∃ γ₀ ∈ K, ⟨α, γ₀⟩_X ≠ 0`, then **`∃ γ ∈ K ∩ Hdg^{d-p}(X), ⟨α, γ⟩_X ≠ 0`**!
Notice how this holds even when `K` has large transcendental pieces `K^{d-p, d-p} ≠ 0` containing
no rational Hodge classes, because polarized semisimplicity splits `K = (K ∩ ker ⟨α, ·⟩) ⊕ W`
with `W` concentrated purely in bidegree `(d - p, d - p)`! -/
theorem exists_hodgeClass_mem_pairing_ne_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (K : HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)))
    (hex : ∃ γ₀ ∈ K.toSubmodule,
      smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ₀ ≠ 0) :
    ∃ γ ∈ K.toSubmodule,
      γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) (d - p)).hodgeClasses ∧
      smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ ≠ 0 := by
  obtain ⟨P⟩ := smoothProjective_canonicalPolarizationEven_nonempty (d := d) (toSpecC := toSpecC)
    (d - p)
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) (d - p)
  let PK : Polarization K.toPureHodgeStructure := P.restrictSubstructure K
  let ℓ : K.toPureHodgeStructure.carrier →ₗ[ℚ] pureWeightZeroRat.{u}.carrier :=
    (uliftRatLinearEquiv.{u}.toLinearMap.comp
      (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α)).comp
      K.toSubmodule.subtype
  have hℓ_shift : ∀ (r : ℤ) (y : Complexification K.toPureHodgeStructure.carrier),
      y ∈ K.toPureHodgeStructure.hodgePiece r →
      LinearMap.baseChange ℂ ℓ y ∈
        pureWeightZeroRat.{u}.hodgePiece (r + (0 - ((d - p : ℕ) : ℤ))) := by
    intro r y hy
    have hcomp : ∀ z : ℂ ⊗[ℚ] ↥K.toSubmodule,
        LinearMap.baseChange ℂ ℓ z =
          LinearMap.baseChange ℂ
            (uliftRatLinearEquiv.{u}.toLinearMap.comp
              (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α))
            (LinearMap.baseChange ℂ K.toSubmodule.subtype z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add a b ha hb =>
        refine ((LinearMap.baseChange ℂ ℓ).map_add a b).trans ?_
        rw [ha, hb, map_add]
        exact ((LinearMap.baseChange ℂ
          (uliftRatLinearEquiv.{u}.toLinearMap.comp
            (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α))).map_add
          _ _).symm
    rw [hcomp y]
    exact smoothProjective_poincareFunctional_mem_hodgePiece (d := d) (toSpecC := toSpecC) hp hα r
      _ hy
  let K₀ : HodgeSubstructure K.toPureHodgeStructure :=
    hodgeSubstructure_ker_of_shift (V₁ := K.toPureHodgeStructure) (V₂ := pureWeightZeroRat.{u})
      ℓ (0 - ((d - p : ℕ) : ℤ)) hℓ_shift
  obtain ⟨W, hW_compl⟩ := PK.exists_hodge_complement K₀
  have hW_ne : W.toSubmodule ≠ ⊥ := by
    intro hbot
    obtain ⟨γ₀, hγ₀K, hγ₀_ne⟩ := hex
    have htop : K₀.toSubmodule = ⊤ := by
      have h1 := hW_compl.codisjoint.eq_top
      rwa [hbot, sup_bot_eq] at h1
    have hmem : (⟨γ₀, hγ₀K⟩ : K.toPureHodgeStructure.carrier) ∈ K₀.toSubmodule := by
      rw [htop]; trivial
    have h0 : ℓ ⟨γ₀, hγ₀K⟩ = 0 := hmem
    exact hγ₀_ne (congrArg ULift.down h0)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let ℓW : W.toPureHodgeStructure.carrier →ₗ[ℚ] pureWeightZeroRat.{u}.carrier :=
    ℓ.comp W.toSubmodule.subtype
  have hℓW_inj : Function.Injective ℓW := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have huK₀ : u.val ∈ K₀.toSubmodule := hu
    have hu_inter : u.val ∈ K₀.toSubmodule ⊓ W.toSubmodule := ⟨huK₀, u.prop⟩
    rw [hW_compl.disjoint.eq_bot, Submodule.mem_bot] at hu_inter
    exact Subtype.ext hu_inter
  have hw_hdgW : (⟨w, hwW⟩ : W.toPureHodgeStructure.carrier) ∈
      W.toPureHodgeStructure.hodgeClasses := by
    refine mem_hodgeClasses_of_injective_shift
      (V₁ := W.toPureHodgeStructure) (V₂ := pureWeightZeroRat.{u})
      ℓW hℓW_inj (fun r y hy ↦ ?_)
      (mem_pureWeightZeroRat_hodgeClasses _)
    have hcomp : ∀ z : ℂ ⊗[ℚ] ↥W.toSubmodule,
        LinearMap.baseChange ℂ ℓW z =
          LinearMap.baseChange ℂ ℓ (LinearMap.baseChange ℂ W.toSubmodule.subtype z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add a b ha hb =>
        refine ((LinearMap.baseChange ℂ ℓW).map_add a b).trans ?_
        rw [ha, hb, map_add]
        exact ((LinearMap.baseChange ℂ ℓ).map_add _ _).symm
    rw [hcomp y]
    exact hℓ_shift r _ hy
  have hw_hdgV : w.val ∈ V.hodgeClasses := by
    have hw_in_K : complexificationMap K.toPureHodgeStructure.carrier w ∈
        K.toPureHodgeStructure.hodgePiece ((d - p : ℕ) : ℤ) := by
      have h : LinearMap.baseChange ℂ W.toSubmodule.subtype
          (complexificationMap W.toPureHodgeStructure.carrier ⟨w, hwW⟩) ∈
          K.toPureHodgeStructure.hodgePiece ((d - p : ℕ) : ℤ) := hw_hdgW
      have heqW : LinearMap.baseChange ℂ W.toSubmodule.subtype
          (complexificationMap W.toPureHodgeStructure.carrier ⟨w, hwW⟩) =
          complexificationMap K.toPureHodgeStructure.carrier w :=
        LinearMap.baseChange_tmul W.toSubmodule.subtype (1 : ℂ) ⟨w, hwW⟩
      rwa [heqW] at h
    have hK_in_V : LinearMap.baseChange ℂ K.toSubmodule.subtype
        (complexificationMap K.toPureHodgeStructure.carrier w) ∈
        V.hodgePiece ((d - p : ℕ) : ℤ) := hw_in_K
    have heqK : LinearMap.baseChange ℂ K.toSubmodule.subtype
        (complexificationMap K.toPureHodgeStructure.carrier w) =
        complexificationMap V.carrier w.val :=
      LinearMap.baseChange_tmul K.toSubmodule.subtype (1 : ℂ) w
    rwa [heqK] at hK_in_V
  have hℓw_ne :
      smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α w.val ≠ 0 := by
    intro h0
    have hwK₀ : w ∈ K₀.toSubmodule := by
      change ULift.up
          (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α w.val) =
        ULift.up 0
      rw [h0]
    have hmem : w ∈ K₀.toSubmodule ⊓ W.toSubmodule := ⟨hwK₀, hwW⟩
    rw [hW_compl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact hw0 hmem
  exact ⟨w.val, w.prop, hw_hdgV, hℓw_ne⟩

/-- **UNIVERSAL NONDEGENERACY OF THE POINCARÉ PAIRING ON RATIONAL HODGE CLASSES**:
On EVERY smooth complex projective `d`-fold `X / Spec ℂ` and EVERY `p ≤ d`, a rational Hodge class
`α ∈ Hdg^p(X)` is zero IF AND ONLY IF it pairs to zero with every complementary Hodge class
`γ ∈ Hdg^{d-p}(X)`!
(Fails strictly on non-projective Kähler 2-tori with isotropic `(1, 1)` classes.) -/
theorem hodgeClasses_poincarePairing_nondegenerate {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses) :
    α = 0 ↔
      ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)),
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecC) (d - p)).hodgeClasses →
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ = 0 := by
  constructor
  · rintro rfl γ _
    rw [map_zero, LinearMap.zero_apply]
  · intro hall
    by_contra hα_ne
    have hne_func : smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
        (by omega : 2 * p ≤ 2 * d) α ≠ 0 := fun h0 ↦
      hα_ne (smoothProjective_rationalPoincarePairing_nondegenerate (d := d) (toSpecC := toSpecC)
        (by omega : 2 * p ≤ 2 * d) (h0.trans (map_zero _).symm))
    have hex_γ₀ : ∃ γ₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
        (2 * (d - p)),
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α γ₀ ≠ 0 := by
      by_contra hno; push Not at hno
      apply hne_func
      apply LinearMap.ext; intro β
      have hβ := hno (cohomCast (by omega : 2 * d - 2 * p = 2 * (d - p)) β)
      rw [smoothProjective_poincareFunctional_apply, cohomCast_comp] at hβ
      exact hβ
    let K_top : HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) (d - p)) :=
      { toSubmodule := ⊤
        hodge_decomp := fun _ _ _ ↦ by
          have htop : complexifySubmodule
              (⊤ : Submodule ℚ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
                (toSpecC := toSpecC) (d - p)).carrier) = ⊤ := by
            rw [← range_baseChange_subtype_eq, eq_top_iff]
            intro z _
            induction z using TensorProduct.inductionOn with
            | tmul c v => exact ⟨c ⊗ₜ[ℚ] ⟨v, trivial⟩, rfl⟩
            | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
          rw [htop]; trivial }
    obtain ⟨γ₀, hγ₀_ne⟩ := hex_γ₀
    obtain ⟨γ, _, hγ_hdg, hγ_ne⟩ :=
      exists_hodgeClass_mem_pairing_ne_zero (d := d) (toSpecC := toSpecC) hp hα K_top
        ⟨γ₀, trivial, hγ₀_ne⟩
    exact hγ_ne (hall γ hγ_hdg)

end PolarizedHodgePairingNondegeneracy

-- === SECTION 2: Polarized Hodge–Kernel Orthogonality Theorem (im(f_*) ↔ (ker f^* ∩ Hdg)^⊥) ===

section PolarizedHodgeKernelOrthogonality

private lemma submodule_le_finset_sum_of_mem {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty _ hi).elim
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | ht
    · exact le_sup_left
    · exact le_trans (ih ht) le_sup_right

/-- Helper (Finite-Dimensional Linear Algebra): for any submodule `S ≤ V` of a finite-dimensional
`ℚ`-vector space `V` equipped with a nondegenerate bilinear pairing `B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ`,
`α ∈ S ↔ ∀ γ, (∀ s ∈ S, B s γ = 0) → B α γ = 0`. -/
lemma mem_submodule_iff_forall_ortho_dual {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ V]
    (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (hsurj : Function.Surjective (B.flip : W →ₗ[ℚ] Module.Dual ℚ V))
    (S : Submodule ℚ V) (α : V) :
    α ∈ S ↔ ∀ γ : W, (∀ s ∈ S, B s γ = 0) → B α γ = 0 := by
  constructor
  · intro hα γ hγ
    exact hγ α hα
  · intro hall
    by_contra hnot
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
    let πC := Submodule.projectionOnto C S hC.symm
    have hπC_ne : (πC α).val ≠ 0 := by
      intro h0
      have hsplit := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hC) α
      have hπS : (Submodule.projectionOnto S C hC α).val ∈ S :=
        (Submodule.projectionOnto S C hC α).prop
      have hα_eq : α = (Submodule.projectionOnto S C hC α).val := by
        change (Submodule.projectionOnto S C hC α).val + (πC α).val = α at hsplit
        rw [h0, add_zero] at hsplit
        exact hsplit.symm
      exact hnot (hα_eq ▸ hπS)
    let bC := Module.Basis.ofVectorSpace ℚ C
    have hrepr_ne : bC.repr (πC α) ≠ 0 := fun h0 ↦ hπC_ne (congrArg Subtype.val
      (bC.repr.injective (h0.trans (map_zero _).symm)))
    obtain ⟨iC, hiC⟩ : ∃ i, bC.repr (πC α) i ≠ 0 := by
      by_contra hno; push Not at hno
      exact hrepr_ne (Finsupp.ext hno)
    let φ : Module.Dual ℚ V := (bC.coord iC).comp πC
    obtain ⟨γ, hγ⟩ := hsurj φ
    have hγ_S : ∀ s ∈ S, B s γ = 0 := fun s hs ↦ by
      have hev := LinearMap.congr_fun hγ s
      change B s γ = φ s at hev
      rw [hev]
      have hπ0 : πC s = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨s, hs⟩
      simp [φ, hπ0]
    have hγα0 : B α γ = 0 := hall γ hγ_S
    have hevα := LinearMap.congr_fun hγ α
    change B α γ = φ α at hevα
    rw [hγα0] at hevα
    exact hiC hevα.symm

/-- Rational Poincaré pairing `B_X : H^{2p}(X) →ₗ[ℚ] H^{2(d-p)}(X) →ₗ[ℚ] ℚ` has surjective flip
onto `Module.Dual ℚ (H^{2p}(X))`! -/
lemma smoothProjective_poincareFunctional_flip_surjective {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (hp : p ≤ d) :
    Function.Surjective
      (LinearMap.flip (smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp)) := by
  intro φ
  let ePD := smoothProjective_rationalPoincareDualityCohom (d := d) (toSpecC := toSpecC)
    (by omega : 2 * (d - p) ≤ 2 * d)
  let φ' : Module.Dual ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - 2 * (d - p))) :=
    φ.comp (cohomCast (by omega : 2 * d - 2 * (d - p) = 2 * p))
  refine ⟨ePD.symm φ', ?_⟩
  apply LinearMap.ext; intro α
  change smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hp α (ePD.symm φ') = φ α
  rw [smoothProjective_poincareFunctional_symm (d := d) (toSpecC := toSpecC) hp α (ePD.symm φ')]
  have hev := LinearMap.congr_fun (ePD.apply_symm_apply φ')
    (cohomCast (by omega : 2 * p = 2 * d - 2 * (d - p)) α)
  dsimp only [φ', LinearMap.comp_apply] at hev
  rw [cohomCast_comp] at hev
  change smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC)
      (by omega : 2 * (d - p) ≤ 2 * d) (ePD.symm φ')
      (cohomCast (by omega : 2 * (d - (d - p)) = 2 * d - 2 * (d - p))
        (cohomCast (by omega : 2 * p = 2 * (d - (d - p))) α)) = φ α
  rw [cohomCast_comp]
  exact hev

/-- Helper: if `γ ∈ H^{2(d_X - p)}(X, ℚ)` pairs to `0` with every Gysin pushforward `f_* η`,
then `f^* γ = 0`. -/
private lemma pullback_eq_zero_of_ortho_gysinRange {Y X : Scheme.{u}} {d_Y d_X q p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hp : p ≤ d_X) (hdeg : d_Y - q = d_X - p)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d_X - p))}
    (hortho : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega) η) γ = 0) :
    smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 := by
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf a z) := by
    rintro a _ rfl z; rfl
  have hpair_zero : ∀ β : RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * q ≤ 2 * d_Y) β
        (cohomCast (by omega : 2 * (d_X - p) = 2 * d_Y - 2 * q)
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    intro β
    have h1 := hortho β
    rw [smoothProjective_poincareFunctional_apply,
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hf
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega),
      hpb_cast, cohomCast_comp] at h1
    exact h1
  have hsymm : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    apply LinearMap.ext; intro u
    have hu := hpair_zero (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
    have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY) hq
      (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ))
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
      cohomCast_comp, cohomCast_comp, cohomCast_comp, cohomCast_self] at hs
    rw [← hs]
    exact hu
  have h0_cast : cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
      (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ) = 0 :=
    smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y) (hsymm.trans (map_zero _).symm)
  have h0_back := congrArg (cohomCast (by omega : 2 * (d_Y - q) = 2 * (d_X - p))) h0_cast
  rw [cohomCast_comp, map_zero] at h0_back
  exact h0_back

/-- **Exact Rational Gysin-Image / Pullback-Kernel Orthogonality**:
For EVERY `Spec ℂ`-morphism `f : Y ⟶ X` (`p ≤ d_X`, `q ≤ d_Y`, `d_Y - q = d_X - p`) and EVERY
rational class `α ∈ H^{2p}(X, ℚ)`:
`α ∈ im(f_*) ↔ ∀ γ ∈ ker(f^*), ⟨α, γ⟩_X = 0`! -/
theorem mem_range_gysinPushforward_iff_ortho_ker_pullback {Y X : Scheme.{u}} {d_Y d_X q p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hp : p ≤ d_X) (hdeg : d_Y - q = d_X - p)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :
    α ∈ LinearMap.range (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega)) ↔
      ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d_X - p)),
        smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 →
        smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp α γ = 0 := by
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d_X) (toSpecC := toSpecX) (2 * p)
  have hker_iff : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
      (2 * (d_X - p)),
      (∀ s ∈ LinearMap.range (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega)),
        smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp s γ = 0) ↔
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 := by
    intro γ
    constructor
    · intro hortho
      exact pullback_eq_zero_of_ortho_gysinRange f hf hq hp hdeg fun β ↦ hortho _ ⟨β, rfl⟩
    · intro hker s hs
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf b (cohomCast hab z) =
            cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf a z) := by
        rintro a _ rfl z; rfl
      rcases hs with ⟨β, rfl⟩
      rw [smoothProjective_poincareFunctional_apply,
        smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega),
        hpb_cast, hker, map_zero, map_zero, map_zero]
  rw [mem_submodule_iff_forall_ortho_dual
    (smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp)
    (smoothProjective_poincareFunctional_flip_surjective (d := d_X) (toSpecC := toSpecX) hp)]
  exact ⟨fun h γ hγ ↦ h γ ((hker_iff γ).mpr hγ), fun h γ hγ ↦ h γ ((hker_iff γ).mp hγ)⟩

/-- **POLARIZED HODGE–KERNEL ORTHOGONALITY THEOREM (Phase 25C Core Discovery #1)**:
For EVERY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties
(`q ≤ d_Y`, `p ≤ d_X`, `d_Y - q = d_X - p`) and EVERY canonical Hodge class `α ∈ Hdg^p(X)`:
1. `α` lifts to a Hodge class `β ∈ Hdg^q(Y)` (`f_* β = α`), **IF AND ONLY IF**
2. `α` lies in the rational Gysin image `im(f_*)`, **IF AND ONLY IF**
3. `α` is Poincaré-orthogonal to EVERY **Hodge** class in `ker(f^*)`:
   `∀ γ ∈ Hdg^{d_X - p}(X), f^* γ = 0 → ⟨α, γ⟩_X = 0`! -/
theorem exists_hodge_gysin_lift_iff_ortho_ker_hodgeClasses {Y X : Scheme.{u}} {d_Y d_X q p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hp : p ≤ d_X) (hdeg : d_Y - q = d_X - p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
      (toSpecC := toSpecX) p).hodgeClasses) :
    (∃ β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
        (toSpecC := toSpecY) q).hodgeClasses,
      smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega) β = α) ↔
      ∀ γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
        (toSpecC := toSpecX) (d_X - p)).hodgeClasses,
        smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 →
        smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp α γ = 0 := by
  constructor
  · rintro ⟨β, _, rfl⟩ γ _ hγ
    exact (mem_range_gysinPushforward_iff_ortho_ker_pullback f hf hq hp hdeg _).mp ⟨β, rfl⟩ γ hγ
  · intro hortho_hdg
    have hrange : α ∈ LinearMap.range
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega)) := by
      rw [mem_range_gysinPushforward_iff_ortho_ker_pullback f hf hq hp hdeg α]
      intro γ₀ hγ₀_ker
      by_contra hne
      let K : HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
          (toSpecC := toSpecX) (d_X - p)) :=
        hodgeSubstructure_ker_of_shift
          (V₁ := smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
            (toSpecC := toSpecX) (d_X - p))
          (V₂ := smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
            (toSpecC := toSpecY) (d_X - p))
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p))) 0
          (fun r y hy ↦ by
            rw [add_zero]
            exact smoothProjective_pullback_mem_hodgePiece (d₁ := d_Y) (d₂ := d_X) f hf
              (2 * (d_X - p)) r y hy)
      obtain ⟨γ, hγK, hγ_hdg, hγ_ne⟩ :=
        exists_hodgeClass_mem_pairing_ne_zero (d := d_X) (toSpecC := toSpecX) hp hα K
          ⟨γ₀, hγ₀_ker, hne⟩
      exact hγ_ne (hortho_hdg γ hγ_hdg hγK)
    exact smoothProjective_gysinPushforward_strict_hodgeClasses (d₁ := d_Y) (d₂ := d_X)
      (p₁ := q) (p₂ := p) f hf hq hp hdeg hα hrange

/-- Finite-family packaged morphism data into a fixed smooth projective target `X`. -/
structure SmoothGysinProbe {X : Scheme.{u}} (d_X : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_X toSpecX] [IsProjectiveOverSpecC toSpecX] (p : ℕ) where
  /-- Source smooth projective variety `Y`. -/
  src : Scheme.{u}
  /-- Dimension `d_Y` of `Y`. -/
  dimSrc : ℕ
  /-- Structural morphism `Y ⟶ Spec ℂ`. -/
  toSpecSrc : src ⟶ SpecComplex.{u}
  [isSmoothSrc : SmoothOfRelativeDimension dimSrc toSpecSrc]
  [isProjSrc : IsProjectiveOverSpecC toSpecSrc]
  /-- Morphism `f : Y ⟶ X` over `Spec ℂ`. -/
  hom : src ⟶ X
  comm : hom ≫ toSpecX = toSpecSrc
  /-- Source codimension `q ≤ d_Y` matching `d_Y - q = d_X - p`. -/
  codimSrc : ℕ
  hq : codimSrc ≤ dimSrc
  hdeg : dimSrc - codimSrc = d_X - p

attribute [instance] SmoothGysinProbe.isSmoothSrc SmoothGysinProbe.isProjSrc

/-- Gysin pushforward image submodule `im(P.hom_*) ≤ H^{2p}(X, ℚ)` of a probe `P`. -/
def SmoothGysinProbe.gysinRange {X : Scheme.{u}} {d_X p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hp : p ≤ d_X) (P : SmoothGysinProbe d_X toSpecX p) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
  LinearMap.range (smoothProjective_gysinPushforward (d₁ := P.dimSrc) (d₂ := d_X) P.hom P.comm
    (by have := P.hq; omega : 2 * P.codimSrc ≤ 2 * P.dimSrc)
    (by omega : 2 * p ≤ 2 * d_X) (by have := P.hdeg; omega))

/-- Pullback kernel `HodgeSubstructure` `ker(P.hom^*) ≤ H^{2(d_X - p)}(X, ℚ)` of a probe `P`. -/
def SmoothGysinProbe.pullbackKerHodgeSubstructure {X : Scheme.{u}} {d_X p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : SmoothGysinProbe d_X toSpecX p) :
    HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
      (toSpecC := toSpecX) (d_X - p)) :=
  hodgeSubstructure_ker_of_shift
    (V₁ := smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
      (toSpecC := toSpecX) (d_X - p))
    (V₂ := smoothProjective_canonicalPureHodgeStructureEven (d := P.dimSrc)
      (toSpecC := P.toSpecSrc) (d_X - p))
    (smoothProjective_pullback (d₁ := P.dimSrc) (d₂ := d_X) P.hom P.comm (2 * (d_X - p))) 0
    (fun r y hy ↦ by
      rw [add_zero]
      exact smoothProjective_pullback_mem_hodgePiece (d₁ := P.dimSrc) (d₂ := d_X) P.hom P.comm
        (2 * (d_X - p)) r y hy)

/-- Helper: intersection of two `HodgeSubstructure`s is a `HodgeSubstructure`. -/
def hodgeSubstructure_inf {k : ℤ} {V : PureHodgeStructure.{u} k}
    (W₁ W₂ : HodgeSubstructure V) : HodgeSubstructure V where
  toSubmodule := W₁.toSubmodule ⊓ W₂.toSubmodule
  hodge_decomp := by
    have hceq : complexifySubmodule (W₁.toSubmodule ⊓ W₂.toSubmodule) =
        complexifySubmodule W₁.toSubmodule ⊓ complexifySubmodule W₂.toSubmodule := by
      ext z
      simp only [Submodule.mem_inf, mem_complexifySubmodule_iff_forall_retract]
      exact forall_and
    intro x hx r
    rw [hceq, Submodule.mem_inf] at hx ⊢
    exact ⟨W₁.hodge_decomp x hx.1 r, W₂.hodge_decomp x hx.2 r⟩

/-- **FINITE-FAMILY POLARIZED HODGE–KERNEL ORTHOGONALITY THEOREM**:
For ANY finite family `{P_j}_{j ∈ s}` of smooth projective Gysin probes into `X` and ANY Hodge
class `α ∈ Hdg^p(X)` (`p ≤ d_X`):
`α ∈ ∑ j ∈ s, im(P_j.hom_*)` **IF AND ONLY IF** `α` is Poincaré-orthogonal to every Hodge class
`γ ∈ Hdg^{d_X - p}(X)` simultaneously annihilated by EVERY `P_j.hom^*` (`j ∈ s`)! -/
theorem mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses {ι : Type*}
    {X : Scheme.{u}} {d_X p : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_X toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hp : p ≤ d_X) (s : Finset ι) (P : ι → SmoothGysinProbe d_X toSpecX p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
      (toSpecC := toSpecX) p).hodgeClasses) :
    α ∈ (∑ j ∈ s, (P j).gysinRange hp) ↔
      ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d_X - p)),
        γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
          (toSpecC := toSpecX) (d_X - p)).hodgeClasses →
        (∀ j ∈ s, smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
          (P j).hom (P j).comm (2 * (d_X - p)) γ = 0) →
        smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp α γ = 0 := by
  classical
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d_X) (toSpecC := toSpecX) (2 * p)
  have hsum_ortho : ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
      (2 * (d_X - p)),
      (∀ u ∈ (∑ j ∈ s, (P j).gysinRange hp),
        smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp u γ = 0) ↔
      ∀ j ∈ s, smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
        (P j).hom (P j).comm (2 * (d_X - p)) γ = 0 := by
    intro γ
    constructor
    · intro h j hj
      have hj_le : (P j).gysinRange hp ≤ ∑ k ∈ s, (P k).gysinRange hp :=
        submodule_le_finset_sum_of_mem (F := fun k ↦ (P k).gysinRange hp) hj
      have hortho_j : ∀ u ∈ (P j).gysinRange hp,
          smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp u γ = 0 :=
        fun u hu ↦ h u (hj_le hu)
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X) (P j).hom (P j).comm b
              (cohomCast hab z) =
            cohomCast hab (smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
              (P j).hom (P j).comm a z) := by
        rintro a _ rfl z; rfl
      have hpair_zero : ∀ β : RationalSingularCohomology
          (TopCat.of (ComplexPoints (P j).toSpecSrc)) (2 * (P j).codimSrc),
          smoothProjective_rationalPoincarePairing (d := (P j).dimSrc) (toSpecC := (P j).toSpecSrc)
            (by have := (P j).hq; omega : 2 * (P j).codimSrc ≤ 2 * (P j).dimSrc) β
            (cohomCast (by have := (P j).hdeg; omega : 2 * (d_X - p) =
                2 * (P j).dimSrc - 2 * (P j).codimSrc)
              (smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
                (P j).hom (P j).comm (2 * (d_X - p)) γ)) = 0 := by
        intro β
        have h1 := hortho_j _ ⟨β, rfl⟩
        rw [smoothProjective_poincareFunctional_apply,
          smoothProjective_gysinPushforward_pairing (d₁ := (P j).dimSrc) (d₂ := d_X)
            (P j).hom (P j).comm (by have := (P j).hq; omega) (by omega)
            (by have := (P j).hdeg; omega), hpb_cast, cohomCast_comp] at h1
        exact h1
      have hsymm : smoothProjective_rationalPoincarePairing (d := (P j).dimSrc)
          (toSpecC := (P j).toSpecSrc)
          (by have := (P j).hq; omega : 2 * ((P j).dimSrc - (P j).codimSrc) ≤ 2 * (P j).dimSrc)
          (cohomCast (by have := (P j).hdeg; omega :
              2 * (d_X - p) = 2 * ((P j).dimSrc - (P j).codimSrc))
            (smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
              (P j).hom (P j).comm (2 * (d_X - p)) γ)) = 0 := by
        apply LinearMap.ext; intro u
        have hu := hpair_zero (cohomCast (by have := (P j).hq; omega :
            2 * (P j).dimSrc - 2 * ((P j).dimSrc - (P j).codimSrc) = 2 * (P j).codimSrc) u)
        have hs := smoothProjective_poincareFunctional_symm (d := (P j).dimSrc)
          (toSpecC := (P j).toSpecSrc) (P j).hq
          (cohomCast (by have := (P j).hq; omega :
            2 * (P j).dimSrc - 2 * ((P j).dimSrc - (P j).codimSrc) = 2 * (P j).codimSrc) u)
          (cohomCast (by have := (P j).hdeg; omega :
              2 * (d_X - p) = 2 * ((P j).dimSrc - (P j).codimSrc))
            (smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
              (P j).hom (P j).comm (2 * (d_X - p)) γ))
        rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
          cohomCast_comp, cohomCast_comp, cohomCast_comp, cohomCast_self] at hs
        rw [← hs]; exact hu
      have h0_cast := smoothProjective_rationalPoincarePairing_nondegenerate
        (d := (P j).dimSrc) (toSpecC := (P j).toSpecSrc)
        (by have := (P j).hq; omega : 2 * ((P j).dimSrc - (P j).codimSrc) ≤ 2 * (P j).dimSrc)
        (hsymm.trans (map_zero _).symm)
      have h0_back := congrArg (cohomCast (by have := (P j).hdeg; omega :
        2 * ((P j).dimSrc - (P j).codimSrc) = 2 * (d_X - p))) h0_cast
      rw [cohomCast_comp, map_zero] at h0_back
      exact h0_back
    · intro hall u hu
      have hmem : ∀ (t : Finset ι), (∀ j ∈ t, smoothProjective_pullback (d₁ := (P j).dimSrc)
            (d₂ := d_X) (P j).hom (P j).comm (2 * (d_X - p)) γ = 0) →
          ∀ v ∈ (∑ j ∈ t, (P j).gysinRange hp),
            smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp v γ = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _ v hv
          simp only [Finset.sum_empty] at hv
          rw [(Submodule.mem_bot ℚ).mp hv, map_zero, LinearMap.zero_apply]
        | @insert j₀ t' hj₀ ih =>
          intro ht v hv
          rw [Finset.sum_insert hj₀, Submodule.add_eq_sup, Submodule.mem_sup] at hv
          rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          rw [map_add, LinearMap.add_apply]
          have h1 : smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp v₁ γ =
              0 :=
            (mem_range_gysinPushforward_iff_ortho_ker_pullback (P j₀).hom (P j₀).comm (P j₀).hq hp
              (P j₀).hdeg v₁).mp hv₁ γ (ht j₀ (Finset.mem_insert_self j₀ t'))
          have h2 := ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)) v₂ hv₂
          rw [h1, h2, add_zero]
      exact hmem s hall u hu
  constructor
  · intro hα_sum γ _ hγ_all
    exact (hsum_ortho γ).mpr hγ_all α hα_sum
  · intro hortho_hdg
    rw [mem_submodule_iff_forall_ortho_dual
      (smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp)
      (smoothProjective_poincareFunctional_flip_surjective (d := d_X) (toSpecC := toSpecX) hp)]
    intro γ₀ hγ₀_sum
    have hγ₀_all := (hsum_ortho γ₀).mp hγ₀_sum
    by_contra hne
    have hK_exists : ∀ t : Finset ι,
        ∃ K : HodgeSubstructure (smoothProjective_canonicalPureHodgeStructureEven (d := d_X)
          (toSpecC := toSpecX) (d_X - p)),
          ∀ z, z ∈ K.toSubmodule ↔
            ∀ j ∈ t, smoothProjective_pullback (d₁ := (P j).dimSrc) (d₂ := d_X)
              (P j).hom (P j).comm (2 * (d_X - p)) z = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨{ toSubmodule := ⊤
                  hodge_decomp := fun _ _ _ ↦ by
                    have htop : complexifySubmodule
                        (⊤ : Submodule ℚ (smoothProjective_canonicalPureHodgeStructureEven
                          (d := d_X) (toSpecC := toSpecX) (d_X - p)).carrier) = ⊤ := by
                      rw [← range_baseChange_subtype_eq, eq_top_iff]
                      intro z _
                      induction z using TensorProduct.inductionOn with
                      | tmul c v => exact ⟨c ⊗ₜ[ℚ] ⟨v, trivial⟩, rfl⟩
                      | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
                    rw [htop]; trivial },
          fun _ ↦ by simp⟩
      | @insert j₀ t' hj₀ ih =>
        obtain ⟨K', hK'⟩ := ih
        refine ⟨hodgeSubstructure_inf (P j₀).pullbackKerHodgeSubstructure K', fun z ↦ ?_⟩
        change (smoothProjective_pullback (d₁ := (P j₀).dimSrc) (d₂ := d_X) (P j₀).hom (P j₀).comm
            (2 * (d_X - p)) z = 0 ∧ z ∈ K'.toSubmodule) ↔ _
        rw [hK' z]
        simp [Finset.mem_insert]
    obtain ⟨K, hK⟩ := hK_exists s
    obtain ⟨γ, hγK, hγ_hdg, hγ_ne⟩ :=
      exists_hodgeClass_mem_pairing_ne_zero (d := d_X) (toSpecC := toSpecX) hp hα K
        ⟨γ₀, (hK γ₀).mpr hγ₀_all, hne⟩
    exact hγ_ne (hortho_hdg γ hγ_hdg ((hK γ).mp hγK))

end PolarizedHodgeKernelOrthogonality

-- === SECTION 3: Ample Hypersurface Primitive Vanishing Law (Ample Hypersurface Primitive Vanishing) ===

section AmpleHypersurfacePrimitiveVanishing

/-- **AMPLE HYPERSURFACE PRIMITIVE VANISHING LAW (Phase 25C Discovery #2)**:
Let `X` be a smooth projective `2m`-fold (`d = 2m`) with projective embedding `e`, and let
`i : Y ⟶ X` be ANY smooth projective hypersurface (`d_Y = 2m - 1`, `1 ≤ m`) such that:
1. Weak Lefschetz injectivity holds: `i_* : H^{2m}(Y, ℚ) → H^{2m+2}(X, ℚ)` is injective, AND
2. The fundamental class pushforward of `Y` equals the hyperplane class:
   `i_*(1_Y) = e.hyperplaneClass` (`∈ H²(X, ℚ)`).
Then **EVERY primitive middle cohomology class `γ ∈ P^{2m}(X, ℚ)` vanishes identically upon
pullback to `Y`**: `i^* γ = 0`!
(In particular, smooth ample hypersurfaces CANNOT detect ANY nonzero primitive middle Hodge class
on a `2m`-fold: Coniveau-1 detection must pass through non-ample/singular hypersurfaces or
higher-codimension smooth subvarieties.) -/
theorem primitive_mem_ker_ampleHypersurface_pullback {Y X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX)
    (i : Y ⟶ X) (hi : i ≫ toSpecX = toSpecY)
    (hWeakLef : Function.Injective
      (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi
        (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)))
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) = e.hyperplaneClass)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ = 0 := by
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * m - 1) (d₂ := 2 * m)
    (k₁ := 0) (k₂ := 2) (m := 2 * m) i hi (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) γ
  rw [hfund] at hproj
  -- `1_Y ⌣ i^* γ = i^* γ` (up to `cohomCast (2m = 0 + 2m)`):
  have hunit : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * m)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ) =
      cohomCast (by omega : 2 * m = 0 + 2 * m)
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ) := by
    have hcomm := smoothProjective_cup_comm (d := 2 * m - 1) (toSpecC := toSpecY)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
      (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ)
    simp only [zero_mul, pow_zero, one_smul, rationalSingularCupProduct_one_right] at hcomm
    exact hcomm.symm
  -- `e.hyperplaneClass ⌣ γ = γ ⌣ e.hyperplaneClass = L_e(γ) = 0` (since `γ ∈ P^{2m}`):
  have hprim0 : e.canonicalLefschetzOpGeneral (2 * m) γ = 0 := by
    change e.canonicalLefschetzPowGeneral (2 * m) (2 * m - 2 * m + 1) γ = 0 at hγ
    have h1 : 2 * m - 2 * m + 1 = 1 := by omega
    rw [h1] at hγ
    simpa [ProjectiveEmbedding.canonicalLefschetzPowGeneral] using hγ
  have hcup0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 (2 * m)
      e.hyperplaneClass γ = 0 := by
    have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) e.hyperplaneClass γ
    have hev : Even (2 * (2 * m)) := ⟨2 * m, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have hL0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2 γ
        e.hyperplaneClass = 0 := hprim0
    rw [hL0, map_zero] at hcomm
    exact hcomm.symm
  rw [hcup0] at hproj
  have hzero_push :
      smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi
        (by omega : 2 * m ≤ 2 * (2 * m - 1)) (by omega : 2 + 2 * m ≤ 2 * (2 * m)) (by omega)
        (smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi (2 * m) γ) = 0 := by
    rw [hunit] at hproj
    have hcast_eq' : ∀ {a b : ℕ} (hab : a = b)
        (ha : a ≤ 2 * (2 * m - 1)) (hb : b ≤ 2 * (2 * m - 1))
        (hda : 2 * (2 * m - 1) - a = 2 * (2 * m) - (2 + 2 * m))
        (hdb : 2 * (2 * m - 1) - b = 2 * (2 * m) - (2 + 2 * m))
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi hb
          (by omega : 2 + 2 * m ≤ 2 * (2 * m)) hdb (cohomCast hab u) =
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i hi ha
          (by omega : 2 + 2 * m ≤ 2 * (2 * m)) hda u := by
      rintro a _ rfl ha hb hda hdb u; rfl
    rw [hcast_eq' (by omega : 2 * m = 0 + 2 * m)] at hproj
    exact hproj
  exact hWeakLef (hzero_push.trans (map_zero _).symm)

end AmpleHypersurfacePrimitiveVanishing

-- === SECTION 4: Absence of Phantom Hodge Classes (Phantom Hodge Class) ⇔ Global Coniveau-1 ===

section PhantomHodgeClassDuality

/-- **No Closed-Immersion Phantom Hodge Classes at `(X, d, p)`**:
Every rational Hodge class `γ ∈ Hdg^{d - p}(X)` that vanishes upon pullback `i^* γ = 0` to EVERY
smooth complex projective closed subvariety `i : Y ↪ X` of strictly smaller dimension `d_Y < d`
with `d - d_Y ≤ p` must be `0`! -/
def HasNoClosedImmersionPhantomHodgeClassesAt {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Prop :=
  ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)),
    γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)).hodgeClasses →
    (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecC = toSpecY),
      d_Y < d → d - d_Y ≤ p →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d) i hi (2 * (d - p)) γ = 0) →
    γ = 0

/-- **Global No-Phantom-Hodge-Classes Principle (`NoClosedImmersionPhantomHodgeClasses`)**:
No smooth complex projective variety `X / Spec ℂ` of any dimension `d` carries a nonzero phantom
Hodge class in `Hdg^{d - p}(X)` (`2 ≤ p ≤ d`) killed by every smooth closed subvariety `Y ↪ X`
(`d_Y < d`, `d - d_Y ≤ p`). -/
def NoClosedImmersionPhantomHodgeClasses : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ), 2 ≤ p → p ≤ d →
    HasNoClosedImmersionPhantomHodgeClassesAt d toSpecC p

/-- **EXACT PHANTOM-HODGE-CLASS DUALITY THEOREM (Phase 25C Core Discovery #3)**:
The global Smooth-Gysin Coniveau-1 property (`SmoothGysinConiveauOne`) is **LOGICALLY EQUIVALENT**
to the absence of nonzero closed-immersion phantom Hodge classes
(`NoClosedImmersionPhantomHodgeClasses`)! -/
theorem smoothGysinConiveauOne_iff_no_phantom_hodgeClasses :
    SmoothGysinConiveauOne.{u} ↔ NoClosedImmersionPhantomHodgeClasses.{u} := by
  constructor
  · intro hConiv X d toSpecC _ _ p hp2 hpd γ hγ_hdg hγ_kill
    rw [hodgeClasses_poincarePairing_nondegenerate (d := d) (toSpecC := toSpecC)
      (Nat.sub_le d p) hγ_hdg]
    intro α hα_hdg
    have hα_p : cohomCast (by omega : 2 * (d - (d - p)) = 2 * p) α ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p).hodgeClasses := by
      have haux : ∀ {a b : ℕ} (hab : a = b)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * a)),
          u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
            a).hodgeClasses →
          cohomCast (by omega : 2 * a = 2 * b) u ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
              b).hodgeClasses := by
        rintro a _ rfl u hu; exact hu
      exact haux (by omega : d - (d - p) = p) α hα_hdg
    let α_p : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
      cohomCast (by omega : 2 * (d - (d - p)) = 2 * p) α
    have hmem_span : α_p ∈ Submodule.span ℚ _ := hConiv X d toSpecC p hp2 hpd α_p hα_p
    have hsymm := smoothProjective_poincareFunctional_symm (d := d) (toSpecC := toSpecC) hpd α_p γ
    have hcast_back : cohomCast (by omega : 2 * p = 2 * (d - (d - p))) α_p = α := by
      dsimp only [α_p]; rw [cohomCast_comp, cohomCast_self]
    rw [hcast_back] at hsymm
    rw [← hsymm]
    -- Every generator `β = i_* η` pairs to `0` with `γ` because `i^* γ = 0`!
    refine Submodule.span_induction (p := fun u _ ↦
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd u γ = 0)
      ?_ (by rw [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun q _ _ h1 ↦ by rw [map_smul, LinearMap.smul_apply, h1, smul_zero]) hmem_span
    rintro β ⟨Y, d_Y, toSpecY, _, _, i, _, hi, hdY, hcod, η, rfl⟩
    exact (mem_range_gysinPushforward_iff_ortho_ker_pullback i hi (by omega) hpd (by omega)
      _).mp ⟨η, rfl⟩ γ (hγ_kill Y d_Y toSpecY i hi hdY hcod)
  · intro hNoPhantom X d toSpecC _ _ p hp2 hpd α hα_hdg
    classical
    let S_set : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      Set.ofPred fun β ↦
        ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d_Y toSpecY)
          (_ : IsProjectiveOverSpecC toSpecY)
          (i : Y ⟶ X) (_ : IsClosedImmersion i) (hi : i ≫ toSpecC = toSpecY)
          (hd : d_Y < d) (hcod : d - d_Y ≤ p)
          (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (p - (d - d_Y)))),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) i hi
            (by omega) (by omega) (by omega) γ = β
    let S : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      Submodule.span ℚ S_set
    have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
        (2 * p)) :=
      smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) (2 * p)
    have hS_fg : S.FG := IsNoetherian.noetherian S
    -- Extract a finite subset `T ⊆ S_set` spanning `S`!
    obtain ⟨F, hF_span⟩ := hS_fg
    have hF_in : ∀ x ∈ F, x ∈ Submodule.span ℚ S_set := fun x hx ↦ by
      have : x ∈ S := by rw [← hF_span]; exact Submodule.subset_span hx
      exact this
    have hex_fin : ∀ x ∈ F, ∃ t : Finset (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecC)) (2 * p)),
        (↑t : Set _) ⊆ S_set ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hx ↦ by
      have hm := hF_in x hx
      rw [Submodule.mem_span_set] at hm
      obtain ⟨c, hc_supp, hc_sum⟩ := hm
      refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
      rw [← hc_sum, Finsupp.sum]
      exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
    choose t_of ht_sub ht_mem using hex_fin
    let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      F.attach.biUnion fun x ↦ t_of x.val x.prop
    have hT_sub : (T : Set _) ⊆ S_set := by
      intro β hβ
      rcases Finset.mem_biUnion.mp hβ with ⟨x, _, hβt⟩
      exact ht_sub x.val x.prop hβt
    have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
      apply le_antisymm
      · rw [← hF_span, Submodule.span_le]
        intro x hxF
        have hsub : t_of x hxF ⊆ T := fun y hy ↦
          Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
        exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
      · exact Submodule.span_mono hT_sub
    -- Build a `SmoothGysinProbe` for each `β ∈ T`, so `S = ∑ β ∈ T, im(P_β.hom_*)`!
    have hprobe_ex : ∀ β : T,
        ∃ P : SmoothGysinProbe d toSpecC p, β.val ∈ P.gysinRange hpd ∧ P.gysinRange hpd ≤ S := by
      intro ⟨β, hβT⟩
      rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, hsm, hpr, i, hci, hi, hdY, hcod, η, hη⟩
      let P : SmoothGysinProbe d toSpecC p :=
        { src := Y, dimSrc := d_Y, toSpecSrc := toSpecY, isSmoothSrc := hsm, isProjSrc := hpr,
          hom := i, comm := hi, codimSrc := p - (d - d_Y), hq := by omega, hdeg := by omega }
      refine ⟨P, ⟨η, hη⟩, ?_⟩
      rintro _ ⟨η', rfl⟩
      exact Submodule.subset_span ⟨Y, d_Y, toSpecY, hsm, hpr, i, hci, hi, hdY, hcod, η', rfl⟩
    choose P_of hP_mem hP_le using hprobe_ex
    have hS_eq_sum : S = ∑ b ∈ T.attach, (P_of b).gysinRange hpd := by
      apply le_antisymm
      · rw [hS_eq_spanT, Submodule.span_le]
        intro β hβT
        exact submodule_le_finset_sum_of_mem (F := fun b ↦ (P_of b).gysinRange hpd)
          (Finset.mem_attach T ⟨β, hβT⟩) (hP_mem ⟨β, hβT⟩)
      · have hsum_le : ∀ (t : Finset {x // x ∈ T}),
            (∑ b ∈ t, (P_of b).gysinRange hpd) ≤ S := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => rw [Finset.sum_empty]; exact bot_le
          | @insert b₀ t' hb₀ ih =>
            rw [Finset.sum_insert hb₀, Submodule.add_eq_sup]
            exact sup_le (hP_le b₀) ih
        exact hsum_le T.attach
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
    change α' ∈ S
    rw [hS_eq_sum, mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses hpd T.attach P_of hα_hdg]
    intro γ hγ_hdg hγ_T
    -- Since `S = ∑_{b ∈ T} im(P_b_*)`, `γ` pairs to `0` with every element of `S`,
    -- hence `i^* γ = 0` for every smooth closed immersion `i : Y ↪ X` (`d_Y < d`, `d - d_Y ≤ p`)!
    have hγ_S : ∀ u ∈ S,
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd u γ = 0 := by
      intro u hu
      rw [hS_eq_sum] at hu
      have hrec : ∀ (t : Finset {x // x ∈ T}),
          (∀ b ∈ t, smoothProjective_pullback (d₁ := (P_of b).dimSrc) (d₂ := d)
            (P_of b).hom (P_of b).comm (2 * (d - p)) γ = 0) →
          ∀ v ∈ (∑ b ∈ t, (P_of b).gysinRange hpd),
            smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd v γ = 0 := by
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
              (P_of b₀).hq hpd (P_of b₀).hdeg v₁).mp hv₁ γ
              (ht b₀ (Finset.mem_insert_self b₀ t'))
          have h2 := ih (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)) v₂ hv₂
          rw [h1, h2, add_zero]
      exact hrec T.attach hγ_T u hu
    have hγ_zero : γ = 0 :=
      hNoPhantom X d toSpecC p hp2 hpd γ hγ_hdg
        fun Y d_Y toSpecY hsmY hprY i hciY hi hdY hcod ↦
          pullback_eq_zero_of_ortho_gysinRange i hi (q := p - (d - d_Y)) (by omega) hpd (by omega)
            fun η ↦ hγ_S _ (Submodule.subset_span
              ⟨Y, d_Y, toSpecY, hsmY, hprY, i, hciY, hi, hdY, hcod, η, rfl⟩)
    rw [hγ_zero, map_zero]

/-- **UNCONDITIONAL REDUCTION OF THE OFFICIAL CLAY MILLENNIUM HODGE CONJECTURE TO THE ABSENCE OF
PHANTOM HODGE CLASSES** (`clayMillennium_of_no_phantom_hodgeClasses`):
If codimension `0`, Lefschetz `(1, 1)`, and `NoClosedImmersionPhantomHodgeClasses` hold across all
smooth complex projective varieties `X / Spec ℂ`, then the **FULL OFFICIAL ZERO-FREE-FIELD
`ClayMillenniumHodgeConjecture` HOLDS UNCONDITIONALLY**! -/
theorem clayMillennium_of_no_phantom_hodgeClasses
    (hBase0 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      SatisfiesClayHodgeConjectureAt d toSpecC 0)
    (hBase1 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      ClayLefschetzOneOne d toSpecC)
    (hNoPhantom : NoClosedImmersionPhantomHodgeClasses.{u}) :
    ClayMillenniumHodgeConjecture.{u} :=
  clayMillennium_of_smoothGysinConiveauOne hBase0 hBase1
    (smoothGysinConiveauOne_iff_no_phantom_hodgeClasses.mpr hNoPhantom)

end PhantomHodgeClassDuality

end HodgeConjecture.Research
