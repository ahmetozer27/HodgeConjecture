/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.GeneralConiveauInduction

/-!
# Phase 29: Direct Attack on Core Obstruction I — `Π_{Phantom} = 0` and the `H^{2m, 0} ≠ 0` Wall
# (`PhantomVanishingAttack`)

Without touching any files of Phase 27 or Phase 28, this standalone research module directly attacks
**Core Obstruction I** (`(Π_{Phantom})_* = 0`, i.e., `Phantom_{2m}(X, e) = 0`) solely via the
`GeneralConiveauInduction` API, and specifically confronts the **`H^{2m, 0}(X) ≠ 0` barrier**:

1. **Pullback Kernel `K(X)`, Pure Transcendental Lattice `T_{tr}(X)`, and Overcoming the `H^{2m, 0}` Barrier
   (`SECTION 1`)**:
   - `pullbackKernelSubspace e` (`K(X) ⊆ P^{2m}(X, ℚ)`) is defined as the pullback kernel over all
     smooth morphisms with `d_Y < 2m` and is proved to be a `HodgeSubstructure`.
   - `pureTranscendentalKernelSubspace e` (`T_{tr}(X) := Phantom_{2m}(X)^⊥ ⊆ K(X)`) is constructed:
     - `T_{tr}(X)` contains **zero** rational Hodge classes (`T_{tr}(X) ∩ Hdg^m(X) = ⊥`),
     - **All of `H^{2m, 0}(X)` lies inside `(T_{tr}(X))_ℂ`**
       (`topHolomorphic_mem_complexify_pureTranscendentalKernel`),
     - Exact 3-way orthogonal decomposition (`diagonal_action_eq_coniveauOne_add_transcendental_add_phantom`):
       $$[\Delta_X]_* \;=\; (\Pi_{N^1_{\mathrm{tot}}})_* \;+\; (\Pi_{T_{\mathrm{tr}}})_*
         \;+\; (\Pi_{\mathrm{Phantom}})_*,$$
       where `Π_{N^1_{tot}}` lies unconditionally inside `rightLowerDimCorrSubmodule`!
   - **Transcendental-Subtracted Diagonal Theorem**
     (`transcendentalSubtractedDiagonal_split_iff_phantom_zero`):
     `[Δ_X] - Π_{T_{tr}}` **always kills `H^{2m, 0}(X)`** (overcoming the `H^{2m, 0}` wall!) and
     decomposes into `Left_{< 2m} ⊔ Right_{< 2m}` **if and only if** `(Π_{Phantom})_* = 0`!
2. **`X × X` Self-Lift (`α ⊠ α`), Correspondence Pairing, and Dominant-Support Rigidity (`SECTION 2`)**:
   - For every `Γ ∈ H^{4m}(X × X, ℚ)` and `u, v ∈ H^{2m}(X, ℚ)`,
     `⟨Γ, u ⊠ v⟩_{X × X} = ⟨Γ_* u, v⟩_X` (`correspondence_pairing_externalProd_eq`).
   - For a nonzero `α ∈ Phantom_{2m}(X, e)`, `α ⊠ α ∈ Hdg^{2m}(X × X)`:
     - is strictly orthogonal to **ALL** correspondences in `Left ⊔ Right`,
     - whereas its pullback along the diagonal `Δ_X : X ↪ X × X` is `Δ_X^*(α ⊠ α) = α ⌣ α ≠ 0`
       (`⟨[Δ_X], α ⊠ α⟩_{X × X} = ⟨α, α⟩_X ≠ 0`) and its self-intersection is `⟨α, α⟩_X^2 > 0` — i.e.,
       **`α ⊠ α` is never a phantom class on `X × X`**!
3. **Dominant Morphism and Blow-Up Rigidity (`SECTION 3`)**:
   - Every morphism `h : W^{2m} ⟶ X^{2m}` sends `Phantom_{2m}(X)` into `Phantom_{2m}(W)`;
     for any dominant morphism satisfying `h_*(1_W) = d • 1_X` (`d ≠ 0`) (any blow-up / Lefschetz
     pencil total space `σ : X̃ → X` / finite cover), `h^*` is **strictly injective**
     (`phantom_pullback_injective_of_dominant`).
   - For any `X^{2m}` dominated by some `W^{2m}` having a diagonal decomposition (or no phantoms),
     `(Π_{Phantom})_* = 0` is proved unconditionally
     (`phantomProjector_zero_of_dominated_by_diagonalDecomp`).
4. **Minimal Missing Geometric/Analytic Frontier (`SECTION 4`)**:
   - Under Hironaka resolution of singularities (`HasSmoothResolutionOfMiddleCycles`), every phantom
     class is orthogonal to all algebraic cycles (`Alg^m(X) ⊥ Phantom_{2m}(X)`), so any nonzero
     `α ∈ Phantom_{2m}(X, e)` directly yields a **genuine counterexample** to the formal Clay Hodge
     Conjecture (`not_clayHodge_of_nontrivial_phantom_of_hironaka`).
   - Finally, `phantom_eq_zero_iff_no_pure_mm_substructure_in_pullbackKernel` formally isolates that
     `Phantom_{2m}(X) = 0` is equivalent to the absence of any pure `(m, m)` Hodge substructure inside
     `K(X)` (meaning pure linear/Hodge axioms alone cannot yield a contradiction, and a genuine
     geometric cycle/defect construction is required).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === YEREL YARDIMCILAR (Simetri, Polarizasyon ve Dejeneresiz Gram–Schmidt) ===

section LocalHelpers

/-- Helper: middle Poincaré pairing on a `2m`-fold is symmetric. -/
private lemma pva_middlePairing_symm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) v u := by
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 1
  have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) u v
  have hev : Even (2 * m * (2 * m)) := ⟨m * (2 * m), by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  have h1 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) hcomm
  rw [cohomCast_comp] at h1
  exact h1.symm

/-- Helper: `smoothProjective_middlePairing` agrees with `rationalPoincarePairing`. -/
private lemma pva_middlePairing_eq_rationalPoincarePairing {X : Scheme.{u}} {m : ℕ}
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
private lemma pva_correspondenceAction_sum {X : Scheme.{u}} {d k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] (hk : k ≤ 2 * d) {ι : Type*} (s : Finset ι)
    (f : ι → RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * d)) :
    correspondenceAction (d := d) (toSpecX := toSpecX) hk (∑ i ∈ s, f i) =
      ∑ i ∈ s, correspondenceAction (d := d) (toSpecX := toSpecX) hk (f i) :=
  map_sum (correspondenceActionBilin (d := d) (toSpecX := toSpecX) hk) f s

/-- Canonical `ℚ`-linear inclusion `P^{2m}(X, ℚ) →ₗ[ℚ] H^{2m}(X, ℚ)` typed on `Vp.carrier`. -/
def primToCohom {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) :
    (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
  (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
    (le_rfl : 2 * m ≤ 2 * m)).toSubmodule.subtype

/-- Helper: `smoothProjective_primitivePolarization.form` on `P^{2m}(X)` is a nonzero sign multiple
of `smoothProjective_middlePairing`. -/
private lemma pva_primitivePolarization_form_eq {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (a b : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier) :
    (smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)).form a b =
      (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (primToCohom e a) (primToCohom e b) := by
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

/-- Helper: universe-polymorphic orthogonal Hodge complement of a Hodge substructure `W` under
any polarization `P` on `V : PureHodgeStructure.{u} k`. -/
private lemma pva_polarization_orthogonal_hodgeSubstructure {k : ℤ} {V : PureHodgeStructure.{u} k}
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

/-- Helper: intersection of two `HodgeSubstructure V` is again a `HodgeSubstructure V`. -/
private def pva_infHodgeSubstructure {k : ℤ} {V : PureHodgeStructure.{u} k}
    (A B : HodgeSubstructure V) : HodgeSubstructure V where
  toSubmodule := A.toSubmodule ⊓ B.toSubmodule
  hodge_decomp := fun z hz r ↦ by
    rw [mem_complexifySubmodule_iff_forall_retract] at hz ⊢
    have hA : z ∈ complexifySubmodule A.toSubmodule :=
      (mem_complexifySubmodule_iff_forall_retract z).mpr fun π ↦ (hz π).1
    have hB : z ∈ complexifySubmodule B.toSubmodule :=
      (mem_complexifySubmodule_iff_forall_retract z).mpr fun π ↦ (hz π).2
    intro π
    exact ⟨(mem_complexifySubmodule_iff_forall_retract _).mp (A.hodge_decomp z hA r) π,
      (mem_complexifySubmodule_iff_forall_retract _).mp (B.hodge_decomp z hB r) π⟩

/-- Helper: `smoothProjective_pullback` vanishing on a single Gysin range (`m ≤ d_Y < 2m`). -/
private lemma pva_pullback_eq_zero_of_ortho_gysin {Y X : Scheme.{u}} {m d_Y : ℕ}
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
    rw [pva_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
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

/-- Helper: every Lefschetz multiple `β ⌣ H` (`β ∈ H^{2m-2}(X)`) lies in `N^1_sm H^{2m}(X)`. -/
private lemma pva_lefschetzStep_mem_smoothConiveauOne {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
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

/-- Helper: every Lefschetz multiple `β ⌣ H` is Poincaré-orthogonal to `P^{2m}(X)`. -/
private lemma pva_lefschetzStep_ortho_primitive {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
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
    have haux : ∀ {s : ℕ} (hs : s = 1),
        e.canonicalLefschetzPowGeneral (2 * m) s γ = 0 →
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) 2 γ
          e.hyperplaneClass = 0 := by
      rintro _ rfl h; exact h
    exact haux (by omega) hpow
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

/-- Helper: middle Lefschetz decomposition `H^{2m}(X, ℚ) = P^{2m}(X) + im(L)`. -/
private lemma pva_middle_lefschetz_decomp {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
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
  have hL_step : e.canonicalLefschetzOpGeneral (2 * m)
      (cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)) =
      cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) = 2 * m + 2)
        (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β) := by
    have hstep : cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β) =
      cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
        (e.canonicalLefschetzOpGeneral (2 * (m - 1)) β) := rfl
    rw [hstep]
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
    exact haux (by omega) (by omega) (by omega)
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
  exact hfin (by omega) _ hOp_eq

/-- `smoothConiveauOneMiddleSubspace m toSpecX` respects the Hodge decomposition of `H^{2m}(X)`. -/
theorem smoothConiveauOne_hodge_decomp {X : Scheme.{u}} (m : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    ∀ z ∈ complexifySubmodule
        (smoothConiveauOneMiddleSubspace m toSpecX :
          Submodule ℚ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
            (toSpecC := toSpecX) (2 * m)).carrier),
      ∀ r : ℤ,
        (DirectSum.decompose (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
          (toSpecC := toSpecX) (2 * m)).hodgePiece z r :
          Complexification (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
            (toSpecC := toSpecX) (2 * m)).carrier) ∈
        complexifySubmodule
          (smoothConiveauOneMiddleSubspace m toSpecX :
            Submodule ℚ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
              (toSpecC := toSpecX) (2 * m)).carrier) := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let S := smoothConiveauOneMiddleSubspace m toSpecX
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  have hmem_sum : ∀ {s : Finset (HodgeSubstructure V)}
      {F : HodgeSubstructure V → Submodule ℚ V.carrier} {i : HodgeSubstructure V},
      i ∈ s → ∀ {x : V.carrier}, x ∈ F i → x ∈ ∑ j ∈ s, F j := by
    intro s F i hi x hx
    have hle : F i ≤ ∑ j ∈ s, F j := by
      induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty i hi).elim
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Submodule.add_eq_sup]
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact le_sup_left
        · exact le_trans (ih hit) le_sup_right
    exact hle hx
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
          rw [SetLike.mem_coe, Submodule.mem_bot] at hv; subst hv; simp
        · exact bot_le
      rw [hbot, Submodule.mem_bot] at hz ⊢; subst hz; simp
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
        exact hmem_sum (F := fun W : HodgeSubstructure V ↦ W.toSubmodule) hWβ
          (show (β : V.carrier) ∈ (W_of ⟨β, hβT⟩).toSubmodule from hW_mem ⟨β, hβT⟩)
      | zero => exact U.toSubmodule.zero_mem
      | add a b _ _ ha hb => exact U.toSubmodule.add_mem ha hb
      | smul c a _ ha => exact U.toSubmodule.smul_mem c ha
  exact fun z hz r ↦ by
    change z ∈ complexifySubmodule S at hz
    change (DirectSum.decompose V.hodgePiece z r : Complexification V.carrier) ∈
      complexifySubmodule S
    have hEq := hex.choose_spec
    rw [← hEq] at hz ⊢
    exact hex.choose.hodge_decomp z hz r

/-- `smoothConiveauOneMiddleSubspace m toSpecX` as a rational `HodgeSubstructure` of `H^{2m}(X)`. -/
def smoothConiveauOneHodgeSubstructure {X : Scheme.{u}} (m : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    HodgeSubstructure
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)) where
  toSubmodule := smoothConiveauOneMiddleSubspace m toSpecX
  hodge_decomp := smoothConiveauOne_hodge_decomp m toSpecX

/-- **Nondegenerate Symmetric Gram–Schmidt over `ℚ` (Indefinite Forms Included!)**:
Every finite-dimensional `ℚ`-vector space `V` equipped with a **symmetric nondegenerate** bilinear
form `B` (NOT necessarily positive-definite!) admits a finite `B`-orthogonal basis `(e_i)` with
`B (e_i) (e_i) ≠ 0` and exact projection expansion `v = ∑ (B v e_i / B e_i e_i) • e_i`! -/
private theorem pva_exists_orthogonal_basis_of_nondegenerate_symm {V : Type*} [AddCommGroup V]
    [Module ℚ V] [Module.Finite ℚ V] (B : LinearMap.BilinForm ℚ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hNondeg : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) :
    ∃ (n : ℕ) (b : Fin n → V),
      (∀ i : Fin n, B (b i) (b i) ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → B (b i) (b j) = 0) ∧
      (∀ v : V, v = ∑ i : Fin n, (B v (b i) / B (b i) (b i)) • b i) := by
  classical
  suffices hSub : ∀ (k : ℕ) (W : Submodule ℚ V),
      Module.finrank ℚ W = k →
      (∀ u ∈ W, (∀ w ∈ W, B u w = 0) → u = 0) →
      ∃ (b : Fin k → V),
        (∀ i : Fin k, b i ∈ W) ∧
        (∀ i : Fin k, B (b i) (b i) ≠ 0) ∧
        (∀ i j : Fin k, i ≠ j → B (b i) (b j) = 0) ∧
        (∀ v ∈ W, v = ∑ i : Fin k, (B v (b i) / B (b i) (b i)) • b i) by
    obtain ⟨b, _, hne, horth, hspan⟩ := hSub (Module.finrank ℚ V) ⊤ (finrank_top ℚ V)
      fun u _ hu ↦ hNondeg u fun v ↦ hu v Submodule.mem_top
    exact ⟨Module.finrank ℚ V, b, hne, horth, fun v ↦ hspan v Submodule.mem_top⟩
  intro k
  induction k with
  | zero =>
    intro W hW0 _
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v hv ↦ ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    rw [hbot, Submodule.mem_bot] at hv; simp [hv]
  | succ k ih =>
    intro W hWk hW_nondeg
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hWk; exact Nat.succ_ne_zero k hWk.symm
    obtain ⟨x₀, hx₀W, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    -- Polarization in char ≠ 2: find `v₀ ∈ W` with `B v₀ v₀ ≠ 0`!
    have hex_aniso : ∃ v₀ ∈ W, B v₀ v₀ ≠ 0 := by
      by_cases hxx : B x₀ x₀ ≠ 0
      · exact ⟨x₀, hx₀W, hxx⟩
      · push Not at hxx
        have hex_y : ∃ y₀ ∈ W, B x₀ y₀ ≠ 0 := by
          by_contra hno; push Not at hno
          exact hx₀_ne (hW_nondeg x₀ hx₀W hno)
        obtain ⟨y₀, hy₀W, hxy_ne⟩ := hex_y
        by_cases hyy : B y₀ y₀ ≠ 0
        · exact ⟨y₀, hy₀W, hyy⟩
        · push Not at hyy
          refine ⟨x₀ + y₀, W.add_mem hx₀W hy₀W, ?_⟩
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hxx, hyy,
            hSymm y₀ x₀, zero_add, add_zero]
          intro h2
          exact hxy_ne (by linarith)
    obtain ⟨v₀, hv₀W, hBv₀_ne⟩ := hex_aniso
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
    have hW'_nondeg : ∀ u ∈ W', (∀ w ∈ W', B u w = 0) → u = 0 := by
      intro u huW' hu_orth
      rcases huW' with ⟨u_sub, hu_ker, rfl⟩
      have hu_v0 : B u_sub.val v₀ = 0 := hu_ker
      refine hW_nondeg u_sub.val u_sub.prop fun z hzW ↦ ?_
      let c : ℚ := B z v₀ / B v₀ v₀
      let z' : V := z - c • v₀
      have hz'_W' : z' ∈ W' := by
        refine ⟨⟨z', W.sub_mem hzW (W.smul_mem c hv₀W)⟩, ?_, rfl⟩
        change B (z - c • v₀) v₀ = 0
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hBv₀_ne, sub_self]
      have hsplit : z = z' + c • v₀ := by dsimp only [z']; abel
      have hu_z' : B u_sub.val z' = 0 := hu_orth z' hz'_W'
      rw [hsplit, map_add, map_smul, hu_z', hu_v0, smul_zero, add_zero]
    obtain ⟨b', hb'_mem, hb'_ne, hb'_orth, hb'_span⟩ := ih W' hrank_W' hW'_nondeg
    have hb'_ortho_v₀ : ∀ i : Fin k, B (b' i) v₀ = 0 := fun i ↦ by
      rcases hb'_mem i with ⟨u, hu_ker, hu_eq⟩
      rw [← hu_eq]; exact hu_ker
    let b : Fin (k + 1) → V := Fin.cons v₀ b'
    refine ⟨b, fun i ↦ Fin.cases hv₀W (fun j ↦ hW'_le (hb'_mem j)) i,
      fun i ↦ Fin.cases hBv₀_ne hb'_ne i, ?_, ?_⟩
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

end LocalHelpers

-- === SECTION 1: Pullback Kernel K(X), Pure Transcendental Lattice T_{tr}(X), and H^{2m,0} Wall ===

section PullbackKernelAndTranscendentalDiagonal

/-- **The Smooth-Pullback Kernel Inside Primitive Middle Cohomology (`pullbackKernelSubspace`)**:
`K(X) := { u ∈ P^{2m}(X, ℚ) | ∀ d_Y ∈ [m, 2m), ∀ f : Y^{d_Y} ⟶ X^{2m}, f^* u = 0 }`.
This subspace contains BOTH `Phantom_{2m}(X, e)` AND the transcendental part `T_{tr}(X)` (including
ALL of `H^{2m, 0}(X) ⊕ H^{0, 2m}(X)`). -/
def pullbackKernelSubspace {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ
      (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier where
  carrier := { u |
    ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
      m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m) (primToCohom e u) = 0 }
  add_mem' := fun {a b} ha hb Y d_Y toSpecY _ _ f hi hlo hhi ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
      (primToCohom e (a + b)) = 0
    rw [map_add, map_add, ha Y d_Y toSpecY f hi hlo hhi, hb Y d_Y toSpecY f hi hlo hhi, add_zero]
  zero_mem' := fun Y d_Y toSpecY _ _ f hi _ _ ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
      (primToCohom e 0) = 0
    rw [map_zero, map_zero]
  smul_mem' := fun q {a} ha Y d_Y toSpecY _ _ f hi hlo hhi ↦ by
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
      (primToCohom e (q • a)) = 0
    rw [map_smul, map_smul, ha Y d_Y toSpecY f hi hlo hhi, smul_zero]

/-- Exact Poincaré-orthogonality characterization of `pullbackKernelSubspace e`:
`u ∈ K(X) ↔ u ⊥ N^1_sm H^{2m}(X)`. -/
theorem mem_pullbackKernel_iff_ortho_smoothConiveauOne {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (u : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier) :
    u ∈ pullbackKernelSubspace (m := m) e ↔
      ∀ w ∈ smoothConiveauOneMiddleSubspace m toSpecX,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w (primToCohom e u) = 0 := by
  constructor
  · intro hu w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨Y, d_Y, toSpecY, _, _, f, hi, hlo, hhi, η, rfl⟩
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi b (cohomCast hab z) =
            cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi a z) := by
        rintro a _ rfl z; rfl
      rw [pva_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
        smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hi
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega),
        hpb_cast, hu Y d_Y toSpecY f hi hlo hhi, map_zero, map_zero, map_zero]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x₁ x₂ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  · intro hortho Y d_Y toSpecY _ _ f hi hlo hhi
    exact pva_pullback_eq_zero_of_ortho_gysin f hi hlo hhi fun η ↦
      hortho _ (Submodule.subset_span
        ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, hlo, hhi, η, rfl⟩)

/-- `N^1_sm ∩ P^{2m}(X)` as a `HodgeSubstructure` of `P^{2m}(X)`. -/
def coniveauOnePrimitiveHodgeSubstructure {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    HodgeSubstructure
      (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure where
  toSubmodule := (smoothConiveauOneMiddleSubspace m toSpecX).comap (primToCohom (m := m) e)
  hodge_decomp := by
    let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)
    let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)
    let Vp := P_sub.toPureHodgeStructure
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
    exact fun z hz r ↦ by
      change (DirectSum.decompose Vp.hodgePiece z r : Complexification Vp.carrier) ∈
        complexifySubmodule W_mod
      change z ∈ complexifySubmodule W_mod at hz
      rw [hι_mem_iff] at hz ⊢
      rw [hι_decomp z r]
      exact N1_sub.hodge_decomp (ι z) hz r

/-- **Pullback Kernel Equals the Polarized Orthogonal Complement of `N^1_sm ∩ P^{2m}(X)`**:
On EVERY irreducible `2m`-fold (`m ≥ 2`), `pullbackKernelSubspace e` is a **rational Hodge
substructure** of `P^{2m}(X)` satisfying `P^{2m}(X) = (N^1_sm ∩ P^{2m}(X)) ⊕⊥ K(X)`! -/
theorem pullbackKernel_isHodgeSubstructure_and_compl {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ∃ K_sub : HodgeSubstructure
        (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
          (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure,
      K_sub.toSubmodule = pullbackKernelSubspace (m := m) e ∧
      IsCompl (coniveauOnePrimitiveHodgeSubstructure (m := m) e).toSubmodule
        K_sub.toSubmodule := by
  let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  let W_prim := coniveauOnePrimitiveHodgeSubstructure (m := m) e
  obtain ⟨K_sub, hK_eq, hcompl⟩ := pva_polarization_orthogonal_hodgeSubstructure P_prim W_prim
  have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hEq : K_sub.toSubmodule = pullbackKernelSubspace (m := m) e := by
    rw [hK_eq]
    ext u
    rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_pullbackKernel_iff_ortho_smoothConiveauOne]
    constructor
    · intro hu_perp w hw
      obtain ⟨β, hw_prim⟩ := pva_middle_lefschetz_decomp hm e w
      let Lβ := cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
        (e.canonicalLefschetzStep (m - 1) β)
      have hLβ_mem : Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
        pva_lefschetzStep_mem_smoothConiveauOne hm e β
      have hw0_mem : w - Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
        Submodule.sub_mem _ hw hLβ_mem
      let w₀ : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
          (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier := ⟨w - Lβ, hw_prim⟩
      have h0 : P_prim.form w₀ u = 0 := hu_perp w₀ hw0_mem
      dsimp only [P_prim] at h0
      rw [pva_primitivePolarization_form_eq] at h0
      have hpair_w0 :
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (w - Lβ)
            (primToCohom e u) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hsign_ne
      have hpair_Lβ : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) Lβ
          (primToCohom e u) = 0 :=
        pva_lefschetzStep_ortho_primitive hm e β u.prop
      have hw_split : w = (w - Lβ) + Lβ := (sub_add_cancel w Lβ).symm
      rw [hw_split, map_add, LinearMap.add_apply, hpair_w0, hpair_Lβ, add_zero]
    · intro hu_N1 w hwW
      dsimp only [P_prim]
      rw [pva_primitivePolarization_form_eq, hu_N1 (primToCohom e w) hwW, mul_zero]
  exact ⟨K_sub, hEq, hcompl⟩

/-- Helper: `Phantom_{2m}(X, e)` embedded inside `P^{2m}(X, ℚ)` as a pure-`(m, m)`
`HodgeSubstructure`. -/
def phantomInPrimitiveHodgeSubstructure {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    HodgeSubstructure
      (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure where
  toSubmodule :=
    { carrier := { u |
        u.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) m).hodgeClasses ∧
        u ∈ pullbackKernelSubspace (m := m) e }
      add_mem' := fun {a b} ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      smul_mem' := fun q {a} ha ↦ ⟨Submodule.smul_mem _ q ha.1, Submodule.smul_mem _ q ha.2⟩ }
  hodge_decomp := by
    let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)
    let Vp := P_sub.toPureHodgeStructure
    let subP : Vp.carrier →ₗ[ℚ]
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).carrier := P_sub.toSubmodule.subtype
    let ι : Complexification Vp.carrier →ₗ[ℂ]
        Complexification (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
          (toSpecC := toSpecX) (2 * m)).carrier := LinearMap.baseChange ℂ subP
    intro z hz r
    have hmem_m : z ∈ Vp.hodgePiece (m : ℤ) := by
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨v, hv, rfl⟩
        change ι ((1 : ℂ) ⊗ₜ[ℚ] v) ∈
          (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
            (2 * m)).hodgePiece (m : ℤ)
        dsimp only [ι]; rw [LinearMap.baseChange_tmul]; exact hv.1
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
    rw [DirectSum.decompose_of_mem Vp.hodgePiece hmem_m]
    by_cases hrm : r = (m : ℤ)
    · subst hrm; simpa using hz
    · have h0 : DirectSum.of (fun i ↦ Vp.hodgePiece i) (m : ℤ) ⟨z, hmem_m⟩ r = 0 :=
        DirectSum.of_eq_of_ne (m : ℤ) r _ hrm
      rw [h0]; exact Submodule.zero_mem _

/-- **The Purely Transcendental Pullback-Kernel Subspace `T_{tr}(X) ⊆ K(X)`**:
`T_{tr}(X) := K(X) ∩ Phantom_{2m}(X)^⊥` inside `P^{2m}(X, ℚ)`.
It captures ALL of `H^{2m, 0}(X) ⊕ H^{0, 2m}(X)` (and every non-`(m, m)` component of `K(X)`),
contains **ZERO** rational Hodge classes, and is strictly orthogonal to `Phantom_{2m}(X)`! -/
def pureTranscendentalKernelSubspace {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ
      (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier :=
  pullbackKernelSubspace (m := m) e ⊓
    (smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)).form.orthogonal
      (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule

/-- **Zero Hodge Classes Inside `T_{tr}(X)` (`pureTranscendentalKernel_inf_hodgeClasses_eq_bot`)**:
Every element `t ∈ T_{tr}(X)` that is a middle Hodge class vanishes identically (`t = 0`)! -/
theorem pureTranscendentalKernel_inf_hodgeClasses_eq_bot {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {t : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier}
    (ht : t ∈ pureTranscendentalKernelSubspace (m := m) e)
    (ht_hdg : t.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    t = 0 := by
  have ht_ph : t ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule := ⟨ht_hdg, ht.1⟩
  have h0 : (smoothProjective_primitivePolarization (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).form t t = 0 := ht.2 t ht_ph
  rw [pva_primitivePolarization_form_eq] at h0
  have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hself : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) t.val t.val = 0 :=
    (mul_eq_zero.mp h0).resolve_left hsign_ne
  exact Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e t.prop ht_hdg).mpr hself)

/-- **Hodge-Substructure Splitting `K(X) = Phantom_{2m}(X) ⊕⊥ T_{tr}(X)`**:
On EVERY irreducible `2m`-fold (`m ≥ 2`), `T_{tr}(X)` is a `HodgeSubstructure` of `P^{2m}(X)`,
orthogonal to `Phantom_{2m}(X)`, and `K(X) = Phantom_{2m}(X) ⊕⊥ T_{tr}(X)`! -/
theorem pureTranscendentalKernel_isHodgeSubstructure_and_compl {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ∃ T_sub : HodgeSubstructure
        (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
          (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure,
      T_sub.toSubmodule = pureTranscendentalKernelSubspace (m := m) e ∧
      Disjoint (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule T_sub.toSubmodule ∧
      (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule ⊔ T_sub.toSubmodule =
        pullbackKernelSubspace (m := m) e := by
  let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  obtain ⟨K_sub, hK_eq, _⟩ := pullbackKernel_isHodgeSubstructure_and_compl hm e
  obtain ⟨PhPerp, hPhPerp_eq, hPh_compl⟩ :=
    pva_polarization_orthogonal_hodgeSubstructure P_prim (phantomInPrimitiveHodgeSubstructure e)
  let T_sub := pva_infHodgeSubstructure K_sub PhPerp
  have hT_eq : T_sub.toSubmodule = pureTranscendentalKernelSubspace (m := m) e := by
    change K_sub.toSubmodule ⊓ PhPerp.toSubmodule = _
    rw [hK_eq, hPhPerp_eq]; rfl
  refine ⟨T_sub, hT_eq, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxPh hxT
    rw [hT_eq] at hxT
    exact (Submodule.disjoint_def.mp hPh_compl.disjoint) x hxPh (hPhPerp_eq ▸ hxT.2)
  · apply le_antisymm
    · refine sup_le (fun x hx ↦ hx.2) (fun x hx ↦ (hT_eq ▸ hx).1)
    · intro x hxK
      have hsup : x ∈ (phantomInPrimitiveHodgeSubstructure e).toSubmodule ⊔ PhPerp.toSubmodule := by
        rw [hPh_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hsup with ⟨a, haPh, b, hbPerp, hab⟩
      have hbK : b ∈ pullbackKernelSubspace (m := m) e := by
        have hb_eq : b = x - a := eq_sub_of_add_eq' hab
        rw [hb_eq]
        exact Submodule.sub_mem _ hxK haPh.2
      have hbT : b ∈ T_sub.toSubmodule := by
        rw [hT_eq]; exact ⟨hbK, hPhPerp_eq ▸ hbPerp⟩
      exact hab ▸ Submodule.add_mem_sup haPh hbT

/-- **ALL OF `H^{2m, 0}(X)` LIVES INSIDE `(T_{tr}(X))_ℂ` (`H^{2m, 0}` BARRIER ISOLATION)**:
On EVERY irreducible smooth projective `2m`-fold `X` (`m ≥ 2`), EVERY top holomorphic cohomology
class `x ∈ H^{2m, 0}(X)` lies in the complexification of `pureTranscendentalKernelSubspace e`
(pushed into `H^{2m}(X)_ℂ`), completely disjoint from and orthogonal to `Phantom_{2m}(X)`! -/
theorem topHolomorphic_mem_complexify_pureTranscendentalKernel {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)) :
    x ∈ complexifySubmodule
      ((pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e)) := by
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
    (le_rfl : 2 * m ≤ 2 * m)
  let Vp := P_sub.toPureHodgeStructure
  let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  let subP : Vp.carrier →ₗ[ℚ] V.carrier := P_sub.toSubmodule.subtype
  let ι : Complexification Vp.carrier →ₗ[ℂ] Complexification V.carrier :=
    LinearMap.baseChange ℂ subP
  -- Step 1: `x ∈ P^{2m}(X)_ℂ`, so `x = ι u` for `u ∈ Vp.hodgePiece (2 * m)`.
  have hx_prim : x ∈ complexifySubmodule P_sub.toSubmodule :=
    topHolomorphic_mem_complexifyPrimitive (d := 2 * m) e hx
  have hrange : complexifySubmodule P_sub.toSubmodule = LinearMap.range ι := by
    apply le_antisymm
    · rw [complexifySubmodule, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      let w' : Vp.carrier := ⟨w, hw⟩
      refine ⟨(1 : ℂ) ⊗ₜ[ℚ] w', ?_⟩
      dsimp only [ι]; rw [LinearMap.baseChange_tmul]; rfl
    · rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul c w =>
        dsimp only [ι]; rw [LinearMap.baseChange_tmul]
        have hsm : c ⊗ₜ[ℚ] subP w = c • complexificationMap _ (subP w) := by
          rw [complexificationMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm]
        exact Submodule.smul_mem _ c (complexificationMap_mem_complexifySubmodule w.prop)
  rw [hrange] at hx_prim
  obtain ⟨u, hu_eq⟩ := hx_prim
  have hu_piece : u ∈ Vp.hodgePiece ((2 * m : ℕ) : ℤ) := by
    change ι u ∈ V.hodgePiece ((2 * m : ℕ) : ℤ)
    rw [hu_eq]; exact hx
  -- Step 2: Show `u ∈ (K(X))_ℂ` via retraction commutation with `f^*`!
  have hu_K : u ∈ complexifySubmodule (pullbackKernelSubspace (m := m) e) := by
    rw [mem_complexifySubmodule_iff_forall_retract]
    intro π Y d_Y toSpecY _ _ f hi hlo hhi
    have hkill_x : LinearMap.baseChange ℂ
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)) x = 0 := by
      have hmem := smoothProjective_pullback_mem_hodgePiece (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
        ((2 * m : ℕ) : ℤ) x hx
      have hbot := smoothProjective_hodgePiece_eq_bot_of_gt_dim (d_Z := d_Y) (k := 2 * m)
        (toSpecZ := toSpecY) (r := 2 * m) (Or.inl hhi)
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
    let ι_cohom : Complexification Vp.carrier →ₗ[ℂ]
        Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
          (2 * m)) :=
      LinearMap.baseChange ℂ (primToCohom (m := m) e)
    have hretract_pb : ∀ (z : Complexification Vp.carrier),
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
            (primToCohom (m := m) e (complexificationRetract π z)) =
          complexificationRetract π
            (LinearMap.baseChange ℂ
              (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m))
              (ι_cohom z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        dsimp only [ι_cohom]
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        simp [map_smul]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
    have hu_eq' : ι_cohom u = x := hu_eq
    change smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hi (2 * m)
      (primToCohom (m := m) e (complexificationRetract π u)) = 0
    rw [hretract_pb u, hu_eq', hkill_x, map_zero]
  -- Step 3: Show `u ∈ (Phantom^⊥)_ℂ` by 1st Hodge–Riemann orthogonality `(2m) + m ≠ 2m`!
  have hu_PhPerp : u ∈ complexifySubmodule
      (P_prim.form.orthogonal (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule) := by
    rw [complexifySubmodule_orthogonal_eq, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    have hy_m : y ∈ Vp.hodgePiece (m : ℤ) := by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨v, hv, rfl⟩
        change ι ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ V.hodgePiece (m : ℤ)
        dsimp only [ι]; rw [LinearMap.baseChange_tmul]; exact hv.1
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
    exact P_prim.hodgeRiemann_ortho (m : ℤ) ((2 * m : ℕ) : ℤ) (by omega) y hy_m u hu_piece
  -- Step 4: Combine via retractions: `u ∈ (T_{tr})_ℂ`, so `x = ι u ∈ (map primToCohom T_{tr})_ℂ`!
  have hu_T : u ∈ complexifySubmodule (pureTranscendentalKernelSubspace (m := m) e) := by
    rw [mem_complexifySubmodule_iff_forall_retract] at hu_K hu_PhPerp ⊢
    intro π
    exact ⟨hu_K π, hu_PhPerp π⟩
  rw [← hu_eq]
  clear hu_eq hu_piece hu_K hu_PhPerp
  induction hu_T using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨v, hv, rfl⟩
    dsimp only [ι]
    rw [complexificationMap_apply, LinearMap.baseChange_tmul]
    exact complexificationMap_mem_complexifySubmodule ⟨v, hv, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Orthogonal `ℚ`-basis for ANY subspace `M ≤ H^{2m}(X, ℚ)` on which `middlePairing` is
nondegenerate! -/
theorem nondegMiddleOrthoBasisData {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (M : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)))
    (hNondeg : ∀ u ∈ M, (∀ v ∈ M,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v = 0) → u = 0) :
    ∃ (n : ℕ) (b : Fin n → M),
      (∀ i : Fin n, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (b i).val (b i).val ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (b i).val (b j).val = 0) ∧
      (∀ v : M, v = ∑ i : Fin n,
        (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) v.val (b i).val /
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val) •
          b i) := by
  have _ : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  let B : LinearMap.BilinForm ℚ M :=
    { toFun := fun u ↦
        { toFun := fun v ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u.val v.val
          map_add' := fun v₁ v₂ ↦ map_add _ v₁.val v₂.val
          map_smul' := fun c v ↦ by simp [map_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (u₁.val + u₂.val) v.val
          = _
        rw [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        change smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (c • u.val) v.val = _
        rw [map_smul, LinearMap.smul_apply]; rfl }
  exact pva_exists_orthogonal_basis_of_nondegenerate_symm B
    (fun u v ↦ pva_middlePairing_symm u.val v.val)
    (fun u hu ↦ Subtype.ext (hNondeg u.val u.prop fun v hv ↦ hu ⟨v, hv⟩))

/-- `smoothProjective_middlePairing` is nondegenerate on `N^1_sm H^{2m}(X)`! -/
theorem smoothConiveauOne_nondeg {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ∀ u ∈ smoothConiveauOneMiddleSubspace m toSpecX,
      (∀ v ∈ smoothConiveauOneMiddleSubspace m toSpecX,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v = 0) → u = 0 := by
  intro u hu hu_orth
  obtain ⟨β, hu_prim⟩ := pva_middle_lefschetz_decomp hm e u
  let Lβ := cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)
  have hLβ_mem : Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
    pva_lefschetzStep_mem_smoothConiveauOne hm e β
  -- Step 1: Show `L^2(β) = 0`, hence `β = 0` by Hard Lefschetz + Poincaré duality!
  have hL2_pair : ∀ β' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
      (2 * (m - 1)),
      smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * (m - 1) ≤ 2 * (2 * m)) β'
        (cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) =
            2 * (2 * m) - 2 * (m - 1))
          (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β)) = 0 := by
    intro β'
    let Lβ' := cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
      (e.canonicalLefschetzStep (m - 1) β')
    have h0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) Lβ' u = 0 := by
      rw [pva_middlePairing_symm]
      exact hu_orth Lβ' (pva_lefschetzStep_mem_smoothConiveauOne hm e β')
    have hu_split : u = (u - Lβ) + Lβ := (sub_add_cancel u Lβ).symm
    have hLβ'_u0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) Lβ' (u - Lβ) = 0 :=
      pva_lefschetzStep_ortho_primitive hm e β' hu_prim
    rw [hu_split, map_add, hLβ'_u0, zero_add] at h0
    -- Rewrite `⟨Lβ', Lβ⟩_X` as `traceTop(β' ⌣ L^2(β))`!
    have hEq : smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * (m - 1) ≤ 2 * (2 * m)) β'
        (cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) =
            2 * (2 * m) - 2 * (m - 1))
          (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β)) =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) Lβ' Lβ := by
      change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
        smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
      congr 1
      have htwo : 2 * m - 2 * (m - 1) = 2 := by omega
      have haux : ∀ {s : ℕ} (hs : s = 2)
          (h1 : 2 * (m - 1) + 2 * s = 2 * (2 * m) - 2 * (m - 1))
          (h2 : 2 * (m - 1) + (2 * (2 * m) - 2 * (m - 1)) = 2 * (2 * m)),
          cohomCast h2 (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * (m - 1)) (2 * (2 * m) - 2 * (m - 1)) β'
            (cohomCast h1 (e.canonicalLefschetzPowGeneral (2 * (m - 1)) s β))) =
          cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
              Lβ' Lβ) := by
        rintro _ rfl h1 h2
        -- Both sides equal `traceTop(β' ⌣ H ⌣ β ⌣ H)` by associativity & commutativity of `H`!
        let H := e.hyperplaneClass
        have hcastR : ∀ {a b : ℕ} (hab : a = b) (hs' : 2 * (m - 1) + b = 2 * (2 * m))
            (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
            cohomCast hs' (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
              (2 * (m - 1)) b β' (cohomCast hab z)) =
            cohomCast (by omega : 2 * (m - 1) + a = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * (m - 1)) a β' z) := by
          rintro a _ rfl hs' z; rfl
        rw [hcastR h1 h2]
        have hcastLR : ∀ {a b : ℕ} (ha : 2 * (m - 1) + 2 = a) (hb : 2 * (m - 1) + 2 = b)
            (hs' : a + b = 2 * (2 * m))
            (x y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
              (2 * (m - 1) + 2)),
            cohomCast hs' (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) a b
              (cohomCast ha x) (cohomCast hb y)) =
            cohomCast (by omega : (2 * (m - 1) + 2) + (2 * (m - 1) + 2) = 2 * (2 * m))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
                (2 * (m - 1) + 2) (2 * (m - 1) + 2) x y) := by
          rintro _ _ rfl rfl hs' x y; rfl
        have hL_def : Lβ' = cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
            (rationalSingularCupProduct _ (2 * (m - 1)) 2 β' H) := rfl
        have hL_def2 : Lβ = cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
            (rationalSingularCupProduct _ (2 * (m - 1)) 2 β H) := rfl
        rw [hL_def, hL_def2, hcastLR]
        -- LHS: `β' ⌣ ((β ⌣ H) ⌣ H)`; RHS: `(β' ⌣ H) ⌣ (β ⌣ H)`.
        -- Step A: `(β' ⌣ H) ⌣ (β ⌣ H) = β' ⌣ (H ⌣ (β ⌣ H))` by `cup_assoc`!
        have ha1 := smoothProjective_cup_assoc (d := 2 * m) (toSpecC := toSpecX) β' H
          (rationalSingularCupProduct _ (2 * (m - 1)) 2 β H)
        have hcomm_H : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            2 (2 * (m - 1) + 2) H (rationalSingularCupProduct _ (2 * (m - 1)) 2 β H) =
            cohomCast (by omega : (2 * (m - 1) + 2) + 2 = 2 + (2 * (m - 1) + 2))
              (rationalSingularCupProduct _ (2 * (m - 1) + 2) 2
                (rationalSingularCupProduct _ (2 * (m - 1)) 2 β H) H) := by
          have hc := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) H
            (rationalSingularCupProduct _ (2 * (m - 1)) 2 β H)
          have hev : Even (2 * (2 * (m - 1) + 2)) := ⟨2 * (m - 1) + 2, by ring⟩
          rw [hev.neg_one_pow, one_smul] at hc
          exact hc.symm
        have ha2 := congrArg (cohomCast (by omega :
          2 * (m - 1) + (2 + (2 * (m - 1) + 2)) = 2 * (2 * m))) ha1
        rw [cohomCast_comp] at ha2
        rw [ha2, hcomm_H, hcastR]
        rfl
      exact haux htwo (by omega) (by omega)
    rw [hEq, h0]
  have hlin0 : smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
      (by omega : 2 * (2 * m - (m - 1)) ≤ 2 * (2 * m))
      (cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) = 2 * (2 * m - (m - 1)))
        (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β)) = 0 := by
    apply LinearMap.ext; intro v
    have hv := hL2_pair (cohomCast (by omega : 2 * (2 * m) - 2 * (2 * m - (m - 1)) =
      2 * (m - 1)) v)
    have hs := smoothProjective_poincareFunctional_symm (d := 2 * m) (toSpecC := toSpecX)
      (by omega : m - 1 ≤ 2 * m)
      (cohomCast (by omega : 2 * (2 * m) - 2 * (2 * m - (m - 1)) = 2 * (m - 1)) v)
      (cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) = 2 * (2 * m - (m - 1)))
        (e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β))
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
      cohomCast_comp, cohomCast_comp, cohomCast_comp] at hs
    have hself : cohomCast (rfl : 2 * (2 * m) - 2 * (2 * m - (m - 1)) =
        2 * (2 * m) - 2 * (2 * m - (m - 1))) v = v := rfl
    rw [hself] at hs
    rw [← hs]
    exact hv
  have hL2_0_cast := smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 * m)
    (toSpecC := toSpecX) (by omega : 2 * (2 * m - (m - 1)) ≤ 2 * (2 * m))
    (hlin0.trans (map_zero _).symm)
  have hL2_0 : e.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β = 0 := by
    have hback := congrArg (cohomCast (by omega :
      2 * (2 * m - (m - 1)) = 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)))) hL2_0_cast
    rw [cohomCast_comp, map_zero] at hback
    exact hback
  have hβ0 : β = 0 :=
    (smoothProjective_hardLefschetz_bijective (d := 2 * m) e (k := 2 * (m - 1)) (by omega)).1
      (hL2_0.trans (map_zero _).symm)
  have hLβ0 : Lβ = 0 := by dsimp only [Lβ]; rw [hβ0, map_zero, map_zero]
  have hu_prim' : u ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m) := by
    change u - Lβ ∈ _ at hu_prim
    rwa [hLβ0, sub_zero] at hu_prim
  -- Step 2: Now `u ∈ W_prim = N^1_sm ∩ P^{2m}(X)` is orthogonal to ALL of `W_prim`, hence `u = 0`!
  obtain ⟨K_sub, hK_eq, hcompl⟩ := pullbackKernel_isHodgeSubstructure_and_compl hm e
  let u_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier := ⟨u, hu_prim'⟩
  have hu_W : u_p ∈ (coniveauOnePrimitiveHodgeSubstructure (m := m) e).toSubmodule := hu
  have hu_K : u_p ∈ K_sub.toSubmodule := by
    rw [hK_eq, mem_pullbackKernel_iff_ortho_smoothConiveauOne]
    intro w hw; rw [pva_middlePairing_symm]; exact hu_orth w hw
  have h0_sub := (Submodule.disjoint_def.mp hcompl.disjoint) u_p hu_W hu_K
  exact congrArg (primToCohom (m := m) e) h0_sub

/-- `smoothProjective_middlePairing` is nondegenerate on `T_{tr}(X)`! -/
theorem pureTranscendental_nondeg {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    let T_amb : Submodule ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
      (pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e)
    ∀ u ∈ T_amb, (∀ v ∈ T_amb,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v = 0) → u = 0 := by
  intro T_amb u hu hu_orth
  rcases hu with ⟨t, htT, rfl⟩
  let P_prim := smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)
  obtain ⟨T_sub, hT_eq, _, _⟩ := pureTranscendentalKernel_isHodgeSubstructure_and_compl hm e
  obtain ⟨Tperp, hTperp_eq, hcompl⟩ := pva_polarization_orthogonal_hodgeSubstructure P_prim T_sub
  have ht_Tsub : t ∈ T_sub.toSubmodule := hT_eq.symm ▸ htT
  have ht_Tperp : t ∈ Tperp.toSubmodule := by
    rw [hTperp_eq, LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hwT
    dsimp only [P_prim]
    rw [pva_primitivePolarization_form_eq, pva_middlePairing_symm]
    have h0 := hu_orth (primToCohom (m := m) e w) ⟨w, hT_eq ▸ hwT, rfl⟩
    rw [h0, mul_zero]
  have ht0 := (Submodule.disjoint_def.mp hcompl.disjoint) t ht_Tsub ht_Tperp
  exact congrArg (primToCohom (m := m) e) ht0

/-- Canonical orthogonal projector `Π_M ∈ H^{4m}(X × X, ℚ)` onto ANY subspace `M ≤ H^{2m}(X, ℚ)`
on which `smoothProjective_middlePairing` is nondegenerate. -/
def nondegMiddleProjector {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (M : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)))
    (hNondeg : ∀ u ∈ M, (∀ v ∈ M,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v = 0) → u = 0) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  let hData := nondegMiddleOrthoBasisData M hNondeg
  let n := hData.choose
  let b := hData.choose_spec.choose
  ∑ i : Fin n,
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val)⁻¹ •
      externalProdClass toSpecX (b i).val (b i).val

/-- **Total Smooth-Coniveau-1 Projector `Π_{N^1_{tot}}(e) ∈ H^{4m}(X × X, ℚ)`**:
orthogonal projector onto ALL of `smoothConiveauOneMiddleSubspace m toSpecX` (including `im(L)`). -/
def totalConiveauOneProjector {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  nondegMiddleProjector (smoothConiveauOneMiddleSubspace m toSpecX)
    (smoothConiveauOne_nondeg hm e)

/-- **Purely Transcendental Pullback-Kernel Projector `Π_{T_{tr}}(e) ∈ H^{4m}(X × X, ℚ)`**:
orthogonal projector onto `T_{tr}(X)` — captures ALL of `H^{2m, 0}(X) ⊕ H^{0, 2m}(X)` and kills
every middle Hodge class! -/
def pureTranscendentalProjector {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)) :=
  nondegMiddleProjector
    ((pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e))
    (pureTranscendental_nondeg hm e)

/-- Helper: general action properties of `nondegMiddleProjector`. -/
private lemma pva_nondegProjector_action {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (M : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)))
    (hNondeg : ∀ u ∈ M, (∀ v ∈ M,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v = 0) → u = 0) :
    (∀ u ∈ M, correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) (nondegMiddleProjector M hNondeg) u = u) ∧
    (∀ α, (∀ v ∈ M, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α v = 0) →
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) (nondegMiddleProjector M hNondeg) α = 0) := by
  let hData := nondegMiddleOrthoBasisData M hNondeg
  let n := hData.choose
  let b := hData.choose_spec.choose
  have hact : ∀ α, correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (nondegMiddleProjector M hNondeg) α =
      ∑ i : Fin n,
        (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α (b i).val /
          smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val) •
          (b i).val := fun α ↦ by
    dsimp only [nondegMiddleProjector]
    rw [pva_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [correspondenceAction_smul, LinearMap.smul_apply,
      externalProdClass_correspondenceAction, smul_smul, div_eq_inv_mul]
  refine ⟨fun u hu ↦ ?_, fun α hα ↦ ?_⟩
  · rw [hact u]
    have hspan := hData.choose_spec.choose_spec.2.2 ⟨u, hu⟩
    have hval := congrArg M.subtype hspan
    rw [map_sum] at hval
    change u = _ at hval
    conv_rhs => rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.coe_subtype]
  · rw [hact α]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hα (b i).val (b i).prop, zero_div, zero_smul]

/-- Helper: syntactic action wrapper for `totalConiveauOneProjector`. -/
private lemma pva_totalConiveauOneProjector_action {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    (∀ u ∈ smoothConiveauOneMiddleSubspace m toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (totalConiveauOneProjector hm e) u = u) ∧
    (∀ α, (∀ v ∈ smoothConiveauOneMiddleSubspace m toSpecX,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α v = 0) →
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (totalConiveauOneProjector hm e) α = 0) :=
  pva_nondegProjector_action (smoothConiveauOneMiddleSubspace m toSpecX)
    (smoothConiveauOne_nondeg hm e)

/-- Helper: syntactic action wrapper for `pureTranscendentalProjector`. -/
private lemma pva_pureTranscendentalProjector_action {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    let T_amb : Submodule ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
      (pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e)
    (∀ u ∈ T_amb,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (pureTranscendentalProjector hm e) u = u) ∧
    (∀ α, (∀ v ∈ T_amb, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α v = 0) →
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (pureTranscendentalProjector hm e) α = 0) :=
  pva_nondegProjector_action
    ((pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e))
    (pureTranscendental_nondeg hm e)

/-- **UNCONDITIONAL REALIZABILITY OF `Π_{N^1_{tot}}` IN `rightLowerDimCorrSubmodule`**:
On EVERY irreducible `2m`-fold (`m ≥ 2`), the TOTAL smooth coniveau-1 projector `Π_{N^1_{tot}}`
is unconditionally realized by an explicit `Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX`! -/
theorem totalConiveauOneProjector_realizable {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ∃ Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (totalConiveauOneProjector hm e) := by
  let hData := nondegMiddleOrthoBasisData (smoothConiveauOneMiddleSubspace m toSpecX)
    (smoothConiveauOne_nondeg hm e)
  let n := hData.choose
  let b := hData.choose_spec.choose
  choose Γ_of hΓ_mem hΓ_act using fun i : Fin n ↦
    externalProdClass_rightRealizable_of_mem_smoothConiveauOne (m := m) (b i).val (b i).prop
  let Γ_tot := ∑ i : Fin n,
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) (b i).val (b i).val)⁻¹ • Γ_of i
  refine ⟨Γ_tot, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hΓ_mem i), ?_⟩
  dsimp only [Γ_tot, totalConiveauOneProjector, nondegMiddleProjector]
  rw [pva_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega),
    pva_correspondenceAction_sum (d := 2 * m) (toSpecX := toSpecX) (by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [correspondenceAction_smul, correspondenceAction_smul]
  exact congrArg (_ • ·) (hΓ_act i)

/-- **3-WAY CANONICAL DIAGONAL ACTION DECOMPOSITION
(`diagonal_action_eq_coniveauOne_add_transcendental_add_phantom`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), the diagonal action
on `H^{2m}(X, ℚ)` splits canonically and orthogonally into:
$$[\Delta_X]_* \;=\; (\Pi_{N^1_{\mathrm{tot}}})_* \;+\; (\Pi_{T_{\mathrm{tr}}})_*
  \;+\; (\Pi_{\mathrm{Phantom}})_*!!$$ -/
theorem diagonal_action_eq_coniveauOne_add_transcendental_add_phantom {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (diagonalClass toSpecX) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (totalConiveauOneProjector hm e) +
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (pureTranscendentalProjector hm e) +
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) := by
  let T_amb : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    (pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e)
  have hN1_act := pva_totalConiveauOneProjector_action hm e
  have hT_act := pva_pureTranscendentalProjector_action hm e
  obtain ⟨K_sub, hK_eq, hK_compl⟩ := pullbackKernel_isHodgeSubstructure_and_compl hm e
  obtain ⟨T_sub, hT_eq, _, hT_sup⟩ := pureTranscendentalKernel_isHodgeSubstructure_and_compl hm e
  have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply LinearMap.ext; intro α
  rw [diagonalClass_correspondenceAction_eq_id (d := 2 * m) (by omega),
    LinearMap.add_apply, LinearMap.add_apply]
  -- Split `α = n + t + p` with `n ∈ N^1_sm`, `t ∈ T_amb`, `p ∈ Phantom_{2m}`!
  obtain ⟨β, hα_prim⟩ := pva_middle_lefschetz_decomp hm e α
  let Lβ := cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (e.canonicalLefschetzStep (m - 1) β)
  have hLβ_mem : Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
    pva_lefschetzStep_mem_smoothConiveauOne hm e β
  let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier := ⟨α - Lβ, hα_prim⟩
  have hmem_WK : α_p ∈ (coniveauOnePrimitiveHodgeSubstructure (m := m) e).toSubmodule ⊔
      K_sub.toSubmodule := by rw [hK_compl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem_WK with ⟨w, hwW, k, hkK, hwk⟩
  have hk_mem : k ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule ⊔
      T_sub.toSubmodule := by rw [hT_sup, ← hK_eq]; exact hkK
  rcases Submodule.mem_sup.mp hk_mem with ⟨p, hpPh, t, htT, hpt⟩
  let n_val : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    Lβ + primToCohom (m := m) e w
  have hn_mem : n_val ∈ smoothConiveauOneMiddleSubspace m toSpecX :=
    Submodule.add_mem _ hLβ_mem hwW
  let t_val : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    primToCohom (m := m) e t
  have ht_mem : t_val ∈ T_amb := ⟨t, hT_eq ▸ htT, rfl⟩
  let p_sub : primitiveMiddleHodgeSubspace (m := m) e :=
    ⟨primToCohom (m := m) e p, p.prop, hpPh.1⟩
  have hp_mem : p_sub ∈ primitivePhantomSubspace (m := m) e := hpPh.2
  have hα_split : α = n_val + (t_val + p_sub.val) := by
    have h1 : α - Lβ = primToCohom (m := m) e w + primToCohom (m := m) e k := by
      have := congrArg (primToCohom (m := m) e) hwk.symm
      rwa [map_add] at this
    have h2 : primToCohom (m := m) e k = primToCohom (m := m) e p + primToCohom (m := m) e t := by
      have := congrArg (primToCohom (m := m) e) hpt.symm
      rwa [map_add] at this
    have h3 : α = Lβ + (primToCohom (m := m) e w +
        (primToCohom (m := m) e p + primToCohom (m := m) e t)) := by
      have : α = Lβ + (α - Lβ) := (add_sub_cancel Lβ α).symm
      rw [this, h1, h2]
    dsimp only [n_val, t_val, p_sub]
    rw [h3]; abel
  -- Mutual orthogonality of `n_val`, `t_val`, `p_sub`:
  have ht_ortho_N1 : ∀ v ∈ smoothConiveauOneMiddleSubspace m toSpecX,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) t_val v = 0 := by
    intro v hv
    rw [pva_middlePairing_symm]
    exact (mem_pullbackKernel_iff_ortho_smoothConiveauOne e t).mp (hT_eq ▸ htT).1 v hv
  have hp_ortho_N1 : ∀ v ∈ smoothConiveauOneMiddleSubspace m toSpecX,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) p_sub.val v = 0 := by
    intro v hv
    rw [pva_middlePairing_symm]
    exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e p_sub).mp hp_mem v hv
  have hn_ortho_T : ∀ v ∈ T_amb,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) n_val v = 0 := by
    rintro _ ⟨t', ht', rfl⟩
    exact (mem_pullbackKernel_iff_ortho_smoothConiveauOne e t').mp ht'.1 n_val hn_mem
  have hp_ortho_T : ∀ v ∈ T_amb,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) p_sub.val v = 0 := by
    rintro _ ⟨t', ht', rfl⟩
    have h0 := ht'.2 p hpPh
    rw [pva_primitivePolarization_form_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsign_ne
  have hn_ortho_Ph : ∀ v ∈ primitivePhantomSubspace (m := m) e,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) n_val v.val = 0 :=
    fun v hv ↦ (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e v).mp hv n_val hn_mem
  have ht_ortho_Ph : ∀ v ∈ primitivePhantomSubspace (m := m) e,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) t_val v.val = 0 := by
    intro v hv
    let v_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier := ⟨v.val, v.prop.1⟩
    have hv' : v_p ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule := ⟨v.prop.2, hv⟩
    have h0 := (hT_eq ▸ htT).2 v_p hv'
    rw [pva_primitivePolarization_form_eq, pva_middlePairing_symm] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsign_ne
  -- Evaluate each of the 3 projectors on `α = n_val + (t_val + p_sub.val)`:
  have h1 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (totalConiveauOneProjector hm e) α = n_val := by
    rw [hα_split, map_add _ n_val (t_val + p_sub.val), map_add _ t_val p_sub.val,
      hN1_act.1 n_val hn_mem, hN1_act.2 t_val ht_ortho_N1, hN1_act.2 p_sub.val hp_ortho_N1,
      add_zero, add_zero]
  have h2 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (pureTranscendentalProjector hm e) α = t_val := by
    rw [hα_split, map_add _ n_val (t_val + p_sub.val), map_add _ t_val p_sub.val,
      hT_act.2 n_val hn_ortho_T, hT_act.1 t_val ht_mem, hT_act.2 p_sub.val hp_ortho_T,
      zero_add, add_zero]
  have h3 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) α = p_sub.val := by
    rw [hα_split, map_add _ n_val (t_val + p_sub.val), map_add _ t_val p_sub.val]
    have hPh_n : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega)
        (primitivePhantomProjector (m := m) e) n_val = 0 :=
      subspaceOrthoProjector_action_of_ortho e (primitivePhantomSubspace (m := m) e) hn_ortho_Ph
    have hPh_t : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega)
        (primitivePhantomProjector (m := m) e) t_val = 0 :=
      subspaceOrthoProjector_action_of_ortho e (primitivePhantomSubspace (m := m) e) ht_ortho_Ph
    have hPh_p : correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega)
        (primitivePhantomProjector (m := m) e) p_sub.val = p_sub.val :=
      subspaceOrthoProjector_action_of_mem e (primitivePhantomSubspace (m := m) e) hp_mem
    rw [hPh_n, hPh_t, hPh_p, zero_add, zero_add]
  rw [h1, h2, h3, hα_split]
  abel

/-- **BREAKING THE `H^{2m, 0} ≠ 0` BARRIER**
(`transcendentalSubtractedDiagonal_kills_topHolomorphic`):
Unlike `[Δ_X]`, the transcendental-subtracted diagonal `[Δ_X] - Π_{T_{tr}}(e)` **UNCONDITIONALLY
ANNIHILATES `H^{2m, 0}(X)`** on EVERY irreducible smooth projective `2m`-fold (`m ≥ 2`), EVEN WHEN
`H^{2m, 0}(X) ≠ 0`! -/
theorem transcendentalSubtractedDiagonal_kills_topHolomorphic {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    {x : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))}
    (hx : x ∈ (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
      (toSpecC := toSpecX) (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ)) :
    LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (diagonalClass toSpecX - pureTranscendentalProjector hm e)) x = 0 := by
  let T_amb : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :=
    (pureTranscendentalKernelSubspace (m := m) e).map (primToCohom (m := m) e)
  have hT_act := pva_pureTranscendentalProjector_action hm e
  have hx_T : x ∈ complexifySubmodule T_amb :=
    topHolomorphic_mem_complexify_pureTranscendentalKernel hm e hx
  -- On every `z ∈ complexifySubmodule T_amb`, `(Π_{T_{tr}})_{*, ℂ} z = z`!
  have hT_fix : ∀ z ∈ complexifySubmodule T_amb,
      LinearMap.baseChange ℂ
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (pureTranscendentalProjector hm e)) z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨v, hv, rfl⟩
      rw [complexificationMap_apply, LinearMap.baseChange_tmul, hT_act.1 v hv]
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, ha]
  have hsub : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m))
      (diagonalClass toSpecX - pureTranscendentalProjector hm e) =
      LinearMap.id - correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) (pureTranscendentalProjector hm e) := by
    apply LinearMap.ext; intro α
    rw [sub_eq_add_neg, correspondenceAction_add,
      ← neg_one_smul ℚ (pureTranscendentalProjector hm e),
      correspondenceAction_smul, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul,
      diagonalClass_correspondenceAction_eq_id (d := 2 * m) (by omega), LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_add_neg]
  rw [hsub]
  have hbc_sub : ∀ (f g : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)
      →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m))
      (z : Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
        (2 * m))),
      LinearMap.baseChange ℂ (f - g) z =
        LinearMap.baseChange ℂ f z - LinearMap.baseChange ℂ g z := by
    intro f g z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.sub_apply, TensorProduct.tmul_sub]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
  rw [hbc_sub, LinearMap.baseChange_id, LinearMap.id_apply, hT_fix x hx_T, sub_self]

/-- **EXACT MODIFIED-DIAGONAL EQUIVALENCE BEYOND `H^{2m, 0}`
(`transcendentalSubtractedDiagonal_split_iff_phantom_zero`)**:
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`), REGARDLESS of whether
`H^{2m, 0}(X) = 0` or `H^{2m, 0}(X) ≠ 0`:
`[Δ_X] - Π_{T_{tr}}(e)` agrees in correspondence action on `H^{2m}(X, ℚ)` with some split
lower-dimensional correspondence `Γ ∈ Left_{< 2m} ⊔ Right_{< 2m}` **IF AND ONLY IF**
`(Π_{Phantom}(e))_* = 0`! -/
theorem transcendentalSubtractedDiagonal_split_iff_phantom_zero {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    (∃ Γ ∈ leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
        rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (diagonalClass toSpecX - pureTranscendentalProjector hm e)) ↔
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0 := by
  have hsub_act : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m))
      (diagonalClass toSpecX - pureTranscendentalProjector hm e) =
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (totalConiveauOneProjector hm e) +
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) := by
    apply LinearMap.ext; intro α
    have hdiag := congrArg (fun f ↦ f α)
      (diagonal_action_eq_coniveauOne_add_transcendental_add_phantom hm e)
    rw [sub_eq_add_neg, correspondenceAction_add,
      ← neg_one_smul ℚ (pureTranscendentalProjector hm e),
      correspondenceAction_smul, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul,
      hdiag, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
    abel
  constructor
  · rintro ⟨Γ, hΓ_mem, hΓ_eq⟩
    rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
    -- Prove every `γ ∈ Phantom_{2m}(X, e)` satisfies `γ = 0`!
    have hkill_ph : ∀ γ : primitiveMiddleHodgeSubspace (m := m) e,
        γ ∈ primitivePhantomSubspace (m := m) e → γ.val = 0 := by
      intro γ hγ_ph
      rcases Submodule.mem_sup.mp hΓ_mem with ⟨Γ_L, hΓ_L, Γ_R, hΓ_R, rfl⟩
      have hkill_all : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ]
          (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ), d_Z < 2 * m →
          smoothProjective_pullback (d₁ := d_Z) (d₂ := 2 * m) f hf (2 * m) γ.val = 0 := by
        intro Z d_Z toSpecZ _ _ f hf hd_lt
        by_cases hlo : m ≤ d_Z
        · exact hγ_ph Z d_Z toSpecZ f hf hlo hd_lt
        · have _ : Subsingleton (RationalSingularCohomology
              (TopCat.of (ComplexPoints toSpecZ)) (2 * m)) :=
            smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_Z)
              (toSpecC := toSpecZ) (by omega)
          exact Subsingleton.elim _ _
      have hL0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) Γ_L γ.val = 0 :=
        leftLowerDimCorr_action_eq_zero (d := 2 * m) (k := 2 * m) (by omega) hΓ_L hkill_all
      have hR0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
            Γ_R γ.val) γ.val = 0 :=
        (mem_primitivePhantomSubspace_iff_ortho_all_rightLowerDimCorr e γ).mp hγ_ph Γ_R hΓ_R γ.val
      have hN1_act := pva_totalConiveauOneProjector_action hm e
      have hN1_0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) (totalConiveauOneProjector hm e) γ.val = 0 :=
        hN1_act.2 γ.val fun v hv ↦ by
          rw [pva_middlePairing_symm]
          exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e γ).mp hγ_ph v hv
      have hPh_id : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) γ.val = γ.val :=
        subspaceOrthoProjector_action_of_mem e (primitivePhantomSubspace (m := m) e) hγ_ph
      have hΓ_γ : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
          (by omega : 2 * m ≤ 2 * (2 * m)) (Γ_L + Γ_R) γ.val = γ.val := by
        rw [hΓ_eq, hsub_act, LinearMap.add_apply, hN1_0, hPh_id, zero_add]
      have hself0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ.val γ.val =
          0 := by
        have h1 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
            (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
              (Γ_L + Γ_R) γ.val) γ.val =
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) γ.val γ.val :=
          congrArg (fun x ↦ smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) x γ.val)
            hΓ_γ
        rw [← h1, correspondenceAction_add, LinearMap.add_apply, hL0, zero_add]
        exact hR0
      exact (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e γ.prop.1 γ.prop.2).mpr
        hself0
    rw [hkill_ph a ha, hkill_ph b hb]
  · intro hPh0
    obtain ⟨Γ, hΓ_R, hΓ_act⟩ := totalConiveauOneProjector_realizable hm e
    refine ⟨Γ, Submodule.mem_sup_right hΓ_R, ?_⟩
    rw [hsub_act, hPh0, add_zero, hΓ_act]

end PullbackKernelAndTranscendentalDiagonal

-- === SECTION 2: X × X Self-Lift (α ⊠ α), Correspondence Pairing, and Dominant-Support Rigidity ===

section ProductSelfLiftAndSupportRigidity

/-- **EXACT CORRESPONDENCE-PAIRING BRIDGE (`correspondence_pairing_externalProd_eq`)**:
For **EVERY** correspondence `Γ ∈ H^{4m}(X × X, ℚ)` and **EVERY** `u, v ∈ H^{2m}(X, ℚ)`, the
Poincaré pairing on `X × X` between `Γ` and `u ⊠ v` equals `⟨Γ_* u, v⟩_X`:
$$\langle \Gamma, u \boxtimes v \rangle_{X \times X} \;=\; \langle \Gamma_* u, v \rangle_X!$$ -/
theorem correspondence_pairing_externalProd_eq {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)))
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX)
        (cohomCast (by omega : 2 * (2 * m) + 2 * (2 * m) = 2 * (2 * m + 2 * m))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX)))
            (2 * (2 * m)) (2 * (2 * m)) Γ (externalProdClass (m := m) toSpecX u v))) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ u) v := by
  let toSpecXX := fiberProdToSpecC toSpecX toSpecX
  let u₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdFst toSpecX toSpecX) (fiberProdFst_comm toSpecX toSpecX) (2 * m) u
  let v₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) (2 * m) v
  rw [pva_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
    correspondenceAction_poincare_pairing (d := 2 * m) (k := 2 * m) (by omega)]
  congr 1
  -- Rewrite LHS `Γ ⌣ (u₁ ⌣ v₂)` to `(u₁ ⌣ Γ) ⌣ v₂` via even cup commutativity + associativity!
  have hcast_r : ∀ {a b : ℕ} (hab : a = b) (hsum : 2 * (2 * m) + b = 2 * (2 * m + 2 * m))
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) a),
      cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
        (2 * (2 * m)) b Γ (cohomCast hab z)) =
      cohomCast (by omega : 2 * (2 * m) + a = 2 * (2 * m + 2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) (2 * (2 * m)) a Γ z) := by
    rintro a _ rfl hsum z; rfl
  dsimp only [externalProdClass]
  rw [hcast_r]
  have hassoc := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := toSpecXX) Γ u₁ v₂
  have h1 := congrArg (cohomCast (by omega :
    2 * (2 * m) + (2 * m + 2 * m) = 2 * (2 * m + 2 * m))) hassoc.symm
  rw [cohomCast_comp] at h1
  rw [h1]
  have hcomm := smoothProjective_cup_comm (d := 2 * m + 2 * m) (toSpecC := toSpecXX) Γ u₁
  have hev : Even (2 * (2 * m) * (2 * m)) := ⟨(2 * m) * (2 * m), by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  rw [← hcomm]
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
          (fiberProdSnd toSpecX toSpecX) (fiberProdSnd_comm toSpecX toSpecX) a z) := by
    rintro a _ rfl z; rfl
  rw [hpb_cast (by omega : 2 * m = 2 * (2 * m) - 2 * m)]
  have hcast_both : ∀ {a b : ℕ} (ha : 2 * m + 2 * (2 * m) = a) (hb : 2 * m = b)
      (hsum : a + b = 2 * (2 * m + 2 * m))
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m + 2 * (2 * m)))
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m)),
      cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) a b
        (cohomCast ha x) (cohomCast hb y)) =
      cohomCast (by omega : (2 * m + 2 * (2 * m)) + 2 * m = 2 * (2 * m + 2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
          (2 * m + 2 * (2 * m)) (2 * m) x y) := by
    rintro _ _ rfl rfl hsum x y; rfl
  have hcast_r2 : ∀ {b : ℕ} (hb : 2 * m = b)
      (hsum : (2 * m + 2 * (2 * m)) + b = 2 * (2 * m + 2 * m))
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m + 2 * (2 * m)))
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m)),
      cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
        (2 * m + 2 * (2 * m)) b x (cohomCast hb y)) =
      cohomCast (by omega : (2 * m + 2 * (2 * m)) + 2 * m = 2 * (2 * m + 2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
          (2 * m + 2 * (2 * m)) (2 * m) x y) := by
    rintro _ rfl hsum x y; rfl
  have hcast_l : ∀ {a : ℕ} (ha : 2 * m + 2 * (2 * m) = a)
      (hsum : a + 2 * m = 2 * (2 * m + 2 * m))
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m + 2 * (2 * m)))
      (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXX)) (2 * m)),
      cohomCast hsum (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX)) a (2 * m)
        (cohomCast ha x) y) =
      cohomCast (by omega : (2 * m + 2 * (2 * m)) + 2 * m = 2 * (2 * m + 2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecXX))
          (2 * m + 2 * (2 * m)) (2 * m) x y) := by
    rintro _ rfl hsum x y; rfl
  rw [hcast_l, hcast_r2]

/-- **ORTHOGONALITY OF `α ⊠ α` TO ALL SPLIT LOWER-DIM CORRESPONDENCES (`Left ⊔ Right`)**:
For EVERY `α ∈ Phantom_{2m}(X, e)` and EVERY `Γ ∈ Left_{< 2m} ⊔ Right_{< 2m}`,
`⟨Γ, α ⊠ α⟩_{X × X} = 0` AND `⟨Γ_* α, α⟩_X = 0`! -/
theorem phantom_selfExternalProd_ortho_left_sup_right {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))}
    (hΓ : Γ ∈ leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
      rightLowerDimCorrSubmodule (d := 2 * m) toSpecX) :
    smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX)
        (cohomCast (by omega : 2 * (2 * m) + 2 * (2 * m) = 2 * (2 * m + 2 * m))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX)))
            (2 * (2 * m)) (2 * (2 * m)) Γ (externalProdClass (m := m) toSpecX α.val α.val))) =
      0 := by
  rw [correspondence_pairing_externalProd_eq]
  rcases Submodule.mem_sup.mp hΓ with ⟨Γ_L, hΓ_L, Γ_R, hΓ_R, rfl⟩
  have hkill_all : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      (f : Z ⟶ X) (hf : f ≫ toSpecX = toSpecZ), d_Z < 2 * m →
      smoothProjective_pullback (d₁ := d_Z) (d₂ := 2 * m) f hf (2 * m) α.val = 0 := by
    intro Z d_Z toSpecZ _ _ f hf hd_lt
    by_cases hlo : m ≤ d_Z
    · exact hα Z d_Z toSpecZ f hf hlo hd_lt
    · have _ : Subsingleton (RationalSingularCohomology
          (TopCat.of (ComplexPoints toSpecZ)) (2 * m)) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_Z)
          (toSpecC := toSpecZ) (by omega)
      exact Subsingleton.elim _ _
  have hL0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) Γ_L α.val = 0 :=
    leftLowerDimCorr_action_eq_zero (d := 2 * m) (k := 2 * m) (by omega) hΓ_L hkill_all
  have hR0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        Γ_R α.val) α.val = 0 :=
    (mem_primitivePhantomSubspace_iff_ortho_all_rightLowerDimCorr e α).mp hα Γ_R hΓ_R α.val
  rw [correspondenceAction_add, LinearMap.add_apply, hL0, zero_add]
  exact hR0

/-- **DIRECT KILLING LEMMA**: If ANY split correspondence `Γ ∈ Left_{< 2m} ⊔ Right_{< 2m}` has
`⟨Γ_* α, α⟩_X ≠ 0` on a phantom class `α ∈ Phantom_{2m}(X, e)`, then `False`! -/
theorem phantom_eq_zero_of_split_corr_pairing_ne_zero {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m)))
    (hΓ : Γ ∈ leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
      rightLowerDimCorrSubmodule (d := 2 * m) toSpecX)
    (hne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        Γ α.val) α.val ≠ 0) : False := by
  have h0 := phantom_selfExternalProd_ortho_left_sup_right e hα hΓ
  rw [correspondence_pairing_externalProd_eq] at h0
  exact hne h0

/-- **EXACT DIAGONAL PULLBACK OF `u ⊠ v`**: `Δ_X^*(u ⊠ v) = u ⌣ v ∈ H^{4m}(X, ℚ)`! -/
theorem fiberProdDiag_pullback_externalProd {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
        (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX) (2 * (2 * m))
        (externalProdClass (m := m) toSpecX u v) =
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) u v) := by
  let Δ := fiberProdDiag toSpecX
  have hΔ := fiberProdDiag_comm toSpecX
  let π₁ := fiberProdFst toSpecX toSpecX
  have hπ₁ := fiberProdFst_comm toSpecX toSpecX
  let π₂ := fiberProdSnd toSpecX toSpecX
  have hπ₂ := fiberProdSnd_comm toSpecX toSpecX
  dsimp only [externalProdClass]
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) a),
      smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) Δ hΔ b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) Δ hΔ a z) := by
    rintro a _ rfl z; rfl
  rw [hpb_cast, smoothProjective_pullback_cup (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) Δ hΔ (2 * m)
    (2 * m)]
  rw [← smoothProjective_pullback_comp (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (d₃ := 2 * m)
      Δ hΔ π₁ hπ₁ (by rw [Category.assoc, hπ₁, hΔ]) (2 * m) u,
    smoothProjective_pullback_congr (fiberProdDiag_fst toSpecX)
      (by rw [Category.assoc, hπ₁, hΔ]) (Category.id_comp toSpecX) (2 * m),
    smoothProjective_pullback_id,
    ← smoothProjective_pullback_comp (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (d₃ := 2 * m)
      Δ hΔ π₂ hπ₂ (by rw [Category.assoc, hπ₂, hΔ]) (2 * m) v,
    smoothProjective_pullback_congr (fiberProdDiag_snd toSpecX)
      (by rw [Category.assoc, hπ₂, hΔ]) (Category.id_comp toSpecX) (2 * m),
    smoothProjective_pullback_id]

/-- **`α ⊠ α` IS NEVER A PHANTOM CLASS ON `X × X` (DETECTED BY THE DIAGONAL `Δ_X` WITH POSITIVE
SELF-INTERSECTION `⟨α, α⟩_X^2 > 0`)**:
For ANY nonzero `α ∈ Phantom_{2m}(X, e)`:
1. `Δ_X^*(α ⊠ α) ≠ 0` (`traceTop_X(Δ_X^*(α ⊠ α)) = ⟨α, α⟩_X ≠ 0`),
2. `⟨[Δ_X], α ⊠ α⟩_{X × X} = ⟨α, α⟩_X ≠ 0`,
3. `0 < ⟨α ⊠ α, α ⊠ α⟩_{X × X} = ⟨α, α⟩_X ^ 2`! -/
theorem phantom_selfExternalProd_detected_by_diagonal_and_pos {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e} (hα_ne : α ≠ 0) :
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
        (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX) (2 * (2 * m))
        (externalProdClass (m := m) toSpecX α.val α.val) ≠ 0 ∧
    smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX)
        (cohomCast (by omega : 2 * (2 * m) + 2 * (2 * m) = 2 * (2 * m + 2 * m))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX)))
            (2 * (2 * m)) (2 * (2 * m))
            (diagonalClass toSpecX) (externalProdClass (m := m) toSpecX α.val α.val))) ≠ 0 ∧
    0 < smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX)
        (cohomCast (by omega : 2 * (2 * m) + 2 * (2 * m) = 2 * (2 * m + 2 * m))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX)))
            (2 * (2 * m)) (2 * (2 * m))
            (externalProdClass (m := m) toSpecX α.val α.val)
            (externalProdClass (m := m) toSpecX α.val α.val))) := by
  have hval_ne : α.val ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext h0)
  have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val ≠ 0 :=
    fun h0 ↦ hval_ne ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1
      α.prop.2).mpr h0)
  refine ⟨?_, ?_, ?_⟩
  · intro hpb0
    rw [fiberProdDiag_pullback_externalProd] at hpb0
    apply hself_ne
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ = 0
    rw [hpb0, map_zero]
  · rw [correspondence_pairing_externalProd_eq,
      diagonalClass_correspondenceAction_eq_id (d := 2 * m) (by omega)]
    exact hself_ne
  · rw [correspondence_pairing_externalProd_eq, externalProdClass_correspondenceAction (m := m),
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_self_pos.mpr hself_ne

end ProductSelfLiftAndSupportRigidity

-- === SECTION 3: Dominant Morphism and Blow-Up Rigidity ===

section DominantMorphismAndBlowUpRigidity

/-- **Functoriality of `Phantom_{2m}` Under Equal-Dimension Morphisms**:
For EVERY smooth projective morphism `h : W^{2m} ⟶ X^{2m}` between irreducible `2m`-folds
(`m ≥ 2`), `h^*` maps every phantom class `α ∈ Phantom_{2m}(X, e_X)` into a genuine primitive
phantom class `h^* α ∈ Phantom_{2m}(W, e_W)` (with respect to ANY embedding `e_W` of `W`)! -/
theorem pullback_mem_phantom_of_eq_dim {W X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace W]
    (eW : ProjectiveEmbedding toSpecW) (eX : ProjectiveEmbedding toSpecX)
    (h : W ⟶ X) (hh : h ≫ toSpecX = toSpecW)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) :
    ∃ hα_mem : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val ∈
        primitiveMiddleHodgeSubspace (m := m) eW,
      (⟨smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val, hα_mem⟩ :
        primitiveMiddleHodgeSubspace (m := m) eW) ∈ primitivePhantomSubspace (m := m) eW := by
  have hkill_W : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ W) (hf : f ≫ toSpecW = toSpecY), m ≤ d_Y → d_Y < 2 * m →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val) = 0 := by
    intro Y d_Y toSpecY _ _ f hf hlo hhi
    rw [← smoothProjective_pullback_comp (d₁ := d_Y) (d₂ := 2 * m) (d₃ := 2 * m) f hf h hh
      (by rw [Category.assoc, hh, hf]) (2 * m) α.val]
    exact hα Y d_Y toSpecY (f ≫ h) (by rw [Category.assoc, hh, hf]) hlo hhi
  -- Primitivity on `W` follows automatically via Bertini section of `eW`!
  have hprim_W : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val ∈
      smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eW (le_rfl : 2 * m ≤ 2 * m) := by
    have hbert : ∀ (d : ℕ) (hd : d = (2 * m - 1) + 1) [SmoothOfRelativeDimension d toSpecW]
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) d),
        (∀ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
          [SmoothOfRelativeDimension (2 * m - 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
          (i : Y ⟶ W) (hi : i ≫ toSpecW = toSpecY),
          smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := d) i hi d u = 0) →
        u ∈ smoothProjective_rationalPrimitiveSubspace (d := d) eW (le_rfl : d ≤ d) := by
      rintro _ rfl _ u hu
      obtain ⟨Y_b, i_b, _, _, _, hi_b_fund⟩ :=
        exists_smooth_hyperplane_section_bertini (d' := 2 * m - 1) (toSpecC := toSpecW) eW
      exact bertini_pullback_zero_implies_primitive (d' := 2 * m - 1) (by omega) eW i_b rfl
        hi_b_fund (hu Y_b (i_b ≫ toSpecW) i_b rfl)
    exact hbert (2 * m) (by omega) _ fun Y toSpecY _ _ i hi ↦
      hkill_W Y (2 * m - 1) toSpecY i hi (by omega) (by omega)
  have hhdg_W : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecW) m).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * m) (d₂ := 2 * m) h hh m α.prop.2
  exact ⟨⟨hprim_W, hhdg_W⟩, hkill_W⟩

/-- **Exact Self-Intersection Scaling Under Degree-`d` Morphisms**:
If `h : W^{2m} ⟶ X^{2m}` satisfies `h_*(1_W) = d • 1_X` (`d : ℚ`, covering EVERY blow-up `d = 1`
and EVERY dominant finite cover of degree `d`), then for EVERY `α ∈ H^{2m}(X, ℚ)`:
$$\langle h^* \alpha, h^* \alpha \rangle_W \;=\; d \cdot \langle \alpha, \alpha \rangle_X!$$ -/
theorem pullback_middleSelfPairing_eq_mul_of_pushforward_unit {W X : Scheme.{u}} {m : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (h : W ⟶ X) (hh : h ≫ toSpecX = toSpecW) (d : ℚ)
    (hdeg : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
      (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      d • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecW)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α) =
      d * smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α α := by
  -- Step 1: Projection formula gives `h_*(h^* α) = h_*(1_W) ⌣ α = d • α`!
  have hpush : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
      (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m ≤ 2 * (2 * m)) rfl
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α) = d • α := by
    have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * m) (d₂ := 2 * m)
      (k₁ := 0) (k₂ := 0) (m := 2 * m) h hh (by omega) (by omega) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) α
    rw [hdeg, map_smul, LinearMap.smul_apply] at hproj
    have h1 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecW)) 0 (2 * m)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α) =
        cohomCast (by omega : 2 * m = 0 + 2 * m)
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α) := by
      have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecW)) (2 * m)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α)
      have hb := congrArg (cohomCast (by omega : 2 * m = 0 + 2 * m)) h0
      rw [cohomCast_comp] at hb; exact hb
    rw [h1] at hproj
    have hback := congrArg (cohomCast (by omega : 0 + 2 * m = 2 * m)) hproj
    rw [map_smul, rationalSingularCupProduct_one_left] at hback
    have hcast_p : ∀ {a b : ℕ} (ha : a = 2 * m) (hb : b = 2 * m)
        (h1a : a ≤ 2 * (2 * m)) (h2b : b ≤ 2 * (2 * m))
        (hdeg' : 2 * (2 * m) - a = 2 * (2 * m) - b)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) a),
        cohomCast hb (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
          h1a h2b hdeg' u) =
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
          (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m ≤ 2 * (2 * m)) rfl
          (cohomCast ha u) := by
      rintro _ _ rfl rfl h1a h2b hdeg' u; rfl
    rw [hcast_p (by omega) (by omega), cohomCast_comp] at hback
    exact hback
  -- Step 2: Adjunction `⟨h^* α, h^* α⟩_W = ⟨h_*(h^* α), α⟩_X = ⟨d • α, α⟩_X`!
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh a z) := by
    rintro a _ rfl z; rfl
  have hadj := smoothProjective_gysinPushforward_pairing (d₁ := 2 * m) (d₂ := 2 * m) h hh
    (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m ≤ 2 * (2 * m)) rfl
    (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α)
    (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) α)
  rw [hpush, hpb_cast, cohomCast_comp,
    ← pva_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecX),
    map_smul, LinearMap.smul_apply, smul_eq_mul] at hadj
  rw [pva_middlePairing_eq_rationalPoincarePairing (m := m) (toSpecX := toSpecW)]
  exact hadj.symm

/-- **DOMINANT-MORPHISM & BLOW-UP RIGIDITY (`phantom_pullback_injective_of_dominant`)**:
For EVERY dominant morphism / blow-up / finite cover `h : W^{2m} ⟶ X^{2m}` (`h_*(1_W) = d • 1_X`,
`d ≠ 0`), a nonzero phantom class `α ∈ Phantom_{2m}(X, e_X)` ALWAYS pulls back to a NONZERO phantom
class `h^* α ≠ 0` on `W`! Thus NO blow-up (e.g. blowing up the base locus of a Lefschetz pencil)
and NO finite cover can annihilate a phantom class! -/
theorem phantom_pullback_injective_of_dominant {W X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace W]
    (eW : ProjectiveEmbedding toSpecW) (eX : ProjectiveEmbedding toSpecX)
    (h : W ⟶ X) (hh : h ≫ toSpecX = toSpecW) (d : ℚ) (hd : d ≠ 0)
    (hdeg : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
      (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      d • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) (hα_ne : α ≠ 0) :
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val ≠ 0 ∧
    ∃ hmem : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val ∈
        primitiveMiddleHodgeSubspace (m := m) eW,
      (⟨smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val, hmem⟩ :
        primitiveMiddleHodgeSubspace (m := m) eW) ∈ primitivePhantomSubspace (m := m) eW := by
  refine ⟨?_, pullback_mem_phantom_of_eq_dim hm eW eX h hh hα⟩
  intro hpb0
  have hscale := pullback_middleSelfPairing_eq_mul_of_pushforward_unit h hh d hdeg α.val
  rw [hpb0, map_zero] at hscale
  have hself0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val = 0 :=
    (mul_eq_zero.mp hscale.symm).resolve_left hd
  exact hα_ne (Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX α.prop.1 α.prop.2).mpr hself0))

/-- **UNCONDITIONAL VANISHING OF `Π_{Phantom}` FOR DOMINATED VARIETIES
(`phantomProjector_zero_of_dominated_by_phantom_free` &
`phantomProjector_zero_of_dominated_by_diagonalDecomp`)**:
If an irreducible `2m`-fold `X` (`m ≥ 2`) is dominated (`h_*(1_W) = d • 1_X`, `d ≠ 0`) by ANY
irreducible `2m`-fold `W` whose phantom projector vanishes — in particular by ANY `W^{2m}` with
`HasCohomologicalDiagonalDecomposition` — then `(Π_{Phantom}(e_X))_* = 0` holds UNCONDITIONALLY! -/
theorem phantomProjector_zero_of_dominated_by_phantom_free {W X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace W] [IrreducibleSpace X]
    (eW : ProjectiveEmbedding toSpecW) (eX : ProjectiveEmbedding toSpecX)
    (h : W ⟶ X) (hh : h ≫ toSpecX = toSpecW) (d : ℚ) (hd : d ≠ 0)
    (hdeg : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
      (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      d • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (hW : correspondenceAction (d := 2 * m) (toSpecX := toSpecW) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) eW) = 0) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) eX) = 0 := by
  have hsubW : Subsingleton (primitivePhantomSubspace (m := m) eW) :=
    (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm eW).2.mp hW
  rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm eX).2]
  have hkill : ∀ α : primitiveMiddleHodgeSubspace (m := m) eX,
      α ∈ primitivePhantomSubspace (m := m) eX → α = 0 := by
    intro α hα
    by_contra hne
    obtain ⟨hpb_ne, hmem, hphW⟩ :=
      phantom_pullback_injective_of_dominant hm eW eX h hh d hd hdeg hα hne
    have h0 : (⟨⟨smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) h hh (2 * m) α.val, hmem⟩,
        hphW⟩ : primitivePhantomSubspace (m := m) eW) = 0 := Subsingleton.elim _ _
    exact hpb_ne (congrArg (fun z : primitivePhantomSubspace (m := m) eW ↦ z.val.val) h0)
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (show a = b by rw [hkill a ha, hkill b hb])⟩

theorem phantomProjector_zero_of_dominated_by_diagonalDecomp {W X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecW] [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace W] [IrreducibleSpace X]
    (eW : ProjectiveEmbedding toSpecW) (eX : ProjectiveEmbedding toSpecX)
    (h : W ⟶ X) (hh : h ≫ toSpecX = toSpecW) (d : ℚ) (hd : d ≠ 0)
    (hdeg : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) h hh
      (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      d • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (hDiag : HasCohomologicalDiagonalDecomposition (d := 2 * m) toSpecW) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) eX) = 0 := by
  refine phantomProjector_zero_of_dominated_by_phantom_free hm eW eX h hh d hd hdeg ?_
  rw [← (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm eW).1,
    hasRightConiveauOneHodgeProjector_iff_noEvenDimPrimitivePhantom hm toSpecW eW]
  intro e' γ hγ_prim hγ_hdg hkill
  exact no_primitive_phantom_of_cohomologicalDiagonalDecomposition (m := m) e' hDiag
    hγ_prim hγ_hdg hkill

end DominantMorphismAndBlowUpRigidity

-- === SECTION 4: Minimal Missing Geometric/Analytic Frontier (Hironaka & Phantom-Algebraicity Separation) ===

section MinimalMissingGeometricFrontier

/-- **Hironaka Resolution of Middle-Dimensional Subvarieties (Known Classical Theorem, 1964)**:
Every irreducible codimension-`m` subvariety `η ∈ X` (`dim Z = m`) of a smooth projective `2m`-fold
`X / Spec ℂ` admits a smooth projective `m`-fold `f : Y^m ⟶ X^{2m}` and nonzero `d : ℚ` such that
`f_*(1_Y) = d • cl_m([η])`. -/
def HasSmoothResolutionOfMiddleCycles {X : Scheme.{u}} (m : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] : Prop :=
  ∀ (η : X) (hη : Order.coheight η = (m : ℕ∞)),
    ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      (_ : SmoothOfRelativeDimension m toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
      (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (d : ℚ),
      d ≠ 0 ∧
      smoothProjective_gysinPushforward (d₁ := m) (d₂ := 2 * m) f hi
        (Nat.zero_le (2 * m)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
        d • irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) η hη

/-- Under Hironaka resolution of middle-dimensional cycles (`m ≥ 1`), EVERY algebraic middle cycle
class lies inside `smoothConiveauOneMiddleSubspace m toSpecX`: `Alg^m(X) ≤ N^1_sm H^{2m}(X)`. -/
theorem algebraicClasses_le_smoothConiveauOne_of_hironaka {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (hRes : HasSmoothResolutionOfMiddleCycles m toSpecX) :
    canonicalAlgebraicClasses (2 * m) toSpecX m ≤ smoothConiveauOneMiddleSubspace m toSpecX := by
  classical
  rintro _ ⟨z, rfl⟩
  have _ : CompactSpace X := compactSpace_of_isProperToSpecC toSpecX
  have hfin : (Function.support fun η : X ↦
      if hη : Order.coheight η = (m : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) η hη
      else 0).Finite := by
    refine (algebraicCycle_support_finite_of_compact z.val).subset fun η hηs ↦ ?_
    intro h0
    rw [Function.mem_support] at hηs
    apply hηs
    by_cases hη : Order.coheight η = (m : ℕ∞)
    · simp only [hη, ↓reduceDIte, h0, zero_smul]
    · simp only [hη, ↓reduceDIte]
  change (finsum fun η : X ↦
      if hη : Order.coheight η = (m : ℕ∞) then
        (z.val η) • irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) η hη
      else 0) ∈ smoothConiveauOneMiddleSubspace m toSpecX
  rw [finsum_eq_sum _ hfin]
  refine Submodule.sum_mem _ fun η _ ↦ ?_
  split_ifs with hη
  · refine Submodule.smul_mem _ (z.val η) ?_
    obtain ⟨Y, toSpecY, hsmY, hprY, f, hi, d, hd_ne, hpush⟩ := hRes η hη
    have hmem_push : d • irreducibleCycleClass (d := 2 * m) (p := m) (toSpecC := toSpecX) η hη ∈
        smoothConiveauOneMiddleSubspace m toSpecX := by
      rw [← hpush]
      refine Submodule.subset_span
        ⟨Y, m, toSpecY, hsmY, hprY, f, hi, le_rfl, by omega,
          cohomCast (by omega : 0 = 2 * (m - m))
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))), ?_⟩
      have hcast_p : ∀ {a : ℕ} (ha : 0 = a) (ha_le : a ≤ 2 * m)
          (hdeg : 2 * m - a = 2 * (2 * m) - 2 * m)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 0),
          smoothProjective_gysinPushforward (d₁ := m) (d₂ := 2 * m) f hi ha_le
            (by omega : 2 * m ≤ 2 * (2 * m)) hdeg (cohomCast ha u) =
          smoothProjective_gysinPushforward (d₁ := m) (d₂ := 2 * m) f hi
            (Nat.zero_le (2 * m)) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) u := by
        rintro _ rfl ha_le hdeg u; rfl
      exact hcast_p (by omega) (by omega) (by omega) _
    have hsm := Submodule.smul_mem (smoothConiveauOneMiddleSubspace m toSpecX) d⁻¹ hmem_push
    rwa [inv_smul_smul₀ hd_ne] at hsm
  · exact Submodule.zero_mem _

/-- **EVERY NONZERO PHANTOM CLASS IS A GENUINE CLAY COUNTEREXAMPLE (UNDER HIRONAKA RESOLUTION)**:
Under `HasSmoothResolutionOfMiddleCycles m toSpecX` (`m ≥ 1`):
1. Every `α ∈ Phantom_{2m}(X, e)` is strictly Poincaré-orthogonal to ALL of `Alg^m(X)`,
2. `Alg^m(X) ∩ Phantom_{2m}(X, e) = ⊥` (no nonzero phantom class can be algebraic!),
3. `Nontrivial (Phantom_{2m}(X, e)) → ¬ SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m`! -/
theorem phantom_ortho_and_counterexample_of_hironaka {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (hRes : HasSmoothResolutionOfMiddleCycles m toSpecX) :
    (∀ α : primitiveMiddleHodgeSubspace (m := m) e, α ∈ primitivePhantomSubspace (m := m) e →
      ∀ β ∈ canonicalAlgebraicClasses (2 * m) toSpecX m,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) β α.val = 0) ∧
    (Nontrivial (primitivePhantomSubspace (m := m) e) →
      ¬ SatisfiesClayHodgeConjectureAt (2 * m) toSpecX m) := by
  have hle := algebraicClasses_le_smoothConiveauOne_of_hironaka hm hRes
  have hortho : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e →
      ∀ β ∈ canonicalAlgebraicClasses (2 * m) toSpecX m,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) β α.val = 0 :=
    fun α hα β hβ ↦
      (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e α).mp hα β (hle hβ)
  refine ⟨hortho, fun hnt hHC ↦ ?_⟩
  obtain ⟨⟨α, hα_ph⟩, hα_ne⟩ := @exists_ne _ hnt 0
  have hα_alg : α.val ∈ canonicalAlgebraicClasses (2 * m) toSpecX m := hHC α.val α.prop.2
  have hself0 := hortho α hα_ph α.val hα_alg
  have hval0 : α.val = 0 :=
    (primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1 α.prop.2).mpr hself0
  exact hα_ne (Subtype.ext (Subtype.ext hval0))

/-- **EXACT MINIMAL HODGE-CONIVEAU ISOLATION OF CORE OBSTRUCTION I
(`phantom_eq_zero_iff_no_pure_mm_substructure_in_pullbackKernel`)**:
On **EVERY** irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), `(Π_{Phantom}(e))_* = 0`
holds **IF AND ONLY IF** the smooth-pullback kernel `K(X)` (a genuine polarized rational Hodge
substructure of `P^{2m}(X)` carrying all of `H^{2m, 0}(X)` inside `T_{tr}(X)`) admits **NO**
nonzero rational Hodge substructure `M ≤ K(X)` purely of bidegree `(m, m)`
(i.e., `M_ℂ ≤ H^{m, m}`). -/
theorem phantom_eq_zero_iff_no_pure_mm_substructure_in_pullbackKernel {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0 ↔
      ∀ M : HodgeSubstructure
          (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
            (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure,
        M.toSubmodule ≤ pullbackKernelSubspace (m := m) e →
        complexifySubmodule M.toSubmodule ≤
          (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
            (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.hodgePiece (m : ℤ) →
        M.toSubmodule = ⊥ := by
  let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
    (le_rfl : 2 * m ≤ 2 * m)
  let Vp := P_sub.toPureHodgeStructure
  let subP : Vp.carrier →ₗ[ℚ]
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
        (2 * m)).carrier := P_sub.toSubmodule.subtype
  let ι : Complexification Vp.carrier →ₗ[ℂ]
      Complexification (smoothProjective_canonicalPureHodgeStructure (d := 2 * m)
        (toSpecC := toSpecX) (2 * m)).carrier := LinearMap.baseChange ℂ subP
  rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2]
  constructor
  · intro hsub M hM_K hM_mm
    rw [Submodule.eq_bot_iff]
    intro v hvM
    have hv_hdg : primToCohom (m := m) e v ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
          (toSpecC := toSpecX) m).hodgeClasses := by
      have h1 : complexificationMap Vp.carrier v ∈ Vp.hodgePiece (m : ℤ) :=
        hM_mm (complexificationMap_mem_complexifySubmodule hvM)
      change ι ((1 : ℂ) ⊗ₜ[ℚ] v) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).hodgePiece (m : ℤ) at h1
      dsimp only [ι] at h1
      rw [LinearMap.baseChange_tmul] at h1
      exact h1
    have hv_ph : (⟨primToCohom (m := m) e v, v.prop, hv_hdg⟩ :
        primitiveMiddleHodgeSubspace (m := m) e) ∈ primitivePhantomSubspace (m := m) e :=
      fun Y d_Y toSpecY _ _ f hi hlo hhi ↦ hM_K hvM Y d_Y toSpecY f hi hlo hhi
    have h0 : (⟨⟨primToCohom (m := m) e v, v.prop, hv_hdg⟩, hv_ph⟩ :
        primitivePhantomSubspace (m := m) e) = 0 := Subsingleton.elim _ _
    exact Subtype.ext (congrArg (fun z : primitivePhantomSubspace (m := m) e ↦ z.val.val) h0)
  · intro hno
    let M := phantomInPrimitiveHodgeSubstructure (m := m) e
    have hM_bot : M.toSubmodule = ⊥ := by
      refine hno M (fun v hv ↦ hv.2) ?_
      rw [complexifySubmodule, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change ι ((1 : ℂ) ⊗ₜ[ℚ] v) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).hodgePiece (m : ℤ)
      dsimp only [ι]; rw [LinearMap.baseChange_tmul]; exact hv.1
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
    let a_p : Vp.carrier := ⟨a.val, a.prop.1⟩
    let b_p : Vp.carrier := ⟨b.val, b.prop.1⟩
    have haM : a_p ∈ M.toSubmodule := ⟨a.prop.2, fun Y d_Y toSpecY _ _ f hi hlo hhi ↦
      ha Y d_Y toSpecY f hi hlo hhi⟩
    have hbM : b_p ∈ M.toSubmodule := ⟨b.prop.2, fun Y d_Y toSpecY _ _ f hi hlo hhi ↦
      hb Y d_Y toSpecY f hi hlo hhi⟩
    rw [hM_bot] at haM hbM
    have ha0 : a.val = 0 := congrArg (primToCohom (m := m) e) ((Submodule.mem_bot ℚ).mp haM)
    have hb0 : b.val = 0 := congrArg (primToCohom (m := m) e) ((Submodule.mem_bot ℚ).mp hbM)
    rw [ha0, hb0]

end MinimalMissingGeometricFrontier

end HodgeConjecture.Research
