/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ProductDiagonalAttack

/-!
# Phase 32: Hodge Idempotents, Large Monodromy, and Deformation / Specialization Rigidity
# (`MonodromyDeformationAttack`)

This standalone research module formalizes **Option 1** (**Branch B** attack:
`End_Hdg(K(X))`, large monodromy, and deformation / specialization rigidity) without touching
any of the Phase 27–31 files:

1. **Hodge Endomorphisms on `K(X)` and Self-Adjoint Idempotent Obstruction (`SECTION 1`)**:
   - Defines `HodgeEndomorphism V` on any pure `ℚ`-Hodge structure `V` (`ℚ`-linear maps whose
     complexification preserves all `H^{r, k - r}` pieces).
   - Explicitly constructs the orthogonal projection onto `Phantom_{2m}(X)` in the decomposition
     `K(X) = Phantom_{2m}(X) ⊕⊥ T_{tr}(X)` as `phantomKernelIdempotent` and proves it is a
     **self-adjoint idempotent Hodge endomorphism** on `K(X)`
     (`phantomKernelIdempotent_spec`).
   - **`phantomProjector_eq_zero_of_no_nontrivial_hodgeIdempotent_on_kernel`**:
     For **EVERY** irreducible `2m`-fold satisfying `T_{tr}(X) ≠ ⊥` (in particular with
     `H^{2m, 0}(X) ≠ 0`), if `K(X)` has no non-trivial self-adjoint Hodge idempotent (e.g., if
     `End_Hdg(K(X))` is a division algebra — `ℚ`, a CM field, or a quaternion division algebra),
     then **`(Π_{Phantom})_* = 0` is proved unconditionally**!
   - Combining with the Phase 29 domination theorem yields `(Π_{Phantom}(e_X))_* = 0` on every
     `X^{2m}` dominated by such a `W^{2m}`
     (`phantomProjector_eq_zero_of_dominated_by_no_hodgeIdempotent`).
2. **Large Monodromy and Fixed-Part Vanishing Theorems (`SECTION 2`)**:
   - `MonodromyRepOnKernel`: Linear polarization-preserving monodromy representation of a group `G`
     on `K(X)`.
   - **`phantomProjector_eq_zero_of_monodromy_fixes_phantom_and_no_fixed`**:
     Under the Deligne–André regime (`Phantom` classes are monodromy-invariant on a very general
     fiber, yet there is no non-zero `G`-invariant vector in `K(X)`), **`(Π_{Phantom})_* = 0`** and
     **`(Π_{Phantom}(e_X))_* = 0`** on every `X^{2m}` dominated by such a `W^{2m}` are proved
     unconditionally.
   - **`phantomProjector_eq_zero_of_irreducible_monodromy_on_kernel`**: If `K(X)` is an irreducible
     `G`-representation and `G` acts non-trivially on `K(X)` (`∃ g v, ρ g v ≠ v`), then every
     `G`-invariant phantom class is zero.
3. **Homological Fiber Deformation and Self-Intersection Preservation (`SECTION 3`)**:
   - `HomologousFiberPair`: Any two smooth projective `2m`-fold fibers `i_0 : X_0 ↪ 𝒳` and
     `i_s : X_s ↪ 𝒳` inside the same smooth projective `(2m + r)`-fold total space `𝒳` satisfying
     `(i_s)_*(1_{X_s}) = (i_0)_*(1_{X_0})`.
   - **`homologousFiber_selfPairing_eq`**: For every spreading global class `α̃ ∈ H^{2m}(𝒳, ℚ)`,
     the self-intersection is preserved exactly:
     `⟨i_s^* α̃, i_s^* α̃⟩_{X_s} = ⟨i_0^* α̃, i_0^* α̃⟩_{X_0}`!
   - **`homologousFiber_gysin_pairing_eq`**: For any `w_0 ∈ H^{2m}(X_0)`, `w_s ∈ H^{2m}(X_s)`, if
     `(i_0)_*(w_0) = (i_s)_*(w_s)`, then `⟨w_s, i_s^* α̃⟩_{X_s} = ⟨w_0, i_0^* α̃⟩_{X_0}`!
4. **Variational Specialization Transfer and Obstructed Cycle Dilemma (`SECTION 4`)**:
   - **`phantom_eq_zero_of_homologous_spread_to_coniveauOne_transfer`**: If a class
     `α ∈ Phantom_{2m}(X_0)` spreads to a fiber `X_s` via `α̃ ∈ H^{2m}(𝒳)` and a class
     `w_s ∈ N^1_sm H^{2m}(X_s)` detecting `i_s^* α̃` can be homologically transferred to a class
     `w_0 ∈ N^1_sm H^{2m}(X_0)` on `X_0` (`(i_0)_*(w_0) = (i_s)_*(w_s)`), then **`α = 0` is forced**!
   - **`phantom_forces_obstructed_coniveauOne_or_isolated_hodgeLocus`**: If a phantom class
     `α ≠ 0` can spread to any phantom-free fiber (`Phantom(X_s) = 0`), then it must generate a
     class `w_s ∈ N^1_sm H^{2m}(X_s)` on `X_s` that is **homologically obstructed from being
     transferred into `N^1_sm` on `X_0`** — precisely the open boundary of Grothendieck's
     Variational Hodge Conjecture!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === LOCAL HELPERS (Middle Pairing and Gysin Trace Reduction) ===

section LocalDeformationHelpers

private lemma mda_middlePairing_symm {X : Scheme.{u}} {m : ℕ}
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

private lemma mda_middlePairing_eq_rationalPoincarePairing {X : Scheme.{u}} {m : ℕ}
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

private lemma mda_cup_cohomCast_right {T : TopCat.{u}} {a b c : ℕ} (hbc : b = c)
    (x : RationalSingularCohomology T a) (y : RationalSingularCohomology T b) :
    rationalSingularCupProduct T a c x (cohomCast hbc y) =
      cohomCast (by omega : a + b = a + c) (rationalSingularCupProduct T a b x y) := by
  subst hbc; rfl

private lemma mda_primitivePolarization_form_eq {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (a b : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m)).toPureHodgeStructure.carrier) :
    (smoothProjective_primitivePolarization (d := 2 * m) e (le_rfl : 2 * m ≤ 2 * m)).form a b =
      (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (primToCohom e a) (primToCohom e b) := by
  change (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
    (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) *
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
  congr 2
  have haux : ∀ {s : ℕ} (hs : s = 0) (h1 : 2 * m + (2 * m + 2 * s) = 2 * (2 * m)),
      cohomCast h1
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * m) (2 * m + 2 * s)
            (primToCohom e a) (e.canonicalLefschetzPowGeneral (2 * m) s (primToCohom e b))) =
        cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m)
            (primToCohom e a) (primToCohom e b)) := by
    rintro _ rfl h1; rfl
  exact haux (Nat.sub_self (2 * m)) _

end LocalDeformationHelpers

-- === SECTION 1: Hodge Endomorphisms on K(X) and Self-Adjoint Idempotent Obstruction ===

section HodgeEndomorphismIdempotentObstruction

/-- **Hodge Endomorphism of a Pure `ℚ`-Hodge Structure (`HodgeEndomorphism V`)**:
a `ℚ`-linear endomorphism `toLinearMap : V_ℚ →ₗ[ℚ] V_ℚ` whose complexification preserves every
Hodge piece `H^{r, k - r}`. -/
structure HodgeEndomorphism {k : ℤ} (V : PureHodgeStructure.{u} k) where
  /-- Underlying `ℚ`-linear endomorphism `V_ℚ →ₗ[ℚ] V_ℚ`. -/
  toLinearMap : V.carrier →ₗ[ℚ] V.carrier
  /-- Complexification preserves every `(r, k - r)` Hodge piece. -/
  preserves_hodgePiece :
    ∀ (r : ℤ) (z : Complexification V.carrier),
      z ∈ V.hodgePiece r → LinearMap.baseChange ℂ toLinearMap z ∈ V.hodgePiece r

/-- **Hodge Endomorphism of a Submodule `K ≤ V` (`SubmoduleHodgeEndomorphism`)**:
a `ℚ`-linear endomorphism `φ : K →ₗ[ℚ] K` whose complexification (pushed into `V_ℂ`) preserves
every Hodge piece `V.hodgePiece r` intersected with `K_ℂ`. -/
structure SubmoduleHodgeEndomorphism {k : ℤ} {V : PureHodgeStructure.{u} k}
    (K : Submodule ℚ V.carrier) where
  /-- Underlying `ℚ`-linear endomorphism `K →ₗ[ℚ] K`. -/
  toLinearMap : K →ₗ[ℚ] K
  /-- Complexification respects every `(r, k - r)` Hodge piece inside `V_ℂ`. -/
  preserves_hodgePiece :
    ∀ (r : ℤ) (z : Complexification K),
      LinearMap.baseChange ℂ K.subtype z ∈ V.hodgePiece r →
      LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ toLinearMap z) ∈ V.hodgePiece r

/-- **Self-Adjoint Hodge Idempotent on `K(X)`**: a `SubmoduleHodgeEndomorphism` of
`pullbackKernelSubspace e` that is idempotent (`φ ∘ φ = φ`) and symmetric with respect to the
middle Poincaré pairing on `X`. -/
def IsSelfAdjointHodgeIdempotentOnKernel {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (φ : SubmoduleHodgeEndomorphism (pullbackKernelSubspace (m := m) e)) : Prop :=
  φ.toLinearMap.comp φ.toLinearMap = φ.toLinearMap ∧
  ∀ u v : pullbackKernelSubspace (m := m) e,
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e (φ.toLinearMap u).val) (primToCohom e v.val) =
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e u.val) (primToCohom e (φ.toLinearMap v).val)

/-- **EXISTENCE OF A NONTRIVIAL SELF-ADJOINT HODGE IDEMPOTENT FROM ANY NONZERO PHANTOM CLASS
(`exists_selfAdjointHodgeIdempotent_of_phantom`)**:
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`), the canonical orthogonal
splitting `K(X) = Phantom_{2m}(X) ⊕⊥ T_{tr}(X)` produces an EXPLICIT self-adjoint idempotent
Hodge endomorphism `p_Ph` of `K(X)` satisfying:
1. `p_Ph(u) = u` on `Phantom_{2m}(X)`,
2. `p_Ph(t) = 0` on `T_{tr}(X)`,
3. If `Phantom_{2m}(X) ≠ ⊥` and `T_{tr}(X) ≠ ⊥`, then `p_Ph ≠ 0` AND `p_Ph ≠ id`! -/
theorem exists_selfAdjointHodgeIdempotent_of_phantom {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) :
    ∃ φ : SubmoduleHodgeEndomorphism (pullbackKernelSubspace (m := m) e),
      IsSelfAdjointHodgeIdempotentOnKernel e φ ∧
      (∀ u : pullbackKernelSubspace (m := m) e,
        u.val ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule →
        φ.toLinearMap u = u) ∧
      (∀ t : pullbackKernelSubspace (m := m) e,
        t.val ∈ pureTranscendentalKernelSubspace (m := m) e →
        φ.toLinearMap t = 0) := by
  let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e (le_rfl)
  let Vp := P_sub.toPureHodgeStructure
  let K := pullbackKernelSubspace (m := m) e
  let Ph := (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule
  let T := pureTranscendentalKernelSubspace (m := m) e
  obtain ⟨T_sub, hT_eq, hDisj_PT, hSup_PT⟩ :=
    pureTranscendentalKernel_isHodgeSubstructure_and_compl hm e
  let PhK : Submodule ℚ K := Ph.comap K.subtype
  let TK : Submodule ℚ K := T.comap K.subtype
  have hCompl : IsCompl PhK TK := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxP hxT
      have h0 : x.val = 0 := (Submodule.disjoint_def.mp hDisj_PT) x.val hxP (hT_eq.symm ▸ hxT)
      exact Subtype.ext h0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx_sup : x.val ∈ Ph ⊔ T_sub.toSubmodule := by rw [hSup_PT]; exact x.prop
      rcases Submodule.mem_sup.mp hx_sup with ⟨a, haPh, b, hbT, hab⟩
      have haK : a ∈ K := haPh.2
      have hbK : b ∈ K := (hT_eq ▸ hbT).1
      have hsum : (⟨a, haK⟩ : K) + ⟨b, hbK⟩ = x := Subtype.ext hab
      rw [← hsum]
      exact Submodule.add_mem_sup (show (⟨a, haK⟩ : K) ∈ PhK from haPh)
        (show (⟨b, hbK⟩ : K) ∈ TK from by
          change b ∈ pureTranscendentalKernelSubspace e
          rw [← hT_eq]; exact hbT)
  let proj : K →ₗ[ℚ] K := PhK.subtype.comp (Submodule.projectionOnto PhK TK hCompl)
  have hproj_Ph : ∀ u : K, u.val ∈ Ph → proj u = u := fun u hu ↦ by
    change (Submodule.projectionOnto PhK TK hCompl u).val = u
    have h1 := Submodule.projectionOnto_apply_left hCompl (⟨u, hu⟩ : PhK)
    exact congrArg Subtype.val h1
  have hproj_T : ∀ t : K, t.val ∈ T → proj t = 0 := fun t ht ↦ by
    change (Submodule.projectionOnto PhK TK hCompl t).val = 0
    have h1 := Submodule.projectionOnto_apply_right hCompl (⟨t, ht⟩ : TK)
    rw [h1]; rfl
  have hproj_mem_Ph : ∀ u : K, (proj u).val ∈ Ph := fun u ↦
    (Submodule.projectionOnto PhK TK hCompl u).prop
  have hsub_mem_T : ∀ u : K, (u - proj u).val ∈ T := fun u ↦ by
    have hsplit : u ∈ PhK ⊔ TK := by rw [hCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsplit with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, hproj_Ph a ha, hproj_T b hb, add_zero, add_sub_cancel_left]
    exact hb
  -- Step 1: Helper images of `proj` and `id - proj` on all `w : Complexification K`.
  have hmem_PhC_all : ∀ w : Complexification K,
      LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj w) ∈ Vp.hodgePiece (m : ℤ) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c u =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Submodule.coe_subtype]
      have hu_hdg := (hproj_mem_Ph u).1
      have htm : c ⊗ₜ[ℚ] (proj u).val = c • ((1 : ℂ) ⊗ₜ[ℚ] (proj u).val) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htm]
      refine Submodule.smul_mem _ c ?_
      let subP : Vp.carrier →ₗ[ℚ]
          (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
            (2 * m)).carrier := P_sub.toSubmodule.subtype
      change LinearMap.baseChange ℂ subP ((1 : ℂ) ⊗ₜ[ℚ] (proj u).val) ∈
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).hodgePiece (m : ℤ)
      rw [LinearMap.baseChange_tmul]
      exact hu_hdg
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  have hmem_TC_all : ∀ w : Complexification K,
      LinearMap.baseChange ℂ K.subtype (w - LinearMap.baseChange ℂ proj w) ∈
        complexifySubmodule T_sub.toSubmodule := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c u =>
      rw [map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Submodule.coe_subtype, ← TensorProduct.tmul_sub]
      have hsm : c ⊗ₜ[ℚ] (u.val - (proj u).val) =
          c • complexificationMap Vp.carrier (u - proj u).val := by
        rw [complexificationMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [hsm]
      exact Submodule.smul_mem _ c
        (complexificationMap_mem_complexifySubmodule (hT_eq.symm ▸ hsub_mem_T u))
    | add a b ha hb =>
      have hsplit : a + b - LinearMap.baseChange ℂ proj (a + b) =
          (a - LinearMap.baseChange ℂ proj a) + (b - LinearMap.baseChange ℂ proj b) := by
        rw [map_add]; abel
      rw [hsplit, map_add]
      exact Submodule.add_mem _ ha hb
  have hinPh_all : ∀ w : Complexification K,
      LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj w) ∈
        complexifySubmodule Ph := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c u =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Submodule.coe_subtype]
      have hsm : c ⊗ₜ[ℚ] (proj u).val = c • complexificationMap Vp.carrier (proj u).val := by
        rw [complexificationMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ c
        (complexificationMap_mem_complexifySubmodule (hproj_mem_Ph u))
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  -- Step 2: `proj` preserves every Hodge piece `Vp.hodgePiece r`!
  have hpres : ∀ (r : ℤ) (z : Complexification K),
      LinearMap.baseChange ℂ K.subtype z ∈ Vp.hodgePiece r →
      LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z) ∈ Vp.hodgePiece r := by
    intro r z hz
    have hmem_PhC := hmem_PhC_all z
    by_cases hrm : r = (m : ℤ)
    · subst hrm; exact hmem_PhC
    · have hmem_TC := hmem_TC_all z
      have hdecomp_m : (DirectSum.decompose Vp.hodgePiece
          (LinearMap.baseChange ℂ K.subtype (z - LinearMap.baseChange ℂ proj z)) (m : ℤ) :
          Complexification Vp.carrier) =
          -(LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z)) := by
        rw [map_sub]
        change (DirectSum.decomposeLinearEquiv Vp.hodgePiece
          (LinearMap.baseChange ℂ K.subtype z -
            LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z)) (m : ℤ) :
          Complexification Vp.carrier) = _
        rw [map_sub, DFinsupp.sub_apply, Submodule.coe_sub]
        have hz_m : (DirectSum.decompose Vp.hodgePiece (LinearMap.baseChange ℂ K.subtype z)
            (m : ℤ) : Complexification Vp.carrier) = 0 := by
          rw [DirectSum.decompose_of_mem Vp.hodgePiece hz]
          have h0 := DirectSum.of_eq_of_ne (β := fun i ↦ Vp.hodgePiece i) r (m : ℤ)
            ⟨LinearMap.baseChange ℂ K.subtype z, hz⟩ (Ne.symm hrm)
          rw [h0]; rfl
        have hph_m : (DirectSum.decompose Vp.hodgePiece
            (LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z)) (m : ℤ) :
            Complexification Vp.carrier) =
            LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z) := by
          rw [DirectSum.decompose_of_mem Vp.hodgePiece hmem_PhC]; simp
        change (DirectSum.decompose Vp.hodgePiece (LinearMap.baseChange ℂ K.subtype z) (m : ℤ) :
            Complexification Vp.carrier) -
          (DirectSum.decompose Vp.hodgePiece
            (LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z)) (m : ℤ) :
            Complexification Vp.carrier) = _
        rw [hz_m, hph_m, zero_sub]
      have hinT : LinearMap.baseChange ℂ K.subtype (LinearMap.baseChange ℂ proj z) ∈
          complexifySubmodule T_sub.toSubmodule := by
        have h1 := T_sub.hodge_decomp _ hmem_TC (m : ℤ)
        rw [hdecomp_m] at h1
        simpa using Submodule.neg_mem _ h1
      have hinPh := hinPh_all z
      have hdisjC : Disjoint (complexifySubmodule Ph) (complexifySubmodule T_sub.toSubmodule) := by
        rw [Submodule.disjoint_def]
        intro w hwP hwT
        rw [mem_complexifySubmodule_iff_forall_retract] at hwP hwT
        have hzero_ret : ∀ π : ℂ →ₗ[ℚ] ℚ, complexificationRetract π w = 0 := fun π ↦
          (Submodule.disjoint_def.mp hDisj_PT) _ (hwP π) (hwT π)
        have hbot : complexifySubmodule (⊥ : Submodule ℚ Vp.carrier) = ⊥ := by
          apply le_antisymm
          · rw [complexifySubmodule, Submodule.span_le]
            rintro _ ⟨v, hv, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_bot] at hv; subst hv; simp
          · exact bot_le
        have hw_bot : w ∈ complexifySubmodule (⊥ : Submodule ℚ Vp.carrier) := by
          rw [mem_complexifySubmodule_iff_forall_retract]
          intro π; rw [hzero_ret π]; exact Submodule.zero_mem _
        rw [hbot, Submodule.mem_bot] at hw_bot
        exact hw_bot
      have h0 := (Submodule.disjoint_def.mp hdisjC) _ hinPh hinT
      rw [h0]
      exact Submodule.zero_mem _
  let φ : SubmoduleHodgeEndomorphism K := ⟨proj, hpres⟩
  refine ⟨φ, ⟨?_, ?_⟩, hproj_Ph, hproj_T⟩
  · apply LinearMap.ext; intro u
    exact hproj_Ph (proj u) (hproj_mem_Ph u)
  · intro u v
    have hsign_ne : (-1 : ℚ) ^ ((2 * m) * (2 * m - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hortho_PT : ∀ (a b : Vp.carrier), a ∈ Ph → b ∈ T →
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (primToCohom e a) (primToCohom e b) = 0 := by
      intro a b ha hb
      have h0 := hb.2 a ha
      rw [mda_primitivePolarization_form_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_left hsign_ne
    have hv_split : v.val = (proj v).val + (v - proj v).val := by simp
    have hu_split : u.val = (proj u).val + (u - proj u).val := by simp
    have h1 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (primToCohom e (proj u).val) (primToCohom e v.val) =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (primToCohom e (proj u).val) (primToCohom e (proj v).val) := by
      conv_lhs => rw [hv_split, map_add]
      rw [map_add, hortho_PT _ _ (hproj_mem_Ph u) (hsub_mem_T v), add_zero]
    have h2 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (primToCohom e u.val) (primToCohom e (proj v).val) =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
          (primToCohom e (proj u).val) (primToCohom e (proj v).val) := by
      conv_lhs => rw [hu_split, map_add]
      rw [map_add, LinearMap.add_apply, mda_middlePairing_symm (primToCohom e (u - proj u).val),
        hortho_PT _ _ (hproj_mem_Ph v) (hsub_mem_T u), add_zero]
    exact h1.trans h2.symm

/-- **UNCONDITIONAL VANISHING WHEN `End_Hdg(K(X))` HAS NO NONTRIVIAL SELF-ADJOINT IDEMPOTENT
(`phantomProjector_eq_zero_of_no_nontrivial_hodgeIdempotent_on_kernel`)**:
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`) with `T_{tr}(X) ≠ ⊥` (in
particular, EVERY `2m`-fold with `H^{2m, 0}(X) ≠ 0`!), if every self-adjoint idempotent Hodge
endomorphism of `K(X)` is `0` or `id` (e.g., `End_Hdg(K(X))` is a division algebra: `ℚ`, CM field,
or division quaternion algebra!), then **`(Π_{Phantom}(e))_* = 0` UNCONDITIONALLY**! -/
theorem phantomProjector_eq_zero_of_no_nontrivial_hodgeIdempotent_on_kernel {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hT_ne : ∃ t ∈ pureTranscendentalKernelSubspace (m := m) e, t ≠ 0)
    (hNoIdem : ∀ φ : SubmoduleHodgeEndomorphism (pullbackKernelSubspace (m := m) e),
      IsSelfAdjointHodgeIdempotentOnKernel e φ →
      φ.toLinearMap = 0 ∨ φ.toLinearMap = LinearMap.id) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 := by
  obtain ⟨φ, hSA, hPh, hT⟩ := exists_selfAdjointHodgeIdempotent_of_phantom hm e
  obtain ⟨t, htT, ht_ne⟩ := hT_ne
  have hφ0 : φ.toLinearMap = 0 := by
    rcases hNoIdem φ hSA with h0 | hid
    · exact h0
    · exfalso
      have h1 := hT ⟨t, htT.1⟩ htT
      rw [hid, LinearMap.id_apply] at h1
      exact ht_ne (congrArg Subtype.val h1)
  rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2]
  have hkill : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e → α = 0 := by
    intro α hα
    let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl)).toPureHodgeStructure.carrier := ⟨α.val, α.prop.1⟩
    have hαK : α_p ∈ pullbackKernelSubspace (m := m) e := hα
    have hαPh : α_p ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule :=
      ⟨α.prop.2, hα⟩
    have h1 := hPh ⟨α_p, hαK⟩ hαPh
    rw [hφ0, LinearMap.zero_apply] at h1
    exact Subtype.ext (congrArg (fun z : pullbackKernelSubspace (m := m) e ↦
      primToCohom e z.val) h1.symm)
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (show a = b by rw [hkill a ha, hkill b hb])⟩

/-- **DOMINATED-VARIETY COROLLARY (`phantomProjector_eq_zero_of_dominated_by_no_hodgeIdempotent`)**:
If an irreducible `2m`-fold `X` (`m ≥ 2`) is dominated (`h_*(1_W) = d • 1_X, d ≠ 0`) by ANY `W^{2m}`
with `H^{2m, 0}(W) ≠ 0` and no nontrivial self-adjoint Hodge idempotent on `K(W)`, then
**`(Π_{Phantom}(e_X))_* = 0` holds UNCONDITIONALLY on `X`**! -/
theorem phantomProjector_eq_zero_of_dominated_by_no_hodgeIdempotent {W X : Scheme.{u}} {m : ℕ}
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
    (hTopW : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecW)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥)
    (hNoIdemW : ∀ φ : SubmoduleHodgeEndomorphism (pullbackKernelSubspace (m := m) eW),
      IsSelfAdjointHodgeIdempotentOnKernel eW φ →
      φ.toLinearMap = 0 ∨ φ.toLinearMap = LinearMap.id) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) eX) = 0 :=
  phantomProjector_zero_of_dominated_by_phantom_free hm eW eX h hh d hd hdeg
    (phantomProjector_eq_zero_of_no_nontrivial_hodgeIdempotent_on_kernel hm eW
      (pureTranscendental_nontrivial_of_topHolomorphic_ne_bot hm eW hTopW) hNoIdemW)

end HodgeEndomorphismIdempotentObstruction

-- === SECTION 2: Large Monodromy and Fixed-Part Vanishing Theorems ===

section BigMonodromyVanishing

/-- **Orthogonal Monodromy Representation on `K(X)` (`MonodromyRepOnKernel`)**:
models a group `G` (e.g., `π₁(S, s₀)` of a smooth projective family `𝒳 → S`, or the connected
monodromy group `(Γ̄)^∘`) acting linearly on `K(X)` preserving the middle Poincaré pairing. -/
structure MonodromyRepOnKernel (G : Type*) [Group G] {X : Scheme.{u}} (m : ℕ)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) where
  /-- Action `ρ(g) : K(X) →ₗ[ℚ] K(X)` for each `g : G`. -/
  act : G → (pullbackKernelSubspace (m := m) e →ₗ[ℚ] pullbackKernelSubspace (m := m) e)
  /-- Multiplicativity `ρ(g₁ * g₂) = ρ(g₁) ∘ ρ(g₂)`. -/
  act_mul : ∀ g₁ g₂, act (g₁ * g₂) = (act g₁).comp (act g₂)
  /-- Identity `ρ(1) = id`. -/
  act_one : act 1 = LinearMap.id
  /-- Preserves the middle Poincaré pairing on `K(X)`. -/
  isometry : ∀ g u v,
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e (act g u).val) (primToCohom e (act g v).val) =
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
      (primToCohom e u.val) (primToCohom e v.val)

/-- Monodromy-fixed subspace `K(X)^G := { u ∈ K(X) | ∀ g : G, ρ(g) u = u }`. -/
def MonodromyRepOnKernel.fixedSubspace {G : Type*} [Group G] {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {e : ProjectiveEmbedding toSpecX}
    (ρ : MonodromyRepOnKernel G m e) : Submodule ℚ (pullbackKernelSubspace (m := m) e) where
  carrier := { u | ∀ g : G, ρ.act g u = u }
  add_mem' := fun {a b} ha hb g ↦ by rw [map_add, ha g, hb g]
  zero_mem' := fun g ↦ map_zero _
  smul_mem' := fun q {a} ha g ↦ by rw [map_smul, ha g]

/-- **BIG-MONODROMY FIXED-PART VANISHING
(`phantomProjector_eq_zero_of_monodromy_fixes_phantom_and_no_fixed`)**:
In the Deligne–André regime (every phantom class on `X` is fixed by the connected monodromy group
`G`, as holds automatically on every very general fiber of a family), if `K(X)^G = ⊥` (no nonzero
monodromy-invariant vector in `K(X)`), then **`(Π_{Phantom}(e))_* = 0` UNCONDITIONALLY**! -/
theorem phantomProjector_eq_zero_of_monodromy_fixes_phantom_and_no_fixed {G : Type*} [Group G]
    {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) (ρ : MonodromyRepOnKernel G m e)
    (hFixPh : ∀ u : pullbackKernelSubspace (m := m) e,
      u.val ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule →
      u ∈ ρ.fixedSubspace)
    (hNoFixed : ρ.fixedSubspace = ⊥) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 := by
  rw [(hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2]
  have hkill : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e → α = 0 := by
    intro α hα
    let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) e
        (le_rfl)).toPureHodgeStructure.carrier := ⟨α.val, α.prop.1⟩
    have hmem : (⟨α_p, hα⟩ : pullbackKernelSubspace (m := m) e) ∈ ρ.fixedSubspace :=
      hFixPh ⟨α_p, hα⟩ ⟨α.prop.2, hα⟩
    rw [hNoFixed, Submodule.mem_bot] at hmem
    exact Subtype.ext (congrArg (fun z : pullbackKernelSubspace (m := m) e ↦
      primToCohom e z.val) hmem)
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (show a = b by rw [hkill a ha, hkill b hb])⟩

/-- **IRREDUCIBLE NONTRIVIAL MONODROMY ON `K(X)` FORCES `K(X)^G = ⊥` AND `(Π_{Phantom})_* = 0`
(`phantomProjector_eq_zero_of_irreducible_monodromy_on_kernel`)**:
If `K(X)` is an irreducible `G`-representation and `G` acts nontrivially (`∃ g v, ρ g v ≠ v`),
then `K(X)^G = ⊥`, so every `G`-fixed phantom class vanishes and `(Π_{Phantom})_* = 0`! -/
theorem phantomProjector_eq_zero_of_irreducible_monodromy_on_kernel {G : Type*} [Group G]
    {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX) (ρ : MonodromyRepOnKernel G m e)
    (hNontriv : ∃ (g : G) (v : pullbackKernelSubspace (m := m) e), ρ.act g v ≠ v)
    (hIrred : ∀ W : Submodule ℚ (pullbackKernelSubspace (m := m) e),
      (∀ g : G, ∀ w ∈ W, ρ.act g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hFixPh : ∀ u : pullbackKernelSubspace (m := m) e,
      u.val ∈ (phantomInPrimitiveHodgeSubstructure (m := m) e).toSubmodule →
      u ∈ ρ.fixedSubspace) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 := by
  have hFix_inv : ∀ g : G, ∀ w ∈ ρ.fixedSubspace, ρ.act g w ∈ ρ.fixedSubspace :=
    fun g w hw g' ↦ by rw [hw g, hw g']
  have hFix_ne_top : ρ.fixedSubspace ≠ ⊤ := by
    obtain ⟨g, v, hne⟩ := hNontriv
    intro htop
    have hv : v ∈ ρ.fixedSubspace := by rw [htop]; trivial
    exact hne (hv g)
  have hNoFixed : ρ.fixedSubspace = ⊥ := (hIrred ρ.fixedSubspace hFix_inv).resolve_right hFix_ne_top
  exact phantomProjector_eq_zero_of_monodromy_fixes_phantom_and_no_fixed hm e ρ hFixPh hNoFixed

end BigMonodromyVanishing

-- === SECTION 3: Homological Fiber Deformation and Self-Intersection Preservation ===

section HomologousFiberDeformation

/-- **Homologous Smooth Projective Fiber Pair (`HomologousFiberPair`)**:
models two smooth projective `2m`-fold fibers `i_0 : X_0^{2m} ↪ 𝒳^{2m + r}` and
`i_s : X_s^{2m} ↪ 𝒳^{2m + r}` inside a common smooth projective total space `𝒳^{2m + r}` (e.g., a
smooth projective family `𝒳 → S^r` over a connected base `S^r`) whose fundamental classes coincide
in `H^{2r}(𝒳, ℚ)`: `(i_s)_*(1_{X_s}) = (i_0)_*(1_{X_0})`. -/
structure HomologousFiberPair {X₀ Xₛ : Scheme.{u}} (m r : ℕ)
    (toSpecX₀ : X₀ ⟶ SpecComplex.{u}) (toSpecXₛ : Xₛ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX₀] [IsProjectiveOverSpecC toSpecX₀]
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ] where
  /-- Total space `𝒳^{2m + r}` of the deformation family. -/
  TotalSpace : Scheme.{u}
  toSpecTotal : TotalSpace ⟶ SpecComplex.{u}
  [smoothTotal : SmoothOfRelativeDimension (2 * m + r) toSpecTotal]
  [projTotal : IsProjectiveOverSpecC toSpecTotal]
  /-- Inclusion of the base fiber `i_0 : X_0^{2m} ↪ 𝒳^{2m + r}`. -/
  incl₀ : X₀ ⟶ TotalSpace
  incl₀_comm : incl₀ ≫ toSpecTotal = toSpecX₀
  /-- Inclusion of the deformed / specialized fiber `i_s : X_s^{2m} ↪ 𝒳^{2m + r}`. -/
  inclₛ : Xₛ ⟶ TotalSpace
  inclₛ_comm : inclₛ ≫ toSpecTotal = toSpecXₛ
  /-- Homologous fibers in `H^{2r}(𝒳, ℚ)`: `(i_s)_*(1_{X_s}) = (i_0)_*(1_{X_0})`. -/
  fibers_homologous :
    smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) inclₛ inclₛ_comm
        (Nat.zero_le (2 * (2 * m))) (by omega : 2 * r ≤ 2 * (2 * m + r)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXₛ))) =
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) incl₀ incl₀_comm
        (Nat.zero_le (2 * (2 * m))) (by omega : 2 * r ≤ 2 * (2 * m + r)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX₀)))

attribute [instance] HomologousFiberPair.smoothTotal
attribute [instance] HomologousFiberPair.projTotal

/-- **EXACT DEFORMATION INVARIANCE OF MIDDLE SELF-INTERSECTION (`homologousFiber_selfPairing_eq`)**:
For **EVERY** homologous fiber pair `F` (`X_0, X_s ↪ 𝒳^{2m + r}`) and **EVERY** global cohomology
class `α̃ ∈ H^{2m}(𝒳, ℚ)`, the middle Poincaré self-pairing is **EXACTLY PRESERVED**:
$$\langle i_s^* \widetilde{\alpha},\; i_s^* \widetilde{\alpha} \rangle_{X_s} \;=\;
  \langle i_0^* \widetilde{\alpha},\; i_0^* \widetilde{\alpha} \rangle_{X_0}!$$ -/
theorem homologousFiber_selfPairing_eq {X₀ Xₛ : Scheme.{u}} {m r : ℕ}
    {toSpecX₀ : X₀ ⟶ SpecComplex.{u}} {toSpecXₛ : Xₛ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX₀] [IsProjectiveOverSpecC toSpecX₀]
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ]
    (F : HomologousFiberPair m r toSpecX₀ toSpecXₛ)
    (α_tot : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
          (2 * m) α_tot)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
          (2 * m) α_tot) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX₀)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
          (2 * m) α_tot)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
          (2 * m) α_tot) := by
  let sqα : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal))
      (2 * (2 * m + r) - 2 * r) :=
    cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m + r) - 2 * r)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints F.toSpecTotal)) (2 * m) (2 * m)
        α_tot α_tot)
  have hfiber : ∀ {W : Scheme.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension (2 * m) toSpecW] [IsProjectiveOverSpecC toSpecW]
      (i : W ⟶ F.TotalSpace) (hi : i ≫ F.toSpecTotal = toSpecW),
      smoothProjective_rationalPoincarePairing (d := 2 * m + r) (toSpecC := F.toSpecTotal)
          (by omega : 2 * r ≤ 2 * (2 * m + r))
          (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) i hi
            (Nat.zero_le (2 * (2 * m))) (by omega : 2 * r ≤ 2 * (2 * m + r)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))) sqα =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecW)
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m) α_tot)
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m) α_tot) := by
    intro W toSpecW _ _ i hi
    rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 * m) (d₂ := 2 * m + r) i hi
      (Nat.zero_le (2 * (2 * m))) (by omega : 2 * r ≤ 2 * (2 * m + r)) (by omega)]
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) a),
        smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi b (cohomCast hab z) =
          cohomCast hab (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi a z) := by
      rintro a _ rfl z; rfl
    dsimp only [sqα]
    rw [hpb_cast, smoothProjective_pullback_cup (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m)
      (2 * m)]
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecW) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecW) _
    congr 1
    rw [cohomCast_comp, mda_cup_cohomCast_right (by omega : 2 * m + 2 * m = 2 * (2 * m) - 0),
      cohomCast_comp]
    have h1 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecW))
      (2 * m + 2 * m)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecW)) (2 * m) (2 * m)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m) α_tot)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m) α_tot))
    have h2 := congrArg (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))) h1
    rw [cohomCast_comp] at h2
    exact h2
  rw [← hfiber F.inclₛ F.inclₛ_comm, ← hfiber F.incl₀ F.incl₀_comm, F.fibers_homologous]

/-- **HOMOLOGOUS CYCLE-TRANSFER PAIRING IDENTITY (`homologousFiber_gysin_pairing_eq`)**:
If `w_0 ∈ H^{2m}(X_0, ℚ)` and `w_s ∈ H^{2m}(X_s, ℚ)` push forward to the SAME cohomology class in
`H^{2m + 2r}(𝒳, ℚ)` (`(i_s)_*(w_s) = (i_0)_*(w_0)`), then for EVERY global class
`α_tot ∈ H^{2m}(𝒳, ℚ)`:
$$\langle w_s,\; i_s^* \alpha_{\mathrm{tot}} \rangle_{X_s} \;=\;
  \langle w_0,\; i_0^* \alpha_{\mathrm{tot}} \rangle_{X_0}!$$ -/
theorem homologousFiber_gysin_pairing_eq {X₀ Xₛ : Scheme.{u}} {m r : ℕ}
    {toSpecX₀ : X₀ ⟶ SpecComplex.{u}} {toSpecXₛ : Xₛ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX₀] [IsProjectiveOverSpecC toSpecX₀]
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ]
    (F : HomologousFiberPair m r toSpecX₀ toSpecXₛ)
    (w₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX₀)) (2 * m))
    (wₛ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * m))
    (hHom : smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
        (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r)) (by omega)
        wₛ =
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
        (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r)) (by omega)
        w₀)
    (α_tot : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) (2 * m)) :
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ) wₛ
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
          (2 * m) α_tot) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX₀) w₀
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
          (2 * m) α_tot) := by
  have hfiber : ∀ {W : Scheme.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension (2 * m) toSpecW] [IsProjectiveOverSpecC toSpecW]
      (i : W ⟶ F.TotalSpace) (hi : i ≫ F.toSpecTotal = toSpecW)
      (w : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) (2 * m)),
      smoothProjective_rationalPoincarePairing (d := 2 * m + r) (toSpecC := F.toSpecTotal)
          (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r))
          (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) i hi
            (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r))
            (by omega) w)
          (cohomCast (by omega : 2 * m = 2 * (2 * m + r) - (2 * m + 2 * r)) α_tot) =
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecW) w
          (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi (2 * m) α_tot) := by
    intro W toSpecW _ _ i hi w
    rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 * m) (d₂ := 2 * m + r) i hi
      (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r)) (by omega)]
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) a),
        smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi b (cohomCast hab z) =
          cohomCast hab (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) i hi a z) := by
      rintro a _ rfl z; rfl
    rw [hpb_cast, cohomCast_comp, mda_middlePairing_eq_rationalPoincarePairing]
  rw [← hfiber F.inclₛ F.inclₛ_comm wₛ, ← hfiber F.incl₀ F.incl₀_comm w₀, hHom]

end HomologousFiberDeformation

-- === SECTION 4: Variational Specialization Transfer and Obstructed Cycle Dilemma ===

section VariationalSpecializationObstruction

/-- **UNOBSTRUCTED CONIVEAU-1 TRANSFER KILLS PHANTOM CLASSES
(`phantom_eq_zero_of_homologous_spread_to_coniveauOne_transfer`)**:
If `α ∈ Phantom_{2m}(X_0, e_0)` spreads via `α_tot ∈ H^{2m}(𝒳, ℚ)` to another fiber `X_s` of a
`HomologousFiberPair F`, and ANY detecting class `w_s ∈ H^{2m}(X_s, ℚ)` pairing nontrivially with
`i_s^* α_tot` transfers homologously into `N^1_sm H^{2m}(X_0)` (`∃ w_0 ∈ N^1_sm H^{2m}(X_0)` with
`(i_s)_*(w_s) = (i_0)_*(w_0)`), then **`α = 0` UNCONDITIONALLY**! -/
theorem phantom_eq_zero_of_homologous_spread_to_coniveauOne_transfer {X₀ Xₛ : Scheme.{u}} {m r : ℕ}
    {toSpecX₀ : X₀ ⟶ SpecComplex.{u}} {toSpecXₛ : Xₛ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX₀] [IsProjectiveOverSpecC toSpecX₀]
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ]
    (e₀ : ProjectiveEmbedding toSpecX₀) (F : HomologousFiberPair m r toSpecX₀ toSpecXₛ)
    {α : primitiveMiddleHodgeSubspace (m := m) e₀}
    (hα : α ∈ primitivePhantomSubspace (m := m) e₀)
    (α_tot : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) (2 * m))
    (hSpread₀ : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
      (2 * m) α_tot = α.val)
    (wₛ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * m))
    (hDet : smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ) wₛ
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
        (2 * m) α_tot) ≠ 0)
    (hTransfer : ∃ w₀ ∈ smoothConiveauOneMiddleSubspace m toSpecX₀,
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
          (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r)) (by omega)
          wₛ =
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
          (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r)) (by omega)
          w₀) :
    α = 0 := by
  exfalso
  obtain ⟨w₀, hw₀_N1, hHom⟩ := hTransfer
  apply hDet
  rw [homologousFiber_gysin_pairing_eq F w₀ wₛ hHom α_tot, hSpread₀]
  exact (mem_primitivePhantomSubspace_iff_ortho_smoothConiveauOne e₀ α).mp hα w₀ hw₀_N1

/-- Private helper: every Lefschetz multiple `L β` lies in `N^1_sm H^{2m}(X)` via a smooth
Bertini hyperplane section `i_*(i^* β)`. -/
private lemma mda_lefschetzStep_mem_smoothConiveauOne {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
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
      rw [cohomCast_comp] at hback; exact hback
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

/-- Private helper: on a phantom-free irreducible `2m`-fold `X_s` (`(Π_{Phantom}(e_s))_* = 0`),
every middle Hodge class `α_s ∈ Hdg^m(X_s)` lies in `N^1_sm H^{2m}(X_s)`. -/
private lemma mda_hodgeClass_mem_smoothConiveauOne_of_phantomFree {Xₛ : Scheme.{u}}
    {m : ℕ} (hm : 2 ≤ m) {toSpecXₛ : Xₛ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ]
    [IrreducibleSpace Xₛ] (eₛ : ProjectiveEmbedding toSpecXₛ)
    {αₛ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * m)}
    (hHdg : αₛ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecXₛ) m).hodgeClasses)
    (hFreeₛ : correspondenceAction (d := 2 * m) (toSpecX := toSpecXₛ)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) eₛ) = 0) :
    αₛ ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ := by
  obtain ⟨K_sub, hK_eq, hK_compl⟩ := pullbackKernel_isHodgeSubstructure_and_compl hm eₛ
  obtain ⟨T_sub, hT_eq, _, hT_sup⟩ := pureTranscendentalKernel_isHodgeSubstructure_and_compl hm eₛ
  have hsubPh : Subsingleton (primitivePhantomSubspace (m := m) eₛ) :=
    (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm eₛ).2.mp hFreeₛ
  have hbij := smoothProjective_hardLefschetz_bijective (d := 2 * m) eₛ (k := 2 * (m - 1))
    (by omega : 2 * (m - 1) ≤ 2 * m)
  obtain ⟨β, hβ⟩ := hbij.2 (cohomCast (by omega : 2 * m + 2 =
      2 * (m - 1) + 2 * (2 * m - 2 * (m - 1))) (eₛ.canonicalLefschetzOpGeneral (2 * m) αₛ))
  let Lβ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * m) :=
    cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m) (eₛ.canonicalLefschetzStep (m - 1) β)
  have hLβ_N1 : Lβ ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ :=
    mda_lefschetzStep_mem_smoothConiveauOne hm eₛ β
  have hα_prim : αₛ - Lβ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eₛ (le_rfl) := by
    have hL_step : eₛ.canonicalLefschetzOpGeneral (2 * m) Lβ =
        cohomCast (by omega : 2 * (m - 1) + 2 * (2 * m - 2 * (m - 1)) = 2 * m + 2)
          (eₛ.canonicalLefschetzPowGeneral (2 * (m - 1)) (2 * m - 2 * (m - 1)) β) := by
      have hstep_def : ∀ {a : ℕ} (hb : 2 * (m - 1) + 2 = a)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * (m - 1))),
          eₛ.canonicalLefschetzOpGeneral a
            (cohomCast hb (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1)) u)) =
          cohomCast (by omega : 2 * (m - 1) + 2 + 2 = a + 2)
            (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1) + 2)
              (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1)) u)) := by
        rintro _ rfl u; rfl
      have hpow2 : ∀ {s : ℕ} (hs : s = 2)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * (m - 1))),
          cohomCast (by omega : 2 * (m - 1) + 2 * s = 2 * m + 2)
            (eₛ.canonicalLefschetzPowGeneral (2 * (m - 1)) s u) =
          cohomCast (by omega : 2 * (m - 1) + 2 + 2 = 2 * m + 2)
            (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1) + 2)
              (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1)) u)) := by
        rintro _ rfl u; rfl
      have hLβ_eq : Lβ = cohomCast (by omega : 2 * (m - 1) + 2 = 2 * m)
          (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1)) β) := by
        change cohomCast (by omega : 2 * ((m - 1) + 1) = 2 * m)
          (cohomCast (by omega : 2 * (m - 1) + 2 = 2 * ((m - 1) + 1))
            (eₛ.canonicalLefschetzOpGeneral (2 * (m - 1)) β)) = _
        rw [cohomCast_comp]
      rw [hLβ_eq, hstep_def (by omega) β, hpow2 (by omega) β]
    have hOp0 : eₛ.canonicalLefschetzOpGeneral (2 * m) (αₛ - Lβ) = 0 := by
      rw [map_sub, hL_step, hβ, cohomCast_comp]; exact sub_self _
    have hfin : ∀ {s : ℕ} (hs : s = 1)
        (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXₛ)) (2 * m)),
        eₛ.canonicalLefschetzOpGeneral (2 * m) x = 0 →
        eₛ.canonicalLefschetzPowGeneral (2 * m) s x = 0 := by
      rintro _ rfl x hx; exact hx
    exact hfin (by omega) _ hOp0
  let α_p : (smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) eₛ
      (le_rfl)).toPureHodgeStructure.carrier := ⟨αₛ - Lβ, hα_prim⟩
  have hmem : α_p ∈ (coniveauOnePrimitiveHodgeSubstructure (m := m) eₛ).toSubmodule ⊔
      K_sub.toSubmodule := by rw [hK_compl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨w, hwW, k, hkK, hwk⟩
  have hk_mem : k ∈ (phantomInPrimitiveHodgeSubstructure (m := m) eₛ).toSubmodule ⊔
      T_sub.toSubmodule := by rw [hT_sup, ← hK_eq]; exact hkK
  rcases Submodule.mem_sup.mp hk_mem with ⟨p, hpPh, t, htT, hpt⟩
  have hp0 : primToCohom eₛ p = 0 := by
    have h0 : (⟨⟨primToCohom eₛ p, p.prop, hpPh.1⟩, hpPh.2⟩ :
        primitivePhantomSubspace (m := m) eₛ) = 0 := Subsingleton.elim _ _
    exact congrArg (fun z : primitivePhantomSubspace (m := m) eₛ ↦ z.val.val) h0
  have ht_hdg : t.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecXₛ) m).hodgeClasses := by
    have hsplit : αₛ = (Lβ + primToCohom eₛ w) + primToCohom eₛ t := by
      have h1 : αₛ - Lβ = primToCohom eₛ w + primToCohom eₛ k := by
        have := congrArg (primToCohom eₛ) hwk.symm; rwa [map_add] at this
      have h2 : primToCohom eₛ k = primToCohom eₛ t := by
        have := congrArg (primToCohom eₛ) hpt.symm
        rw [map_add, hp0, zero_add] at this; exact this
      have h3 : αₛ = Lβ + (αₛ - Lβ) := (add_sub_cancel Lβ αₛ).symm
      rw [h3, h1, h2]; abel
    let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecXₛ)
      (2 * m)
    let N1_sub := smoothConiveauOneHodgeSubstructure m toSpecXₛ
    let T_amb : Submodule ℚ V.carrier :=
      (pureTranscendentalKernelSubspace (m := m) eₛ).map (primToCohom eₛ)
    have hN1_mem : Lβ + primToCohom eₛ w ∈ N1_sub.toSubmodule :=
      Submodule.add_mem _ hLβ_N1 hwW
    have ht_N1_disj : ∀ z : Complexification V.carrier,
        z ∈ complexifySubmodule N1_sub.toSubmodule →
        z ∈ complexifySubmodule T_amb → z = 0 := by
      intro z hzN hzT
      rw [mem_complexifySubmodule_iff_forall_retract] at hzN hzT
      have hret0 : ∀ π : ℂ →ₗ[ℚ] ℚ, complexificationRetract π z = 0 := fun π ↦ by
        rcases hzT π with ⟨u, huT, hu_eq⟩
        have huN : primToCohom eₛ u ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ :=
          show (primToCohom eₛ u : V.carrier) ∈ N1_sub.toSubmodule from hu_eq.symm ▸ hzN π
        have hortho : ∀ v ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ,
            smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ)
              (primToCohom eₛ u) v = 0 := fun v hv ↦ by
          rw [mda_middlePairing_symm]
          exact (mem_pullbackKernel_iff_ortho_smoothConiveauOne eₛ u).mp huT.1 v hv
        rw [← hu_eq]
        exact smoothConiveauOne_nondeg hm eₛ (primToCohom eₛ u) huN hortho
      have hbot : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
        apply le_antisymm
        · rw [complexifySubmodule, Submodule.span_le]
          rintro _ ⟨v, hv, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_bot] at hv; subst hv; simp
        · exact bot_le
      have hz_bot : z ∈ complexifySubmodule (⊥ : Submodule ℚ V.carrier) := by
        rw [mem_complexifySubmodule_iff_forall_retract]
        intro π; rw [hret0 π]; exact Submodule.zero_mem _
      rw [hbot, Submodule.mem_bot] at hz_bot; exact hz_bot
    have hT_decomp : ∀ r : ℤ,
        (DirectSum.decompose V.hodgePiece (complexificationMap V.carrier (primToCohom eₛ t)) r :
          Complexification V.carrier) ∈ complexifySubmodule T_amb := by
      intro r
      let P_sub := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * m) eₛ (le_rfl)
      let Vp := P_sub.toPureHodgeStructure
      let subP : Vp.carrier →ₗ[ℚ] V.carrier := P_sub.toSubmodule.subtype
      let ι : Complexification Vp.carrier →ₗ[ℂ] Complexification V.carrier :=
        LinearMap.baseChange ℂ subP
      have htC : complexificationMap Vp.carrier t ∈ complexifySubmodule T_sub.toSubmodule :=
        complexificationMap_mem_complexifySubmodule htT
      have hdec_p := T_sub.hodge_decomp _ htC r
      have hι_eq : ι (DirectSum.decompose Vp.hodgePiece (complexificationMap Vp.carrier t) r :
          Complexification Vp.carrier) =
          (DirectSum.decompose V.hodgePiece
            (complexificationMap V.carrier (primToCohom eₛ t)) r :
            Complexification V.carrier) := by
        classical
        let z0 := complexificationMap Vp.carrier t
        let dz := DirectSum.decompose Vp.hodgePiece z0
        have hzsum : z0 = ∑ j ∈ dz.support, (dz j : Complexification Vp.carrier) :=
          (DirectSum.sum_support_decompose Vp.hodgePiece z0).symm
        have hιz0 : ι z0 = complexificationMap V.carrier (primToCohom eₛ t) := by
          dsimp only [ι, z0]; rw [complexificationMap_apply, LinearMap.baseChange_tmul]; rfl
        have hιsum : ι z0 = ∑ j ∈ dz.support, ι (dz j : Complexification Vp.carrier) := by
          conv_lhs => rw [hzsum]; exact map_sum ι _ _
        have hdec_sum : DirectSum.decompose V.hodgePiece (ι z0) =
            ∑ j ∈ dz.support, DirectSum.decompose V.hodgePiece
              (ι (dz j : Complexification Vp.carrier)) := by
          rw [hιsum]; exact map_sum (DirectSum.decomposeLinearEquiv V.hodgePiece) _ _
        have hterm : ∀ j ∈ dz.support,
            (DirectSum.decompose V.hodgePiece (ι (dz j : Complexification Vp.carrier)) r :
              Complexification V.carrier) =
              if j = r then ι (dz j : Complexification Vp.carrier) else 0 := by
          intro j _
          have hmemj : ι (dz j : Complexification Vp.carrier) ∈ V.hodgePiece j := (dz j).prop
          rw [DirectSum.decompose_of_mem V.hodgePiece hmemj]
          by_cases hjr : j = r
          · subst hjr; simp
          · simp only [hjr, ↓reduceIte]
            have h0 := DirectSum.of_eq_of_ne (β := fun i ↦ V.hodgePiece i) j r
              ⟨ι (dz j : _), hmemj⟩ (Ne.symm hjr)
            rw [h0]; rfl
        have hval_r : (DirectSum.decompose V.hodgePiece (ι z0) r : Complexification V.carrier) =
            ∑ j ∈ dz.support, (DirectSum.decompose V.hodgePiece
              (ι (dz j : Complexification Vp.carrier)) r : Complexification V.carrier) := by
          rw [hdec_sum]
          have hcoe : ∀ (u : Finset ℤ) (f : ℤ → DirectSum ℤ fun i ↦ V.hodgePiece i),
              ((∑ j ∈ u, f j) r : Complexification V.carrier) =
                ∑ j ∈ u, ((f j) r : Complexification V.carrier) := by
            intro u f
            induction u using Finset.induction_on with
            | empty => simp
            | @insert a u' ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply,
                Submodule.coe_add, ih]
          exact hcoe _ _
        rw [← hιz0, hval_r]
        by_cases hr : r ∈ dz.support
        · rw [Finset.sum_eq_single r]
          · rw [hterm r hr]; simp; rfl
          · intro j hj hjr; rw [hterm j hj]; simp [hjr]
          · intro hnot; exact (hnot hr).elim
        · have hzr : (dz r : Complexification Vp.carrier) = 0 := by
            have : dz r = 0 := by simpa [DFinsupp.mem_support_toFun] using hr
            simp [this]
          rw [hzr, map_zero]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ r := fun h ↦ hr (h ▸ hj)
          rw [hterm j hj]; simp [hne]
      rw [← hι_eq]
      clear hι_eq
      generalize hy_gen : (DirectSum.decompose Vp.hodgePiece
        (complexificationMap Vp.carrier t) r : Complexification Vp.carrier) = y at hdec_p ⊢
      clear hy_gen
      induction hdec_p using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨v, hv, rfl⟩
        dsimp only [ι]
        rw [complexificationMap_apply, LinearMap.baseChange_tmul]
        exact complexificationMap_mem_complexifySubmodule ⟨v, hT_eq ▸ hv, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    have hother0 : ∀ r : ℤ, r ≠ (m : ℤ) →
        (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (primToCohom eₛ t)) r :
          Complexification V.carrier) = 0 := by
      intro r hrm
      have hsum_r : (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (Lβ + primToCohom eₛ w)) r :
          Complexification V.carrier) +
        (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (primToCohom eₛ t)) r :
          Complexification V.carrier) = 0 := by
        have h1 : complexificationMap V.carrier αₛ =
            complexificationMap V.carrier (Lβ + primToCohom eₛ w) +
            complexificationMap V.carrier (primToCohom eₛ t) := by
          have hsplit' : (αₛ : V.carrier) =
              ((Lβ + primToCohom eₛ w : V.carrier) + (primToCohom eₛ t : V.carrier)) := hsplit
          exact (congrArg (complexificationMap V.carrier) hsplit').trans (map_add _ _ _)
        have hαₛ_hm : complexificationMap V.carrier αₛ ∈ V.hodgePiece (m : ℤ) := hHdg
        have h2 : (DirectSum.decompose V.hodgePiece (complexificationMap V.carrier αₛ) r :
            Complexification V.carrier) = 0 := by
          rw [DirectSum.decompose_of_mem V.hodgePiece hαₛ_hm]
          have h0 := DirectSum.of_eq_of_ne (β := fun i ↦ V.hodgePiece i) (m : ℤ) r
            ⟨complexificationMap V.carrier αₛ, hαₛ_hm⟩ hrm
          rw [h0]; rfl
        rw [← h2, h1]
        change _ = (DirectSum.decomposeLinearEquiv V.hodgePiece
          (complexificationMap V.carrier (Lβ + primToCohom eₛ w) +
            complexificationMap V.carrier (primToCohom eₛ t)) r : Complexification V.carrier)
        rw [map_add, DFinsupp.add_apply, Submodule.coe_add]; rfl
      have hneg : (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (primToCohom eₛ t)) r :
          Complexification V.carrier) =
          -(DirectSum.decompose V.hodgePiece
            (complexificationMap V.carrier (Lβ + primToCohom eₛ w)) r :
            Complexification V.carrier) := eq_neg_of_add_eq_zero_right hsum_r
      have hinN : (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (primToCohom eₛ t)) r :
          Complexification V.carrier) ∈ complexifySubmodule N1_sub.toSubmodule := by
        rw [hneg]
        exact Submodule.neg_mem _ (N1_sub.hodge_decomp _
          (complexificationMap_mem_complexifySubmodule hN1_mem) r)
      exact ht_N1_disj _ hinN (hT_decomp r)
    change complexificationMap V.carrier (primToCohom eₛ t) ∈ V.hodgePiece (m : ℤ)
    have hdecomp_eq : complexificationMap V.carrier (primToCohom eₛ t) =
        (DirectSum.decompose V.hodgePiece
          (complexificationMap V.carrier (primToCohom eₛ t)) (m : ℤ) :
          Complexification V.carrier) := by
      classical
      let z := complexificationMap V.carrier (primToCohom eₛ t)
      change z = (DirectSum.decompose V.hodgePiece z (m : ℤ) : Complexification V.carrier)
      have hsum := (DirectSum.sum_support_decompose V.hodgePiece z).symm
      by_cases hm_supp : (m : ℤ) ∈ (DirectSum.decompose V.hodgePiece z).support
      · conv_lhs => rw [hsum]
        rw [Finset.sum_eq_single (m : ℤ)]
        · intro r _ hrm; exact hother0 r hrm
        · intro hnot; exact (hnot hm_supp).elim
      · have hm0 : (DirectSum.decompose V.hodgePiece z (m : ℤ) : Complexification V.carrier) =
            0 := by
          have : DirectSum.decompose V.hodgePiece z (m : ℤ) = 0 := by
            simpa [DFinsupp.mem_support_toFun] using hm_supp
          simp [this]
        rw [hm0]
        conv_lhs => rw [hsum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrm : r ≠ (m : ℤ) := fun h ↦ hm_supp (h ▸ hr)
        exact hother0 r hrm
    rw [hdecomp_eq]
    exact (DirectSum.decompose V.hodgePiece
      (complexificationMap V.carrier (primToCohom eₛ t)) (m : ℤ)).prop
  have ht0 : t = 0 := pureTranscendentalKernel_inf_hodgeClasses_eq_bot eₛ (hT_eq ▸ htT) ht_hdg
  have hα_eq : αₛ = Lβ + primToCohom eₛ w := by
    have h1 : αₛ - Lβ = primToCohom eₛ w + primToCohom eₛ k := by
      have := congrArg (primToCohom eₛ) hwk.symm; rwa [map_add] at this
    have h2 : primToCohom eₛ k = 0 := by
      have := congrArg (primToCohom eₛ) hpt.symm
      rw [map_add, hp0, ht0, map_zero, add_zero] at this; exact this
    have h3 : αₛ = Lβ + (αₛ - Lβ) := (add_sub_cancel Lβ αₛ).symm
    rw [h3, h1, h2, add_zero]
  rw [hα_eq]
  exact Submodule.add_mem _ hLβ_N1 hwW

/-- **THE OBSTRUCTED CONIVEAU-1 / VARIATIONAL HODGE THEOREM
(`phantom_spread_to_phantomFree_forces_obstructed_coniveauOne`)**:
Suppose a nonzero phantom class `α ∈ Phantom_{2m}(X_0, e_0)` (`m ≥ 2`) spreads via
`α_tot ∈ H^{2m}(𝒳)` across a `HomologousFiberPair F` to a **phantom-free** fiber `X_s`
(`(Π_{Phantom}(e_s))_* = 0`) on which `α_s := i_s^* α_tot` remains a middle Hodge class
(`α_s ∈ Hdg^m(X_s)`). Then:
1. `α_s` is **STRICTLY NONZERO** (`⟨α_s, α_s⟩_{X_s} = ⟨α, α⟩_{X_0} ≠ 0`),
2. `α_s` **MUST** lie in `N^1_sm H^{2m}(X_s)` (in fact, `∃ w_s ∈ N^1_sm H^{2m}(X_s)` with
   `⟨w_s, α_s⟩_{X_s} ≠ 0`), AND
3. **EVERY** such detecting class `w_s ∈ N^1_sm H^{2m}(X_s)` is **STRICTLY OBSTRUCTED** from
   deforming homologously into `N^1_sm H^{2m}(X_0)` (`∀ w_0 ∈ N^1_sm H^{2m}(X_0),
   (i_s)_*(w_s) ≠ (i_0)_*(w_0)`)! -/
theorem phantom_spread_to_phantomFree_forces_obstructed_coniveauOne {X₀ Xₛ : Scheme.{u}}
    {m r : ℕ} (hm : 2 ≤ m) {toSpecX₀ : X₀ ⟶ SpecComplex.{u}} {toSpecXₛ : Xₛ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX₀] [IsProjectiveOverSpecC toSpecX₀]
    [SmoothOfRelativeDimension (2 * m) toSpecXₛ] [IsProjectiveOverSpecC toSpecXₛ]
    [IrreducibleSpace Xₛ]
    (e₀ : ProjectiveEmbedding toSpecX₀) (eₛ : ProjectiveEmbedding toSpecXₛ)
    (F : HomologousFiberPair m r toSpecX₀ toSpecXₛ)
    {α : primitiveMiddleHodgeSubspace (m := m) e₀}
    (hα : α ∈ primitivePhantomSubspace (m := m) e₀) (hα_ne : α ≠ 0)
    (α_tot : RationalSingularCohomology (TopCat.of (ComplexPoints F.toSpecTotal)) (2 * m))
    (hSpread₀ : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
      (2 * m) α_tot = α.val)
    (hSpreadₛ_hdg : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
      (2 * m) α_tot ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
        (toSpecC := toSpecXₛ) m).hodgeClasses)
    (hFreeₛ : correspondenceAction (d := 2 * m) (toSpecX := toSpecXₛ)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) eₛ) = 0) :
    let αₛ := smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
      (2 * m) α_tot
    αₛ ≠ 0 ∧
    ∃ wₛ ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ,
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ) wₛ αₛ ≠ 0 ∧
      ∀ w₀ ∈ smoothConiveauOneMiddleSubspace m toSpecX₀,
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.inclₛ F.inclₛ_comm
            (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r))
            (by omega) wₛ ≠
          smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + r) F.incl₀ F.incl₀_comm
            (by omega : 2 * m ≤ 2 * (2 * m)) (by omega : 2 * m + 2 * r ≤ 2 * (2 * m + r))
            (by omega) w₀ := by
  intro αₛ
  have hval_ne : α.val ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext h0)
  have hself₀_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX₀) α.val α.val ≠ 0 :=
    fun h0 ↦ hval_ne ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e₀ α.prop.1
      α.prop.2).mpr h0)
  have hselfₛ_eq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ) αₛ αₛ =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX₀) α.val α.val := by
    have h := homologousFiber_selfPairing_eq F α_tot
    rwa [hSpread₀] at h
  have hselfₛ_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecXₛ) αₛ αₛ ≠ 0 :=
    hselfₛ_eq.symm ▸ hself₀_ne
  have hαₛ_ne : αₛ ≠ 0 := fun h0 ↦ hselfₛ_ne (by rw [h0, map_zero])
  have hαₛ_N1 : αₛ ∈ smoothConiveauOneMiddleSubspace m toSpecXₛ :=
    mda_hodgeClass_mem_smoothConiveauOne_of_phantomFree hm eₛ hSpreadₛ_hdg hFreeₛ
  refine ⟨hαₛ_ne, αₛ, hαₛ_N1, hselfₛ_ne, fun w₀ hw₀_N1 hHom ↦ hα_ne ?_⟩
  exact phantom_eq_zero_of_homologous_spread_to_coniveauOne_transfer e₀ F hα α_tot hSpread₀ αₛ
    hselfₛ_ne ⟨w₀, hw₀_N1, hHom⟩

end VariationalSpecializationObstruction

end HodgeConjecture.Research
