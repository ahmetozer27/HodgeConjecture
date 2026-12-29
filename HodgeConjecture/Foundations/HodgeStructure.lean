/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Pure Rational Hodge Structures

This file formalizes pure `ℚ`-Hodge structures of integer weight `k`, the Hodge filtration,
the `ℚ`-subspace of Hodge classes `Hdg^p(V)` for even weight `2p`, morphisms of pure Hodge
structures, and the Tate Hodge structures `ℚ(-p)`.

## Main definitions

* `HodgeConjecture.Complexification V`: the complexification `ℂ ⊗[ℚ] V` of a `ℚ`-vector space.
* `HodgeConjecture.complexificationMap V`: the canonical `ℚ`-linear inclusion `V →ₗ[ℚ] ℂ ⊗[ℚ] V`.
* `HodgeConjecture.complexificationConj V`: complex conjugation on `ℂ ⊗[ℚ] V` acting on the
  first tensor factor.
* `HodgeConjecture.PureHodgeStructure k`: a pure `ℚ`-Hodge structure of weight `k : ℤ`.
* `HodgeConjecture.PureHodgeStructure.hodgeFiltration`: the decreasing Hodge filtration `F^p`.
* `HodgeConjecture.PureHodgeStructure.hodgeClasses`: the `ℚ`-subspace of Hodge classes
  `H^{p, p} ∩ V_ℚ` for a weight-`2p` Hodge structure.
* `HodgeConjecture.HodgeMorphism`: morphisms of pure `ℚ`-Hodge structures of the same weight.
* `HodgeConjecture.tateHodgeStructure`: the 1-dimensional Tate Hodge structure `ℚ(-p)` of
  weight `2p`.

## Main results

* `HodgeConjecture.PureHodgeStructure.hodgeFiltration_antitone`: `F^p` is a decreasing filtration.
* `HodgeConjecture.HodgeMorphism.map_mem_hodgeClasses`: Hodge morphisms preserve Hodge classes.
* `HodgeConjecture.mem_hodgeClasses_iff_exists_tateMorphism`: Hodge classes of `V` are precisely
  the images of `1 : ℚ` under Hodge morphisms `ℚ(-p) → V`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture

-- === SECTION 1: Complexification (ℂ ⊗_ℚ V) and Complex Conjugation ===

/-- The complexification `ℂ ⊗[ℚ] V` of a `ℚ`-vector space `V`. -/
abbrev Complexification (V : Type*) [AddCommGroup V] [Module ℚ V] : Type _ :=
  TensorProduct ℚ ℂ V

/-- Canonical `ℚ`-linear inclusion `v ↦ 1 ⊗ v` from `V` into its complexification `ℂ ⊗[ℚ] V`. -/
def complexificationMap (V : Type*) [AddCommGroup V] [Module ℚ V] :
    V →ₗ[ℚ] Complexification V :=
  TensorProduct.mk ℚ ℂ V 1

@[simp]
lemma complexificationMap_apply {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    complexificationMap V v = (1 : ℂ) ⊗ₜ[ℚ] v :=
  rfl

/-- `ℚ`-linear complex conjugation on `ℂ`. -/
def complexConjQLinear : ℂ →ₗ[ℚ] ℂ :=
  Complex.conjAe.toLinearMap.restrictScalars ℚ

@[simp]
lemma complexConjQLinear_apply (z : ℂ) :
    complexConjQLinear z = starRingEnd ℂ z :=
  rfl

/-- Complex conjugation on `ℂ ⊗[ℚ] V`, acting by `z ⊗ v ↦ z̄ ⊗ v`. -/
def complexificationConj (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Complexification V →ₗ[ℚ] Complexification V :=
  TensorProduct.map complexConjQLinear LinearMap.id

@[simp]
lemma complexificationConj_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (z : ℂ) (v : V) :
    complexificationConj V (z ⊗ₜ[ℚ] v) = (starRingEnd ℂ z) ⊗ₜ[ℚ] v :=
  rfl

lemma complexificationConj_comp_self (V : Type*) [AddCommGroup V] [Module ℚ V] :
    (complexificationConj V).comp (complexificationConj V) = LinearMap.id := by
  apply TensorProduct.ext'
  intro z v
  simp

lemma complexificationConj_involutive {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : Complexification V) :
    complexificationConj V (complexificationConj V x) = x := by
  have h := LinearMap.congr_fun (complexificationConj_comp_self V) x
  simpa using h

lemma complexificationConj_complexificationMap {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    complexificationConj V (complexificationMap V v) = complexificationMap V v := by
  simp

-- === SECTION 2: Pure ℚ-Hodge Structure, Hodge Filtration, and Hodge Classes ===

/-- A pure `ℚ`-Hodge structure of integer weight `k`.

The `ℂ`-subspace `hodgePiece p` represents `H^{p, k - p} ⊆ ℂ ⊗[ℚ] V`. -/
structure PureHodgeStructure (k : ℤ) where
  /-- The underlying `ℚ`-vector space `V_ℚ`. -/
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [moduleQ : Module ℚ carrier]
  [finiteDimensional : Module.Finite ℚ carrier]
  /-- The `(p, k - p)` Hodge component `H^{p, k - p} ⊆ ℂ ⊗[ℚ] V_ℚ`. -/
  hodgePiece : ℤ → Submodule ℂ (Complexification carrier)
  /-- Internal direct sum decomposition `ℂ ⊗[ℚ] V_ℚ = ⨁_{p : ℤ} H^{p, k - p}`. -/
  isInternal : DirectSum.IsInternal hodgePiece
  /-- Hodge symmetry: complex conjugation maps `H^{p, k - p}` into `H^{k - p, p}`. -/
  hodgeSymmetry :
    ∀ (p : ℤ) (x : Complexification carrier),
      x ∈ hodgePiece p → complexificationConj carrier x ∈ hodgePiece (k - p)

attribute [instance] PureHodgeStructure.addCommGroup
attribute [instance] PureHodgeStructure.moduleQ
attribute [instance] PureHodgeStructure.finiteDimensional

namespace PureHodgeStructure

/-- Hodge symmetry is an exact equivalence under complex conjugation. -/
lemma conj_mem_hodgePiece_iff {k : ℤ} (V : PureHodgeStructure k) (p : ℤ)
    (x : Complexification V.carrier) :
    complexificationConj V.carrier x ∈ V.hodgePiece (k - p) ↔ x ∈ V.hodgePiece p := by
  constructor
  · intro h
    have h' := V.hodgeSymmetry (k - p) (complexificationConj V.carrier x) h
    rw [complexificationConj_involutive, sub_sub_cancel] at h'
    exact h'
  · exact V.hodgeSymmetry p x

/-- The decreasing Hodge filtration `F^p V_ℂ = ⨆_{r ≥ p} H^{r, k - r}`. -/
def hodgeFiltration {k : ℤ} (V : PureHodgeStructure k) (p : ℤ) :
    Submodule ℂ (Complexification V.carrier) :=
  ⨆ (r : ℤ) (_ : p ≤ r), V.hodgePiece r

/-- The Hodge filtration is antitone: `p₁ ≤ p₂ → F^{p₂} ≤ F^{p₁}`. -/
lemma hodgeFiltration_antitone {k : ℤ} (V : PureHodgeStructure k) :
    Antitone V.hodgeFiltration := by
  intro p₁ p₂ hle
  refine iSup₂_le fun r hr ↦ ?_
  exact le_iSup₂_of_le r (le_trans hle hr) le_rfl

/-- Every Hodge component `H^{p, k - p}` lies inside `F^p V_ℂ`. -/
lemma hodgePiece_le_hodgeFiltration {k : ℤ} (V : PureHodgeStructure k) (p : ℤ) :
    V.hodgePiece p ≤ V.hodgeFiltration p :=
  le_iSup₂_of_le p le_rfl le_rfl

/-- For a pure Hodge structure of even weight `2p`, the `ℚ`-subspace of **Hodge classes**
`Hdg^p(V) = { v ∈ V_ℚ | 1 ⊗ v ∈ H^{p, p} }`. -/
def hodgeClasses {p : ℤ} (V : PureHodgeStructure (2 * p)) : Submodule ℚ V.carrier :=
  (V.hodgePiece p).restrictScalars ℚ |>.comap (complexificationMap V.carrier)

@[simp]
lemma mem_hodgeClasses_iff {p : ℤ} (V : PureHodgeStructure (2 * p)) (v : V.carrier) :
    v ∈ V.hodgeClasses ↔ complexificationMap V.carrier v ∈ V.hodgePiece p :=
  Iff.rfl

/-- Every Hodge class lies in `F^p V_ℂ` after complexification. -/
lemma complexificationMap_mem_hodgeFiltration_of_mem_hodgeClasses {p : ℤ}
    (V : PureHodgeStructure (2 * p)) {v : V.carrier} (hv : v ∈ V.hodgeClasses) :
    complexificationMap V.carrier v ∈ V.hodgeFiltration p :=
  V.hodgePiece_le_hodgeFiltration p hv

end PureHodgeStructure

-- === SECTION 3: Hodge Morphisms (Maps Preserving Hodge Classes) ===

/-- A morphism of pure `ℚ`-Hodge structures of the same weight `k`. -/
structure HodgeMorphism {k : ℤ} (V W : PureHodgeStructure k) where
  /-- The underlying `ℚ`-linear map `V_ℚ →ₗ[ℚ] W_ℚ`. -/
  toLinearMap : V.carrier →ₗ[ℚ] W.carrier
  /-- Compatibility with the Hodge decomposition after complexification. -/
  map_hodgePiece :
    ∀ (p : ℤ) (x : Complexification V.carrier),
      x ∈ V.hodgePiece p →
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) toLinearMap x ∈ W.hodgePiece p

namespace HodgeMorphism

/-- Identity morphism of a pure Hodge structure. -/
def id {k : ℤ} (V : PureHodgeStructure k) : HodgeMorphism V V where
  toLinearMap := LinearMap.id
  map_hodgePiece p x hx := by
    simpa [TensorProduct.map_id] using hx

/-- Composition of morphisms of pure Hodge structures. -/
def comp {k : ℤ} {U V W : PureHodgeStructure k}
    (g : HodgeMorphism V W) (f : HodgeMorphism U V) : HodgeMorphism U W where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_hodgePiece p x hx := by
    have hcomp :
        TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) (g.toLinearMap.comp f.toLinearMap) =
          (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) g.toLinearMap).comp
            (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f.toLinearMap) := by
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
    rw [hcomp, LinearMap.comp_apply]
    exact g.map_hodgePiece p _ (f.map_hodgePiece p x hx)

/-- Morphisms of pure Hodge structures of even weight `2p` map Hodge classes to Hodge classes. -/
lemma map_mem_hodgeClasses {p : ℤ} {V W : PureHodgeStructure (2 * p)}
    (f : HodgeMorphism V W) {v : V.carrier} (hv : v ∈ V.hodgeClasses) :
    f.toLinearMap v ∈ W.hodgeClasses := by
  rw [PureHodgeStructure.mem_hodgeClasses_iff] at hv ⊢
  have h := f.map_hodgePiece p (complexificationMap V.carrier v) hv
  simpa [complexificationMap] using h

/-- The induced `ℚ`-linear map on Hodge classes. -/
def restrictHodgeClasses {p : ℤ} {V W : PureHodgeStructure (2 * p)}
    (f : HodgeMorphism V W) : V.hodgeClasses →ₗ[ℚ] W.hodgeClasses :=
  f.toLinearMap.restrict fun _ hv ↦ f.map_mem_hodgeClasses hv

end HodgeMorphism

-- === SECTION 4: Tate Hodge Structure ℚ(-p) and Characterization of Hodge Classes ===

/-- The 1-dimensional Tate Hodge structure `ℚ(-p)` of weight `2p`, concentrated in
bidegree `(p, p)`. -/
def tateHodgeStructure (p : ℤ) : PureHodgeStructure (2 * p) where
  carrier := ℚ
  hodgePiece r := if r = p then ⊤ else ⊥
  isInternal := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro i
      by_cases hi : i = p
      · subst hi
        have hsup :
            (⨆ (j : ℤ) (_ : j ≠ i),
              if j = i then (⊤ : Submodule ℂ (Complexification ℚ)) else ⊥) = ⊥ := by
          refine le_antisymm (iSup₂_le fun j hj ↦ ?_) bot_le
          simp [hj]
        simp [hsup]
      · simp [hi]
    · refine le_antisymm le_top ?_
      exact le_iSup_of_le p (by simp)
  hodgeSymmetry := by
    intro r x hx
    by_cases hr : r = p
    · subst hr
      have h2 : 2 * r - r = r := by omega
      simp [h2]
    · have hx0 : x = 0 := by
        simpa [hr] using hx
      subst hx0
      simp

/-- The canonical rational generator `1 ∈ ℚ` of the Tate Hodge structure `ℚ(-p)`. -/
def tateUnit (p : ℤ) : (tateHodgeStructure p).carrier :=
  (1 : ℚ)

lemma tateUnit_mem_hodgeClasses (p : ℤ) : tateUnit p ∈ (tateHodgeStructure p).hodgeClasses := by
  change complexificationMap ℚ (1 : ℚ) ∈
    (if p = p then (⊤ : Submodule ℂ (Complexification ℚ)) else ⊥)
  simp

/-- Fundamental characterization: a rational vector `v ∈ V_ℚ` is a Hodge class of type `(p, p)`
if and only if it is the image of `tateUnit p` under a Hodge morphism `ℚ(-p) → V`. -/
theorem mem_hodgeClasses_iff_exists_tateMorphism {p : ℤ} (V : PureHodgeStructure (2 * p))
    (v : V.carrier) :
    v ∈ V.hodgeClasses ↔
      ∃ f : HodgeMorphism (tateHodgeStructure p) V, f.toLinearMap (tateUnit p) = v := by
  constructor
  · intro hv
    let φ : (tateHodgeStructure p).carrier →ₗ[ℚ] V.carrier :=
      LinearMap.toSpanSingleton ℚ V.carrier v
    refine ⟨{
      toLinearMap := φ
      map_hodgePiece := fun r x hx ↦ ?_
    }, ?_⟩
    · by_cases hr : r = p
      · subst hr
        have hmap : ∀ y : Complexification ℚ,
            TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
              (LinearMap.toSpanSingleton ℚ V.carrier v) y ∈ V.hodgePiece r := by
          intro y
          induction y using TensorProduct.inductionOn with
          | tmul z q =>
            have hsmul :
                (z ⊗ₜ[ℚ] (q • v) : Complexification V.carrier) =
                  (z * (q : ℂ)) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                TensorProduct.smul_tmul']
              congr 1
              simp [Algebra.smul_def, mul_comm]
            simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
              LinearMap.toSpanSingleton_apply]
            rw [hsmul]
            exact (V.hodgePiece r).smul_mem (z * (q : ℂ)) hv
          | add a b ha hb =>
            rw [map_add]
            exact (V.hodgePiece r).add_mem ha hb
        exact hmap x
      · have hxbot : (x : Complexification ℚ) ∈ (⊥ : Submodule ℂ (Complexification ℚ)) := by
          change x ∈ (if r = p then (⊤ : Submodule ℂ (Complexification ℚ)) else ⊥) at hx
          simpa only [hr, ↓reduceIte] using hx
        have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hxbot
        subst hx0
        simp
    · change (1 : ℚ) • v = v
      simp
  · rintro ⟨f, rfl⟩
    exact f.map_mem_hodgeClasses (tateUnit_mem_hodgeClasses p)

end HodgeConjecture
