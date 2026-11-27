/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Singular Homology and Rational Singular Cohomology Base Layer

This foundational module extracts the pure singular-homology definitions from `CycleClassMap.lean`
so that cohomology constructions (`SingularCupProduct.lean`, `ProjectiveHyperplaneClass.lean`) can
sit strictly below `CycleClassMap.lean` in the dependency graph without cyclic imports, allowing
`ProjectiveEmbedding.canonicalLefschetzStep` to be constructed as a **canonical `def`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cycles

open CategoryTheory Limits AlgebraicTopology

universe u

-- === BÖLÜM 1: Mathlib singularHomologyFunctor Üzerinden Tekil Homoloji ve Kohomoloji ===

/-- Canonical `ℚ`-linear equivalence `ULift.{u} ℚ ≃ₗ[ℚ] ℚ`. -/
def uliftRatEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ULift.up q
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rational coefficient object `ℚ` (lifted to universe `u`) in the abelian category
`ModuleCat.{u} ℚ`. -/
abbrev RatCoeffObj : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

/-- The `k`-th rational singular homology object $H_k^{\mathrm{sing}}(T, \mathbb{Q})$ of a
topological space `T : TopCat.{u}`, constructed directly from Mathlib's
`AlgebraicTopology.singularHomologyFunctor`. -/
abbrev singularHomologyObj (T : TopCat.{u}) (k : ℕ) : ModuleCat.{u} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj RatCoeffObj.{u}).obj T

/-- Functorial pushforward `f_* : H_k(T₁, ℚ) → H_k(T₂, ℚ)`
on singular homology induced by a continuous map `f : T₁ ⟶ T₂`. -/
def singularHomologyMap {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (k : ℕ) :
    singularHomologyObj.{u} T₁ k ⟶ singularHomologyObj.{u} T₂ k :=
  ((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj RatCoeffObj.{u}).map f

/-- The `k`-th rational singular cohomology space
`H^k_sing(T, ℚ) := Hom_ℚ(H_k(T, ℚ), ℚ)`
constructed as the `ℚ`-linear dual of Mathlib's `singularHomologyFunctor` (via the Universal
Coefficient Theorem over the field `ℚ`, where `Ext¹_ℚ(-, ℚ) = 0`). -/
abbrev RationalSingularCohomology (T : TopCat.{u}) (k : ℕ) : Type u :=
  (singularHomologyObj.{u} T k : Type u) →ₗ[ℚ] ℚ

/-- Contravariant functorial pullback
`f^* : H^k_sing(T₂, ℚ) → H^k_sing(T₁, ℚ)` on rational
singular cohomology induced by a continuous map `f : T₁ ⟶ T₂` in `TopCat.{u}`. -/
def singularCohomologyPullback {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (k : ℕ) :
    RationalSingularCohomology T₂ k →ₗ[ℚ] RationalSingularCohomology T₁ k where
  toFun α := α.comp (singularHomologyMap f k).hom
  map_add' _ _ := by
    ext x
    rfl
  map_smul' _ _ := by
    ext x
    rfl

@[simp]
lemma singularCohomologyPullback_id (T : TopCat.{u}) (k : ℕ) :
    singularCohomologyPullback (𝟙 T) k = LinearMap.id := by
  ext α x
  change α ((singularHomologyMap (𝟙 T) k).hom x) = α x
  have h : singularHomologyMap (𝟙 T) k = 𝟙 (singularHomologyObj T k) :=
    CategoryTheory.Functor.map_id _ _
  rw [h]
  rfl

lemma singularCohomologyPullback_comp {T₁ T₂ T₃ : TopCat.{u}}
    (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (k : ℕ) :
    singularCohomologyPullback (f ≫ g) k =
      (singularCohomologyPullback f k).comp (singularCohomologyPullback g k) := by
  ext α x
  change α ((singularHomologyMap (f ≫ g) k).hom x) =
    α ((singularHomologyMap g k).hom ((singularHomologyMap f k).hom x))
  have h : singularHomologyMap (f ≫ g) k =
      singularHomologyMap f k ≫ singularHomologyMap g k :=
    CategoryTheory.Functor.map_comp _ f g
  rw [h]
  rfl

end HodgeConjecture.Cycles
