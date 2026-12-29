/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Rat.Defs

/-!
# Codimension-`p` Algebraic Cycles

This file builds directly on Mathlib4's `AlgebraicGeometry.AlgebraicCycle` (defined as locally
finitely supported functions `X → R` on the scheme `X`, identifying irreducible closed subsets
with their generic points).

While Mathlib currently provides `IsWeilDivisor` and `weilDivisors` for codimension `1`, the
Hodge conjecture concerns algebraic cycles of arbitrary codimension `p : ℕ` with rational
coefficients `R = ℚ`. Here we endow `AlgebraicCycle X ℚ` with its canonical `ℚ`-vector space
structure, define `IsCodimCycle` and the `ℚ`-subspace `RationalCodimCycle X p`, and prove
consistency with Mathlib's `IsWeilDivisor` when `p = 1`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cycles

open AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {R : Type*}

-- === SECTION 1: ℚ-Vector Space Structure of Rational Algebraic Cycles ===

/-- Pointwise scalar multiplication of a rational algebraic cycle by `q : ℚ`. -/
instance instSMulRatAlgebraicCycle (X : Scheme.{u}) : SMul ℚ (AlgebraicCycle X ℚ) where
  smul q c :=
    { toFun := fun x ↦ q * c x
      supportWithinDomain' := fun _ _ ↦ Set.mem_univ _
      supportLocallyFiniteWithinDomain' := fun z hz ↦ by
        obtain ⟨t, ht, hfin⟩ := c.supportLocallyFiniteWithinDomain z hz
        refine ⟨t, ht, hfin.subset ?_⟩
        intro x hx
        refine ⟨hx.1, ?_⟩
        intro hcx
        exact hx.2 (by simp [hcx]) }

@[simp]
lemma smul_apply_rat (q : ℚ) (c : AlgebraicCycle X ℚ) (x : X) :
    (q • c) x = q * c x :=
  rfl

/-- Rational algebraic cycles on a scheme `X` form a `ℚ`-vector space. -/
instance instModuleRatAlgebraicCycle (X : Scheme.{u}) : Module ℚ (AlgebraicCycle X ℚ) where
  one_smul c := by
    ext x
    simp
  mul_smul a b c := by
    ext x
    simp [mul_assoc]
  smul_zero a := by
    ext x
    simp
  smul_add a c d := by
    ext x
    simp [mul_add]
  add_smul a b c := by
    ext x
    simp [add_mul]
  zero_smul c := by
    ext x
    simp

-- === SECTION 2: Codimension-p Algebraic Cycles Z^p(X)_ℚ and Compatibility with Weil Divisors ===

/-- An algebraic cycle on a scheme `X` is purely of codimension `p` if every point in its support
has coheight `p` (equivalently, every irreducible component has codimension `p`). -/
def IsCodimCycle [Zero R] (p : ℕ) (c : AlgebraicCycle X R) : Prop :=
  c.support ⊆ {x : X | Order.coheight x = (p : WithTop ℕ∞)}

lemma isCodimCycle_iff [Zero R] {p : ℕ} {c : AlgebraicCycle X R} :
    IsCodimCycle p c ↔ c.support ⊆ {x : X | Order.coheight x = (p : WithTop ℕ∞)} :=
  Iff.rfl

/-- Codimension-1 cycles agree identically with Mathlib's `AlgebraicCycle.IsWeilDivisor`. -/
lemma isCodimCycle_one_iff_isWeilDivisor [Zero R] {c : AlgebraicCycle X R} :
    IsCodimCycle 1 c ↔ AlgebraicCycle.IsWeilDivisor c := by
  simp [IsCodimCycle, AlgebraicCycle.IsWeilDivisor]

lemma isCodimCycle_zero_cycle [Zero R] (p : ℕ) :
    IsCodimCycle p (0 : AlgebraicCycle X R) :=
  fun _ hx ↦ absurd rfl hx

lemma IsCodimCycle.add [AddMonoid R] {p : ℕ} {c d : AlgebraicCycle X R}
    (hc : IsCodimCycle p c) (hd : IsCodimCycle p d) :
    IsCodimCycle p (c + d) :=
  (Function.support_add _ _).trans (Set.union_subset hc hd)

lemma IsCodimCycle.smul_rat {p : ℕ} (q : ℚ) {c : AlgebraicCycle X ℚ}
    (hc : IsCodimCycle p c) :
    IsCodimCycle p (q • c) := by
  intro x hx
  apply hc
  intro hcx
  apply hx
  change q * c x = 0
  rw [hcx, mul_zero]

/-- The `ℚ`-submodule `Z^p(X)_ℚ` of codimension-`p` rational algebraic cycles on `X`. -/
def rationalCodimCycleSubmodule (X : Scheme.{u}) (p : ℕ) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier := {c | IsCodimCycle p c}
  add_mem' hc hd := hc.add hd
  zero_mem' := isCodimCycle_zero_cycle p
  smul_mem' q _ hc := hc.smul_rat q

/-- The `ℚ`-vector space `Z^p(X)_ℚ` of codimension-`p` rational algebraic cycles on `X`. -/
abbrev RationalCodimCycle (X : Scheme.{u}) (p : ℕ) : Type _ :=
  rationalCodimCycleSubmodule X p

@[simp]
lemma mem_rationalCodimCycleSubmodule {p : ℕ} {c : AlgebraicCycle X ℚ} :
    c ∈ rationalCodimCycleSubmodule X p ↔ IsCodimCycle p c :=
  Iff.rfl

end HodgeConjecture.Cycles
