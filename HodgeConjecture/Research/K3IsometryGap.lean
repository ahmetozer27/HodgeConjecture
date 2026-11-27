/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.HodgeOperations
public import HodgeConjecture.Research.K3Products
public import HodgeConjecture.Research.AbelianFourfolds

/-!
# K3 Endomorphism Division Algebra & The Isometry-vs-General-Isomorphism Gap

Buskin (2019) and Huybrechts (2019) proved the Hodge Conjecture for graphs of **Hodge isometries**
`T(S₁)_ℚ ≃ T(S₂)_ℚ` between K3 surfaces (preserving the intersection pairing `Q`). However,
**arbitrary non-isometric Hodge isomorphisms** between K3 surfaces remain **open**!

This file proves (with zero `sorry`):
1. **Division Property of `End_HS(V)` on Simple Pure Hodge Structures**
   (`exists_hodgeEnd_inv_of_ne_zero`): every nonzero endomorphism in `HodgeEndSubalgebra V`
   of a simple pure Hodge structure (such as a K3 transcendental lattice `T(S)_ℚ`) has a
   two-sided inverse **inside `HodgeEndSubalgebra V`**!
2. **Hodge Isometry & Similitude Definitions** (`IsHodgeIsometry`, `IsHodgeSimilitude`).
3. **Exact Factorization Reduction (`k3_general_iso_factorization`)**:
   given ANY reference Hodge isometry `ψ : T(S₁) ≃ T(S₂)` (algebraic by Buskin–Huybrechts),
   every Hodge morphism `φ : T(S₁) → T(S₂)` factors uniquely as `φ = ψ ∘ ε` with
   `ε ∈ End_HS(T(S₁))`! Thus the open general K3 product Hodge Conjecture reduces strictly to
   algebraicity of **self-endomorphisms** `End_HS(T(S))` on `S × S` (plus one isometry).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Legacy

-- === BÖLÜM 1: Basit Hodge Yapılarında End_HS(V) Bölüm Cebiridir (Division Algebra) ===

/-- Convert an element of `HodgeEndSubalgebra V` into a `HodgeMorphism V V`. -/
def hodgeEndToMorphism {k : ℤ} {V : PureHodgeStructure k}
    (φ : HodgeEndSubalgebra V) : HodgeMorphism V V where
  toLinearMap := φ.val
  map_hodgePiece := φ.property

/-- **Division Algebra Theorem for Simple Hodge Structures** (in particular, `End_HS(T(S)_ℚ)`
of a K3 surface): every nonzero Hodge endomorphism `φ ∈ End_HS(V)` admits a two-sided inverse
`ψ ∈ End_HS(V)` satisfying `φ * ψ = 1` and `ψ * φ = 1`. -/
theorem exists_hodgeEnd_inv_of_ne_zero {k : ℤ} {V : PureHodgeStructure k}
    (hV : PureHodgeStructure.IsSimple V)
    (φ : HodgeEndSubalgebra V) (hφ : φ ≠ 0) :
    ∃ ψ : HodgeEndSubalgebra V, φ * ψ = 1 ∧ ψ * φ = 1 := by
  have hne : φ.val ≠ 0 := fun h ↦ hφ (Subtype.ext h)
  have hbij : Function.Bijective φ.val := by
    rcases hodgeMorphism_zero_or_bijective_of_simple hV hV (hodgeEndToMorphism φ) with h0 | hb
    · exact absurd h0 hne
    · exact hb
  let invM : HodgeMorphism V V := (hodgeEndToMorphism φ).invOfBijective hbij
  let ψ : HodgeEndSubalgebra V := ⟨invM.toLinearMap, invM.map_hodgePiece⟩
  refine ⟨ψ, ?_, ?_⟩
  · apply Subtype.ext
    ext v
    exact (LinearEquiv.ofBijective φ.val hbij).apply_symm_apply v
  · apply Subtype.ext
    ext v
    exact (LinearEquiv.ofBijective φ.val hbij).symm_apply_apply v

-- === BÖLÜM 2: K3 Hodge İzometrisi, Benzerliği ve Genel İzomorfizma Çarpanlara Ayırma ===

/-- A Hodge morphism `f : V → W` between polarized Hodge structures is a **Hodge isometry** if
it preserves the polarization forms: `Q_W (f u) (f v) = Q_V u v`. -/
def IsHodgeIsometry {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure) : Prop :=
  ∀ u v : V.toPureHodgeStructure.carrier,
    W.polarization.form (f.toLinearMap u) (f.toLinearMap v) = V.polarization.form u v

/-- A Hodge morphism `f : V → W` is a **Hodge similitude** of multiplier `μ ∈ ℚˣ` if
`Q_W (f u) (f v) = μ * Q_V u v`. -/
def IsHodgeSimilitude {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure) : Prop :=
  ∃ (μ : ℚ), μ ≠ 0 ∧
    ∀ u v : V.toPureHodgeStructure.carrier,
      W.polarization.form (f.toLinearMap u) (f.toLinearMap v) = μ * V.polarization.form u v

/-- Every Hodge isometry is in particular a Hodge similitude (with multiplier `λ = 1`). -/
lemma IsHodgeIsometry.toSimilitude {k : ℤ} {V W : PolarizedHodgeStructure k}
    {f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure}
    (hf : IsHodgeIsometry f) : IsHodgeSimilitude f :=
  ⟨1, one_ne_zero, fun u v ↦ by simpa using hf u v⟩

/-- **Exact Factorization Reduction (Buskin–Huybrechts Gap Isolator)**:
Given a bijective reference Hodge morphism `ψ : V → W` (for instance, a Buskin–Huybrechts Hodge
isometry `T(S₁)_ℚ ≃ T(S₂)_ℚ`), every Hodge morphism `φ : V → W` factors uniquely as
`φ = ψ ∘ ε` for a Hodge endomorphism `ε ∈ End_HS(V)`. -/
theorem hodgeMorphism_factor_through_bijective {k : ℤ} {V W : PureHodgeStructure k}
    (ψ : HodgeMorphism V W) (hψ : Function.Bijective ψ.toLinearMap)
    (φ : HodgeMorphism V W) :
    ∃! ε : HodgeEndSubalgebra V,
      (ψ.comp (hodgeEndToMorphism ε)).toLinearMap = φ.toLinearMap := by
  let ψInv : HodgeMorphism W V := ψ.invOfBijective hψ
  let εM : HodgeMorphism V V := ψInv.comp φ
  let ε : HodgeEndSubalgebra V := ⟨εM.toLinearMap, εM.map_hodgePiece⟩
  refine ⟨ε, ?_, ?_⟩
  · ext v
    exact (LinearEquiv.ofBijective ψ.toLinearMap hψ).apply_symm_apply (φ.toLinearMap v)
  · intro ε' hε'
    apply Subtype.ext
    ext v
    apply hψ.1
    have h1 := LinearMap.congr_fun hε' v
    have h2 : ψ.toLinearMap (ε.val v) = φ.toLinearMap v :=
      (LinearEquiv.ofBijective ψ.toLinearMap hψ).apply_symm_apply (φ.toLinearMap v)
    exact h1.trans h2.symm

end HodgeConjecture.Research
