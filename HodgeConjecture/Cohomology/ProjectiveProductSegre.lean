/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.PrimitiveIndexAndBertiniReduction
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Phase 27B-1: Smooth Projective Fiber Products, Segre Embedding & Product Fubini Trace

This module establishes the foundational product geometry of smooth complex projective schemes
`X ×_{Spec ℂ} Y` over `Spec ℂ` with ZERO free fields and ZERO custom axioms:

1. **Smooth Fiber Products, Projections & Separated Diagonal (`SECTION 1`)**:
   - Proves `SmoothOfRelativeDimension (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)` from Mathlib's
     `pullback.fst` and `smoothOfRelativeDimension_comp`.
   - Defines canonical projections `fiberProdFst`, `fiberProdSnd`, diagonal `fiberProdDiag` (with
     automatic `IsClosedImmersion` from `IsProper → IsSeparated`), and constant slices
     `fiberProdSliceLeft`, `fiberProdSliceRight`.
2. **Genuine Segre Closed Immersion `ℙ^M_ℂ ×_{Spec ℂ} ℙ^N_ℂ ↪ ℙ^{(M+1)(N+1)-1}_ℂ` (`SECTION 2`)**:
   - Constructs the affine open cover `projOpenCover N` of `ProjSpaceComplex N` and glues the
     surjective chart ring homomorphisms
     `σ_{i,j} : (ℂ[Z_{a,b}]_{Z_{i,j}})₀ ↠ (ℂ[X_a]_{X_i})₀ ⊗_ℂ (ℂ[Y_b]_{Y_j})₀`
     into the scheme morphism `segreHom M N`.
   - Verifies exact chart preimages `segreHom⁻¹(D₊(Z_{i,j})) = D₊(X_i) × D₊(Y_j)` and deduces
     `IsClosedImmersion (segreHom M N)` by Zariski locality at the target.
   - Derives `projectiveEmbeddingProd` and the unconditional global typeclass instance
     `instIsProjectiveOverSpecC_fiberProd`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Smooth Projective Fiber Product, Projections, and Diagonal ===

section SmoothFiberProductBasics

/-- The first projection `π₁ : X ×_{Spec ℂ} Y ⟶ X`. -/
abbrev fiberProdFst {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecX toSpecY ⟶ X :=
  pullback.fst toSpecX toSpecY

/-- The second projection `π₂ : X ×_{Spec ℂ} Y ⟶ Y`. -/
abbrev fiberProdSnd {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecX toSpecY ⟶ Y :=
  pullback.snd toSpecX toSpecY

lemma fiberProdFst_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdFst toSpecX toSpecY ≫ toSpecX = fiberProdToSpecC toSpecX toSpecY :=
  rfl

lemma fiberProdSnd_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSnd toSpecX toSpecY ≫ toSpecY = fiberProdToSpecC toSpecX toSpecY :=
  pullback.condition.symm

/-- **Smoothness of Fiber Products over `Spec ℂ`**: if `X / Spec ℂ` is smooth of relative
dimension `d₁` and `Y / Spec ℂ` is smooth of relative dimension `d₂`, then `X ×_{Spec ℂ} Y / Spec ℂ`
is smooth of relative dimension `d₁ + d₂`! -/
instance instSmoothOfRelativeDimension_fiberProd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY] :
    SmoothOfRelativeDimension (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) := by
  have h : SmoothOfRelativeDimension (d₂ + d₁)
      (pullback.fst toSpecX toSpecY ≫ toSpecX) := inferInstance
  rwa [Nat.add_comm] at h

/-- The canonical diagonal morphism `Δ_X : X ⟶ X ×_{Spec ℂ} X`. -/
abbrev fiberProdDiag {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) :
    X ⟶ fiberProdSpecComplex toSpecX toSpecX :=
  pullback.diagonal toSpecX

lemma fiberProdDiag_fst {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) :
    fiberProdDiag toSpecX ≫ fiberProdFst toSpecX toSpecX = 𝟙 X :=
  pullback.diagonal_fst toSpecX

lemma fiberProdDiag_snd {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) :
    fiberProdDiag toSpecX ≫ fiberProdSnd toSpecX toSpecX = 𝟙 X :=
  pullback.diagonal_snd toSpecX

lemma fiberProdDiag_comm {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) :
    fiberProdDiag toSpecX ≫ fiberProdToSpecC toSpecX toSpecX = toSpecX := by
  rw [fiberProdToSpecC, ← Category.assoc, fiberProdDiag_fst, Category.id_comp]

/-- The diagonal of any projective (hence proper, hence separated) scheme over `Spec ℂ` is a
closed immersion! -/
instance instIsClosedImmersion_fiberProdDiag {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) [IsProjectiveOverSpecC toSpecX] :
    IsClosedImmersion (fiberProdDiag toSpecX) :=
  inferInstance

/-- The canonical swap isomorphism `X ×_{Spec ℂ} Y ≅ Y ×_{Spec ℂ} X`. -/
abbrev fiberProdSwap {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecX toSpecY ≅ fiberProdSpecComplex toSpecY toSpecX :=
  pullbackSymmetry toSpecX toSpecY

lemma fiberProdSwap_hom_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    (fiberProdSwap toSpecX toSpecY).hom ≫ fiberProdToSpecC toSpecY toSpecX =
      fiberProdToSpecC toSpecX toSpecY := by
  dsimp [fiberProdSwap, fiberProdToSpecC]
  rw [pullbackSymmetry_hom_comp_fst_assoc, pullback.condition]

/-- Constant horizontal slice `X ⟶ X ×_{Spec ℂ} Y`, `x ↦ (x, y₀)`. -/
def fiberProdSliceRight {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (y₀ : ComplexPoints toSpecY) :
    X ⟶ fiberProdSpecComplex toSpecX toSpecY :=
  pullback.lift (𝟙 X) (toSpecX ≫ y₀.val) (by
    rw [Category.id_comp, Category.assoc, y₀.property, Category.comp_id])

lemma fiberProdSliceRight_fst {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (y₀ : ComplexPoints toSpecY) :
    fiberProdSliceRight toSpecX toSpecY y₀ ≫ fiberProdFst toSpecX toSpecY = 𝟙 X :=
  pullback.lift_fst _ _ _

lemma fiberProdSliceRight_snd {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (y₀ : ComplexPoints toSpecY) :
    fiberProdSliceRight toSpecX toSpecY y₀ ≫ fiberProdSnd toSpecX toSpecY = toSpecX ≫ y₀.val :=
  pullback.lift_snd _ _ _

lemma fiberProdSliceRight_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (y₀ : ComplexPoints toSpecY) :
    fiberProdSliceRight toSpecX toSpecY y₀ ≫ fiberProdToSpecC toSpecX toSpecY = toSpecX := by
  rw [fiberProdToSpecC, ← Category.assoc, fiberProdSliceRight_fst, Category.id_comp]

/-- Constant vertical slice `Y ⟶ X ×_{Spec ℂ} Y`, `y ↦ (x₀, y)`. -/
def fiberProdSliceLeft {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (x₀ : ComplexPoints toSpecX) :
    Y ⟶ fiberProdSpecComplex toSpecX toSpecY :=
  pullback.lift (toSpecY ≫ x₀.val) (𝟙 Y) (by
    rw [Category.id_comp, Category.assoc, x₀.property, Category.comp_id])

lemma fiberProdSliceLeft_fst {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (x₀ : ComplexPoints toSpecX) :
    fiberProdSliceLeft toSpecX toSpecY x₀ ≫ fiberProdFst toSpecX toSpecY = toSpecY ≫ x₀.val :=
  pullback.lift_fst _ _ _

lemma fiberProdSliceLeft_snd {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (x₀ : ComplexPoints toSpecX) :
    fiberProdSliceLeft toSpecX toSpecY x₀ ≫ fiberProdSnd toSpecX toSpecY = 𝟙 Y :=
  pullback.lift_snd _ _ _

lemma fiberProdSliceLeft_comm {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    (x₀ : ComplexPoints toSpecX) :
    fiberProdSliceLeft toSpecX toSpecY x₀ ≫ fiberProdToSpecC toSpecX toSpecY = toSpecY := by
  rw [← fiberProdSnd_comm, ← Category.assoc, fiberProdSliceLeft_snd, Category.id_comp]

/-- The functorial product `f ×_{Spec ℂ} g : X₁ × Y₁ ⟶ X₂ × Y₂` of two `Spec ℂ`-morphisms. -/
def fiberProdMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁) :
    fiberProdSpecComplex toSpecX₁ toSpecY₁ ⟶ fiberProdSpecComplex toSpecX₂ toSpecY₂ :=
  pullback.map toSpecX₁ toSpecY₁ toSpecX₂ toSpecY₂ f g (𝟙 SpecComplex.{u})
    (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg])

lemma fiberProdMap_comm {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁) :
    fiberProdMap f g hf hg ≫ fiberProdToSpecC toSpecX₂ toSpecY₂ =
      fiberProdToSpecC toSpecX₁ toSpecY₁ := by
  dsimp [fiberProdMap, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, Category.assoc, hf]

/-- Left half of the factorization `f × g = (id × g) ≫ (f × id)`. -/
private def fiberProdMapLeft {X₁ Y₁ Y₂ : Scheme.{u}}
    (toSpecX₁ : X₁ ⟶ SpecComplex.{u})
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (g : Y₁ ⟶ Y₂) (hg : g ≫ toSpecY₂ = toSpecY₁) :
    fiberProdSpecComplex toSpecX₁ toSpecY₁ ⟶ fiberProdSpecComplex toSpecX₁ toSpecY₂ :=
  pullback.lift (pullback.fst toSpecX₁ toSpecY₁) (pullback.snd toSpecX₁ toSpecY₁ ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])

/-- Right half of the factorization `f × g = (id × g) ≫ (f × id)`. -/
private def fiberProdMapRight {X₁ X₂ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    (toSpecY₂ : Y₂ ⟶ SpecComplex.{u})
    (f : X₁ ⟶ X₂) (hf : f ≫ toSpecX₂ = toSpecX₁) :
    fiberProdSpecComplex toSpecX₁ toSpecY₂ ⟶ fiberProdSpecComplex toSpecX₂ toSpecY₂ :=
  pullback.lift (pullback.fst toSpecX₁ toSpecY₂ ≫ f) (pullback.snd toSpecX₁ toSpecY₂)
    (by rw [Category.assoc, hf, pullback.condition])

private lemma fiberProdMap_eq_comp {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁) :
    fiberProdMap f g hf hg =
      fiberProdMapLeft toSpecX₁ g hg ≫ fiberProdMapRight toSpecY₂ f hf := by
  apply pullback.hom_ext <;> simp [fiberProdMap, fiberProdMapLeft, fiberProdMapRight]

private lemma fiberProdMapLeft_isPullback {X₁ Y₁ Y₂ : Scheme.{u}}
    (toSpecX₁ : X₁ ⟶ SpecComplex.{u})
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (g : Y₁ ⟶ Y₂) (hg : g ≫ toSpecY₂ = toSpecY₁) :
    IsPullback (fiberProdMapLeft toSpecX₁ g hg) (pullback.snd toSpecX₁ toSpecY₁)
      (pullback.snd toSpecX₁ toSpecY₂) g := by
  have hcomm : fiberProdMapLeft toSpecX₁ g hg ≫ pullback.snd toSpecX₁ toSpecY₂ =
      pullback.snd toSpecX₁ toSpecY₁ ≫ g :=
    pullback.lift_snd _ _ _
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux'
      (PullbackCone.mk (fiberProdMapLeft toSpecX₁ g hg) (pullback.snd toSpecX₁ toSpecY₁) hcomm)
      fun s ↦ ?_)
  have hc : (s.fst ≫ pullback.fst toSpecX₁ toSpecY₂) ≫ toSpecX₁ = s.snd ≫ toSpecY₁ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc, hg]
  refine ⟨pullback.lift (s.fst ≫ pullback.fst toSpecX₁ toSpecY₂) s.snd hc, ?_, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_fst]
    apply pullback.hom_ext
    · dsimp only [fiberProdMapLeft]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · dsimp only [fiberProdMapLeft]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      exact s.condition.symm
  · dsimp only [PullbackCone.mk_snd]
    exact pullback.lift_snd _ _ hc
  · intro m hm₁ hm₂
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm₁ hm₂ ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h1 : m ≫ fiberProdMapLeft toSpecX₁ g hg ≫ pullback.fst toSpecX₁ toSpecY₂ =
          s.fst ≫ pullback.fst toSpecX₁ toSpecY₂ := by
        rw [← Category.assoc, hm₁]
      rwa [fiberProdMapLeft, pullback.lift_fst] at h1
    · rw [pullback.lift_snd]
      exact hm₂

private lemma fiberProdMapRight_isPullback {X₁ X₂ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    (toSpecY₂ : Y₂ ⟶ SpecComplex.{u})
    (f : X₁ ⟶ X₂) (hf : f ≫ toSpecX₂ = toSpecX₁) :
    IsPullback (fiberProdMapRight toSpecY₂ f hf) (pullback.fst toSpecX₁ toSpecY₂)
      (pullback.fst toSpecX₂ toSpecY₂) f := by
  have hcomm : fiberProdMapRight toSpecY₂ f hf ≫ pullback.fst toSpecX₂ toSpecY₂ =
      pullback.fst toSpecX₁ toSpecY₂ ≫ f :=
    pullback.lift_fst _ _ _
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux'
      (PullbackCone.mk (fiberProdMapRight toSpecY₂ f hf) (pullback.fst toSpecX₁ toSpecY₂) hcomm)
      fun s ↦ ?_)
  have hc : s.snd ≫ toSpecX₁ = (s.fst ≫ pullback.snd toSpecX₂ toSpecY₂) ≫ toSpecY₂ := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.condition, Category.assoc, hf]
  refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd toSpecX₂ toSpecY₂) hc, ?_, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_fst]
    apply pullback.hom_ext
    · dsimp only [fiberProdMapRight]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
      exact s.condition.symm
    · dsimp only [fiberProdMapRight]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  · dsimp only [PullbackCone.mk_snd]
    exact pullback.lift_fst _ _ hc
  · intro m hm₁ hm₂
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm₁ hm₂ ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hm₂
    · rw [pullback.lift_snd]
      have h2 : m ≫ fiberProdMapRight toSpecY₂ f hf ≫ pullback.snd toSpecX₂ toSpecY₂ =
          s.fst ≫ pullback.snd toSpecX₂ toSpecY₂ := by
        rw [← Category.assoc, hm₁]
      rwa [fiberProdMapRight, pullback.lift_snd] at h2

/-- The product `f ×_{Spec ℂ} g` of two closed immersions over `Spec ℂ` is a closed immersion! -/
instance instIsClosedImmersion_fiberProdMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁)
    [IsClosedImmersion f] [IsClosedImmersion g] :
    IsClosedImmersion (fiberProdMap f g hf hg) := by
  have : IsClosedImmersion (fiberProdMapLeft toSpecX₁ g hg) :=
    MorphismProperty.of_isPullback (fiberProdMapLeft_isPullback toSpecX₁ g hg).flip
      ‹IsClosedImmersion g›
  have : IsClosedImmersion (fiberProdMapRight toSpecY₂ f hf) :=
    MorphismProperty.of_isPullback (fiberProdMapRight_isPullback toSpecY₂ f hf).flip
      ‹IsClosedImmersion f›
  rw [fiberProdMap_eq_comp]
  infer_instance

/-- The product `f ×_{Spec ℂ} g` of two open immersions over `Spec ℂ` is an open immersion! -/
instance instIsOpenImmersion_fiberProdMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenImmersion (fiberProdMap f g hf hg) := by
  have : IsOpenImmersion (fiberProdMapLeft toSpecX₁ g hg) :=
    MorphismProperty.of_isPullback (fiberProdMapLeft_isPullback toSpecX₁ g hg).flip
      ‹IsOpenImmersion g›
  have : IsOpenImmersion (fiberProdMapRight toSpecY₂ f hf) :=
    MorphismProperty.of_isPullback (fiberProdMapRight_isPullback toSpecY₂ f hf).flip
      ‹IsOpenImmersion f›
  rw [fiberProdMap_eq_comp]
  infer_instance

/-- Exact topological range of `f ×_{Spec ℂ} g` for two open immersions `f, g` over `Spec ℂ`:
`range(f × g) = π₁⁻¹(range f) ∩ π₂⁻¹(range g)`. -/
lemma fiberProdMap_range_of_openImmersion {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {toSpecX₁ : X₁ ⟶ SpecComplex.{u}} {toSpecX₂ : X₂ ⟶ SpecComplex.{u}}
    {toSpecY₁ : Y₁ ⟶ SpecComplex.{u}} {toSpecY₂ : Y₂ ⟶ SpecComplex.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (hf : f ≫ toSpecX₂ = toSpecX₁) (hg : g ≫ toSpecY₂ = toSpecY₁)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Set.range (fiberProdMap f g hf hg).base =
      (fiberProdFst toSpecX₂ toSpecY₂).base ⁻¹' Set.range f.base ∩
        (fiberProdSnd toSpecX₂ toSpecY₂).base ⁻¹' Set.range g.base := by
  let qL := fiberProdMapLeft toSpecX₁ g hg
  let qR := fiberProdMapRight toSpecY₂ f hf
  have hqL := fiberProdMapLeft_isPullback toSpecX₁ g hg
  have hqR := fiberProdMapRight_isPullback toSpecY₂ f hf
  have hR_rng : Set.range qR.base =
      (fiberProdFst toSpecX₂ toSpecY₂).base ⁻¹' Set.range f.base := by
    have heq : qR = hqR.isoPullback.hom ≫ pullback.fst (fiberProdFst toSpecX₂ toSpecY₂) f :=
      hqR.isoPullback_hom_fst.symm
    rw [heq]
    change Set.range ((pullback.fst (fiberProdFst toSpecX₂ toSpecY₂) f).base ∘
      hqR.isoPullback.hom.base) = _
    rw [Set.range_comp,
      Set.range_eq_univ.mpr (show Function.Surjective hqR.isoPullback.hom.base from
        hqR.isoPullback.hom.homeomorph.surjective),
      Set.image_univ]
    exact IsOpenImmersion.range_pullbackFst _ _
  have hL_rng : Set.range qL.base =
      (pullback.snd toSpecX₁ toSpecY₂).base ⁻¹' Set.range g.base := by
    have heq : qL = hqL.isoPullback.hom ≫ pullback.fst (pullback.snd toSpecX₁ toSpecY₂) g :=
      hqL.isoPullback_hom_fst.symm
    rw [heq]
    change Set.range ((pullback.fst (pullback.snd toSpecX₁ toSpecY₂) g).base ∘
      hqL.isoPullback.hom.base) = _
    rw [Set.range_comp,
      Set.range_eq_univ.mpr (show Function.Surjective hqL.isoPullback.hom.base from
        hqL.isoPullback.hom.homeomorph.surjective),
      Set.image_univ]
    exact IsOpenImmersion.range_pullbackFst _ _
  rw [fiberProdMap_eq_comp]
  change Set.range (qR.base ∘ qL.base) = _
  rw [Set.range_comp, hL_rng]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hR_rng]; exact Set.mem_range_self w
    · have hqRsnd : qR ≫ fiberProdSnd toSpecX₂ toSpecY₂ = pullback.snd toSpecX₁ toSpecY₂ :=
        pullback.lift_snd _ _ _
      change (qR ≫ fiberProdSnd toSpecX₂ toSpecY₂).base w ∈ Set.range g.base
      rw [hqRsnd]; exact hw
  · rintro ⟨hz1, hz2⟩
    rw [← hR_rng] at hz1
    obtain ⟨w, rfl⟩ := hz1
    refine ⟨w, ?_, rfl⟩
    have hqRsnd : qR ≫ fiberProdSnd toSpecX₂ toSpecY₂ = pullback.snd toSpecX₁ toSpecY₂ :=
      pullback.lift_snd _ _ _
    change (qR ≫ fiberProdSnd toSpecX₂ toSpecY₂).base w ∈ Set.range g.base at hz2
    rwa [hqRsnd] at hz2

end SmoothFiberProductBasics

-- === SECTION 2: Segre Closed Immersion and Projectivity of the Fiber Product ===

section SegreClosedImmersion

/-- Ambient projective dimension `(M + 1)(N + 1) - 1` of the Segre embedding `ℙ^M × ℙ^N ↪ ℙ^K`. -/
abbrev segreAmbientDim (M N : ℕ) : ℕ := (M + 1) * (N + 1) - 1

lemma segreAmbientDim_succ (M N : ℕ) : segreAmbientDim M N + 1 = (M + 1) * (N + 1) := by
  dsimp only [segreAmbientDim]
  have hpos : 1 ≤ (M + 1) * (N + 1) := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos N)
  omega

/-- Canonical index bijection `Fin (M + 1) × Fin (N + 1) ≃ Fin (segreAmbientDim M N + 1)`. -/
def segreIndexEquiv (M N : ℕ) :
    Fin (M + 1) × Fin (N + 1) ≃ Fin (segreAmbientDim M N + 1) :=
  finProdFinEquiv.trans (finCongr (segreAmbientDim_succ M N).symm)

/-- Standard affine chart coordinate ring `A_i = (ℂ[X₀,...,X_N]_{X_i})₀` on `ℙ^N_ℂ`. -/
abbrev ProjChartRing (N : ℕ) (i : Fin (N + 1)) : Type u :=
  HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i)

/-- Standard overlap chart coordinate ring `A_{i, i'} = (ℂ[X₀,...,X_N]_{X_i X_{i'}})₀`. -/
abbrev ProjOverlapRing (N : ℕ) (i i' : Fin (N + 1)) : Type u :=
  HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i * MvPolynomial.X i')

/-- Canonical `ULift ℂ`-algebra structure on `ProjChartRing N i` matching
`awayι ≫ projSpaceToSpecC`. -/
local instance instAlgebraProjChartRing (N : ℕ) (i : Fin (N + 1)) :
    Algebra (ULift.{u} ℂ) (ProjChartRing.{u} N i) :=
  ((HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
    (.powers (MvPolynomial.X i))).comp (degZeroRingEquiv.{u} N).toRingHom).toAlgebra

/-- Canonical `ULift ℂ`-algebra structure on `ProjOverlapRing N i i'`. -/
local instance instAlgebraProjOverlapRing (N : ℕ) (i i' : Fin (N + 1)) :
    Algebra (ULift.{u} ℂ) (ProjOverlapRing.{u} N i i') :=
  ((HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
    (.powers (MvPolynomial.X i * MvPolynomial.X i'))).comp
      (degZeroRingEquiv.{u} N).toRingHom).toAlgebra

/-- Standard affine open chart immersion `D₊(X_i) ↪ ℙ^N_ℂ`. -/
abbrev projChartIncl (N : ℕ) (i : Fin (N + 1)) :
    Spec (CommRingCat.of (ProjChartRing.{u} N i)) ⟶ ProjSpaceComplex.{u} N :=
  Proj.awayι (projGrading.{u} N) (MvPolynomial.X i) (mem_projGrading_X N i) Nat.zero_lt_one

lemma projChartIncl_exists_mem (N : ℕ) (x : ProjSpaceComplex.{u} N) :
    ∃ (i : Fin (N + 1)) (y : Spec (CommRingCat.of (ProjChartRing.{u} N i))),
      (projChartIncl.{u} N i).base y = x := by
  have hsup : ⨆ i : Fin (N + 1), Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} N) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X N i⟩) (adjoin_X_eq_top.{u} N)
  have hx : x ∈ (⨆ i : Fin (N + 1),
      Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) : (ProjSpaceComplex.{u} N).Opens) := by
    rw [hsup]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  have hrange : (projChartIncl.{u} N i).opensRange =
      Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) :=
    Proj.opensRange_awayι _ _ _ _
  rw [← hrange] at hi
  obtain ⟨y, hy⟩ := hi
  exact ⟨i, y, hy⟩

/-- Standard affine open cover of `ProjSpaceComplex N` by `D₊(X_i)` (`i : Fin (N + 1)`). -/
abbrev projOpenCover (N : ℕ) : (ProjSpaceComplex.{u} N).OpenCover where
  I₀ := Fin (N + 1)
  X i := Spec (CommRingCat.of (ProjChartRing.{u} N i))
  f i := projChartIncl.{u} N i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨projChartIncl_exists_mem N, fun _ ↦ inferInstance⟩

lemma projChartIncl_comp_projSpaceToSpecC (N : ℕ) (i : Fin (N + 1)) :
    projChartIncl.{u} N i ≫ projSpaceToSpecC.{u} N =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) (ProjChartRing.{u} N i))) := by
  dsimp [projChartIncl, projSpaceToSpecC]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- Product chart scheme `D₊(X_i) ×_{Spec ℂ} D₊(Y_j)`. -/
abbrev ProjProdChart (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) : Scheme.{u} :=
  fiberProdSpecComplex (projChartIncl.{u} M ij.1 ≫ projSpaceToSpecC.{u} M)
    (projChartIncl.{u} N ij.2 ≫ projSpaceToSpecC.{u} N)

/-- Product chart open immersion `D₊(X_i) ×_{Spec ℂ} D₊(Y_j) ↪ ℙ^M_ℂ ×_{Spec ℂ} ℙ^N_ℂ`. -/
abbrev projProdChartIncl (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) :
    ProjProdChart.{u} M N ij ⟶
      fiberProdSpecComplex (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) :=
  fiberProdMap (projChartIncl.{u} M ij.1) (projChartIncl.{u} N ij.2) rfl rfl

/-- Canonical open cover of `ℙ^M_ℂ ×_{Spec ℂ} ℙ^N_ℂ` by product affine charts
`D₊(X_i) ×_{Spec ℂ} D₊(Y_j)`. -/
abbrev projProdOpenCover (M N : ℕ) :
    (fiberProdSpecComplex (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).OpenCover where
  I₀ := Fin (M + 1) × Fin (N + 1)
  X ij := ProjProdChart.{u} M N ij
  f ij := projProdChartIncl.{u} M N ij
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z ↦ ?_, fun _ ↦ inferInstance⟩
    obtain ⟨i, u, hu⟩ := projChartIncl_exists_mem M
      ((fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base z)
    obtain ⟨j, v, hv⟩ := projChartIncl_exists_mem N
      ((fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base z)
    have hz : z ∈ Set.range (projProdChartIncl.{u} M N (i, j)).base := by
      rw [projProdChartIncl, fiberProdMap_range_of_openImmersion]
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨w, hw⟩ := hz
    exact ⟨(i, j), w, hw⟩

/-- Canonical isomorphism `D₊(X_i) ×_{Spec ℂ} D₊(Y_j) ≅ Spec (A_i ⊗_ℂ B_j)`. -/
def projProdChartIso (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    ProjProdChart.{u} M N (i, j) ≅
      Spec (CommRingCat.of (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j)) :=
  (pullback.congrHom (projChartIncl_comp_projSpaceToSpecC M i)
    (projChartIncl_comp_projSpaceToSpecC N j)).trans
    (pullbackSpecIso (ULift.{u} ℂ) (ProjChartRing.{u} M i) (ProjChartRing.{u} N j))

lemma projProdChartIso_inv_fst (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    (projProdChartIso.{u} M N i j).inv ≫ projProdChartIncl.{u} M N (i, j) ≫
        fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i) (B := ProjChartRing.{u} N j))) ≫
        projChartIncl.{u} M i := by
  dsimp only [projProdChartIso, projProdChartIncl, fiberProdMap, fiberProdFst, Iso.trans_inv]
  rw [pullback.lift_fst, Category.assoc]
  have hcg : (pullback.congrHom (projChartIncl_comp_projSpaceToSpecC.{u} M i)
      (projChartIncl_comp_projSpaceToSpecC.{u} N j)).inv ≫
      pullback.fst (projChartIncl.{u} M i ≫ projSpaceToSpecC.{u} M)
        (projChartIncl.{u} N j ≫ projSpaceToSpecC.{u} N) =
      pullback.fst _ _ := by
    simp [pullback.congrHom]
  rw [← Category.assoc (pullback.congrHom _ _).inv, hcg, pullbackSpecIso_inv_fst_assoc]

lemma projProdChartIso_inv_snd (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    (projProdChartIso.{u} M N i j).inv ≫ projProdChartIncl.{u} M N (i, j) ≫
        fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i) (B := ProjChartRing.{u} N j)).toRingHom) ≫
        projChartIncl.{u} N j := by
  dsimp only [projProdChartIso, projProdChartIncl, fiberProdMap, fiberProdSnd, Iso.trans_inv]
  rw [pullback.lift_snd, Category.assoc]
  have hcg : (pullback.congrHom (projChartIncl_comp_projSpaceToSpecC.{u} M i)
      (projChartIncl_comp_projSpaceToSpecC.{u} N j)).inv ≫
      pullback.snd (projChartIncl.{u} M i ≫ projSpaceToSpecC.{u} M)
        (projChartIncl.{u} N j ≫ projSpaceToSpecC.{u} N) =
      pullback.snd _ _ := by
    simp [pullback.congrHom]
  rw [← Category.assoc (pullback.congrHom _ _).inv, hcg, pullbackSpecIso_inv_snd_assoc]
  rfl

/-- The chart Segre polynomial evaluation `ℂ[Z_{a,b}] →+* A_i ⊗_ℂ B_j`, sending
`Z_{(a,b)} ↦ (X_a / X_i) ⊗ (Y_b / Y_j)` (so `Z_{(i,j)} ↦ 1 ⊗ 1 = 1`!). -/
def segrePolyEval (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    ProjRing.{u} (segreAmbientDim M N) →+*
      (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j) :=
  (MvPolynomial.aeval fun k : Fin (segreAmbientDim M N + 1) ↦
    let ab := (segreIndexEquiv M N).symm k
    coordRatio.{u} M i ab.1 ⊗ₜ[ULift.{u} ℂ] coordRatio.{u} N j ab.2).toRingHom

lemma segrePolyEval_X (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1))
    (k : Fin (segreAmbientDim M N + 1)) :
    segrePolyEval.{u} M N i j (MvPolynomial.X k) =
      coordRatio.{u} M i ((segreIndexEquiv M N).symm k).1 ⊗ₜ[ULift.{u} ℂ]
        coordRatio.{u} N j ((segreIndexEquiv M N).symm k).2 := by
  simp [segrePolyEval]

lemma segrePolyEval_X_self (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    segrePolyEval.{u} M N i j (MvPolynomial.X (segreIndexEquiv M N (i, j))) = 1 := by
  rw [segrePolyEval_X, Equiv.symm_apply_apply, coordRatio_self, coordRatio_self,
    Algebra.TensorProduct.one_def]

/-- **Chart Segre Ring Homomorphism** `σ_{i,j} : C_{segre(i,j)} →+* A_i ⊗_ℂ B_j`, obtained by
lifting `segrePolyEval` to `Localization.Away (Z_{(i,j)})` (using `Z_{(i,j)} ↦ 1`, a unit!) and
restricting to degree `0`. -/
def segreChartRingHom (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    ProjChartRing.{u} (segreAmbientDim M N) (segreIndexEquiv M N (i, j)) →+*
      (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j) :=
  let k₀ := segreIndexEquiv M N (i, j)
  let x₀ : ProjRing.{u} (segreAmbientDim M N) := MvPolynomial.X k₀
  (IsLocalization.Away.lift (S := Localization.Away x₀) x₀ (g := segrePolyEval.{u} M N i j)
    (by rw [segrePolyEval_X_self]; exact isUnit_one)).comp
    (algebraMap (ProjChartRing.{u} (segreAmbientDim M N) k₀) (Localization.Away x₀))

lemma segreChartRingHom_fromZero (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1))
    (c : projGrading.{u} (segreAmbientDim M N) 0) :
    segreChartRingHom.{u} M N i j
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} (segreAmbientDim M N))
        (.powers (MvPolynomial.X (segreIndexEquiv M N (i, j)))) c) =
      algebraMap (ULift.{u} ℂ) (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j)
        ((degZeroRingEquiv.{u} (segreAmbientDim M N)).symm c) := by
  let x₀ : ProjRing.{u} (segreAmbientDim M N) := MvPolynomial.X (segreIndexEquiv M N (i, j))
  change IsLocalization.Away.lift (S := Localization.Away x₀) x₀ (g := segrePolyEval.{u} M N i j)
    (by rw [segrePolyEval_X_self]; exact isUnit_one)
    (HomogeneousLocalization.fromZeroRingHom _ _ c).val = _
  rw [val_fromZeroRingHom, Localization.mk_one_eq_algebraMap,
    IsLocalization.Away.lift_eq (S := Localization.Away x₀) x₀]
  have hc : c.val = MvPolynomial.C ((degZeroRingEquiv.{u} (segreAmbientDim M N)).symm c) :=
    congrArg Subtype.val ((degZeroRingEquiv.{u} (segreAmbientDim M N)).apply_symm_apply c).symm
  rw [hc]
  simp [segrePolyEval]

lemma segreChartRingHom_coordRatio (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1))
    (k : Fin (segreAmbientDim M N + 1)) :
    segreChartRingHom.{u} M N i j
      (coordRatio.{u} (segreAmbientDim M N) (segreIndexEquiv M N (i, j)) k) =
      coordRatio.{u} M i ((segreIndexEquiv M N).symm k).1 ⊗ₜ[ULift.{u} ℂ]
        coordRatio.{u} N j ((segreIndexEquiv M N).symm k).2 := by
  let K := segreAmbientDim M N
  let k₀ := segreIndexEquiv M N (i, j)
  let x₀ : ProjRing.{u} K := MvPolynomial.X k₀
  let g : Localization.Away x₀ →+*
      (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j) :=
    IsLocalization.Away.lift (S := Localization.Away x₀) x₀ (g := segrePolyEval.{u} M N i j)
      (by rw [segrePolyEval_X_self]; exact isUnit_one)
  have hmul :
      segreChartRingHom.{u} M N i j (coordRatio.{u} K k₀ k) *
        segrePolyEval.{u} M N i j x₀ =
      segrePolyEval.{u} M N i j (MvPolynomial.X k) := by
    change g (coordRatio.{u} K k₀ k).val * segrePolyEval.{u} M N i j x₀ = _
    rw [coordRatio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    have hX : segrePolyEval.{u} M N i j x₀ =
        g (algebraMap (ProjRing.{u} K) (Localization.Away x₀) (x₀ ^ 1)) := by
      rw [pow_one]
      exact (IsLocalization.Away.lift_eq (S := Localization.Away x₀) x₀ _ x₀).symm
    rw [hX, ← map_mul, mul_comm]
    let x1 : Submonoid.powers x₀ := ⟨x₀ ^ 1, ⟨1, rfl⟩⟩
    have hspec : algebraMap (ProjRing.{u} K) (Localization.Away x₀) (x1 : ProjRing.{u} K) *
        IsLocalization.mk' (Localization.Away x₀) (MvPolynomial.X k) x1 =
        algebraMap (ProjRing.{u} K) (Localization.Away x₀) (MvPolynomial.X k) :=
      IsLocalization.mk'_spec' (Localization.Away x₀) (MvPolynomial.X k) x1
    change g (algebraMap _ _ (x1 : ProjRing.{u} K) * IsLocalization.mk' _ (MvPolynomial.X k) x1) = _
    rw [hspec]
    exact IsLocalization.Away.lift_eq (S := Localization.Away x₀) x₀ _ (MvPolynomial.X k)
  rw [segrePolyEval_X_self, mul_one, segrePolyEval_X] at hmul
  exact hmul

/-- Helper: every element of `ProjChartRing N i` lies in the `ULift ℂ`-subalgebra generated by
`{coordRatio N i a}`! -/
lemma adjoin_coordRatio_eq_top (N : ℕ) (i : Fin (N + 1)) :
    Algebra.adjoin (ULift.{u} ℂ) (Set.range (coordRatio.{u} N i)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  have htop := HomogeneousLocalization.Away.span_mk_prod_pow_eq_top (mem_projGrading_X N i)
    MvPolynomial.X (adjoin_X_eq_top.{u} N) (fun _ ↦ 1) (fun j ↦ mem_projGrading_X N j)
  have hz : z ∈ (⊤ : Submodule (projGrading.{u} N 0) (ProjChartRing.{u} N i)) := trivial
  rw [← htop] at hz
  induction hz using Submodule.span_induction with
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    have hsmul : c • x = algebraMap (ULift.{u} ℂ) (ProjChartRing.{u} N i)
        ((degZeroRingEquiv.{u} N).symm c) * x := by
      change HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
        (.powers (MvPolynomial.X i)) c * x = _
      congr 1
      change HomogeneousLocalization.fromZeroRingHom _ _ c =
        HomogeneousLocalization.fromZeroRingHom _ _
          (degZeroRingEquiv.{u} N ((degZeroRingEquiv.{u} N).symm c))
      rw [(degZeroRingEquiv.{u} N).apply_symm_apply]
    rw [hsmul]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hx
  | mem x hx =>
    rcases hx with ⟨a, ai, hai, rfl⟩
    have heq : HomogeneousLocalization.Away.mk (projGrading.{u} N)
        (mem_projGrading_X N i) a (∏ j : Fin (N + 1), MvPolynomial.X j ^ ai j)
        (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ mem_projGrading_X N j) =
        ∏ j : Fin (N + 1), (coordRatio.{u} N i j) ^ ai j := by
      ext
      rw [HomogeneousLocalization.Away.val_mk]
      have hpow : ∀ j : Fin (N + 1),
          ((coordRatio.{u} N i j) ^ ai j).val =
            Localization.mk (MvPolynomial.X j ^ ai j)
              (⟨MvPolynomial.X i ^ ai j, Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩ :
                Submonoid.powers (MvPolynomial.X i : ProjRing.{u} N)) := by
        intro j
        rw [HomogeneousLocalization.val_pow, coordRatio, HomogeneousLocalization.Away.val_mk]
        induction ai j with
        | zero =>
          simp only [pow_zero]
          rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp⟩
        | succ m ih =>
          rw [pow_succ, ih, Localization.mk_mul, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          exact ⟨1, by simp [pow_succ]⟩
      have hgen : ∀ s : Finset (Fin (N + 1)),
          (∏ j ∈ s, (coordRatio.{u} N i j) ^ ai j).val =
            Localization.mk (∏ j ∈ s, MvPolynomial.X j ^ ai j)
              (⟨MvPolynomial.X i ^ (∑ j ∈ s, ai j),
                Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩ :
                Submonoid.powers (MvPolynomial.X i : ProjRing.{u} N)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
          rw [HomogeneousLocalization.val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          exact ⟨1, by simp⟩
        | cons j s hj ih =>
          rw [Finset.prod_cons, HomogeneousLocalization.val_mul, hpow j, ih,
            Finset.prod_cons, Finset.sum_cons, Localization.mk_mul, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          exact ⟨1, by simp [pow_add]⟩
      rw [hgen Finset.univ, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      have hsum : ∑ j : Fin (N + 1), ai j = a := by simpa using hai
      exact ⟨1, by simp [hsum]⟩
    rw [heq]
    exact prod_mem fun j _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _

/-- **SURJECTIVITY OF THE SEGRE CHART RING HOMOMORPHISM**:
Because `σ_{i,j}(Z_{(a,j)} / Z_{(i,j)}) = (X_a / X_i) ⊗ 1` and
`σ_{i,j}(Z_{(i,b)} / Z_{(i,j)}) = 1 ⊗ (Y_b / Y_j)`, `segreChartRingHom` is **SURJECTIVE**! -/
theorem segreChartRingHom_surjective (M N : ℕ) (i : Fin (M + 1)) (j : Fin (N + 1)) :
    Function.Surjective (segreChartRingHom.{u} M N i j) := by
  let S : Subalgebra (ULift.{u} ℂ)
      (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j) :=
    { toSubsemiring := (segreChartRingHom.{u} M N i j).range.toSubsemiring
      algebraMap_mem' := fun c ↦ ⟨HomogeneousLocalization.fromZeroRingHom _ _
        (degZeroRingEquiv.{u} (segreAmbientDim M N) c), by
        rw [segreChartRingHom_fromZero, (degZeroRingEquiv.{u} _).symm_apply_apply]⟩ }
  suffices htop : S = ⊤ by
    intro y
    have hy : y ∈ S := by rw [htop]; trivial
    exact hy
  rw [eq_top_iff]
  rintro y -
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ => exact S.add_mem h₁ h₂
  | tmul a b =>
    have ha_mem : a ⊗ₜ[ULift.{u} ℂ] (1 : ProjChartRing.{u} N j) ∈ S := by
      have ha : a ∈ Algebra.adjoin (ULift.{u} ℂ) (Set.range (coordRatio.{u} M i)) := by
        rw [adjoin_coordRatio_eq_top]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨a₀, rfl⟩
        refine ⟨coordRatio.{u} (segreAmbientDim M N) (segreIndexEquiv M N (i, j))
          (segreIndexEquiv M N (a₀, j)), ?_⟩
        rw [segreChartRingHom_coordRatio, Equiv.symm_apply_apply, coordRatio_self]
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          ← Algebra.TensorProduct.one_def, ← Algebra.algebraMap_eq_smul_one]
        exact S.algebraMap_mem c
      | add x₁ x₂ _ _ h₁ h₂ =>
        rw [TensorProduct.add_tmul]; exact S.add_mem h₁ h₂
      | mul x₁ x₂ _ _ h₁ h₂ =>
        have hm : (x₁ * x₂) ⊗ₜ[ULift.{u} ℂ] (1 : ProjChartRing.{u} N j) =
            (x₁ ⊗ₜ 1) * (x₂ ⊗ₜ 1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hm]; exact S.mul_mem h₁ h₂
    have hb_mem : (1 : ProjChartRing.{u} M i) ⊗ₜ[ULift.{u} ℂ] b ∈ S := by
      have hb : b ∈ Algebra.adjoin (ULift.{u} ℂ) (Set.range (coordRatio.{u} N j)) := by
        rw [adjoin_coordRatio_eq_top]; trivial
      induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨b₀, rfl⟩
        refine ⟨coordRatio.{u} (segreAmbientDim M N) (segreIndexEquiv M N (i, j))
          (segreIndexEquiv M N (i, b₀)), ?_⟩
        rw [segreChartRingHom_coordRatio, Equiv.symm_apply_apply, coordRatio_self]
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          ← Algebra.TensorProduct.one_def, ← Algebra.algebraMap_eq_smul_one]
        exact S.algebraMap_mem c
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [TensorProduct.tmul_add]; exact S.add_mem h₁ h₂
      | mul y₁ y₂ _ _ h₁ h₂ =>
        have hm : (1 : ProjChartRing.{u} M i) ⊗ₜ[ULift.{u} ℂ] (y₁ * y₂) =
            (1 ⊗ₜ y₁) * (1 ⊗ₜ y₂) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hm]; exact S.mul_mem h₁ h₂
    have hmul : a ⊗ₜ[ULift.{u} ℂ] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul]
    exact S.mul_mem ha_mem hb_mem

/-- Local Segre morphism `D₊(X_i) ×_{Spec ℂ} D₊(Y_j) ⟶ ℙ^K_ℂ` on chart `(i, j)`. -/
def segreLocalHom (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) :
    ProjProdChart.{u} M N ij ⟶ ProjSpaceComplex.{u} (segreAmbientDim M N) :=
  (projProdChartIso.{u} M N ij.1 ij.2).hom ≫
    Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N ij.1 ij.2)) ≫
      projChartIncl.{u} (segreAmbientDim M N) (segreIndexEquiv M N ij)

lemma segreLocalHom_comm (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) :
    segreLocalHom.{u} M N ij ≫ projSpaceToSpecC.{u} (segreAmbientDim M N) =
      projProdChartIncl.{u} M N ij ≫
        fiberProdToSpecC (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) := by
  dsimp only [segreLocalHom]
  rw [Category.assoc, Category.assoc, projChartIncl_comp_projSpaceToSpecC, ← Spec.map_comp]
  have hring : CommRingCat.ofHom
      (algebraMap (ULift.{u} ℂ) (ProjChartRing.{u} (segreAmbientDim M N)
        (segreIndexEquiv M N ij))) ≫
      CommRingCat.ofHom (segreChartRingHom.{u} M N ij.1 ij.2) =
      CommRingCat.ofHom (algebraMap (ULift.{u} ℂ)
        (ProjChartRing.{u} M ij.1 ⊗[ULift.{u} ℂ] ProjChartRing.{u} N ij.2)) := by
    apply CommRingCat.hom_ext
    ext c
    change segreChartRingHom.{u} M N ij.1 ij.2
      (HomogeneousLocalization.fromZeroRingHom _ _ (degZeroRingEquiv.{u} _ c)) = _
    rw [segreChartRingHom_fromZero, (degZeroRingEquiv.{u} _).symm_apply_apply]
    rfl
  rw [hring]
  dsimp only [projProdChartIso, Iso.trans_hom]
  rw [Category.assoc, pullbackSpecIso_hom_base, ← Category.assoc (pullback.congrHom _ _).hom]
  have hcg : (pullback.congrHom (projChartIncl_comp_projSpaceToSpecC.{u} M ij.1)
      (projChartIncl_comp_projSpaceToSpecC.{u} N ij.2)).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ)
        (ProjChartRing.{u} M ij.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) (ProjChartRing.{u} N ij.2)))) =
      pullback.fst _ _ := by
    simp [pullback.congrHom]
  rw [hcg, ← projChartIncl_comp_projSpaceToSpecC]
  dsimp only [projProdChartIncl, fiberProdMap, fiberProdToSpecC]
  rw [pullback.lift_fst_assoc, Category.assoc]

/-- Helper: `awayMap` into `ProjOverlapRing` is a `ULift ℂ`-algebra homomorphism. -/
private def projAwayAlgHomLeft (N : ℕ) (i i' : Fin (N + 1)) :
    ProjChartRing.{u} N i →ₐ[ULift.{u} ℂ] ProjOverlapRing.{u} N i i' where
  toRingHom := HomogeneousLocalization.awayMap (projGrading.{u} N)
    (mem_projGrading_X N i') (x := MvPolynomial.X i * MvPolynomial.X i') rfl
  commutes' c := by
    change HomogeneousLocalization.awayMap _ _ rfl
      (HomogeneousLocalization.fromZeroRingHom _ _ (degZeroRingEquiv.{u} N c)) = _
    rw [HomogeneousLocalization.awayMap_fromZeroRingHom]; rfl

private def projAwayAlgHomRight (N : ℕ) (i i' : Fin (N + 1)) :
    ProjChartRing.{u} N i' →ₐ[ULift.{u} ℂ] ProjOverlapRing.{u} N i i' where
  toRingHom := HomogeneousLocalization.awayMap (projGrading.{u} N)
    (mem_projGrading_X N i) (x := MvPolynomial.X i * MvPolynomial.X i') (mul_comm _ _)
  commutes' c := by
    change HomogeneousLocalization.awayMap _ _ (mul_comm _ _)
      (HomogeneousLocalization.fromZeroRingHom _ _ (degZeroRingEquiv.{u} N c)) = _
    rw [HomogeneousLocalization.awayMap_fromZeroRingHom]; rfl

/-- Helper: in `ProjOverlapRing N i i'`, `awayMap (coordRatio N i i')` is a unit with inverse
`awayMap (coordRatio N i' i)`. -/
private lemma projAwayAlgHom_coordRatio_mul_inv (N : ℕ) (i i' : Fin (N + 1)) :
    projAwayAlgHomLeft.{u} N i i' (coordRatio.{u} N i i') *
      projAwayAlgHomRight.{u} N i i' (coordRatio.{u} N i' i) = 1 := by
  have h := awayMap_coordRatio_mul.{u} N i i' i
  rw [coordRatio_self, map_one] at h
  exact h.symm

/-- Helper: `isLocalizationElem` for degree-1 generators `X_a, X_b` equals `coordRatio N a b`. -/
private lemma isLocalizationElem_eq_coordRatio (N : ℕ) (a b : Fin (N + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem (mem_projGrading_X.{u} N a)
        (mem_projGrading_X.{u} N b) =
      coordRatio.{u} N a b := by
  ext
  simp [HomogeneousLocalization.Away.isLocalizationElem, coordRatio,
    HomogeneousLocalization.Away.val_mk]

/-- Overlap compatibility of `segreLocalHom` on `U_{i,j} ×_{ℙ^M × ℙ^N} U_{i',j'}`! -/
theorem segreLocalHom_glue (M N : ℕ) (x y : Fin (M + 1) × Fin (N + 1)) :
    pullback.fst (projProdChartIncl.{u} M N x) (projProdChartIncl.{u} M N y) ≫
        segreLocalHom.{u} M N x =
      pullback.snd (projProdChartIncl.{u} M N x) (projProdChartIncl.{u} M N y) ≫
        segreLocalHom.{u} M N y := by
  rcases x with ⟨i, j⟩
  rcases y with ⟨i', j'⟩
  let K := segreAmbientDim M N
  let k := segreIndexEquiv M N (i, j)
  let k' := segreIndexEquiv M N (i', j')
  let A_ov := ProjOverlapRing.{u} M i i'
  let B_ov := ProjOverlapRing.{u} N j j'
  let R_ov := A_ov ⊗[ULift.{u} ℂ] B_ov
  let φL : (ProjChartRing.{u} M i ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j) →+* R_ov :=
    (Algebra.TensorProduct.map (projAwayAlgHomLeft.{u} M i i')
      (projAwayAlgHomLeft.{u} N j j')).toRingHom
  let φR : (ProjChartRing.{u} M i' ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j') →+* R_ov :=
    (Algebra.TensorProduct.map (projAwayAlgHomRight.{u} M i i')
      (projAwayAlgHomRight.{u} N j j')).toRingHom
  let ι_ov_M : Spec (CommRingCat.of A_ov) ⟶ ProjSpaceComplex.{u} M :=
    Proj.awayι (projGrading.{u} M) (MvPolynomial.X i * MvPolynomial.X i')
      (SetLike.mul_mem_graded (mem_projGrading_X M i) (mem_projGrading_X M i')) (by decide)
  let ι_ov_N : Spec (CommRingCat.of B_ov) ⟶ ProjSpaceComplex.{u} N :=
    Proj.awayι (projGrading.{u} N) (MvPolynomial.X j * MvPolynomial.X j')
      (SetLike.mul_mem_graded (mem_projGrading_X N j) (mem_projGrading_X N j')) (by decide)
  have hM_spec : ι_ov_M ≫ projSpaceToSpecC.{u} M =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) A_ov)) := by
    dsimp [ι_ov_M, projSpaceToSpecC]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]; rfl
  have hN_spec : ι_ov_N ≫ projSpaceToSpecC.{u} N =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) B_ov)) := by
    dsimp [ι_ov_N, projSpaceToSpecC]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]; rfl
  let gL : Spec (CommRingCat.of R_ov) ⟶ ProjProdChart.{u} M N (i, j) :=
    Spec.map (CommRingCat.ofHom φL) ≫ (projProdChartIso.{u} M N i j).inv
  let gR : Spec (CommRingCat.of R_ov) ⟶ ProjProdChart.{u} M N (i', j') :=
    Spec.map (CommRingCat.ofHom φR) ≫ (projProdChartIso.{u} M N i' j').inv
  have hg_cond : gL ≫ projProdChartIncl.{u} M N (i, j) =
      gR ≫ projProdChartIncl.{u} M N (i', j') := by
    apply pullback.hom_ext
    · change (gL ≫ projProdChartIncl.{u} M N (i, j)) ≫
          fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
        (gR ≫ projProdChartIncl.{u} M N (i', j')) ≫
          fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)
      rw [Category.assoc, Category.assoc]
      dsimp only [gL, gR]
      rw [Category.assoc, projProdChartIso_inv_fst, Category.assoc, projProdChartIso_inv_fst,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      have h1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i) (B := ProjChartRing.{u} N j)) ≫
          CommRingCat.ofHom φL =
          CommRingCat.ofHom (projAwayAlgHomLeft.{u} M i i').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)) := by
        apply CommRingCat.hom_ext; ext a; simp [φL]; rfl
      have h2 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i') (B := ProjChartRing.{u} N j')) ≫
          CommRingCat.ofHom φR =
          CommRingCat.ofHom (projAwayAlgHomRight.{u} M i i').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)) := by
        apply CommRingCat.hom_ext; ext a; simp [φR]; rfl
      rw [h1, h2, Spec.map_comp_assoc, Spec.map_comp_assoc]
      congr 1
      exact (Proj.SpecMap_awayMap_awayι (projGrading.{u} M) (mem_projGrading_X M i)
        Nat.zero_lt_one (mem_projGrading_X M i') rfl).trans
        (Proj.SpecMap_awayMap_awayι (projGrading.{u} M) (mem_projGrading_X M i')
          Nat.zero_lt_one (mem_projGrading_X M i) (mul_comm _ _)).symm
    · change (gL ≫ projProdChartIncl.{u} M N (i, j)) ≫
          fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
        (gR ≫ projProdChartIncl.{u} M N (i', j')) ≫
          fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)
      rw [Category.assoc, Category.assoc]
      dsimp only [gL, gR]
      rw [Category.assoc, projProdChartIso_inv_snd, Category.assoc, projProdChartIso_inv_snd,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      have h1 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i)
            (B := ProjChartRing.{u} N j)).toRingHom ≫
          CommRingCat.ofHom φL =
          CommRingCat.ofHom (projAwayAlgHomLeft.{u} N j j').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeRight
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)).toRingHom := by
        apply CommRingCat.hom_ext; ext b; simp [φL]
      have h2 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
            (B := ProjChartRing.{u} N j')).toRingHom ≫
          CommRingCat.ofHom φR =
          CommRingCat.ofHom (projAwayAlgHomRight.{u} N j j').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeRight
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)).toRingHom := by
        apply CommRingCat.hom_ext; ext b; simp [φR]
      rw [h1, h2, Spec.map_comp_assoc, Spec.map_comp_assoc]
      congr 1
      exact (Proj.SpecMap_awayMap_awayι (projGrading.{u} N) (mem_projGrading_X N j)
        Nat.zero_lt_one (mem_projGrading_X N j') rfl).trans
        (Proj.SpecMap_awayMap_awayι (projGrading.{u} N) (mem_projGrading_X N j')
          Nat.zero_lt_one (mem_projGrading_X N j) (mul_comm _ _)).symm
  let toOv : Spec (CommRingCat.of R_ov) ⟶
      pullback (projProdChartIncl.{u} M N (i, j)) (projProdChartIncl.{u} M N (i', j')) :=
    pullback.lift gL gR hg_cond
  let isoOvProd : Spec (CommRingCat.of R_ov) ≅
      fiberProdSpecComplex (ι_ov_M ≫ projSpaceToSpecC.{u} M) (ι_ov_N ≫ projSpaceToSpecC.{u} N) :=
    (pullbackSpecIso (ULift.{u} ℂ) A_ov B_ov).symm.trans
      (pullback.congrHom hM_spec hN_spec).symm
  let openOv := fiberProdMap
    (toSpecX₂ := projSpaceToSpecC.{u} M) (toSpecY₂ := projSpaceToSpecC.{u} N)
    ι_ov_M ι_ov_N rfl rfl
  have hopenOv_eq : gL ≫ projProdChartIncl.{u} M N (i, j) = isoOvProd.hom ≫ openOv := by
    apply pullback.hom_ext
    · change (gL ≫ projProdChartIncl.{u} M N (i, j)) ≫
          fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
        (isoOvProd.hom ≫ openOv) ≫ fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)
      rw [Category.assoc]
      dsimp only [gL]
      rw [Category.assoc, projProdChartIso_inv_fst, ← Spec.map_comp_assoc]
      have h1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i) (B := ProjChartRing.{u} N j)) ≫
          CommRingCat.ofHom φL =
          CommRingCat.ofHom (projAwayAlgHomLeft.{u} M i i').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)) := by
        apply CommRingCat.hom_ext; ext a; simp [φL]; rfl
      rw [h1, Spec.map_comp_assoc]
      dsimp only [projAwayAlgHomLeft, projChartIncl]
      rw [Proj.SpecMap_awayMap_awayι (projGrading.{u} M) (mem_projGrading_X M i)
          Nat.zero_lt_one (mem_projGrading_X M i') rfl]
      dsimp only [isoOvProd, openOv, fiberProdMap, Iso.trans_hom, Iso.symm_hom, fiberProdFst]
      rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have hcg : (pullback.congrHom hM_spec hN_spec).inv ≫
          pullback.fst (ι_ov_M ≫ projSpaceToSpecC.{u} M) (ι_ov_N ≫ projSpaceToSpecC.{u} N) =
          pullback.fst _ _ := by
        simp [pullback.congrHom]
      rw [← Category.assoc (pullback.congrHom _ _).inv, hcg, pullbackSpecIso_inv_fst_assoc]
    · change (gL ≫ projProdChartIncl.{u} M N (i, j)) ≫
          fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) =
        (isoOvProd.hom ≫ openOv) ≫ fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)
      rw [Category.assoc]
      dsimp only [gL]
      rw [Category.assoc, projProdChartIso_inv_snd, ← Spec.map_comp_assoc]
      have h1 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i)
            (B := ProjChartRing.{u} N j)).toRingHom ≫
          CommRingCat.ofHom φL =
          CommRingCat.ofHom (projAwayAlgHomLeft.{u} N j j').toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeRight
              (R := ULift.{u} ℂ) (A := A_ov) (B := B_ov)).toRingHom := by
        apply CommRingCat.hom_ext; ext b; simp [φL]
      rw [h1, Spec.map_comp_assoc]
      dsimp only [projAwayAlgHomLeft, projChartIncl]
      rw [Proj.SpecMap_awayMap_awayι (projGrading.{u} N) (mem_projGrading_X N j)
          Nat.zero_lt_one (mem_projGrading_X N j') rfl]
      dsimp only [isoOvProd, openOv, fiberProdMap, Iso.trans_hom, Iso.symm_hom, fiberProdSnd]
      rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have hcg : (pullback.congrHom hM_spec hN_spec).inv ≫
          pullback.snd (ι_ov_M ≫ projSpaceToSpecC.{u} M) (ι_ov_N ≫ projSpaceToSpecC.{u} N) =
          pullback.snd _ _ := by
        simp [pullback.congrHom]
      rw [← Category.assoc (pullback.congrHom _ _).inv, hcg, pullbackSpecIso_inv_snd_assoc]
      rfl
  have htoOv_comp : toOv ≫ pullback.fst (projProdChartIncl.{u} M N (i, j))
      (projProdChartIncl.{u} M N (i', j')) ≫ projProdChartIncl.{u} M N (i, j) =
      isoOvProd.hom ≫ openOv := by
    rw [pullback.lift_fst_assoc, hopenOv_eq]
  have : IsOpenImmersion toOv := by
    have h1 : IsOpenImmersion (toOv ≫ pullback.fst (projProdChartIncl.{u} M N (i, j))
        (projProdChartIncl.{u} M N (i', j')) ≫ projProdChartIncl.{u} M N (i, j)) := by
      rw [htoOv_comp]; infer_instance
    exact IsOpenImmersion.of_comp _
      (pullback.fst (projProdChartIncl.{u} M N (i, j))
        (projProdChartIncl.{u} M N (i', j')) ≫ projProdChartIncl.{u} M N (i, j))
  have hrange_openOv : Set.range openOv.base =
      Set.range (projProdChartIncl.{u} M N (i, j)).base ∩
        Set.range (projProdChartIncl.{u} M N (i', j')).base := by
    rw [show openOv = fiberProdMap ι_ov_M ι_ov_N rfl rfl from rfl,
      projProdChartIncl, projProdChartIncl,
      fiberProdMap_range_of_openImmersion, fiberProdMap_range_of_openImmersion,
      fiberProdMap_range_of_openImmersion]
    have hM_ov : Set.range ι_ov_M.base =
        Set.range (projChartIncl.{u} M i).base ∩ Set.range (projChartIncl.{u} M i').base := by
      change (ι_ov_M.opensRange : Set (ProjSpaceComplex.{u} M)) =
        ((projChartIncl.{u} M i).opensRange : Set (ProjSpaceComplex.{u} M)) ∩
          ((projChartIncl.{u} M i').opensRange : Set (ProjSpaceComplex.{u} M))
      dsimp only [ι_ov_M, projChartIncl]
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.basicOpen_mul]
      rfl
    have hN_ov : Set.range ι_ov_N.base =
        Set.range (projChartIncl.{u} N j).base ∩ Set.range (projChartIncl.{u} N j').base := by
      change (ι_ov_N.opensRange : Set (ProjSpaceComplex.{u} N)) =
        ((projChartIncl.{u} N j).opensRange : Set (ProjSpaceComplex.{u} N)) ∩
          ((projChartIncl.{u} N j').opensRange : Set (ProjSpaceComplex.{u} N))
      dsimp only [ι_ov_N, projChartIncl]
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.basicOpen_mul]
      rfl
    rw [hM_ov, hN_ov, Set.preimage_inter, Set.preimage_inter]
    ext z; dsimp only; simp only [Set.mem_inter_iff]; tauto
  have hsurj_toOv : Function.Surjective toOv.base := by
    intro w
    let z := (pullback.fst (projProdChartIncl.{u} M N (i, j))
      (projProdChartIncl.{u} M N (i', j')) ≫ projProdChartIncl.{u} M N (i, j)).base w
    have hz : z ∈ Set.range openOv.base := by
      rw [hrange_openOv]
      refine ⟨⟨(pullback.fst (projProdChartIncl.{u} M N (i, j))
          (projProdChartIncl.{u} M N (i', j'))).base w, rfl⟩,
        ⟨(pullback.snd (projProdChartIncl.{u} M N (i, j))
          (projProdChartIncl.{u} M N (i', j'))).base w, ?_⟩⟩
      change (pullback.snd _ _ ≫ projProdChartIncl.{u} M N (i', j')).base w = z
      rw [← pullback.condition]
    obtain ⟨v, hv⟩ := hz
    refine ⟨isoOvProd.inv.base v, ?_⟩
    apply (pullback.fst (projProdChartIncl.{u} M N (i, j))
      (projProdChartIncl.{u} M N (i', j')) ≫
        projProdChartIncl.{u} M N (i, j)).isOpenEmbedding.injective
    change (toOv ≫ pullback.fst _ _ ≫ projProdChartIncl.{u} M N (i, j)).base
      (isoOvProd.inv.base v) = z
    rw [htoOv_comp]
    change (isoOvProd.inv ≫ isoOvProd.hom ≫ openOv).base v = z
    rw [Iso.inv_hom_id_assoc]
    exact hv
  have : Epi toOv.base := ConcreteCategory.epi_of_surjective _ hsurj_toOv
  have : IsIso toOv := IsOpenImmersion.isIso toOv
  rw [← cancel_epi toOv, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  dsimp only [gL, gR, segreLocalHom]
  rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  let _ : Algebra (ProjChartRing.{u} K k) (ProjOverlapRing.{u} K k k') :=
    (HomogeneousLocalization.awayMap (projGrading.{u} K) (mem_projGrading_X K k')
      (x := MvPolynomial.X k * MvPolynomial.X k') rfl).toAlgebra
  let _ : IsLocalization.Away (coordRatio.{u} K k k') (ProjOverlapRing.{u} K k k') := by
    rw [← isLocalizationElem_eq_coordRatio K k k']
    exact HomogeneousLocalization.Away.isLocalization_mul (mem_projGrading_X K k)
      (mem_projGrading_X K k') rfl (by decide)
  have huL : IsUnit ((φL.comp (segreChartRingHom.{u} M N i j)) (coordRatio.{u} K k k')) := by
    rw [RingHom.comp_apply, segreChartRingHom_coordRatio, Equiv.symm_apply_apply]
    change IsUnit (projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i i') ⊗ₜ[ULift.{u} ℂ]
      projAwayAlgHomLeft.{u} N j j' (coordRatio.{u} N j j'))
    refine isUnit_iff_exists_inv.mpr ⟨projAwayAlgHomRight.{u} M i i' (coordRatio.{u} M i' i) ⊗ₜ
      projAwayAlgHomRight.{u} N j j' (coordRatio.{u} N j' j), ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, projAwayAlgHom_coordRatio_mul_inv,
      projAwayAlgHom_coordRatio_mul_inv, Algebra.TensorProduct.one_def]
  let τL : ProjOverlapRing.{u} K k k' →+* R_ov :=
    IsLocalization.Away.lift (S := ProjOverlapRing.{u} K k k') (coordRatio.{u} K k k')
      (g := φL.comp (segreChartRingHom.{u} M N i j)) huL
  have hτL_left : τL.comp (HomogeneousLocalization.awayMap (projGrading.{u} K)
      (mem_projGrading_X K k') (x := MvPolynomial.X k * MvPolynomial.X k') rfl) =
      φL.comp (segreChartRingHom.{u} M N i j) := by
    ext z; exact IsLocalization.Away.lift_eq (S := ProjOverlapRing.{u} K k k')
      (coordRatio.{u} K k k') huL z
  have hτL_right : τL.comp (HomogeneousLocalization.awayMap (projGrading.{u} K)
      (mem_projGrading_X K k) (x := MvPolynomial.X k * MvPolynomial.X k') (mul_comm _ _)) =
      φR.comp (segreChartRingHom.{u} M N i' j') := by
    apply away_ringHom_ext K k'
    · intro c
      change τL (HomogeneousLocalization.awayMap (projGrading.{u} K) (mem_projGrading_X K k)
          (mul_comm _ _) (HomogeneousLocalization.fromZeroRingHom _ _ c)) =
        φR (segreChartRingHom.{u} M N i' j' (HomogeneousLocalization.fromZeroRingHom _ _ c))
      rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
        ← HomogeneousLocalization.awayMap_fromZeroRingHom (projGrading.{u} K)
          (mem_projGrading_X K k') rfl c]
      have h1 := RingHom.congr_fun hτL_left (HomogeneousLocalization.fromZeroRingHom _ _ c)
      rw [RingHom.comp_apply, RingHom.comp_apply] at h1
      rw [h1, segreChartRingHom_fromZero, segreChartRingHom_fromZero]
      exact (AlgHom.commutes _ _).trans (AlgHom.commutes _ _).symm
    · intro r
      have hmul_K := awayMap_coordRatio_mul.{u} K k k' r
      have h1 := congrArg τL hmul_K
      rw [map_mul] at h1
      have hLk : τL (HomogeneousLocalization.awayMap (projGrading.{u} K) (mem_projGrading_X K k')
          rfl (coordRatio.{u} K k r)) =
          projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i ((segreIndexEquiv M N).symm r).1) ⊗ₜ
            projAwayAlgHomLeft.{u} N j j'
              (coordRatio.{u} N j ((segreIndexEquiv M N).symm r).2) := by
        have h := RingHom.congr_fun hτL_left (coordRatio.{u} K k r)
        rw [RingHom.comp_apply, RingHom.comp_apply, segreChartRingHom_coordRatio] at h
        exact h
      have hLkk' : τL (HomogeneousLocalization.awayMap (projGrading.{u} K) (mem_projGrading_X K k')
          rfl (coordRatio.{u} K k k')) =
          projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i i') ⊗ₜ
            projAwayAlgHomLeft.{u} N j j' (coordRatio.{u} N j j') := by
        have h := RingHom.congr_fun hτL_left (coordRatio.{u} K k k')
        rw [RingHom.comp_apply, RingHom.comp_apply, segreChartRingHom_coordRatio,
          Equiv.symm_apply_apply] at h
        exact h
      have hgoal_mul :
          (projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i i') ⊗ₜ[ULift.{u} ℂ]
            projAwayAlgHomLeft.{u} N j j' (coordRatio.{u} N j j')) *
          (φR (segreChartRingHom.{u} M N i' j' (coordRatio.{u} K k' r))) =
          projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i ((segreIndexEquiv M N).symm r).1) ⊗ₜ
            projAwayAlgHomLeft.{u} N j j'
              (coordRatio.{u} N j ((segreIndexEquiv M N).symm r).2) := by
        rw [segreChartRingHom_coordRatio]
        change (_ ⊗ₜ _) *
          (projAwayAlgHomRight.{u} M i i' _ ⊗ₜ projAwayAlgHomRight.{u} N j j' _) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        congr 1
        · exact (awayMap_coordRatio_mul.{u} M i i' ((segreIndexEquiv M N).symm r).1).symm
        · exact (awayMap_coordRatio_mul.{u} N j j' ((segreIndexEquiv M N).symm r).2).symm
      have hu_tmul : IsUnit (projAwayAlgHomLeft.{u} M i i' (coordRatio.{u} M i i') ⊗ₜ[ULift.{u} ℂ]
          projAwayAlgHomLeft.{u} N j j' (coordRatio.{u} N j j')) := by
        refine isUnit_iff_exists_inv.mpr ⟨projAwayAlgHomRight.{u} M i i' (coordRatio.{u} M i' i) ⊗ₜ
          projAwayAlgHomRight.{u} N j j' (coordRatio.{u} N j' j), ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, projAwayAlgHom_coordRatio_mul_inv,
          projAwayAlgHom_coordRatio_mul_inv, Algebra.TensorProduct.one_def]
      rw [hLk, hLkk'] at h1
      exact hu_tmul.mul_left_cancel (h1.symm.trans hgoal_mul.symm)
  have hLHS : Spec.map (CommRingCat.ofHom φL) ≫
      Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j)) ≫
      projChartIncl.{u} K k =
      Spec.map (CommRingCat.ofHom τL) ≫
        Proj.awayι (projGrading.{u} K) (MvPolynomial.X k * MvPolynomial.X k')
          (SetLike.mul_mem_graded (mem_projGrading_X K k) (mem_projGrading_X K k'))
          (by decide) := by
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hτL_left, CommRingCat.ofHom_comp,
      Spec.map_comp_assoc]
    congr 1
    exact Proj.SpecMap_awayMap_awayι (projGrading.{u} K) (mem_projGrading_X K k) Nat.zero_lt_one
      (mem_projGrading_X K k') rfl
  have hRHS : Spec.map (CommRingCat.ofHom φR) ≫
      Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i' j')) ≫
      projChartIncl.{u} K k' =
      Spec.map (CommRingCat.ofHom τL) ≫
        Proj.awayι (projGrading.{u} K) (MvPolynomial.X k * MvPolynomial.X k')
          (SetLike.mul_mem_graded (mem_projGrading_X K k) (mem_projGrading_X K k'))
          (by decide) := by
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hτL_right, CommRingCat.ofHom_comp,
      Spec.map_comp_assoc]
    congr 1
    exact Proj.SpecMap_awayMap_awayι (projGrading.{u} K) (mem_projGrading_X K k') Nat.zero_lt_one
      (mem_projGrading_X K k) (mul_comm _ _)
  exact hLHS.trans hRHS.symm

/-- **THE SEGRE EMBEDDING `ℙ^M_ℂ ×_{Spec ℂ} ℙ^N_ℂ ⟶ ℙ^{(M+1)(N+1)-1}_ℂ`**, constructed by gluing
`segreLocalHom` across the affine product open cover `projProdOpenCover M N`! -/
def segreHom (M N : ℕ) :
    fiberProdSpecComplex (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) ⟶
      ProjSpaceComplex.{u} (segreAmbientDim M N) :=
  (projProdOpenCover.{u} M N).glueMorphisms (segreLocalHom.{u} M N) (segreLocalHom_glue.{u} M N)

lemma segreHom_chart (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) :
    projProdChartIncl.{u} M N ij ≫ segreHom.{u} M N = segreLocalHom.{u} M N ij :=
  (projProdOpenCover.{u} M N).ι_glueMorphisms (segreLocalHom.{u} M N)
    (segreLocalHom_glue.{u} M N) ij

lemma segreHom_comm (M N : ℕ) :
    segreHom.{u} M N ≫ projSpaceToSpecC.{u} (segreAmbientDim M N) =
      fiberProdToSpecC (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N) := by
  apply (projProdOpenCover.{u} M N).hom_ext
  intro ij
  rw [← Category.assoc]
  change (projProdChartIncl.{u} M N ij ≫ segreHom.{u} M N) ≫ _ = _
  rw [segreHom_chart, segreLocalHom_comm]

/-- Helper: exact preimage of `D₊(Z_{i,j})` under `segreHom M N` is the chart
`D₊(X_i) ×_{Spec ℂ} D₊(Y_j)`! -/
lemma segreHom_preimage_basicOpen (M N : ℕ) (ij : Fin (M + 1) × Fin (N + 1)) :
    (segreHom.{u} M N).base ⁻¹'
        Set.range (projChartIncl.{u} (segreAmbientDim M N) (segreIndexEquiv M N ij)).base =
      Set.range (projProdChartIncl.{u} M N ij).base := by
  rcases ij with ⟨i, j⟩
  let K := segreAmbientDim M N
  let k := segreIndexEquiv M N (i, j)
  ext z
  constructor
  · intro hz
    obtain ⟨⟨i', j'⟩, w, rfl⟩ := (projProdOpenCover.{u} M N).exists_eq z
    let k' := segreIndexEquiv M N (i', j')
    let p : PrimeSpectrum (ProjChartRing.{u} M i' ⊗[ULift.{u} ℂ] ProjChartRing.{u} N j') :=
      (projProdChartIso.{u} M N i' j').hom.base w
    have hseg : (segreHom.{u} M N).base ((projProdChartIncl.{u} M N (i', j')).base w) =
        (projChartIncl.{u} K k').base
          ((Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i' j'))).base p) := by
      change (projProdChartIncl.{u} M N (i', j') ≫ segreHom.{u} M N).base w = _
      rw [segreHom_chart]; rfl
    rw [Set.mem_preimage] at hz
    change (segreHom.{u} M N).base ((projProdChartIncl.{u} M N (i', j')).base w) ∈ _ at hz
    rw [hseg] at hz
    have hmem_bo : (projChartIncl.{u} K k').base
        ((Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i' j'))).base p) ∈
        Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k) := by
      rw [← Proj.opensRange_awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one]
      exact hz
    have hpre_K := Proj.awayι_preimage_basicOpen (projGrading.{u} K)
      (mem_projGrading_X K k') Nat.zero_lt_one (mem_projGrading_X K k) Nat.zero_lt_one
    have hp_K : (Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i' j'))).base p ∈
        PrimeSpectrum.basicOpen (coordRatio.{u} K k' k) := by
      have h1 : (Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i' j'))).base p ∈
          (projChartIncl.{u} K k') ⁻¹ᵁ
            Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k) := hmem_bo
      dsimp only [projChartIncl] at h1
      rw [hpre_K, isLocalizationElem_eq_coordRatio] at h1
      exact h1
    have hnot_tmul : coordRatio.{u} M i' i ⊗ₜ[ULift.{u} ℂ] coordRatio.{u} N j' j ∉ p.asIdeal := by
      have h0 : segreChartRingHom.{u} M N i' j' (coordRatio.{u} K k' k) ∉ p.asIdeal := hp_K
      rwa [segreChartRingHom_coordRatio, Equiv.symm_apply_apply] at h0
    have hmul_eq : coordRatio.{u} M i' i ⊗ₜ[ULift.{u} ℂ] coordRatio.{u} N j' j =
        (coordRatio.{u} M i' i ⊗ₜ 1) * (1 ⊗ₜ coordRatio.{u} N j' j) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul_eq] at hnot_tmul
    have hnot_M : coordRatio.{u} M i' i ∉
        (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom
          (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
          (B := ProjChartRing.{u} N j')) p).asIdeal :=
      fun h ↦ hnot_tmul (p.asIdeal.mul_mem_right _ h)
    have hnot_N : coordRatio.{u} N j' j ∉
        (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight
          (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
          (B := ProjChartRing.{u} N j')).toRingHom p).asIdeal :=
      fun h ↦ hnot_tmul (p.asIdeal.mul_mem_left _ h)
    have hpre_M := Proj.awayι_preimage_basicOpen (projGrading.{u} M)
      (mem_projGrading_X M i') Nat.zero_lt_one (mem_projGrading_X M i) Nat.zero_lt_one
    have hpre_N := Proj.awayι_preimage_basicOpen (projGrading.{u} N)
      (mem_projGrading_X N j') Nat.zero_lt_one (mem_projGrading_X N j) Nat.zero_lt_one
    have hp_inv : (projProdChartIso.{u} M N i' j').inv.base p = w := by
      change ((projProdChartIso.{u} M N i' j').hom ≫
        (projProdChartIso.{u} M N i' j').inv).base w = w
      rw [Iso.hom_inv_id]; rfl
    have hzM : (fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base
        ((projProdChartIncl.{u} M N (i', j')).base w) ∈
        Set.range (projChartIncl.{u} M i).base := by
      have hw_eq : (fiberProdFst (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base
          ((projProdChartIncl.{u} M N (i', j')).base w) =
          (projChartIncl.{u} M i').base
            (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom
              (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
              (B := ProjChartRing.{u} N j')) p) := by
        rw [← hp_inv]
        exact congrArg (fun f ↦ f.base p) (projProdChartIso_inv_fst.{u} M N i' j')
      rw [hw_eq]
      change _ ∈ (projChartIncl.{u} M i).opensRange
      dsimp only [projChartIncl]
      rw [Proj.opensRange_awayι]
      have hmem : PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
            (B := ProjChartRing.{u} N j')) p ∈ (projChartIncl.{u} M i') ⁻¹ᵁ
          Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i) := by
        dsimp only [projChartIncl]
        rw [hpre_M, isLocalizationElem_eq_coordRatio]
        exact hnot_M
      exact hmem
    have hzN : (fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base
        ((projProdChartIncl.{u} M N (i', j')).base w) ∈
        Set.range (projChartIncl.{u} N j).base := by
      have hw_eq : (fiberProdSnd (projSpaceToSpecC.{u} M) (projSpaceToSpecC.{u} N)).base
          ((projProdChartIncl.{u} M N (i', j')).base w) =
          (projChartIncl.{u} N j').base
            (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight
              (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
              (B := ProjChartRing.{u} N j')).toRingHom p) := by
        rw [← hp_inv]
        exact congrArg (fun f ↦ f.base p) (projProdChartIso_inv_snd.{u} M N i' j')
      rw [hw_eq]
      change _ ∈ (projChartIncl.{u} N j).opensRange
      dsimp only [projChartIncl]
      rw [Proj.opensRange_awayι]
      have hmem : PrimeSpectrum.comap (Algebra.TensorProduct.includeRight
            (R := ULift.{u} ℂ) (A := ProjChartRing.{u} M i')
            (B := ProjChartRing.{u} N j')).toRingHom p ∈ (projChartIncl.{u} N j') ⁻¹ᵁ
          Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X j) := by
        dsimp only [projChartIncl]
        rw [hpre_N, isLocalizationElem_eq_coordRatio]
        exact hnot_N
      exact hmem
    rw [projProdChartIncl, fiberProdMap_range_of_openImmersion]
    exact ⟨hzM, hzN⟩
  · rintro ⟨w, rfl⟩
    rw [Set.mem_preimage]
    change (projProdChartIncl.{u} M N (i, j) ≫ segreHom.{u} M N).base w ∈ _
    rw [segreHom_chart]
    exact ⟨(Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j))).base
      ((projProdChartIso.{u} M N i j).hom.base w), rfl⟩

/-- **THE SEGRE EMBEDDING IS A GENUINE SCHEME CLOSED IMMERSION
(`IsClosedImmersion (segreHom M N)`)**:
proved by Zariski locality on the target cover `projOpenCover ((M+1)(N+1)-1)` using the exact
chart preimages `segreHom_preimage_basicOpen` and surjectivity `segreChartRingHom_surjective`! -/
instance instIsClosedImmersion_segreHom (M N : ℕ) :
    IsClosedImmersion (segreHom.{u} M N) := by
  let K := segreAmbientDim M N
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) (projOpenCover.{u} K)]
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (segreIndexEquiv M N).surjective k
  let hchart : ProjProdChart.{u} M N (i, j) ⟶
      pullback (segreHom.{u} M N) (projChartIncl.{u} K (segreIndexEquiv M N (i, j))) :=
    pullback.lift (projProdChartIncl.{u} M N (i, j))
      ((projProdChartIso.{u} M N i j).hom ≫
        Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j)))
      (by
        rw [segreHom_chart, segreLocalHom, Category.assoc])
  have : IsOpenImmersion hchart := by
    have h1 : IsOpenImmersion (hchart ≫ pullback.fst (segreHom.{u} M N)
        (projChartIncl.{u} K (segreIndexEquiv M N (i, j)))) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp _
      (pullback.fst (segreHom.{u} M N) (projChartIncl.{u} K (segreIndexEquiv M N (i, j))))
  have hsurj : Function.Surjective hchart.base := by
    intro w
    let z := (pullback.fst (segreHom.{u} M N)
      (projChartIncl.{u} K (segreIndexEquiv M N (i, j)))).base w
    have hz : z ∈ (segreHom.{u} M N).base ⁻¹'
        Set.range (projChartIncl.{u} K (segreIndexEquiv M N (i, j))).base := by
      rw [Set.mem_preimage]
      change (pullback.fst _ _ ≫ segreHom.{u} M N).base w ∈ _
      rw [pullback.condition]
      exact ⟨(pullback.snd (segreHom.{u} M N)
        (projChartIncl.{u} K (segreIndexEquiv M N (i, j)))).base w, rfl⟩
    rw [segreHom_preimage_basicOpen] at hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, (pullback.fst (segreHom.{u} M N)
      (projChartIncl.{u} K (segreIndexEquiv M N (i, j)))).isOpenEmbedding.injective ?_⟩
    change (hchart ≫ pullback.fst _ _).base u = z
    rw [pullback.lift_fst]
    exact hu
  have : Epi hchart.base := ConcreteCategory.epi_of_surjective _ hsurj
  have : IsIso hchart := IsOpenImmersion.isIso hchart
  have h2 : hchart ≫ pullback.snd (segreHom.{u} M N)
      (projChartIncl.{u} K (segreIndexEquiv M N (i, j))) =
      (projProdChartIso.{u} M N i j).hom ≫
        Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j)) :=
    pullback.lift_snd _ _ _
  have hfac : (projOpenCover.{u} K).pullbackHom (segreHom.{u} M N) (segreIndexEquiv M N (i, j)) =
      inv hchart ≫ (projProdChartIso.{u} M N i j).hom ≫
        Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j)) := by
    change pullback.snd (segreHom.{u} M N) (projChartIncl.{u} K (segreIndexEquiv M N (i, j))) = _
    rw [← h2, IsIso.inv_hom_id_assoc]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j))) :=
    IsClosedImmersion.spec_of_surjective _ (segreChartRingHom_surjective M N i j)
  have : IsClosedImmersion ((projProdChartIso.{u} M N i j).hom ≫
      Spec.map (CommRingCat.ofHom (segreChartRingHom.{u} M N i j))) :=
    IsClosedImmersion.comp _ _
  have : IsClosedImmersion (inv hchart) := inferInstance
  rw [hfac]
  exact IsClosedImmersion.comp (inv hchart) _

/-- **Projective Embedding of a Fiber Product (`projectiveEmbeddingProd`)**:
given projective embeddings `eX : X ↪ ℙ^M_ℂ` and `eY : Y ↪ ℙ^N_ℂ`, constructs the explicit
closed immersion `X ×_{Spec ℂ} Y ↪ ℙ^M_ℂ ×_{Spec ℂ} ℙ^N_ℂ ↪ ℙ^{(M+1)(N+1)-1}_ℂ` over `Spec ℂ`! -/
def projectiveEmbeddingProd {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY) :
    ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecY) where
  ambientDim := segreAmbientDim eX.ambientDim eY.ambientDim
  hom := fiberProdMap eX.hom eY.hom eX.comm eY.comm ≫ segreHom.{u} eX.ambientDim eY.ambientDim
  comm := by rw [Category.assoc, segreHom_comm, fiberProdMap_comm]

/-- **UNCONDITIONAL PROJECTIVITY OF FIBER PRODUCTS (`instIsProjectiveOverSpecC_fiberProd`)**:
if `X` and `Y` are projective schemes over `Spec ℂ`, then `X ×_{Spec ℂ} Y` is **AUTOMATICALLY**
projective over `Spec ℂ` via the Segre embedding! -/
instance instIsProjectiveOverSpecC_fiberProd {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [hX : IsProjectiveOverSpecC toSpecX] [hY : IsProjectiveOverSpecC toSpecY] :
    IsProjectiveOverSpecC (fiberProdToSpecC toSpecX toSpecY) :=
  ⟨hX.exists_closedImmersion.elim fun eX ↦ hY.exists_closedImmersion.elim fun eY ↦
    ⟨projectiveEmbeddingProd eX eY⟩⟩

end SegreClosedImmersion

end HodgeConjecture.Cohomology
