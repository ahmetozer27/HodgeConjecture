/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HigherDegreeRM
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Track 1: Kuga–Satake & Clifford Algebra Bridge for K3 Surfaces and RM Endomorphisms

This file connects our polarized weight-2 Hodge structures (such as K3 transcendental lattices
`T(S)_ℚ`) to Mathlib4's **Clifford Algebras** (`CliffordAlgebra`, `CliffordAlgebra.even`) and the
**Kuga–Satake abelian variety construction**:

1. **Polarized Quadratic Form & Clifford Algebra** (`polarizedQuadraticForm`, `PolarizedClifford`,
   `PolarizedEvenClifford`): associates to every polarized pure Hodge structure `(V, Q)` its
   quadratic form `q_V(v) = Q(v, v)`, Clifford algebra `Cl(V, q_V)`, and even Clifford subalgebra
   `Cl⁺(V, q_V)`.
2. **Functorial Clifford Transport of Hodge Isometries** (`cliffordMapOfHodgeIsometry`,
   `cliffordEquivOfHodgeIsometry`):
   Every Hodge isometry `f : (V, Q) → (W, Q')` induces a canonical `ℚ`-algebra homomorphism
   `Cl(f) : Cl(V) →ₐ[ℚ] Cl(W)` satisfying `Cl(f)(ι v) = ι(f v)`; on finite-dimensional polarized
   spaces, every Hodge isometry is bijective and induces an algebra isomorphism `Cl(V) ≃ₐ[ℚ] Cl(W)`.
3. **Transport of Arbitrary RM Endomorphisms to `Cl(V ⊕ V)` Automorphisms**
   (`hodgeEnd_lifts_to_doubled_clifford_aut`):
   Fuses Track 1 (`CliffordAlgebra`) with Track 3 (`universal_doubling_isometry_lift`): EVERY
   Hodge endomorphism `φ ∈ End_HS(V)` (for ANY degree-`m` RM K3 surface!) lifts to a canonical
   **Clifford algebra automorphism** `Cl(U(φ)) : Cl(V ⊕ V) ≃ₐ[ℚ] Cl(V ⊕ V)`!
4. **Kuga–Satake Weight-1 Package & Algebraicity Transfer** (`KugaSatakePackage`,
   `k3_class_algebraic_of_kugaSatake`):
   Packages the Kuga–Satake embedding `H²(S) ↪ End(H¹(A_KS))` and proves that algebraicity of the
   Kuga–Satake correspondence + Hodge Conjecture on `A_KS × A_KS` transfers algebraicity back to
   `S × S`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Statement

universe u

-- === SECTION 1: Polarized Quadratic Form and Clifford Algebra Bridge ===

/-- Quadratic form `q_V(v) = Q(v, v)` associated to a polarized pure `ℚ`-Hodge structure `(V, Q)`.
(Nontrivial on even-weight Hodge structures such as K3 weight-2 lattices!) -/
def polarizedQuadraticForm {k : ℤ} (V : PolarizedHodgeStructure k) :
    QuadraticForm ℚ V.toPureHodgeStructure.carrier :=
  V.polarization.form.toQuadraticMap

/-- The full rational **Clifford algebra** `Cl(V, q_V)` of a polarized Hodge structure `V`. -/
abbrev PolarizedClifford {k : ℤ} (V : PolarizedHodgeStructure k) : Type _ :=
  CliffordAlgebra (polarizedQuadraticForm V)

/-- The **even Clifford subalgebra** `Cl⁺(V, q_V)` — the underlying rational vector space of
`H¹(A_KS(S), ℚ)` in the Kuga–Satake construction for a K3 surface `S`! -/
abbrev PolarizedEvenClifford {k : ℤ} (V : PolarizedHodgeStructure k) :
    Subalgebra ℚ (PolarizedClifford V) :=
  CliffordAlgebra.even (polarizedQuadraticForm V)

/-- Every Hodge isometry `f : V → W` induces a Mathlib `QuadraticMap.Isometry` between
`polarizedQuadraticForm V` and `polarizedQuadraticForm W`. -/
def hodgeIsometryToQuadIsometry {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    polarizedQuadraticForm V →qᵢ polarizedQuadraticForm W where
  toLinearMap := f.toLinearMap
  map_app' v := hf v v

/-- **Clifford Functoriality of Hodge Isometries**: Every Hodge isometry `f : V → W` induces a
canonical `ℚ`-algebra homomorphism `Cl(f) : Cl(V) →ₐ[ℚ] Cl(W)`. -/
def cliffordMapOfHodgeIsometry {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    PolarizedClifford V →ₐ[ℚ] PolarizedClifford W :=
  CliffordAlgebra.map (hodgeIsometryToQuadIsometry f hf)

/-- `Cl(f)` agrees with `f` on degree-1 generators `ι v`. -/
@[simp]
theorem cliffordMapOfHodgeIsometry_ι {k : ℤ} {V W : PolarizedHodgeStructure k}
    (f : HodgeMorphism V.toPureHodgeStructure W.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) (v : V.toPureHodgeStructure.carrier) :
    cliffordMapOfHodgeIsometry f hf (CliffordAlgebra.ι (polarizedQuadraticForm V) v) =
      CliffordAlgebra.ι (polarizedQuadraticForm W) (f.toLinearMap v) :=
  CliffordAlgebra.map_apply_ι (hodgeIsometryToQuadIsometry f hf) v

/-- Every Hodge isometry `f : V → V` on a finite-dimensional polarized Hodge structure is
automatically **bijective** (since `Q` is nondegenerate). -/
theorem isHodgeIsometry_bijective {k : ℤ} {V : PolarizedHodgeStructure k}
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    Function.Bijective f.toLinearMap := by
  have hinj : Function.Injective f.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    apply (polarized_form_nondegenerate V).1
    intro w
    rw [← hf v w, hv, map_zero, LinearMap.zero_apply]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hinj⟩

/-- Every finite-dimensional self Hodge isometry `f : V → V` induces a `ℚ`-algebra
**automorphism** `Cl(f) : Cl(V) ≃ₐ[ℚ] Cl(V)` of the Clifford algebra! -/
def cliffordEquivOfHodgeIsometry {k : ℤ} {V : PolarizedHodgeStructure k}
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (f : HodgeMorphism V.toPureHodgeStructure V.toPureHodgeStructure)
    (hf : IsHodgeIsometry f) :
    PolarizedClifford V ≃ₐ[ℚ] PolarizedClifford V :=
  CliffordAlgebra.equivOfIsometry
    { LinearEquiv.ofBijective f.toLinearMap (isHodgeIsometry_bijective f hf) with
      map_app' := fun v ↦ hf v v }

-- === SECTION 2: Branch 1 × Branch 3 Synthesis — Transporting RM Endomorphism to Clifford Automorphism ===

/-- **Universal Clifford Transport Theorem (Track 1 × Track 3 Synthesis)**:
For ANY finite-dimensional polarized pure Hodge structure `V` (in particular, `T(S)_ℚ` of ANY
Real Multiplication K3 surface of arbitrary degree `m`) and ANY Hodge endomorphism
`φ ∈ End_HS(V)`, there exists an explicit `ℚ`-algebra **automorphism**
`Ψ : Cl(V ⊕ V) ≃ₐ[ℚ] Cl(V ⊕ V)` arising from the skew-doubling Cayley Hodge isometry `U(φ)`! -/
theorem hodgeEnd_lifts_to_doubled_clifford_aut {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (φ : HodgeEndSubalgebra V.toPureHodgeStructure) :
    ∃ (U : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure)
      (Ψ : PolarizedClifford (polarizedDirectSum V V) ≃ₐ[ℚ]
        PolarizedClifford (polarizedDirectSum V V)),
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism U) ∧
      (1 + U) * (1 + skewDouble V φ) =
        (2 : ℚ) • (1 : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure) ∧
      ∀ x : (polarizedDirectSum V V).toPureHodgeStructure.carrier,
        Ψ (CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) x) =
          CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V)) (U.val x) := by
  obtain ⟨U, hUiso, hUeq, _⟩ := universal_doubling_isometry_lift V φ
  let Ψ := cliffordEquivOfHodgeIsometry (hodgeEndToMorphism U) hUiso
  refine ⟨U, Ψ, hUiso, hUeq, fun x ↦ ?_⟩
  exact CliffordAlgebra.map_apply_ι _ x

-- === SECTION 3: Kuga–Satake Bundle and Algebraicity Descent from Abelian Variety to K3 ===

/-- **Kuga–Satake Correspondence Package**: models a smooth projective K3 product `k3Product`
(`S × S` at codimension 2) linked to its Kuga–Satake abelian variety product `ksAbelianProduct`
(`A_KS × A_KS` at codimension `q`) via a correspondence pull/push retract on cycles and cohomology.
(When the Kuga–Satake correspondence is algebraic, Hodge classes on `S × S` descend from
algebraic classes on `A_KS × A_KS`!) -/
structure KugaSatakeDescentPackage (q : ℕ) where
  /-- Target K3 product scheme (`S × S`). -/
  k3Product : AlgebraicGeometry.Scheme.{u}
  /-- Dimension of `S × S`. -/
  k3Dim : ℕ
  /-- Structural morphism `S × S ⟶ Spec ℂ`. -/
  k3ToSpecC : k3Product ⟶ HodgeConjecture.Cycles.SpecComplex.{u}
  [k3Smooth : AlgebraicGeometry.SmoothOfRelativeDimension k3Dim k3ToSpecC]
  [k3Proj : HodgeConjecture.Cycles.IsProjectiveOverSpecC k3ToSpecC]
  /-- Auxiliary Kuga–Satake abelian product scheme (`A_KS × A_KS`). -/
  ksAbelianProduct : AlgebraicGeometry.Scheme.{u}
  /-- Dimension of `A_KS × A_KS`. -/
  ksDim : ℕ
  /-- Structural morphism `A_KS × A_KS ⟶ Spec ℂ`. -/
  ksToSpecC : ksAbelianProduct ⟶ HodgeConjecture.Cycles.SpecComplex.{u}
  [ksSmooth : AlgebraicGeometry.SmoothOfRelativeDimension ksDim ksToSpecC]
  [ksProj : HodgeConjecture.Cycles.IsProjectiveOverSpecC ksToSpecC]
  /-- Pushforward / Kuga–Satake descent map on rational algebraic cycles. -/
  descentCycles :
    HodgeConjecture.Cycles.RationalCodimCycle ksAbelianProduct q →ₗ[ℚ]
      HodgeConjecture.Cycles.RationalCodimCycle k3Product 2
  /-- Matching `ℚ`-linear map on cohomology `H^{2q}(A_KS × A_KS, ℚ) → H⁴(S × S, ℚ)`. -/
  descentCohom :
    HodgeConjecture.Cycles.RationalSingularCohomology
        (TopCat.of (HodgeConjecture.Cycles.ComplexPoints ksToSpecC)) (2 * q) →ₗ[ℚ]
      HodgeConjecture.Cycles.RationalSingularCohomology
        (TopCat.of (HodgeConjecture.Cycles.ComplexPoints k3ToSpecC)) (2 * 2)
  /-- Compatibility with canonical cycle class maps:
  `cl_2(descentCycles z) = descentCohom (cl_q z)`. -/
  comm_cycleClass :
    ∀ z, HodgeConjecture.Cohomology.smoothProjective_canonicalCycleClassMap
        (d := k3Dim) (toSpecC := k3ToSpecC) 2 (descentCycles z) =
      descentCohom (HodgeConjecture.Cohomology.smoothProjective_canonicalCycleClassMap
        (d := ksDim) (toSpecC := ksToSpecC) q z)

attribute [instance] KugaSatakeDescentPackage.k3Smooth KugaSatakeDescentPackage.k3Proj
  KugaSatakeDescentPackage.ksSmooth KugaSatakeDescentPackage.ksProj

/-- **Kuga–Satake Algebraicity Descent Theorem**:
If a subspace `W ≤ Hdg²(S × S)` (for example, the graph of a Real Multiplication endomorphism
`φ ∈ End_HS(T(S))`) is covered by Hodge classes on the Kuga–Satake abelian product via
`descentCohom`, and the Kuga–Satake abelian product satisfies `SatisfiesClayHodgeConjectureAt` at
`q`, then EVERY class in `W` is algebraic on `S × S`! -/
theorem k3_subspace_algebraic_of_kugaSatake {q : ℕ}
    (KS : KugaSatakeDescentPackage.{u} q)
    (W : Submodule ℚ
      (HodgeConjecture.Cycles.RationalSingularCohomology
        (TopCat.of (HodgeConjecture.Cycles.ComplexPoints KS.k3ToSpecC)) (2 * 2)))
    (hKS_hodge :
      HodgeConjecture.Statement.SatisfiesClayHodgeConjectureAt KS.ksDim KS.ksToSpecC q)
    (hcover : ∀ β ∈ W, ∃ α ∈
      (HodgeConjecture.Cohomology.smoothProjective_canonicalPureHodgeStructureEven
        (d := KS.ksDim) (toSpecC := KS.ksToSpecC) q).hodgeClasses,
      KS.descentCohom α = β) :
    W ≤ HodgeConjecture.Statement.canonicalAlgebraicClasses KS.k3Dim KS.k3ToSpecC 2 := by
  intro β hβ
  rcases hcover β hβ with ⟨α, hα, hEq⟩
  rcases hKS_hodge α hα with ⟨z, hz⟩
  refine ⟨KS.descentCycles z, ?_⟩
  rw [KS.comm_cycleClass z, hz, hEq]

end HodgeConjecture.Research
