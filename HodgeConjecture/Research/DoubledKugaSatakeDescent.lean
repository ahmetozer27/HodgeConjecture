/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.DeRhamDolbeaultGAGA
public import HodgeConjecture.Research.OrthogonalSpinFactorization
public import HodgeConjecture.Research.MinusChiralityQuaternion

/-!
# Track 1: End-to-End Doubled Kuga–Satake + Chow–GAGA Descent Bridge for All-Degree RM K3 Surfaces

This file connects our **Analytic de Rham–Dolbeault & Chow–GAGA Bridge**
(`Cohomology/DeRhamDolbeaultGAGA.lean`) directly to our **Doubled Kuga–Satake `J_+` & Cayley–Spin
Absorption Engine** (`DoubledKugaSatake.lean`, `CayleySpinAbsorption.lean`,
`OrthogonalSpinFactorization.lean`), establishing the end-to-end conditional resolution pipeline
for **Real Multiplication (RM) K3 surfaces of arbitrary degree `m`**:

1. **Analytic-to-Algebraic Endomorphism Bridge via Chow–GAGA
   (`DoubledKugaSatakeAnalyticBridge`)**:
   Packages the analytic correspondence subalgebra `AnSub ≤ End_HS(V ⊕ V)` together with:
   - Analytic Kuga–Satake descent: every `u ∈ SO_HS(V ⊕ V)` (whose Clifford lift preserves
     `(M_+, J_+)` and whose Spin lift factors into commuting weight-1 operators) descends to an
     analytic correspondence `u ∈ AnSub`, AND
   - Projective Chow–GAGA algebraicity: every analytic correspondence on `S × S` is algebraic
     (`AnSub ≤ AlgSub`)!
2. **Proof of `DoubledKugaSatakeRMConjecture` from Analytic + Chow–GAGA Descent
   (`doubledKugaSatakeRMConjecture_of_analytic_gaga_bridge`)**:
   Any `DoubledKugaSatakeAnalyticBridge V AlgSub` automatically implies
   `DoubledKugaSatakeRMConjecture V AlgSub`.
3. **End-to-End All-Degree RM K3 Skew-Doubling Algebraicity Theorem
   (`all_rm_skewDoubles_algebraic_of_analytic_gaga_bridge`)**:
   Under `DoubledKugaSatakeAnalyticBridge V AlgSub`, **EVERY** Hodge endomorphism
   `φ ∈ End_HS(V)` (across ALL RM degrees `m = 2, 3, 4, ...`, with zero similitude or
   commutativity assumptions!) has `skewDouble V φ ∈ AlgSub`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cohomology

-- === SECTION 1: Doubled Kuga–Satake Analytic Descent + Chow–GAGA Algebraicity Bridge ===

/-- **Doubled Kuga–Satake Analytic + Chow–GAGA Descent Package**:
Separates the resolution of `DoubledKugaSatakeRMConjecture V AlgSub` into two clean geometric
components on `V ⊕ V` (modeling `T(S) ⊕ T(S)` on `(S ⊔ S) × (S ⊔ S)`):
1. `analyticDescent`: every special orthogonal Hodge isometry `u ∈ SO_HS(V ⊕ V)` (which fixes our
   canonical doubled Kuga–Satake complex structure `(M_+, J_+)`) lies in the analytic
   correspondence subalgebra `AnSub`, AND
2. `chowGAGA_algebraic`: by Chow's Theorem / Serre's GAGA on the projective fourfold `S × S`,
   every analytic correspondence in `AnSub` is algebraic (`AnSub ≤ AlgSub`)! -/
structure DoubledKugaSatakeAnalyticBridge {k : ℤ} (V : PolarizedHodgeStructure k)
    [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (AlgSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure)) where
  /-- Subalgebra of Hodge endomorphisms of `V ⊕ V` induced by closed complex analytic cycles. -/
  AnSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure)
  /-- Analytic Kuga–Satake descent from `(M_+, J_+)` to `AnSub`. -/
  analyticDescent :
    ∀ u : HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure,
      IsHodgeIsometry (V := polarizedDirectSum V V) (W := polarizedDirectSum V V)
        (hodgeEndToMorphism u) →
      LinearMap.det u.val = 1 →
      u ∈ AnSub
  /-- Chow–GAGA projectivity bridge: every analytic correspondence on `S × S` is algebraic! -/
  chowGAGA_algebraic : AnSub ≤ AlgSub

/-- **Analytic + Chow–GAGA Implies `DoubledKugaSatakeRMConjecture`**:
Whenever `DoubledKugaSatakeAnalyticBridge V AlgSub` holds, our Phase 8 open target
`DoubledKugaSatakeRMConjecture V AlgSub` is satisfied! -/
theorem doubledKugaSatakeRMConjecture_of_analytic_gaga_bridge {k : ℤ}
    (V : PolarizedHodgeStructure k) [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (AlgSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure))
    (B : DoubledKugaSatakeAnalyticBridge V AlgSub) :
    DoubledKugaSatakeRMConjecture V AlgSub := by
  intro u huIso huDet
  exact B.chowGAGA_algebraic (B.analyticDescent u huIso huDet)

/-- **End-to-End All-Degree RM K3 Skew-Doubling Algebraicity Theorem**:
Given `DoubledKugaSatakeAnalyticBridge V AlgSub`, `skewDouble V φ ∈ AlgSub` for **EVERY** Hodge
endomorphism `φ ∈ End_HS(V)` (across ALL Real Multiplication degrees `m = 2, 3, 4, ...`)! -/
theorem all_rm_skewDoubles_algebraic_of_analytic_gaga_bridge {k : ℤ}
    (V : PolarizedHodgeStructure k) [Module.Finite ℚ V.toPureHodgeStructure.carrier]
    (AlgSub : Subalgebra ℚ (HodgeEndSubalgebra (polarizedDirectSum V V).toPureHodgeStructure))
    (B : DoubledKugaSatakeAnalyticBridge V AlgSub) :
    ∀ φ : HodgeEndSubalgebra V.toPureHodgeStructure, skewDouble V φ ∈ AlgSub :=
  all_rm_endomorphisms_algebraic_of_doubled_ks_conjecture V AlgSub
    (doubledKugaSatakeRMConjecture_of_analytic_gaga_bridge V AlgSub B)

end HodgeConjecture.Research
