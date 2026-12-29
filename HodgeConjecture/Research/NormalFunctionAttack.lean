/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.PhantomVanishingAttack

/-!
# Phase 30: Lefschetz Pencil, Griffiths Intermediate Jacobian, and Normal Function Singularity Attack
# (`NormalFunctionAttack`)

Without touching any of the Phase 27, Phase 28, or Phase 29 files, this standalone research module
uses only the `PhantomVanishingAttack` API to construct step by step the **Analytic / Lefschetz Pencil
and Normal Functions Front** (Green–Griffiths–Thomas / Brosnan–Fang–Nie–Pearlstein framework)
against **Core Obstruction I** (`Phantom_{2m}(X, e) = 0`):

1. **Lefschetz Pencil and Base-Locus Blowup Bridge (`SECTION 1`)**:
   - `LefschetzPencilData`: On an irreducible smooth projective `2m`-fold (`m ≥ 2`), defined by
     a base-locus blowup `h : X̃^{2m} ⟶ X^{2m}` (degree `d = 1`, `h_*(1_{X̃}) = 1_X`),
     the smooth/critical partition (`IsCritical`) over the parameter base (`Base`), smooth fibers
     `i_t : X_t^{2m-1} ↪ X̃`, and smooth resolutions of critical/nodal fibers
     `r_s : X̃_s^{2m-1} ⟶ X̃`.
   - Directly connected to Phase 29's `phantom_pullback_injective_of_dominant` theorem, it is proved
     that every nonzero class `α ∈ Phantom_{2m}(X, e)`:
     - pulls back to a nonzero primitive phantom class on `X̃` (`h^* α ≠ 0`) and
       preserves its self-intersection verbatim (`⟨h^* α, h^* α⟩_{X̃} = ⟨α, α⟩_X ≠ 0`),
     - vanishes on every smooth fiber (`i_t^*(h^* α) = 0`) and on every critical fiber resolution
       (`r_s^*(h^* α) = 0`) (`lefschetzPencil_phantom_vanishes_on_smooth_fibers`,
       `lefschetzPencil_phantom_vanishes_on_critical_resolutions`).
2. **Griffiths Intermediate Jacobian, Symplectic Monodromy Duality, and Normal Function Singularity
   (`SECTION 2`)**:
   - **Constructive Griffiths Intermediate Jacobian (`RationalIntermediateJacobian`)**: For every smooth
     projective `(2m - 1)`-fold fiber `F`, the rationalized Griffiths intermediate Jacobian is
     constructed directly from the existing `PureHodgeStructure` API as
     $$J^m(F)_{\mathbb{Q}} \;:= \; H^{2m-1}(F, \mathbb{C}) \;\big/\;
       \bigl(F^m H^{2m-1}(F, \mathbb{C}) \sqcup H^{2m-1}(F, \mathbb{Q})\bigr)$$
     and disjointness `F^m ∩ H^{2m-1}(F, ℚ) = ⊥` in odd weight
     (`oddWeight_hodgeFiltration_disjoint_rationalLattice`) is proved unconditionally.
   - **Odd-Dimensional Symplectic Pairing and Picard–Lefschetz Unipotence**:
     `oddMiddlePairing_skewSymm`, `oddMiddlePairing_nondegenerate`, and for a vanishing cycle `δ`,
     `picardLefschetz_unipotent_and_symplectic` (`N_δ^2 = 0`, `T_δ` symplectic).
   - **Canonical Wang / Poincaré Monodromy Duality (`localSingularityDualEquiv`)**:
     For every symplectic monodromy operator `T_s`, an exact `ℚ`-linear isomorphism between the
     local singularity space `H^1(Δ_s^*, 𝕍_ℚ) := V / im(T_s - I)` and the local invariant cycles
     space `H^0(Δ_s^*, 𝕍_ℚ) := ker(T_s - I)`
     $$V \big/ \mathrm{im}(T_s - I) \;\simeq_{\mathbb{Q}}\; \bigl(\ker(T_s - I)\bigr)^{\vee}$$
     is proved; thus the local singularity invariant `sing_s(ν_{h^* α}) ≠ 0` inside
     `AdmissibleNormalFunctionPackage` occurs if and only if there exists a local invariant cycle
     with nonzero pairing.
3. **Contradiction Bridge (`SECTION 3`)**:
   - `HasLowerDimSupportWitness`: Shows that a witness `⟨f_* η, α⟩_X ≠ 0` with a smooth family
     `f : Y^{d_Y} ⟶ X` of dimension `m ≤ d_Y < 2m` is equivalent to `f^* α ≠ 0`.
   - `phantom_eq_zero_of_normalFunction_singularity_bridge` and the main global bridge theorem
     **`phantomProjector_eq_zero_of_normalFunctionSingularityBridge`**: If for every nonzero
     `α ∈ Phantom_{2m}(X, e)` there is a nontrivial normal function singularity
     `sing_s(ν_{h^* α}) ≠ 0` producing lower-dimensional support, then `α = 0`, `(Π_{Phantom})_* = 0`,
     `HasRightConiveauOneHodgeProjector`, and Phase 29's transcendental-subtracted diagonal
     decomposition hold unconditionally (all 4-folds + surface classes in all dimensions at `m = 2`;
     full `ClayMillenniumHodgeConjecture` for general `m ≥ 2` + Lefschetz `B`).
4. **Phase 31 Target and 1-Nodal Defect-Free Fiber Blindness (`SECTION 4`)**:
   - The complete, acyclic split required for Phase 31 (`HasNontrivialNormalFunctionSingularity`
     [GGT/BFNP existence] ∧ `NormalFunctionSingularityProducesLowerDimSupport` [CDK/BFNP algebraic
     support]) is formalized (`phantomProjector_eq_zero_of_phase31_lemmas`).
   - Combined with Phase 27D, it is proved that no critical fiber resolution with trivial
     (`Subsingleton`) global `ℚ`-factoriality defect (including generic 1-nodal Lefschetz pencils)
     can detect a primitive Hodge class (`criticalResolution_blind_of_trivial_qFactorialDefect`), and
     that in the case `b_2(X) = 1`, detection necessarily forces `Nontrivial (GlobalQFactorialDefectAt)`
     (`criticalResolution_detection_forces_nontrivial_defect`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Lefschetz Pencil and Base-Locus Blowup Bridge ===

section LefschetzPencilBridge

/-- **Lefschetz Pencil / Linear-System Family Data** on a smooth projective `2m`-fold `X / Spec ℂ`:
packages the base-locus blow-up `h : X̃^{2m} ⟶ X^{2m}` of degree `1` (`h_*(1_{X̃}) = 1_X`), the
parameter base `Base` (modeling `ℙ¹` for a Lefschetz pencil, or more generally the linear system
`|𝒪_X(k)|`), its critical discriminant predicate `IsCritical`, the smooth `(2m - 1)`-fold fibers
`i_t : X_t^{2m-1} ↪ X̃`, and smooth `(2m - 1)`-fold resolutions `r_s : X̃_s^{2m-1} ⟶ X̃` of the
critical/nodal fibers. -/
structure LefschetzPencilData {X : Scheme.{u}} {m : ℕ} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX] where
  /-- Total space `X̃^{2m}` obtained by blowing up the base locus `B^{2m-2} ⊂ X`. -/
  TotalSpace : Scheme.{u}
  /-- Structure morphism `X̃ ⟶ Spec ℂ`. -/
  toSpecTotal : TotalSpace ⟶ SpecComplex.{u}
  [smoothTotal : SmoothOfRelativeDimension (2 * m) toSpecTotal]
  [projTotal : IsProjectiveOverSpecC toSpecTotal]
  [irredTotal : IrreducibleSpace TotalSpace]
  /-- Ambient projective embedding `e_{X̃}` on the blow-up `X̃`. -/
  totalEmb : ProjectiveEmbedding toSpecTotal
  /-- Degree-1 birational blow-up morphism `h : X̃^{2m} ⟶ X^{2m}`. -/
  blowupMap : TotalSpace ⟶ X
  blowupMap_comm : blowupMap ≫ toSpecX = toSpecTotal
  /-- Birationality (degree 1): `h_*(1_{X̃}) = 1 • 1_X`. -/
  blowupMap_deg_one :
    smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) blowupMap blowupMap_comm
      (Nat.zero_le (2 * (2 * m))) (Nat.zero_le (2 * (2 * m))) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecTotal))) =
      (1 : ℚ) • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))
  /-- Parameter base (`ℙ¹(ℂ)` for a pencil, or `|𝒪_X(k)|` for a higher-dimensional family). -/
  Base : Type u
  /-- Discriminant / critical locus `Σ ⊆ Base` (nodal / singular fibers). -/
  IsCritical : Base → Prop
  /-- Smooth `(2m - 1)`-fold fiber `X_t` over each non-critical point `t ∈ Base \ Σ`. -/
  SmoothFiber : ∀ t : Base, ¬ IsCritical t → Scheme.{u}
  toSpecSmoothFiber : ∀ t (ht : ¬ IsCritical t), SmoothFiber t ht ⟶ SpecComplex.{u}
  [smoothFiber_smooth : ∀ t (ht : ¬ IsCritical t),
    SmoothOfRelativeDimension (2 * m - 1) (toSpecSmoothFiber t ht)]
  [smoothFiber_proj : ∀ t (ht : ¬ IsCritical t),
    IsProjectiveOverSpecC (toSpecSmoothFiber t ht)]
  /-- Inclusion morphism `i_t : X_t^{2m-1} ↪ X̃^{2m}` of each smooth fiber. -/
  smoothFiberIncl : ∀ t (ht : ¬ IsCritical t), SmoothFiber t ht ⟶ TotalSpace
  smoothFiberIncl_comm : ∀ t (ht : ¬ IsCritical t),
    smoothFiberIncl t ht ≫ toSpecTotal = toSpecSmoothFiber t ht
  /-- Smooth projective resolution `X̃_s^{2m-1}` of each critical/nodal fiber `X_s` (`s ∈ Σ`). -/
  CriticalFiberRes : ∀ s : Base, IsCritical s → Scheme.{u}
  toSpecCritRes : ∀ s (hs : IsCritical s), CriticalFiberRes s hs ⟶ SpecComplex.{u}
  [critRes_smooth : ∀ s (hs : IsCritical s),
    SmoothOfRelativeDimension (2 * m - 1) (toSpecCritRes s hs)]
  [critRes_proj : ∀ s (hs : IsCritical s), IsProjectiveOverSpecC (toSpecCritRes s hs)]
  /-- Resolution morphism `r_s : X̃_s^{2m-1} ⟶ X̃^{2m}` mapping onto the critical fiber `X_s`. -/
  critResMap : ∀ s (hs : IsCritical s), CriticalFiberRes s hs ⟶ TotalSpace
  critResMap_comm : ∀ s (hs : IsCritical s),
    critResMap s hs ≫ toSpecTotal = toSpecCritRes s hs

attribute [instance] LefschetzPencilData.smoothTotal
attribute [instance] LefschetzPencilData.projTotal
attribute [instance] LefschetzPencilData.irredTotal
attribute [instance] LefschetzPencilData.smoothFiber_smooth
attribute [instance] LefschetzPencilData.smoothFiber_proj
attribute [instance] LefschetzPencilData.critRes_smooth
attribute [instance] LefschetzPencilData.critRes_proj

/-- Commutativity of the composite smooth fiber morphism `i_t ≫ h : X_t ⟶ X` over `Spec ℂ`. -/
lemma LefschetzPencilData.smoothFiberToBase_comm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : LefschetzPencilData (m := m) toSpecX)
    (t : P.Base) (ht : ¬ P.IsCritical t) :
    (P.smoothFiberIncl t ht ≫ P.blowupMap) ≫ toSpecX = P.toSpecSmoothFiber t ht := by
  rw [Category.assoc, P.blowupMap_comm, P.smoothFiberIncl_comm]

/-- Commutativity of the composite critical fiber resolution `r_s ≫ h : X̃_s ⟶ X` over `Spec ℂ`. -/
lemma LefschetzPencilData.critResToBase_comm {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : LefschetzPencilData (m := m) toSpecX)
    (s : P.Base) (hs : P.IsCritical s) :
    (P.critResMap s hs ≫ P.blowupMap) ≫ toSpecX = P.toSpecCritRes s hs := by
  rw [Category.assoc, P.blowupMap_comm, P.critResMap_comm]

/-- **Smooth-Fiber Vanishing Subspace (`smoothFiberKernel`)**:
middle cohomology classes `β ∈ H^{2m}(X̃, ℚ)` on the pencil total space `X̃` whose restriction to
EVERY smooth fiber vanishes (`i_t^* β = 0` for all `t ∈ Base \ Σ`). These are precisely the
cohomology classes that induce an admissible normal function `ν_β` along `Base \ Σ`! -/
def LefschetzPencilData.smoothFiberKernel {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : LefschetzPencilData (m := m) toSpecX) :
    Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints P.toSpecTotal)) (2 * m)) where
  carrier := { β |
    ∀ (t : P.Base) (ht : ¬ P.IsCritical t),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.smoothFiberIncl t ht) (P.smoothFiberIncl_comm t ht) (2 * m) β = 0 }
  add_mem' := fun {a b} ha hb t ht ↦ by
    change smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
      (P.smoothFiberIncl t ht) (P.smoothFiberIncl_comm t ht) (2 * m) (a + b) = 0
    rw [map_add, ha t ht, hb t ht, add_zero]
  zero_mem' := fun t ht ↦ map_zero _
  smul_mem' := fun q {a} ha t ht ↦ by
    change smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
      (P.smoothFiberIncl t ht) (P.smoothFiberIncl_comm t ht) (2 * m) (q • a) = 0
    rw [map_smul, ha t ht, smul_zero]

/-- **STEP 1 — BLOW-UP INJECTIVITY AND SELF-INTERSECTION PRESERVATION
(`lefschetzPencil_phantom_pullback_injective`)**:
For EVERY irreducible `2m`-fold `X` (`m ≥ 2`), EVERY Lefschetz pencil `P`, and EVERY nonzero
phantom class `α ∈ Phantom_{2m}(X, e)`:
1. `h^* α ≠ 0` on the blow-up `X̃`,
2. `h^* α ∈ Phantom_{2m}(X̃, e_{X̃})` (remains a genuine primitive phantom class on `X̃`),
3. `⟨h^* α, h^* α⟩_{X̃} = ⟨α, α⟩_X` (exact preservation of the middle self-pairing!). -/
theorem lefschetzPencil_phantom_pullback_injective {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e) (hα_ne : α ≠ 0) :
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val ≠ 0 ∧
    (∃ hmem : smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val ∈ primitiveMiddleHodgeSubspace (m := m) P.totalEmb,
      (⟨smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val, hmem⟩ : primitiveMiddleHodgeSubspace (m := m) P.totalEmb) ∈
        primitivePhantomSubspace (m := m) P.totalEmb) ∧
    smoothProjective_middlePairing (m := m) (toSpecX := P.toSpecTotal)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val := by
  have hdom := phantom_pullback_injective_of_dominant hm P.totalEmb e P.blowupMap P.blowupMap_comm
    1 one_ne_zero P.blowupMap_deg_one hα hα_ne
  have hscale := pullback_middleSelfPairing_eq_mul_of_pushforward_unit P.blowupMap P.blowupMap_comm
    1 P.blowupMap_deg_one α.val
  rw [one_mul] at hscale
  exact ⟨hdom.1, hdom.2, hscale⟩

/-- **VANISHING ON ALL SMOOTH FIBERS (`lefschetzPencil_phantom_vanishes_on_smooth_fibers`)**:
For EVERY `α ∈ Phantom_{2m}(X, e)` (`m ≥ 2`) and EVERY smooth fiber `i_t : X_t^{2m-1} ↪ X̃` of a
Lefschetz pencil `P`, the pulled-back class `h^* α` vanishes on `X_t` (`i_t^*(h^* α) = 0`), and
equivalently `(i_t ≫ h)^* α = 0`. Thus `h^* α ∈ P.smoothFiberKernel` ALWAYS! -/
theorem lefschetzPencil_phantom_vanishes_on_smooth_fibers {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e) :
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
      (2 * m) α.val ∈ P.smoothFiberKernel ∧
    ∀ (t : P.Base) (ht : ¬ P.IsCritical t),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.smoothFiberIncl t ht ≫ P.blowupMap)
        (P.smoothFiberToBase_comm t ht) (2 * m) α.val = 0 := by
  have hcomp : ∀ (t : P.Base) (ht : ¬ P.IsCritical t),
      smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.smoothFiberIncl t ht ≫ P.blowupMap) (P.smoothFiberToBase_comm t ht) (2 * m) α.val = 0 :=
    fun t ht ↦ hα (P.SmoothFiber t ht) (2 * m - 1) (P.toSpecSmoothFiber t ht)
      (P.smoothFiberIncl t ht ≫ P.blowupMap) (P.smoothFiberToBase_comm t ht)
      (by omega) (by omega)
  refine ⟨fun t ht ↦ ?_, hcomp⟩
  rw [← smoothProjective_pullback_comp (d₁ := 2 * m - 1) (d₂ := 2 * m) (d₃ := 2 * m)
    (P.smoothFiberIncl t ht) (P.smoothFiberIncl_comm t ht) P.blowupMap P.blowupMap_comm
    (P.smoothFiberToBase_comm t ht) (2 * m) α.val]
  exact hcomp t ht

/-- Canonical `ℚ`-linear pullback `Phantom_{2m}(X, e) →ₗ[ℚ] P.smoothFiberKernel` along a
Lefschetz pencil blow-up `h : X̃ ⟶ X` (`m ≥ 2`). -/
def LefschetzPencilData.phantomToSmoothFiberKernel {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX) :
    primitivePhantomSubspace (m := m) e →ₗ[ℚ] P.smoothFiberKernel where
  toFun := fun α ↦
    ⟨smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
      (2 * m) α.val.val,
     (lefschetzPencil_phantom_vanishes_on_smooth_fibers hm e P α.prop).1⟩
  map_add' := fun a b ↦ Subtype.ext (map_add _ a.val.val b.val.val)
  map_smul' := fun q a ↦ Subtype.ext (map_smul _ q a.val.val)

/-- **VANISHING ON ALL CRITICAL FIBER RESOLUTIONS
(`lefschetzPencil_phantom_vanishes_on_critical_resolutions`)**:
Because `α ∈ Phantom_{2m}(X, e)` lies in the kernel of EVERY smooth `(2m - 1)`-fold pullback,
`r_s^*(h^* α) = 0` and `(r_s ≫ h)^* α = 0` on EVERY smooth resolution `r_s : X̃_s^{2m-1} ⟶ X̃`
of EVERY critical fiber `s ∈ Σ`. -/
theorem lefschetzPencil_phantom_vanishes_on_critical_resolutions {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (s : P.Base) (hs : P.IsCritical s) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs) (P.critResMap_comm s hs) (2 * m)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
          (2 * m) α.val) = 0 ∧
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) (2 * m) α.val = 0 := by
  have hcomp : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
      (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) (2 * m) α.val = 0 :=
    hα (P.CriticalFiberRes s hs) (2 * m - 1) (P.toSpecCritRes s hs)
      (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs)
      (by omega) (by omega)
  refine ⟨?_, hcomp⟩
  rw [← smoothProjective_pullback_comp (d₁ := 2 * m - 1) (d₂ := 2 * m) (d₃ := 2 * m)
    (P.critResMap s hs) (P.critResMap_comm s hs) P.blowupMap P.blowupMap_comm
    (P.critResToBase_comm s hs) (2 * m) α.val]
  exact hcomp

/-- **BLOW-UP DESCENT OF PHANTOM VANISHING (`phantomProjector_zero_of_totalSpace_phantom_free`)**:
If the blow-up total space `X̃` of a Lefschetz pencil `P` has `(Π_{Phantom}(e_{X̃}))_* = 0`, then
`(Π_{Phantom}(e_X))_* = 0` holds unconditionally on `X`! -/
theorem phantomProjector_zero_of_totalSpace_phantom_free {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX)
    (hTotal : correspondenceAction (d := 2 * m) (toSpecX := P.toSpecTotal)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) P.totalEmb) = 0) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 :=
  phantomProjector_zero_of_dominated_by_phantom_free hm P.totalEmb e P.blowupMap P.blowupMap_comm
    1 one_ne_zero P.blowupMap_deg_one hTotal

end LefschetzPencilBridge

-- === SECTION 2: Griffiths Intermediate Jacobian, Monodromy Duality, and Normal Function Singularity ===

section IntermediateJacobianAndNormalFunction

/-- **Constructive Rationalized Griffiths Intermediate Jacobian `J^m(F)_ℚ`**:
for ANY smooth projective `(2m - 1)`-fold `F / Spec ℂ`, constructed directly from the canonical
weight-`(2m - 1)` pure Hodge structure `V = H^{2m - 1}(F, ℚ)` as the exact quotient
`V_ℂ / (F^m V_ℂ ⊔ V_ℚ)`, modeling Carlson's extension group
`Ext^1_{MHS_ℚ}(ℚ(0), H^{2m - 1}(F, ℚ)(m))`. -/
def RationalIntermediateJacobian {F : Scheme.{u}} (m : ℕ) (toSpecF : F ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m - 1) toSpecF] [IsProjectiveOverSpecC toSpecF] : Type u :=
  let V := smoothProjective_canonicalPureHodgeStructure (d := 2 * m - 1) (toSpecC := toSpecF)
    (2 * m - 1)
  Complexification V.carrier ⧸
    ((V.hodgeFiltration (m : ℤ)).restrictScalars ℚ ⊔
      LinearMap.range (complexificationMap V.carrier))

instance instAddCommGroupRationalIntermediateJacobian {F : Scheme.{u}} {m : ℕ}
    {toSpecF : F ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF] :
    AddCommGroup (RationalIntermediateJacobian m toSpecF) := by
  unfold RationalIntermediateJacobian
  infer_instance

instance instModuleQRationalIntermediateJacobian {F : Scheme.{u}} {m : ℕ}
    {toSpecF : F ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF] :
    Module ℚ (RationalIntermediateJacobian m toSpecF) := by
  unfold RationalIntermediateJacobian
  infer_instance

/-- **ODD-WEIGHT DISJOINTNESS OF HODGE FILTRATION AND RATIONAL LATTICE
(`oddWeight_hodgeFiltration_disjoint_rationalLattice`)**:
For EVERY pure `ℚ`-Hodge structure `V` of odd weight `2m - 1` (`m ≥ 1`), the `m`-th Hodge
filtration `F^m V_ℂ` and the rational cohomology lattice `im(1 ⊗ · : V_ℚ → V_ℂ)` are strictly
disjoint (`F^m V_ℂ ∩ V_ℚ = ⊥`), confirming that `J^m(F)_ℚ = V_ℂ / (F^m ⊕ V_ℚ)` is non-collapsed! -/
theorem oddWeight_hodgeFiltration_disjoint_rationalLattice {m : ℕ} (hm : 1 ≤ m)
    (V : PureHodgeStructure.{u} ((2 * m - 1 : ℕ) : ℤ)) :
    Disjoint ((V.hodgeFiltration (m : ℤ)).restrictScalars ℚ)
      (LinearMap.range (complexificationMap V.carrier)) := by
  have hconj_smul : ∀ (c : ℂ) (w : Complexification V.carrier),
      complexificationConj V.carrier (c • w) =
        (starRingEnd ℂ c) • complexificationConj V.carrier w := by
    intro c w
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, complexificationConj_tmul, map_mul,
        complexificationConj_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hlt_zero : ∀ (z : Complexification V.carrier), z ∈ V.hodgeFiltration (m : ℤ) →
      ∀ s : ℤ, s < (m : ℤ) → DirectSum.decompose V.hodgePiece z s = 0 := by
    intro z hz s hs
    let proj_s : Complexification V.carrier →ₗ[ℂ] V.hodgePiece s :=
      (DirectSum.component ℂ ℤ (fun r ↦ V.hodgePiece r) s).comp
        (DirectSum.decomposeLinearEquiv V.hodgePiece).toLinearMap
    have hle : V.hodgeFiltration (m : ℤ) ≤ LinearMap.ker proj_s := by
      refine iSup₂_le fun r hr w hw ↦ ?_
      change DirectSum.decompose V.hodgePiece w s = 0
      rw [DirectSum.decompose_of_mem V.hodgePiece hw]
      exact DirectSum.of_eq_of_ne r s _ (by omega)
    exact hle hz
  have hge_zero : ∀ (z : Complexification V.carrier), z ∈ V.hodgeFiltration (m : ℤ) →
      ∀ s : ℤ, (m : ℤ) ≤ s →
        DirectSum.decompose V.hodgePiece (complexificationConj V.carrier z) s = 0 := by
    intro z hz s hs
    let L : Submodule ℂ (Complexification V.carrier) :=
      { carrier := { w | DirectSum.decompose V.hodgePiece (complexificationConj V.carrier w) s = 0 }
        add_mem' := fun {a b} ha hb ↦ by
          change DirectSum.decompose V.hodgePiece (complexificationConj V.carrier (a + b)) s = 0
          rw [map_add]
          change (DirectSum.decomposeLinearEquiv V.hodgePiece
            (complexificationConj V.carrier a + complexificationConj V.carrier b)) s = 0
          rw [map_add, DFinsupp.add_apply]
          change DirectSum.decompose V.hodgePiece (complexificationConj V.carrier a) s +
            DirectSum.decompose V.hodgePiece (complexificationConj V.carrier b) s = 0
          rw [ha, hb, add_zero]
        zero_mem' := by
          change DirectSum.decompose V.hodgePiece (complexificationConj V.carrier 0) s = 0
          rw [map_zero]
          change (DirectSum.decomposeLinearEquiv V.hodgePiece 0) s = 0
          rw [map_zero]; rfl
        smul_mem' := fun c {w} hw ↦ by
          change DirectSum.decompose V.hodgePiece (complexificationConj V.carrier (c • w)) s = 0
          rw [hconj_smul]
          change (DirectSum.decomposeLinearEquiv V.hodgePiece
            ((starRingEnd ℂ c) • complexificationConj V.carrier w)) s = 0
          rw [map_smul, DFinsupp.smul_apply]
          change (starRingEnd ℂ c) •
            DirectSum.decompose V.hodgePiece (complexificationConj V.carrier w) s = 0
          rw [hw, smul_zero] }
    have hle : V.hodgeFiltration (m : ℤ) ≤ L := by
      refine iSup₂_le fun r hr w hw ↦ ?_
      have hsym := V.hodgeSymmetry r w hw
      change DirectSum.decompose V.hodgePiece (complexificationConj V.carrier w) s = 0
      rw [DirectSum.decompose_of_mem V.hodgePiece hsym]
      have hne : s ≠ ((2 * m - 1 : ℕ) : ℤ) - r := by omega
      exact DirectSum.of_eq_of_ne _ s _ hne
    exact hle hz
  rw [Submodule.disjoint_def]
  intro z hzF hzQ
  rcases hzQ with ⟨v, rfl⟩
  have hdec0 : DirectSum.decompose V.hodgePiece (complexificationMap V.carrier v) = 0 := by
    ext s
    by_cases hsm : s < (m : ℤ)
    · rw [hlt_zero _ hzF s hsm]; rfl
    · have hconj_fix := complexificationConj_complexificationMap v
      have h0 := hge_zero _ hzF s (by omega)
      rw [hconj_fix] at h0
      rw [h0]; rfl
  exact (DirectSum.decomposeLinearEquiv V.hodgePiece).map_eq_zero_iff.mp hdec0

/-- **Odd-Dimensional Middle Symplectic Pairing `⟨·, ·⟩_F`** on `H^{2m - 1}(F, ℚ)` for a smooth
projective `(2m - 1)`-fold `F` (`m ≥ 1`). -/
def oddMiddlePairing {F : Scheme.{u}} {m : ℕ} (toSpecF : F ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m - 1) toSpecF] [IsProjectiveOverSpecC toSpecF] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) →ₗ[ℚ] ℚ where
  toFun := fun u ↦
    { toFun := fun v ↦
        smoothProjective_canonicalTraceTop (d := 2 * m - 1) (toSpecC := toSpecF)
          (cohomCast (by omega : (2 * m - 1) + (2 * m - 1) = 2 * (2 * m - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecF))
              (2 * m - 1) (2 * m - 1) u v))
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun q v ↦ by simp [map_smul] }
  map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
  map_smul' := fun q u ↦ LinearMap.ext fun v ↦ by simp [map_smul]

/-- **SKEW-SYMMETRY OF ODD-DEGREE FIBER PAIRING (`oddMiddlePairing_skewSymm`)**:
On EVERY smooth projective `(2m - 1)`-fold `F` (`m ≥ 1`), `⟨u, v⟩_F = -⟨v, u⟩_F` and
`⟨u, u⟩_F = 0`! -/
theorem oddMiddlePairing_skewSymm {F : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecF : F ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    (u v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)) :
    oddMiddlePairing toSpecF u v = -(oddMiddlePairing toSpecF v u) := by
  change smoothProjective_canonicalTraceTop (d := 2 * m - 1) (toSpecC := toSpecF) _ =
    -(smoothProjective_canonicalTraceTop (d := 2 * m - 1) (toSpecC := toSpecF) _)
  have hcomm := smoothProjective_cup_comm (d := 2 * m - 1) (toSpecC := toSpecF) u v
  have hodd1 : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hodd : Odd ((2 * m - 1) * (2 * m - 1)) := hodd1.mul hodd1
  rw [hodd.neg_one_pow, neg_one_smul] at hcomm
  have h1 := congrArg (cohomCast (by omega : (2 * m - 1) + (2 * m - 1) = 2 * (2 * m - 1))) hcomm
  rw [cohomCast_comp, map_neg] at h1
  rw [h1, map_neg, neg_neg]

theorem oddMiddlePairing_self {F : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecF : F ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)) :
    oddMiddlePairing toSpecF u u = 0 := by
  have h := oddMiddlePairing_skewSymm hm u u
  linarith

/-- **NONDEGENERACY OF ODD-DEGREE FIBER PAIRING (`oddMiddlePairing_nondegenerate`)**:
On EVERY smooth projective `(2m - 1)`-fold `F`, `oddMiddlePairing` is nondegenerate! -/
theorem oddMiddlePairing_nondegenerate {F : Scheme.{u}} {m : ℕ}
    {toSpecF : F ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    {u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)}
    (hu : ∀ v, oddMiddlePairing toSpecF u v = 0) : u = 0 := by
  have heq : ∀ x y, oddMiddlePairing toSpecF x y =
      smoothProjective_rationalPoincarePairing (d := 2 * m - 1) (toSpecC := toSpecF)
        (by omega : 2 * m - 1 ≤ 2 * (2 * m - 1)) x
        (cohomCast (by omega : 2 * m - 1 = 2 * (2 * m - 1) - (2 * m - 1)) y) := by
    intro x y
    change smoothProjective_canonicalTraceTop (d := 2 * m - 1) (toSpecC := toSpecF) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m - 1) (toSpecC := toSpecF) _
    congr 1
    have haux : ∀ {b : ℕ} (hb : 2 * m - 1 = b) (hsum : (2 * m - 1) + b = 2 * (2 * m - 1)),
        cohomCast (by omega : (2 * m - 1) + (2 * m - 1) = 2 * (2 * m - 1))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecF))
            (2 * m - 1) (2 * m - 1) x y) =
        cohomCast hsum
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecF))
            (2 * m - 1) b x (cohomCast hb y)) := by
      rintro _ rfl hsum; rfl
    exact haux (by omega) _
  refine smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 * m - 1)
    (toSpecC := toSpecF) (by omega : 2 * m - 1 ≤ 2 * (2 * m - 1)) ?_
  apply LinearMap.ext; intro w
  have h1 := hu (cohomCast (by omega : 2 * (2 * m - 1) - (2 * m - 1) = 2 * m - 1) w)
  rw [heq, cohomCast_comp] at h1
  rw [map_zero, LinearMap.zero_apply]
  exact h1

/-- **Picard–Lefschetz Variation Operator `N_δ(x) = ⟨x, δ⟩_F • δ`** for a vanishing cycle
`δ ∈ H^{2m - 1}(F, ℚ)` of a nodal `(2m - 1)`-fold fiber. -/
def picardLefschetzVariation {F : Scheme.{u}} {m : ℕ}
    (toSpecF : F ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    (δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) where
  toFun := fun x ↦ oddMiddlePairing toSpecF x δ • δ
  map_add' := fun x₁ x₂ ↦ by rw [map_add, LinearMap.add_apply, add_smul]
  map_smul' := fun q x ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]; rfl

/-- **Picard–Lefschetz Local Monodromy `T_δ = id + N_δ`** around a nodal `(2m - 1)`-fold fiber. -/
def picardLefschetzMonodromy {F : Scheme.{u}} {m : ℕ}
    (toSpecF : F ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    (δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1) :=
  LinearMap.id + picardLefschetzVariation toSpecF δ

/-- **PICARD–LEFSCHETZ UNIPOTENCY & SYMPLECTICITY (`picardLefschetz_unipotent_and_symplectic`)**:
For EVERY vanishing cycle `δ ∈ H^{2m - 1}(F, ℚ)` on a smooth `(2m - 1)`-fold fiber (`m ≥ 1`):
1. `N_δ ∘ N_δ = 0` (unipotency index `≤ 2`),
2. `T_δ` preserves the symplectic pairing `oddMiddlePairing`,
3. `im(N_δ) ≤ ℚ•δ ≤ ker(N_δ)`! -/
theorem picardLefschetz_unipotent_and_symplectic {F : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    (toSpecF : F ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m - 1) toSpecF]
    [IsProjectiveOverSpecC toSpecF]
    (δ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)) :
    (picardLefschetzVariation toSpecF δ).comp (picardLefschetzVariation toSpecF δ) = 0 ∧
    (∀ x y, oddMiddlePairing toSpecF (picardLefschetzMonodromy toSpecF δ x)
        (picardLefschetzMonodromy toSpecF δ y) = oddMiddlePairing toSpecF x y) ∧
    (LinearMap.range (picardLefschetzVariation toSpecF δ) ≤ Submodule.span ℚ {δ} ∧
      Submodule.span ℚ {δ} ≤ LinearMap.ker (picardLefschetzVariation toSpecF δ)) := by
  have hδδ : oddMiddlePairing toSpecF δ δ = 0 := oddMiddlePairing_self hm δ
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    change oddMiddlePairing toSpecF (oddMiddlePairing toSpecF x δ • δ) δ • δ = 0
    rw [map_smul, LinearMap.smul_apply, hδδ, smul_zero, zero_smul]
  · intro x y
    change oddMiddlePairing toSpecF (x + oddMiddlePairing toSpecF x δ • δ)
      (y + oddMiddlePairing toSpecF y δ • δ) = oddMiddlePairing toSpecF x y
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hδδ, smul_zero, mul_zero, add_zero, oddMiddlePairing_skewSymm hm δ y]
    ring
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    change oddMiddlePairing toSpecF δ δ • δ = 0
    rw [hδδ, zero_smul]

/-- **Symplectic Local Monodromy Data (`PencilMonodromyData`)** along a Lefschetz pencil `P`:
at each critical point `s ∈ Σ`, selects a nearby smooth reference fiber `t_s ∈ Base \ Σ` and its
symplectic local monodromy endomorphism `T_s ∈ Sp(H^{2m - 1}(X_{t_s}, ℚ))`. -/
structure PencilMonodromyData {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : LefschetzPencilData (m := m) toSpecX) where
  /-- Nearby smooth reference point `t_s ∈ Base \ Σ` for each critical point `s ∈ Σ`. -/
  refPt : ∀ s : P.Base, P.IsCritical s → P.Base
  refSmooth : ∀ s (hs : P.IsCritical s), ¬ P.IsCritical (refPt s hs)
  /-- Local monodromy operator `T_s : H^{2m - 1}(X_{t_s}, ℚ) →ₗ[ℚ] H^{2m - 1}(X_{t_s}, ℚ)`. -/
  monodromy : ∀ s (hs : P.IsCritical s),
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (refPt s hs) (refSmooth s hs))))
      (2 * m - 1) →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (refPt s hs) (refSmooth s hs))))
      (2 * m - 1)
  /-- Monodromy preserves the fiber's symplectic Poincaré pairing (`T_s ∈ Sp`). -/
  symplectic : ∀ s (hs : P.IsCritical s) x y,
    oddMiddlePairing (P.toSpecSmoothFiber (refPt s hs) (refSmooth s hs))
      (monodromy s hs x) (monodromy s hs y) =
    oddMiddlePairing (P.toSpecSmoothFiber (refPt s hs) (refSmooth s hs)) x y

/-- Monodromy variation `N_s := T_s - id` at a critical fiber `s ∈ Σ`. -/
def PencilMonodromyData.variation {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    (M : PencilMonodromyData hm P) (s : P.Base) (hs : P.IsCritical s) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (M.refPt s hs) (M.refSmooth s hs))))
      (2 * m - 1) →ₗ[ℚ]
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (M.refPt s hs) (M.refSmooth s hs))))
      (2 * m - 1) :=
  M.monodromy s hs - LinearMap.id

/-- **Local Invariant Cycles `H^0(Δ_s^*, 𝕍_ℚ) := ker(T_s - I)`** at a critical point `s ∈ Σ`. -/
def PencilMonodromyData.localInvariantCycles {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    (M : PencilMonodromyData hm P) (s : P.Base) (hs : P.IsCritical s) :
    Submodule ℚ
      (RationalSingularCohomology
        (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (M.refPt s hs) (M.refSmooth s hs))))
        (2 * m - 1)) :=
  LinearMap.ker (M.variation s hs)

/-- **Local Singularity Space `H^1(Δ_s^*, 𝕍_ℚ) := V_{t_s} / im(T_s - I)`** (monodromy coinvariants)
at a critical fiber `s ∈ Σ`, where the GGT / BFNP local singularity invariant `sing_s(ν)` lives! -/
def PencilMonodromyData.localSingularitySpace {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    (M : PencilMonodromyData hm P) (s : P.Base) (hs : P.IsCritical s) : Type u :=
  RationalSingularCohomology
    (TopCat.of (ComplexPoints (P.toSpecSmoothFiber (M.refPt s hs) (M.refSmooth s hs))))
    (2 * m - 1) ⧸
  LinearMap.range (M.variation s hs)

instance instAddCommGroupLocalSingularitySpace {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    {M : PencilMonodromyData hm P} {s : P.Base} {hs : P.IsCritical s} :
    AddCommGroup (M.localSingularitySpace s hs) := by
  unfold PencilMonodromyData.localSingularitySpace
  infer_instance

instance instModuleQLocalSingularitySpace {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    {M : PencilMonodromyData hm P} {s : P.Base} {hs : P.IsCritical s} :
    Module ℚ (M.localSingularitySpace s hs) := by
  unfold PencilMonodromyData.localSingularitySpace
  infer_instance

/-- **CANONICAL WANG / POINCARÉ MONODROMY DUALITY (`localSingularityDualEquiv`)**:
For EVERY symplectic monodromy operator `T_s ∈ Sp(H^{2m - 1}(X_{t_s}, ℚ))` at a critical fiber
`s ∈ Σ`, the symplectic Poincaré pairing descends to an **EXACT `ℚ`-linear isomorphism**
$$H^1(\Delta_s^*, \mathbb{V}_{\mathbb{Q}}) \;=\; V_{t_s} \big/ \mathrm{im}(T_s - I)
  \;\xrightarrow{\;\sim\;}\; \bigl(\ker(T_s - I)\bigr)^{\vee}
  \;=\; H^0(\Delta_s^*, \mathbb{V}_{\mathbb{Q}})^{\vee}!$$ -/
def localSingularityDualEquiv {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    (M : PencilMonodromyData hm P) (s : P.Base) (hs : P.IsCritical s) :
    M.localSingularitySpace s hs ≃ₗ[ℚ] (M.localInvariantCycles s hs →ₗ[ℚ] ℚ) := by
  let toSpecF := P.toSpecSmoothFiber (M.refPt s hs) (M.refSmooth s hs)
  let V := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecF)) (2 * m - 1)
  have _ : Module.Finite ℚ V :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m - 1) (toSpecC := toSpecF)
      (2 * m - 1)
  let ω := oddMiddlePairing (m := m) toSpecF
  let T := M.monodromy s hs
  let N := M.variation s hs
  -- Step 1: Restriction map `Φ : V →ₗ[ℚ] (ker N →ₗ[ℚ] ℚ)` given by `v ↦ (y ↦ ω v y)`.
  let Φ : V →ₗ[ℚ] (LinearMap.ker N →ₗ[ℚ] ℚ) :=
    { toFun := fun v ↦ (ω v).comp (LinearMap.ker N).subtype
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]
      map_smul' := fun q v ↦ LinearMap.ext fun y ↦ by simp [map_smul] }
  -- Step 2: `im(N) ≤ ker(Φ)` via `T ∈ Sp` (`T y = y → ω (T x - x) y = ω (T x) (T y) - ω x y = 0`).
  have hle : LinearMap.range N ≤ LinearMap.ker Φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    have hy_fix : T y.val = y.val := by
      have h0 : T y.val - y.val = 0 := y.prop
      exact sub_eq_zero.mp h0
    change ω (T x - x) y.val = 0
    rw [map_sub, LinearMap.sub_apply]
    conv_lhs => arg 1; rw [← hy_fix]
    rw [M.symplectic s hs x y.val, sub_self]
  -- Step 3: `Φ` is surjective (nondegeneracy of `ω` gives `V ≃ V^∨`, plus projection onto `ker N`).
  have hΦ_surj : Function.Surjective Φ := by
    have hω_inj : Function.Injective ω := by
      intro u₁ u₂ h
      apply sub_eq_zero.mp
      refine oddMiddlePairing_nondegenerate (m := m) (toSpecF := toSpecF) fun v ↦ ?_
      have hv := LinearMap.congr_fun h v
      change ω (u₁ - u₂) v = 0
      rw [map_sub, LinearMap.sub_apply, hv, sub_self]
    have hω_surj : Function.Surjective ω :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℚ) (V := V)).symm).mp hω_inj
    intro ℓ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker N)
    let proj : V →ₗ[ℚ] LinearMap.ker N := Submodule.projectionOnto _ _ hW
    obtain ⟨v, hv⟩ := hω_surj (ℓ.comp proj)
    refine ⟨v, LinearMap.ext fun y ↦ ?_⟩
    change ω v y.val = ℓ y
    rw [hv]
    change ℓ (proj y.val) = ℓ y
    dsimp only [proj]
    rw [Submodule.projectionOnto_apply_left hW y]
  -- Step 4: Rank-nullity gives `finrank (im N) = finrank (ker Φ)`, hence `im(N) = ker(Φ)`!
  have hEq : LinearMap.range N = LinearMap.ker Φ := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hrN : Module.finrank ℚ (LinearMap.range N) + Module.finrank ℚ (LinearMap.ker N) =
        Module.finrank ℚ V := LinearMap.finrank_range_add_finrank_ker N
    have hrΦ := LinearMap.finrank_range_add_finrank_ker Φ
    have hrangeΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
    rw [hrangeΦ, finrank_top, Subspace.dual_finrank_eq] at hrΦ
    have hsum : Module.finrank ℚ (LinearMap.range N) + Module.finrank ℚ (LinearMap.ker N) =
        Module.finrank ℚ (LinearMap.ker Φ) + Module.finrank ℚ (LinearMap.ker N) :=
      hrN.trans (hrΦ.symm.trans (Nat.add_comm _ _))
    exact Nat.add_right_cancel hsum
  -- Step 5: `Submodule.liftQ` descends `Φ` to a bijective linear map!
  let ψ : M.localSingularitySpace s hs →ₗ[ℚ] (M.localInvariantCycles s hs →ₗ[ℚ] ℚ) :=
    Submodule.liftQ (LinearMap.range N) Φ hle
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot (LinearMap.range N) Φ hle (by rw [hEq])
  have hψ_surj : Function.Surjective ψ := by
    intro ℓ
    obtain ⟨v, rfl⟩ := hΦ_surj ℓ
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩

/-- **INVARIANT-CYCLE DETECTION OF LOCAL SINGULARITIES
(`localSingularity_ne_zero_iff_exists_invariantCycle_pairing`)**:
A local singularity `σ ∈ H^1(Δ_s^*, 𝕍_ℚ)` is nonzero **IF AND ONLY IF** there exists a local
invariant cycle `γ ∈ H^{2m - 1}(X_{t_s}, ℚ)^{T_s}` pairing nontrivially with `σ`! -/
theorem localSingularity_ne_zero_iff_exists_invariantCycle_pairing {X : Scheme.{u}} {m : ℕ}
    {hm : 2 ≤ m} {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    (M : PencilMonodromyData hm P) (s : P.Base) (hs : P.IsCritical s)
    (σ : M.localSingularitySpace s hs) :
    σ ≠ 0 ↔ ∃ γ : M.localInvariantCycles s hs, localSingularityDualEquiv M s hs σ γ ≠ 0 := by
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    have h0 : localSingularityDualEquiv M s hs σ = 0 := LinearMap.ext hno
    exact hne ((localSingularityDualEquiv M s hs).map_eq_zero_iff.mp h0)
  · rintro ⟨γ, hγ⟩ h0
    rw [h0, map_zero, LinearMap.zero_apply] at hγ
    exact hγ rfl

/-- **STEP 2 — ADMISSIBLE NORMAL FUNCTION & SINGULARITY PACKAGE
(`AdmissibleNormalFunctionPackage`)**:
Along a Lefschetz pencil `P` with symplectic monodromy data `M`, models the linear assignment
`β ↦ ν_β` sending every smooth-fiber-vanishing cohomology class `β ∈ P.smoothFiberKernel` to:
1. Its section `ν_β(t) ∈ J^m(X_t)_ℚ` of the constructive Griffiths intermediate Jacobian bundle
   over the smooth locus `Base \ Σ`, and
2. Its local singularity invariant `sing_s(ν_β) ∈ H^1(Δ_s^*, 𝕍_ℚ)` at every critical fiber
   `s ∈ Σ` (Green–Griffiths–Thomas / BFNP framework). -/
structure AdmissibleNormalFunctionPackage {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (P : LefschetzPencilData (m := m) toSpecX)
    (M : PencilMonodromyData hm P) where
  /-- Normal function section `ν_β(t) ∈ J^m(X_t)_ℚ` over the smooth locus `Base \ Σ`. -/
  evalSection : P.smoothFiberKernel →ₗ[ℚ]
    ∀ t : { t : P.Base // ¬ P.IsCritical t },
      RationalIntermediateJacobian m (P.toSpecSmoothFiber t.val t.prop)
  /-- Local singularity invariant `sing_s(ν_β) ∈ H^1(Δ_s^*, 𝕍_ℚ)` at critical fibers `s ∈ Σ`. -/
  localSing : ∀ (s : P.Base) (hs : P.IsCritical s),
    P.smoothFiberKernel →ₗ[ℚ] M.localSingularitySpace s hs

/-- **Global Singularity Invariant** `sing(ν_β) = (sing_s(ν_β))_{s ∈ Σ}` across all critical fibers
of the pencil `P`. -/
def AdmissibleNormalFunctionPackage.globalSing {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] {P : LefschetzPencilData (m := m) toSpecX}
    {M : PencilMonodromyData hm P} (NF : AdmissibleNormalFunctionPackage hm P M) :
    P.smoothFiberKernel →ₗ[ℚ]
      ∀ s : { s : P.Base // P.IsCritical s }, M.localSingularitySpace s.val s.prop where
  toFun := fun β s ↦ NF.localSing s.val s.prop β
  map_add' := fun β₁ β₂ ↦ by funext s; exact map_add (NF.localSing s.val s.prop) β₁ β₂
  map_smul' := fun q β ↦ by funext s; exact map_smul (NF.localSing s.val s.prop) q β

/-- The admissible normal function `ν_{h^* α}` attached directly to a phantom class
`α ∈ Phantom_{2m}(X, e)` along the pencil `P` (via Step 1's `phantomToSmoothFiberKernel`). -/
def AdmissibleNormalFunctionPackage.phantomSection {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {P : LefschetzPencilData (m := m) toSpecX} {M : PencilMonodromyData hm P}
    (NF : AdmissibleNormalFunctionPackage hm P M) :
    primitivePhantomSubspace (m := m) e →ₗ[ℚ]
      ∀ t : { t : P.Base // ¬ P.IsCritical t },
        RationalIntermediateJacobian m (P.toSpecSmoothFiber t.val t.prop) :=
  NF.evalSection.comp (P.phantomToSmoothFiberKernel hm e)

/-- The local singularity invariant `sing_s(ν_{h^* α}) ∈ H^1(Δ_s^*, 𝕍_ℚ)` attached directly to a
phantom class `α ∈ Phantom_{2m}(X, e)` at a critical fiber `s ∈ Σ`. -/
def AdmissibleNormalFunctionPackage.phantomLocalSing {X : Scheme.{u}} {m : ℕ} {hm : 2 ≤ m}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {P : LefschetzPencilData (m := m) toSpecX} {M : PencilMonodromyData hm P}
    (NF : AdmissibleNormalFunctionPackage hm P M) (s : P.Base) (hs : P.IsCritical s) :
    primitivePhantomSubspace (m := m) e →ₗ[ℚ] M.localSingularitySpace s hs :=
  (NF.localSing s hs).comp (P.phantomToSmoothFiberKernel hm e)

end IntermediateJacobianAndNormalFunction

-- === SECTION 3: Contradiction Bridge (Singularity Support Kills α and Π_{Phantom}) ===

section ContradictionBridge

/-- **Lower-Dimensional Support Witness (`HasLowerDimSupportWitness`)**:
a smooth projective lower-dimensional family `f : Y^{d_Y} ⟶ X^{2m}` (`m ≤ d_Y < 2m`) carrying a
cohomology class `η ∈ H^{2(d_Y - m)}(Y, ℚ)` whose Gysin pushforward pairs nontrivially against
`α ∈ H^{2m}(X, ℚ)`: `⟨f_*(η), α⟩_X ≠ 0`. -/
def HasLowerDimSupportWitness {X : Scheme.{u}} {m : ℕ} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) : Prop :=
  ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
    (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY) (_hlo : m ≤ d_Y) (_hhi : d_Y < 2 * m)
    (η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (d_Y - m))),
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hf
          (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m))
          (by omega) η) α ≠ 0

/-- **Gysin–Poincaré Adjunction Equivalence**
(`hasLowerDimSupportWitness_iff_exists_pullback_ne_zero`):
`HasLowerDimSupportWitness toSpecX α` holds **IF AND ONLY IF** some smooth projective
lower-dimensional family `f : Y^{d_Y} ⟶ X^{2m}` (`m ≤ d_Y < 2m`) has nonzero pullback
`f^* α ≠ 0`! -/
theorem hasLowerDimSupportWitness_iff_exists_pullback_ne_zero {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    HasLowerDimSupportWitness toSpecX α ↔
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY),
        m ≤ d_Y ∧ d_Y < 2 * m ∧
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) α ≠ 0 := by
  have hmid_eq : ∀ u v, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) u v =
      smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
        (by omega : 2 * m ≤ 2 * (2 * m)) u
        (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) v) := by
    intro u v
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
    congr 1
    have haux : ∀ {b : ℕ} (hb : 2 * m = b) (hsum : 2 * m + b = 2 * (2 * m)),
        cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) u v) =
        cohomCast hsum
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) b u
            (cohomCast hb v)) := by
      rintro _ rfl hsum; rfl
    exact haux (by omega) _
  constructor
  · rintro ⟨Y, d_Y, toSpecY, _, _, f, hf, hlo, hhi, η, hne⟩
    refine ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hf, hlo, hhi, ?_⟩
    intro hpb0
    apply hne
    rw [hmid_eq, smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hf
      (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)]
    have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
        (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf b (cohomCast hab z) =
          cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf a z) := by
      rintro a _ rfl z; rfl
    rw [hpb_cast, hpb0, map_zero, map_zero, map_zero]
  · rintro ⟨Y, d_Y, toSpecY, _, _, f, hf, hlo, hhi, hpb_ne⟩
    refine ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hf, hlo, hhi, ?_⟩
    by_contra hno
    push Not at hno
    apply hpb_ne
    have hzero : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * m ≤ 2 * d_Y)
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) α) = 0 := by
      apply LinearMap.ext; intro w
      let η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (d_Y - m)) :=
        cohomCast (by omega : 2 * d_Y - 2 * m = 2 * (d_Y - m)) w
      have h0 := hno η
      rw [hmid_eq, smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := 2 * m) f hf
        (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) (by omega : 2 * m ≤ 2 * (2 * m)) (by omega)] at h0
      have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
          smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf b (cohomCast hab z) =
            cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf a z) := by
        rintro a _ rfl z; rfl
      rw [hpb_cast, cohomCast_comp] at h0
      have hsymm := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY)
        (by omega : d_Y - m ≤ d_Y) η
        (cohomCast (by omega : 2 * m = 2 * (d_Y - (d_Y - m)))
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) f hf (2 * m) α))
      rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply]
        at hsymm
      have hcastL : ∀ {a : ℕ} (ha : a = 2 * d_Y - 2 * (d_Y - m))
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m)),
          smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
              (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) η
              (cohomCast (by omega : 2 * m = 2 * d_Y - 2 * (d_Y - m)) z) =
            smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
              (by omega : 2 * (d_Y - m) ≤ 2 * d_Y) η
              (cohomCast ha (cohomCast (by omega : 2 * m = a) z)) := by
        rintro _ rfl z; rw [cohomCast_comp]
      rw [hcastL (by omega : 2 * (d_Y - (d_Y - m)) = 2 * d_Y - 2 * (d_Y - m)),
        hsymm] at h0
      have hcastR : ∀ {p : ℕ} (hp : p = m) (hp_le : 2 * p ≤ 2 * d_Y)
          (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m))
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (d_Y - m))),
          smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY) hp_le
              (cohomCast (by omega : 2 * m = 2 * p) z)
              (cohomCast (by omega : 2 * (d_Y - m) = 2 * d_Y - 2 * p) u) =
            smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
              (by omega : 2 * m ≤ 2 * d_Y) z
              (cohomCast (by omega : 2 * (d_Y - m) = 2 * d_Y - 2 * m) u) := by
        rintro _ rfl hp_le z u; rfl
      rw [cohomCast_comp] at h0
      rw [hcastR (by omega : d_Y - (d_Y - m) = m) (by omega)] at h0
      dsimp only [η] at h0
      rw [cohomCast_comp] at h0
      rw [LinearMap.zero_apply]
      exact h0
    exact smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * m ≤ 2 * d_Y) (hzero.trans (map_zero _).symm)

/-- **DIRECT CONTRADICTION WITH `α ∈ K(X)` (`phantom_eq_zero_of_lowerDimSupportWitness`)**:
Any phantom class `α ∈ Phantom_{2m}(X, e)` admitting a lower-dimensional support witness
(`∃ f : Y^{d_Y} ⟶ X`, `m ≤ d_Y < 2m`, `⟨f_* η, α⟩_X ≠ 0`) is forced to vanish (`α = 0`)! -/
theorem phantom_eq_zero_of_lowerDimSupportWitness {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (hWit : HasLowerDimSupportWitness toSpecX α.val) :
    α = 0 := by
  exfalso
  obtain ⟨Y, d_Y, toSpecY, _, _, f, hf, hlo, hhi, hpb_ne⟩ :=
    (hasLowerDimSupportWitness_iff_exists_pullback_ne_zero α.val).mp hWit
  exact hpb_ne (hα Y d_Y toSpecY f hf hlo hhi)

/-- **CRITICAL-FIBER RESOLUTION CONTRADICTION
(`phantom_eq_zero_of_criticalResolution_pairing_ne_zero`)**:
If at some critical fiber `s ∈ Σ` of a Lefschetz pencil `P`, a class
`η ∈ H^{2(m - 1)}(X̃_s, ℚ)` on the critical fiber resolution `r_s : X̃_s^{2m-1} ⟶ X̃` pairs
nontrivially with `h^* α` on `X̃` (`⟨(r_s)_*(η), h^* α⟩_{X̃} ≠ 0`), then `α = 0`! -/
theorem phantom_eq_zero_of_criticalResolution_pairing_ne_zero {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (s : P.Base) (hs : P.IsCritical s)
    (η : RationalSingularCohomology (TopCat.of (ComplexPoints (P.toSpecCritRes s hs)))
      (2 * ((2 * m - 1) - m)))
    (hne : smoothProjective_middlePairing (m := m) (toSpecX := P.toSpecTotal)
      (smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs) (P.critResMap_comm s hs)
        (by omega : 2 * ((2 * m - 1) - m) ≤ 2 * (2 * m - 1))
        (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) η)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val) ≠ 0) :
    α = 0 := by
  exfalso
  have hWit : HasLowerDimSupportWitness P.toSpecTotal
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) α.val) :=
    ⟨P.CriticalFiberRes s hs, 2 * m - 1, P.toSpecCritRes s hs, inferInstance, inferInstance,
      P.critResMap s hs, P.critResMap_comm s hs, by omega, by omega, η, hne⟩
  obtain ⟨Y, d_Y, toSpecY, _, _, f, hf, hlo, hhi, hpb_ne⟩ :=
    (hasLowerDimSupportWitness_iff_exists_pullback_ne_zero _).mp hWit
  rw [← smoothProjective_pullback_comp (d₁ := d_Y) (d₂ := 2 * m) (d₃ := 2 * m) f hf P.blowupMap
    P.blowupMap_comm (by rw [Category.assoc, P.blowupMap_comm, hf]) (2 * m) α.val] at hpb_ne
  exact hpb_ne (hα Y d_Y toSpecY (f ≫ P.blowupMap)
    (by rw [Category.assoc, P.blowupMap_comm, hf]) hlo hhi)

/-- **STEP 3 — POINTWISE NORMAL-FUNCTION SINGULARITY CONTRADICTION
(`phantom_eq_zero_of_normalFunction_singularity_bridge`)**:
If `α ∈ Phantom_{2m}(X, e)` has a nonzero local singularity `sing_s(ν_{h^* α}) ≠ 0` at a critical
fiber `s ∈ Σ` of a pencil `(P, M, NF)` whose vanishing-cycle / Hodge-locus support produces a
lower-dimensional support witness `HasLowerDimSupportWitness toSpecX α.val`, then `α = 0`! -/
theorem phantom_eq_zero_of_normalFunction_singularity_bridge {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX) (M : PencilMonodromyData hm P)
    (NF : AdmissibleNormalFunctionPackage hm P M)
    {α : primitiveMiddleHodgeSubspace (m := m) e}
    (hα : α ∈ primitivePhantomSubspace (m := m) e)
    (s : P.Base) (hs : P.IsCritical s)
    (hsing : NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0)
    (hSupport : NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 →
      HasLowerDimSupportWitness toSpecX α.val) :
    α = 0 :=
  phantom_eq_zero_of_lowerDimSupportWitness e hα (hSupport hsing)

/-- **MAIN STEP 3 GLOBAL BRIDGE THEOREM
(`phantomProjector_eq_zero_of_normalFunctionSingularityBridge`)**:
On ANY irreducible smooth complex projective `2m`-fold `X` (`m ≥ 2`), if EVERY nonzero phantom
class `α ∈ Phantom_{2m}(X, e)` admits a Lefschetz pencil `(P, M, NF)` and critical fiber `s ∈ Σ`
with a nonzero local singularity `sing_s(ν_{h^* α}) ≠ 0` whose support yields a lower-dimensional
family `f : Y^{d_Y} ⟶ X` (`m ≤ d_Y < 2m`) with `⟨f_* η, α⟩_X ≠ 0`, then **SIMULTANEOUSLY**:
1. `Subsingleton (primitivePhantomSubspace (m := m) e)` (`Phantom_{2m}(X, e) = 0`),
2. `(Π_{Phantom}(e))_* = 0` (Core Obstruction I is KILLED!),
3. `HasRightConiveauOneHodgeProjector (m := m) e` (Phase 28's coniveau-1 projector exists!),
4. `([Δ_X] - Π_{T_{tr}})_*` splits in `Left ⊔ Right` (Phase 29's `H^{2m, 0}`-free splitting!). -/
theorem phantomProjector_eq_zero_of_normalFunctionSingularityBridge {X : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hBridge : ∀ (α : primitiveMiddleHodgeSubspace (m := m) e)
      (hα : α ∈ primitivePhantomSubspace (m := m) e), α ≠ 0 →
      ∃ (P : LefschetzPencilData (m := m) toSpecX) (M : PencilMonodromyData hm P)
        (NF : AdmissibleNormalFunctionPackage hm P M) (s : P.Base) (hs : P.IsCritical s),
        NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 ∧
        (NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 → HasLowerDimSupportWitness toSpecX α.val)) :
    Subsingleton (primitivePhantomSubspace (m := m) e) ∧
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 ∧
    HasRightConiveauOneHodgeProjector (m := m) e ∧
    (∃ Γ ∈ leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
        rightLowerDimCorrSubmodule (d := 2 * m) toSpecX,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m)) Γ =
        correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
          (diagonalClass toSpecX - pureTranscendentalProjector hm e)) := by
  have hkill : ∀ (α : primitiveMiddleHodgeSubspace (m := m) e)
      (hα : α ∈ primitivePhantomSubspace (m := m) e), α = 0 := by
    intro α hα
    by_contra hne
    obtain ⟨P, M, NF, s, hs, hsing, hSup⟩ := hBridge α hα hne
    exact hne (phantom_eq_zero_of_normalFunction_singularity_bridge hm e P M NF hα s hs hsing hSup)
  have hsub : Subsingleton (primitivePhantomSubspace (m := m) e) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (show a = b by rw [hkill a ha, hkill b hb])⟩
  have hPh0 : correspondenceAction (d := 2 * m) (toSpecX := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) (primitivePhantomProjector (m := m) e) = 0 :=
    (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).2.mpr hsub
  have hProj : HasRightConiveauOneHodgeProjector (m := m) e :=
    (hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero hm e).1.mpr hPh0
  have hSplit := (transcendentalSubtractedDiagonal_split_iff_phantom_zero hm e).mpr hPh0
  exact ⟨hsub, hPh0, hProj, hSplit⟩

/-- **FOURFOLD & ALL-DIMENSIONAL SURFACE CONSEQUENCE (ZERO LEFSCHETZ `B` REQUIRED!)**:
If the normal-function singularity bridge holds on every irreducible smooth projective fourfold
(`m = 2`), then:
1. EVERY smooth projective fourfold satisfies the FULL official Clay Hodge Conjecture, AND
2. EVERY smooth projective variety of dimension `d ≥ 4` satisfies Clay Hodge for ALL surface
   classes (`p = d - 2`)! -/
theorem fourfold_and_surfaceClasses_of_normalFunctionSingularityBridge
    (hBridge4 : ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
      [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
      (α : primitiveMiddleHodgeSubspace (m := 2) e)
      (hα : α ∈ primitivePhantomSubspace (m := 2) e), α ≠ 0 →
      ∃ (P : LefschetzPencilData (m := 2) toSpecX) (M : PencilMonodromyData (by omega) P)
        (NF : AdmissibleNormalFunctionPackage (by omega) P M) (s : P.Base) (hs : P.IsCritical s),
        NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 ∧
        (NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 → HasLowerDimSupportWitness toSpecX α.val)) :
    (∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX],
      SatisfiesClayHodgeConjecture 4 toSpecX) ∧
    (∀ (X : Scheme.{u}) (d : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX],
      4 ≤ d → SatisfiesClayHodgeConjectureAt d toSpecX (d - 2)) :=
  fourfold_and_allDim_surfaceClasses_of_rightConiveauOneProjector fun Z toSpecZ _ _ _ e ↦
    (phantomProjector_eq_zero_of_normalFunctionSingularityBridge (m := 2) (by omega) e
      (hBridge4 Z toSpecZ e)).2.2.1

/-- **FULL CLAY MILLENNIUM BRIDGE FROM NORMAL-FUNCTION SINGULARITIES + LEFSCHETZ `B`**:
Combining the normal-function singularity bridge across all even dimensions `d = 2m ≥ 4` with
Grothendieck's Lefschetz Standard Conjecture `B` (`HardLefschetzReflectsAlgebraicity`) proves
the FULL official zero-free-field `ClayMillenniumHodgeConjecture.{u}`! -/
theorem clayMillennium_of_normalFunctionSingularityBridge_and_lefschetzB
    (hBridgeAll : ∀ (m : ℕ) (hm : 2 ≤ m) (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
      [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
      (α : primitiveMiddleHodgeSubspace (m := m) e)
      (hα : α ∈ primitivePhantomSubspace (m := m) e), α ≠ 0 →
      ∃ (P : LefschetzPencilData (m := m) toSpecX) (M : PencilMonodromyData hm P)
        (NF : AdmissibleNormalFunctionPackage hm P M) (s : P.Base) (hs : P.IsCritical s),
        NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 ∧
        (NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 → HasLowerDimSupportWitness toSpecX α.val))
    (hLefB : HardLefschetzReflectsAlgebraicity.{u}) :
    ClayMillenniumHodgeConjecture.{u} :=
  clayMillennium_of_evenDim_rightConiveauOneProjector_and_lefschetzB
    (fun m hm Z toSpecZ _ _ _ e ↦
      (phantomProjector_eq_zero_of_normalFunctionSingularityBridge hm e
        (hBridgeAll m hm Z toSpecZ e)).2.2.1)
    hLefB

end ContradictionBridge

-- === SECTION 4: Phase 31 Target (GGT / CDK-BFNP Split) and Defect-Free Fiber Blindness ===

section Phase31ExactTarget

/-- **PHASE 31 SUB-LEMMA A — ANALYTIC EXISTENCE OF A NONTRIVIAL SINGULARITY
(`HasNontrivialNormalFunctionSingularity`)**:
The exact Green–Griffiths–Thomas / BFNP existence target: every nonzero phantom class
`α ∈ Phantom_{2m}(X, e)` admits a sufficiently ample family / pencil `(P, M, NF)` and critical
fiber `s ∈ Σ` with nonzero local singularity `sing_s(ν_{h^* α}) ≠ 0` (equivalently, by
`localSingularity_ne_zero_iff_exists_invariantCycle_pairing`, pairing nontrivially against some
local invariant cycle `γ ∈ H^{2m - 1}(X_{t_s}, ℚ)^{T_s}`). -/
def HasNontrivialNormalFunctionSingularity {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) : Prop :=
  ∀ (α : primitiveMiddleHodgeSubspace (m := m) e)
    (hα : α ∈ primitivePhantomSubspace (m := m) e), α ≠ 0 →
    ∃ (P : LefschetzPencilData (m := m) toSpecX) (M : PencilMonodromyData hm P)
      (NF : AdmissibleNormalFunctionPackage hm P M) (s : P.Base) (hs : P.IsCritical s),
      NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0

/-- **PHASE 31 SUB-LEMMA B — ALGEBRAIC / HODGE-LOCUS SUPPORT OF A SINGULARITY
(`NormalFunctionSingularityProducesLowerDimSupport`)**:
The exact Cattani–Deligne–Kaplan / BFNP / Clemens–Schmid geometric realization target: whenever an
admissible normal function `ν_{h^* α}` has a nonzero local singularity `sing_s(ν_{h^* α}) ≠ 0` at
a critical point `s ∈ Σ`, its Hodge-locus / vanishing-cycle support produces a smooth projective
lower-dimensional family `f : Y^{d_Y} ⟶ X` (`m ≤ d_Y < 2m`) with `⟨f_* η, α⟩_X ≠ 0`. -/
def NormalFunctionSingularityProducesLowerDimSupport {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX) : Prop :=
  ∀ (P : LefschetzPencilData (m := m) toSpecX) (M : PencilMonodromyData hm P)
    (NF : AdmissibleNormalFunctionPackage hm P M) (s : P.Base) (hs : P.IsCritical s)
    (α : primitiveMiddleHodgeSubspace (m := m) e)
    (hα : α ∈ primitivePhantomSubspace (m := m) e),
    NF.phantomLocalSing e s hs ⟨α, hα⟩ ≠ 0 →
    HasLowerDimSupportWitness toSpecX α.val

/-- **EXACT PHASE 31 DECOMPOSITION (`phantomProjector_eq_zero_of_phase31_lemmas`)**:
Combining Phase 31 Sub-Lemma A (`HasNontrivialNormalFunctionSingularity`) and Sub-Lemma B
(`NormalFunctionSingularityProducesLowerDimSupport`) kills `Π_{Phantom}` completely! -/
theorem phantomProjector_eq_zero_of_phase31_lemmas {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (hExist : HasNontrivialNormalFunctionSingularity hm e)
    (hAlgSup : NormalFunctionSingularityProducesLowerDimSupport hm e) :
    correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
      (primitivePhantomProjector (m := m) e) = 0 :=
  (phantomProjector_eq_zero_of_normalFunctionSingularityBridge hm e fun α hα hne ↦ by
    obtain ⟨P, M, NF, s, hs, hsing⟩ := hExist α hα hne
    exact ⟨P, M, NF, s, hs, hsing, hAlgSup P M NF s hs α hα⟩).2.1

/-- **BLINDNESS OF DEFECT-FREE CRITICAL FIBERS (GENERIC 1-NODAL PENCIL BARRIER)
(`criticalResolution_blind_of_trivial_qFactorialDefect`)**:
Connecting directly to Phase 27D (`evenDim_primitive_blind_of_subsingleton_defect`): for ANY
Lefschetz pencil `P` and critical fiber resolution `r_s : X̃_s^{2m-1} ⟶ X̃` whose projected image
`f_s = r_s ≫ h : X̃_s^{2m-1} ⟶ X^{2m}` represents a multiple of the hyperplane class
`(f_s)_*(1) = k • H` AND has **trivial global `ℚ`-factoriality defect**
(`Subsingleton (GlobalQFactorialDefectAt m f_s ...)` — the generic 1-nodal hypersurface regime!),
BOTH `(f_s)^* γ = 0` AND `r_s^*(h^* γ) = 0` for **EVERY** primitive middle Hodge class `γ` on `X`!
This proves formally why generic 1-nodal Lefschetz pencils CANNOT detect primitive Hodge classes
via their critical fiber resolutions — Phase 31 MUST reach **defective (non-`ℚ`-factorial) strata**
of the higher-dimensional linear system `|𝒪_X(k)|` (`k ≫ 0`)! -/
theorem criticalResolution_blind_of_trivial_qFactorialDefect {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (P : LefschetzPencilData (m := m) toSpecX) (s : P.Base) (hs : P.IsCritical s) (k : ℚ)
    (hfund : smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs)
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (P.toSpecCritRes s hs)))) =
      k • e.hyperplaneClass)
    (hdef0 : Subsingleton (GlobalQFactorialDefectAt m (P.critResMap s hs ≫ P.blowupMap)
      (P.critResToBase_comm s hs)))
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses) :
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) (2 * m) γ = 0 ∧
    smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
        (P.critResMap s hs) (P.critResMap_comm s hs) (2 * m)
        (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
          (2 * m) γ) = 0 := by
  have hf0 := evenDim_primitive_blind_of_subsingleton_defect hm e
    (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) k hfund hdef0 hγ_prim hγ_hdg
  refine ⟨hf0, ?_⟩
  rw [← smoothProjective_pullback_comp (d₁ := 2 * m - 1) (d₂ := 2 * m) (d₃ := 2 * m)
    (P.critResMap s hs) (P.critResMap_comm s hs) P.blowupMap P.blowupMap_comm
    (P.critResToBase_comm s hs) (2 * m) γ]
  exact hf0

/-- **NONTRIVIAL DEFECT NECESSITY FOR CRITICAL-FIBER SINGULARITY DETECTION
(`criticalResolution_detection_forces_nontrivial_defect`)**:
On ANY smooth projective `2m`-fold `X` (`m ≥ 2`) with `b_2(X) = 1` and `H ≠ 0` (covering EVERY
smooth hypersurface `X_D ⊂ ℙ^{2m+1}`), if a critical fiber resolution `r_s : X̃_s^{2m-1} ⟶ X̃`
detects `h^* γ` (`r_s^*(h^* γ) ≠ 0`), then the singular fiber `X_s` **UNCONDITIONALLY HAS
NONTRIVIAL GLOBAL `ℚ`-FACTORIALITY DEFECT**
(`Nontrivial (GlobalQFactorialDefectAt m (r_s ≫ h))`)! -/
theorem criticalResolution_detection_forces_nontrivial_defect {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] (e : ProjectiveEmbedding toSpecX)
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2) = 1)
    (hHne : e.hyperplaneClass ≠ 0)
    (P : LefschetzPencilData (m := m) toSpecX) (s : P.Base) (hs : P.IsCritical s)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) e
      (le_rfl : 2 * m ≤ 2 * m))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m)
      (toSpecC := toSpecX) m).hodgeClasses)
    (hdet : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
      (P.critResMap s hs) (P.critResMap_comm s hs) (2 * m)
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) P.blowupMap P.blowupMap_comm
        (2 * m) γ) ≠ 0) :
    Nontrivial (GlobalQFactorialDefectAt m (P.critResMap s hs ≫ P.blowupMap)
      (P.critResToBase_comm s hs)) := by
  have hdet' : smoothProjective_pullback (d₁ := 2 * m - 1) (d₂ := 2 * m)
      (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) (2 * m) γ ≠ 0 := by
    rw [← smoothProjective_pullback_comp (d₁ := 2 * m - 1) (d₂ := 2 * m) (d₃ := 2 * m)
      (P.critResMap s hs) (P.critResMap_comm s hs) P.blowupMap P.blowupMap_comm
      (P.critResToBase_comm s hs) (2 * m) γ] at hdet
    exact hdet
  exact evenDim_primitive_detection_forces_nontrivial_defect hm e hb2 hHne
    (P.critResMap s hs ≫ P.blowupMap) (P.critResToBase_comm s hs) hγ_prim hγ_hdg hdet'

end Phase31ExactTarget

end HodgeConjecture.Research
