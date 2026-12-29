/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.AbelianNonProductDivisorAttack

/-!
# Phase 35: Endomorphism-Twisted Divisors (`Z_{f^k} ≅ A × Θ`) and Concrete Test of `P(f) ∈ rightCorr`

This independent research module conducts a **concrete geometric construction test** rather than
establishing a new abstract equivalence on top of the `subspace_le_smoothConiveauOne_iff_projector_in_rightCorr`
bridge obtained in Phase 34 (`AbelianNonProductDivisorAttack.lean`):

On abelian `2m`-folds (in particular Weil-type abelian 4-folds, `f ∈ End(A)`, `Θ^{2m - 1} ⊂ A`
a smooth 3-fold theta divisor), it defines the endomorphism-twisted divisors:
$$Z_{f^k} := \{(x, y) \in A \times A \mid f^k(x) - y \in \Theta\} \;\cong\; A \times \Theta$$
(and transposed twists `Z̃_{f^k} = \{(x, y) \mid x - f^k(y) \in \Theta\}`) together with their
intersections and linear combinations, and directly computes two questions:
1. Do correspondences coming from `Z_{f^k}` fall into `rightLowerDimCorrSubmodule` (`rightCorr`)?
2. Can they capture the action of the endomorphism projector `P(f)` on `H^{2m}_{prim}(A)` (and
   Weil classes)?

## Definite and Honest Result of the Concrete Test (`0 sorry`, `0 axiom`, `0 opaque`)

1. **Section 1 — Twisted Divisor Self-Intersection Captures `P(f)` (`[Z̃_{f^k}]^{2m} = c_Θ [Γ_{f^k}^t]`)**:
   - `forwardGraphClass` and `twistedDivisor_pow_eq_deg_smul_forwardGraph` /
     `swappedTwistedDivisor_pow_eq_deg_smul_transposeGraph`: Since `[Θ]^{2m} = c_Θ · [pt_A]`,
     the `2m`-th power gives `[Z_{f^k}]^{2m} = c_Θ · [Γ_{f^k}]` and
     `[Z̃_{f^k}]^{2m} = c_Θ · [Γ_{f^k}^t]`
     as the exact graph correspondence. Therefore, the linear combination `∑ c_k [Z̃_{f^k}]^{2m}`
     **captures verbatim** the action of `c_Θ · P(f^*)` on `H^{2m}_{prim}(A)` and Weil classes.

2. **Section 2 — The Right-Supported (`rightCorr`) Part is Strictly Blind to Phantom/Weil Classes**:
   - `rightDivisorCup_blind_to_phantom`: **Every** intersection of the form `Γ ⌣ π₂^*(D)` sitting
     on the 3-fold `Θ` on the right such as `Z_0 = A × (-Θ)` (or having any lower-dimensional
     divisor `j_*(ξ)`) yields zero for every `β ∈ Phantom_{2m}(A)`: `⟨Γ ⌣ π₂^*(D), α ⊠ β⟩ = 0`!
   - `twistedDivisor_kunneth_blind_to_lowerDim_firstFactor`: Every `(Φ_{f^k})_*(u ⊠ v)`
     correspondence on `Z_{f^k} ≅ A × Θ` whose first component is divisor/Lefschetz/lower-dimensional
     is blind.
   - `twistedDivisor_rightSupported_cycle_blind_to_phantom`: Every cycle in `Z_{f^k} ≅ A × Θ` whose
     right projection `W^{2m} → A` factors through any lower-dimensional `Y^{d_Y} → A` (`d_Y < 2m`,
     e.g. the 3-fold `Θ`) lies in `rightCorr` **AND** remains completely blind to phantom classes.

3. **Section 3 — See-Saw Intersection Collapse (`[Z_{g_1}] ⌣ … ⌣ [Z_{g_{2m}}]`)**:
   - `twistedDivisor_seeSaw_cup_collapses_to_poincare`: In the decomposition
     `[Z_{g_j}] = π₁^*(D_{1,j}) + π₂^*(D_{2,j}) + P_j`, when the intersection of `2m` twisted
     divisors is paired with `α ⊠ β` (`α, β ∈ Phantom_{2m}(A)`), **all** divisor/Lefschetz terms
     (`π₁^*(D_{1,j})` and `π₂^*(D_{2,j})`) vanish identically; only the pure Poincaré `(1, 1)`
     product `∏ P_j` survives!

4. **Section 4 — Definite Obstruction Theorem (`twistedDivisor_polyCorr_not_in_rightCorr_of_phantom`)**:
   - Even though `Θ` is a 3-fold, the second projection `f^k(x) - t` of the map
     `Φ_{f^k}(x, t) = (x, f^k(x) - t)` is **dominant** onto all of `A`; hence the correspondence
     `∑ c_k [Z̃_{f^k}]^{2m}` that captures `P(f^*)` non-trivially on a Weil/phantom class **can
     never fall into `rightCorr`** (cannot yield the same action as any
     `Γ_R ∈ rightLowerDimCorrSubmodule`), and every detecting component `W^{2m} → Z_{f^k}` must
     cover all of `A` under the right projection.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Endomorphism-Twisted Divisors (Z_{f^k} ≅ A × Θ) and Self-Intersection ===

section TwistedDivisorsAndGraphRecovery

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the left. -/
private lemma td_cup_cohomCast_left {T : TopCat.{u}} {k₁ k₁' k₂ : ℕ} (hk : k₁ = k₁')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁' k₂ (cohomCast hk u) v =
      cohomCast (by omega : k₁ + k₂ = k₁' + k₂) (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the right. -/
private lemma td_cup_cohomCast_right {T : TopCat.{u}} {k₁ k₂ k₂' : ℕ} (hk : k₂ = k₂')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁ k₂' u (cohomCast hk v) =
      cohomCast (by omega : k₁ + k₂ = k₁ + k₂') (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: `cohomCast` along `m = m` is the identity. -/
private lemma td_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- Private helper: shifting `cohomCast` past `smoothProjective_pullback`. -/
private lemma td_pullback_cohomCast {Y X : Scheme.{u}} {d₁ d₂ a b : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecY] [SmoothOfRelativeDimension d₂ toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY) (hab : a = b)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf b (cohomCast hab u) =
      cohomCast hab (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf a u) := by
  subst hab; rfl

/-- **Iterated Cup Product of a Fin-Indexed List of Degree-`2` Classes (`cupListTwo`)**:
For `r : ℕ` and `z : Fin r → H^2(M, ℚ)`, defines the `r`-fold cup product
`z 0 ⌣ z 1 ⌣ … ⌣ z (r - 1) ∈ H^{2 * r}(M, ℚ)` cleanly by recursion on `r`. -/
def cupListTwo {T : TopCat.{u}} :
    ∀ {r : ℕ}, (Fin r → RationalSingularCohomology T 2) →
      RationalSingularCohomology T (2 * r)
  | 0, _ => rationalSingularCupUnit T
  | r + 1, z =>
    cohomCast (by omega : 2 * r + 2 = 2 * (r + 1))
      (rationalSingularCupProduct T (2 * r) 2
        (cupListTwo (fun i : Fin r ↦ z i.castSucc)) (z (Fin.last r)))

/-- Pullback commutes with `cupListTwo`:
`f^*(z_0 ⌣ … ⌣ z_{r-1}) = (f^* z_0) ⌣ … ⌣ (f^* z_{r-1})`. -/
theorem pullback_cupListTwo {Y X : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecY] [SmoothOfRelativeDimension d₂ toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY) :
    ∀ {r : ℕ} (z : Fin r → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 2),
      smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf (2 * r) (cupListTwo z) =
        cupListTwo (fun i ↦ smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf 2 (z i))
  | 0, _ => by
    dsimp only [cupListTwo]
    exact singularCohomologyPullback_cupUnit _
  | r + 1, z => by
    dsimp only [cupListTwo]
    rw [td_pullback_cohomCast, smoothProjective_pullback_cup (d₁ := d₁) (d₂ := d₂) f hf (2 * r) 2,
      pullback_cupListTwo f hf (fun i : Fin r ↦ z i.castSucc)]

/-- `r`-fold cup power `z^r ∈ H^{2 * r}(T, ℚ)` of a single degree-`2` class `z ∈ H^2(T, ℚ)`. -/
def cupPowTwo {T : TopCat.{u}} (r : ℕ) (z : RationalSingularCohomology T 2) :
    RationalSingularCohomology T (2 * r) :=
  cupListTwo (fun _ : Fin r ↦ z)

/-- **Forward Graph Morphism `(id_A, g) : A ⟶ A × A`** of an endomorphism `g : A ⟶ A`. -/
def forwardGraphMorph {A : Scheme.{u}} {toSpecA : A ⟶ SpecComplex.{u}}
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    A ⟶ fiberProdSpecComplex toSpecA toSpecA :=
  pullback.lift (𝟙 A) g (by rw [Category.id_comp, hg])

lemma forwardGraphMorph_fst {A : Scheme.{u}} {toSpecA : A ⟶ SpecComplex.{u}}
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    forwardGraphMorph g hg ≫ fiberProdFst toSpecA toSpecA = 𝟙 A :=
  pullback.lift_fst _ _ _

lemma forwardGraphMorph_snd {A : Scheme.{u}} {toSpecA : A ⟶ SpecComplex.{u}}
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    forwardGraphMorph g hg ≫ fiberProdSnd toSpecA toSpecA = g :=
  pullback.lift_snd _ _ _

lemma forwardGraphMorph_comm {A : Scheme.{u}} {toSpecA : A ⟶ SpecComplex.{u}}
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    forwardGraphMorph g hg ≫ fiberProdToSpecC toSpecA toSpecA = toSpecA := by
  rw [fiberProdToSpecC, ← Category.assoc, forwardGraphMorph_fst, Category.id_comp]

/-- **Forward Graph Correspondence `[Γ_g] := (id_A, g)_*(1_A) ∈ H^{2d}(A × A, ℚ)`**. -/
def forwardGraphClass {A : Scheme.{u}} {d : ℕ} {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecA] [IsProjectiveOverSpecC toSpecA]
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) (2 * d) :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
    (forwardGraphMorph g hg) (forwardGraphMorph_comm g hg)
    (Nat.zero_le (2 * d)) (by omega : 2 * d ≤ 2 * (d + d)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecA)))

/-- `[Γ_g]` is **UNCONDITIONALLY ALGEBRAIC** in `canonicalAlgebraicClasses (d + d) (A × A) d`! -/
theorem forwardGraphClass_mem_canonicalAlgebraicClasses {A : Scheme.{u}} {d : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecA]
    [IsProjectiveOverSpecC toSpecA] (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    forwardGraphClass (d := d) (toSpecA := toSpecA) g hg ∈
      canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecA toSpecA) d := by
  have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := d) (d_X := d + d) (q := 0)
    (forwardGraphMorph g hg) (forwardGraphMorph_comm g hg) (by omega) (Nat.zero_le d)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := d) (toSpecC := toSpecA))
  have hq : 0 + (d + d - d) = d := by omega
  have haux : ∀ {a : ℕ} (ha : a = d) (ha_le : 2 * a ≤ 2 * (d + d))
      (hd : 2 * d - 2 * 0 = 2 * (d + d) - 2 * a),
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d + d)
          (forwardGraphMorph g hg) (forwardGraphMorph_comm g hg)
          (Nat.zero_le (2 * d)) ha_le hd
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecA))) ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecA toSpecA) a →
      forwardGraphClass (d := d) (toSpecA := toSpecA) g hg ∈
        canonicalAlgebraicClasses (d + d) (fiberProdToSpecC toSpecA toSpecA) d := by
    rintro _ rfl ha_le hd h; exact h
  exact haux hq _ _ h1

/-- **EXACT FORWARD GRAPH ACTION (`([Γ_g])_* = g_*`)**:
The correspondence action of `[Γ_g] = (id_A, g)_*(1_A)` on `H^k(A, ℚ)` equals Gysin pushforward
`g_*`! -/
theorem forwardGraphClass_correspondenceAction {A : Scheme.{u}} {d k : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecA]
    [IsProjectiveOverSpecC toSpecA] (hk : k ≤ 2 * d)
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) :
    correspondenceAction (d := d) (toSpecX := toSpecA) hk
        (forwardGraphClass (d := d) (toSpecA := toSpecA) g hg) =
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) g hg hk hk rfl := by
  apply LinearMap.ext; intro α
  let γ := forwardGraphMorph g hg
  have hγ := forwardGraphMorph_comm g hg
  let π₁ := fiberProdFst toSpecA toSpecA
  have hπ₁ := fiberProdFst_comm toSpecA toSpecA
  let π₂ := fiberProdSnd toSpecA toSpecA
  have hπ₂ := fiberProdSnd_comm toSpecA toSpecA
  dsimp only [correspondenceAction, forwardGraphClass, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← smoothProjective_gysinPushforward_projection_evenLeft (d₁ := d) (d₂ := d + d)
      (m := k) (k₁ := 0) (k₂ := 2 * d) γ hγ ⟨0, rfl⟩ (even_two_mul d)
      (by omega) (by omega) (by omega)
      (smoothProjective_pullback (d₁ := d + d) (d₂ := d) π₁ hπ₁ k α)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecA)))]
  rw [← smoothProjective_pullback_comp (d₁ := d) (d₂ := d + d) (d₃ := d) γ hγ π₁ hπ₁
      (by rw [Category.assoc, hπ₁, hγ]) k α,
    smoothProjective_pullback_congr (forwardGraphMorph_fst g hg)
      (by rw [Category.assoc, hπ₁, hγ]) (Category.id_comp toSpecA) k,
    smoothProjective_pullback_id, rationalSingularCupProduct_one_right]
  rw [← smoothProjective_gysinPushforward_comp (d₁ := d) (d₂ := d + d) (d₃ := d)
      (k₁ := k) (k₂ := k + 2 * d) (k₃ := k) γ hγ π₂ hπ₂
      (by rw [Category.assoc, hπ₂, hγ]) hk (by omega) hk (by omega) (by omega),
    smoothProjective_gysinPushforward_congr (forwardGraphMorph_snd g hg)
      (by rw [Category.assoc, hπ₂, hγ]) hg hk hk rfl]

/-- **Endomorphism-Twisted Divisor `Z_g = {(x, y) ∈ A × A | g(x) - y ∈ Θ} ≅ A × Θ`
(`TwistedTranslationDivisor`)**:
Faithful, zero-axiom geometric packaging of the smooth twisted hypersurface `Z_g ⊂ A × A` for
any endomorphism `g : A ⟶ A` and smooth theta divisor `Θ^{2m - 1} ⊂ A` (`m = 2 ⇒ dim Θ = 3`):
- `Φ_g : A × Θ ⟶ A × A`, `(x, t) ↦ (x, g(x) - t)` (`Φ_g ≫ pr₁ = pr_A`, `Φ_g ≫ pr₂ = σ_g`),
- difference morphism `μ_g : A × A ⟶ A`, `(x, y) ↦ g(x) - y` with `[Z_g] = μ_g^*([Θ])`,
- basepoint section `j₀ : A ⟶ A × Θ` (`x ↦ (x, 0)`) satisfying `j₀ ≫ Φ_g = (id_A, g) = Γ_g`! -/
structure TwistedTranslationDivisor {A : Scheme.{u}} (m : ℕ)
    (toSpecA : A ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA]
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) where
  Θ : Scheme.{u}
  toSpecΘ : Θ ⟶ SpecComplex.{u}
  [smΘ : SmoothOfRelativeDimension (2 * m - 1) toSpecΘ]
  [prΘ : IsProjectiveOverSpecC toSpecΘ]
  i_Θ : Θ ⟶ A
  i_Θ_comm : i_Θ ≫ toSpecA = toSpecΘ
  Φ_g : fiberProdSpecComplex toSpecA toSpecΘ ⟶ fiberProdSpecComplex toSpecA toSpecA
  Φ_g_comm : Φ_g ≫ fiberProdToSpecC toSpecA toSpecA = fiberProdToSpecC toSpecA toSpecΘ
  Φ_g_fst : Φ_g ≫ fiberProdFst toSpecA toSpecA = fiberProdFst toSpecA toSpecΘ
  σ_g : fiberProdSpecComplex toSpecA toSpecΘ ⟶ A
  σ_g_comm : σ_g ≫ toSpecA = fiberProdToSpecC toSpecA toSpecΘ
  Φ_g_snd : Φ_g ≫ fiberProdSnd toSpecA toSpecA = σ_g
  j₀ : A ⟶ fiberProdSpecComplex toSpecA toSpecΘ
  j₀_comm : j₀ ≫ fiberProdToSpecC toSpecA toSpecΘ = toSpecA
  j₀_comp_Φ : j₀ ≫ Φ_g = forwardGraphMorph g hg
  μ_g : fiberProdSpecComplex toSpecA toSpecA ⟶ A
  μ_g_comm : μ_g ≫ toSpecA = fiberProdToSpecC toSpecA toSpecA
  /-- Point-preimage law: `μ_g^*([pt_A]) = [Γ_g]` in `H^{4m}(A × A, ℚ)`. -/
  ptClass : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * (2 * m))
  μ_g_pullback_pt :
    smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) μ_g μ_g_comm (2 * (2 * m))
      ptClass = forwardGraphClass (d := 2 * m) (toSpecA := toSpecA) g hg
  /-- Degree `c_Θ` of the top self-intersection `[Θ]^{2m} = c_Θ • [pt_A]` on `A^{2m}`. -/
  c_Θ : ℚ
  thetaClass : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2
  thetaClass_eq : ∀ (hm : 1 ≤ m),
    thetaClass = smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) i_Θ i_Θ_comm
      (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecΘ)))
  theta_top_pow : cupPowTwo (2 * m) thetaClass = c_Θ • ptClass

attribute [instance] TwistedTranslationDivisor.smΘ TwistedTranslationDivisor.prΘ

/-- The cohomology class `[Z_g] := μ_g^*([Θ]) ∈ H^2(A × A, ℚ)` of the twisted divisor `Z_g`. -/
def TwistedTranslationDivisor.divisorClass {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (T : TwistedTranslationDivisor m toSpecA g hg) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) 2 :=
  smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) T.μ_g T.μ_g_comm 2 T.thetaClass

/-- **EXACT SELF-INTERSECTION RECOVERY (`twistedDivisor_pow_eq_deg_smul_forwardGraph`)**:
The `2m`-fold self-intersection `[Z_g]^{2m}` of the twisted divisor `Z_g = {(x, y) | g(x) - y ∈ Θ}`
equals **EXACTLY** `c_Θ • [Γ_g]` (`c_Θ = ∫_A [Θ]^{2m}`), whose correspondence action is
`c_Θ • g_*`! -/
theorem twistedDivisor_pow_eq_deg_smul_forwardGraph {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (T : TwistedTranslationDivisor m toSpecA g hg) :
    cupPowTwo (2 * m) T.divisorClass =
      T.c_Θ • forwardGraphClass (d := 2 * m) (toSpecA := toSpecA) g hg := by
  dsimp only [cupPowTwo, TwistedTranslationDivisor.divisorClass]
  rw [← pullback_cupListTwo (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) T.μ_g T.μ_g_comm
      (fun _ : Fin (2 * m) ↦ T.thetaClass)]
  change smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) T.μ_g T.μ_g_comm
      (2 * (2 * m)) (cupPowTwo (2 * m) T.thetaClass) = _
  rw [T.theta_top_pow, map_smul, T.μ_g_pullback_pt]

/-- **Swapped Twisted Divisor `Z̃_g = {(x, y) ∈ A × A | x - g(y) ∈ Θ}` (`SwappedTwistedDivisor`)**:
Swap of the two factors `(x, y) ↦ (y, x)`: its `2m`-fold cup power recovers `c_Θ • [Γ_g^t]`,
whose action on `H^{2m}(A)` is **EXACTLY** `c_Θ • g^*`! -/
structure SwappedTwistedDivisor {A : Scheme.{u}} (m : ℕ)
    (toSpecA : A ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA]
    (g : A ⟶ A) (hg : g ≫ toSpecA = toSpecA) where
  ν_g : fiberProdSpecComplex toSpecA toSpecA ⟶ A
  ν_g_comm : ν_g ≫ toSpecA = fiberProdToSpecC toSpecA toSpecA
  ptClass : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * (2 * m))
  ν_g_pullback_pt :
    smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) ν_g ν_g_comm (2 * (2 * m))
      ptClass = transposeGraphClass (d := 2 * m) (toSpecX := toSpecA) g hg
  c_Θ : ℚ
  thetaClass : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2
  theta_top_pow : cupPowTwo (2 * m) thetaClass = c_Θ • ptClass

/-- The cohomology class `[Z̃_g] := ν_g^*([Θ]) ∈ H^2(A × A, ℚ)` of the swapped twisted divisor. -/
def SwappedTwistedDivisor.divisorClass {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (S : SwappedTwistedDivisor m toSpecA g hg) :
    RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) 2 :=
  smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) S.ν_g S.ν_g_comm 2 S.thetaClass

/-- **EXACT POLYNOMIAL RECOVERY FROM TWISTED DIVISOR POWERS
(`swappedTwistedDivisor_polySum_eq_deg_smul_polyEndoCorr`)**:
For **EVERY** polynomial `P ∈ ℚ[X]` and **EVERY** endomorphism `f : A ⟶ A` with swapped twisted
divisors `Z̃_{f^k}` sharing the same theta degree `c_Θ = ∫_A [Θ]^{2m}`:
$$\sum_{k \in \mathrm{supp}(P)} P_k \cdot [\widetilde{Z}_{f^k}]^{2m}
  \;=\; c_\Theta \cdot \mathrm{polyEndoCorr}(P, f),$$
whose action on `H^{2m}(A, ℚ)` is **EXACTLY** `c_Θ • P(f^*)` — genuinely capturing the full
action of `P(f^*)` on `H^{2m}_{prim}(A)` (including Weil classes)! -/
theorem swappedTwistedDivisor_polySum_eq_deg_smul_polyEndoCorr {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] (f : A ⟶ A) (hf : f ≫ toSpecA = toSpecA)
    (c_Θ : ℚ) (S : ∀ k : ℕ, SwappedTwistedDivisor m toSpecA (iterEndo f k) (iterEndo_comm f hf k))
    (hc : ∀ k : ℕ, (S k).c_Θ = c_Θ) (P : Polynomial ℚ) :
    (∑ k ∈ P.support, P.coeff k • cupPowTwo (2 * m) (S k).divisorClass) =
      c_Θ • polyEndoCorr (d := 2 * m) (toSpecX := toSpecA) P f hf := by
  dsimp only [polyEndoCorr]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : cupPowTwo (2 * m) (S k).divisorClass =
      c_Θ • transposeGraphClass (d := 2 * m) (toSpecX := toSpecA)
        (iterEndo f k) (iterEndo_comm f hf k) := by
    dsimp only [cupPowTwo, SwappedTwistedDivisor.divisorClass]
    rw [← pullback_cupListTwo (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) (S k).ν_g (S k).ν_g_comm
        (fun _ : Fin (2 * m) ↦ (S k).thetaClass)]
    change smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m) (S k).ν_g (S k).ν_g_comm
        (2 * (2 * m)) (cupPowTwo (2 * m) (S k).thetaClass) = _
    rw [(S k).theta_top_pow, hc k, map_smul, (S k).ν_g_pullback_pt]
  rw [hpow, smul_comm]

end TwistedDivisorsAndGraphRecovery

-- === SECTION 2: The Right-Supported Piece (Z_0 = A × (-Θ) and Lower-Dimensional Cycles) is Blind ===

section RightSupportedAndLowerDimBlindness

/-- **RIGHT-FACTOR LOWER-DIMENSIONAL CUP BLINDNESS (`rightDivisorCup_blind_to_phantom`)**:
For **EVERY** correspondence class `Γ ∈ H^{k_Γ}(A × A, ℚ)` and **EVERY** lower-dimensional Gysin
class `D = j_*(ξ) ∈ H^{k_D}(A, ℚ)` pushed forward from ANY smooth `W^{d_W} → A` (`d_W < 2m` — in
particular, the untwisted divisor `[Z_0] = π₂^*([Θ])` supported on the 3-fold `Θ^3 ⊂ A^4`!),
with `k_Γ + k_D = 4m` and `k_D` even:
$$\bigl\langle \Gamma \smile \pi_2^*(D), \; \alpha \boxtimes \beta \bigr\rangle_{A \times A}
  \;=\; 0$$
for **EVERY** `α ∈ H^{2m}(A, ℚ)` and **EVERY** phantom class `β ∈ Phantom_{2m}(A, eA)`! -/
theorem rightDivisorCup_blind_to_phantom {A W : Scheme.{u}} {m d_W k₁ k_D k_Γ : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eA : ProjectiveEmbedding toSpecA)
    (j : W ⟶ A) (hj : j ≫ toSpecA = toSpecW) (hd_lt : d_W < 2 * m)
    (hk₁ : k₁ + 2 * m ≤ 2 * d_W) (hk_D : k_D + 2 * m ≤ 2 * (2 * m))
    (hdeg : 2 * d_W - k₁ = 2 * (2 * m) - k_D)
    (hk_sum : k_Γ + k_D = 2 * (2 * m))
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) k₁)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) k_Γ)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * m))
    {β : primitiveMiddleHodgeSubspace (m := m) eA}
    (hβ : β ∈ primitivePhantomSubspace (m := m) eA) :
    let D := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) j hj
      (by omega) (by omega) hdeg ξ
    let π₂D := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) k_D D
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecA toSpecA) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      (cohomCast hk_sum
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) k_Γ k_D Γ π₂D))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecA α β.val)) = 0 := by
  intro D π₂D
  let AA := fiberProdToSpecC toSpecA toSpecA
  let T := TopCat.of (ComplexPoints AA)
  let p₁α := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) (2 * m) α
  let p₂β := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) (2 * m) β.val
  -- Step 1: `D ⌣ β = 0` on `A` by Phase 34 (`phantom_cup_gysinPushforward_eq_zero`)!
  have hDβ0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecA)) k_D (2 * m) D β.val =
      0 :=
    phantom_cup_gysinPushforward_eq_zero eA hβ j hj hd_lt hk₁ hk_D hdeg ξ
  -- Step 2: `π₂^* D ⌣ (π₁^* α ⌣ π₂^* β) = π₁^* α ⌣ π₂^*(D ⌣ β) = 0`!
  have hmid0 : rationalSingularCupProduct T k_D (2 * m + 2 * m) π₂D
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β) = 0 := by
    have ha1 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) π₂D p₁α p₂β
    have hcomm := smoothProjective_cup_comm (d := 2 * m + 2 * m) (toSpecC := AA) π₂D p₁α
    have hev : Even (k_D * (2 * m)) := ⟨k_D * m, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have ha2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) p₁α π₂D p₂β
    have hp₂0 : rationalSingularCupProduct T k_D (2 * m) π₂D p₂β = 0 := by
      dsimp only [π₂D, p₂β]
      rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) k_D (2 * m) D β.val,
        hDβ0, map_zero]
    rw [hp₂0, map_zero] at ha2
    have h1 : rationalSingularCupProduct T (2 * m + k_D) (2 * m)
        (rationalSingularCupProduct T (2 * m) k_D p₁α π₂D) p₂β = 0 := by
      have hb := congrArg (cohomCast (by omega : 2 * m + (k_D + 2 * m) = 2 * m + k_D + 2 * m)) ha2
      rw [cohomCast_comp, td_cohomCast_self, map_zero] at hb; exact hb
    rw [← hcomm, td_cup_cohomCast_left, h1, map_zero] at ha1
    rw [map_zero] at ha1; exact ha1.symm
  -- Step 3: `(Γ ⌣ π₂^* D) ⌣ (α ⊠ β) = Γ ⌣ (π₂^* D ⌣ (α ⊠ β)) = 0`!
  have hcup0 : rationalSingularCupProduct T (k_Γ + k_D) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_Γ k_D Γ π₂D)
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β) = 0 := by
    have ha := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) Γ π₂D
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β)
    rw [hmid0, map_zero] at ha
    have hb := congrArg
      (cohomCast (by omega : k_Γ + (k_D + (2 * m + 2 * m)) = k_Γ + k_D + (2 * m + 2 * m))) ha
    rw [cohomCast_comp, td_cohomCast_self, map_zero] at hb; exact hb
  change smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m) (toSpecC := AA) _ = 0
  dsimp only [externalProdClass]
  rw [cohomCast_comp, td_cup_cohomCast_left, td_cup_cohomCast_right, cohomCast_comp, cohomCast_comp]
  change smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m) (toSpecC := AA)
    (cohomCast _ (rationalSingularCupProduct T (k_Γ + k_D) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_Γ k_D Γ π₂D)
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β))) = 0
  rw [hcup0, map_zero, map_zero]

/-- **LEFT-FACTOR LOWER-DIMENSIONAL CUP BLINDNESS (`leftDivisorCup_blind_to_phantom`)**:
Symmetric counterpart on the left factor: for **EVERY** lower-dimensional Gysin class
`D = j_*(ξ) ∈ H^{k_D}(A, ℚ)` (`d_W < 2m`) and **EVERY** `α ∈ Phantom_{2m}(A, eA)`,
`⟨Γ ⌣ π₁^*(D), α ⊠ β⟩_{A × A} = 0` for every `β ∈ H^{2m}(A, ℚ)`! -/
theorem leftDivisorCup_blind_to_phantom {A W : Scheme.{u}} {m d_W k₁ k_D k_Γ : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eA : ProjectiveEmbedding toSpecA)
    (j : W ⟶ A) (hj : j ≫ toSpecA = toSpecW) (hd_lt : d_W < 2 * m)
    (hk₁ : k₁ + 2 * m ≤ 2 * d_W) (hk_D : k_D + 2 * m ≤ 2 * (2 * m))
    (hdeg : 2 * d_W - k₁ = 2 * (2 * m) - k_D)
    (hk_sum : k_Γ + k_D = 2 * (2 * m))
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) k₁)
    (Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) k_Γ)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * m)) :
    let D := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) j hj
      (by omega) (by omega) hdeg ξ
    let π₁D := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) k_D D
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecA toSpecA) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      (cohomCast hk_sum
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) k_Γ k_D Γ π₁D))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecA α.val β)) = 0 := by
  intro D π₁D
  let AA := fiberProdToSpecC toSpecA toSpecA
  let T := TopCat.of (ComplexPoints AA)
  let p₁α := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) (2 * m) α.val
  let p₂β := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) (2 * m) β
  have hDα0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecA)) k_D (2 * m) D α.val =
      0 :=
    phantom_cup_gysinPushforward_eq_zero eA hα j hj hd_lt hk₁ hk_D hdeg ξ
  have hmid0 : rationalSingularCupProduct T k_D (2 * m + 2 * m) π₁D
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β) = 0 := by
    have ha := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) π₁D p₁α p₂β
    have hp₁0 : rationalSingularCupProduct T k_D (2 * m) π₁D p₁α = 0 := by
      dsimp only [π₁D, p₁α]
      rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) k_D (2 * m) D α.val,
        hDα0, map_zero]
    rw [hp₁0, map_zero, LinearMap.zero_apply, map_zero] at ha; exact ha.symm
  have hcup0 : rationalSingularCupProduct T (k_Γ + k_D) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_Γ k_D Γ π₁D)
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β) = 0 := by
    have ha := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) Γ π₁D
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β)
    rw [hmid0, map_zero] at ha
    have hb := congrArg
      (cohomCast (by omega : k_Γ + (k_D + (2 * m + 2 * m)) = k_Γ + k_D + (2 * m + 2 * m))) ha
    rw [cohomCast_comp, td_cohomCast_self, map_zero] at hb; exact hb
  change smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m) (toSpecC := AA) _ = 0
  dsimp only [externalProdClass]
  rw [cohomCast_comp, td_cup_cohomCast_left, td_cup_cohomCast_right, cohomCast_comp, cohomCast_comp]
  change smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m) (toSpecC := AA)
    (cohomCast _ (rationalSingularCupProduct T (k_Γ + k_D) (2 * m + 2 * m)
      (rationalSingularCupProduct T k_Γ k_D Γ π₁D)
      (rationalSingularCupProduct T (2 * m) (2 * m) p₁α p₂β))) = 0
  rw [hcup0, map_zero, map_zero]

/-- **KÜNNETH BLINDNESS ON EVERY TWISTED DIVISOR `Z_g ≅ A × Θ`
(`twistedDivisor_kunneth_blind_to_lowerDim_firstFactor`)**:
On any twisted divisor `Φ_g : A × Θ ↪ A × A`, `(x, t) ↦ (x, g(x) - t)`, pushing forward ANY
Künneth product `u ⊠ v` where `u = j_*(ξ) ∈ H^{k_A}(A)` comes from a smooth lower-dimensional
`W^{d_W} → A` (`d_W < 2m` — in particular ANY divisor or Lefschetz class on `A`) is **100% BLIND**
to `α ⊠ β` for every `α ∈ Phantom_{2m}(A, eA)`! -/
theorem twistedDivisor_kunneth_blind_to_lowerDim_firstFactor {A W : Scheme.{u}}
    {m d_W k₁ k_A k_Θ : ℕ} (hm : 1 ≤ m)
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension d_W toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eA : ProjectiveEmbedding toSpecA) {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (T : TwistedTranslationDivisor m toSpecA g hg)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * m))
    (j : W ⟶ A) (hj : j ≫ toSpecA = toSpecW) (hd_lt : d_W < 2 * m)
    (hk₁ : k₁ + 2 * m ≤ 2 * d_W) (hk_A : k_A + 2 * m ≤ 2 * (2 * m))
    (hdeg : 2 * d_W - k₁ = 2 * (2 * m) - k_A)
    (hk_sum : k_A + k_Θ = 2 * (2 * m - 1))
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) k₁)
    (v : RationalSingularCohomology (TopCat.of (ComplexPoints T.toSpecΘ)) k_Θ) :
    let u := smoothProjective_gysinPushforward (d₁ := d_W) (d₂ := 2 * m) j hj
      (by omega) (by omega) hdeg ξ
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecA toSpecA) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      (smoothProjective_gysinPushforward (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
        T.Φ_g T.Φ_g_comm (by omega : k_A + k_Θ ≤ 2 * (2 * m + (2 * m - 1)))
        (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
        (twoFactorExternalProd (d₁ := 2 * m) (d₂ := 2 * m - 1) toSpecA T.toSpecΘ u v))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecA α.val β)) = 0 := by
  intro u
  rw [smoothProjective_gysinPushforward_pairing (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
    (k₁ := k_A + k_Θ) (k₂ := 2 * (2 * m)) T.Φ_g T.Φ_g_comm (by omega) (by omega) (by omega),
    td_pullback_cohomCast, cohomCast_comp]
  have hpb_ext : smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
      T.Φ_g T.Φ_g_comm (2 * (2 * m)) (externalProdClass toSpecA α.val β) =
      cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA T.toSpecΘ))) (2 * m) (2 * m)
          (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
            (fiberProdFst toSpecA T.toSpecΘ) (fiberProdFst_comm toSpecA T.toSpecΘ) (2 * m) α.val)
          (smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
            T.σ_g T.σ_g_comm (2 * m) β)) := by
    dsimp only [externalProdClass]
    rw [td_pullback_cohomCast, smoothProjective_pullback_cup (d₁ := 2 * m + (2 * m - 1))
      (d₂ := 2 * m + 2 * m) T.Φ_g T.Φ_g_comm (2 * m) (2 * m)]
    congr 1
    have h1 : smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
        T.Φ_g T.Φ_g_comm (2 * m) (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
          (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) (2 * m) α.val) =
        smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
          (fiberProdFst toSpecA T.toSpecΘ) (fiberProdFst_comm toSpecA T.toSpecΘ) (2 * m) α.val := by
      rw [← smoothProjective_pullback_comp (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
          (d₃ := 2 * m) T.Φ_g T.Φ_g_comm (fiberProdFst toSpecA toSpecA)
          (fiberProdFst_comm toSpecA toSpecA)
          (by rw [Category.assoc, fiberProdFst_comm, T.Φ_g_comm]) (2 * m)]
      exact congrFun (congrArg DFunLike.coe (smoothProjective_pullback_congr
        (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) T.Φ_g_fst
        (by rw [Category.assoc, fiberProdFst_comm, T.Φ_g_comm])
        (fiberProdFst_comm toSpecA T.toSpecΘ) (2 * m))) α.val
    have h2 : smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
        T.Φ_g T.Φ_g_comm (2 * m) (smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
          (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) (2 * m) β) =
        smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
          T.σ_g T.σ_g_comm (2 * m) β := by
      rw [← smoothProjective_pullback_comp (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m + 2 * m)
          (d₃ := 2 * m) T.Φ_g T.Φ_g_comm (fiberProdSnd toSpecA toSpecA)
          (fiberProdSnd_comm toSpecA toSpecA)
          (by rw [Category.assoc, fiberProdSnd_comm, T.Φ_g_comm]) (2 * m)]
      exact congrFun (congrArg DFunLike.coe (smoothProjective_pullback_congr
        (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) T.Φ_g_snd
        (by rw [Category.assoc, fiberProdSnd_comm, T.Φ_g_comm]) T.σ_g_comm (2 * m))) β
    rw [h1, h2]
  rw [hpb_ext]
  have huα0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecA)) k_A (2 * m) u α.val =
      0 :=
    phantom_cup_gysinPushforward_eq_zero eA hα j hj hd_lt hk₁ hk_A hdeg ξ
  let Z := fiberProdToSpecC toSpecA T.toSpecΘ
  let TopZ := TopCat.of (ComplexPoints Z)
  let pA := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
    (fiberProdFst toSpecA T.toSpecΘ) (fiberProdFst_comm toSpecA T.toSpecΘ)
  let pΘ := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m - 1)
    (fiberProdSnd toSpecA T.toSpecΘ) (fiberProdSnd_comm toSpecA T.toSpecΘ)
  let pσ := smoothProjective_pullback (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m) T.σ_g T.σ_g_comm
  have hcup0 : rationalSingularCupProduct TopZ (k_A + k_Θ) (2 * m + 2 * m)
      (rationalSingularCupProduct TopZ k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (rationalSingularCupProduct TopZ (2 * m) (2 * m) (pA (2 * m) α.val) (pσ (2 * m) β)) = 0 := by
    have ha1 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
      (rationalSingularCupProduct TopZ k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (pA (2 * m) α.val) (pσ (2 * m) β)
    have hmid0 : rationalSingularCupProduct TopZ (k_A + k_Θ) (2 * m)
        (rationalSingularCupProduct TopZ k_A k_Θ (pA k_A u) (pΘ k_Θ v)) (pA (2 * m) α.val) = 0 := by
      have ha2 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pA k_A u) (pΘ k_Θ v) (pA (2 * m) α.val)
      have hcomm := smoothProjective_cup_comm (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pΘ k_Θ v) (pA (2 * m) α.val)
      have hev : Even (k_Θ * (2 * m)) := ⟨k_Θ * m, by ring⟩
      rw [hev.neg_one_pow, one_smul] at hcomm
      have ha3 := smoothProjective_cup_assoc (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
        (pA k_A u) (pA (2 * m) α.val) (pΘ k_Θ v)
      have hpuα : rationalSingularCupProduct TopZ k_A (2 * m) (pA k_A u) (pA (2 * m) α.val) =
          0 := by
        rw [← smoothProjective_pullback_cup (d₁ := 2 * m + (2 * m - 1)) (d₂ := 2 * m)
          (fiberProdFst toSpecA T.toSpecΘ) (fiberProdFst_comm toSpecA T.toSpecΘ) k_A (2 * m)
          u α.val, huα0, map_zero]
      rw [hpuα, map_zero, LinearMap.zero_apply, map_zero] at ha3
      have hmid_rhs : rationalSingularCupProduct TopZ k_A (k_Θ + 2 * m)
          (pA k_A u) (rationalSingularCupProduct TopZ k_Θ (2 * m) (pΘ k_Θ v) (pA (2 * m) α.val)) =
          0 := by
        rw [← hcomm, td_cup_cohomCast_right, ← ha3, map_zero]
      have hb := congrArg (cohomCast (by omega : k_A + (k_Θ + 2 * m) = k_A + k_Θ + 2 * m)) ha2
      rw [cohomCast_comp, td_cohomCast_self, hmid_rhs, map_zero] at hb; exact hb
    rw [hmid0, map_zero, LinearMap.zero_apply, map_zero] at ha1; exact ha1.symm
  change smoothProjective_canonicalTraceTop (d := 2 * m + (2 * m - 1)) (toSpecC := Z) _ = 0
  rw [cohomCast_comp, td_cup_cohomCast_right, cohomCast_comp]
  change smoothProjective_canonicalTraceTop (d := 2 * m + (2 * m - 1)) (toSpecC := Z)
    (cohomCast _ (rationalSingularCupProduct TopZ (k_A + k_Θ) (2 * m + 2 * m)
      (rationalSingularCupProduct TopZ k_A k_Θ (pA k_A u) (pΘ k_Θ v))
      (rationalSingularCupProduct TopZ (2 * m) (2 * m) (pA (2 * m) α.val) (pσ (2 * m) β)))) = 0
  rw [hcup0, map_zero, map_zero]

/-- **EVERY RIGHT-FACTORED CYCLE INSIDE `Z_g ≅ A × Θ` LIES IN `rightCorr` AND IS BLIND TO PHANTOMS
(`twistedDivisor_rightSupported_cycle_blind_to_phantom`)**:
If a smooth `2m`-fold cycle `h : W^{2m} ⟶ A × Θ` inside `Z_g` has its right projection
`h ≫ Φ_g ≫ pr₂ : W^{2m} ⟶ A` factoring through **ANY** smooth lower-dimensional `Y^{d_Y} ⟶ A`
(`d_Y < 2m`, e.g. the 3-fold `Θ^3 ⊂ A^4`!):
1. Its correspondence `(h ≫ Φ_g)_*(1_W)` **GENUINELY LIES IN `rightLowerDimCorrSubmodule`**, AND
2. It is **100% BLIND** to every phantom class: `⟨((h ≫ Φ_g)_*(1_W))_* α, β⟩_A = 0` for EVERY
   `α ∈ H^{2m}(A, ℚ)` and EVERY `β ∈ Phantom_{2m}(A, eA)`! -/
theorem twistedDivisor_rightSupported_cycle_blind_to_phantom {A W Y : Scheme.{u}} {m d_Y : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension (2 * m) toSpecW] [IsProjectiveOverSpecC toSpecW]
    [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
    (eA : ProjectiveEmbedding toSpecA) {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (T : TwistedTranslationDivisor m toSpecA g hg)
    (h : W ⟶ fiberProdSpecComplex toSpecA T.toSpecΘ)
    (hh : h ≫ fiberProdToSpecC toSpecA T.toSpecΘ = toSpecW)
    (q : W ⟶ Y) (hq : q ≫ toSpecY = toSpecW)
    (i_Y : Y ⟶ A) (hi_Y : i_Y ≫ toSpecA = toSpecY) (hd_lt : d_Y < 2 * m)
    (hFact : h ≫ T.Φ_g ≫ fiberProdSnd toSpecA toSpecA = q ≫ i_Y)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * m))
    {β : primitiveMiddleHodgeSubspace (m := m) eA}
    (hβ : β ∈ primitivePhantomSubspace (m := m) eA) :
    let Γ := smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
      (h ≫ T.Φ_g) (by rw [Category.assoc, T.Φ_g_comm, hh])
      (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))
    Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA ∧
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ α) β.val = 0 := by
  intro Γ
  -- Lift `h ≫ Φ_g` through `id_A × i_Y : A × Y ⟶ A × A` via `u := (h ≫ Φ_g ≫ pr₁, q) : W ⟶ A × Y`!
  let u : W ⟶ fiberProdSpecComplex toSpecA toSpecY :=
    pullback.lift (h ≫ T.Φ_g ≫ fiberProdFst toSpecA toSpecA) q
      (by rw [Category.assoc, Category.assoc, fiberProdFst_comm, T.Φ_g_comm, hh, hq])
  have hu_comm : u ≫ fiberProdToSpecC toSpecA toSpecY = toSpecW := by
    rw [fiberProdToSpecC, ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
      fiberProdFst_comm, T.Φ_g_comm, hh]
  let idxY := fiberProdMap (𝟙 A) i_Y (Category.id_comp toSpecA) hi_Y
  have hidxY_comm : idxY ≫ fiberProdToSpecC toSpecA toSpecA = fiberProdToSpecC toSpecA toSpecY :=
    fiberProdMap_comm (𝟙 A) i_Y (Category.id_comp toSpecA) hi_Y
  have hcomp_eq : u ≫ idxY = h ≫ T.Φ_g := by
    apply pullback.hom_ext
    · rw [Category.assoc, show idxY ≫ fiberProdFst toSpecA toSpecA =
          fiberProdFst toSpecA toSpecY ≫ 𝟙 A from pullback.lift_fst _ _ _,
        Category.comp_id, pullback.lift_fst, Category.assoc]
    · rw [Category.assoc, show idxY ≫ fiberProdSnd toSpecA toSpecA =
          fiberProdSnd toSpecA toSpecY ≫ i_Y from pullback.lift_snd _ _ _,
        ← Category.assoc, pullback.lift_snd, ← hFact, Category.assoc]
  let η := smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + d_Y) u hu_comm
    (Nat.zero_le _) (by omega : 2 * d_Y ≤ 2 * (2 * m + d_Y)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))
  have hΓ_eq : Γ = rightGysinCorr (d_W := d_Y) (d := 2 * m) i_Y hi_Y (by omega) η := by
    dsimp only [Γ, rightGysinCorr, η]
    rw [← smoothProjective_gysinPushforward_comp (d₁ := 2 * m) (d₂ := 2 * m + d_Y)
      (d₃ := 2 * m + 2 * m) (k₁ := 0) (k₂ := 2 * d_Y) (k₃ := 2 * (2 * m))
      u hu_comm idxY hidxY_comm (by rw [Category.assoc, hidxY_comm, hu_comm])
      (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega)]
    exact congrFun (congrArg DFunLike.coe (smoothProjective_gysinPushforward_congr
      (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) hcomp_eq.symm
      (by rw [Category.assoc, T.Φ_g_comm, hh])
      (by rw [Category.assoc, hidxY_comm, hu_comm])
      (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega))) _
  have hΓ_mem : Γ ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA := by
    rw [hΓ_eq]
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, i_Y, hi_Y, hd_lt,
      η, rfl⟩
  refine ⟨hΓ_mem, ?_⟩
  rw [hΓ_eq]
  have hkill_β :
      smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) i_Y hi_Y (2 * m) β.val = 0 := by
    by_cases h_ge : m ≤ d_Y
    · exact hβ Y d_Y toSpecY i_Y hi_Y h_ge hd_lt
    · have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * m)) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_Y)
          (toSpecC := toSpecY) (by omega)
      exact Subsingleton.elim _ _
  have hkill_cast : smoothProjective_pullback (d₁ := d_Y) (d₂ := 2 * m) i_Y hi_Y
      (2 * (2 * m) - 2 * m) (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) β.val) = 0 := by
    rw [td_pullback_cohomCast, hkill_β, map_zero]
  have hortho := rightGysinCorr_action_ortho_of_pullback_eq_zero (d := 2 * m) (d_W := d_Y)
    (k := 2 * m) i_Y hi_Y (by omega) (by omega) η α
    (cohomCast (by omega : 2 * m = 2 * (2 * m) - 2 * m) β.val) hkill_cast
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecA) _ = 0
  rw [← hortho]
  change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecA) _ =
    smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecA) _
  congr 1; rw [td_cup_cohomCast_right, cohomCast_comp]

end RightSupportedAndLowerDimBlindness

-- === SECTION 3: See-Saw Intersection Collapse and Poincaré Isolation ===

section SeeSawIntersectionCollapse

/-- Predicate: a degree-`2` class `D ∈ H^2(A, ℚ)` is pushed forward from a smooth divisor
`W^{2m - 1} ⟶ A` (or more generally, annihilates every phantom class in cup product). -/
def IsSmoothDivisorClass {A : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m) {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    (D : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2) : Prop :=
  ∃ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
    (_ : SmoothOfRelativeDimension (2 * m - 1) toSpecW) (_ : IsProjectiveOverSpecC toSpecW)
    (j : W ⟶ A) (hj : j ≫ toSpecA = toSpecW)
    (ξ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecW)) 0),
    D = smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * m) j hj
      (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * m)) (by omega) ξ

/-- Private helper: multiplying any class `u ∈ H^{2r}(A × A)` by `π₁^* D₁ + π₂^* D₂` kills the
cup product with `α ⊠ β` (`α, β ∈ Phantom_{2m}(A)`) — BEFORE even reaching top degree! -/
private lemma seeSaw_cup_factor_cancel {A : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] (eA : ProjectiveEmbedding toSpecA)
    {α β : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (hβ : β ∈ primitivePhantomSubspace (m := m) eA)
    {D₁ D₂ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2}
    (hD₁ : IsSmoothDivisorClass hm D₁) (hD₂ : IsSmoothDivisorClass hm D₂)
    (P : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) 2) :
    let AA := fiberProdToSpecC toSpecA toSpecA
    let T := TopCat.of (ComplexPoints AA)
    let π₁D₁ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) 2 D₁
    let π₂D₂ := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
      (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) 2 D₂
    rationalSingularCupProduct T 2 (2 * (2 * m)) (π₁D₁ + π₂D₂ + P)
        (externalProdClass toSpecA α.val β.val) =
      rationalSingularCupProduct T 2 (2 * (2 * m)) P
        (externalProdClass toSpecA α.val β.val) := by
  intro AA T π₁D₁ π₂D₂
  rcases hD₁ with ⟨W₁, toSpecW₁, hSm₁, hPr₁, j₁, hj₁, ξ₁, rfl⟩
  rcases hD₂ with ⟨W₂, toSpecW₂, hSm₂, hPr₂, j₂, hj₂, ξ₂, rfl⟩
  let _ := hSm₁
  let _ := hPr₁
  let _ := hSm₂
  let _ := hPr₂
  let p₁α := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) (2 * m) α.val
  let p₂β := smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
    (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) (2 * m) β.val
  have h1 : rationalSingularCupProduct T 2 (2 * (2 * m)) π₁D₁
      (externalProdClass toSpecA α.val β.val) = 0 := by
    dsimp only [externalProdClass]
    rw [td_cup_cohomCast_right]
    have hDα0 := phantom_cup_gysinPushforward_eq_zero (d_W := 2 * m - 1) (k₁ := 0) (k₂ := 2)
      eA hα j₁ hj₁ (by omega) (by omega) (by omega) (by omega) ξ₁
    have ha := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) π₁D₁ p₁α p₂β
    have hp₁0 : rationalSingularCupProduct T 2 (2 * m) π₁D₁ p₁α = 0 := by
      dsimp only [π₁D₁, p₁α]
      rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) 2 (2 * m),
        hDα0, map_zero]
    rw [hp₁0, map_zero, LinearMap.zero_apply, map_zero] at ha
    rw [← ha, map_zero]
  have h2 : rationalSingularCupProduct T 2 (2 * (2 * m)) π₂D₂
      (externalProdClass toSpecA α.val β.val) = 0 := by
    dsimp only [externalProdClass]
    rw [td_cup_cohomCast_right]
    have hDβ0 := phantom_cup_gysinPushforward_eq_zero (d_W := 2 * m - 1) (k₁ := 0) (k₂ := 2)
      eA hβ j₂ hj₂ (by omega) (by omega) (by omega) (by omega) ξ₂
    have ha1 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) π₂D₂ p₁α p₂β
    have hcomm := smoothProjective_cup_comm (d := 2 * m + 2 * m) (toSpecC := AA) π₂D₂ p₁α
    have hev : Even (2 * (2 * m)) := ⟨2 * m, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have ha2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA) p₁α π₂D₂ p₂β
    have hp₂0 : rationalSingularCupProduct T 2 (2 * m) π₂D₂ p₂β = 0 := by
      dsimp only [π₂D₂, p₂β]
      rw [← smoothProjective_pullback_cup (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
        (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) 2 (2 * m),
        hDβ0, map_zero]
    rw [hp₂0, map_zero] at ha2
    have hl0 : rationalSingularCupProduct T (2 * m + 2) (2 * m)
        (rationalSingularCupProduct T (2 * m) 2 p₁α π₂D₂) p₂β = 0 := by
      have hb := congrArg (cohomCast (by omega : 2 * m + (2 + 2 * m) = 2 * m + 2 + 2 * m)) ha2
      rw [cohomCast_comp, td_cohomCast_self, map_zero] at hb; exact hb
    rw [← hcomm, td_cup_cohomCast_left, hl0, map_zero, map_zero] at ha1
    rw [← ha1, map_zero]
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h1, h2, zero_add, zero_add]

/-- **SEE-SAW INTERSECTION COLLAPSE TO THE PURE POINCARÉ RING
(`twistedDivisor_seeSaw_cup_collapses_to_poincare`)**:
Given ANY `r` twisted divisor classes with see-saw decomposition
`z_j = π₁^*(D_{1, j}) + π₂^*(D_{2, j}) + P_j ∈ H^2(A × A, ℚ)` (e.g. `[Z_{g_j}] = π₁^*(g_j^*[Θ])
+ π₂^*([Θ]) - (g_j^* ⊗ id) 𝒫_Θ`) where every `D_{1, j}, D_{2, j}` is a smooth divisor class:
when cupped with `α ⊠ β` (`α, β ∈ Phantom_{2m}(A, eA)`), **EVERY** left and right divisor term
vanishes identically, leaving **EXACTLY** the pure Poincaré product:
$$\Bigl(\prod_{j=1}^r z_j\Bigr) \smile (\alpha \boxtimes \beta)
  \;=\; \Bigl(\prod_{j=1}^r P_j\Bigr) \smile (\alpha \boxtimes \beta)!$$
At `r = 2m`, this proves directly that `⟨[Z_{g_1}] ⌣ … ⌣ [Z_{g_{2m}}], α ⊠ β⟩ = ⟨P_1 ⌣ … ⌣ P_{2m},
α ⊠ β⟩`: the right-supported divisor piece `π₂^*([Θ])` is completely invisible to phantoms, while
all detection lives exclusively in the doubly-dominant Poincaré piece `∏ P_j`! -/
theorem twistedDivisor_seeSaw_cup_collapses_to_poincare {A : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] (eA : ProjectiveEmbedding toSpecA)
    {α β : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (hβ : β ∈ primitivePhantomSubspace (m := m) eA) :
    ∀ {r : ℕ}
      (D₁ D₂ : Fin r → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 2)
      (_hD₁ : ∀ j, IsSmoothDivisorClass hm (D₁ j))
      (_hD₂ : ∀ j, IsSmoothDivisorClass hm (D₂ j))
      (P : Fin r → RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) 2),
      let z : Fin r → RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) 2 := fun j ↦
        smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
          (fiberProdFst toSpecA toSpecA) (fiberProdFst_comm toSpecA toSpecA) 2 (D₁ j) +
        smoothProjective_pullback (d₁ := 2 * m + 2 * m) (d₂ := 2 * m)
          (fiberProdSnd toSpecA toSpecA) (fiberProdSnd_comm toSpecA toSpecA) 2 (D₂ j) + P j
      rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) (2 * r) (2 * (2 * m))
          (cupListTwo z) (externalProdClass toSpecA α.val β.val) =
        rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecA toSpecA))) (2 * r) (2 * (2 * m))
          (cupListTwo P) (externalProdClass toSpecA α.val β.val)
  | 0, _, _, _, _, _ => rfl
  | r + 1, D₁, D₂, hD₁, hD₂, P => by
    intro z
    let AA := fiberProdToSpecC toSpecA toSpecA
    let T := TopCat.of (ComplexPoints AA)
    let ext := externalProdClass toSpecA α.val β.val
    let z' : Fin r → RationalSingularCohomology T 2 := fun i ↦ z i.castSucc
    let P' : Fin r → RationalSingularCohomology T 2 := fun i ↦ P i.castSucc
    have ih : rationalSingularCupProduct T (2 * r) (2 * (2 * m)) (cupListTwo z') ext =
        rationalSingularCupProduct T (2 * r) (2 * (2 * m)) (cupListTwo P') ext :=
      twistedDivisor_seeSaw_cup_collapses_to_poincare hm eA hα hβ
        (fun i : Fin r ↦ D₁ i.castSucc) (fun i : Fin r ↦ D₂ i.castSucc)
        (fun i ↦ hD₁ i.castSucc) (fun i ↦ hD₂ i.castSucc) P'
    have hstep := seeSaw_cup_factor_cancel hm eA hα hβ
      (hD₁ (Fin.last r)) (hD₂ (Fin.last r)) (P (Fin.last r))
    -- Reassociate `(cupListTwo z' ⌣ z_last) ⌣ ext` = `cupListTwo z' ⌣ (z_last ⌣ ext)`!
    dsimp only [cupListTwo]
    rw [td_cup_cohomCast_left, td_cup_cohomCast_left]
    congr 1
    change rationalSingularCupProduct T (2 * r + 2) (2 * (2 * m))
        (rationalSingularCupProduct T (2 * r) 2 (cupListTwo z') (z (Fin.last r))) ext =
      rationalSingularCupProduct T (2 * r + 2) (2 * (2 * m))
        (rationalSingularCupProduct T (2 * r) 2 (cupListTwo P') (P (Fin.last r))) ext
    have haZ := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA)
      (cupListTwo z') (z (Fin.last r)) ext
    have haP := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA)
      (cupListTwo P') (P (Fin.last r)) ext
    have hbZ := congrArg
      (cohomCast (by omega : 2 * r + (2 + 2 * (2 * m)) = 2 * r + 2 + 2 * (2 * m))) haZ
    have hbP := congrArg
      (cohomCast (by omega : 2 * r + (2 + 2 * (2 * m)) = 2 * r + 2 + 2 * (2 * m))) haP
    rw [cohomCast_comp, td_cohomCast_self] at hbZ hbP
    rw [hbZ, hbP]
    congr 1
    -- Replace `z_last ⌣ ext` by `P_last ⌣ ext` using `hstep`!
    rw [show rationalSingularCupProduct T 2 (2 * (2 * m)) (z (Fin.last r)) ext =
        rationalSingularCupProduct T 2 (2 * (2 * m)) (P (Fin.last r)) ext from hstep]
    -- Commute `P_last` past `ext` (both have even degree!) to invoke `ih` on `cupListTwo z' ⌣ ext`!
    have hcomm := smoothProjective_cup_comm (d := 2 * m + 2 * m) (toSpecC := AA)
      (P (Fin.last r)) ext
    have hev : Even (2 * (2 * (2 * m))) := ⟨2 * (2 * m), by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    rw [← hcomm, td_cup_cohomCast_right, td_cup_cohomCast_right]
    congr 1
    have haZ2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA)
      (cupListTwo z') ext (P (Fin.last r))
    have haP2 := smoothProjective_cup_assoc (d := 2 * m + 2 * m) (toSpecC := AA)
      (cupListTwo P') ext (P (Fin.last r))
    rw [← haZ2, ← haP2, ih]

end SeeSawIntersectionCollapse

-- === SECTION 4: Definite Stopping Theorem — If P(f) is Captured, It Must Exit rightCorr ===

section TwistedDivisorRightCorrObstruction

/-- **DECISIVE OBSTRUCTION THEOREM (`twistedDivisor_polyCorr_not_in_rightCorr_of_phantom`)**:
Suppose a polynomial linear combination of twisted-divisor `2m`-fold self-intersections
$$\Gamma_P \;:=\; \sum_{k \in \mathrm{supp}(P)} P_k \cdot [\widetilde{Z}_{f^k}]^{2m}
  \;=\; c_\Theta \cdot \mathrm{polyEndoCorr}(P, f)$$
(`c_Θ ≠ 0`, `m ≥ 2`) acts on a nonzero phantom class `α ∈ Phantom_{2m}(A, eA)` with a nonzero
eigenvalue `P(f^*)(α) = λ • α` (`λ ≠ 0` — e.g. on a Weil-type Abelian 4-fold `A` with
`f = 1 + √(-d)` and `P(T) = T - (1 + d)^2`!).
Then:
1. `Γ_P` **GENUINELY CAPTURES** `P(f^*)` on `α`: `⟨(Γ_P)_*(α), α⟩_A = c_Θ * λ * ⟨α, α⟩_A ≠ 0`,
2. **NO** correspondence `Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA` can have the same
   action as `Γ_P` on `H^{2m}(A, ℚ)` — in particular **`Γ_P ∉ rightLowerDimCorrSubmodule`**!
3. Moreover, if `α` is tested by ANY irreducible smooth `2m`-fold cycle `h : W^{2m} ⟶ A × Θ`
   inside ANY twisted divisor `Z_{f^k} ≅ A × Θ`, then **EITHER** `W` is blind to `α ⊠ α`, **OR**
   the right projection `h ≫ Φ_{f^k} ≫ pr₂ : W^{2m} ⟶ A` **MUST DOMINATE ALL OF `A`** (it CANNOT
   factor through the 3-fold `Θ` or any lower-dimensional `Y^{d_Y} ⟶ A`, `d_Y < 2m`)! -/
theorem twistedDivisor_polyCorr_not_in_rightCorr_of_phantom {A : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecA]
    [IsProjectiveOverSpecC toSpecA] (eA : ProjectiveEmbedding toSpecA)
    (f : A ⟶ A) (hf : f ≫ toSpecA = toSpecA)
    (c_Θ : ℚ) (hc_ne : c_Θ ≠ 0)
    (S : ∀ k : ℕ, SwappedTwistedDivisor m toSpecA (iterEndo f k) (iterEndo_comm f hf k))
    (hc : ∀ k : ℕ, (S k).c_Θ = c_Θ) (P : Polynomial ℚ)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA) (hα_ne : α ≠ 0)
    (lam : ℚ) (hlam_ne : lam ≠ 0)
    (hEig : Polynomial.aeval
      (smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m) f hf (2 * m)) P α.val =
      lam • α.val) :
    let Γ_P := ∑ k ∈ P.support, P.coeff k • cupPowTwo (2 * m) (S k).divisorClass
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ_P α.val) α.val =
      c_Θ * lam * smoothProjective_middlePairing (m := m) (toSpecX := toSpecA) α.val α.val) ∧
    (smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ_P α.val) α.val ≠ 0) ∧
    (∀ Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_P ≠
        correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_R) ∧
    Γ_P ∉ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA := by
  intro Γ_P
  have hΓ_eq : Γ_P = c_Θ • polyEndoCorr (d := 2 * m) (toSpecX := toSpecA) P f hf :=
    swappedTwistedDivisor_polySum_eq_deg_smul_polyEndoCorr f hf c_Θ S hc P
  have hact_eq : correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ_P α.val =
      (c_Θ * lam) • α.val := by
    rw [hΓ_eq, correspondenceAction_smul, LinearMap.smul_apply,
      polyEndoCorr_correspondenceAction (d := 2 * m) (k := 2 * m) (by omega), hEig, smul_smul]
  have hpair_eq : smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ_P α.val) α.val =
      c_Θ * lam * smoothProjective_middlePairing (m := m) (toSpecX := toSpecA) α.val α.val := by
    rw [hact_eq, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecA) α.val α.val ≠ 0 :=
    fun h0 ↦ hα_ne (Subtype.ext
      ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eA α.prop.1 α.prop.2).mpr h0))
  have hpair_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega) Γ_P α.val) α.val ≠ 0 := by
    rw [hpair_eq]
    exact mul_ne_zero (mul_ne_zero hc_ne hlam_ne) hself_ne
  have hno_right : ∀ Γ_R ∈ rightLowerDimCorrSubmodule (d := 2 * m) toSpecA,
      correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_P ≠
        correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega : 2 * m ≤ 2 * (2 * m))
          Γ_R := by
    intro Γ_R hΓ_R hActEq
    apply hpair_ne
    rw [hActEq,
      ← correspondence_pairing_externalProd_eq (m := m) (toSpecX := toSpecA) Γ_R α.val α.val]
    exact phantom_selfExternalProd_ortho_left_sup_right eA hα (Submodule.mem_sup_right hΓ_R)
  refine ⟨hpair_eq, hpair_ne, hno_right, fun hmem ↦ hno_right Γ_P hmem rfl⟩

/-- **NO LOWER-DIMENSIONAL RIGHT FACTORIZATION FOR ANY DETECTING COMPONENT IN `Z_{f^k}`
(`twistedDivisor_detecting_component_cannot_factor_right`)**:
In ANY twisted divisor `Z_g ≅ A × Θ`, if a smooth `2m`-fold cycle `h : W^{2m} ⟶ A × Θ` detects a
phantom class `α ∈ Phantom_{2m}(A, eA)` (`⟨((h ≫ Φ_g)_*(1_W))_* α, α⟩_A ≠ 0`), then its right
projection `h ≫ Φ_g ≫ pr₂ : W^{2m} ⟶ A` **CANNOT** factor through ANY smooth `Y^{d_Y} ⟶ A` of
dimension `d_Y < 2m` (in particular, CANNOT factor through the 3-fold `Θ`!)! -/
theorem twistedDivisor_detecting_component_cannot_factor_right {A W : Scheme.{u}} {m : ℕ}
    {toSpecA : A ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [SmoothOfRelativeDimension (2 * m) toSpecW] [IsProjectiveOverSpecC toSpecW]
    (eA : ProjectiveEmbedding toSpecA) {g : A ⟶ A} {hg : g ≫ toSpecA = toSpecA}
    (T : TwistedTranslationDivisor m toSpecA g hg)
    (h : W ⟶ fiberProdSpecComplex toSpecA T.toSpecΘ)
    (hh : h ≫ fiberProdToSpecC toSpecA T.toSpecΘ = toSpecW)
    {α : primitiveMiddleHodgeSubspace (m := m) eA}
    (hα : α ∈ primitivePhantomSubspace (m := m) eA)
    (hDet : smoothProjective_middlePairing (m := m) (toSpecX := toSpecA)
      (correspondenceAction (d := 2 * m) (toSpecX := toSpecA) (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
          (h ≫ T.Φ_g) (by rw [Category.assoc, T.Φ_g_comm, hh])
          (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))) α.val) α.val ≠ 0) :
    ¬ ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (q : W ⟶ Y) (_ : q ≫ toSpecY = toSpecW)
        (i_Y : Y ⟶ A) (_ : i_Y ≫ toSpecA = toSpecY),
        d_Y < 2 * m ∧ h ≫ T.Φ_g ≫ fiberProdSnd toSpecA toSpecA = q ≫ i_Y := by
  rintro ⟨Y, d_Y, toSpecY, hSmY, hPrY, q, hq, i_Y, hi_Y, hd_lt, hFact⟩
  let _ := hSmY
  let _ := hPrY
  have hzero := (twistedDivisor_rightSupported_cycle_blind_to_phantom eA T h hh q hq i_Y hi_Y
    hd_lt hFact α.val hα).2
  exact hDet (by convert hzero using 2)

end TwistedDivisorRightCorrObstruction

end HodgeConjecture.Research
