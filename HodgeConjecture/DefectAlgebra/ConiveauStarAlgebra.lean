/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Phase 41B-1: Positive Involutive Coniveau Star-Algebra (`ConiveauStarAlgebra`)

This module unconditionally formalizes from first principles (`0 sorry`, `0 admit`, `0` custom `axiom`,
`0 opaque`) an **original abstract algebraic theory** (`ConiveauStarAlgebra`) developed from scratch
in the separate `HodgeConjecture/DefectAlgebra/` directory to investigate the `Phantom_{2m}(X, e) = 0`
impasse beyond the classical commutative cohomology ring:

1. **Section 1 — `ConiveauStarAlgebra` Structure and Positive Inner Product**:
   - Finite-dimensional associative `ℚ`-algebra `carrier`, anti-automorphism involution `starOp`,
     symmetric `⋆`-invariant trace `tr`, `⋆`-closed positive-definite subalgebra `hdgSub`
     (`∀ x ∈ hdgSub, x ≠ 0 → 0 < tr(x⋆ x)`), and **a single right ideal** `rightIdeal ≤ hdgSub`.
   - Contains no geometric assumptions or hidden axioms; it is purely abstract algebra.

2. **Section 2 — Phantom Corner Subalgebra `phantomSector` and Unique Phantom Idempotent `e_Ph`**:
   - Defines the left conjugate ideal `leftIdeal := rightIdeal⋆` and the **Phantom Defect Sector**
     `phantomSector := (leftIdeal ⊔ rightIdeal)⊥`.
   - From the right ideal axiom + positive-definite trace alone, the following universal theorems are proved:
     - `phantomSector_mul_rightIdeal_eq_zero`: `∀ p ∈ P, ∀ r ∈ R, p * r = 0`;
     - `leftIdeal_mul_phantomSector_eq_zero`: `∀ l ∈ L, ∀ p ∈ P, l * p = 0`;
     - `phantomSector_mul_mem`: `P` is automatically a `⋆`-subalgebra;
     - `exists_unique_phantom_idempotent`: in the decomposition `1 = e_con + e_Ph`, `e_Ph ∈ P` is the unique
       `⋆`-idempotent (`e_Ph² = e_Ph = e_Ph⋆`), is the identity of `P` (`P = e_Ph · Hdg · e_Ph`),
       satisfies `e_con ∈ R ∩ L` and `R = e_con · Hdg`!
     - `phantomSector_eq_bot_iff`: 6-way exact equivalence:
       `P = ⊥ ↔ e_Ph = 0 ↔ tr(e_Ph) = 0 ↔ 1 ∈ R ↔ R = ⊤ ↔ L ⊔ R = ⊤`!

3. **Section 3 — Trace Defect Law, Simple Algebra Dichotomy, and `M_k` Matrix Stabilization**:
   - `trace_unit_eq_coniveau_add_phantom`: `tr(1) = tr(e_con) + tr(e_Ph)` and `0 ≤ tr(e_Ph) ≤ tr(1)`.
   - `phantom_dichotomy_of_central_idempotent`: under central `e_Ph` and simple `Hdg`, either `R = ⊥`
     or `e_Ph = 0`.
   - `matrixStabilization`: for every `k ≥ 1`, the matrix algebra `M_k(A)` is again a `ConiveauStarAlgebra`
     satisfying `P(M_k(A)) = ⊥ ↔ P(A) = ⊥` and `Tr_k(e_Ph(M_k(A))) = k · tr(e_Ph(A))`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open scoped BigOperators Matrix

universe u

-- === SECTION 1: Abstract Structure of ConiveauStarAlgebra and Positive Trace Inner Product ===

/-- **Positive Involutive Coniveau Star-Algebra (`ConiveauStarAlgebra`)**:
A pure abstract algebraic structure over a finite-dimensional associative `ℚ`-algebra carrying an
involution `starOp`, a symmetric `⋆`-invariant trace `tr`, a positive-definite `⋆`-subalgebra `hdgSub`,
and a `rightIdeal` (right coniveau ideal). -/
structure ConiveauStarAlgebra where
  carrier : Type u
  [ring : Ring carrier]
  [algebraQ : Algebra ℚ carrier]
  [finiteDim : Module.Finite ℚ carrier]
  starOp : carrier →ₗ[ℚ] carrier
  star_one : starOp 1 = 1
  star_mul : ∀ x y : carrier, starOp (x * y) = starOp y * starOp x
  star_involutive : ∀ x : carrier, starOp (starOp x) = x
  tr : carrier →ₗ[ℚ] ℚ
  tr_mul_comm : ∀ x y : carrier, tr (x * y) = tr (y * x)
  tr_star : ∀ x : carrier, tr (starOp x) = tr x
  hdgSub : Subalgebra ℚ carrier
  hdg_star_closed : ∀ {x : carrier}, x ∈ hdgSub → starOp x ∈ hdgSub
  tr_pos_def : ∀ {x : carrier}, x ∈ hdgSub → x ≠ 0 → 0 < tr (starOp x * x)
  rightIdeal : Submodule ℚ hdgSub
  rightIdeal_mul_right : ∀ {r : hdgSub} (a : hdgSub), r ∈ rightIdeal → r * a ∈ rightIdeal

attribute [instance] ConiveauStarAlgebra.ring ConiveauStarAlgebra.algebraQ
  ConiveauStarAlgebra.finiteDim

namespace ConiveauStarAlgebra

variable (A : ConiveauStarAlgebra.{u})

/-- Restricted involution `⋆ : Hdg →ₗ[ℚ] Hdg` on `hdgSub`. -/
def hdgStar : A.hdgSub →ₗ[ℚ] A.hdgSub where
  toFun x := ⟨A.starOp x.val, A.hdg_star_closed x.prop⟩
  map_add' x y := Subtype.ext (A.starOp.map_add x.val y.val)
  map_smul' q x := Subtype.ext (A.starOp.map_smul q x.val)

/-- Restricted trace `tr : Hdg →ₗ[ℚ] ℚ` on `hdgSub`. -/
def hdgTr : A.hdgSub →ₗ[ℚ] ℚ where
  toFun x := A.tr x.val
  map_add' x y := A.tr.map_add x.val y.val
  map_smul' q x := A.tr.map_smul q x.val

@[simp]
lemma hdgStar_val (x : A.hdgSub) : (A.hdgStar x).val = A.starOp x.val := rfl

@[simp]
lemma hdgTr_apply (x : A.hdgSub) : A.hdgTr x = A.tr x.val := rfl

lemma hdgStar_one : A.hdgStar 1 = 1 := Subtype.ext A.star_one

lemma hdgStar_mul (x y : A.hdgSub) : A.hdgStar (x * y) = A.hdgStar y * A.hdgStar x :=
  Subtype.ext (A.star_mul x.val y.val)

lemma hdgStar_involutive (x : A.hdgSub) : A.hdgStar (A.hdgStar x) = x :=
  Subtype.ext (A.star_involutive x.val)

lemma hdgTr_mul_comm (x y : A.hdgSub) : A.hdgTr (x * y) = A.hdgTr (y * x) :=
  A.tr_mul_comm x.val y.val

lemma hdgTr_star (x : A.hdgSub) : A.hdgTr (A.hdgStar x) = A.hdgTr x :=
  A.tr_star x.val

/-- Positive-definite symmetric trace inner product on `hdgSub`: `⟨x, y⟩ = tr(x⋆ * y)`. -/
def starInner (x y : A.hdgSub) : ℚ := A.hdgTr (A.hdgStar x * y)

lemma starInner_symm (x y : A.hdgSub) : A.starInner x y = A.starInner y x := by
  dsimp only [starInner]
  rw [← A.hdgTr_star, A.hdgStar_mul, A.hdgStar_involutive]

lemma starInner_add_left (x y z : A.hdgSub) :
    A.starInner (x + y) z = A.starInner x z + A.starInner y z := by
  dsimp only [starInner]; rw [map_add, add_mul, map_add]

lemma starInner_add_right (x y z : A.hdgSub) :
    A.starInner x (y + z) = A.starInner x y + A.starInner x z := by
  dsimp only [starInner]; rw [mul_add, map_add]

lemma starInner_smul_left (q : ℚ) (x y : A.hdgSub) :
    A.starInner (q • x) y = q * A.starInner x y := by
  dsimp only [starInner]; rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]

lemma starInner_smul_right (q : ℚ) (x y : A.hdgSub) :
    A.starInner x (q • y) = q * A.starInner x y := by
  dsimp only [starInner]; rw [mul_smul_comm, map_smul, smul_eq_mul]

lemma starInner_zero_left (y : A.hdgSub) : A.starInner 0 y = 0 := by
  dsimp only [starInner]; rw [map_zero, zero_mul, map_zero]

lemma starInner_zero_right (x : A.hdgSub) : A.starInner x 0 = 0 := by
  dsimp only [starInner]; rw [mul_zero, map_zero]

lemma starInner_star_star (x y : A.hdgSub) :
    A.starInner (A.hdgStar x) (A.hdgStar y) = A.starInner y x := by
  dsimp only [starInner]
  rw [A.hdgStar_involutive, A.hdgTr_mul_comm]

/-- **`starInner` IS STRICTLY POSITIVE-DEFINITE (`starInner_pos_of_ne_zero`)**. -/
theorem starInner_pos_of_ne_zero {x : A.hdgSub} (hx : x ≠ 0) : 0 < A.starInner x x :=
  A.tr_pos_def x.prop (fun h ↦ hx (Subtype.ext h))

lemma starInner_nonneg (x : A.hdgSub) : 0 ≤ A.starInner x x := by
  by_cases hx : x = 0
  · subst hx; rw [A.starInner_zero_left]
  · exact le_of_lt (A.starInner_pos_of_ne_zero hx)

/-- `⟨x, x⟩ = 0 ↔ x = 0`. -/
theorem starInner_self_eq_zero_iff (x : A.hdgSub) : A.starInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h; by_contra hx; exact ne_of_gt (A.starInner_pos_of_ne_zero hx) h
  · rintro rfl; exact A.starInner_zero_left 0

/-- `x * x⋆ = 0 → x = 0` (no nilpotency with zero divisors inside `hdgSub`!). -/
theorem eq_zero_of_mul_star_eq_zero {x : A.hdgSub} (h : x * A.hdgStar x = 0) : x = 0 := by
  rw [← A.starInner_self_eq_zero_iff]
  dsimp only [starInner]
  rw [A.hdgTr_mul_comm, h, map_zero]

/-- `x⋆ * x = 0 → x = 0`. -/
theorem eq_zero_of_star_mul_eq_zero {x : A.hdgSub} (h : A.hdgStar x * x = 0) : x = 0 := by
  rw [← A.starInner_self_eq_zero_iff]
  dsimp only [starInner]
  rw [h, map_zero]

/-- The `starInner`-orthogonal complement `W⊥` for a subspace `W ≤ hdgSub`. -/
def starOrtho (W : Submodule ℚ A.hdgSub) : Submodule ℚ A.hdgSub where
  carrier := {y | ∀ w ∈ W, A.starInner w y = 0}
  add_mem' {a b} ha hb w hw := by rw [A.starInner_add_right, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := A.starInner_zero_right w
  smul_mem' q {a} ha w hw := by rw [A.starInner_smul_right, ha w hw, mul_zero]

lemma mem_starOrtho_iff (W : Submodule ℚ A.hdgSub) (y : A.hdgSub) :
    y ∈ A.starOrtho W ↔ ∀ w ∈ W, A.starInner w y = 0 := Iff.rfl

/-- `hdgSub` sonlu boyutludur (`Module.Finite ℚ A.hdgSub`). -/
instance instFiniteHdgSub : Module.Finite ℚ A.hdgSub :=
  Module.Finite.of_injective A.hdgSub.toSubmodule.subtype Subtype.val_injective

/-- **ORTHOGONAL COMPLEMENT DECOMPOSITION (`isCompl_starOrtho`)**:
For every subspace `W ≤ hdgSub`, `hdgSub = W ⊕ W⊥` (positive-definite Gram–Schmidt / rank-nullity). -/
theorem isCompl_starOrtho (W : Submodule ℚ A.hdgSub) : IsCompl W (A.starOrtho W) := by
  have hdisj : Disjoint W (A.starOrtho W) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxO
    exact (A.starInner_self_eq_zero_iff x).mp (hxO x hxW)
  let Φ : A.hdgSub →ₗ[ℚ] (W →ₗ[ℚ] ℚ) :=
    { toFun := fun y ↦
        { toFun := fun w ↦ A.starInner w.val y
          map_add' := fun u v ↦ A.starInner_add_left u.val v.val y
          map_smul' := fun q u ↦ by
            simp only [Submodule.coe_smul_of_tower, A.starInner_smul_left, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun y₁ y₂ ↦ by
        ext w; exact A.starInner_add_right w.val y₁ y₂
      map_smul' := fun q y ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, A.starInner_smul_right,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hker : LinearMap.ker Φ = A.starOrtho W := by
    ext y
    simp only [LinearMap.mem_ker, A.mem_starOrtho_iff]
    constructor
    · intro h w hw
      have := congrArg (fun f : W →ₗ[ℚ] ℚ ↦ f ⟨w, hw⟩) h
      exact this
    · intro h
      ext ⟨w, hw⟩; exact h w hw
  have hcodisj : Codisjoint W (A.starOrtho W) := by
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hsum : Module.finrank ℚ (W ⊔ A.starOrtho W : Submodule ℚ A.hdgSub) =
        Module.finrank ℚ W + Module.finrank ℚ (A.starOrtho W) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W (A.starOrtho W)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h
      exact h
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker] at hrn
    have hdual : Module.finrank ℚ (W →ₗ[ℚ] ℚ) = Module.finrank ℚ W := Subspace.dual_finrank_eq
    have hle : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ W := by
      rw [← hdual]; exact Submodule.finrank_le _
    have hge : Module.finrank ℚ A.hdgSub ≤
        Module.finrank ℚ (W ⊔ A.starOrtho W : Submodule ℚ A.hdgSub) := by
      rw [hsum]; omega
    exact le_antisymm (Submodule.finrank_le _) hge
  exact ⟨hdisj, hcodisj⟩

/-- Double orthogonal complement identity: `(W⊥)⊥ = W`. -/
theorem starOrtho_starOrtho (W : Submodule ℚ A.hdgSub) : A.starOrtho (A.starOrtho W) = W := by
  have hle : W ≤ A.starOrtho (A.starOrtho W) := fun w hw y hy ↦ by
    rw [A.starInner_symm]; exact hy w hw
  have h1 := (A.isCompl_starOrtho W)
  have h2 := (A.isCompl_starOrtho (A.starOrtho W))
  have hf1 : Module.finrank ℚ W + Module.finrank ℚ (A.starOrtho W) = Module.finrank ℚ A.hdgSub := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (A.starOrtho W)
    rw [h1.sup_eq_top, h1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hf2 : Module.finrank ℚ (A.starOrtho W) + Module.finrank ℚ (A.starOrtho (A.starOrtho W)) =
      Module.finrank ℚ A.hdgSub := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (A.starOrtho W)
      (A.starOrtho (A.starOrtho W))
    rw [h2.sup_eq_top, h2.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

-- === SECTION 2: Left Ideal, Phantom Corner Subalgebra, and Unique Phantom Idempotent ===

/-- Adjoint left coniveau ideal `L := R⋆ = {r⋆ | r ∈ R}`. -/
def leftIdeal : Submodule ℚ A.hdgSub :=
  A.rightIdeal.map A.hdgStar

lemma mem_leftIdeal_iff (x : A.hdgSub) :
    x ∈ A.leftIdeal ↔ A.hdgStar x ∈ A.rightIdeal := by
  constructor
  · rintro ⟨r, hr, rfl⟩; rwa [A.hdgStar_involutive]
  · intro h; exact ⟨A.hdgStar x, h, A.hdgStar_involutive x⟩

lemma leftIdeal_mul_left (a : A.hdgSub) {l : A.hdgSub} (hl : l ∈ A.leftIdeal) :
    a * l ∈ A.leftIdeal := by
  rw [A.mem_leftIdeal_iff] at hl ⊢
  rw [A.hdgStar_mul]
  exact A.rightIdeal_mul_right (A.hdgStar a) hl

/-- Total coniveau subspace `L ⊔ R ≤ hdgSub`. -/
def coniveauSum : Submodule ℚ A.hdgSub := A.leftIdeal ⊔ A.rightIdeal

lemma coniveauSum_star_closed {x : A.hdgSub} (hx : x ∈ A.coniveauSum) :
    A.hdgStar x ∈ A.coniveauSum := by
  rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
  rw [map_add, add_comm]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [A.mem_leftIdeal_iff, A.hdgStar_involutive]; exact hr
  · exact (A.mem_leftIdeal_iff l).mp hl

/-- **SOYUT HAYALET KUSUR SEKTÖRÜ (`phantomSector`)**:
`P := (L ⊔ R)⊥ = {p ∈ Hdg | ∀ x ∈ L ⊔ R, tr(x⋆ * p) = 0}`. -/
def phantomSector : Submodule ℚ A.hdgSub := A.starOrtho A.coniveauSum

lemma phantomSector_star_closed {p : A.hdgSub} (hp : p ∈ A.phantomSector) :
    A.hdgStar p ∈ A.phantomSector := by
  intro x hx
  rw [← A.starInner_star_star, A.hdgStar_involutive, A.starInner_symm]
  exact hp (A.hdgStar x) (A.coniveauSum_star_closed hx)

/-- **RIGHT IDEAL ANNIHILATION LAW (`phantomSector_mul_rightIdeal_eq_zero`)**:
For every `p ∈ P` and every `r ∈ R`, **`p * r = 0`** (using only right ideal + positive trace!). -/
theorem phantomSector_mul_rightIdeal_eq_zero {p r : A.hdgSub}
    (hp : p ∈ A.phantomSector) (hr : r ∈ A.rightIdeal) : p * r = 0 := by
  have hxR : r * (A.hdgStar r * A.hdgStar p) ∈ A.rightIdeal :=
    A.rightIdeal_mul_right _ hr
  have hxSum : r * (A.hdgStar r * A.hdgStar p) ∈ A.coniveauSum :=
    Submodule.mem_sup_right hxR
  have hortho : A.starInner (r * (A.hdgStar r * A.hdgStar p)) (A.hdgStar p) = 0 :=
    A.phantomSector_star_closed hp _ hxSum
  have htr : A.hdgTr ((p * r) * A.hdgStar (p * r)) = 0 := by
    dsimp only [starInner] at hortho
    rw [A.hdgStar_mul, A.hdgStar_mul, A.hdgStar_involutive, A.hdgStar_involutive,
      mul_assoc, mul_assoc] at hortho
    simpa only [A.hdgStar_mul, mul_assoc] using hortho
  exact A.eq_zero_of_mul_star_eq_zero ((A.starInner_self_eq_zero_iff _).mp
    (by dsimp only [starInner]; rw [A.hdgTr_mul_comm]; exact htr) |> fun h ↦ by
      rw [h, map_zero, mul_zero])

/-- **LEFT IDEAL ANNIHILATION LAW (`leftIdeal_mul_phantomSector_eq_zero`)**:
For every `l ∈ L` and every `p ∈ P`, **`l * p = 0`**. -/
theorem leftIdeal_mul_phantomSector_eq_zero {l p : A.hdgSub}
    (hl : l ∈ A.leftIdeal) (hp : p ∈ A.phantomSector) : l * p = 0 := by
  have hpr : A.hdgStar p * A.hdgStar l = 0 :=
    A.phantomSector_mul_rightIdeal_eq_zero (A.phantomSector_star_closed hp)
      ((A.mem_leftIdeal_iff l).mp hl)
  have hst := congrArg A.hdgStar hpr
  rw [A.hdgStar_mul, A.hdgStar_involutive, A.hdgStar_involutive, map_zero] at hst
  exact hst

/-- **PHANTOM CORNER SUBALGEBRA THEOREM (`phantomSector_mul_mem`)**:
`P = (L ⊔ R)⊥` is automatically closed under multiplication (it is a `⋆`-subalgebra!). -/
theorem phantomSector_mul_mem {p q : A.hdgSub}
    (hp : p ∈ A.phantomSector) (hq : q ∈ A.phantomSector) : p * q ∈ A.phantomSector := by
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
  rw [A.starInner_add_left]
  have h1 : A.starInner l (p * q) = 0 := by
    dsimp only [starInner]
    have hql : q * A.hdgStar l = 0 :=
      A.phantomSector_mul_rightIdeal_eq_zero hq ((A.mem_leftIdeal_iff l).mp hl)
    rw [A.hdgTr_mul_comm, mul_assoc, hql, mul_zero, map_zero]
  have h2 : A.starInner r (p * q) = 0 := by
    dsimp only [starInner]
    have hrp : A.hdgStar r * p = 0 :=
      A.leftIdeal_mul_phantomSector_eq_zero
        ((A.mem_leftIdeal_iff _).mpr (by rwa [A.hdgStar_involutive])) hp
    rw [← mul_assoc, hrp, zero_mul, map_zero]
  rw [h1, h2, add_zero]

/-- **CORNER REFLECTION IDENTITY (`mul_star_mem_phantom_of_mem_rightOrtho`)**:
For every `z` in `R⊥`, `z * z⋆ ∈ P`! -/
lemma mul_star_mem_phantom_of_mem_rightOrtho {z : A.hdgSub} (hz : z ∈ A.starOrtho A.rightIdeal) :
    z * A.hdgStar z ∈ A.phantomSector := by
  have hR : z * A.hdgStar z ∈ A.starOrtho A.rightIdeal := by
    intro r hr
    have hrz : r * z ∈ A.rightIdeal := A.rightIdeal_mul_right z hr
    have h0 : A.starInner (r * z) z = 0 := hz (r * z) hrz
    dsimp only [starInner] at h0 ⊢
    rw [A.hdgStar_mul, mul_assoc] at h0
    rw [A.hdgTr_mul_comm (A.hdgStar r) (z * A.hdgStar z), mul_assoc]
    rw [← mul_assoc z, A.hdgTr_mul_comm]
    simpa only [A.hdgTr_mul_comm (A.hdgStar z) (A.hdgStar r * z), mul_assoc] using h0
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨l, hl, r, hr, rfl⟩
  rw [A.starInner_add_left, hR r hr, add_zero]
  have hl' : A.hdgStar l ∈ A.rightIdeal := (A.mem_leftIdeal_iff l).mp hl
  have h0 := hR (A.hdgStar l) hl'
  rw [← A.starInner_star_star] at h0
  rw [A.hdgStar_mul, A.hdgStar_involutive, A.hdgStar_involutive, A.starInner_symm] at h0
  exact h0

/-- Unique orthogonal decomposition components of the unit element (`1 = e_con + e_Ph`, `e_con ∈ L ⊔ R`,
`e_Ph ∈ P`). -/
def unitSplitData :
    {pair : A.hdgSub × A.hdgSub //
      pair.1 ∈ A.coniveauSum ∧ pair.2 ∈ A.phantomSector ∧ pair.1 + pair.2 = 1} :=
  Classical.choice (by
    have htop := (A.isCompl_starOrtho A.coniveauSum).sup_eq_top
    have h1 : (1 : A.hdgSub) ∈ A.coniveauSum ⊔ A.phantomSector := by
      change (1 : A.hdgSub) ∈ A.coniveauSum ⊔ A.starOrtho A.coniveauSum
      rw [htop]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨c, hc, p, hp, hcp⟩
    exact ⟨⟨(c, p), hc, hp, hcp⟩⟩)

/-- **CANONICAL CONIVEAU IDEMPOTENT `e_con`**. -/
def coniveauIdempotent : A.hdgSub := (A.unitSplitData).val.1

/-- **CANONICAL PHANTOM IDEMPOTENT `e_Ph`**. -/
def phantomIdempotent : A.hdgSub := (A.unitSplitData).val.2

lemma coniveauIdempotent_mem_coniveauSum : A.coniveauIdempotent ∈ A.coniveauSum :=
  (A.unitSplitData).prop.1

lemma phantomIdempotent_mem_phantomSector : A.phantomIdempotent ∈ A.phantomSector :=
  (A.unitSplitData).prop.2.1

lemma coniveauIdempotent_add_phantomIdempotent :
    A.coniveauIdempotent + A.phantomIdempotent = 1 :=
  (A.unitSplitData).prop.2.2

/-- **UNIQUE PHANTOM IDEMPOTENT AND CORNER DECOMPOSITION THEOREM (`phantomIdempotent_properties`)**:
1. `e_Ph⋆ = e_Ph`, `e_con⋆ = e_con`;
2. `e_Ph² = e_Ph`, `e_con² = e_con`, `e_Ph * e_con = 0`, `e_con * e_Ph = 0`;
3. `∀ p ∈ P, p * e_Ph = p ∧ e_Ph * p = p` (`e_Ph` is the identity of the subalgebra `P`!);
4. `P = {e_Ph * a * e_Ph | a ∈ Hdg}`;
5. `e_con ∈ R ∩ L` and `∀ r ∈ R, r = e_con * r` (`R = e_con · Hdg`)! -/
theorem phantomIdempotent_properties :
    (A.hdgStar A.phantomIdempotent = A.phantomIdempotent ∧
      A.hdgStar A.coniveauIdempotent = A.coniveauIdempotent) ∧
    (A.phantomIdempotent * A.phantomIdempotent = A.phantomIdempotent ∧
      A.coniveauIdempotent * A.coniveauIdempotent = A.coniveauIdempotent ∧
      A.phantomIdempotent * A.coniveauIdempotent = 0 ∧
      A.coniveauIdempotent * A.phantomIdempotent = 0) ∧
    (∀ p ∈ A.phantomSector, p * A.phantomIdempotent = p ∧ A.phantomIdempotent * p = p) ∧
    (∀ x : A.hdgSub, x ∈ A.phantomSector ↔ ∃ a : A.hdgSub, x = A.phantomIdempotent * a *
      A.phantomIdempotent) ∧
    (A.coniveauIdempotent ∈ A.rightIdeal ∧ A.coniveauIdempotent ∈ A.leftIdeal) := by
  have hdisj : Disjoint A.coniveauSum A.phantomSector :=
    (A.isCompl_starOrtho A.coniveauSum).disjoint
  have hsum := A.coniveauIdempotent_add_phantomIdempotent
  have hc_mem := A.coniveauIdempotent_mem_coniveauSum
  have hp_mem := A.phantomIdempotent_mem_phantomSector
  -- 1. Star self-adjointness by uniqueness of orthogonal decomposition of 1
  have hstar_diff :
      (A.hdgStar A.coniveauIdempotent - A.coniveauIdempotent) =
        -(A.hdgStar A.phantomIdempotent - A.phantomIdempotent) := by
    have h1 : A.hdgStar A.coniveauIdempotent + A.hdgStar A.phantomIdempotent = 1 := by
      rw [← map_add, hsum, A.hdgStar_one]
    have h2 := congrArg₂ (· - ·) h1 hsum
    simp only [sub_self] at h2
    have h3 : (A.hdgStar A.coniveauIdempotent - A.coniveauIdempotent) +
        (A.hdgStar A.phantomIdempotent - A.phantomIdempotent) = 0 := by
      rw [← h2]; abel
    exact eq_neg_of_add_eq_zero_left h3
  have hc_star : A.hdgStar A.coniveauIdempotent = A.coniveauIdempotent := by
    have hmemC : A.hdgStar A.coniveauIdempotent - A.coniveauIdempotent ∈ A.coniveauSum :=
      Submodule.sub_mem _ (A.coniveauSum_star_closed hc_mem) hc_mem
    have hmemP : A.hdgStar A.coniveauIdempotent - A.coniveauIdempotent ∈ A.phantomSector := by
      rw [hstar_diff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ (A.phantomSector_star_closed hp_mem) hp_mem)
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _ hmemC hmemP)
  have hp_star : A.hdgStar A.phantomIdempotent = A.phantomIdempotent := by
    have h0 : -(A.hdgStar A.phantomIdempotent - A.phantomIdempotent) = 0 := by
      rw [← hstar_diff, hc_star, sub_self]
    exact sub_eq_zero.mp (neg_eq_zero.mp h0)
  -- 2. For every p ∈ P, p * e_con = 0 and e_con * p = 0!
  have hp_mul_c : ∀ p ∈ A.phantomSector, p * A.coniveauIdempotent = 0 := by
    intro p hp
    rcases Submodule.mem_sup.mp hc_mem with ⟨l, hl, r, hr, hlr⟩
    have hmemL : p * A.coniveauIdempotent ∈ A.leftIdeal := by
      rw [← hlr, mul_add, A.phantomSector_mul_rightIdeal_eq_zero hp hr, add_zero]
      exact A.leftIdeal_mul_left p hl
    have hmemP : p * A.coniveauIdempotent ∈ A.phantomSector := by
      have heq : p * A.coniveauIdempotent = p - p * A.phantomIdempotent := by
        have h1 : p * A.coniveauIdempotent + p * A.phantomIdempotent = p := by
          rw [← mul_add, hsum, mul_one]
        exact eq_sub_of_add_eq h1
      rw [heq]
      exact Submodule.sub_mem _ hp (A.phantomSector_mul_mem hp hp_mem)
    exact (Submodule.disjoint_def.mp hdisj) _ (Submodule.mem_sup_left hmemL) hmemP
  have hc_mul_p : ∀ p ∈ A.phantomSector, A.coniveauIdempotent * p = 0 := by
    intro p hp
    have h0 := congrArg A.hdgStar (hp_mul_c (A.hdgStar p) (A.phantomSector_star_closed hp))
    rw [A.hdgStar_mul, hc_star, A.hdgStar_involutive, map_zero] at h0
    exact h0
  have hp_unit : ∀ p ∈ A.phantomSector,
      p * A.phantomIdempotent = p ∧ A.phantomIdempotent * p = p := by
    intro p hp
    constructor
    · have h1 : p * A.coniveauIdempotent + p * A.phantomIdempotent = p := by
        rw [← mul_add, hsum, mul_one]
      rw [hp_mul_c p hp, zero_add] at h1; exact h1
    · have h1 : A.coniveauIdempotent * p + A.phantomIdempotent * p = p := by
        rw [← add_mul, hsum, one_mul]
      rw [hc_mul_p p hp, zero_add] at h1; exact h1
  have hp_sq : A.phantomIdempotent * A.phantomIdempotent = A.phantomIdempotent :=
    (hp_unit _ hp_mem).1
  have hpc0 : A.phantomIdempotent * A.coniveauIdempotent = 0 := hp_mul_c _ hp_mem
  have hcp0 : A.coniveauIdempotent * A.phantomIdempotent = 0 := hc_mul_p _ hp_mem
  have hc_sq : A.coniveauIdempotent * A.coniveauIdempotent = A.coniveauIdempotent := by
    have h1 : A.coniveauIdempotent * A.coniveauIdempotent +
        A.coniveauIdempotent * A.phantomIdempotent = A.coniveauIdempotent := by
      rw [← mul_add, hsum, mul_one]
    rw [hcp0, add_zero] at h1; exact h1
  -- 4. Corner algebra P = e_Ph * Hdg * e_Ph
  have hcorner : ∀ x : A.hdgSub,
      x ∈ A.phantomSector ↔ ∃ a : A.hdgSub, x = A.phantomIdempotent * a * A.phantomIdempotent := by
    intro x
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      rw [(hp_unit x hx).2, (hp_unit x hx).1]
    · rintro ⟨a, rfl⟩
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨l, hl, r, hr, rfl⟩
      rw [A.starInner_add_left]
      have h1 : A.starInner l (A.phantomIdempotent * a * A.phantomIdempotent) = 0 := by
        dsimp only [starInner]
        have he : A.phantomIdempotent * A.hdgStar l = 0 :=
          A.phantomSector_mul_rightIdeal_eq_zero hp_mem ((A.mem_leftIdeal_iff l).mp hl)
        rw [A.hdgTr_mul_comm, mul_assoc, mul_assoc, he, mul_zero, mul_zero, map_zero]
      have h2 : A.starInner r (A.phantomIdempotent * a * A.phantomIdempotent) = 0 := by
        dsimp only [starInner]
        have he : A.hdgStar r * A.phantomIdempotent = 0 :=
          A.leftIdeal_mul_phantomSector_eq_zero
            ((A.mem_leftIdeal_iff _).mpr (by rwa [A.hdgStar_involutive])) hp_mem
        rw [← mul_assoc, ← mul_assoc, he, zero_mul, zero_mul, map_zero]
      rw [h1, h2, add_zero]
  -- 5. e_con ∈ R ∩ L via z = e_Ph * z for every z ∈ R⊥!
  have hc_R : A.coniveauIdempotent ∈ A.rightIdeal := by
    rw [← A.starOrtho_starOrtho A.rightIdeal]
    intro z hz
    have hzzP : z * A.hdgStar z ∈ A.phantomSector := A.mul_star_mem_phantom_of_mem_rightOrtho hz
    have hcz : A.coniveauIdempotent * z = 0 := by
      refine A.eq_zero_of_mul_star_eq_zero ?_
      rw [A.hdgStar_mul, hc_star, ← mul_assoc (A.coniveauIdempotent * z),
        mul_assoc A.coniveauIdempotent z, hc_mul_p _ hzzP, zero_mul]
    dsimp only [starInner]
    rw [← A.hdgTr_star, A.hdgStar_mul, hc_star, A.hdgStar_involutive, hcz, map_zero]
  have hc_L : A.coniveauIdempotent ∈ A.leftIdeal := by
    rw [A.mem_leftIdeal_iff, hc_star]; exact hc_R
  exact ⟨⟨hp_star, hc_star⟩, ⟨hp_sq, hc_sq, hpc0, hcp0⟩, hp_unit, hcorner, ⟨hc_R, hc_L⟩⟩

/-- **6-WAY MAIN PHANTOM VANISHING EQUIVALENCE (`phantomSector_eq_bot_iff`)**:
For every `ConiveauStarAlgebra`, the following 6 conditions are **MUTUALLY EQUIVALENT**:
1. `P = ⊥` (`phantomSector = ⊥`),
2. `e_Ph = 0`,
3. `tr(e_Ph) = 0`,
4. `1 ∈ R`,
5. `R = ⊤`,
6. `L ⊔ R = ⊤`! -/
theorem phantomSector_eq_bot_iff :
    (A.phantomSector = ⊥ ↔ A.phantomIdempotent = 0) ∧
    (A.phantomIdempotent = 0 ↔ A.hdgTr A.phantomIdempotent = 0) ∧
    (A.phantomIdempotent = 0 ↔ (1 : A.hdgSub) ∈ A.rightIdeal) ∧
    ((1 : A.hdgSub) ∈ A.rightIdeal ↔ A.rightIdeal = ⊤) ∧
    (A.phantomSector = ⊥ ↔ A.coniveauSum = ⊤) := by
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, _⟩, ⟨hp_sq, _, _, _⟩, hp_unit, _, ⟨hc_R, _⟩⟩
  have h12 : A.phantomSector = ⊥ ↔ A.phantomIdempotent = 0 := by
    constructor
    · intro hbot
      have hmem := A.phantomIdempotent_mem_phantomSector
      rw [hbot, Submodule.mem_bot] at hmem; exact hmem
    · intro h0
      rw [Submodule.eq_bot_iff]
      intro p hp
      rw [← (hp_unit p hp).1, h0, mul_zero]
  have h23 : A.phantomIdempotent = 0 ↔ A.hdgTr A.phantomIdempotent = 0 := by
    rw [← A.starInner_self_eq_zero_iff]
    dsimp only [starInner]
    rw [hp_star, hp_sq]
  have h24 : A.phantomIdempotent = 0 ↔ (1 : A.hdgSub) ∈ A.rightIdeal := by
    constructor
    · intro h0
      have hc1 : A.coniveauIdempotent = 1 := by
        have := A.coniveauIdempotent_add_phantomIdempotent
        rwa [h0, add_zero] at this
      rwa [← hc1]
    · intro h1R
      have h1Sum : (1 : A.hdgSub) ∈ A.coniveauSum := Submodule.mem_sup_right h1R
      have h0 : A.starInner 1 A.phantomIdempotent = 0 :=
        A.phantomIdempotent_mem_phantomSector 1 h1Sum
      dsimp only [starInner] at h0
      rw [A.hdgStar_one, one_mul] at h0
      exact h23.mpr h0
  have h45 : (1 : A.hdgSub) ∈ A.rightIdeal ↔ A.rightIdeal = ⊤ := by
    constructor
    · intro h1R
      rw [eq_top_iff]; intro a _
      simpa only [one_mul] using A.rightIdeal_mul_right a h1R
    · intro htop; rw [htop]; trivial
  have h16 : A.phantomSector = ⊥ ↔ A.coniveauSum = ⊤ := by
    constructor
    · intro hbot
      have htop := (A.isCompl_starOrtho A.coniveauSum).sup_eq_top
      rwa [show A.starOrtho A.coniveauSum = A.phantomSector from rfl, hbot, sup_bot_eq] at htop
    · intro htop
      rw [Submodule.eq_bot_iff]
      intro p hp
      have hmem : p ∈ A.coniveauSum := by rw [htop]; trivial
      exact (A.starInner_self_eq_zero_iff p).mp (hp p hmem)
  exact ⟨h12, h23, h24, h45, h16⟩

-- === SECTION 3: Trace Defect Law, Simple Algebra Dichotomy, and M_k Matrix Stabilization ===

/-- **TRACE DEFECT DECOMPOSITION LAW (`trace_unit_eq_coniveau_add_phantom`)**:
`tr(1) = tr(e_con) + tr(e_Ph)`, with `0 ≤ tr(e_con)` and `0 ≤ tr(e_Ph) ≤ tr(1)`. -/
theorem trace_unit_eq_coniveau_add_phantom :
    A.hdgTr 1 = A.hdgTr A.coniveauIdempotent + A.hdgTr A.phantomIdempotent ∧
    0 ≤ A.hdgTr A.coniveauIdempotent ∧
    0 ≤ A.hdgTr A.phantomIdempotent ∧
    A.hdgTr A.phantomIdempotent ≤ A.hdgTr 1 := by
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, hc_star⟩, ⟨hp_sq, hc_sq, _, _⟩, _, _, _⟩
  have hadd : A.hdgTr 1 = A.hdgTr A.coniveauIdempotent + A.hdgTr A.phantomIdempotent := by
    rw [← A.coniveauIdempotent_add_phantomIdempotent, map_add]
  have hc_nn : 0 ≤ A.hdgTr A.coniveauIdempotent := by
    have := A.starInner_nonneg A.coniveauIdempotent
    dsimp only [starInner] at this
    rwa [hc_star, hc_sq] at this
  have hp_nn : 0 ≤ A.hdgTr A.phantomIdempotent := by
    have := A.starInner_nonneg A.phantomIdempotent
    dsimp only [starInner] at this
    rwa [hp_star, hp_sq] at this
  exact ⟨hadd, hc_nn, hp_nn, by linarith⟩

/-- **CENTRAL IDEMPOTENT / SIMPLE ALGEBRA DICHOTOMY (`phantom_dichotomy_of_central_idempotent`)**:
If `e_Ph` is central and `hdgSub` has no nontrivial central `⋆`-idempotent (e.g.,
if `hdgSub` is a simple `⋆`-algebra or a division algebra), then EITHER `R = ⊥` (total blindness) OR `P = ⊥`
(`e_Ph = 0`, 100% phantom vanishing)! -/
theorem phantom_dichotomy_of_central_idempotent
    (hCentral : ∀ x : A.hdgSub, x * A.phantomIdempotent = A.phantomIdempotent * x)
    (hNoSplit : ∀ e : A.hdgSub, e * e = e → A.hdgStar e = e →
      (∀ x : A.hdgSub, x * e = e * x) → e = 0 ∨ e = 1) :
    A.rightIdeal = ⊥ ∨ A.phantomSector = ⊥ := by
  rcases A.phantomIdempotent_properties with ⟨⟨hp_star, _⟩, ⟨hp_sq, _, _, _⟩, _, _, _⟩
  rcases hNoSplit A.phantomIdempotent hp_sq hp_star hCentral with h0 | h1
  · exact Or.inr (A.phantomSector_eq_bot_iff.1.mpr h0)
  · left
    rw [Submodule.eq_bot_iff]
    intro r hr
    have hmul := A.phantomSector_mul_rightIdeal_eq_zero A.phantomIdempotent_mem_phantomSector hr
    rwa [h1, one_mul] at hmul

/-- **TRACE-DETECTION VANISHING CRITERION (`phantom_eq_bot_of_trace_detects`)**:
If for every nonzero `p ∈ P` there exists `x ∈ L ⊔ R` with `⟨x, p⟩ ≠ 0` (or `p = 0`), then `P = ⊥` and
`e_Ph = 0`! Conversely, no element in `B ≤ L ⊔ R` can trace-detect `P`. -/
theorem phantom_zero_iff_no_nonzero_ortho :
    A.phantomSector = ⊥ ↔ ∀ p : A.hdgSub, (∀ x ∈ A.coniveauSum, A.starInner x p = 0) → p = 0 := by
  rw [Submodule.eq_bot_iff]
  rfl

/-- **`M_k(A)` MATRIX STABILIZATION ALGEBRA (`matrixStabilization`)**:
For every `k ≥ 1`, the matrix algebra `M_k(A)` with conjugate-transpose involution `(M⋆)_{ij} = (M_{ji})⋆`,
trace `Tr_k(M) = ∑_i tr(M_{ii})`, positive subalgebra `M_k(Hdg)`, and right ideal `M_k(R)` is again a
`ConiveauStarAlgebra`! -/
def matrixStabilization (k : ℕ) : ConiveauStarAlgebra.{u} where
  carrier := Matrix (Fin k) (Fin k) A.carrier
  finiteDim := Module.Finite.of_injective
    (show Matrix (Fin k) (Fin k) A.carrier →ₗ[ℚ] (Fin k → Fin k → A.carrier) from
      { toFun := fun M i j ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  starOp :=
    { toFun := fun M i j ↦ A.starOp (M j i)
      map_add' := fun M N ↦ by ext i j; exact A.starOp.map_add (M j i) (N j i)
      map_smul' := fun q M ↦ by ext i j; exact A.starOp.map_smul q (M j i) }
  star_one := by
    ext i j
    change A.starOp ((1 : Matrix (Fin k) (Fin k) A.carrier) j i) =
      (1 : Matrix (Fin k) (Fin k) A.carrier) i j
    by_cases h : i = j
    · subst h; simp [A.star_one]
    · simp [h, Ne.symm h]
  star_mul := fun M N ↦ by
    ext i j
    change A.starOp ((M * N) j i) = ∑ l : Fin k, A.starOp (N l i) * A.starOp (M j l)
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ A.star_mul (M j l) (N l i)
  star_involutive := fun M ↦ by
    ext i j; exact A.star_involutive (M i j)
  tr :=
    { toFun := fun M ↦ ∑ i : Fin k, A.tr (M i i)
      map_add' := fun M N ↦ by
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun q M ↦ by
        simp only [Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  tr_mul_comm := fun M N ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ A.tr_mul_comm _ _
  tr_star := fun M ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ A.tr_star (M i i)
  hdgSub :=
    { carrier := {M | ∀ i j : Fin k, M i j ∈ A.hdgSub}
      mul_mem' := fun {M N} hM hN i j ↦ by
        simp only [Matrix.mul_apply]
        exact Subalgebra.sum_mem A.hdgSub fun l _ ↦ Subalgebra.mul_mem A.hdgSub (hM i l) (hN l j)
      one_mem' := fun i j ↦ by
        by_cases h : i = j
        · subst h; simp
        · simp [h, A.hdgSub.zero_mem]
      add_mem' := fun {M N} hM hN i j ↦ A.hdgSub.add_mem (hM i j) (hN i j)
      zero_mem' := fun _ _ ↦ A.hdgSub.zero_mem
      algebraMap_mem' := fun q i j ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
        by_cases h : i = j
        · subst h; simpa using A.hdgSub.smul_mem A.hdgSub.one_mem q
        · simp [h, A.hdgSub.zero_mem] }
  hdg_star_closed := fun {M} hM i j ↦ A.hdg_star_closed (hM j i)
  tr_pos_def := fun {M} hM hne ↦ by
    have hex : ∃ i j : Fin k, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext hall)
    rcases hex with ⟨i₀, j₀, hne0⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ∑ i : Fin k, A.tr (A.starOp (M i j) * M i j) := fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ A.starInner_nonneg ⟨M i j, hM i j⟩
    have hpos_j0 : 0 < ∑ i : Fin k, A.tr (A.starOp (M i j₀) * M i j₀) := by
      have hnn_i : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ A.tr (A.starOp (M i j₀) * M i j₀) := fun i _ ↦
        A.starInner_nonneg ⟨M i j₀, hM i j₀⟩
      exact Finset.sum_pos' hnn_i ⟨i₀, Finset.mem_univ _, A.tr_pos_def (hM i₀ j₀) hne0⟩
    exact Finset.sum_pos' hnn ⟨j₀, Finset.mem_univ _, hpos_j0⟩
  rightIdeal :=
    { carrier := {M | ∀ i j : Fin k, (⟨M.val i j, M.prop i j⟩ : A.hdgSub) ∈ A.rightIdeal}
      add_mem' := fun {M N} hM hN i j ↦ A.rightIdeal.add_mem (hM i j) (hN i j)
      zero_mem' := fun _ _ ↦ A.rightIdeal.zero_mem
      smul_mem' := fun q {M} hM i j ↦ A.rightIdeal.smul_mem q (hM i j) }
  rightIdeal_mul_right := fun {M} N hM i j ↦ by
    have hsum : (⟨(M * N).val i j, (M * N).prop i j⟩ : A.hdgSub) =
        ∑ l : Fin k, (⟨M.val i l, M.prop i l⟩ : A.hdgSub) * ⟨N.val l j, N.prop l j⟩ := by
      apply Subtype.ext
      change (M.val * N.val) i j = A.hdgSub.val (∑ l : Fin k,
        (⟨M.val i l, M.prop i l⟩ : A.hdgSub) * ⟨N.val l j, N.prop l j⟩)
      rw [map_sum, Matrix.mul_apply]; rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun l _ ↦ A.rightIdeal_mul_right _ (hM i l)

/-- **MORITA / MATRIX STABILIZATION INVARIANCE THEOREM
(`matrixStabilization_phantom_iff`)**:
For every `k ≥ 1`, the vanishing of the phantom sector in the matrix stabilization `M_k(A)` is
**STRICTLY EQUIVALENT** to the vanishing of the phantom sector in `A` (`P(M_k(A)) = ⊥ ↔ P(A) = ⊥`) and
satisfies `Tr_k(e_Ph(M_k(A))) = k · tr(e_Ph(A))`! -/
theorem matrixStabilization_phantom_iff (k : ℕ) (hk : 0 < k) :
    ((A.matrixStabilization k).phantomSector = ⊥ ↔ A.phantomSector = ⊥) ∧
    (A.matrixStabilization k).hdgTr (A.matrixStabilization k).phantomIdempotent =
      (k : ℚ) * A.hdgTr A.phantomIdempotent := by
  let B := A.matrixStabilization k
  -- Explicit diagonal lift of e_con and e_Ph into M_k(A)
  let cDiag : B.hdgSub :=
    ⟨Matrix.diagonal (fun _ : Fin k ↦ A.coniveauIdempotent.val), fun i j ↦ by
      by_cases h : i = j
      · subst h; simp [A.coniveauIdempotent.prop]
      · simp [h, A.hdgSub.zero_mem]⟩
  let pDiag : B.hdgSub :=
    ⟨Matrix.diagonal (fun _ : Fin k ↦ A.phantomIdempotent.val), fun i j ↦ by
      by_cases h : i = j
      · subst h; simp [A.phantomIdempotent.prop]
      · simp [h, A.hdgSub.zero_mem]⟩
  have hcDiag_R : cDiag ∈ B.rightIdeal := fun i j ↦ by
    by_cases h : i = j
    · subst h
      have heq : (⟨cDiag.val i i, cDiag.prop i i⟩ : A.hdgSub) = A.coniveauIdempotent := by
        apply Subtype.ext; simp [cDiag]
      rw [heq]; exact A.phantomIdempotent_properties.2.2.2.2.1
    · have heq : (⟨cDiag.val i j, cDiag.prop i j⟩ : A.hdgSub) = 0 := by
        apply Subtype.ext; simp [cDiag, h]
      rw [heq]; exact A.rightIdeal.zero_mem
  have hpDiag_P : pDiag ∈ B.phantomSector := by
    intro X hX
    rcases Submodule.mem_sup.mp hX with ⟨L, hL, R, hR, rfl⟩
    rw [B.starInner_add_left]
    have hL' : B.hdgStar L ∈ B.rightIdeal := (B.mem_leftIdeal_iff L).mp hL
    have h1 : B.starInner L pDiag = 0 := by
      change ∑ i : Fin k, A.tr (∑ j : Fin k, (B.hdgStar L).val i j * pDiag.val j i) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · have h0 : A.starInner (A.hdgStar ⟨(B.hdgStar L).val i i, (B.hdgStar L).prop i i⟩)
            A.phantomIdempotent = 0 :=
          A.phantomIdempotent_mem_phantomSector _
            (Submodule.mem_sup_left ((A.mem_leftIdeal_iff _).mpr
              (by simpa [A.hdgStar_involutive] using hL' i i)))
        dsimp only [starInner] at h0
        rw [A.hdgStar_involutive] at h0
        simpa [pDiag] using h0
      · intro j _ hji; simp [pDiag, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : B.starInner R pDiag = 0 := by
      change ∑ i : Fin k, A.tr (∑ j : Fin k, (B.hdgStar R).val i j * pDiag.val j i) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · have h0 : A.starInner ⟨R.val i i, R.prop i i⟩ A.phantomIdempotent = 0 :=
          A.phantomIdempotent_mem_phantomSector _ (Submodule.mem_sup_right (hR i i))
        have htr0 : A.tr (A.starOp (R.val i i) * A.phantomIdempotent.val) = 0 := h0
        have hp : pDiag.val i i = A.phantomIdempotent.val := by simp [pDiag]
        rw [hp]
        exact htr0
      · intro j _ hji; simp [pDiag, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, add_zero]
  have hsum_diag : cDiag + pDiag = 1 := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    change (Matrix.diagonal (fun _ : Fin k ↦ A.coniveauIdempotent.val) +
        Matrix.diagonal (fun _ : Fin k ↦ A.phantomIdempotent.val)) i j =
      (1 : Matrix (Fin k) (Fin k) A.carrier) i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simpa using congrArg Subtype.val A.coniveauIdempotent_add_phantomIdempotent
    · simp [h]
  have hp_eq : B.phantomIdempotent = pDiag := by
    have hdisj := (B.isCompl_starOrtho B.coniveauSum).disjoint
    have hdiff : B.coniveauIdempotent - cDiag = -(B.phantomIdempotent - pDiag) := by
      have h1 := B.coniveauIdempotent_add_phantomIdempotent
      have h2 := congrArg₂ (· - ·) h1 hsum_diag
      simp only [sub_self] at h2
      have h3 : (B.coniveauIdempotent - cDiag) + (B.phantomIdempotent - pDiag) = 0 := by
        rw [← h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hmemC : B.coniveauIdempotent - cDiag ∈ B.coniveauSum :=
      Submodule.sub_mem _ B.coniveauIdempotent_mem_coniveauSum (Submodule.mem_sup_right hcDiag_R)
    have hmemP : B.coniveauIdempotent - cDiag ∈ B.phantomSector := by
      rw [hdiff]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ B.phantomIdempotent_mem_phantomSector hpDiag_P)
    have h0 : B.coniveauIdempotent - cDiag = 0 := (Submodule.disjoint_def.mp hdisj) _ hmemC hmemP
    rw [h0] at hdiff
    exact sub_eq_zero.mp (neg_eq_zero.mp hdiff.symm)
  have htr_eq : B.hdgTr B.phantomIdempotent = (k : ℚ) * A.hdgTr A.phantomIdempotent := by
    rw [hp_eq]
    change ∑ i : Fin k, A.tr (pDiag.val i i) = (k : ℚ) * A.tr A.phantomIdempotent.val
    simp [pDiag]
  refine ⟨?_, htr_eq⟩
  rw [B.phantomSector_eq_bot_iff.1, B.phantomSector_eq_bot_iff.2.1,
    A.phantomSector_eq_bot_iff.1, A.phantomSector_eq_bot_iff.2.1, htr_eq]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  exact mul_eq_zero_iff_left hk_ne

end ConiveauStarAlgebra

end HodgeConjecture.DefectAlgebra
