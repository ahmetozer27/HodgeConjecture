/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.DefectAlgebra.ConiveauStarAlgebra
public import HodgeConjecture.Research.SixfoldSecantTransferAndPhantomBridge

/-!
# Phase 41B-2: Geometric Instance of `ConiveauStarAlgebra` on the Official Clay Target and Pfister Lifting

Without adding **any new `structure` or spurious axioms**, this module directly connects the abstract
`ConiveauStarAlgebra` theory built in `HodgeConjecture/DefectAlgebra/ConiveauStarAlgebra.lean` to genuine
smooth projective `2m`-folds (`X^{2m} / Spec ℂ`) over the official zero-free-field Clay Millennium Hodge
target (`ClayMillenniumHodgeConjecture`) and to the Weil `Phantom₄` bridge of Phase 40B
(`0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`):

1. **Section 1 — Unconditional Construction of `ConiveauStarAlgebra` on `primitiveMiddleHodgeSubspace e`**:
   - Using the positive-definite Hodge–Riemann orthogonal basis (`primitiveMiddleHodgeOrthoBasisData`),
     the Poincaré adjoint `primHodgeAdjoint`, positive-definite Hodge–Riemann trace `primHodgeTrace`,
     and right-supported coniveau-1 right ideal `primConiveauRightIdeal` are defined on
     `End_ℚ(P^{2m}(X) ∩ Hdg^m(X))` to unconditionally construct
     `geometricConiveauStarAlgebra e : ConiveauStarAlgebra`.

2. **Section 2 — Exact Equivalences to the Official Clay Target & Phase 40B `Phantom₄` Bridge**:
   - `geometric_phantom_idempotent_eq_zero_iff`: For every irreducible `2m`-fold (`m ≥ 2`):
     `P(X, e) = ⊥ ↔ e_Ph(X, e) = 0 ↔ tr(e_Ph(X, e)) = 0 ↔ Phantom_{2m}(X, e) = ⊥ ↔
      (Π_{Phantom}(e))_* = 0 ↔ HasRightConiveauOneHodgeProjector (m := m) e`!
   - `fourfold_clayHodge_of_geometric_phantomIdempotent_zero`: For `m = 2` (4-folds),
     `e_Ph(X, e) = 0 → SatisfiesClayHodgeConjecture 4 toSpecX`!
   - `geometric_matrixStabilization_phantom_iff`: For every `k ≥ 1`, under matrix stabilization `M_k(A(X, e))`,
     `P(M_k(A(X, e))) = ⊥ ↔ Phantom_{2m}(X, e) = ⊥`!
   - `fourfold_weil_phantomIdempotent_zero_bridge`: Direct bridge from the transferred secant `ch₃` condition
     of Phase 40B to `(geometricConiveauStarAlgebra emb).phantomIdempotent = 0`.

3. **Section 3 — Pfister–Hamilton `4 × 4` Unitary Stabilization over Arbitrary `K = ℚ(√(-d))`**:
   - `hamilton4x4Matrix_hermitian_scale` and `exists_hamilton4x4_unitary_lift_all_fields`:
     For **every** `d ∈ ℚ` (all fields `K = ℚ(√(-d))`!) and **every** `δ > 0`, an explicit rational unitary
     lifting matrix in `M_4(K)` satisfying `H^* H = H H^* = δ · I₄`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix

universe u

-- === SECTION 1: Unconditional Construction of ConiveauStarAlgebra on P^{2m}(X) ∩ Hdg^m(X) ===

section GeometricConiveauStarInstance

variable {X : Scheme.{u}} {m : ℕ} {toSpecX : X ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]

/-- `V = P^{2m}(X) ∩ Hdg^m(X)` sonlu boyutludur. -/
private lemma finite_primHodge (e : ProjectiveEmbedding toSpecX) :
    Module.Finite ℚ (primitiveMiddleHodgeSubspace (m := m) e) := by
  have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX))
      (2 * m)) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2 * m) (toSpecC := toSpecX) (2 * m)
  exact Module.Finite.of_injective (primitiveMiddleHodgeSubspace (m := m) e).subtype
    Subtype.val_injective

/-- Chosen positive-definite orthogonal basis dimension `n`. -/
def primBasisDim (e : ProjectiveEmbedding toSpecX) : ℕ :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose

/-- Chosen positive-definite orthogonal basis `b : Fin n → V`. -/
def primBasisVec (e : ProjectiveEmbedding toSpecX) :
    Fin (primBasisDim (m := m) e) → primitiveMiddleHodgeSubspace (m := m) e :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose

private lemma primBasis_ne_zero (e : ProjectiveEmbedding toSpecX)
    (i : Fin (primBasisDim (m := m) e)) : primBasisVec (m := m) e i ≠ 0 :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose_spec.1 i

private lemma primBasis_ortho (e : ProjectiveEmbedding toSpecX)
    {i j : Fin (primBasisDim (m := m) e)} (hij : i ≠ j) :
    primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
      (primBasisVec (m := m) e j) = 0 :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose_spec.2.1 i j hij

private lemma primBasis_expand (e : ProjectiveEmbedding toSpecX)
    (v : primitiveMiddleHodgeSubspace (m := m) e) :
    v = ∑ i : Fin (primBasisDim (m := m) e),
      (primitiveMiddleHodgePosForm (m := m) e v (primBasisVec (m := m) e i) /
        primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
          (primBasisVec (m := m) e i)) • primBasisVec (m := m) e i :=
  (primitiveMiddleHodgeOrthoBasisData (m := m) e).choose_spec.choose_spec.2.2 v

private lemma primBasis_norm_pos (e : ProjectiveEmbedding toSpecX)
    (i : Fin (primBasisDim (m := m) e)) :
    0 < primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
      (primBasisVec (m := m) e i) :=
  primitiveMiddleHodgePosForm_pos (m := m) e (primBasisVec (m := m) e i)
    (primBasis_ne_zero (m := m) e i)

/-- **POINCARÉ / HODGE–RIEMANN ADJOINT (`primHodgeAdjoint`)**:
`f⋆(v) := ∑_i (B(v, f(b_i)) / B(b_i, b_i)) • b_i`. -/
def primHodgeAdjoint (e : ProjectiveEmbedding toSpecX) :
    Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) →ₗ[ℚ]
      Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) where
  toFun f :=
    { toFun := fun v ↦
        ∑ i : Fin (primBasisDim (m := m) e),
          (primitiveMiddleHodgePosForm (m := m) e v (f (primBasisVec (m := m) e i)) /
            primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
              (primBasisVec (m := m) e i)) • primBasisVec (m := m) e i
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, LinearMap.add_apply, add_div, add_smul]
      map_smul' := fun q v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul] }
  map_add' f g := by
    apply LinearMap.ext; intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, add_div, add_smul]
  map_smul' q f := by
    apply LinearMap.ext; intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc, mul_smul]

private lemma primHodgeAdjoint_spec (e : ProjectiveEmbedding toSpecX)
    (f : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e))
    (u v : primitiveMiddleHodgeSubspace (m := m) e) :
    primitiveMiddleHodgePosForm (m := m) e (f u) v =
      primitiveMiddleHodgePosForm (m := m) e u (primHodgeAdjoint (m := m) e f v) := by
  let B := primitiveMiddleHodgePosForm (m := m) e
  let b := primBasisVec (m := m) e
  have h1 : B (f u) v =
      ∑ i : Fin (primBasisDim (m := m) e),
        (B u (b i) / B (b i) (b i)) * B (f (b i)) v := by
    conv_lhs => rw [primBasis_expand (m := m) e u]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : B u (primHodgeAdjoint (m := m) e f v) =
      ∑ i : Fin (primBasisDim (m := m) e),
        (B v (f (b i)) / B (b i) (b i)) * B u (b i) := by
    dsimp only [primHodgeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [primitiveMiddleHodgePosForm_symm (m := m) e (f (b i)) v]
  ring

private lemma primHodge_eq_of_posForm (e : ProjectiveEmbedding toSpecX)
    {u v : primitiveMiddleHodgeSubspace (m := m) e}
    (h : ∀ w : primitiveMiddleHodgeSubspace (m := m) e,
      primitiveMiddleHodgePosForm (m := m) e w u =
      primitiveMiddleHodgePosForm (m := m) e w v) : u = v := by
  by_contra hne
  have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := primitiveMiddleHodgePosForm_pos (m := m) e (u - v) hdiff
  have h0 : primitiveMiddleHodgePosForm (m := m) e (u - v) (u - v) = 0 := by
    rw [map_sub, h (u - v), sub_self]
  linarith

/-- **POSITIVE-DEFINITE HODGE–RIEMANN TRACE (`primHodgeTrace`)**:
`tr(f) := ∑_i B(f(b_i), b_i) / B(b_i, b_i)`. -/
def primHodgeTrace (e : ProjectiveEmbedding toSpecX) :
    Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e) →ₗ[ℚ] ℚ where
  toFun f :=
    ∑ i : Fin (primBasisDim (m := m) e),
      primitiveMiddleHodgePosForm (m := m) e (f (primBasisVec (m := m) e i))
        (primBasisVec (m := m) e i) /
      primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
        (primBasisVec (m := m) e i)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.add_apply, map_add, LinearMap.add_apply, add_div]
  map_smul' q f := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Right-supported coniveau-1 right ideal
`R(X, e) := {f ∈ End(V) | range f ≤ coniveauOnePrimitiveHodge}`. -/
def primConiveauRightIdeal (e : ProjectiveEmbedding toSpecX) :
    Submodule ℚ (⊤ : Subalgebra ℚ (Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e))) where
  carrier := {f | ∀ v : primitiveMiddleHodgeSubspace (m := m) e,
    f.val v ∈ coniveauOnePrimitiveHodge (m := m) e}
  add_mem' := fun {_ _} hf hg v ↦ Submodule.add_mem _ (hf v) (hg v)
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  smul_mem' := fun q {_} hf v ↦ Submodule.smul_mem _ q (hf v)

/-- **UNCONDITIONAL `ConiveauStarAlgebra` INSTANCE ON THE OFFICIAL CLAY TARGET
(`geometricConiveauStarAlgebra`)**:
For every smooth projective `2m`-fold `X / Spec ℂ` and embedding `e : ProjectiveEmbedding toSpecX`,
the genuine geometric `ConiveauStarAlgebra` structure on `End_ℚ(P^{2m}(X) ∩ Hdg^m(X))`! -/
def geometricConiveauStarAlgebra (e : ProjectiveEmbedding toSpecX) : ConiveauStarAlgebra.{u} where
  carrier := Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)
  finiteDim := by
    have _ := finite_primHodge (m := m) e
    infer_instance
  starOp := primHodgeAdjoint (m := m) e
  star_one := by
    apply LinearMap.ext; intro v
    refine primHodge_eq_of_posForm (m := m) e fun w ↦ ?_
    rw [← primHodgeAdjoint_spec (m := m) e 1 w v]; rfl
  star_mul := fun f g ↦ by
    apply LinearMap.ext; intro v
    refine primHodge_eq_of_posForm (m := m) e fun w ↦ ?_
    rw [← primHodgeAdjoint_spec (m := m) e (f * g) w v]
    change primitiveMiddleHodgePosForm (m := m) e (f (g w)) v =
      primitiveMiddleHodgePosForm (m := m) e w
        (primHodgeAdjoint (m := m) e g (primHodgeAdjoint (m := m) e f v))
    rw [primHodgeAdjoint_spec (m := m) e f (g w) v,
      primHodgeAdjoint_spec (m := m) e g w (primHodgeAdjoint (m := m) e f v)]
  star_involutive := fun f ↦ by
    apply LinearMap.ext; intro v
    refine primHodge_eq_of_posForm (m := m) e fun w ↦ ?_
    rw [← primHodgeAdjoint_spec (m := m) e (primHodgeAdjoint (m := m) e f) w v,
      primitiveMiddleHodgePosForm_symm (m := m) e _ v,
      ← primHodgeAdjoint_spec (m := m) e f v w,
      primitiveMiddleHodgePosForm_symm (m := m) e (f v) w]
  tr := primHodgeTrace (m := m) e
  tr_mul_comm := fun f g ↦ by
    let B := primitiveMiddleHodgePosForm (m := m) e
    let b := primBasisVec (m := m) e
    have hexp : ∀ h₁ h₂ : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e),
        primHodgeTrace (m := m) e (h₁ * h₂) =
          ∑ i : Fin (primBasisDim (m := m) e), ∑ j : Fin (primBasisDim (m := m) e),
            (B (h₂ (b i)) (b j) * B (h₁ (b j)) (b i)) / (B (b j) (b j) * B (b i) (b i)) := by
      intro h₁ h₂
      dsimp only [primHodgeTrace, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change B (h₁ (h₂ (b i))) (b i) / B (b i) (b i) = _
      conv_lhs => rw [primBasis_expand (m := m) e (h₂ (b i))]
      rw [map_sum, map_sum, LinearMap.sum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hexp f g, hexp g f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  tr_star := fun f ↦ by
    dsimp only [primHodgeTrace, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [primitiveMiddleHodgePosForm_symm (m := m) e _ (primBasisVec (m := m) e i),
      ← primHodgeAdjoint_spec (m := m) e f]
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun {f} _ hfne ↦ by
    let B := primitiveMiddleHodgePosForm (m := m) e
    let b := primBasisVec (m := m) e
    have hex : ∃ i : Fin (primBasisDim (m := m) e), f (b i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfne
      apply LinearMap.ext; intro v
      conv_lhs => rw [primBasis_expand (m := m) e v]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hall i, smul_zero]
    rcases hex with ⟨i₀, hi₀⟩
    dsimp only [primHodgeTrace, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ i : Fin (primBasisDim (m := m) e),
        primitiveMiddleHodgePosForm (m := m) e
          ((primHodgeAdjoint (m := m) e f * f) (primBasisVec (m := m) e i))
          (primBasisVec (m := m) e i) /
          primitiveMiddleHodgePosForm (m := m) e (primBasisVec (m := m) e i)
            (primBasisVec (m := m) e i) =
          B (f (b i)) (f (b i)) / B (b i) (b i) := fun i ↦ by
      change B (primHodgeAdjoint (m := m) e f (f (b i))) (b i) / B (b i) (b i) = _
      rw [primitiveMiddleHodgePosForm_symm (m := m) e _ (b i),
        ← primHodgeAdjoint_spec (m := m) e f (b i) (f (b i)),
        primitiveMiddleHodgePosForm_symm (m := m) e (f (b i)) (f (b i))]
    simp_rw [hterm]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (primBasisDim (m := m) e))),
        0 ≤ B (f (b i)) (f (b i)) / B (b i) (b i) := fun i _ ↦ by
      have hden := primBasis_norm_pos (m := m) e i
      by_cases hfi : f (b i) = 0
      · rw [hfi, map_zero, zero_div]
      · exact le_of_lt (div_pos (primitiveMiddleHodgePosForm_pos (m := m) e _ hfi) hden)
    exact Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ _,
      div_pos (primitiveMiddleHodgePosForm_pos (m := m) e _ hi₀) (primBasis_norm_pos (m := m) e i₀)⟩
  rightIdeal := primConiveauRightIdeal (m := m) e
  rightIdeal_mul_right := fun {f} g hf v ↦ hf (g.val v)

-- === SECTION 2: Exact Equivalences to the Official Clay Target and Phase 40B Phantom₄ Bridge ===

/-- **EXACT PHANTOM IDEMPOTENT EQUIVALENCE WITH THE OFFICIAL CLAY TARGET
(`geometric_phantom_idempotent_eq_zero_iff`)**:
For every irreducible smooth projective `2m`-fold `X / Spec ℂ` (`m ≥ 2`) and `e`,
on `A := geometricConiveauStarAlgebra e`:
1. `A.phantomSector = ⊥ ↔ A.phantomIdempotent = 0 ↔ A.hdgTr A.phantomIdempotent = 0`,
2. `A.phantomSector = ⊥ ↔ primitivePhantomSubspace (m := m) e = ⊥`,
3. `A.phantomSector = ⊥ ↔ (Π_{Phantom}(e))_* = 0`,
4. `A.phantomSector = ⊥ ↔ HasRightConiveauOneHodgeProjector (m := m) e`! -/
theorem geometric_phantom_idempotent_eq_zero_iff (hm : 2 ≤ m) [IrreducibleSpace X]
    (e : ProjectiveEmbedding toSpecX) :
    let A := geometricConiveauStarAlgebra (m := m) e
    (A.phantomSector = ⊥ ↔ A.phantomIdempotent = 0) ∧
    (A.phantomIdempotent = 0 ↔ A.hdgTr A.phantomIdempotent = 0) ∧
    (A.phantomSector = ⊥ ↔ primitivePhantomSubspace (m := m) e = ⊥) ∧
    (A.phantomSector = ⊥ ↔
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0) ∧
    (A.phantomSector = ⊥ ↔ HasRightConiveauOneHodgeProjector (m := m) e) := by
  intro A
  have hA := A.phantomSector_eq_bot_iff
  have h1_mem : (1 : A.hdgSub) ∈ A.rightIdeal ↔ coniveauOnePrimitiveHodge (m := m) e = ⊤ := by
    change (∀ v : primitiveMiddleHodgeSubspace (m := m) e,
      (1 : Module.End ℚ (primitiveMiddleHodgeSubspace (m := m) e)) v ∈
        coniveauOnePrimitiveHodge (m := m) e) ↔ _
    rw [eq_top_iff]
    constructor
    · intro h v _; exact h v
    · intro h v; exact h trivial
  have hcompl := isCompl_coniveauOnePrimitiveHodge_phantom (m := m) hm e
  have hcon_iff_ph : coniveauOnePrimitiveHodge (m := m) e = ⊤ ↔
      primitivePhantomSubspace (m := m) e = ⊥ := by
    constructor
    · intro htop
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hmem : v ∈ coniveauOnePrimitiveHodge (m := m) e := by rw [htop]; trivial
      exact (Submodule.disjoint_def.mp hcompl.disjoint) v hmem hv
    · intro hbot
      have hsup := hcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
  have hP_iff_ph : A.phantomSector = ⊥ ↔ primitivePhantomSubspace (m := m) e = ⊥ := by
    rw [hA.1, hA.2.2.1, h1_mem, hcon_iff_ph]
  have hbot_iff_sub : primitivePhantomSubspace (m := m) e = ⊥ ↔
      Subsingleton (primitivePhantomSubspace (m := m) e) := by
    constructor
    · intro hbot
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
      rw [hbot, Submodule.mem_bot] at hx hy
      change x = y; rw [hx, hy]
    · intro hsub
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h0 : (⟨v, hv⟩ : primitivePhantomSubspace (m := m) e) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val h0
  have hEq := hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero (m := m) hm e
  have hP_iff_proj : A.phantomSector = ⊥ ↔
      correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega : 2 * m ≤ 2 * (2 * m))
        (primitivePhantomProjector (m := m) e) = 0 := by
    rw [hP_iff_ph, hbot_iff_sub, ← hEq.2]
  have hP_iff_right : A.phantomSector = ⊥ ↔ HasRightConiveauOneHodgeProjector (m := m) e := by
    rw [hP_iff_proj, ← hEq.1]
  exact ⟨hA.1, hA.2.1, hP_iff_ph, hP_iff_proj, hP_iff_right⟩

/-- **IMPLICATION OF THE OFFICIAL CLAY HODGE CONJECTURE FOR 4-FOLDS
(`fourfold_clayHodge_of_geometric_phantomIdempotent_zero`)**:
For every irreducible smooth projective 4-fold `X / Spec ℂ`, if
`(geometricConiveauStarAlgebra e).phantomIdempotent = 0`, then the **full official Clay Hodge Conjecture**
`SatisfiesClayHodgeConjecture 4 toSpecX` holds unconditionally! -/
theorem fourfold_clayHodge_of_geometric_phantomIdempotent_zero {X : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecX)
    (h0 : (geometricConiveauStarAlgebra (m := 2) e).phantomIdempotent = 0) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  have heq := geometric_phantom_idempotent_eq_zero_iff (m := 2) (by omega) e
  have hPbot : (geometricConiveauStarAlgebra (m := 2) e).phantomSector = ⊥ := heq.1.mpr h0
  have hRight : HasRightConiveauOneHodgeProjector (m := 2) e := heq.2.2.2.2.mp hPbot
  exact satisfiesClayHodgeConjecture_fourfold_of_rightConiveauOneHodgeProjector toSpecX e hRight

/-- **GEOMETRIC MATRIX STABILIZATION INVARIANCE
(`geometric_matrixStabilization_phantom_iff`)**:
For every `k ≥ 1`, vanishing of the phantom sector in the matrix stabilization
`M_k(geometricConiveauStarAlgebra e)` is equivalent to `Phantom_{2m}(X, e) = ⊥`. -/
theorem geometric_matrixStabilization_phantom_iff (hm : 2 ≤ m) [IrreducibleSpace X]
    (e : ProjectiveEmbedding toSpecX) (k : ℕ) (hk : 0 < k) :
    ((geometricConiveauStarAlgebra (m := m) e).matrixStabilization k).phantomSector = ⊥ ↔
      primitivePhantomSubspace (m := m) e = ⊥ := by
  rw [((geometricConiveauStarAlgebra (m := m) e).matrixStabilization_phantom_iff k hk).1]
  exact (geometric_phantom_idempotent_eq_zero_iff (m := m) hm e).2.2.1

/-- **PHASE 40B WEIL SECANT `ch₃` → ABSTRACT PHANTOM IDEMPOTENT `e_Ph = 0` BRIDGE
(`fourfold_weil_phantomIdempotent_zero_bridge`)**:
On a general Weil 4-fold (`P⁴ ∩ Hdg² ≤ Alg² ⊔ φ(W_K)`) and under Hironaka resolution, if the
transferred Markman secant Chern class satisfies `T(ch₃(E_eo)) ∈ AlgB`, then directly
`(geometricConiveauStarAlgebra emb).phantomIdempotent = 0` and
`SatisfiesClayHodgeConjecture 4 toSpecA` follow! -/
theorem fourfold_weil_phantomIdempotent_zero_bridge {A : Scheme.{u}}
    {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * 2) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [IrreducibleSpace A] (emb : ProjectiveEmbedding toSpecA)
    (hRes : HasSmoothResolutionOfMiddleCycles 2 toSpecA)
    (δ : ℚ) (hδ : δ ≠ 0) (a b c e_q : ℚ) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e_q ^ 2 = δ)
    (AlgB : Submodule ℚ CohB) (AlgA : Submodule ℚ CohA)
    (hPush : ∀ α ∈ AlgB, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → contractE2 α ν ∈ AlgA)
    (hProd : ∀ β ∈ AlgA, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → pullA β * pullE ν ∈ AlgB)
    (φ : CohA →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * 2))
    (hφ : ∀ β ∈ AlgA, φ β ∈ canonicalAlgebraicClasses (2 * 2) toSpecA 2)
    (hSecAlg : sixfoldUnitaryTransfer δ a b c e_q ((1 / 2 : ℚ) • (weilSplitForm 1).2) ∈ AlgB)
    (hcov : ∀ α : primitiveMiddleHodgeSubspace (m := 2) emb,
      α.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecA 2 ⊔ Submodule.map φ weilSpaceA) :
    (geometricConiveauStarAlgebra (m := 2) emb).phantomIdempotent = 0 ∧
    (geometricConiveauStarAlgebra (m := 2) emb).hdgTr
      (geometricConiveauStarAlgebra (m := 2) emb).phantomIdempotent = 0 ∧
    SatisfiesClayHodgeConjecture 4 toSpecA := by
  have hBr := (fourfold_weil_phantom_elimination_bridge emb hRes δ hδ a b c e_q hsum AlgB AlgA
    hPush hProd φ hφ hSecAlg).2.2.2.2 hcov
  have heq := geometric_phantom_idempotent_eq_zero_iff (m := 2) (by omega) emb
  have hPbot : (geometricConiveauStarAlgebra (m := 2) emb).phantomSector = ⊥ :=
    heq.2.2.1.mpr hBr.1
  have he0 : (geometricConiveauStarAlgebra (m := 2) emb).phantomIdempotent = 0 := heq.1.mp hPbot
  exact ⟨he0, heq.2.1.mp he0,
    fourfold_clayHodge_of_geometric_phantomIdempotent_zero emb he0⟩

end GeometricConiveauStarInstance

-- === SECTION 3: Pfister–Hamilton 4 × 4 Unitary Stabilization over Arbitrary K = ℚ(√(-d)) ===

section GeneralFieldPfisterHamiltonStabilization

/-- Hamilton `4 × 4` quaternion matrix (`H(a,b,c,e)`) embedded in `M_4(ℚ(√(-d)))`. -/
def hamilton4x4Matrix (a b c e : ℚ) : Matrix (Fin 4) (Fin 4) (ℚ × ℚ) :=
  ![![(a, 0), (-b, 0), (-c, 0), (-e, 0)],
    ![(b, 0),  (a, 0), (-e, 0),  (c, 0)],
    ![(c, 0),  (e, 0),  (a, 0), (-b, 0)],
    ![(e, 0), (-c, 0),  (b, 0),  (a, 0)]]

/-- **PFISTER–HAMILTON `4 × 4` UNITARY SCALING THEOREM (`hamilton4x4Matrix_hermitian_scale`)**:
For **all** `d, a, b, c, e ∈ ℚ` (`K = ℚ(√(-d))`), the matrix `H = hamilton4x4Matrix a b c e`
satisfies `H^* H = Δ · I₄` and `H H^* = Δ · I₄` with `Δ = a² + b² + c² + e²`! -/
theorem hamilton4x4Matrix_hermitian_scale (d a b c e : ℚ) :
    let H := hamilton4x4Matrix a b c e
    let Δ : ℚ := a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2
    (∀ i j : Fin 4,
      ∑ k : Fin 4, qmulD d (qconjD (H k i)) (H k j) = if i = j then (Δ, 0) else (0, 0)) ∧
    (∀ i j : Fin 4,
      ∑ k : Fin 4, qmulD d (H i k) (qconjD (H j k)) = if i = j then (Δ, 0) else (0, 0)) := by
  dsimp only
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · rw [Fin.sum_univ_four]
      ext <;> dsimp [hamilton4x4Matrix, qmulD, qconjD] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · rw [Fin.sum_univ_four]
      ext <;> dsimp [hamilton4x4Matrix, qmulD, qconjD] <;> ring

/-- **UNIVERSAL `4 × 4` UNITARY LIFT FOR ALL IMAGINARY QUADRATIC FIELDS `K = ℚ(√(-d))` AND EVERY `δ > 0`
(`exists_hamilton4x4_unitary_lift_all_fields`)**:
Not only for `K = ℚ(i)`, but for **arbitrary `d ∈ ℚ`** (`K = ℚ(√(-d))`) and **every `δ > 0`**, there exists an
explicit rational unitary stabilization matrix in `M_4(K)` satisfying `H^* H = H H^* = δ · I₄`! -/
theorem exists_hamilton4x4_unitary_lift_all_fields (d : ℚ) {δ : ℚ} (hδ : 0 < δ) :
    ∃ a b c e : ℚ,
      a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ ∧
      (∀ i j : Fin 4,
        ∑ k : Fin 4,
          qmulD d (qconjD (hamilton4x4Matrix a b c e k i)) (hamilton4x4Matrix a b c e k j) =
          if i = j then (δ, 0) else (0, 0)) ∧
      (∀ i j : Fin 4,
        ∑ k : Fin 4,
          qmulD d (hamilton4x4Matrix a b c e i k) (qconjD (hamilton4x4Matrix a b c e j k)) =
          if i = j then (δ, 0) else (0, 0)) := by
  obtain ⟨a, b, c, e, hsum⟩ := rat_sum_four_squares hδ
  have h := hamilton4x4Matrix_hermitian_scale d a b c e
  rw [hsum] at h
  exact ⟨a, b, c, e, hsum, h.1, h.2⟩

end GeneralFieldPfisterHamiltonStabilization

end HodgeConjecture.DefectAlgebra
