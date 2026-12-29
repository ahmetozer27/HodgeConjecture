/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.MoritaEquivalenceAndSpectralDefect
public import HodgeConjecture.Research.GeneralKunnethAndExternalCycleProduct

/-!
# Phase 48C: Geometric `z_Ph → e_br` Cross-Sector Mixer Law & Product (`X × Y`)
# Künneth Descent / Pure-Slice Separation (`GeometricBridgeAndKunnethMixing`)

Without adding **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom
`axiom`, `0 opaque`), this module connects the `z_Ph → e_br` transition discovered abstractly in Phase 47A
(`matrix2_tensor_purePhantom_bridgeable_witness`) both to an exact **cross-sector mixer** equivalence
in general `ConiveauStarAlgebra` embeddings and to actual `X^{d₁} × Y^{d₂}` product varieties
on the official zero-free-field Clay target:

1. **Section 1 — Abstract `z_Ph → e_br` Cross-Sector Mixer Equivalence**:
   - Under any `IsConiveauStarHom A B f`, for `zB := f(z_Ph(A)) ∈ B.hdgSub`:
     **`central_phantom_escape_iff_exists_cross_sector_mixer`**:
     `z_Ph(B) * zB ≠ zB ↔ ∃ T : B.hdgSub, e_con(B) * T * zB ≠ 0`!
   - **`central_to_bridgeable_iff_exists_cross_sector_mixer`**: If `zB` is still orthogonal to `R_B`
     (`e_con(B) * zB = 0`, i.e., the phantom has not been directly annihilated), then the central phantom
     acquiring a nonzero bridgeable phantom component `e_br(B)` (`e_br(B) * zB ≠ 0`) is **STRICTLY EQUIVALENT**
     to the existence of a cross-sector mixer `T` (`e_con(B) * T * zB ≠ 0`)!
   - **`matrix2_tensor_cross_sector_mixer_witness`**: Explicit mixer witness `T = E₁₂ ⊗ 1` for the
     `M₂(ℚ) ⊗ ℚ_Ph` model of Phase 47A (`e_con * T * zB ≠ 0`, `z_Ph(B) = 0`, `e_br(B) ≠ 0`).
2. **Section 2 — Künneth Descent & Phantom Vanishing Theorems on Genuine `X^{d₁} × Y^{d₂}`**:
   - **`kunneth_projection_descent_algebraic`**: For every `Γ ∈ Alg^{p + d₂}(X × Y)`,
     `(pr₁)_*(Γ) ∈ Alg^p(X)`.
   - **`kunneth_unitTrace_section_descent_algebraic`**: For every `τ ∈ H^{2d₂}(Y, ℚ)` with `Tr_Y(τ) ≠ 0`,
     `α ⊠ τ ∈ Alg^{p + d₂}(X × Y) → α ∈ Alg^p(X)`!
   - **`kunneth_product_clayHodge_descent_of_topTrace_hodge`**: If `X × Y` satisfies the full Clay Hodge
     Conjecture and there exists a single `τ ∈ Hdg^{d₂}(Y)` with `Tr_Y(τ) ≠ 0` on `Y`, then `X` unconditionally
     satisfies full `SatisfiesClayHodgeConjecture d₁ toSpecX`!
   - **`kunneth_bridge_annihilates_fourfold_phantom`**: On a 4-fold (`d₁ = 4, p = 2`), any class `α ∈ Hdg²(X)`
     recovered via `(pr₁)_*(Γ) = c • α` (`c ≠ 0`) from a single `Γ ∈ Alg^{2 + d₂}(X × Y)` is
     unconditionally algebraic and, if `α ≠ 0`, cannot remain inside `unpolarizedPhantomSubspace (m := 2)`!
3. **Section 3 — Pure Slice (`X × C`) vs. Necessity of Cross-Künneth Mixing**:
   - **`pure_slice_pushforward_mem_coniveauOne`**: For every smooth subvariety `i : C ↪ Y` of codimension
     `c ≥ 1` (`d_C + c = d₂`), `(id_X × i)_*(η)` always lands in `N¹_sm(X × Y)` (even when `α ∈ Phantom(X)`,
     `α ⊠ [C]` enters the 2-layer `e_ind` stratum directly!);
     hence, pure slice pushforwards do not suffice to truly kill `e_Ph(X)` — a cross-Künneth algebraic class
     (`Γ ∈ Alg(X × Y)`) on `X × Y` is required.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators Matrix TensorProduct

universe u

-- === SECTION 1: Abstract `z_Ph → e_br` Cross-Sector Mixer Equivalence ===

namespace ConiveauStarAlgebra

section CrossSectorMixer

variable {A B : ConiveauStarAlgebra.{u}}

/-- Image of `z_Ph(A)` in `B.hdgSub` under `IsConiveauStarHom A B f`. -/
def pushCentralPhantom (f : A.carrier →ₐ[ℚ] B.carrier) (hf : IsConiveauStarHom A B f) :
    B.hdgSub :=
  ⟨f A.centralPhantomIdempotent.val, hf.2.1 _ A.centralPhantomIdempotent.prop⟩

lemma pushCentralPhantom_idem_star (f : A.carrier →ₐ[ℚ] B.carrier)
    (hf : IsConiveauStarHom A B f) :
    let zB := pushCentralPhantom f hf
    zB * zB = zB ∧ B.hdgStar zB = zB := by
  intro zB
  rcases A.central_and_bridgeable_phantom_decomp.1 with ⟨hz_star, hz_sq⟩
  constructor
  · apply Subtype.ext
    change f A.centralPhantomIdempotent.val * f A.centralPhantomIdempotent.val =
      f A.centralPhantomIdempotent.val
    rw [← map_mul, show A.centralPhantomIdempotent.val * A.centralPhantomIdempotent.val =
      A.centralPhantomIdempotent.val from congrArg Subtype.val hz_sq]
  · apply Subtype.ext
    change B.starOp (f A.centralPhantomIdempotent.val) = f A.centralPhantomIdempotent.val
    rw [← hf.1, show A.starOp A.centralPhantomIdempotent.val = A.centralPhantomIdempotent.val from
      congrArg Subtype.val hz_star]

/-- **`B.centralPhantomIdempotent * z = z` ↔ All Cross-Sector Mixers Vanish**:
For every `z ∈ B.hdgSub`, `z_Ph(B) * z = z` holds **IF AND ONLY IF**
`∀ T : B.hdgSub, e_con(B) * T * z = 0`! -/
theorem centralPhantom_fixes_iff_no_cross_sector_mixer (B : ConiveauStarAlgebra.{u})
    (z : B.hdgSub) :
    B.centralPhantomIdempotent * z = z ↔ ∀ T : B.hdgSub, B.coniveauIdempotent * T * z = 0 := by
  have h1 : B.centralPhantomIdempotent * z = z ↔ B.centralConiveauIdempotent * z = 0 := by
    change (1 - B.centralConiveauIdempotent) * z = z ↔ _
    rw [sub_mul, one_mul, sub_eq_self]
  rw [h1]
  have hzC_mem : B.centralConiveauIdempotent ∈ B.twoSidedConiveauIdeal :=
    (B.rightIdealProj_spec B.twoSidedConiveauIdeal B.twoSidedConiveauIdeal_mul_right).2.2.1
  have hzC_fix : ∀ x ∈ B.twoSidedConiveauIdeal, B.centralConiveauIdempotent * x = x :=
    (B.rightIdealProj_spec B.twoSidedConiveauIdeal B.twoSidedConiveauIdeal_mul_right).2.2.2.1
  constructor
  · intro hz0 T
    have hT : B.coniveauIdempotent * T ∈ B.twoSidedConiveauIdeal :=
      B.rightIdeal_le_twoSidedConiveauIdeal
        (B.rightIdeal_mul_right T B.phantomIdempotent_properties.2.2.2.2.1)
    have hfix := hzC_fix _ hT
    have hcent : B.centralConiveauIdempotent * (B.coniveauIdempotent * T) =
        (B.coniveauIdempotent * T) * B.centralConiveauIdempotent := by
      have hc := B.central_and_bridgeable_phantom_decomp.2.2.2.1 (B.coniveauIdempotent * T)
      change (B.coniveauIdempotent * T) * (1 - B.centralConiveauIdempotent) =
        (1 - B.centralConiveauIdempotent) * (B.coniveauIdempotent * T) at hc
      rw [mul_sub, sub_mul, mul_one, one_mul] at hc
      have hsub := congrArg (fun u ↦ (B.coniveauIdempotent * T) - u) hc
      simpa only [sub_sub_cancel] using hsub.symm
    calc B.coniveauIdempotent * T * z
        = (B.centralConiveauIdempotent * (B.coniveauIdempotent * T)) * z := by rw [hfix]
      _ = ((B.coniveauIdempotent * T) * B.centralConiveauIdempotent) * z := by rw [hcent]
      _ = (B.coniveauIdempotent * T) * (B.centralConiveauIdempotent * z) := by rw [mul_assoc]
      _ = 0 := by rw [hz0, mul_zero]
  · intro hall
    have hspan : ∀ x ∈ B.twoSidedConiveauIdeal, x * z = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ y * z = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, r, hr, rfl⟩
        have hcr : B.coniveauIdempotent * r = r :=
          (B.mem_rightIdeal_iff_coniveauIdempotent_mul r).mp hr
        calc a * r * z = a * (B.coniveauIdempotent * r) * z := by rw [hcr]
          _ = a * (B.coniveauIdempotent * r * z) := by simp only [mul_assoc]
          _ = 0 := by rw [hall r, mul_zero]
      · exact zero_mul z
      · intro u v _ _ hu hv; rw [add_mul, hu, hv, add_zero]
      · intro q u _ hu; rw [smul_mul_assoc, hu, smul_zero]
    exact hspan B.centralConiveauIdempotent hzC_mem

/-- **CENTRAL PHANTOM ESCAPE ↔ CROSS-SECTOR MIXER
(`central_phantom_escape_iff_exists_cross_sector_mixer`)**:
Under every embedding `IsConiveauStarHom A B f`, for `zB := pushCentralPhantom f hf`:
`zB` escapes the central phantom kernel of `B` (`z_Ph(B) * zB ≠ zB`) **IF AND ONLY IF**
there exists a cross-sector mixer `T` in `B.hdgSub` connecting `zB` to `R_B`
(`∃ T : B.hdgSub, e_con(B) * T * zB ≠ 0`)! -/
theorem central_phantom_escape_iff_exists_cross_sector_mixer
    (f : A.carrier →ₐ[ℚ] B.carrier) (hf : IsConiveauStarHom A B f) :
    let zB := pushCentralPhantom f hf
    B.centralPhantomIdempotent * zB ≠ zB ↔
      ∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0 := by
  intro zB
  rw [ne_eq, B.centralPhantom_fixes_iff_no_cross_sector_mixer zB]
  push Not
  rfl

/-- **EXACT EQUIVALENCE FOR `z_Ph → e_br` BRIDGING
(`central_to_bridgeable_iff_exists_cross_sector_mixer`)**:
If `zB := pushCentralPhantom f hf` is still orthogonal to `R_B` (`e_con(B) * zB = 0`), then
`zB` acquiring a nonzero bridgeable phantom component in `B` (`e_br(B) * zB ≠ 0`)
is **STRICTLY EQUIVALENT** to the existence of a cross-sector mixer `T` (`e_con(B) * T * zB ≠ 0`)! -/
theorem central_to_bridgeable_iff_exists_cross_sector_mixer
    (f : A.carrier →ₐ[ℚ] B.carrier) (hf : IsConiveauStarHom A B f)
    (hOrtho : B.coniveauIdempotent * pushCentralPhantom f hf = 0) :
    let zB := pushCentralPhantom f hf
    B.bridgeablePhantomIdempotent * zB ≠ 0 ↔
      ∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0 := by
  intro zB
  have hpz : B.phantomIdempotent * zB = zB := by
    have h1 : B.coniveauIdempotent * zB + B.phantomIdempotent * zB = zB := by
      rw [← add_mul, B.coniveauIdempotent_add_phantomIdempotent, one_mul]
    rwa [hOrtho, zero_add] at h1
  have hbr : B.bridgeablePhantomIdempotent * zB = zB - B.centralPhantomIdempotent * zB := by
    change (B.phantomIdempotent - B.centralPhantomIdempotent) * zB = _
    rw [sub_mul, hpz]
  rw [hbr, sub_ne_zero, ne_comm]
  exact central_phantom_escape_iff_exists_cross_sector_mixer f hf

/-- **CONCRETE `M₂(ℚ) ⊗ ℚ_Ph` CROSS-SECTOR MIXER WITNESS
(`matrix2_tensor_cross_sector_mixer_witness`)**:
In the `M₂(ℚ) ⊗ ℚ_Ph` model of Phase 47A, under the embedding `A = purePhantomScalarModel` (`z_Ph(A) = 1`) →
`B = matrix2BridgeableModel ⊗ purePhantomScalarModel`, we have `zB = 1`, `z_Ph(B) = 0`,
`e_br(B) ≠ 0`, and an **explicit cross-sector mixer `T`** (`e_con(B) * T * zB ≠ 0`)! -/
theorem matrix2_tensor_cross_sector_mixer_witness :
    let B := ConiveauStarAlgebra.tensorProd matrix2BridgeableModel purePhantomScalarModel
    B.centralPhantomIdempotent = 0 ∧
    B.bridgeablePhantomIdempotent ≠ 0 ∧
    ∃ T : B.hdgSub, B.coniveauIdempotent * T * (1 : B.hdgSub) ≠ 0 := by
  intro B
  have h47 := matrix2_tensor_purePhantom_bridgeable_witness
  have hz0 : B.centralPhantomIdempotent = 0 := h47.1
  have hbr_ne : B.bridgeablePhantomIdempotent ≠ 0 := h47.2.2.1
  have h1_ne : (1 : B.hdgSub) ≠ 0 := by
    intro h10
    have hbr0 : B.bridgeablePhantomIdempotent = 0 := by
      rw [← mul_one B.bridgeablePhantomIdempotent, h10, mul_zero]
    exact hbr_ne hbr0
  have hnes : B.centralPhantomIdempotent * (1 : B.hdgSub) ≠ 1 := by
    rw [hz0, zero_mul]; exact h1_ne.symm
  have hmix : ∃ T : B.hdgSub, B.coniveauIdempotent * T * (1 : B.hdgSub) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hnes ((B.centralPhantom_fixes_iff_no_cross_sector_mixer 1).mpr hno)
  exact ⟨hz0, hbr_ne, hmix⟩

end CrossSectorMixer

end ConiveauStarAlgebra

-- === SECTION 2: Künneth Descent & Phantom Vanishing Theorems on Genuine `X^{d₁} × Y^{d₂}` ===

section GeometricKunnethDescent

variable {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
  {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
  [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]

/-- **KÜNNETH PROJECTION ALGEBRAICITY DESCENT (`kunneth_projection_descent_algebraic`)**:
For every `p ≤ d₁` and every algebraic class `Γ ∈ Alg^{p + d₂}(X × Y)` on `X × Y`,
the first-projection Gysin pushforward `(pr₁)_*(Γ)` lies directly in `Alg^p(X)`! -/
theorem kunneth_projection_descent_algebraic {p : ℕ} (hp : p ≤ d₁)
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * (p + d₂))}
    (hΓ : Γ ∈ canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) (p + d₂)) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
        (by omega : 2 * (p + d₂) ≤ 2 * (d₁ + d₂)) (by omega : 2 * p ≤ 2 * d₁) (by omega) Γ ∈
      canonicalAlgebraicClasses d₁ toSpecX p := by
  obtain ⟨z, rfl⟩ := hΓ
  rw [smoothProjective_gysinPushforward_cycleClassMap (d_Y := d₁ + d₂) (d_X := d₁)
    (q := p + d₂) (p_X := p) (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
    (by omega) hp (by omega) z]
  exact ⟨_, rfl⟩

/-- **NONZERO TRACE SECTION DESCENT THEOREM (`kunneth_unitTrace_section_descent_algebraic`)**:
For any `τ ∈ H^{2 d₂}(Y, ℚ)` satisfying `Tr_Y(τ) ≠ 0` on `Y` and any `p ≤ d₁`:
if the exterior product satisfies `α ⊠ τ ∈ Alg^{p + d₂}(X × Y)`, then **`α ∈ Alg^p(X)`** holds unconditionally! -/
theorem kunneth_unitTrace_section_descent_algebraic {p : ℕ} (hp : p ≤ d₁)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p)}
    {τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂)}
    (hτ : smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ ≠ 0)
    (hProd : cohomCast (by omega : 2 * p + 2 * d₂ = 2 * (p + d₂))
        (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * d₂) α τ) ∈
      canonicalAlgebraicClasses (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY) (p + d₂)) :
    α ∈ canonicalAlgebraicClasses d₁ toSpecX p := by
  have hpush := kunneth_projection_descent_algebraic (toSpecX := toSpecX) (toSpecY := toSpecY)
    hp hProd
  have hcast_push : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d₁ + d₂)) (hb : b ≤ 2 * (d₁ + d₂))
      (hda : 2 * (d₁ + d₂) - a = 2 * d₁ - 2 * p) (hdb : 2 * (d₁ + d₂) - b = 2 * d₁ - 2 * p)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) a),
      smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) hb
          (by omega : 2 * p ≤ 2 * d₁) hdb (cohomCast hab u) =
        smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) ha
          (by omega : 2 * p ≤ 2 * d₁) hda u := by
    rintro a _ rfl ha hb hda hdb u; rfl
  rw [hcast_push (by omega : 2 * p + 2 * d₂ = 2 * (p + d₂)) (by omega) (by omega)
    (by omega) (by omega)] at hpush
  have hsplit := smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) (k := 2 * p) (by omega) α τ
  change smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
      (by omega) (by omega) (by omega)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
        (2 * p) (2 * d₂) _ _) ∈ _ at hpush
  rw [hsplit] at hpush
  have hsmul := Submodule.smul_mem (canonicalAlgebraicClasses d₁ toSpecX p)
    (smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ)⁻¹ hpush
  rwa [inv_smul_smul₀ hτ] at hsmul

/-- **FULL CLAY HODGE DESCENT FROM PRODUCT TO BASE
(`kunneth_product_clayHodge_descent_of_topTrace_hodge`)**:
If `X^{d₁} × Y^{d₂}` satisfies the full Clay Hodge Conjecture and there exists a single `τ ∈ Hdg^{d₂}(Y)`
on `Y` with `Tr_Y(τ) ≠ 0`, then **`X` unconditionally satisfies full `SatisfiesClayHodgeConjecture d₁ toSpecX`**! -/
theorem kunneth_product_clayHodge_descent_of_topTrace_hodge
    (hXY : SatisfiesClayHodgeConjecture (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY))
    {τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂)}
    (hτ_hodge : τ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
      (toSpecC := toSpecY) d₂).hodgeClasses)
    (hτ_ne : smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ ≠ 0) :
    SatisfiesClayHodgeConjecture d₁ toSpecX := by
  intro p α hα
  by_cases hp : p ≤ d₁
  · have hα_pb : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * p) α ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecY) p).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) p hα
    have hτ_pb : smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecY) d₂).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) d₂ hτ_hodge
    have hcup_hodge :
        cohomCast (by omega : 2 * p + 2 * d₂ = 2 * (p + d₂))
          (smoothProjective_externalProd (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) (2 * p) (2 * d₂) α τ) ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d₁ + d₂)
          (toSpecC := fiberProdToSpecC toSpecX toSpecY) (p + d₂)).hodgeClasses := by
      have hcup := smoothProjective_hodgeClasses_cup_mem (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY) (p₁ := p) (p₂ := d₂) hα_pb hτ_pb
      exact hcup
    exact kunneth_unitTrace_section_descent_algebraic (toSpecX := toSpecX) (toSpecY := toSpecY)
      hp hτ_ne (hXY (p + d₂) _ hcup_hodge)
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim d₁ toSpecX (Nat.lt_of_not_ge hp) α hα

/-- **ALGEBRAICITY & PHANTOM DECOMPOSITION VIA 4-FOLD KÜNNETH BRIDGE
(`kunneth_bridge_annihilates_fourfold_phantom`)**:
If on a 4-fold `X` any class `α ∈ Hdg²(X)` can be obtained with some auxiliary `Y^{d₂}` as the
pushforward `(pr₁)_*(Γ) = c • α` (`c ≠ 0`) of a single algebraic class `Γ ∈ Alg^{2 + d₂}(X × Y)` on `X × Y`:
1. `α ∈ Alg²(X)` holds unconditionally,
2. If `α ∈ N¹_sm H⁴(X)` and `α ≠ 0`, then `α` can never lie inside
   `unpolarizedPhantomSubspace 2 toSpecX`! -/
theorem kunneth_bridge_annihilates_fourfold_phantom {X₄ Y : Scheme.{u}} {d₂ : ℕ}
    {toSpecX₄ : X₄ ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX₄] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX₄] [IsProjectiveOverSpecC toSpecY]
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX₄)) 4}
    {Γ : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX₄ toSpecY))) (2 * (2 + d₂))}
    {c : ℚ} (hc : c ≠ 0)
    (hΓ : Γ ∈ canonicalAlgebraicClasses (4 + d₂) (fiberProdToSpecC toSpecX₄ toSpecY) (2 + d₂))
    (hPush : smoothProjective_gysinPushforward (d₁ := 4 + d₂) (d₂ := 4)
        (fiberProdFst toSpecX₄ toSpecY) (fiberProdFst_comm toSpecX₄ toSpecY)
        (by omega : 2 * (2 + d₂) ≤ 2 * (4 + d₂)) (by omega : 2 * 2 ≤ 2 * 4) (by omega) Γ =
      c • α) :
    α ∈ canonicalAlgebraicClasses 4 toSpecX₄ 2 ∧
    (IrreducibleSpace X₄ → α ∈ smoothConiveauSubspace 1 4 2 toSpecX₄ → α ≠ 0 →
      α ∉ unpolarizedPhantomSubspace 2 toSpecX₄) := by
  have hpush_alg := kunneth_projection_descent_algebraic (d₁ := 4) (d₂ := d₂)
    (toSpecX := toSpecX₄) (toSpecY := toSpecY) (p := 2) (by omega) hΓ
  rw [hPush] at hpush_alg
  have hα_alg : α ∈ canonicalAlgebraicClasses 4 toSpecX₄ 2 := by
    have hsm := Submodule.smul_mem (canonicalAlgebraicClasses 4 toSpecX₄ 2) c⁻¹ hpush_alg
    rwa [inv_smul_smul₀ hc] at hsm
  have hα_not_ph : IrreducibleSpace X₄ → α ∈ smoothConiveauSubspace 1 4 2 toSpecX₄ → α ≠ 0 →
      α ∉ unpolarizedPhantomSubspace 2 toSpecX₄ := by
    intro hIrr hα_con hne hph
    have hα_mid : α ∈ smoothConiveauOneMiddleSubspace 2 toSpecX₄ := by
      rwa [← smoothConiveauSubspace_one_middle_eq 2 toSpecX₄]
    have hzero : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX₄) α α = 0 :=
      hph.2 α hα_mid
    obtain ⟨e⟩ := IsProjectiveOverSpecC.exists_closedImmersion (toSpecC := toSpecX₄)
    have hprim := coniveauOneOrtho_le_primitive (m := 2) (by decide) e hph.2
    have hpos := primitive_hodgeClasses_poincareSelfPairing_pos (m := 2) e hprim hph.1 hne
    have hpos' : 0 < smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX₄) α α := by
      simpa using hpos
    linarith
  exact ⟨hα_alg, hα_not_ph⟩

/-- **FULL CLAY HODGE VIA 4-FOLD KÜNNETH BRIDGES (`fourfold_clayHodge_of_kunneth_product_bridges`)**:
If on a 4-fold `X₄` every class `α ∈ Hdg²(X₄)` admits a bridge `(pr₁)_*(Γ) = c • α`
(`Γ ∈ Alg^{2 + d₂}(X₄ × Y)`, `c ≠ 0`) over some auxiliary `Y^{d₂}`, then `X₄` unconditionally
satisfies full `SatisfiesClayHodgeConjecture 4 toSpecX₄`! -/
theorem fourfold_clayHodge_of_kunneth_product_bridges {X₄ : Scheme.{u}}
    {toSpecX₄ : X₄ ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX₄] [IsProjectiveOverSpecC toSpecX₄]
    (hBridge : ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX₄) 2).hodgeClasses,
      ∃ (Y : Scheme.{u}) (d₂ : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d₂ toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (Γ : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX₄ toSpecY))) (2 * (2 + d₂)))
        (c : ℚ),
        c ≠ 0 ∧
        Γ ∈ canonicalAlgebraicClasses (4 + d₂) (fiberProdToSpecC toSpecX₄ toSpecY) (2 + d₂) ∧
        smoothProjective_gysinPushforward (d₁ := 4 + d₂) (d₂ := 4)
          (fiberProdFst toSpecX₄ toSpecY) (fiberProdFst_comm toSpecX₄ toSpecY)
          (by omega : 2 * (2 + d₂) ≤ 2 * (4 + d₂)) (by omega : 2 * 2 ≤ 2 * 4) (by omega) Γ =
          c • α) :
    SatisfiesClayHodgeConjecture 4 toSpecX₄ := by
  intro p
  match p with
  | 0 => exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecX₄
  | 1 => exact clay_lefschetz_one_one_unconditional 4 toSpecX₄
  | 2 =>
    intro α hα
    obtain ⟨Y, d₂, toSpecY, _, _, Γ, c, hc, hΓ, hPush⟩ := hBridge α hα
    exact (kunneth_bridge_annihilates_fourfold_phantom hc hΓ hPush).1
  | 3 => exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecX₄ (by decide)
  | 4 => exact satisfiesClayHodgeConjectureAt_dim 4 toSpecX₄
  | p + 5 => exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecX₄ (by omega)

end GeometricKunnethDescent

-- === SECTION 3: Pure Slice (`X × C`) vs. Necessity of Cross-Künneth Mixing ===

section PureSliceVsCrossKunneth

/-- **PURE SLICE PUSHFORWARD AUTOMATICALLY LANDS IN `N¹_sm(X × Y)`
(`pure_slice_pushforward_mem_coniveauOne`)**:
For any smooth projective `X^{d₁}`, `Y^{d₂}`, and any smooth projective subvariety `i : C ⟶ Y` in `Y`
of codimension `c ≥ 1` (`d_C + c = d₂`), the pushforward along `id_X × i : X × C ⟶ X × Y` always lands
in `smoothConiveauSubspace 1 (d₁ + d₂) p`, even when `η` is non-algebraic (or even carries `α ∈ Phantom(X)`)!
Consequently, on `X × Y`, pushforwards of pure slices (`X × C`) alone remain in the 2-layer `e_ind` stratum;
breaking `e_Ph(X)` requires a cross-Künneth algebraic class (`Γ ∈ Alg(X × Y)`). -/
theorem pure_slice_pushforward_mem_coniveauOne {X Y C : Scheme.{u}} {d₁ d₂ d_C c p : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecC : C ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [SmoothOfRelativeDimension d_C toSpecC]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    [IsProjectiveOverSpecC toSpecC]
    (i : C ⟶ Y) (hi : i ≫ toSpecY = toSpecC) (hc : 1 ≤ c) (hdim : d_C + c = d₂)
    (hp_ge : c ≤ p) (hp_le : p ≤ d₁ + d₂)
    (η : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecC))) (2 * (p - c))) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d_C) (d₂ := d₁ + d₂)
        (fiberProdMap (𝟙 X) i (Category.id_comp toSpecX) hi)
        (fiberProdMap_comm (𝟙 X) i (Category.id_comp toSpecX) hi)
        (by omega : 2 * (p - c) ≤ 2 * (d₁ + d_C))
        (by omega : 2 * p ≤ 2 * (d₁ + d₂))
        (by omega : 2 * (d₁ + d_C) - 2 * (p - c) = 2 * (d₁ + d₂) - 2 * p) η ∈
      smoothConiveauSubspace 1 (d₁ + d₂) p (fiberProdToSpecC toSpecX toSpecY) := by
  have hq : p - (d₁ + d₂ - (d₁ + d_C)) = p - c := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a ≤ 2 * (d₁ + d_C))
      (hb : 2 * b ≤ 2 * (d₁ + d_C))
      (hda : 2 * (d₁ + d_C) - 2 * a = 2 * (d₁ + d₂) - 2 * p)
      (hdb : 2 * (d₁ + d_C) - 2 * b = 2 * (d₁ + d₂) - 2 * p)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecC))) (2 * b)),
      ∃ v : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecC))) (2 * a),
        smoothProjective_gysinPushforward (d₁ := d₁ + d_C) (d₂ := d₁ + d₂)
            (fiberProdMap (𝟙 X) i (Category.id_comp toSpecX) hi)
            (fiberProdMap_comm (𝟙 X) i (Category.id_comp toSpecX) hi)
            ha (by omega : 2 * p ≤ 2 * (d₁ + d₂)) hda v =
          smoothProjective_gysinPushforward (d₁ := d₁ + d_C) (d₂ := d₁ + d₂)
            (fiberProdMap (𝟙 X) i (Category.id_comp toSpecX) hi)
            (fiberProdMap_comm (𝟙 X) i (Category.id_comp toSpecX) hi)
            hb (by omega : 2 * p ≤ 2 * (d₁ + d₂)) hdb u := by
    rintro a _ rfl ha hb hda hdb u; exact ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hcast hq (by omega) (by omega) (by omega) (by omega) η
  refine Submodule.subset_span ?_
  exact ⟨fiberProdSpecComplex toSpecX toSpecC, d₁ + d_C, fiberProdToSpecC toSpecX toSpecC,
    inferInstance, inferInstance, fiberProdMap (𝟙 X) i (Category.id_comp toSpecX) hi,
    fiberProdMap_comm (𝟙 X) i (Category.id_comp toSpecX) hi, by omega, by omega, hp_le, v, hv⟩

end PureSliceVsCrossKunneth

end HodgeConjecture.DefectAlgebra
