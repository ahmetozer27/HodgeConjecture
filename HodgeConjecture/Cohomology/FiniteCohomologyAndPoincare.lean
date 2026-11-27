/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ProjectiveGoodCover

/-!
# Phase 21, Module 2: Universal Finite-Dimensionality, Canonical `C^∞` de Rham Trace,
# & Poincaré Integration Pairing on All Smooth Projective Varieties

This module builds on the Universal Finite Good-Cover Theorem (`ProjectiveGoodCover.lean`) to
establish three unconditional global finiteness and duality theorems for **EVERY** smooth
projective variety `X / Spec ℂ`:

1. **Universal Finite-Dimensionality via Good-Cover Mayer–Vietoris Induction**:
   - `module_finite_of_exact`: finite-dimensionality passes to the middle term of an exact
     sequence of `K`-vector spaces.
   - `realSmoothSingularCohomology_finite_of_goodCover`: every manifold admitting a finite good
     cover has finite-dimensional smooth singular cohomology `H^k_{sm}(M, ℂ)` in all degrees.
   - `module_finite_of_complexification_finite_rat`: descent of finite-dimensionality from
     `ℂ ⊗_ℚ V` back to `V`.
   - `smoothProjective_smoothSingularCohomology_finite`,
     `smoothProjective_cinfDeRhamCohomology_finite`,
     `smoothProjective_rationalSingularCohomology_finite`, and
     `smoothProjective_harmonicDeRhamForms_finite`: ALL four cohomology / harmonic spaces are
     unconditionally finite-dimensional in every degree `k : ℕ` for EVERY smooth projective
     `X / Spec ℂ`!
2. **Universal Canonical `C^∞` de Rham Trace & Even-Degree Rational Cohomology Nontriviality**:
   - `cinfDeRhamTraceTop`: canonical top-degree integration trace `H^{2n}_{dR,C^∞}(M, ℂ) →ₗ[ℂ] ℂ`
     descending `manifoldIntegral` along `CInfExactForms` via Global Manifold Stokes' Theorem.
   - `smoothProjective_canonicalTraceTopC` & `smoothProjective_canonicalTraceTopC_ne_zero`:
     unconditional non-vanishing canonical complexified trace
     `ℂ ⊗_ℚ H^{2d}_{sing}(X(ℂ), ℚ) →ₗ[ℂ] ℂ` on EVERY nonempty smooth projective `X / Spec ℂ`.
   - `smoothProjective_nontrivial_rationalSingularCohomology_even`: `H^{2m}_{sing}(X(ℂ), ℚ)` is
     provably nontrivial for every `m ≤ d` on EVERY nonempty smooth projective `X / Spec ℂ`.
3. **`C^∞` de Rham Wedge Product & Universal Poincaré Integration Pairing**:
   - `cinfDeRhamCastDeg`, `cinfDeRhamWedge`, and `deRhamPoincarePairing`:
     `H^k_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^{2n-k}_{dR,C^∞}(M, ℂ) →ₗ[ℂ] ℂ`.
   - `harmonic_poincarePairing_pos` & `harmonic_poincarePairing_nondegenerate`: strict positivity
     and non-degeneracy of the Poincaré pairing on harmonic cohomology classes (`α ∧ ⋆ conj α`).
   - `deRhamPoincarePairing_bidegree_eq_zero`: exact bidegree selection rule (`p + r ≠ n ⇒ 0`).
4. **`SmoothProjectiveHodgePackage` Dot-Notation Wrappers**:
   - `X.rationalSingularCohomology_finite`, `X.cinfDeRhamCohomology_finite`,
     `X.harmonicDeRhamForms_finite`, `X.canonicalTraceTopC`, `X.canonicalTraceTopC_ne_zero`,
     `X.nontrivial_rationalSingularCohomology_even`, and `X.poincarePairing`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace
open Set Filter Function
open scoped Manifold ContDiff BigOperators

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: İyi Örtü Mayer–Vietoris Tümevarımı ile Evrensel Sonlu Boyutluluk ===

/-- **Middle-Term Finite-Dimensionality for Exact Sequences**:
if `A →[f] B →[g] C` is exact at `B` and `A, C` are finite-dimensional over a field `K`,
then `B` is finite-dimensional over `K`. -/
theorem module_finite_of_exact {K : Type*} [Field K] {A B C : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} (hex : Function.Exact f g)
    [Module.Finite K A] [Module.Finite K C] :
    Module.Finite K B := by
  have hker : LinearMap.ker g = LinearMap.range f := by
    ext b
    simpa [LinearMap.mem_ker, LinearMap.mem_range, Set.mem_range] using hex b
  have : Module.Finite K (LinearMap.ker g) := by
    rw [hker]
    exact Module.Finite.range f
  have : Module.Finite K (LinearMap.range g) :=
    Module.Finite.of_injective (LinearMap.range g).subtype Subtype.val_injective
  have : Module.Finite K (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma opens_inf_finset_sup_local {M : Type*} [TopologicalSpace M] {ι : Type*}
    (s : Finset ι) (W : Opens M) (f : ι → Opens M) :
    W ⊓ s.sup f = s.sup (fun i ↦ W ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

private lemma opens_inf_finset_inf_local {M : Type*} [TopologicalSpace M] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (W : Opens M) (f : ι → Opens M) :
    W ⊓ s.inf f = s.inf (fun i ↦ W ⊓ f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ← ih, ← inf_assoc (W ⊓ f a) W,
      inf_right_comm W (f a) W, inf_idem, inf_assoc]

/-- Finite-dimensionality of `RealSmoothSingularCohomology` passes from `U`, `V`, and `U ⊓ V` to
`U ⊔ V` via the smooth-singular Mayer–Vietoris exact sequence. -/
private lemma realSmoothSingularCohomology_finite_union {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M}
    (hU : ∀ k, Module.Finite ℂ (RealSmoothSingularCohomology E U k))
    (hV : ∀ k, Module.Finite ℂ (RealSmoothSingularCohomology E V k))
    (hUV : ∀ k, Module.Finite ℂ (RealSmoothSingularCohomology E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Module.Finite ℂ (RealSmoothSingularCohomology E (U ⊔ V : Opens M) k) := by
  let W : Opens M := U ⊔ V
  let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let V' : Opens W := ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtypeVal⟩
  have hcov : U' ⊔ V' = ⊤ := by
    ext ⟨x, hx⟩
    simpa [U', V', W] using hx
  have hfinU' : ∀ m, Module.Finite ℂ (RealSmoothSingularCohomology E U' m) := fun m ↦ by
    have := hU m
    exact Module.Finite.equiv
      ((opensPullbackDiffeo (E := E) (le_sup_left : U ≤ W)).smoothSingularEquiv m).symm
  have hfinV' : ∀ m, Module.Finite ℂ (RealSmoothSingularCohomology E V' m) := fun m ↦ by
    have := hV m
    exact Module.Finite.equiv
      ((opensPullbackDiffeo (E := E) (le_sup_right : V ≤ W)).smoothSingularEquiv m).symm
  cases k with
  | zero =>
    have := hfinU' 0
    have := hfinV' 0
    exact Module.Finite.of_injective (mvSmoothI E U' V' 0)
      (mvSmoothI_zero_injective (E := E) hcov)
  | succ m =>
    have := hfinU' (m + 1)
    have := hfinV' (m + 1)
    have hEq : (U' ⊓ V' : Opens W) =
        ⟨Subtype.val ⁻¹' ((U ⊓ V : Opens M) : Set M),
          (U ⊓ V).isOpen.preimage continuous_subtypeVal⟩ := by
      ext ⟨x, _⟩
      rfl
    have : Module.Finite ℂ (RealSmoothSingularCohomology E (U' ⊓ V' : Opens W) m) := by
      have := hUV m
      have : Module.Finite ℂ (RealSmoothSingularCohomology E
          (⟨Subtype.val ⁻¹' ((U ⊓ V : Opens M) : Set M),
            (U ⊓ V).isOpen.preimage continuous_subtypeVal⟩ : Opens W) m) :=
        Module.Finite.equiv
          ((opensPullbackDiffeo (E := E)
            (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).smoothSingularEquiv m).symm
      exact Module.Finite.equiv ((opensEqDiffeo (E := E) hEq).smoothSingularEquiv m)
    exact module_finite_of_exact (mvSmooth_exact_δi (E := E) hcov m)

private lemma realSmoothSingularCohomology_finite_of_goodFamily {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (r : ℕ) :
    ∀ (U : Fin r → Opens M),
      (∀ s : Finset (Fin r), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
        Nonempty (RealSmoothHomotopyEquiv E (Fin 0 → ℝ) (s.inf U : Opens M) PUnit.{u + 1})) →
      ∀ k, Module.Finite ℂ (RealSmoothSingularCohomology E (Finset.univ.sup U : Opens M) k) := by
  induction r with
  | zero =>
    intro U _ k
    have hbot : Finset.univ.sup U = ⊥ := by simp
    have : IsEmpty (Finset.univ.sup U : Opens M) := by
      rw [hbot]
      exact ⟨fun ⟨_, hx⟩ ↦ hx⟩
    have : Subsingleton (RealSmoothSingularCohomology E (Finset.univ.sup U : Opens M) k) :=
      realSmoothSingular_subsingleton_of_isEmpty (E := E) k
    infer_instance
  | succ r ih =>
    intro U hgood k
    let W₁ : Opens M := U 0
    let U' : Fin r → Opens M := fun i ↦ U i.succ
    let W₂ : Opens M := Finset.univ.sup U'
    have hsup : Finset.univ.sup U = W₁ ⊔ W₂ := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      rfl
    have hW₁ : ∀ m, Module.Finite ℂ (RealSmoothSingularCohomology E W₁ m) := fun m ↦ by
      by_cases hne : (W₁ : Set M).Nonempty
      · have hs : ({0} : Finset (Fin (r + 1))).inf U = W₁ := by simp [W₁]
        have hne' : ((({0} : Finset (Fin (r + 1))).inf U : Opens M) : Set M).Nonempty := by
          rwa [hs]
        obtain ⟨e⟩ := hgood {0} (Finset.singleton_nonempty 0) hne'
        have hfinP : Module.Finite ℂ
            (RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} m) := by
          cases m with
          | zero => exact Module.Finite.equiv realSmoothSingularCohomology_punit_zero.{u}.symm
          | succ m' =>
            have := realSmoothSingularCohomology_punit_succ.{u} m'
            infer_instance
        have : Module.Finite ℂ
            (RealSmoothSingularCohomology E (({0} : Finset (Fin (r + 1))).inf U : Opens M) m) :=
          Module.Finite.equiv (e.smoothSingularEquiv m)
        exact Module.Finite.equiv ((opensEqDiffeo (E := E) hs).smoothSingularEquiv m).symm
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty W₁ := ⟨fun ⟨x, hx⟩ ↦ by
          have : x ∈ (∅ : Set M) := hne ▸ hx
          exact this⟩
        have : Subsingleton (RealSmoothSingularCohomology E W₁ m) :=
          realSmoothSingular_subsingleton_of_isEmpty (E := E) m
        infer_instance
    have hW₂ : ∀ m, Module.Finite ℂ (RealSmoothSingularCohomology E W₂ m) :=
      ih U' fun s hs hne ↦ by
        have hEq : (s.image Fin.succ).inf U = s.inf U' := by
          rw [Finset.inf_image]
          rfl
        have hne' : (((s.image Fin.succ).inf U : Opens M) : Set M).Nonempty := by rwa [hEq]
        obtain ⟨e⟩ := hgood (s.image Fin.succ) (hs.image Fin.succ) hne'
        exact ⟨hEq ▸ e⟩
    have hW₁₂ : ∀ m, Module.Finite ℂ (RealSmoothSingularCohomology E (W₁ ⊓ W₂ : Opens M) m) :=
      fun m ↦ by
        let U'' : Fin r → Opens M := fun i ↦ W₁ ⊓ U' i
        have hdist : W₁ ⊓ W₂ = Finset.univ.sup U'' :=
          opens_inf_finset_sup_local Finset.univ W₁ U'
        have hfin := ih U'' (fun s hs hne ↦ by
          have hEq : (insert 0 (s.image Fin.succ)).inf U = s.inf U'' := by
            rw [Finset.inf_insert, Finset.inf_image]
            exact opens_inf_finset_inf_local hs W₁ U'
          have hne' : (((insert 0 (s.image Fin.succ)).inf U : Opens M) : Set M).Nonempty := by
            rwa [hEq]
          obtain ⟨e⟩ := hgood (insert 0 (s.image Fin.succ)) (Finset.insert_nonempty _ _) hne'
          exact ⟨hEq ▸ e⟩) m
        exact Module.Finite.equiv ((opensEqDiffeo (E := E) hdist).smoothSingularEquiv m)
    have hfin_sup := realSmoothSingularCohomology_finite_union hW₁ hW₂ hW₁₂ k
    exact Module.Finite.equiv ((opensEqDiffeo (E := E) hsup).smoothSingularEquiv k)

/-- **Good-Cover Finite-Dimensionality Theorem for Smooth Singular Cohomology**:
if `M` admits a finite good cover, then `RealSmoothSingularCohomology E M k` is finite-dimensional
over `ℂ` in every degree `k : ℕ`. -/
theorem realSmoothSingularCohomology_finite_of_goodCover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {r : ℕ} {U : Fin r → Opens M} (hgood : IsGoodCover E r U) (k : ℕ) :
    Module.Finite ℂ (RealSmoothSingularCohomology E M k) := by
  have h1 := realSmoothSingularCohomology_finite_of_goodFamily r U hgood.inter_contractible k
  have htop : Module.Finite ℂ (RealSmoothSingularCohomology E (⊤ : Opens M) k) :=
    Module.Finite.equiv ((opensEqDiffeo (E := E) hgood.covers).smoothSingularEquiv k).symm
  exact Module.Finite.equiv ((opensTopDiffeo E M).smoothSingularEquiv k)

/-- **Faithfully-Flat Descent of Finite-Dimensionality from `ℂ ⊗_ℚ V` to `V`**:
if `Complexification V = ℂ ⊗_ℚ V` is finite-dimensional over `ℂ`, then `V` is finite-dimensional
over `ℚ`. -/
theorem module_finite_of_complexification_finite_rat {V : Type u} [AddCommGroup V] [Module ℚ V]
    (hfin : Module.Finite ℂ (Complexification V)) :
    Module.Finite ℚ V := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℂ) (M := Complexification V)
  have hex_fin : ∀ x : Complexification V, ∃ T : Finset V,
      ∀ (f : V →ₗ[ℚ] ℚ), (∀ v ∈ T, f v = 0) →
        TensorProduct.AlgebraTensorModule.lift
          { toFun := fun c : ℂ ↦
              { toFun := fun v : V ↦ c * (f v : ℂ)
                map_add' := fun a b ↦ by rw [map_add, Rat.cast_add, mul_add]
                map_smul' := fun q a ↦ by
                  rw [map_smul, RingHom.id_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
                  ring }
            map_add' := fun c₁ c₂ ↦ LinearMap.ext fun v ↦ add_mul c₁ c₂ _
            map_smul' := fun a c ↦ LinearMap.ext fun v ↦ by
              change (a * c) * (f v : ℂ) = a * (c * (f v : ℂ))
              ring } x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      refine ⟨{v}, fun f hf ↦ ?_⟩
      simp [hf v (Finset.mem_singleton_self v)]
    | add a b ha hb =>
      obtain ⟨Ta, hTa⟩ := ha
      obtain ⟨Tb, hTb⟩ := hb
      refine ⟨Ta ∪ Tb, fun f hf ↦ ?_⟩
      rw [map_add, hTa f fun v hv ↦ hf v (Finset.mem_union_left Tb hv),
        hTb f fun v hv ↦ hf v (Finset.mem_union_right Ta hv), add_zero]
  let T : Finset V := S.biUnion fun s ↦ (hex_fin s).choose
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  by_contra hv
  let W : Submodule ℚ V := Submodule.span ℚ (T : Set V)
  let q : V ⧸ W := Submodule.Quotient.mk v
  have hq_ne : q ≠ 0 := fun h0 ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace ℚ (V ⧸ W)
  have hcoord : ∃ i, b.repr q i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hq_ne
    exact b.repr.injective (Finsupp.ext fun i ↦ by rw [hall i, map_zero, Finsupp.zero_apply])
  obtain ⟨i, hi⟩ := hcoord
  let f : V →ₗ[ℚ] ℚ := (b.coord i).comp (Submodule.mkQ W)
  have hfT : ∀ t ∈ T, f t = 0 := fun t ht ↦ by
    change b.coord i (Submodule.Quotient.mk t) = 0
    have hmem : t ∈ W := Submodule.subset_span ht
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
  let F : Complexification V →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : ℂ ↦
          { toFun := fun u : V ↦ c * (f u : ℂ)
            map_add' := fun a b ↦ by rw [map_add, Rat.cast_add, mul_add]
            map_smul' := fun r a ↦ by
              rw [map_smul, RingHom.id_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
              ring }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun u ↦ add_mul c₁ c₂ _
        map_smul' := fun a c ↦ LinearMap.ext fun u ↦ by
          change (a * c) * (f u : ℂ) = a * (c * (f u : ℂ))
          ring }
  have hFS : ∀ s ∈ S, F s = 0 := fun s hs ↦
    (hex_fin s).choose_spec f fun t ht ↦ hfT t (Finset.mem_biUnion.mpr ⟨s, hs, ht⟩)
  have hF0 : F ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := by
    have hmem : ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ Submodule.span ℂ (S : Set (Complexification V)) := by
      rw [hS]
      trivial
    exact Submodule.span_induction hFS (map_zero F)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem
  have hf0 : (f v : ℂ) = 0 := by simpa [F] using hF0
  exact hi (Rat.cast_eq_zero.mp hf0)

/-- **Universal Finite-Dimensionality of Smooth Singular Cohomology on EVERY Smooth Projective
Variety `X / Spec ℂ`** (`∀ k : ℕ`). -/
theorem smoothProjective_smoothSingularCohomology_finite
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Module.Finite ℂ (SmoothSingularCohomology d (ComplexPoints toSpecC) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let := isManifold_real_infty d (ComplexPoints toSpecC)
  obtain ⟨r, U, hgood⟩ := exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)
  exact realSmoothSingularCohomology_finite_of_goodCover hgood k

/-- **Universal Finite-Dimensionality of `C^∞` de Rham Cohomology on EVERY Smooth Projective
Variety `X / Spec ℂ`** (`∀ k : ℕ`). -/
theorem smoothProjective_cinfDeRhamCohomology_finite
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Module.Finite ℂ (CInfDeRhamCohomology d (ComplexPoints toSpecC) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  have := smoothProjective_smoothSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  let e := LinearEquiv.ofBijective
    (cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) k)
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
  exact Module.Finite.equiv e.symm

/-- **UNIVERSAL FINITE-DIMENSIONALITY OF RATIONAL SINGULAR COHOMOLOGY `H^k_{sing}(X(ℂ), ℚ)`**
for **EVERY** smooth projective variety `X / Spec ℂ` and **EVERY** degree `k : ℕ`! -/
theorem smoothProjective_rationalSingularCohomology_finite
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  have := smoothProjective_cinfDeRhamCohomology_finite (d := d) (toSpecC := toSpecC) k
  exact module_finite_of_complexification_finite_rat
    (Module.Finite.equiv (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k))

/-- **UNIVERSAL FINITE-DIMENSIONALITY OF HARMONIC FORMS `ℋ^k(X(ℂ), g_e)`**
for **EVERY** smooth projective variety `X / Spec ℂ`, projective embedding `e : X ↪ ℙ^N_ℂ`, and
degree `k : ℕ` (proved directly from `harmonicToCInfDeRham_injective` + finite-dimensionality of
`H^k_{dR,C^∞}(X(ℂ), ℂ)` — ZERO elliptic PDEs)! -/
theorem smoothProjective_harmonicDeRhamForms_finite
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Module.Finite ℂ
      (HarmonicDeRhamForms (e.holomorphicImmersion (d := d)).inducedKahlerMetric k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  have := smoothProjective_cinfDeRhamCohomology_finite (d := d) (toSpecC := toSpecC) k
  exact Module.Finite.of_injective
    (harmonicToCInfDeRham (e.holomorphicImmersion (d := d)).inducedKahlerMetric k)
    (harmonicToCInfDeRham_injective (e.holomorphicImmersion (d := d)).inducedKahlerMetric)

-- === BÖLÜM 2: Kanonik C^∞ de Rham İzi, canonicalTraceTopC ≠ 0 & Çift Derece Nontriviality ===

/-- **Canonical Top-Degree `C^∞` de Rham Orientation Trace**
`cinfDeRhamTraceTop : H^{2n}_{dR,C^∞}(M, ℂ) →ₗ[ℂ] ℂ`, descending `manifoldIntegral n M` along
`CInfExactForms n M (2 * n)` via Global Manifold Stokes' Theorem! -/
def cinfDeRhamTraceTop (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    CInfDeRhamCohomology n M (2 * n) →ₗ[ℂ] ℂ :=
  Submodule.liftQ (CInfExactForms n M (2 * n))
    ((manifoldIntegral n M).comp (CInfClosedForms n M (2 * n)).subtype)
    (by
      intro α hα
      rcases n with _ | n
      · change α ∈ (⊥ : Submodule ℂ (CInfClosedForms 0 M 0)) at hα
        rw [Submodule.mem_bot] at hα
        rw [hα]
        exact Submodule.zero_mem _
      · obtain ⟨η, hη⟩ := hα
        have hcast : α.val =
            CInfDifferentialForm.castDeg (by omega : 2 * (n + 1) - 1 + 1 = 2 * (n + 1))
              (cinfExtDeriv (n + 1) M (2 * (n + 1) - 1) η) := by
          apply CInfDifferentialForm.ext
          intro e he w
          ext v
          have h1 : (cinfExtDeriv (n + 1) M (2 * n + 1) η).inChart e he w =
              α.val.inChart e he w :=
            congrArg (fun f : CInfDifferentialForm (n + 1) M (2 * (n + 1)) ↦
              f.inChart e he w) hη
          change α.val.inChart e he w v =
            altDomCast (by omega : 2 * (n + 1) - 1 + 1 = 2 * (n + 1))
              ((cinfExtDeriv (n + 1) M (2 * (n + 1) - 1) η).inChart e he w) v
          rw [altDomCast_apply, ← h1]
          rfl
        change manifoldIntegral (n + 1) M α.val = 0
        rw [hcast]
        exact manifoldIntegral_cinfExtDeriv_eq_zero (Nat.succ_pos n) η)

@[simp]
lemma cinfDeRhamTraceTop_cinfDeRhamClass {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (η : CInfDifferentialForm n M (2 * n)) (hη : cinfExtDeriv n M (2 * n) η = 0) :
    cinfDeRhamTraceTop n M (cinfDeRhamClass η hη) = manifoldIntegral n M η :=
  rfl

lemma cinfDeRhamTraceTop_comp_deRhamToCInfDeRham (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    (cinfDeRhamTraceTop n M).comp (deRhamToCInfDeRham n M (2 * n)) = deRhamTraceTop n M := by
  apply LinearMap.ext
  intro x
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- **UNIVERSAL CANONICAL TOP-DEGREE ORIENTATION TRACE ON EVERY SMOOTH PROJECTIVE VARIETY**:
`ℂ ⊗_ℚ H^{2d}_{sing}(X(ℂ), ℚ) →ₗ[ℂ] ℂ`, defined unconditionally by composing `cinfDeRhamTraceTop`
with the inverse of `smoothProjective_deRhamIso (2 * d)`. -/
def smoothProjective_canonicalTraceTopC {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d))
      →ₗ[ℂ] ℂ :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  (cinfDeRhamTraceTop d (ComplexPoints toSpecC)).comp
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)).symm.toLinearMap

/-- **UNIVERSAL NON-VANISHING OF THE CANONICAL COMPLEXIFIED ORIENTATION TRACE**:
for EVERY nonempty smooth projective variety `X / Spec ℂ`,
`smoothProjective_canonicalTraceTopC ≠ 0`! -/
theorem smoothProjective_canonicalTraceTopC_ne_zero {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC]
    [Nonempty (ComplexPoints toSpecC)] :
    smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC) ≠ 0 := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let ι := e.holomorphicImmersion (d := d)
  let x : Complexification
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d)) :=
    smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)
      (deRhamToCInfDeRham d (ComplexPoints toSpecC) (2 * d)
        (deRhamClass ι.inducedVolumeForm ι.inducedVolumeForm_closed))
  intro h0
  have hval : smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC) x = 0 := by
    rw [h0, LinearMap.zero_apply]
  have heq : smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC) x =
      smoothManifoldIntegral d (ComplexPoints toSpecC) ι.inducedVolumeForm := by
    dsimp only [smoothProjective_canonicalTraceTopC, x]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    have hcomp := LinearMap.congr_fun
      (cinfDeRhamTraceTop_comp_deRhamToCInfDeRham d (ComplexPoints toSpecC))
      (deRhamClass ι.inducedVolumeForm ι.inducedVolumeForm_closed)
    simpa [deRhamTraceTop_deRhamClass] using hcomp
  have hpos : 0 < (smoothManifoldIntegral d (ComplexPoints toSpecC) ι.inducedVolumeForm).re :=
    inducedVolumeForm_integral_pos ι
  rw [← heq, hval, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **UNIVERSAL EVEN-DEGREE RATIONAL SINGULAR COHOMOLOGY NONTRIVIALITY**:
for EVERY nonempty smooth projective variety `X / Spec ℂ` of dimension `d` and EVERY `m ≤ d`,
`H^{2m}_{sing}(X(ℂ), ℚ)` is provably `Nontrivial`! -/
theorem smoothProjective_nontrivial_rationalSingularCohomology_even {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC]
    [Nonempty (ComplexPoints toSpecC)] {m : ℕ} (hm : m ≤ d) :
    Nontrivial (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * m)) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let g := (e.holomorphicImmersion (d := d)).inducedKahlerMetric
  let α : HarmonicDeRhamForms g (2 * m) :=
    ⟨globalTwoFormPower g.kahlerForm m, kahlerPower_harmonic hm g⟩
  have hα_ne : α ≠ 0 := by
    intro h0
    apply kahlerPower_deRhamClass_ne_zero hm g
    have hval : globalTwoFormPower g.kahlerForm m = 0 := congrArg Subtype.val h0
    change deRhamClass (globalTwoFormPower g.kahlerForm m) _ = 0
    simp_rw [hval]
    rfl
  have hcinf_ne : harmonicToCInfDeRham g (2 * m) α ≠ 0 := fun h0 ↦
    hα_ne ((harmonicToCInfDeRham_injective g) (h0.trans (map_zero _).symm))
  let y := smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * m)
    (harmonicToCInfDeRham g (2 * m) α)
  have hy_ne : y ≠ 0 := fun h0 ↦
    hcinf_ne ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * m)).injective
      (h0.trans (LinearEquiv.map_zero _).symm))
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hy0 : y = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul c v =>
      rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb =>
      rw [ha, hb, add_zero]
  exact hy_ne hy0

-- === BÖLÜM 3: C^∞ de Rham Dış Çarpımı ve Evrensel Poincaré İntegrasyon Eşleşmesi ===

@[simp]
lemma cinfWedge_inChart {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (cinfWedge n M p q α β).inChart e he w = altWedge (α.inChart e he w) (β.inChart e he w) :=
  rfl

lemma cinfWedge_add_left {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α₁ α₂ : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    cinfWedge n M p q (α₁ + α₂) β = cinfWedge n M p q α₁ β + cinfWedge n M p q α₂ β := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_add_left (α₁.inChart e he w) (α₂.inChart e he w) (β.inChart e he w)

lemma cinfWedge_add_right {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β₁ β₂ : CInfDifferentialForm n M q) :
    cinfWedge n M p q α (β₁ + β₂) = cinfWedge n M p q α β₁ + cinfWedge n M p q α β₂ := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_add_right (α.inChart e he w) (β₁.inChart e he w) (β₂.inChart e he w)

lemma cinfWedge_smul_left {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (c : ℂ) (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    cinfWedge n M p q (c • α) β = c • cinfWedge n M p q α β := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_smul_left c (α.inChart e he w) (β.inChart e he w)

lemma cinfWedge_smul_right {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (c : ℂ) (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    cinfWedge n M p q α (c • β) = c • cinfWedge n M p q α β := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_smul_right c (α.inChart e he w) (β.inChart e he w)

lemma cinfWedge_zero_left {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (β : CInfDifferentialForm n M q) :
    cinfWedge n M p q 0 β = 0 := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_zero_left_form (β.inChart e he w)

/-- Graded skew-commutativity of the `C^∞` wedge product:
`β ∧ α = (-1)^{p * q} • (α ∧ β)`. -/
theorem cinfWedge_comm {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    CInfDifferentialForm.castDeg (Nat.add_comm q p) (cinfWedge n M q p β α) =
      ((-1 : ℂ) ^ (p * q)) • cinfWedge n M p q α β := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_comm (α.inChart e he w) (β.inChart e he w)

lemma cinfWedge_toCInf {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M p) (β : SmoothDifferentialForm n M q) :
    cinfWedge n M p q (SmoothDifferentialForm.toCInf p α) (SmoothDifferentialForm.toCInf q β) =
      SmoothDifferentialForm.toCInf (p + q) (globalWedge n M p q α β) := by
  apply CInfDifferentialForm.ext
  intro e he w
  rfl

lemma cinfExtDeriv_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : CInfDifferentialForm n M a) :
    cinfExtDeriv n M b (CInfDifferentialForm.castDeg h α) =
      CInfDifferentialForm.castDeg (congrArg (· + 1) h) (cinfExtDeriv n M a α) := by
  subst h
  have h1 : CInfDifferentialForm.castDeg rfl α = α := by
    apply CInfDifferentialForm.ext
    intro e he w
    exact altDomCast_rfl (α.inChart e he w)
  have h2 : CInfDifferentialForm.castDeg rfl (cinfExtDeriv n M a α) = cinfExtDeriv n M a α := by
    apply CInfDifferentialForm.ext
    intro e he w
    exact altDomCast_rfl ((cinfExtDeriv n M a α).inChart e he w)
  rw [h1, h2]

/-- Degree-cast `ℂ`-linear equivalence on `CInfDeRhamCohomology`. -/
def cinfDeRhamCastDeg {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : p = q) :
    CInfDeRhamCohomology n M p ≃ₗ[ℂ] CInfDeRhamCohomology n M q := by
  subst h
  exact LinearEquiv.refl ℂ _

lemma cinfDeRhamCastDeg_cinfDeRhamClass {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : p = q) (α : CInfDifferentialForm n M p) (hα : cinfExtDeriv n M p α = 0) :
    cinfDeRhamCastDeg h (cinfDeRhamClass α hα) =
      cinfDeRhamClass (CInfDifferentialForm.castDeg h α) (by
        rw [cinfExtDeriv_castDeg, hα, map_zero]) := by
  subst h
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  apply CInfDifferentialForm.ext
  intro e he w
  exact (altDomCast_rfl (α.inChart e he w)).symm

lemma cinfWedge_closed {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {α : CInfDifferentialForm n M p} {β : CInfDifferentialForm n M q}
    (hα : cinfExtDeriv n M p α = 0) (hβ : cinfExtDeriv n M q β = 0) :
    cinfExtDeriv n M (p + q) (cinfWedge n M p q α β) = 0 := by
  rw [cinfExtDeriv_wedge, hα, hβ, cinfWedge_zero_left, cinfWedge_zero_right, map_zero,
    smul_zero, add_zero]

/-- **Induced Bilinear Wedge Product on `C^∞` de Rham Cohomology**:
`H^p_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^q_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^{p+q}_{dR,C^∞}(M, ℂ)`. -/
def cinfDeRhamWedge (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) :
    CInfDeRhamCohomology n M p →ₗ[ℂ]
      CInfDeRhamCohomology n M q →ₗ[ℂ]
        CInfDeRhamCohomology n M (p + q) :=
  let rightMap : CInfClosedForms n M p →ₗ[ℂ]
      (CInfDeRhamCohomology n M q →ₗ[ℂ] CInfDeRhamCohomology n M (p + q)) :=
    { toFun := fun α ↦
        Submodule.liftQ (CInfExactForms n M q)
          { toFun := fun β ↦
              cinfDeRhamClass (cinfWedge n M p q α.val β.val) (cinfWedge_closed α.prop β.prop)
            map_add' := fun β₁ β₂ ↦ by
              change Submodule.Quotient.mk _ =
                Submodule.Quotient.mk _ + Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_add]
              congr 1
              apply Subtype.ext
              exact cinfWedge_add_right α.val β₁.val β₂.val
            map_smul' := fun c β ↦ by
              change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_smul]
              congr 1
              apply Subtype.ext
              exact cinfWedge_smul_right c α.val β.val }
          (by
            intro β hβ
            rw [LinearMap.mem_ker]
            cases q with
            | zero =>
              rw [CInfExactForms, Submodule.mem_bot] at hβ
              subst hβ
              change Submodule.Quotient.mk _ = 0
              rw [Submodule.Quotient.mk_eq_zero]
              have h0 :
                  (⟨cinfWedge n M p 0 α.val (0 : CInfClosedForms n M 0).val,
                    cinfWedge_closed α.prop (0 : CInfClosedForms n M 0).prop⟩ :
                    CInfClosedForms n M (p + 0)) = 0 :=
                Subtype.ext (cinfWedge_zero_right α.val)
              exact h0.symm ▸ Submodule.zero_mem _
            | succ q' =>
              obtain ⟨ζ, hζ⟩ := hβ
              change Submodule.Quotient.mk _ = 0
              rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨((-1 : ℂ) ^ p) • cinfWedge n M p q' α.val ζ, ?_⟩
              have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]
                norm_num
              change cinfExtDeriv n M (p + q')
                (((-1 : ℂ) ^ p) • cinfWedge n M p q' α.val ζ) = cinfWedge n M p (q' + 1) α.val β.val
              rw [map_smul, cinfExtDeriv_wedge, show cinfExtDeriv n M p α.val = 0 from α.prop,
                cinfWedge_zero_left, map_zero, zero_add, smul_smul, hsq, one_smul, hζ]
              rfl)
      map_add' := fun α₁ α₂ ↦ by
        apply LinearMap.ext
        intro y
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [LinearMap.add_apply]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        exact cinfWedge_add_left α₁.val α₂.val β.val
      map_smul' := fun c α ↦ by
        apply LinearMap.ext
        intro y
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [LinearMap.smul_apply, RingHom.id_apply]
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        exact cinfWedge_smul_left c α.val β.val }
  Submodule.liftQ (CInfExactForms n M p) rightMap (by
    intro α hα
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    cases p with
    | zero =>
      rw [CInfExactForms, Submodule.mem_bot] at hα
      subst hα
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have h0 :
          (⟨cinfWedge n M 0 q (0 : CInfClosedForms n M 0).val β.val,
            cinfWedge_closed (0 : CInfClosedForms n M 0).prop β.prop⟩ :
            CInfClosedForms n M (0 + q)) = 0 :=
        Subtype.ext (cinfWedge_zero_left β.val)
      exact h0.symm ▸ Submodule.zero_mem _
    | succ p' =>
      obtain ⟨ξ, hξ⟩ := hα
      change cinfDeRhamClass (cinfWedge n M (p' + 1) q α.val β.val) _ = 0
      apply (cinfDeRhamCastDeg (Nat.succ_add p' q)).injective
      rw [cinfDeRhamCastDeg_cinfDeRhamClass, LinearEquiv.map_zero]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨cinfWedge n M p' q ξ β.val, ?_⟩
      change cinfExtDeriv n M (p' + q) (cinfWedge n M p' q ξ β.val) =
        CInfDifferentialForm.castDeg (Nat.succ_add p' q) (cinfWedge n M (p' + 1) q α.val β.val)
      rw [cinfExtDeriv_wedge, show cinfExtDeriv n M q β.val = 0 from β.prop,
        cinfWedge_zero_right, smul_zero, add_zero, hξ]
      rfl)

@[simp]
lemma cinfDeRhamWedge_cinfDeRhamClass {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (hα : cinfExtDeriv n M p α = 0)
    (β : CInfDifferentialForm n M q) (hβ : cinfExtDeriv n M q β = 0) :
    cinfDeRhamWedge n M p q (cinfDeRhamClass α hα) (cinfDeRhamClass β hβ) =
      cinfDeRhamClass (cinfWedge n M p q α β) (cinfWedge_closed hα hβ) :=
  rfl

/-- Graded skew-commutativity of the wedge product on `C^∞` de Rham cohomology:
`[β] ∧ [α] = (-1)^{p * q} • ([α] ∧ [β])`. -/
theorem cinfDeRhamWedge_comm {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x : CInfDeRhamCohomology n M p) (y : CInfDeRhamCohomology n M q) :
    cinfDeRhamCastDeg (Nat.add_comm q p) (cinfDeRhamWedge n M q p y x) =
      ((-1 : ℂ) ^ (p * q)) • cinfDeRhamWedge n M p q x y := by
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hα' : cinfExtDeriv n M p α = 0 := hα
  have hβ' : cinfExtDeriv n M q β = 0 := hβ
  change cinfDeRhamCastDeg (Nat.add_comm q p)
      (cinfDeRhamWedge n M q p (cinfDeRhamClass β hβ') (cinfDeRhamClass α hα')) =
    ((-1 : ℂ) ^ (p * q)) •
      cinfDeRhamWedge n M p q (cinfDeRhamClass α hα') (cinfDeRhamClass β hβ')
  rw [cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamWedge_cinfDeRhamClass,
    cinfDeRhamCastDeg_cinfDeRhamClass]
  change Submodule.Quotient.mk _ = ((-1 : ℂ) ^ (p * q)) • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  exact cinfWedge_comm α β

/-- **Universal Poincaré Integration Pairing on `C^∞` de Rham Cohomology**:
`(x, y) ↦ ∫_M x ∧ y : H^k_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^{2n-k}_{dR,C^∞}(M, ℂ) →ₗ[ℂ] ℂ`. -/
def deRhamPoincarePairing (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] {k : ℕ} (hk : k ≤ 2 * n) :
    CInfDeRhamCohomology n M k →ₗ[ℂ]
      CInfDeRhamCohomology n M (2 * n - k) →ₗ[ℂ] ℂ where
  toFun x :=
    ((cinfDeRhamTraceTop n M).comp
      (cinfDeRhamCastDeg (Nat.add_sub_of_le hk)).toLinearMap).comp
        (cinfDeRhamWedge n M k (2 * n - k) x)
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

lemma deRhamPoincarePairing_cinfDeRhamClass {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : CInfDifferentialForm n M k) (hα : cinfExtDeriv n M k α = 0)
    (β : CInfDifferentialForm n M (2 * n - k)) (hβ : cinfExtDeriv n M (2 * n - k) β = 0) :
    deRhamPoincarePairing n M hk (cinfDeRhamClass α hα) (cinfDeRhamClass β hβ) =
      manifoldIntegral n M
        (CInfDifferentialForm.castDeg (Nat.add_sub_of_le hk)
          (cinfWedge n M k (2 * n - k) α β)) := by
  dsimp only [deRhamPoincarePairing]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cinfDeRhamWedge_cinfDeRhamClass, cinfDeRhamCastDeg_cinfDeRhamClass,
    cinfDeRhamTraceTop_cinfDeRhamClass]

lemma deRhamPoincarePairing_deRhamClass {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : SmoothDifferentialForm n M k) (hα : globalExtDeriv n M k α = 0)
    (β : SmoothDifferentialForm n M (2 * n - k))
    (hβ : globalExtDeriv n M (2 * n - k) β = 0) :
    deRhamPoincarePairing n M hk
        (deRhamToCInfDeRham n M k (deRhamClass α hα))
        (deRhamToCInfDeRham n M (2 * n - k) (deRhamClass β hβ)) =
      smoothManifoldIntegral n M
        (SmoothDifferentialForm.castDeg (Nat.add_sub_of_le hk)
          (globalWedge n M k (2 * n - k) α β)) := by
  change deRhamPoincarePairing n M hk
    (cinfDeRhamClass (SmoothDifferentialForm.toCInf k α) _)
    (cinfDeRhamClass (SmoothDifferentialForm.toCInf (2 * n - k) β) _) = _
  rw [deRhamPoincarePairing_cinfDeRhamClass, cinfWedge_toCInf]
  change manifoldIntegral n M _ = manifoldIntegral n M _
  congr 1

/-- Helper: if `α` is harmonic on a compact Kähler manifold `(M, g)`, then `⋆(conj α)` is closed!
-/
private lemma globalExtDeriv_hodgeStar_conj_of_harmonic {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) :
    globalExtDeriv n M (2 * n - k) (globalHodgeStar g k (conjForm n M k α)) = 0 := by
  cases k with
  | zero =>
    exact smoothDifferentialForm_eq_zero_of_gt (by omega : 2 * n < 2 * n - 0 + 1) _
  | succ k' =>
    have hdstar0 : globalDStar g k' α = 0 := ((harmonicDeRham_succ_iff g α).mp hα).2
    let γ : SmoothDifferentialForm n M (2 * n - (k' + 1)) :=
      globalHodgeStar g (k' + 1) (conjForm n M (k' + 1) α)
    have hconj_dstar : conjForm n M k' (globalDStar g k' α) = 0 := by
      rw [hdstar0, map_zero]
    have h1 : SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')
        (globalHodgeStar g (2 * n - (k' + 1) + 1)
          (globalExtDeriv n M (2 * n - (k' + 1)) γ)) = 0 := by
      dsimp only [globalDStar] at hconj_dstar
      simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_neg, neg_eq_zero] at hconj_dstar
      have hconj_cast : ∀ {a b : ℕ} (h : a = b) (ζ : SmoothDifferentialForm n M a),
          conjForm n M b (SmoothDifferentialForm.castDeg h ζ) =
            SmoothDifferentialForm.castDeg h (conjForm n M a ζ) := fun {_ _} _ _ ↦ by
        ext e he w v
        rfl
      rw [hconj_cast, ← globalHodgeStar_conj, ← globalExtDeriv_conjForm,
        ← globalHodgeStar_conj] at hconj_dstar
      exact hconj_dstar
    have h2 : globalHodgeStar g (2 * n - (k' + 1) + 1)
        (globalExtDeriv n M (2 * n - (k' + 1)) γ) = 0 :=
      (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')).injective
        (by rw [map_zero]; exact h1)
    have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k' + 1) + 1 ≤ 2 * n) g
      (globalExtDeriv n M (2 * n - (k' + 1)) γ)
    rw [h2, map_zero] at hinv
    have hsign : ((-1 : ℂ) ^ (2 * n - (k' + 1) + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast0 : SmoothDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (2 * n - (k' + 1) + 1)) = 2 * n - (k' + 1) + 1)
        (0 : SmoothDifferentialForm n M (2 * n - (2 * n - (2 * n - (k' + 1) + 1)))) = 0 :=
      map_zero _
    rw [hcast0] at hinv
    exact smul_eq_zero.mp hinv.symm |>.resolve_left hsign

/-- **Strict Positivity of the Poincaré Pairing on Nonzero Harmonic Forms**:
for EVERY compact Kähler manifold `(M, g)`, `k ≤ 2n`, and nonzero harmonic `k`-form `α`,
pairing `[α]` with `[⋆(conj α)]` gives `⟪α, α⟫_{L²}` with strictly positive real part! -/
theorem harmonic_poincarePairing_pos {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : HarmonicDeRhamForms g k} (hα : α ≠ 0) :
    ∃ y : CInfDeRhamCohomology n M (2 * n - k),
      0 < (deRhamPoincarePairing n M hk (harmonicToCInfDeRham g k α) y).re := by
  let β : SmoothDifferentialForm n M (2 * n - k) := globalHodgeStar g k (conjForm n M k α.val)
  have hβ_closed : globalExtDeriv n M (2 * n - k) β = 0 :=
    globalExtDeriv_hodgeStar_conj_of_harmonic hk g α.prop
  refine ⟨deRhamToCInfDeRham n M (2 * n - k) (deRhamClass β hβ_closed), ?_⟩
  change 0 < (deRhamPoincarePairing n M hk
    (deRhamToCInfDeRham n M k (deRhamClass α.val (harmonicDeRham_closed g α.prop)))
    (deRhamToCInfDeRham n M (2 * n - k) (deRhamClass β hβ_closed))).re
  rw [deRhamPoincarePairing_deRhamClass hk, ← formL2Inner_of_le hk g α.val α.val]
  exact formL2Inner_self_pos g (fun h0 ↦ hα (Subtype.ext h0))

/-- **Non-Degeneracy of the Poincaré Pairing on Harmonic Cohomology Classes**:
for EVERY compact Kähler manifold `(M, g)`, `k ≤ 2n`, and nonzero harmonic `k`-form `α`,
the functional `deRhamPoincarePairing n M hk (harmonicToCInfDeRham g k α)` is nonzero! -/
theorem harmonic_poincarePairing_nondegenerate {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : HarmonicDeRhamForms g k} (hα : α ≠ 0) :
    deRhamPoincarePairing n M hk (harmonicToCInfDeRham g k α) ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := harmonic_poincarePairing_pos hk g hα
  rw [h0, LinearMap.zero_apply, Complex.zero_re] at hy
  exact lt_irrefl 0 hy

private lemma bidegreeForms_eq_bot_of_deg_lt {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hkp : k < p) :
    BidegreeForms n M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨α, rfl⟩
  ext e he w v
  have hemp : Finset.powersetCard p (Finset.univ : Finset (Fin k)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hkp)
  change ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)),
    slotProjVal S (α.inChart e he w) v = 0
  rw [hemp, Finset.sum_empty]

/-- **Bidegree Selection Rule for the Poincaré Integration Pairing**:
if `α ∈ Ω^{p, k - p}(M)` and `β ∈ Ω^{r, (2n - k) - r}(M)` are closed with `p + r ≠ n`, then
`∫_M α ∧ β = 0`! -/
theorem deRhamPoincarePairing_bidegree_eq_zero {n k p r : ℕ} (hk : k ≤ 2 * n) (hpr : p + r ≠ n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] [CompactSpace M] [T2Space M]
    {α : SmoothDifferentialForm n M k} (hα : globalExtDeriv n M k α = 0)
    (hαp : α ∈ BidegreeForms n M k p)
    {β : SmoothDifferentialForm n M (2 * n - k)} (hβ : globalExtDeriv n M (2 * n - k) β = 0)
    (hβr : β ∈ BidegreeForms n M (2 * n - k) r) :
    deRhamPoincarePairing n M hk
      (deRhamToCInfDeRham n M k (deRhamClass α hα))
      (deRhamToCInfDeRham n M (2 * n - k) (deRhamClass β hβ)) = 0 := by
  rw [deRhamPoincarePairing_deRhamClass hk]
  by_cases hp : p ≤ k
  · by_cases hr : r ≤ 2 * n - k
    · have hwedge : globalWedge n M k (2 * n - k) α β ∈
          BidegreeForms n M (k + (2 * n - k)) (p + r) :=
        globalWedge_mem_bidegreeForms hp hr hαp hβr
      have hgt : n < p + r ∨ n < (k + (2 * n - k)) - (p + r) := by omega
      have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
        (k := k + (2 * n - k)) (p := p + r) hgt
      rw [hbot, Submodule.mem_bot] at hwedge
      rw [hwedge, map_zero, map_zero]
    · have hbot := bidegreeForms_eq_bot_of_deg_lt (n := n) (M := M) (by omega : 2 * n - k < r)
      rw [hbot, Submodule.mem_bot] at hβr
      rw [hβr, map_zero, map_zero, map_zero]
  · have hbot := bidegreeForms_eq_bot_of_deg_lt (n := n) (M := M) (by omega : k < p)
    rw [hbot, Submodule.mem_bot] at hαp
    rw [hαp, map_zero, LinearMap.zero_apply, map_zero, map_zero]

end HodgeConjecture.Cohomology

-- === BÖLÜM 4: SmoothProjectiveHodgePackage Nokta-Notasyonu Sarmalayıcıları ===

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- **Universal Finite-Dimensionality of `H^k_{sing}(X(ℂ), ℚ)`** on EVERY
`SmoothProjectiveHodgePackage` (`∀ k : ℕ`). -/
theorem rationalSingularCohomology_finite (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    Module.Finite ℚ (RationalSingularCohomology X.analyticSpace k) :=
  smoothProjective_rationalSingularCohomology_finite (d := X.dim) (toSpecC := X.toSpecC) k

/-- **Universal Finite-Dimensionality of `H^k_{dR,C^∞}(X(ℂ), ℂ)`** on EVERY
`SmoothProjectiveHodgePackage` (`∀ k : ℕ`). -/
theorem cinfDeRhamCohomology_finite (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    letI := X.chartedSpace
    letI := X.isManifold
    Module.Finite ℂ (CInfDeRhamCohomology X.dim (ComplexPoints X.toSpecC) k) :=
  smoothProjective_cinfDeRhamCohomology_finite (d := X.dim) (toSpecC := X.toSpecC) k

/-- **Universal Finite-Dimensionality of Harmonic Forms `ℋ^k(X(ℂ), g)`** on EVERY
`SmoothProjectiveHodgePackage` (`∀ k : ℕ`). -/
theorem harmonicDeRhamForms_finite (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    letI := X.chartedSpace
    letI := X.isManifold
    Module.Finite ℂ (HarmonicDeRhamForms X.kahlerMetric k) :=
  smoothProjective_harmonicDeRhamForms_finite (d := X.dim) (toSpecC := X.toSpecC)
    X.projEmbedding k

/-- **Universal Canonical Complexified Top-Degree Orientation Trace** on EVERY
`SmoothProjectiveHodgePackage`: `ℂ ⊗_ℚ H^{2n}_{sing}(X(ℂ), ℚ) →ₗ[ℂ] ℂ`. -/
def canonicalTraceTopC (X : SmoothProjectiveHodgePackage.{u}) :
    Complexification (RationalSingularCohomology X.analyticSpace (2 * X.dim)) →ₗ[ℂ] ℂ :=
  smoothProjective_canonicalTraceTopC (d := X.dim) (toSpecC := X.toSpecC)

/-- **Universal Non-Vanishing of `X.canonicalTraceTopC`** on EVERY `SmoothProjectiveHodgePackage`!
-/
theorem canonicalTraceTopC_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    X.canonicalTraceTopC ≠ 0 := by
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact smoothProjective_canonicalTraceTopC_ne_zero (d := X.dim) (toSpecC := X.toSpecC)

/-- **Universal Even-Degree Rational Singular Cohomology Nontriviality** on EVERY
`SmoothProjectiveHodgePackage` (`∀ m ≤ X.dim`). -/
theorem nontrivial_rationalSingularCohomology_even (X : SmoothProjectiveHodgePackage.{u})
    {m : ℕ} (hm : m ≤ X.dim) :
    Nontrivial (RationalSingularCohomology X.analyticSpace (2 * m)) := by
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact smoothProjective_nontrivial_rationalSingularCohomology_even
    (d := X.dim) (toSpecC := X.toSpecC) hm

/-- **Universal Poincaré Integration Pairing on `C^∞` de Rham Cohomology** for EVERY
`SmoothProjectiveHodgePackage` (`k ≤ 2 * X.dim`). -/
def poincarePairing (X : SmoothProjectiveHodgePackage.{u}) {k : ℕ} (hk : k ≤ 2 * X.dim) :
    letI := X.chartedSpace
    letI := X.isManifold
    CInfDeRhamCohomology X.dim (ComplexPoints X.toSpecC) k →ₗ[ℂ]
      CInfDeRhamCohomology X.dim (ComplexPoints X.toSpecC) (2 * X.dim - k) →ₗ[ℂ] ℂ :=
  letI := X.chartedSpace
  letI := X.isManifold
  deRhamPoincarePairing X.dim (ComplexPoints X.toSpecC) hk

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
