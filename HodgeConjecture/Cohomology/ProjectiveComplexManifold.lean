/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cycles.ProjectiveAnalytification
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sub-phase 3A: Complex Analytic Manifold Atlas & Fubini–Study Kähler Metric on `ℙ^N_ℂ`

This module implements **Sub-phase 3A** of the Zero-Interface-Trap Roadmap (Item 3 — Canonical
Hodge Decomposition):

1. **Holomorphic Complex Manifold Atlas on `ℙ^N_ℂ(ℂ)` (`ComplexPoints (projSpaceToSpecC N)`) and
   `ℂℙ^N` (`ComplexProjectiveSpace N`)**:
   - Promotes our Phase 15.5 affine Euclidean chart homeomorphisms
     `projChartHomeomorph N i : D₊(X_i)(ℂ) ≃ₜ (Fin N → ℂ)` into Mathlib
     `OpenPartialHomeomorph`s `projSpaceOpenChart N i`.
   - Computes the exact chart-overlap transition formula on `D₊(X_i) ∩ D₊(X_j)`:
     `(e_i⁻¹ ≫ₕ e_j)(w)_k = (insertNth i 1 w)(j.succAbove k) / (insertNth i 1 w) j`
     and proves that every transition map is **complex analytic (`ContDiffOn ℂ ω`)**.
   - Instantiates Mathlib's **`ChartedSpace (Fin N → ℂ)`** and
     **`IsManifold (𝓘(ℂ, Fin N → ℂ)) ω`** on BOTH `ComplexPoints (projSpaceToSpecC.{u} N)` and
     `ComplexProjectiveSpace N`!
   - Applies Mathlib's Complex Liouville Theorem (`MDifferentiable.exists_eq_const_of_compactSpace`)
     to prove **`holomorphic_on_projSpace_is_const`**: every global holomorphic function on
     `ℙ^N_ℂ(ℂ)` is constant!
2. **Global Fubini–Study Hermitian Metric & Kähler `(1, 1)`-Form on `ℂℙ^N`**:
   - Defines the homogeneous Fubini–Study Hermitian tensor `fubiniStudyHomogForm Z U V` on
     `ℂ^{N+1} \ {0}`, proving **exact scaling invariance** (`fubiniStudyHomogForm_smul`) and
     **radial tangent annihilation** (`fubiniStudyHomogForm_add_radial`) — establishing invariance
     under all holomorphic chart transitions on `ℂℙ^N`.
   - Defines the affine chart Fubini–Study Hermitian metric `fubiniStudyForm z u v` and proves
     `fubiniStudyForm_eq_homog`, Hermitian symmetry (`fubiniStudyForm_conj_symm`), and **strict
     positive-definiteness** (`fubiniStudyForm_pos`) via the exact complex Lagrange identity.
   - Defines the Fubini–Study Kähler `(1, 1)`-form `fubiniStudyKahlerForm z u v` and proves
     skew-symmetry, `J`-invariance (`ω(i u, i v) = ω(u, v)`), and strict Kähler positivity
     (`0 < (ω(u, i u)).re` for all `u ≠ 0`).
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles CategoryTheory AlgebraicGeometry Topology Set Filter Function
open scoped Manifold ContDiff LinearAlgebra.Projectivization

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

-- === SECTION 1: Construction of OpenPartialHomeomorph from Open Subtype Homeomorphism ===

open Classical in
/-- Promote a homeomorphism `h : U ≃ₜ Y` on an open subset `U ⊆ X` (with `Nonempty Y`) into an
`OpenPartialHomeomorph X Y` with `source = U` and `target = Set.univ`. -/
def openPartialHomeomorphOfOpenSubtype {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Inhabited Y] {U : Set X} (hU : IsOpen U) (h : U ≃ₜ Y) :
    OpenPartialHomeomorph X Y where
  toFun x := if hx : x ∈ U then h ⟨x, hx⟩ else default
  invFun y := (h.symm y).val
  source := U
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' y _ := (h.symm y).property
  left_inv' x hx := by
    simp only [hx, ↓reduceDIte, h.symm_apply_apply]
  right_inv' y _ := by
    simp only [(h.symm y).property, ↓reduceDIte]
    exact h.apply_symm_apply y
  open_source := hU
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict (fun x ↦ if hx : x ∈ U then h ⟨x, hx⟩ else default) = h := by
      ext ⟨x, hx⟩
      simp [hx]
    rw [hEq]
    exact h.continuous
  continuousOn_invFun := (continuous_subtypeVal.comp h.symm.continuous).continuousOn

@[simp]
lemma openPartialHomeomorphOfOpenSubtype_source {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Inhabited Y] {U : Set X} (hU : IsOpen U) (h : U ≃ₜ Y) :
    (openPartialHomeomorphOfOpenSubtype hU h).source = U :=
  rfl

@[simp]
lemma openPartialHomeomorphOfOpenSubtype_target {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Inhabited Y] {U : Set X} (hU : IsOpen U) (h : U ≃ₜ Y) :
    (openPartialHomeomorphOfOpenSubtype hU h).target = Set.univ :=
  rfl

@[simp]
lemma openPartialHomeomorphOfOpenSubtype_apply_of_mem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Inhabited Y] {U : Set X} (hU : IsOpen U) (h : U ≃ₜ Y)
    {x : X} (hx : x ∈ U) :
    openPartialHomeomorphOfOpenSubtype hU h x = h ⟨x, hx⟩ := by
  classical
  change (if hx' : x ∈ U then h ⟨x, hx'⟩ else default) = h ⟨x, hx⟩
  simp [hx]

@[simp]
lemma openPartialHomeomorphOfOpenSubtype_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Inhabited Y] {U : Set X} (hU : IsOpen U) (h : U ≃ₜ Y) (y : Y) :
    (openPartialHomeomorphOfOpenSubtype hU h).symm y = (h.symm y).val :=
  rfl

-- === SECTION 2: Standard Holomorphic Atlas and Transition Maps on ℙ^N_ℂ(ℂ) ===

/-- The `i`-th standard affine open chart set `D₊(X_i)(ℂ) ⊆ ℙ^N_ℂ(ℂ)`. -/
abbrev projChartSet (N : ℕ) (i : Fin (N + 1)) :
    Set (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  { x | x.toSchemePoint ∈ projBasicOpen.{u} N i }

lemma isOpen_projChartSet (N : ℕ) (i : Fin (N + 1)) :
    IsOpen (projChartSet.{u} N i) :=
  (projBasicOpen.{u} N i).isOpen.preimage
    (continuous_toSchemePoint_of_isProjective (projSpaceToSpecC.{u} N))

/-- The `i`-th standard affine open partial homeomorphism
`e_i : ℙ^N_ℂ(ℂ) ⊃ D₊(X_i)(ℂ) ≃ₜ (Fin N → ℂ)`. -/
def projSpaceOpenChart (N : ℕ) (i : Fin (N + 1)) :
    OpenPartialHomeomorph (ComplexPoints (projSpaceToSpecC.{u} N)) (Fin N → ℂ) :=
  openPartialHomeomorphOfOpenSubtype (isOpen_projChartSet.{u} N i) (projChartHomeomorph.{u} N i)

@[simp]
lemma projSpaceOpenChart_source (N : ℕ) (i : Fin (N + 1)) :
    (projSpaceOpenChart.{u} N i).source = projChartSet.{u} N i :=
  rfl

@[simp]
lemma projSpaceOpenChart_target (N : ℕ) (i : Fin (N + 1)) :
    (projSpaceOpenChart.{u} N i).target = Set.univ :=
  rfl

lemma projSpaceOpenChart_symm_apply (N : ℕ) (i : Fin (N + 1)) (w : Fin N → ℂ) :
    (projSpaceOpenChart.{u} N i).symm w =
      cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ (Fin.insertNth i (1 : ℂ) w) (by
          intro h0
          have := congrFun h0 i
          simp at this)) :=
  rfl

/-- Helper: every coordinate `w ↦ (Fin.insertNth i 1 w) m` of the homogeneous chart lift is
complex-analytic (`ContDiff ℂ ω`). -/
lemma contDiff_insertNth_coord {N : ℕ} (i m : Fin (N + 1)) :
    ContDiff ℂ ω (fun w : Fin N → ℂ ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) m) := by
  refine Fin.succAboveCases i ?_ ?_ m
  · have hEq : (fun w : Fin N → ℂ ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) i) =
        fun _ ↦ (1 : ℂ) := by
      ext w
      simp
    rw [hEq]
    exact contDiff_const
  · intro r
    have hEq :
        (fun w : Fin N → ℂ ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) (i.succAbove r)) =
          fun w ↦ w r := by
      ext w
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) i (1 : ℂ) w r
    rw [hEq]
    exact contDiff_apply ℂ (fun _ : Fin N ↦ ℂ) r

/-- Exact overlap characterization: `w ∈ (e_i.symm ≫ₕ e_j).source` iff
`(Fin.insertNth i 1 w) j ≠ 0`, and on that overlap `(e_i.symm ≫ₕ e_j) w` equals the explicit
rational holomorphic map `k ↦ (Fin.insertNth i 1 w) (j.succAbove k) / (Fin.insertNth i 1 w) j`. -/
lemma projSpaceOpenChart_transition_eq {N : ℕ} (i j : Fin (N + 1))
    {w : Fin N → ℂ} (hw : w ∈ ((projSpaceOpenChart.{u} N i).symm.trans
      (projSpaceOpenChart.{u} N j)).source) :
    (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) j ≠ 0 ∧
    ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)) w =
      fun k ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) (j.succAbove k) /
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) j := by
  let v : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i
    simp [v] at this
  have hmem_j :
      (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)).toSchemePoint ∈
        projBasicOpen.{u} N j := by
    have hw2 : (projSpaceOpenChart.{u} N i).symm w ∈ (projSpaceOpenChart.{u} N j).source := hw.2
    exact hw2
  have hvj : v j ≠ 0 := by
    intro hv0
    have hnot : (cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ v hv_ne)).toSchemePoint ∉ projBasicOpen.{u} N j := by
      change (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)).toSchemePoint ∉
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X j)
      intro hmem
      exact hmem ((mem_toSchemePoint_cpnToProj_iff v hv_ne (mem_projGrading_X N j)).mpr (by
        rw [evalProjRing_X, hv0]; rfl))
    exact hnot hmem_j
  refine ⟨hvj, ?_⟩
  ext k
  change (projSpaceOpenChart.{u} N j) ((projSpaceOpenChart.{u} N i).symm w) k =
    v (j.succAbove k) / v j
  rw [projSpaceOpenChart_symm_apply]
  change (openPartialHomeomorphOfOpenSubtype (isOpen_projChartSet.{u} N j)
      (projChartHomeomorph.{u} N j))
      (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)) k =
    v (j.succAbove k) / v j
  have hmem_j' :
      cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne) ∈ projChartSet.{u} N j := hmem_j
  have hmem_j0 :
      (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)).toSchemePoint ∈
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X j) := hmem_j
  rw [openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hmem_j']
  change projPointChartVec
    (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)) j hmem_j0 (j.succAbove k) =
    v (j.succAbove k) / v j
  have hpt : cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne) =
      cpnChartPoint.{u} v j hvj :=
    cpnToProjComplexPoints_mk_eq_chartPoint v hv_ne j hvj
  have hring :
      projPointChartRingHom
        (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)) j hmem_j0 =
      evalAwayHom.{u} v (MvPolynomial.X j) (evalProjRing_X_ne_zero hvj) := by
    have hlift :
        projPointChartLift
          (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv_ne)) j hmem_j0 =
        Spec.map (CommRingCat.ofHom (evalAwayHom.{u} v (MvPolynomial.X j)
          (evalProjRing_X_ne_zero hvj))) := by
      rw [← cancel_mono (Proj.awayι (projGrading.{u} N) (MvPolynomial.X j)
        (mem_projGrading_X N j) Nat.zero_lt_one), projPointChartLift_awayι, hpt]
      rfl
    dsimp [projPointChartRingHom]
    rw [hlift, Spec.preimage_map]
    rfl
  dsimp only [projPointChartVec]
  rw [hring, evalAwayHom_coordRatio v j (j.succAbove k) hvj]

/-- **Complex Analyticity (`ContDiffOn ℂ ω`) of All Chart Transitions on `ℙ^N_ℂ(ℂ)`**. -/
theorem projSpaceOpenChart_transition_contDiffOn {N : ℕ} (i j : Fin (N + 1)) :
    ContDiffOn ℂ ω
      ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j))
      ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).source := by
  let f : (Fin N → ℂ) → (Fin N → ℂ) := fun w k ↦
    (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) (j.succAbove k) /
      (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) j
  have hf : ContDiffOn ℂ ω f
      ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).source := by
    rw [contDiffOn_pi]
    intro k
    exact (contDiff_insertNth_coord i (j.succAbove k)).contDiffOn.div
      (contDiff_insertNth_coord i j).contDiffOn
      (fun w hw ↦ (projSpaceOpenChart_transition_eq i j hw).1)
  exact hf.congr fun w hw ↦ (projSpaceOpenChart_transition_eq i j hw).2

-- === SECTION 3: Mathlib ChartedSpace, IsManifold ω, and Liouville's Theorem for ℙ^N_ℂ(ℂ) and ℂℙ^N ===

/-- **Genuine Complex Charted Space Instance on `ℙ^N_ℂ(ℂ) = ComplexPoints (projSpaceToSpecC N)`**,
modelled on `Fin N → ℂ` via the standard projective affine atlas `{ D₊(X_i)(ℂ) ≃ₜ ℂ^N }`. -/
instance instChartedSpaceProjSpaceComplexPoints (N : ℕ) :
    ChartedSpace (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) where
  atlas := { e | ∃ i : Fin (N + 1), e = projSpaceOpenChart.{u} N i }
  chartAt x := projSpaceOpenChart.{u} N (exists_chart_projComplexPoint x).choose
  mem_chart_source x := (exists_chart_projComplexPoint x).choose_spec
  chart_mem_atlas x := ⟨(exists_chart_projComplexPoint x).choose, rfl⟩

/-- **Sub-phase 3A Main Theorem (`IsManifold 𝓘(ℂ, Fin N → ℂ) ω` on `ℙ^N_ℂ(ℂ)`)**:
For every `N : ℕ`, the canonical analytic space `ComplexPoints (projSpaceToSpecC.{u} N)` of
complex projective `N`-space is a **holomorphic (complex analytic `ω`) manifold** of complex
dimension `N`! -/
instance instIsManifoldProjSpaceComplexPoints (N : ℕ) :
    IsManifold (𝓘(ℂ, Fin N → ℂ)) ω (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  isManifold_of_contDiffOn (𝓘(ℂ, Fin N → ℂ)) ω (ComplexPoints (projSpaceToSpecC.{u} N))
    (by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
        projSpaceOpenChart_transition_contDiffOn.{u} i j)

/-- Connectedness of `ComplexPoints (projSpaceToSpecC.{u} N)`, transported from
`ComplexProjectiveSpace N` via `projSpaceCanonicalHomeomorph`. -/
instance instConnectedSpaceProjSpaceComplexPoints (N : ℕ) :
    ConnectedSpace (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  (projSpaceCanonicalHomeomorph.{u} N).symm.surjective.connectedSpace
    (projSpaceCanonicalHomeomorph.{u} N).symm.continuous

/-- **Global Holomorphic Rigidity (Complex Liouville Theorem on `ℙ^N_ℂ(ℂ)`)**:
Every globally holomorphic function `f : ℙ^N_ℂ(ℂ) → ℂ` (`MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ)`)
is **constant**! -/
theorem holomorphic_on_projSpace_is_const {N : ℕ}
    {f : ComplexPoints (projSpaceToSpecC.{u} N) → ℂ}
    (hf : MDifferentiable (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) f) :
    ∃ c : ℂ, ∀ x, f x = c := by
  obtain ⟨c, rfl⟩ := hf.exists_eq_const_of_compactSpace
  exact ⟨c, fun _ ↦ rfl⟩

/-- Standard `i`-th holomorphic chart on `ComplexProjectiveSpace N` (`ℙ ℂ (Fin (N + 1) → ℂ)`),
transported from `projSpaceOpenChart.{0} N i` via `projSpaceCanonicalHomeomorph.{0} N`. -/
def cpnOpenChart (N : ℕ) (i : Fin (N + 1)) :
    OpenPartialHomeomorph (ComplexProjectiveSpace N) (Fin N → ℂ) :=
  (projSpaceCanonicalHomeomorph.{0} N).symm.toOpenPartialHomeomorph.trans
    (projSpaceOpenChart.{0} N i)

/-- **Genuine Complex Charted Space Instance on `ℂℙ^N = ComplexProjectiveSpace N`**. -/
instance instChartedSpaceComplexProjectiveSpace (N : ℕ) :
    ChartedSpace (Fin N → ℂ) (ComplexProjectiveSpace N) where
  atlas := { e | ∃ i : Fin (N + 1), e = cpnOpenChart N i }
  chartAt y :=
    cpnOpenChart N (exists_chart_projComplexPoint
      ((projSpaceCanonicalHomeomorph.{0} N).symm y)).choose
  mem_chart_source y := by
    refine ⟨Set.mem_univ _, ?_⟩
    exact (exists_chart_projComplexPoint
      ((projSpaceCanonicalHomeomorph.{0} N).symm y)).choose_spec
  chart_mem_atlas y :=
    ⟨(exists_chart_projComplexPoint ((projSpaceCanonicalHomeomorph.{0} N).symm y)).choose, rfl⟩

/-- **Sub-phase 3A Main Theorem (`IsManifold 𝓘(ℂ, Fin N → ℂ) ω` on `ℂℙ^N`)**:
For every `N : ℕ`, `ComplexProjectiveSpace N` (`ℙ ℂ (Fin (N + 1) → ℂ)`) is a **holomorphic
complex manifold** of dimension `N`! -/
instance instIsManifoldComplexProjectiveSpace (N : ℕ) :
    IsManifold (𝓘(ℂ, Fin N → ℂ)) ω (ComplexProjectiveSpace N) :=
  isManifold_of_contDiffOn (𝓘(ℂ, Fin N → ℂ)) ω (ComplexProjectiveSpace N)
    (by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      have hsrc :
          ((cpnOpenChart N i).symm.trans (cpnOpenChart N j)).source =
            ((projSpaceOpenChart.{0} N i).symm.trans (projSpaceOpenChart.{0} N j)).source := by
        ext w
        simp [cpnOpenChart]
      have hfun :
          Set.EqOn ((cpnOpenChart N i).symm.trans (cpnOpenChart N j))
            ((projSpaceOpenChart.{0} N i).symm.trans (projSpaceOpenChart.{0} N j))
            ((projSpaceOpenChart.{0} N i).symm.trans (projSpaceOpenChart.{0} N j)).source := by
        intro w _
        simp [cpnOpenChart]
      simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id,
        hsrc] using
        (projSpaceOpenChart_transition_contDiffOn.{0} i j).congr hfun)

-- === SECTION 4: Fubini–Study Hermitian Metric, Positive-Definiteness, and Kähler (1, 1)-Form ===

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ k, star (u k) * v k` on `Fin n → ℂ`. -/
def stdHermitianInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ k : Fin n, star (u k) * v k

lemma stdHermitianInner_conj_symm {n : ℕ} (u v : Fin n → ℂ) :
    star (stdHermitianInner u v) = stdHermitianInner v u := by
  dsimp [stdHermitianInner]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

lemma stdHermitianInner_self {n : ℕ} (u : Fin n → ℂ) :
    stdHermitianInner u u = ∑ k : Fin n, ((Complex.normSq (u k) : ℝ) : ℂ) := by
  dsimp [stdHermitianInner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

lemma stdHermitianInner_self_re {n : ℕ} (u : Fin n → ℂ) :
    (stdHermitianInner u u).re = ∑ k : Fin n, Complex.normSq (u k) := by
  rw [stdHermitianInner_self, Complex.re_sum]
  simp

lemma stdHermitianInner_self_im {n : ℕ} (u : Fin n → ℂ) :
    (stdHermitianInner u u).im = 0 := by
  rw [stdHermitianInner_self, Complex.im_sum]
  simp

lemma stdHermitianInner_smul_left {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    stdHermitianInner (c • u) v = star c * stdHermitianInner u v := by
  dsimp [stdHermitianInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul]
  ring

lemma stdHermitianInner_smul_right {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    stdHermitianInner u (c • v) = c * stdHermitianInner u v := by
  dsimp [stdHermitianInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma stdHermitianInner_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    stdHermitianInner (u₁ + u₂) v = stdHermitianInner u₁ v + stdHermitianInner u₂ v := by
  dsimp [stdHermitianInner]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_add, add_mul]

lemma stdHermitianInner_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    stdHermitianInner u (v₁ + v₂) = stdHermitianInner u v₁ + stdHermitianInner u v₂ := by
  dsimp [stdHermitianInner]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_add]

/-- **Complex Lagrange Identity**:
`∑ j, ∑ k, |z_j u_k - z_k u_j|² = 2 * ((∑ |z_j|²) * (∑ |u_k|²) - |∑ star(u_k) * z_k|²)`.
In particular, `|∑ star(u_k) * z_k|² ≤ (∑ |z_j|²) * (∑ |u_k|²)`. -/
theorem complex_lagrange_identity {n : ℕ} (z u : Fin n → ℂ) :
    ∑ j : Fin n, ∑ k : Fin n, Complex.normSq (z j * u k - z k * u j) =
      2 * ((∑ j : Fin n, Complex.normSq (z j)) * (∑ k : Fin n, Complex.normSq (u k)) -
        Complex.normSq (stdHermitianInner u z)) := by
  have hL :
      ((∑ j : Fin n, ∑ k : Fin n, Complex.normSq (z j * u k - z k * u j) : ℝ) : ℂ) =
      ((2 * ((∑ j : Fin n, Complex.normSq (z j)) * (∑ k : Fin n, Complex.normSq (u k)) -
        Complex.normSq (stdHermitianInner u z)) : ℝ) : ℂ) := by
    have hterm : ∀ j k : Fin n,
        ((Complex.normSq (z j * u k - z k * u j) : ℝ) : ℂ) =
          (star (z j) * z j) * (star (u k) * u k) +
          (star (z k) * z k) * (star (u j) * u j) -
          (star (u k) * z k) * (star (z j) * u j) -
          (star (u j) * z j) * (star (z k) * u k) := by
      intro j k
      rw [← Complex.mul_conj, ← Complex.star_def]
      simp only [star_sub, star_mul']
      ring
    have hnormSq_inner :
        ((Complex.normSq (stdHermitianInner u z) : ℝ) : ℂ) =
          (∑ j : Fin n, star (u j) * z j) * (∑ k : Fin n, star (z k) * u k) := by
      rw [← Complex.mul_conj, ← Complex.star_def, stdHermitianInner_conj_symm]
      rfl
    have hsum1 :
        ∑ j : Fin n, ∑ k : Fin n, (star (z j) * z j) * (star (u k) * u k) =
          (∑ j : Fin n, ((Complex.normSq (z j) : ℝ) : ℂ)) *
            (∑ k : Fin n, ((Complex.normSq (u k) : ℝ) : ℂ)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (z j)), mul_comm (starRingEnd ℂ (u k)),
        Complex.mul_conj, Complex.mul_conj]
    have hsum2 :
        ∑ j : Fin n, ∑ k : Fin n, (star (z k) * z k) * (star (u j) * u j) =
          (∑ j : Fin n, ((Complex.normSq (z j) : ℝ) : ℂ)) *
            (∑ k : Fin n, ((Complex.normSq (u k) : ℝ) : ℂ)) := by
      rw [Finset.sum_comm]
      exact hsum1
    have hsum3 :
        ∑ j : Fin n, ∑ k : Fin n, (star (u k) * z k) * (star (z j) * u j) =
          ((Complex.normSq (stdHermitianInner u z) : ℝ) : ℂ) := by
      rw [hnormSq_inner, Finset.sum_comm, Finset.sum_mul_sum]
    have hsum4 :
        ∑ j : Fin n, ∑ k : Fin n, (star (u j) * z j) * (star (z k) * u k) =
          ((Complex.normSq (stdHermitianInner u z) : ℝ) : ℂ) := by
      rw [hnormSq_inner, Finset.sum_mul_sum]
    push_cast
    calc
      ∑ j : Fin n, ∑ k : Fin n, ((Complex.normSq (z j * u k - z k * u j) : ℝ) : ℂ)
          = ∑ j : Fin n, ∑ k : Fin n,
              ((star (z j) * z j) * (star (u k) * u k) +
               (star (z k) * z k) * (star (u j) * u j) -
               (star (u k) * z k) * (star (z j) * u j) -
               (star (u j) * z j) * (star (z k) * u k)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm j k
      _ = (∑ j : Fin n, ∑ k : Fin n, (star (z j) * z j) * (star (u k) * u k)) +
          (∑ j : Fin n, ∑ k : Fin n, (star (z k) * z k) * (star (u j) * u j)) -
          (∑ j : Fin n, ∑ k : Fin n, (star (u k) * z k) * (star (z j) * u j)) -
          (∑ j : Fin n, ∑ k : Fin n, (star (u j) * z j) * (star (z k) * u k)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((∑ j : Fin n, ((Complex.normSq (z j) : ℝ) : ℂ)) *
            (∑ k : Fin n, ((Complex.normSq (u k) : ℝ) : ℂ)) -
            ((Complex.normSq (stdHermitianInner u z) : ℝ) : ℂ)) := by
            rw [hsum1, hsum2, hsum3, hsum4]
            ring
  exact Complex.ofReal_injective hL

/-- **Homogeneous Fubini–Study Hermitian Form** on `ℂ^{N+1} \ {0}`:
`g_FS(Z)(U, V) = (⟨Z, Z⟩ ⟨U, V⟩ - ⟨U, Z⟩ ⟨Z, V⟩) / ⟨Z, Z⟩²`. -/
def fubiniStudyHomogForm {N : ℕ} (Z U V : Fin (N + 1) → ℂ) : ℂ :=
  (stdHermitianInner Z Z * stdHermitianInner U V -
    stdHermitianInner U Z * stdHermitianInner Z V) /
    (stdHermitianInner Z Z) ^ 2

/-- **Homogeneous Scaling Invariance of Fubini–Study**:
For any `c ≠ 0`, `g_FS(c • Z)(c • U, c • V) = g_FS(Z)(U, V)`, showing the metric descends
canonically to the projective quotient `ℂℙ^N`! -/
theorem fubiniStudyHomogForm_smul {N : ℕ} {c : ℂ} (hc : c ≠ 0) (Z U V : Fin (N + 1) → ℂ) :
    fubiniStudyHomogForm (c • Z) (c • U) (c • V) = fubiniStudyHomogForm Z U V := by
  dsimp [fubiniStudyHomogForm]
  simp only [stdHermitianInner_smul_left, stdHermitianInner_smul_right]
  have hsc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  have hnum :
      (c * (star c * stdHermitianInner Z Z)) * (c * (star c * stdHermitianInner U V)) -
      (c * (star c * stdHermitianInner U Z)) * (c * (star c * stdHermitianInner Z V)) =
      (star c * c) ^ 2 * (stdHermitianInner Z Z * stdHermitianInner U V -
        stdHermitianInner U Z * stdHermitianInner Z V) := by ring
  have hden :
      (c * (star c * stdHermitianInner Z Z)) ^ 2 =
        (star c * c) ^ 2 * (stdHermitianInner Z Z) ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hsc)]

/-- **Radial Annihilation (Horizontal Descent) of Fubini–Study**:
Adding any complex multiple of the Euler radial vector `Z` to `U` or `V` leaves
`fubiniStudyHomogForm Z U V` completely unchanged! -/
theorem fubiniStudyHomogForm_add_radial {N : ℕ} (Z U V : Fin (N + 1) → ℂ) (a b : ℂ) :
    fubiniStudyHomogForm Z (U + a • Z) (V + b • Z) = fubiniStudyHomogForm Z U V := by
  dsimp [fubiniStudyHomogForm]
  simp only [stdHermitianInner_add_left, stdHermitianInner_add_right,
    stdHermitianInner_smul_left, stdHermitianInner_smul_right]
  congr 1
  ring

/-- **Affine-Chart Fubini–Study Hermitian Metric** on `ℂ^N`:
`g_FS(z)(u, v) = ((1 + ‖z‖²) ⟨u, v⟩ - ⟨u, z⟩ ⟨z, v⟩) / (1 + ‖z‖²)²`. -/
def fubiniStudyForm {N : ℕ} (z u v : Fin N → ℂ) : ℂ :=
  ((1 + stdHermitianInner z z) * stdHermitianInner u v -
    stdHermitianInner u z * stdHermitianInner z v) /
    (1 + stdHermitianInner z z) ^ 2

lemma stdHermitianInner_insertNth {N : ℕ} (i : Fin (N + 1)) (a b : ℂ) (u v : Fin N → ℂ) :
    stdHermitianInner
        (Fin.insertNth (α := fun _ ↦ ℂ) i a u) (Fin.insertNth (α := fun _ ↦ ℂ) i b v) =
      star a * b + stdHermitianInner u v := by
  dsimp [stdHermitianInner]
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- **Chart Restriction Identity**: restricting `fubiniStudyHomogForm` on `ℂ^{N+1} \ {0}` to any
standard affine chart slice `(Fin.insertNth i 1 z, Fin.insertNth i 0 u, Fin.insertNth i 0 v)`
recovers `fubiniStudyForm z u v` identically! -/
theorem fubiniStudyForm_eq_homog {N : ℕ} (i : Fin (N + 1)) (z u v : Fin N → ℂ) :
    fubiniStudyHomogForm
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) z)
        (Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) u)
        (Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) v) =
      fubiniStudyForm z u v := by
  dsimp [fubiniStudyHomogForm, fubiniStudyForm]
  simp only [stdHermitianInner_insertNth, star_one, one_mul, star_zero, zero_mul, mul_zero,
    zero_add]

/-- **Hermitian Symmetry of the Fubini–Study Metric**:
`star (g_FS(z)(u, v)) = g_FS(z)(v, u)`. -/
theorem fubiniStudyForm_conj_symm {N : ℕ} (z u v : Fin N → ℂ) :
    star (fubiniStudyForm z u v) = fubiniStudyForm z v u := by
  dsimp [fubiniStudyForm]
  simp only [map_div₀, map_pow, map_sub, map_mul, map_add, map_one, ← Complex.star_def,
    stdHermitianInner_conj_symm]
  congr 1
  ring

/-- **Strict Positive-Definiteness of the Fubini–Study Hermitian Metric**:
For EVERY point `z ∈ ℂ^N` and EVERY nonzero tangent vector `u ≠ 0`:
`(g_FS(z)(u, u)).im = 0` and `0 < (g_FS(z)(u, u)).re`! -/
theorem fubiniStudyForm_pos {N : ℕ} (z : Fin N → ℂ) {u : Fin N → ℂ} (hu : u ≠ 0) :
    (fubiniStudyForm z u u).im = 0 ∧ 0 < (fubiniStudyForm z u u).re := by
  let Rz : ℝ := ∑ k : Fin N, Complex.normSq (z k)
  let Ru : ℝ := ∑ k : Fin N, Complex.normSq (u k)
  let Ruz : ℝ := Complex.normSq (stdHermitianInner u z)
  have hRz_nonneg : 0 ≤ Rz := Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k)
  have hRu_pos : 0 < Ru := by
    have hex : ∃ k : Fin N, u k ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_pos : 0 < Complex.normSq (u k₀) := Complex.normSq_pos.mpr hk₀
    have hle : Complex.normSq (u k₀) ≤ Ru :=
      Finset.single_le_sum (f := fun k ↦ Complex.normSq (u k))
        (fun k _ ↦ Complex.normSq_nonneg (u k)) (Finset.mem_univ k₀)
    linarith
  have hlag_nonneg : 0 ≤ Rz * Ru - Ruz := by
    have hlag := complex_lagrange_identity z u
    have hsum_nonneg :
        0 ≤ ∑ j : Fin N, ∑ k : Fin N, Complex.normSq (z j * u k - z k * u j) :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
    linarith
  have hden_pos : 0 < (1 + Rz) ^ 2 := by positivity
  have hnum_pos : 0 < (1 + Rz) * Ru - Ruz := by linarith
  have hreal_eq :
      fubiniStudyForm z u u = ((((1 + Rz) * Ru - Ruz) / (1 + Rz) ^ 2 : ℝ) : ℂ) := by
    dsimp [fubiniStudyForm]
    have hzz : stdHermitianInner z z = (Rz : ℂ) := by
      rw [stdHermitianInner_self]
      simp [Rz]
    have huu : stdHermitianInner u u = (Ru : ℂ) := by
      rw [stdHermitianInner_self]
      simp [Ru]
    have huz : stdHermitianInner u z * stdHermitianInner z u = (Ruz : ℂ) := by
      rw [← stdHermitianInner_conj_symm u z, Complex.star_def, Complex.mul_conj]
    rw [hzz, huu, huz]
    push_cast
    rfl
  rw [hreal_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos hnum_pos hden_pos⟩

/-- **Fubini–Study Kähler `(1, 1)`-Form** on `ℂ^N`:
`ω_FS(z)(u, v) = -(i / 2) * (g_FS(z)(u, v) - g_FS(z)(v, u))`. -/
def fubiniStudyKahlerForm {N : ℕ} (z u v : Fin N → ℂ) : ℂ :=
  -(Complex.I / 2) * (fubiniStudyForm z u v - fubiniStudyForm z v u)

/-- **Fundamental Properties of the Fubini–Study Kähler Form**:
1. Skew-symmetry: `ω_FS(z)(u, v) = -ω_FS(z)(v, u)`.
2. `J`-invariance (`(1, 1)`-type): `ω_FS(z)(i • u, i • v) = ω_FS(z)(u, v)`.
3. Strict Kähler positivity: for every `u ≠ 0`, `0 < (ω_FS(z)(u, i • u)).re`! -/
theorem fubiniStudyKahlerForm_properties {N : ℕ} (z u v : Fin N → ℂ) :
    fubiniStudyKahlerForm z u v = -fubiniStudyKahlerForm z v u ∧
    fubiniStudyKahlerForm z (Complex.I • u) (Complex.I • v) = fubiniStudyKahlerForm z u v ∧
    (u ≠ 0 → 0 < (fubiniStudyKahlerForm z u (Complex.I • u)).re) := by
  have hskew : fubiniStudyKahlerForm z u v = -fubiniStudyKahlerForm z v u := by
    dsimp [fubiniStudyKahlerForm]
    ring
  have hJ_g : ∀ a b : Fin N → ℂ,
      fubiniStudyForm z (Complex.I • a) (Complex.I • b) = fubiniStudyForm z a b := by
    intro a b
    dsimp [fubiniStudyForm]
    simp only [stdHermitianInner_smul_left, stdHermitianInner_smul_right,
      Complex.star_def, Complex.conj_I]
    congr 1
    have hI : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
    calc
      (1 + stdHermitianInner z z) * (Complex.I * (-Complex.I * stdHermitianInner a b)) -
          -Complex.I * stdHermitianInner a z * (Complex.I * stdHermitianInner z b)
        = (-Complex.I * Complex.I) *
            ((1 + stdHermitianInner z z) * stdHermitianInner a b -
              stdHermitianInner a z * stdHermitianInner z b) := by ring
      _ = (1 + stdHermitianInner z z) * stdHermitianInner a b -
            stdHermitianInner a z * stdHermitianInner z b := by rw [hI, one_mul]
  have hJ : fubiniStudyKahlerForm z (Complex.I • u) (Complex.I • v) =
      fubiniStudyKahlerForm z u v := by
    dsimp [fubiniStudyKahlerForm]
    rw [hJ_g u v, hJ_g v u]
  have hpos : u ≠ 0 → 0 < (fubiniStudyKahlerForm z u (Complex.I • u)).re := by
    intro hu
    have h1 : fubiniStudyForm z u (Complex.I • u) = Complex.I * fubiniStudyForm z u u := by
      dsimp [fubiniStudyForm]
      simp only [stdHermitianInner_smul_right]
      ring
    have h2 : fubiniStudyForm z (Complex.I • u) u = -Complex.I * fubiniStudyForm z u u := by
      dsimp [fubiniStudyForm]
      simp only [stdHermitianInner_smul_left, Complex.star_def, Complex.conj_I]
      ring
    have hEq : fubiniStudyKahlerForm z u (Complex.I • u) = fubiniStudyForm z u u := by
      dsimp [fubiniStudyKahlerForm]
      rw [h1, h2]
      calc
        -(Complex.I / 2) * (Complex.I * fubiniStudyForm z u u -
            -Complex.I * fubiniStudyForm z u u)
          = -(Complex.I * Complex.I) * fubiniStudyForm z u u := by ring
        _ = fubiniStudyForm z u u := by rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [hEq]
    exact (fubiniStudyForm_pos z hu).2
  exact ⟨hskew, hJ, hpos⟩

end HodgeConjecture.Cohomology
