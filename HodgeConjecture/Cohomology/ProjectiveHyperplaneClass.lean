/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.SingularCupProduct
public import HodgeConjecture.Cycles.ProjectiveAnalytification
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Sub-phase 3A-2 & 4B-2: Canonical Hyperplane Class `c₁(𝒪_{ℙ^N}(1)) ∈ H²_sing(ℙ^N_ℂ(ℂ), ℚ)`

This module constructs the genuine, non-trivial rational singular hyperplane class
`projHyperplaneClass.{u} N ∈ H²_sing(ℙ^N_ℂ(ℂ), ℚ)` ($c_1(\mathcal{O}_{\mathbb{P}^N}(1))$)
with **zero `sorry`**, **zero custom axioms**, and **without excision or barycentric subdivision**,
enabling `ProjectiveEmbedding.canonicalLefschetzStep` to be constructed as a **canonical `def`**!

## Mathematical Architecture
1. **Universal Compact Homotopy Step Lemma (`exists_step_of_compact_diag`)**:
   - On any compact space `K` with continuous `G : K × I × I → ℝ` strictly positive on the diagonal
     `s = t`, yields `m ≥ 1` such that `|s - t| ≤ 1 / m → G x s t > 0`.
2. **Hopf Bundle Simplex Lifting (`hopf_exists_continuous_lift`)**:
   - Using the continuous rank-1 orthogonal projection `P_{[w]}(v) = (⟨w, v⟩ / ‖w‖²) w` and
     overlap `projOverlap([w'], [w]) = Tr(P_{[w']} P_{[w]}) = |⟨w', w⟩|² / (‖w'‖² ‖w‖²)`,
     lifts EVERY continuous simplex `σ : Δ^n → ℂℙ^N` to the unit sphere `S^{2N+1} ⊂ ℂ^{N+1}`
     via `m`-step discrete induction along the radial contraction of `Δ^n`!
3. **Circle Angle Lifting & Winding Number (`circle_exists_angle_lift`, `edgeWinding`)**:
   - Uses `exists_step_of_compact_diag` and `Complex.continuousAt_arg` on `Complex.slitPlane` to
     lift EVERY continuous `φ : Δ^n → S¹` to `θ : Δ^n → ℝ` (`exp(2πi θ) = φ`), proves uniqueness up
     to an integer constant on connected `Δ^n`, and defines the lift-independent net winding
     `edgeWinding φ = θ(e₁) - θ(e₀)` with multiplicativity and boundary telescoping on `Δ²`.
4. **Canonical Hopf–Chern 2-Cocycle (`hopfChernCocycle N`)**:
   - Fixes a unit section on points and endpoint-matched continuous unit lifts on all 1-simplices,
     and defines `c₁(σ) ∈ ℤ ⊂ ℚ` as the alternating sum of windings of the transition ratios
     `⟨hopfEdgeLift(δ_i σ), u ∘ δ_i⟩` for any lift `u : Δ² → S^{2N+1}` of `σ`.
   - Proves integrality, lift-independence (`hopfChernCocycle_eq_of_lift`), and exact closedness
     `d(hopfChernCocycle N) = 0` (`singularCoboundary_hopfChernCocycle`).
5. **Non-Triviality (`projHyperplaneClass_ne_zero` for all `N ≥ 1`)**:
   - Constructs the explicit 2-simplex 2-cycle `z_{ℂℙ¹} = σ₊ - σ₋ ∈ Z₂(ℂℙ^N, ℚ)` using the radial
     equilateral triangle map `q : Δ² → D²` (with `|q| = 1` on `∂Δ²` and winding `+1`), proves
     `δ_i σ₊ = δ_i σ₋` for `i = 0, 1, 2`, evaluates `⟨c₁(𝒪(1)), [ℂℙ¹]⟩ = 1 ≠ 0`, and deduces
     **`projHyperplaneClass.{u} N ≠ 0`** and **`Nontrivial (H²_sing(ℙ^N_ℂ(ℂ), ℚ))`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Convexity
  Opposite Topology
open scoped Simplicial Real

universe u

-- === SECTION 1: Compact Homotopy Step Lemma & Standard Simplex Contraction ===

/-- Helper: a cluster point of `Filter.map u atTop` maps under a continuous function `g` to a
cluster point of `Filter.map (g ∘ u) atTop`. -/
private lemma clusterPt_map_comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {x : α} {u : ℕ → α} (hx : ClusterPt x (Filter.map u Filter.atTop))
    {g : α → β} (hg : Continuous g) :
    ClusterPt (g x) (Filter.map (g ∘ u) Filter.atTop) := by
  rw [ClusterPt] at hx ⊢
  have h1 : Filter.NeBot (Filter.map g (𝓝 x ⊓ Filter.map u Filter.atTop)) := hx.map g
  refine h1.mono (le_inf ?_ ?_)
  · exact le_trans (Filter.map_mono inf_le_left) (hg.continuousAt.tendsto)
  · rw [← Filter.map_map]
    exact Filter.map_mono inf_le_right

/-- **Universal Compact Homotopy Step Lemma**:
If `K` is compact and `G : K → unitInterval → unitInterval → ℝ` is jointly continuous and strictly
positive on the diagonal `G x s s > 0`, then there exists `m ≥ 1` such that
`|s - t| ≤ 1 / m → G x s t > 0` for all `x ∈ K`, `s, t ∈ [0, 1]`. -/
theorem exists_step_of_compact_diag {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (G : K → unitInterval → unitInterval → ℝ)
    (hG_cont : Continuous (fun p : K × unitInterval × unitInterval ↦ G p.1 p.2.1 p.2.2))
    (hG_diag : ∀ (x : K) (s : unitInterval), 0 < G x s s) :
    ∃ m : ℕ, 0 < m ∧ ∀ (x : K) (s t : unitInterval),
      |(s : ℝ) - (t : ℝ)| ≤ 1 / (m : ℝ) → 0 < G x s t := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ p : K × unitInterval × unitInterval,
      |(p.2.1 : ℝ) - (p.2.2 : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧ G p.1 p.2.1 p.2.2 ≤ 0 := by
    intro n
    obtain ⟨x, s, t, hdist, hle⟩ := hno (n + 1) (Nat.succ_pos n)
    exact ⟨(x, s, t), hdist, hle⟩
  choose u hu_dist hu_le using hex
  have hne : (Filter.map u Filter.atTop).NeBot := Filter.map_neBot
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_clusterPt (f := Filter.map u Filter.atTop) (by simp)
  -- Step 1: `p.2.1 = p.2.2` because `|(u n).2.1 - (u n).2.2| → 0`
  let dFun : K × unitInterval × unitInterval → ℝ := fun q ↦ |(q.2.1 : ℝ) - (q.2.2 : ℝ)|
  have hdFun_cont : Continuous dFun := by
    dsimp [dFun]
    fun_prop
  have hd_cl : ClusterPt (dFun p) (Filter.map (dFun ∘ u) Filter.atTop) :=
    clusterPt_map_comp hp hdFun_cont
  have hd_tend : Filter.Tendsto (dFun ∘ u) Filter.atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun n ↦ abs_nonneg _) hu_dist ?_
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd_cl0 : ClusterPt (dFun p) (𝓝 (0 : ℝ)) := hd_cl.mono hd_tend
  have hd_eq0 : dFun p = 0 := eq_of_nhds_neBot hd_cl0
  have hst : p.2.1 = p.2.2 := by
    apply Subtype.ext
    exact sub_eq_zero.mp (abs_eq_zero.mp hd_eq0)
  -- Step 2: `G p.1 p.2.1 p.2.2 ≤ 0` because `G (u n) ≤ 0` for all `n`
  have hG_cl : ClusterPt (G p.1 p.2.1 p.2.2)
      (Filter.map ((fun q : K × unitInterval × unitInterval ↦ G q.1 q.2.1 q.2.2) ∘ u)
        Filter.atTop) :=
    clusterPt_map_comp hp hG_cont
  have hG_mem : G p.1 p.2.1 p.2.2 ∈ closure (Set.Iic (0 : ℝ)) := by
    rw [mem_closure_iff_clusterPt]
    refine hG_cl.mono ?_
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hu_le
  rw [isClosed_Iic.closure_eq] at hG_mem
  have hG_pos : 0 < G p.1 p.2.1 p.2.2 := by
    rw [hst]
    exact hG_diag p.1 p.2.2
  linarith [show G p.1 p.2.1 p.2.2 ≤ 0 from hG_mem]

/-- Discrete step grid `t_r = min(r / m, 1) ∈ unitInterval` for `m > 0`. -/
def stepTime (m : ℕ) (r : ℕ) : unitInterval :=
  ⟨min ((r : ℝ) / (m : ℝ)) 1,
    le_min (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg m)) zero_le_one,
    min_le_right _ _⟩

lemma stepTime_zero {m : ℕ} : stepTime m 0 = 0 := by
  apply Subtype.ext
  simp [stepTime]

lemma stepTime_self {m : ℕ} (hm : 0 < m) : stepTime m m = 1 := by
  apply Subtype.ext
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [stepTime, div_self hmR]

lemma stepTime_step_le {m : ℕ} (hm : 0 < m) (r : ℕ) :
    |(stepTime m r : ℝ) - (stepTime m (r + 1) : ℝ)| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmono : (stepTime m r : ℝ) ≤ (stepTime m (r + 1) : ℝ) := by
    dsimp [stepTime]
    refine min_le_min ?_ le_rfl
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
  dsimp [stepTime]
  by_cases h1 : (r : ℝ) / (m : ℝ) ≤ 1
  · rw [min_eq_left h1]
    have hle : min (((r + 1 : ℕ) : ℝ) / (m : ℝ)) 1 ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
      min_le_left _ _
    have hdiff : ((r + 1 : ℕ) : ℝ) / (m : ℝ) - (r : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      push_cast
      rw [add_div, add_sub_cancel_left]
    linarith
  · push Not at h1
    have h2 : 1 ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le
      linarith
    rw [min_eq_right h1.le, min_eq_right h2, sub_self]
    positivity

/-- Straight-line contraction of the standard `n`-simplex onto vertex `0`:
`simplexContract x t = (1 - t) • e₀ + t • x`. -/
def simplexContract {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) (t : unitInterval) :
    StdSimplex ℝ (Fin (n + 1)) :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (.single 0) x

lemma simplexContract_zero {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) :
    simplexContract x 0 = .single 0 := by
  simp [simplexContract]

lemma simplexContract_one {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1))) :
    simplexContract x 1 = x := by
  simp [simplexContract]

lemma continuous_simplexContract (n : ℕ) :
    Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval ↦
      simplexContract p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval ↦
      (simplexContract p.1 p.2).weights i)
  have hfun : (fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval ↦
      (simplexContract p.1 p.2).weights i) =
      fun p ↦ (1 - (p.2 : ℝ)) * (StdSimplex.single (R := ℝ) (0 : Fin (n + 1))).weights i +
        (p.2 : ℝ) * p.1.weights i := by
    ext ⟨x, t⟩
    simp only [simplexContract, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
  rw [hfun]
  have hw : Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval ↦ p.1.weights i) :=
    (StdSimplex.continuous_weights_apply (R := ℝ) i).comp continuous_fst
  have ht : Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  fun_prop

-- === SECTION 2: Unit Sphere in ℂ^{N+1}, Orthogonal Projection P_{[w]}, and Hopf Bundle Simplex Lifting ===

/-- Helper: continuity of finite sums indexed by `Fin m` into any topological additive monoid. -/
private lemma continuous_sum_fin {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {m : ℕ} (f : Fin m → X → α)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin m, f i x) := by
  classical
  have hS : ∀ s : Finset (Fin m), Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hS Finset.univ

/-- Helper: abstract product projections so Lean never unfolds `StdSimplex.topologicalSpace`. -/
private lemma continuous_prod_fst_snd2 {K A B : Type*}
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace B] :
    Continuous (fun p : K × A × B ↦ (p.1, p.2.2)) :=
  continuous_fst.prodMk (continuous_snd.comp continuous_snd)

private lemma continuous_prod_fst_snd1 {K A B : Type*}
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace B] :
    Continuous (fun p : K × A × B ↦ (p.1, p.2.1)) :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

private lemma continuous_prod_mk_const {K A : Type*}
    [TopologicalSpace K] [TopologicalSpace A] (a : A) :
    Continuous (fun x : K ↦ (x, a)) :=
  continuous_id.prodMk continuous_const

/-- Helper: `star z * z = Complex.normSq z` in `ℂ`. -/
private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ i, star (u i) * v i` on `Fin (N + 1) → ℂ`. -/
def hermInner {N : ℕ} (u v : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i : Fin (N + 1), star (u i) * v i

lemma hermInner_self {N : ℕ} (u : Fin (N + 1) → ℂ) :
    hermInner u u = (euclideanNormSq u : ℂ) := by
  dsimp [hermInner, euclideanNormSq]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact star_mul_self_eq_normSq (u i)

lemma hermInner_smul_left {N : ℕ} (c : ℂ) (u v : Fin (N + 1) → ℂ) :
    hermInner (c • u) v = star c * hermInner u v := by
  dsimp [hermInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (starRingEnd ℂ) (c * u i) * v i = (starRingEnd ℂ) c * ((starRingEnd ℂ) (u i) * v i)
  rw [map_mul, mul_assoc]

lemma hermInner_smul_right {N : ℕ} (c : ℂ) (u v : Fin (N + 1) → ℂ) :
    hermInner u (c • v) = c * hermInner u v := by
  dsimp [hermInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (starRingEnd ℂ) (u i) * (c * v i) = c * ((starRingEnd ℂ) (u i) * v i)
  ring

lemma hermInner_conj_symm {N : ℕ} (u v : Fin (N + 1) → ℂ) :
    star (hermInner u v) = hermInner v u := by
  dsimp [hermInner]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

lemma continuous_hermInner {N : ℕ} {X : Type*} [TopologicalSpace X]
    {u v : X → Fin (N + 1) → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ hermInner (u x) (v x)) := by
  unfold hermInner
  refine continuous_sum_fin _ fun i ↦ ?_
  have hui : Continuous (fun x ↦ u x i) := (continuous_apply i).comp hu
  have hvi : Continuous (fun x ↦ v x i) := (continuous_apply i).comp hv
  exact (Complex.continuous_conj.comp hui).mul hvi

/-- Normalize a nonzero vector in `ℂ^{N+1}` onto the Euclidean unit sphere `euclideanNormSq = 1`. -/
def normalizeVec {N : ℕ} (v : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  ((Real.sqrt (euclideanNormSq v) : ℂ)⁻¹) • v

lemma euclideanNormSq_normalizeVec {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    euclideanNormSq (normalizeVec v) = 1 := by
  have hpos : 0 < euclideanNormSq v := euclideanNormSq_pos hv
  have hsqrt : 0 < Real.sqrt (euclideanNormSq v) := Real.sqrt_pos.mpr hpos
  dsimp [normalizeVec]
  rw [euclideanNormSq_smul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma normalizeVec_ne_zero {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    normalizeVec v ≠ 0 := by
  intro h0
  have h1 := euclideanNormSq_normalizeVec hv
  rw [h0] at h1
  simp [euclideanNormSq] at h1

lemma mk_normalizeVec {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ (normalizeVec v) (normalizeVec_ne_zero hv) =
      Projectivization.mk ℂ v hv := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(Real.sqrt (euclideanNormSq v) : ℂ)⁻¹, rfl⟩

lemma continuous_normalizeVec {N : ℕ} {X : Type*} [TopologicalSpace X]
    {v : X → Fin (N + 1) → ℂ} (hv_cont : Continuous v) (hv_ne : ∀ x, v x ≠ 0) :
    Continuous (fun x ↦ normalizeVec (v x)) := by
  unfold normalizeVec
  have hsqrt : Continuous (fun x ↦ (Real.sqrt (euclideanNormSq (v x)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_euclideanNormSq N).comp hv_cont))
  have hinv : Continuous (fun x ↦ (Real.sqrt (euclideanNormSq (v x)) : ℂ)⁻¹) :=
    hsqrt.inv₀ fun x ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (euclideanNormSq_pos (hv_ne x))).ne'
  exact hinv.smul hv_cont

/-- Matrix entry `(P_{[w]})_{i,j} = w_i * star(w_j) / ‖w‖²` of the rank-1 orthogonal projection
onto the complex line `[w] ∈ ℂℙ^N`. -/
def projMatrixEntry {N : ℕ} (y : ComplexProjectiveSpace N) (i j : Fin (N + 1)) : ℂ :=
  Projectivization.lift
    (fun w : { v : Fin (N + 1) → ℂ // v ≠ 0 } ↦
      w.val i * star (w.val j) / (euclideanNormSq w.val : ℂ))
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := fun h0 ↦ a.property (by rw [ht, h0, zero_smul])
      have ha : a.val = t • b.val := ht
      have hnt : (Complex.normSq t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr ht0).ne'
      rw [ha, euclideanNormSq_smul, Complex.ofReal_mul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, star_mul']
      have hnum : t * b.val i * (star t * star (b.val j)) =
          (Complex.normSq t : ℂ) * (b.val i * star (b.val j)) := by
        rw [← star_mul_self_eq_normSq t]
        ring
      rw [hnum, mul_div_mul_left _ _ hnt])
    y

lemma continuous_projMatrixEntry {N : ℕ} (i j : Fin (N + 1)) :
    Continuous (fun y : ComplexProjectiveSpace N ↦ projMatrixEntry y i j) := by
  rw [Projectivization.continuous_iff]
  have hden : ∀ w : { v : Fin (N + 1) → ℂ // v ≠ 0 }, (euclideanNormSq w.val : ℂ) ≠ 0 :=
    fun w ↦ Complex.ofReal_ne_zero.mpr (euclideanNormSq_pos w.property).ne'
  refine Continuous.div ?_ ?_ hden
  · have hi : Continuous (fun w : { v : Fin (N + 1) → ℂ // v ≠ 0 } ↦ w.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hj : Continuous (fun w : { v : Fin (N + 1) → ℂ // v ≠ 0 } ↦ star (w.val j)) :=
      Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtypeVal)
    exact hi.mul hj
  · exact Complex.continuous_ofReal.comp ((continuous_euclideanNormSq N).comp continuous_subtypeVal)

/-- Action of the rank-1 orthogonal projection `P_y : ℂ^{N+1} → ℂ^{N+1}` onto `y ∈ ℂℙ^N`. -/
def projApply {N : ℕ} (y : ComplexProjectiveSpace N) (v : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  fun i ↦ ∑ j : Fin (N + 1), projMatrixEntry y i j * v j

lemma projApply_mk {N : ℕ} {w : Fin (N + 1) → ℂ} (hw : w ≠ 0) (v : Fin (N + 1) → ℂ) :
    projApply (Projectivization.mk ℂ w hw) v =
      (hermInner w v / (euclideanNormSq w : ℂ)) • w := by
  ext i
  dsimp [projApply, projMatrixEntry, hermInner]
  simp only [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma continuous_projApply {N : ℕ} {X : Type*} [TopologicalSpace X]
    {y : X → ComplexProjectiveSpace N} {v : X → Fin (N + 1) → ℂ}
    (hy : Continuous y) (hv : Continuous v) :
    Continuous (fun x ↦ projApply (y x) (v x)) := by
  rw [continuous_pi_iff]
  intro i
  dsimp [projApply]
  refine continuous_sum_fin _ fun j ↦ ?_
  exact ((continuous_projMatrixEntry i j).comp hy).mul ((continuous_apply j).comp hv)

/-- Projective overlap `Tr(P_{y'} P_y) = |⟨w', w⟩|² / (‖w'‖² ‖w‖²) ∈ ℝ`, jointly continuous on
`ℂℙ^N × ℂℙ^N` because it is a finite sum of products of continuous entries of `y'` and `y`! -/
def projOverlap {N : ℕ} (y' y : ComplexProjectiveSpace N) : ℝ :=
  (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), projMatrixEntry y' i j * projMatrixEntry y j i).re

lemma continuous_projOverlap (N : ℕ) :
    Continuous (fun p : ComplexProjectiveSpace N × ComplexProjectiveSpace N ↦
      projOverlap p.1 p.2) := by
  dsimp [projOverlap]
  refine Complex.continuous_re.comp (continuous_sum_fin _ fun i ↦
    continuous_sum_fin _ fun j ↦ ?_)
  exact ((continuous_projMatrixEntry i j).comp continuous_fst).mul
    ((continuous_projMatrixEntry j i).comp continuous_snd)

lemma projOverlap_mk {N : ℕ} {w' w : Fin (N + 1) → ℂ} (hw' : w' ≠ 0) (hw : w ≠ 0) :
    projOverlap (Projectivization.mk ℂ w' hw') (Projectivization.mk ℂ w hw) =
      Complex.normSq (hermInner w' w) / (euclideanNormSq w' * euclideanNormSq w) := by
  dsimp [projOverlap, projMatrixEntry]
  have hsum :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        w' i * (starRingEnd ℂ) (w' j) / (euclideanNormSq w' : ℂ) *
          (w j * (starRingEnd ℂ) (w i) / (euclideanNormSq w : ℂ))) =
      ((Complex.normSq (hermInner w' w) / (euclideanNormSq w' * euclideanNormSq w) : ℝ) : ℂ) := by
    have hnum :
        (Complex.normSq (hermInner w' w) : ℂ) = hermInner w w' * hermInner w' w := by
      rw [← hermInner_conj_symm w' w, star_mul_self_eq_normSq]
    rw [Complex.ofReal_div, Complex.ofReal_mul, hnum]
    dsimp [hermInner]
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, Complex.ofReal_re]

lemma projOverlap_self {N : ℕ} (y : ComplexProjectiveSpace N) : projOverlap y y = 1 := by
  induction y using Projectivization.ind with
  | h w hw =>
    rw [projOverlap_mk hw hw, hermInner_self, Complex.normSq_ofReal]
    have hpos : euclideanNormSq w ≠ 0 := (euclideanNormSq_pos hw).ne'
    field_simp [hpos]

lemma euclideanNormSq_projApply_of_unit {N : ℕ} (y' : ComplexProjectiveSpace N)
    {v : Fin (N + 1) → ℂ} (hv_ne : v ≠ 0) (hv_unit : euclideanNormSq v = 1) :
    euclideanNormSq (projApply y' v) = projOverlap y' (Projectivization.mk ℂ v hv_ne) := by
  induction y' using Projectivization.ind with
  | h w' hw' =>
    rw [projApply_mk hw' v, euclideanNormSq_smul, projOverlap_mk hw' hv_ne, hv_unit, mul_one,
      Complex.normSq_div, Complex.normSq_ofReal]
    have hpos : euclideanNormSq w' ≠ 0 := (euclideanNormSq_pos hw').ne'
    field_simp [hpos]

lemma mk_projApply {N : ℕ} (y' : ComplexProjectiveSpace N)
    {v : Fin (N + 1) → ℂ} (hne : projApply y' v ≠ 0) :
    Projectivization.mk ℂ (projApply y' v) hne = y' := by
  induction y' using Projectivization.ind with
  | h w' hw' =>
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨hermInner w' v / (euclideanNormSq w' : ℂ), (projApply_mk hw' v).symm⟩

/-- Abstract homotopy lifting helper for the Hopf bundle on any compact space `K`, keeping
`StdSimplex.topologicalSpace` and `simplexContract` opaque to avoid `whnf` blowup. -/
private theorem hopf_lift_of_homotopy {K : Type*} [TopologicalSpace K] [CompactSpace K] {N : ℕ}
    (H : K × unitInterval → ComplexProjectiveSpace N) (hH_cont : Continuous H)
    (y₀ : ComplexProjectiveSpace N) (hH0 : ∀ x : K, H (x, 0) = y₀) :
    ∃ u : K → Fin (N + 1) → ℂ,
      Continuous u ∧
      (∀ x, euclideanNormSq (u x) = 1) ∧
      (∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = H (x, 1)) := by
  let G : K → unitInterval → unitInterval → ℝ := fun x s t ↦ projOverlap (H (x, t)) (H (x, s))
  have hG_cont : Continuous (fun p : K × unitInterval × unitInterval ↦ G p.1 p.2.1 p.2.2) :=
    (continuous_projOverlap N).comp
      ((hH_cont.comp continuous_prod_fst_snd2).prodMk (hH_cont.comp continuous_prod_fst_snd1))
  have hG_diag : ∀ x s, 0 < G x s s := fun x s ↦ by
    dsimp [G]
    rw [projOverlap_self]
    exact zero_lt_one
  obtain ⟨m, hm_pos, hm_step⟩ := exists_step_of_compact_diag G hG_cont hG_diag
  have hw₀ : ∃ w₀ : Fin (N + 1) → ℂ, euclideanNormSq w₀ = 1 ∧
      ∀ hne : w₀ ≠ 0, Projectivization.mk ℂ w₀ hne = y₀ := by
    induction y₀ using Projectivization.ind with
    | h w hw =>
      exact ⟨normalizeVec w, euclideanNormSq_normalizeVec hw, fun _ ↦ mk_normalizeVec hw⟩
  obtain ⟨w₀, hw₀_unit, hw₀_mk⟩ := hw₀
  have hstep : ∀ r : ℕ, ∃ u : K → Fin (N + 1) → ℂ,
      Continuous u ∧
      (∀ x, euclideanNormSq (u x) = 1) ∧
      (∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = H (x, stepTime m r)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ ↦ w₀, continuous_const, fun _ ↦ hw₀_unit, fun x hne ↦ ?_⟩
      rw [stepTime_zero, hH0 x]
      exact hw₀_mk hne
    | succ r ih =>
      obtain ⟨u, hu_cont, hu_unit, hu_mk⟩ := ih
      have hu_ne : ∀ x, u x ≠ 0 := fun x h0 ↦ by
        have h1 := hu_unit x
        rw [h0] at h1
        simp [euclideanNormSq] at h1
      let w : K → Fin (N + 1) → ℂ := fun x ↦ projApply (H (x, stepTime m (r + 1))) (u x)
      have hw_ne : ∀ x, w x ≠ 0 := fun x h0 ↦ by
        have hpos : 0 < projOverlap (H (x, stepTime m (r + 1))) (H (x, stepTime m r)) :=
          hm_step x (stepTime m r) (stepTime m (r + 1)) (stepTime_step_le hm_pos r)
        have hsq : euclideanNormSq (w x) =
            projOverlap (H (x, stepTime m (r + 1))) (H (x, stepTime m r)) := by
          dsimp [w]
          rw [euclideanNormSq_projApply_of_unit _ (hu_ne x) (hu_unit x), hu_mk x (hu_ne x)]
        rw [h0] at hsq
        simp [euclideanNormSq] at hsq
        linarith
      have hH_r1 : Continuous (fun x : K ↦ H (x, stepTime m (r + 1))) :=
        hH_cont.comp (continuous_prod_mk_const (stepTime m (r + 1)))
      have hw_cont : Continuous w := continuous_projApply hH_r1 hu_cont
      refine ⟨fun x ↦ normalizeVec (w x), continuous_normalizeVec hw_cont hw_ne,
        fun x ↦ euclideanNormSq_normalizeVec (hw_ne x), fun x hne ↦ ?_⟩
      rw [mk_normalizeVec (hw_ne x), mk_projApply _ (hw_ne x)]
  obtain ⟨u, hu_cont, hu_unit, hu_mk⟩ := hstep m
  refine ⟨u, hu_cont, hu_unit, fun x hne ↦ ?_⟩
  have h1 := hu_mk x hne
  rwa [stepTime_self hm_pos] at h1

/-- **Hopf Bundle Simplex Lifting Theorem (`hopf_exists_continuous_lift`)**:
Every continuous map `f : Δ^n → ℂℙ^N` from a standard topological `n`-simplex admits a global
continuous unit lift `u : Δ^n → S^{2N+1} ⊂ ℂ^{N+1}`! -/
theorem hopf_exists_continuous_lift {N n : ℕ}
    (f : StdSimplex ℝ (Fin (n + 1)) → ComplexProjectiveSpace N) (hf : Continuous f) :
    ∃ u : StdSimplex ℝ (Fin (n + 1)) → Fin (N + 1) → ℂ,
      Continuous u ∧
      (∀ x, euclideanNormSq (u x) = 1) ∧
      (∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = f x) := by
  obtain ⟨u, hu_cont, hu_unit, hu_mk⟩ :=
    hopf_lift_of_homotopy (K := StdSimplex ℝ (Fin (n + 1)))
      (fun p ↦ f (simplexContract p.1 p.2)) (hf.comp (continuous_simplexContract n))
      (f (.single 0)) (fun x ↦ by rw [simplexContract_zero])
  exact ⟨u, hu_cont, hu_unit, fun x hne ↦ by simpa only [simplexContract_one] using hu_mk x hne⟩

-- === SECTION 3: S¹ Angle Lifting (Complex.arg), Uniqueness, and Boundary Winding Number ===

/-- Helper: phase function `e^{2πi θ}` on `ℝ`. -/
def circleExp (θ : ℝ) : ℂ :=
  Complex.exp ((2 * π * θ : ℝ) * Complex.I)

lemma norm_circleExp (θ : ℝ) : ‖circleExp θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * π * θ)

lemma circleExp_add (a b : ℝ) : circleExp (a + b) = circleExp a * circleExp b := by
  dsimp [circleExp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma circleExp_neg (a : ℝ) : circleExp (-a) = (circleExp a)⁻¹ := by
  dsimp [circleExp]
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma circleExp_sub (a b : ℝ) : circleExp (a - b) = circleExp a / circleExp b := by
  rw [sub_eq_add_neg, circleExp_add, circleExp_neg, div_eq_mul_inv]

lemma circleExp_arg_div_two_pi {z : ℂ} (hz : ‖z‖ = 1) :
    circleExp (z.arg / (2 * π)) = z := by
  dsimp [circleExp]
  have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [mul_div_cancel₀ _ h2pi]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

lemma circleExp_eq_one_iff (θ : ℝ) : circleExp θ = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) := by
  dsimp [circleExp]
  rw [Complex.exp_eq_one_iff]
  have h2pi : (2 * π : ℂ) ≠ 0 := by
    norm_cast
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : ((2 * π * θ : ℝ) : ℂ) = ((2 * π * (k : ℝ) : ℝ) : ℂ) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      calc
        ((2 * π * θ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) := hk
        _ = ((2 * π * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hR : 2 * π * θ = 2 * π * (k : ℝ) := Complex.ofReal_injective hmul
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hR
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

lemma circleExp_eq_iff (a b : ℝ) : circleExp a = circleExp b ↔ ∃ k : ℤ, a - b = (k : ℝ) := by
  rw [← circleExp_eq_one_iff, circleExp_sub, div_eq_one_iff_eq (by
    intro h0
    have h1 := norm_circleExp b
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1)]

/-- Abstract homotopy angle-lifting helper on any compact space `K`. -/
private theorem circle_lift_of_homotopy {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (H : K × unitInterval → ℂ) (hH_cont : Continuous H) (hH_unit : ∀ p, ‖H p‖ = 1)
    (c₀ : ℂ) (hc₀_unit : ‖c₀‖ = 1) (hH0 : ∀ x : K, H (x, 0) = c₀) :
    ∃ θ : K → ℝ, Continuous θ ∧ ∀ x, circleExp (θ x) = H (x, 1) := by
  have hH_ne : ∀ p : K × unitInterval, H p ≠ 0 := fun p h0 ↦ by
    have h1 := hH_unit p
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  let G : K → unitInterval → unitInterval → ℝ := fun x s t ↦ (H (x, t) / H (x, s)).re
  have hG_cont : Continuous (fun p : K × unitInterval × unitInterval ↦ G p.1 p.2.1 p.2.2) :=
    Complex.continuous_re.comp
      ((hH_cont.comp continuous_prod_fst_snd2).div (hH_cont.comp continuous_prod_fst_snd1)
        fun p ↦ hH_ne (p.1, p.2.1))
  have hG_diag : ∀ x s, 0 < G x s s := fun x s ↦ by
    dsimp [G]
    rw [div_self (hH_ne (x, s)), Complex.one_re]
    exact zero_lt_one
  obtain ⟨m, hm_pos, hm_step⟩ := exists_step_of_compact_diag G hG_cont hG_diag
  have hstep : ∀ r : ℕ, ∃ θ : K → ℝ,
      Continuous θ ∧ ∀ x, circleExp (θ x) = H (x, stepTime m r) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ ↦ c₀.arg / (2 * π), continuous_const, fun x ↦ ?_⟩
      rw [stepTime_zero, hH0 x]
      exact circleExp_arg_div_two_pi hc₀_unit
    | succ r ih =>
      obtain ⟨θ, hθ_cont, hθ_eq⟩ := ih
      let q : K → ℂ := fun x ↦ H (x, stepTime m (r + 1)) / H (x, stepTime m r)
      have hq_cont : Continuous q :=
        (hH_cont.comp (continuous_prod_mk_const (stepTime m (r + 1)))).div
          (hH_cont.comp (continuous_prod_mk_const (stepTime m r)))
          (fun x ↦ hH_ne (x, stepTime m r))
      have hq_slit : ∀ x, q x ∈ Complex.slitPlane := fun x ↦
        Complex.mem_slitPlane_iff.mpr
          (Or.inl (hm_step x (stepTime m r) (stepTime m (r + 1)) (stepTime_step_le hm_pos r)))
      have hq_unit : ∀ x, ‖q x‖ = 1 := fun x ↦ by
        dsimp [q]
        rw [norm_div, hH_unit, hH_unit, div_one]
      have harg_cont : Continuous (fun x ↦ (q x).arg / (2 * π)) := by
        have hc : Continuous (fun x ↦ (q x).arg) :=
          continuous_iff_continuousAt.mpr fun x ↦
            (Complex.continuousAt_arg (hq_slit x)).comp hq_cont.continuousAt
        exact hc.div_const (2 * π)
      refine ⟨fun x ↦ θ x + (q x).arg / (2 * π), hθ_cont.add harg_cont, fun x ↦ ?_⟩
      rw [circleExp_add, hθ_eq x, circleExp_arg_div_two_pi (hq_unit x)]
      dsimp [q]
      exact mul_div_cancel₀ _ (hH_ne (x, stepTime m r))
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hstep m
  refine ⟨θ, hθ_cont, fun x ↦ ?_⟩
  have h1 := hθ_eq x
  rwa [stepTime_self hm_pos] at h1

/-- **Circle Angle Lifting Theorem (`circle_exists_angle_lift`)**:
Every continuous map `φ : Δ^n → S¹ ⊂ ℂ` lifts continuously to `θ : Δ^n → ℝ` with
`circleExp (θ x) = φ x`. -/
theorem circle_exists_angle_lift {n : ℕ}
    (φ : StdSimplex ℝ (Fin (n + 1)) → ℂ) (hφ_cont : Continuous φ) (hφ_unit : ∀ x, ‖φ x‖ = 1) :
    ∃ θ : StdSimplex ℝ (Fin (n + 1)) → ℝ,
      Continuous θ ∧ ∀ x, circleExp (θ x) = φ x := by
  obtain ⟨θ, hθ_cont, hθ_eq⟩ :=
    circle_lift_of_homotopy (K := StdSimplex ℝ (Fin (n + 1)))
      (fun p ↦ φ (simplexContract p.1 p.2)) (hφ_cont.comp (continuous_simplexContract n))
      (fun p ↦ hφ_unit _) (φ (.single 0)) (hφ_unit (.single 0))
      (fun x ↦ by rw [simplexContract_zero])
  exact ⟨θ, hθ_cont, fun x ↦ by simpa only [simplexContract_one] using hθ_eq x⟩

/-- **Uniqueness of Continuous Angle Lifts Up to an Integer Constant** on connected `X`. -/
theorem angle_lift_sub_const_int {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {θ₁ θ₂ : X → ℝ} (h₁ : Continuous θ₁) (h₂ : Continuous θ₂)
    (heq : ∀ x, circleExp (θ₁ x) = circleExp (θ₂ x)) :
    ∃ k : ℤ, ∀ x, θ₁ x - θ₂ x = (k : ℝ) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨k, hk₀⟩ := (circleExp_eq_iff (θ₁ x₀) (θ₂ x₀)).mp (heq x₀)
  refine ⟨k, ?_⟩
  let S : Set X := { x | θ₁ x - θ₂ x = (k : ℝ) }
  have hclosed : IsClosed S := isClosed_eq (h₁.sub h₂) continuous_const
  have hopen : IsOpen S := by
    have hEq : S = (fun x ↦ θ₁ x - θ₂ x) ⁻¹' Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro hx
        rw [hx]
        constructor <;> linarith
      · rintro ⟨hl, hr⟩
        obtain ⟨m, hm⟩ := (circleExp_eq_iff (θ₁ x) (θ₂ x)).mp (heq x)
        rw [hm] at hl hr ⊢
        have hmk : m = k := by
          have h1 : (k : ℝ) - 1 < (m : ℝ) := by linarith
          have h2 : (m : ℝ) < (k : ℝ) + 1 := by linarith
          have h1' : k - 1 < m := by exact_mod_cast h1
          have h2' : m < k + 1 := by exact_mod_cast h2
          omega
        exact_mod_cast hmk
    rw [hEq]
    exact isOpen_Ioo.preimage (h₁.sub h₂)
  have huniv : S = Set.univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨x₀, hk₀⟩)
  intro x
  have : x ∈ S := by rw [huniv]; trivial
  exact this

/-- **Net Edge Winding `Δ(φ) ∈ ℝ`** of any continuous map `φ : Δ¹ → S¹`:
defined as `θ(e₁) - θ(e₀)` for a continuous real lift `θ` of `φ`. -/
def edgeWinding (φ : StdSimplex ℝ (Fin 2) → ℂ)
    (hφ_cont : Continuous φ) (hφ_unit : ∀ x, ‖φ x‖ = 1) : ℝ :=
  let θ := Classical.choose (circle_exists_angle_lift φ hφ_cont hφ_unit)
  θ (.single 1) - θ (.single 0)

/-- Lift-independence of `edgeWinding`: ANY continuous lift `θ : Δ¹ → ℝ` of `φ` computes the exact
same value `edgeWinding φ = θ(e₁) - θ(e₀)`. -/
theorem edgeWinding_eq_of_lift {φ : StdSimplex ℝ (Fin 2) → ℂ}
    (hφ_cont : Continuous φ) (hφ_unit : ∀ x, ‖φ x‖ = 1)
    {θ : StdSimplex ℝ (Fin 2) → ℝ} (hθ_cont : Continuous θ)
    (hθ_eq : ∀ x, circleExp (θ x) = φ x) :
    edgeWinding φ hφ_cont hφ_unit = θ (.single 1) - θ (.single 0) := by
  let θ₀ := Classical.choose (circle_exists_angle_lift φ hφ_cont hφ_unit)
  have hθ₀ := Classical.choose_spec (circle_exists_angle_lift φ hφ_cont hφ_unit)
  obtain ⟨k, hk⟩ := angle_lift_sub_const_int hθ₀.1 hθ_cont fun x ↦ (hθ₀.2 x).trans (hθ_eq x).symm
  have h1 := hk (.single 1)
  have h0 := hk (.single 0)
  change θ₀ (.single 1) - θ₀ (.single 0) = θ (.single 1) - θ (.single 0)
  linarith

lemma circleExp_edgeWinding {φ : StdSimplex ℝ (Fin 2) → ℂ}
    (hφ_cont : Continuous φ) (hφ_unit : ∀ x, ‖φ x‖ = 1) :
    circleExp (edgeWinding φ hφ_cont hφ_unit) = φ (.single 1) / φ (.single 0) := by
  let θ₀ := Classical.choose (circle_exists_angle_lift φ hφ_cont hφ_unit)
  have hθ₀ := Classical.choose_spec (circle_exists_angle_lift φ hφ_cont hφ_unit)
  change circleExp (θ₀ (.single 1) - θ₀ (.single 0)) = _
  rw [circleExp_sub, hθ₀.2, hθ₀.2]

lemma edgeWinding_congr {φ₁ φ₂ : StdSimplex ℝ (Fin 2) → ℂ}
    (h₁c : Continuous φ₁) (h₁u : ∀ x, ‖φ₁ x‖ = 1)
    (h₂c : Continuous φ₂) (h₂u : ∀ x, ‖φ₂ x‖ = 1)
    (h : ∀ x, φ₁ x = φ₂ x) :
    edgeWinding φ₁ h₁c h₁u = edgeWinding φ₂ h₂c h₂u := by
  obtain ⟨θ, hθc, hθe⟩ := circle_exists_angle_lift φ₂ h₂c h₂u
  rw [edgeWinding_eq_of_lift h₁c h₁u hθc (fun x ↦ (hθe x).trans (h x).symm),
    edgeWinding_eq_of_lift h₂c h₂u hθc hθe]

lemma edgeWinding_mul {φ₁ φ₂ : StdSimplex ℝ (Fin 2) → ℂ}
    (h₁c : Continuous φ₁) (h₁u : ∀ x, ‖φ₁ x‖ = 1)
    (h₂c : Continuous φ₂) (h₂u : ∀ x, ‖φ₂ x‖ = 1) :
    edgeWinding (fun x ↦ φ₁ x * φ₂ x) (h₁c.mul h₂c)
      (fun x ↦ by rw [norm_mul, h₁u x, h₂u x, mul_one]) =
      edgeWinding φ₁ h₁c h₁u + edgeWinding φ₂ h₂c h₂u := by
  obtain ⟨θ₁, hθ₁c, hθ₁e⟩ := circle_exists_angle_lift φ₁ h₁c h₁u
  obtain ⟨θ₂, hθ₂c, hθ₂e⟩ := circle_exists_angle_lift φ₂ h₂c h₂u
  have hadd : Continuous (fun x ↦ θ₁ x + θ₂ x) := hθ₁c.add hθ₂c
  rw [edgeWinding_eq_of_lift h₁c h₁u hθ₁c hθ₁e, edgeWinding_eq_of_lift h₂c h₂u hθ₂c hθ₂e,
    edgeWinding_eq_of_lift _ _ hadd (fun x ↦ by rw [circleExp_add, hθ₁e, hθ₂e])]
  ring

lemma edgeWinding_inv {φ : StdSimplex ℝ (Fin 2) → ℂ}
    (hφc : Continuous φ) (hφu : ∀ x, ‖φ x‖ = 1) :
    edgeWinding (fun x ↦ (φ x)⁻¹)
      (hφc.inv₀ fun x h0 ↦ by have := hφu x; rw [h0, norm_zero] at this; exact zero_ne_one this)
      (fun x ↦ by rw [norm_inv, hφu x, inv_one]) =
      -edgeWinding φ hφc hφu := by
  obtain ⟨θ, hθc, hθe⟩ := circle_exists_angle_lift φ hφc hφu
  have hneg : Continuous (fun x ↦ -θ x) := hθc.neg
  rw [edgeWinding_eq_of_lift hφc hφu hθc hθe,
    edgeWinding_eq_of_lift _ _ hneg (fun x ↦ by rw [circleExp_neg, hθe])]
  ring

lemma edgeWinding_const {c : ℂ} (hc : ‖c‖ = 1) :
    edgeWinding (fun _ ↦ c) continuous_const (fun _ ↦ hc) = 0 := by
  rw [edgeWinding_eq_of_lift continuous_const (fun _ ↦ hc) continuous_const
    (fun _ ↦ circleExp_arg_div_two_pi hc), sub_self]

/-- **Boundary Winding Vanishing on `Δ²`**: for any continuous map `ψ : Δ² → S¹`, the alternating
sum of its edge windings around `∂Δ²` telescopes identically to `0`! -/
theorem edgeWinding_boundary_of_simplex_map {ψ : StdSimplex ℝ (Fin 3) → ℂ}
    (hψc : Continuous ψ) (hψu : ∀ x, ‖ψ x‖ = 1) :
    edgeWinding (fun x ↦ ψ (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x))
      (hψc.comp (StdSimplex.continuous_map ℝ _)) (fun _ ↦ hψu _) -
    edgeWinding (fun x ↦ ψ (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x))
      (hψc.comp (StdSimplex.continuous_map ℝ _)) (fun _ ↦ hψu _) +
    edgeWinding (fun x ↦ ψ (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x))
      (hψc.comp (StdSimplex.continuous_map ℝ _)) (fun _ ↦ hψu _) = 0 := by
  obtain ⟨θ, hθc, hθe⟩ := circle_exists_angle_lift ψ hψc hψu
  rw [edgeWinding_eq_of_lift _ _ (hθc.comp (StdSimplex.continuous_map ℝ _)) (fun x ↦ hθe _),
    edgeWinding_eq_of_lift _ _ (hθc.comp (StdSimplex.continuous_map ℝ _)) (fun x ↦ hθe _),
    edgeWinding_eq_of_lift _ _ (hθc.comp (StdSimplex.continuous_map ℝ _)) (fun x ↦ hθe _)]
  simp only [Function.comp_apply, StdSimplex.map_single]
  have h00 : (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) = (1 : Fin 3) := by decide
  have h01 : (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
  have h10 : (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) = (0 : Fin 3) := by decide
  have h11 : (SimplexCategory.δ (1 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
  have h20 : (SimplexCategory.δ (2 : Fin 3)) (0 : Fin 2) = (0 : Fin 3) := by decide
  have h21 : (SimplexCategory.δ (2 : Fin 3)) (1 : Fin 2) = (1 : Fin 3) := by decide
  rw [h00, h01, h10, h11, h20, h21]
  ring

-- === SECTION 4: Canonical Hopf–Chern 2-Cocycle (hopfChernCocycle) & d c₁ = 0 ===

/-- The universe-`u` topological space `ULift.{u} (ComplexProjectiveSpace N)` in `TopCat.{u}`. -/
abbrev CPNTop (N : ℕ) : TopCat.{u} :=
  TopCat.of (ULift.{u} (ComplexProjectiveSpace N))

/-- Canonical isomorphism `ℙ^N_ℂ(ℂ) ≅ CPNTop N` in `TopCat.{u}` induced by
`projSpaceCanonicalHomeomorph`. -/
def projSpaceToCPNTopIso (N : ℕ) :
    complexPointsTop (projSpaceToSpecC.{u} N) ≅ CPNTop.{u} N where
  hom := TopCat.ofHom
    ⟨fun x ↦ ULift.up (projSpaceCanonicalHomeomorph.{u} N x),
      continuous_uliftUp.comp (projSpaceCanonicalHomeomorph.{u} N).continuous⟩
  inv := TopCat.ofHom
    ⟨fun y ↦ (projSpaceCanonicalHomeomorph.{u} N).symm y.down,
      (projSpaceCanonicalHomeomorph.{u} N).symm.continuous.comp continuous_uliftDown⟩
  hom_inv_id := by
    ext x
    exact congrArg Subtype.val ((projSpaceCanonicalHomeomorph.{u} N).symm_apply_apply x)
  inv_hom_id := by
    ext ⟨y⟩
    exact (projSpaceCanonicalHomeomorph.{u} N).apply_symm_apply y

/-- Extract the continuous map `Δ^n → ℂℙ^N` underlying a singular `n`-simplex of `CPNTop N`. -/
def simplexMap {N n : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋n⦌) :
    StdSimplex ℝ (Fin (n + 1)) → ComplexProjectiveSpace N :=
  fun x ↦ (TopCat.toSSetObjEquiv (CPNTop.{u} N) (op ⦋n⦌) σ x).down

lemma continuous_simplexMap {N n : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋n⦌) :
    Continuous (simplexMap σ) :=
  continuous_uliftDown.comp (TopCat.toSSetObjEquiv (CPNTop.{u} N) (op ⦋n⦌) σ).continuous

lemma simplexMap_δ {N n : ℕ} (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋n + 1⦌) (x : StdSimplex ℝ (Fin (n + 1))) :
    simplexMap ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) x =
      simplexMap σ (StdSimplex.map (SimplexCategory.δ i) x) :=
  rfl

/-- Ratio identity for unit vectors on the same complex line `[u] = [v]`:
`u = ⟨v, u⟩ • v` and `‖⟨v, u⟩‖ = 1`! -/
lemma unit_ratio_smul {N : ℕ} {u v : Fin (N + 1) → ℂ}
    (hu_unit : euclideanNormSq u = 1) (hv_unit : euclideanNormSq v = 1)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hmk : Projectivization.mk ℂ u hu_ne = Projectivization.mk ℂ v hv_ne) :
    u = hermInner v u • v ∧ ‖hermInner v u‖ = 1 := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u v hu_ne hv_ne).mp hmk
  have hinner : hermInner v u = c := by
    rw [← hc, hermInner_smul_right, hermInner_self, hv_unit, Complex.ofReal_one, mul_one]
  refine ⟨by rw [hinner]; exact hc.symm, ?_⟩
  rw [hinner]
  have hns : Complex.normSq c = 1 := by
    have h1 := hu_unit
    rw [← hc, euclideanNormSq_smul, hv_unit, mul_one] at h1
    exact h1
  have hsq : ‖c‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
  nlinarith [norm_nonneg c]

/-- Multiplicativity of unit-vector ratios along the same complex line:
`⟨w, u⟩ = ⟨v, u⟩ * ⟨w, v⟩`. -/
lemma unit_ratio_trans {N : ℕ} {u v w : Fin (N + 1) → ℂ}
    (hu : euclideanNormSq u = 1) (hv : euclideanNormSq v = 1) (hw : euclideanNormSq w = 1)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hw_ne : w ≠ 0)
    (huv : Projectivization.mk ℂ u hu_ne = Projectivization.mk ℂ v hv_ne)
    (hvw : Projectivization.mk ℂ v hv_ne = Projectivization.mk ℂ w hw_ne) :
    hermInner w u = hermInner v u * hermInner w v := by
  have h1 := (unit_ratio_smul hu hv hu_ne hv_ne huv).1
  have h2 := (unit_ratio_smul hv hw hv_ne hw_ne hvw).1
  conv_lhs => rw [h1, hermInner_smul_right]

lemma unit_ne_zero {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : euclideanNormSq v = 1) : v ≠ 0 := by
  intro h0
  rw [h0] at hv
  simp [euclideanNormSq] at hv

/-- Chosen unit representative `hopfSection N y ∈ S^{2N+1}` for every point `y ∈ ℂℙ^N`. -/
def hopfSection (N : ℕ) (y : ComplexProjectiveSpace N) : Fin (N + 1) → ℂ :=
  normalizeVec y.rep

lemma hopfSection_unit (N : ℕ) (y : ComplexProjectiveSpace N) :
    euclideanNormSq (hopfSection N y) = 1 :=
  euclideanNormSq_normalizeVec y.rep_ne_zero

lemma hopfSection_ne_zero (N : ℕ) (y : ComplexProjectiveSpace N) :
    hopfSection N y ≠ 0 :=
  unit_ne_zero (hopfSection_unit N y)

lemma hopfSection_mk (N : ℕ) (y : ComplexProjectiveSpace N) :
    Projectivization.mk ℂ (hopfSection N y) (hopfSection_ne_zero N y) = y := by
  dsimp [hopfSection]
  rw [mk_normalizeVec y.rep_ne_zero, Projectivization.mk_rep]

/-- Chosen continuous unit lift `hopfEdgeLift N γ : Δ¹ → S^{2N+1}` of every singular 1-simplex
`γ` of `CPNTop N`, adjusted by a linear phase so that BOTH endpoints match `hopfSection N`! -/
def hopfEdgeLift (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌) :
    StdSimplex ℝ (Fin 2) → Fin (N + 1) → ℂ :=
  let u := Classical.choose (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  let α₀ := (hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0)))).arg
  let α₁ := (hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1)))).arg
  fun x ↦ Complex.exp (((x.weights 0 * α₀ + x.weights 1 * α₁ : ℝ) : ℂ) * Complex.I) • u x

lemma hopfEdgeLift_continuous (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌) :
    Continuous (hopfEdgeLift N γ) := by
  dsimp only [hopfEdgeLift]
  let u := Classical.choose (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hu := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  let α₀ : ℝ := (hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0)))).arg
  let α₁ : ℝ := (hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1)))).arg
  have hw0 : Continuous (fun x : StdSimplex ℝ (Fin 2) ↦ x.weights 0) :=
    StdSimplex.continuous_weights_apply (R := ℝ) 0
  have hw1 : Continuous (fun x : StdSimplex ℝ (Fin 2) ↦ x.weights 1) :=
    StdSimplex.continuous_weights_apply (R := ℝ) 1
  have hphase : Continuous (fun x : StdSimplex ℝ (Fin 2) ↦
      Complex.exp (((x.weights 0 * α₀ + x.weights 1 * α₁ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((hw0.mul continuous_const).add (hw1.mul continuous_const))).mul continuous_const)
  exact hphase.smul hu.1

lemma hopfEdgeLift_unit (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌)
    (x : StdSimplex ℝ (Fin 2)) :
    euclideanNormSq (hopfEdgeLift N γ x) = 1 := by
  dsimp only [hopfEdgeLift]
  have hu := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  rw [euclideanNormSq_smul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
    one_mul, hu.2.1 x]

lemma hopfEdgeLift_ne_zero (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌)
    (x : StdSimplex ℝ (Fin 2)) :
    hopfEdgeLift N γ x ≠ 0 :=
  unit_ne_zero (hopfEdgeLift_unit N γ x)

lemma hopfEdgeLift_mk (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌)
    (x : StdSimplex ℝ (Fin 2)) :
    Projectivization.mk ℂ (hopfEdgeLift N γ x) (hopfEdgeLift_ne_zero N γ x) = simplexMap γ x := by
  have hu := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hne := unit_ne_zero (hu.2.1 x)
  rw [← hu.2.2 x hne, Projectivization.mk_eq_mk_iff']
  exact ⟨_, rfl⟩

lemma hopfEdgeLift_zero (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌) :
    hopfEdgeLift N γ (.single 0) = hopfSection N (simplexMap γ (.single 0)) := by
  dsimp only [hopfEdgeLift]
  let u := Classical.choose (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hu := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hne : u (.single 0) ≠ 0 := unit_ne_zero (hu.2.1 (.single 0))
  have hw0 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0 = 1 := by simp
  have hw1 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 := by
    simp [StdSimplex.weights_single]
  change Complex.exp
      ((((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0 *
          (hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0)))).arg +
        (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 *
          (hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1)))).arg : ℝ) : ℂ) *
        Complex.I) • u (.single 0) =
    hopfSection N (simplexMap γ (.single 0))
  rw [hw0, hw1, one_mul, zero_mul, add_zero]
  have hrat := unit_ratio_smul (hopfSection_unit N (simplexMap γ (.single 0)))
    (hu.2.1 (.single 0)) (hopfSection_ne_zero N _) hne
    ((hopfSection_mk N _).trans (hu.2.2 (.single 0) hne).symm)
  have hexp :
      Complex.exp (((hermInner (u (.single 0))
          (hopfSection N (simplexMap γ (.single 0)))).arg : ℂ) * Complex.I) =
        hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0))) := by
    have h := Complex.norm_mul_exp_arg_mul_I
      (hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0))))
    rwa [hrat.2, Complex.ofReal_one, one_mul] at h
  rw [hexp]
  exact hrat.1.symm

lemma hopfEdgeLift_one (N : ℕ) (γ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋1⦌) :
    hopfEdgeLift N γ (.single 1) = hopfSection N (simplexMap γ (.single 1)) := by
  dsimp only [hopfEdgeLift]
  let u := Classical.choose (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hu := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap γ) (continuous_simplexMap γ))
  have hne : u (.single 1) ≠ 0 := unit_ne_zero (hu.2.1 (.single 1))
  have hw0 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0 = 0 := by
    simp [StdSimplex.weights_single]
  have hw1 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1 := by simp
  change Complex.exp
      ((((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0 *
          (hermInner (u (.single 0)) (hopfSection N (simplexMap γ (.single 0)))).arg +
        (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 *
          (hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1)))).arg : ℝ) : ℂ) *
        Complex.I) • u (.single 1) =
    hopfSection N (simplexMap γ (.single 1))
  rw [hw0, hw1, zero_mul, one_mul, zero_add]
  have hrat := unit_ratio_smul (hopfSection_unit N (simplexMap γ (.single 1)))
    (hu.2.1 (.single 1)) (hopfSection_ne_zero N _) hne
    ((hopfSection_mk N _).trans (hu.2.2 (.single 1) hne).symm)
  have hexp :
      Complex.exp (((hermInner (u (.single 1))
          (hopfSection N (simplexMap γ (.single 1)))).arg : ℂ) * Complex.I) =
        hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1))) := by
    have h := Complex.norm_mul_exp_arg_mul_I
      (hermInner (u (.single 1)) (hopfSection N (simplexMap γ (.single 1))))
    rwa [hrat.2, Complex.ofReal_one, one_mul] at h
  rw [hexp]
  exact hrat.1.symm

/-- For a 2-simplex `σ`, a continuous unit lift `u : Δ² → S^{2N+1}`, and face `i : Fin 3`,
the circle-valued transition ratio `φ_i(x) = ⟨hopfEdgeLift(δ_i σ)(x), u(δ_i x)⟩`. -/
def hopfFaceRatio {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    (u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ) (i : Fin 3) :
    StdSimplex ℝ (Fin 2) → ℂ :=
  fun x ↦ hermInner (hopfEdgeLift N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) x)
    (u (StdSimplex.map (SimplexCategory.δ i) x))

lemma continuous_hopfFaceRatio {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ} (hu_cont : Continuous u) (i : Fin 3) :
    Continuous (hopfFaceRatio σ u i) :=
  continuous_hermInner (hopfEdgeLift_continuous N _)
    (hu_cont.comp (StdSimplex.continuous_map ℝ _))

lemma norm_hopfFaceRatio {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ}
    (hu_unit : ∀ x, euclideanNormSq (u x) = 1)
    (hu_mk : ∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = simplexMap σ x)
    (i : Fin 3) (x : StdSimplex ℝ (Fin 2)) :
    ‖hopfFaceRatio σ u i x‖ = 1 :=
  (unit_ratio_smul (hu_unit _) (hopfEdgeLift_unit N _ x) (unit_ne_zero (hu_unit _))
    (hopfEdgeLift_ne_zero N _ x)
    ((hu_mk _ _).trans
      (hopfEdgeLift_mk N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) x).symm)).2

/-- Alternating sum `Δ(φ₀) - Δ(φ₁) + Δ(φ₂) ∈ ℝ` for a 2-simplex `σ` and lift `u`. -/
def hopfCofaceSum {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ} (hu_cont : Continuous u)
    (hu_unit : ∀ x, euclideanNormSq (u x) = 1)
    (hu_mk : ∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = simplexMap σ x) : ℝ :=
  edgeWinding (hopfFaceRatio σ u 0) (continuous_hopfFaceRatio σ hu_cont 0)
      (norm_hopfFaceRatio σ hu_unit hu_mk 0) -
    edgeWinding (hopfFaceRatio σ u 1) (continuous_hopfFaceRatio σ hu_cont 1)
      (norm_hopfFaceRatio σ hu_unit hu_mk 1) +
    edgeWinding (hopfFaceRatio σ u 2) (continuous_hopfFaceRatio σ hu_cont 2)
      (norm_hopfFaceRatio σ hu_unit hu_mk 2)

/-- **Exact Integrality**: `hopfCofaceSum σ u` is ALWAYS an integer (`exp(2πi · sum) = 1`),
because the endpoint values of `hopfEdgeLift(δ_i σ)` all agree with `hopfSection` and cancel in
pairs around `∂Δ²`! -/
theorem hopfCofaceSum_isInt {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ} (hu_cont : Continuous u)
    (hu_unit : ∀ x, euclideanNormSq (u x) = 1)
    (hu_mk : ∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = simplexMap σ x) :
    ∃ k : ℤ, hopfCofaceSum σ hu_cont hu_unit hu_mk = (k : ℝ) := by
  rw [← circleExp_eq_one_iff]
  dsimp only [hopfCofaceSum]
  rw [circleExp_add, circleExp_sub, circleExp_edgeWinding, circleExp_edgeWinding,
    circleExp_edgeWinding]
  have h00 : (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) = (1 : Fin 3) := by decide
  have h01 : (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
  have h10 : (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) = (0 : Fin 3) := by decide
  have h11 : (SimplexCategory.δ (1 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
  have h20 : (SimplexCategory.δ (2 : Fin 3)) (0 : Fin 2) = (0 : Fin 3) := by decide
  have h21 : (SimplexCategory.δ (2 : Fin 3)) (1 : Fin 2) = (1 : Fin 3) := by decide
  have hφ : ∀ (i : Fin 3) (v : Fin 2),
      hopfFaceRatio σ u i (.single v) =
        hermInner (hopfSection N (simplexMap σ (.single ((SimplexCategory.δ i) v))))
          (u (.single ((SimplexCategory.δ i) v))) := by
    intro i v
    dsimp [hopfFaceRatio]
    rcases v with ⟨_ | _ | _, hv⟩
    · change hermInner (hopfEdgeLift N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) (.single 0))
          (u (StdSimplex.map (SimplexCategory.δ i) (.single 0))) =
        hermInner (hopfSection N (simplexMap σ (.single ((SimplexCategory.δ i) (0 : Fin 2)))))
          (u (.single ((SimplexCategory.δ i) (0 : Fin 2))))
      rw [hopfEdgeLift_zero, simplexMap_δ, StdSimplex.map_single]
    · change hermInner (hopfEdgeLift N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) (.single 1))
          (u (StdSimplex.map (SimplexCategory.δ i) (.single 1))) =
        hermInner (hopfSection N (simplexMap σ (.single ((SimplexCategory.δ i) (1 : Fin 2)))))
          (u (.single ((SimplexCategory.δ i) (1 : Fin 2))))
      rw [hopfEdgeLift_one, simplexMap_δ, StdSimplex.map_single]
    · omega
  have hne : ∀ (m : Fin 3),
      hermInner (hopfSection N (simplexMap σ (.single m))) (u (.single m)) ≠ 0 := by
    intro m h0
    have hnorm := (unit_ratio_smul (hu_unit (.single m)) (hopfSection_unit N _)
      (unit_ne_zero (hu_unit _)) (hopfSection_ne_zero N _)
      ((hu_mk _ _).trans (hopfSection_mk N _).symm)).2
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [hφ 0 1, hφ 0 0, hφ 1 1, hφ 1 0, hφ 2 1, hφ 2 0, h00, h01, h10, h11, h20, h21]
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  field_simp [h0, h1, h2]

/-- **Lift Independence**: `hopfCofaceSum σ u` does NOT depend on the choice of continuous unit
lift `u : Δ² → S^{2N+1}` of `σ`! -/
theorem hopfCofaceSum_eq {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u v : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ}
    (hu_cont : Continuous u) (hu_unit : ∀ x, euclideanNormSq (u x) = 1)
    (hu_mk : ∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = simplexMap σ x)
    (hv_cont : Continuous v) (hv_unit : ∀ x, euclideanNormSq (v x) = 1)
    (hv_mk : ∀ x (hne : v x ≠ 0), Projectivization.mk ℂ (v x) hne = simplexMap σ x) :
    hopfCofaceSum σ hu_cont hu_unit hu_mk = hopfCofaceSum σ hv_cont hv_unit hv_mk := by
  let ψ : StdSimplex ℝ (Fin 3) → ℂ := fun x ↦ hermInner (v x) (u x)
  have hψ_cont : Continuous ψ := continuous_hermInner hv_cont hu_cont
  have hψ_unit : ∀ x, ‖ψ x‖ = 1 := fun x ↦
    (unit_ratio_smul (hu_unit x) (hv_unit x) (unit_ne_zero (hu_unit x)) (unit_ne_zero (hv_unit x))
      ((hu_mk x _).trans (hv_mk x _).symm)).2
  have hfac : ∀ (i : Fin 3) (x : StdSimplex ℝ (Fin 2)),
      hopfFaceRatio σ u i x =
        ψ (StdSimplex.map (SimplexCategory.δ i) x) * hopfFaceRatio σ v i x := fun i x ↦
    unit_ratio_trans (hu_unit _) (hv_unit _) (hopfEdgeLift_unit N _ x)
      (unit_ne_zero (hu_unit _)) (unit_ne_zero (hv_unit _)) (hopfEdgeLift_ne_zero N _ x)
      ((hu_mk _ _).trans (hv_mk _ _).symm)
      ((hv_mk _ _).trans
        (hopfEdgeLift_mk N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ) x).symm)
  have hwind : ∀ i : Fin 3,
      edgeWinding (hopfFaceRatio σ u i) (continuous_hopfFaceRatio σ hu_cont i)
          (norm_hopfFaceRatio σ hu_unit hu_mk i) =
        edgeWinding (fun x ↦ ψ (StdSimplex.map (SimplexCategory.δ i) x))
          (hψ_cont.comp (StdSimplex.continuous_map ℝ _)) (fun x ↦ hψ_unit _) +
        edgeWinding (hopfFaceRatio σ v i) (continuous_hopfFaceRatio σ hv_cont i)
          (norm_hopfFaceRatio σ hv_unit hv_mk i) := by
    intro i
    rw [← edgeWinding_mul]
    exact edgeWinding_congr _ _ _ _ (hfac i)
  have hbd := edgeWinding_boundary_of_simplex_map hψ_cont hψ_unit
  dsimp only [hopfCofaceSum]
  rw [hwind 0, hwind 1, hwind 2]
  linarith

/-- **The Canonical Integer-Valued Hopf–Chern 2-Cochain** `c₁(𝒪(1)) ∈ C²(ℂℙ^N, ℤ)`. -/
def hopfChernCocycleInt (N : ℕ) (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌) : ℤ :=
  let h := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap σ) (continuous_simplexMap σ))
  Classical.choose (hopfCofaceSum_isInt σ h.1 h.2.1 h.2.2)

/-- **The Canonical Rational Hopf–Chern 2-Cochain** `c₁(𝒪(1)) ∈ C²(ℂℙ^N, ℚ)`. -/
def hopfChernCocycle (N : ℕ) : SingularCochain (CPNTop.{u} N) 2 :=
  fun σ ↦ (hopfChernCocycleInt.{u} N σ : ℚ)

/-- Exact evaluation formula for `hopfChernCocycle N` via ANY continuous unit lift `u` of `σ`. -/
theorem hopfChernCocycle_eq_of_lift {N : ℕ} (σ : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌)
    {u : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ}
    (hu_cont : Continuous u) (hu_unit : ∀ x, euclideanNormSq (u x) = 1)
    (hu_mk : ∀ x (hne : u x ≠ 0), Projectivization.mk ℂ (u x) hne = simplexMap σ x) :
    (hopfChernCocycle.{u} N σ : ℝ) = hopfCofaceSum σ hu_cont hu_unit hu_mk := by
  dsimp only [hopfChernCocycle, hopfChernCocycleInt]
  rw [Rat.cast_intCast]
  have h := Classical.choose_spec
    (hopf_exists_continuous_lift (simplexMap σ) (continuous_simplexMap σ))
  have hk := Classical.choose_spec (hopfCofaceSum_isInt σ h.1 h.2.1 h.2.2)
  exact hk.symm.trans (hopfCofaceSum_eq σ h.1 h.2.1 h.2.2 hu_cont hu_unit hu_mk)

/-- **Exact Closedness (`d c₁ = 0`)**: `hopfChernCocycle N` is a genuine rational singular
2-cocycle on `ℂℙ^N`! -/
theorem singularCoboundary_hopfChernCocycle (N : ℕ) :
    singularCoboundary (CPNTop.{u} N) 2 (hopfChernCocycle.{u} N) = 0 := by
  ext τ
  apply Rat.cast_injective (α := ℝ)
  rw [Pi.zero_apply, Rat.cast_zero]
  dsimp [singularCoboundary]
  rw [Fin.sum_univ_four]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hval3, pow_zero, pow_one,
    one_mul, neg_one_mul, neg_one_sq]
  have hneg3 : (-1 : ℚ) ^ 3 = -1 := by norm_num
  rw [hneg3, neg_one_mul]
  push_cast
  -- Lift the 3-simplex `τ` to a global continuous unit lift `W : Δ³ → S^{2N+1}`
  obtain ⟨W, hW_cont, hW_unit, hW_mk⟩ :=
    hopf_exists_continuous_lift (simplexMap τ) (continuous_simplexMap τ)
  have hface_eval : ∀ j : Fin 4,
      (hopfChernCocycle.{u} N ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j τ) : ℝ) =
        hopfCofaceSum ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j τ)
          (u := fun x ↦ W (StdSimplex.map (SimplexCategory.δ j) x))
          (hW_cont.comp (StdSimplex.continuous_map ℝ (SimplexCategory.δ j)))
          (fun x ↦ hW_unit _)
          (fun x hne ↦ hW_mk _ hne) :=
    fun j ↦ hopfChernCocycle_eq_of_lift _ _ _ _
  rw [hface_eval 0, hface_eval 1, hface_eval 2, hface_eval 3]
  dsimp only [hopfCofaceSum]
  -- Simplicial identities `δ_i ≫ δ_j = δ_{j-1} ≫ δ_i` for `i < j` pair up all 12 edge terms!
  have hpair : ∀ (j₁ j₂ : Fin 4) (i₁ i₂ : Fin 3),
      SimplexCategory.δ i₁ ≫ SimplexCategory.δ j₁ =
        SimplexCategory.δ i₂ ≫ SimplexCategory.δ j₂ →
      edgeWinding
        (hopfFaceRatio ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₁ τ)
          (fun x ↦ W (StdSimplex.map (SimplexCategory.δ j₁) x)) i₁)
        (continuous_hopfFaceRatio _ (hW_cont.comp (StdSimplex.continuous_map ℝ _)) i₁)
        (norm_hopfFaceRatio _ (fun _ ↦ hW_unit _) (fun _ hne ↦ hW_mk _ hne) i₁) =
      edgeWinding
        (hopfFaceRatio ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₂ τ)
          (fun x ↦ W (StdSimplex.map (SimplexCategory.δ j₂) x)) i₂)
        (continuous_hopfFaceRatio _ (hW_cont.comp (StdSimplex.continuous_map ℝ _)) i₂)
        (norm_hopfFaceRatio _ (fun _ ↦ hW_unit _) (fun _ hne ↦ hW_mk _ hne) i₂) := by
    intro j₁ j₂ i₁ i₂ hcomp
    refine edgeWinding_congr _ _ _ _ fun x ↦ ?_
    dsimp [hopfFaceRatio]
    have hδ : (TopCat.toSSet.obj (CPNTop.{u} N)).δ i₁
        ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₁ τ) =
      (TopCat.toSSet.obj (CPNTop.{u} N)).δ i₂
        ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₂ τ) := by
      have h1 : (TopCat.toSSet.obj (CPNTop.{u} N)).δ i₁
          ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₁ τ) =
        (TopCat.toSSet.obj (CPNTop.{u} N)).map
          (SimplexCategory.δ i₁ ≫ SimplexCategory.δ j₁).op τ := by
        simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
      have h2 : (TopCat.toSSet.obj (CPNTop.{u} N)).δ i₂
          ((TopCat.toSSet.obj (CPNTop.{u} N)).δ j₂ τ) =
        (TopCat.toSSet.obj (CPNTop.{u} N)).map
          (SimplexCategory.δ i₂ ≫ SimplexCategory.δ j₂).op τ := by
        simp [SimplicialObject.δ, CategoryTheory.Functor.map_comp]
      rw [h1, h2, hcomp]
    have hmap :
        StdSimplex.map (SimplexCategory.δ j₁) (StdSimplex.map (SimplexCategory.δ i₁) x) =
          StdSimplex.map (SimplexCategory.δ j₂) (StdSimplex.map (SimplexCategory.δ i₂) x) := by
      rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
      have hfun : (fun k : Fin 2 ↦ (SimplexCategory.δ j₁) ((SimplexCategory.δ i₁) k)) =
          fun k : Fin 2 ↦ (SimplexCategory.δ j₂) ((SimplexCategory.δ i₂) k) := by
        funext k
        exact congrArg (fun m : ⦋1⦌ ⟶ ⦋3⦌ ↦ m.toOrderHom k) hcomp
      change StdSimplex.map (fun k : Fin 2 ↦ (SimplexCategory.δ j₁) ((SimplexCategory.δ i₁) k)) x =
        StdSimplex.map (fun k : Fin 2 ↦ (SimplexCategory.δ j₂) ((SimplexCategory.δ i₂) k)) x
      rw [hfun]
    rw [hδ, hmap]
  have hp01 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have hp02 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have hp03 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have hp12 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have hp13 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have hp23 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) =
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
    ext k; fin_cases k <;> decide
  have e01 := hpair 0 1 0 0 hp01
  have e02 := hpair 0 2 1 0 hp02
  have e03 := hpair 0 3 2 0 hp03
  have e12 := hpair 1 2 1 1 hp12
  have e13 := hpair 1 3 2 1 hp13
  have e23 := hpair 2 3 2 2 hp23
  linarith

lemma hopfChernCocycle_mem_cocycles (N : ℕ) :
    hopfChernCocycle.{u} N ∈ singularCocycles (CPNTop.{u} N) 2 := by
  rw [singularCocycles, LinearMap.mem_ker]
  exact singularCoboundary_hopfChernCocycle.{u} N

/-- **Canonical Rational Hyperplane Class on `CPNTop N`**:
`c₁(𝒪(1)) ∈ H²_sing(CPNTop N, ℚ) = RationalSingularCohomology (CPNTop N) 2`. -/
def cpnHyperplaneClass (N : ℕ) : RationalSingularCohomology (CPNTop.{u} N) 2 :=
  cocycleToRationalCohomology (CPNTop.{u} N) 2
    ⟨hopfChernCocycle.{u} N, hopfChernCocycle_mem_cocycles.{u} N⟩

/-- **Canonical Rational Hyperplane Class `c₁(𝒪_{ℙ^N}(1)) ∈ H²_sing(ℙ^N_ℂ(ℂ), ℚ)`**:
transported canonically from `CPNTop N` along `projSpaceToCPNTopIso N`! -/
def projHyperplaneClass (N : ℕ) :
    RationalSingularCohomology (complexPointsTop (projSpaceToSpecC.{u} N)) 2 :=
  singularCohomologyPullback (projSpaceToCPNTopIso.{u} N).hom 2 (cpnHyperplaneClass.{u} N)

-- === SECTION 5: Explicit 2-Simplex ℂℙ¹ 2-Cycle and c₁(𝒪(1)) ≠ 0 (∀ N ≥ 1) ===

/-- Helper: given any two singular 2-simplices `σ₁, σ₂` on `T` with identical faces
`δ_i σ₁ = δ_i σ₂` (`i = 0, 1, 2`), produces a homology class `[σ₁ - σ₂] ∈ H₂(T, ℚ)` on which
every 2-cocycle `α` evaluates to `α(σ₁) - α(σ₂)`! -/
theorem exists_two_cycle_eval_diff {T : TopCat.{u}}
    (σ₁ σ₂ : (TopCat.toSSet.obj T) _⦋2⦌)
    (hfaces : ∀ i : Fin 3, (TopCat.toSSet.obj T).δ i σ₁ = (TopCat.toSSet.obj T).δ i σ₂) :
    ∃ z : singularHomologyObj.{u} T 2,
      ∀ α : singularCocycles T 2, cocycleToRationalCohomology T 2 α z = α.val σ₁ - α.val σ₂ := by
  let SC := (singularChainComplexObj T).sc 2
  let c₁ : (singularChainComplexObj T).X 2 :=
    ((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ₁).hom (ULift.up 1)
  let c₂ : (singularChainComplexObj T).X 2 :=
    ((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ₂).hom (ULift.up 1)
  let c : (singularChainComplexObj T).X 2 := c₁ - c₂
  have hd_eq :
      (TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ₁ ≫
          (singularChainComplexObj T).d 2 1 =
        (TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ₂ ≫
          (singularChainComplexObj T).d 2 1 := by
    rw [SSet.ιChainComplex_d, SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfaces i]
  have hdc : ((singularChainComplexObj T).d 2 1).hom c = 0 := by
    dsimp only [c, c₁, c₂]
    rw [map_sub]
    have h1 := congrArg (fun m ↦ m (ULift.up 1)) hd_eq
    exact sub_eq_zero.mpr h1
  have hnext : (ComplexShape.down ℕ).next 2 = 1 :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
  have hg_eq : SC.g =
      (singularChainComplexObj T).d 2 1 ≫ ((singularChainComplexObj T).XIsoOfEq hnext).inv := by
    dsimp [SC]
    simp [HomologicalComplex.XIsoOfEq]
  have hker : c ∈ LinearMap.ker SC.g.hom := by
    rw [LinearMap.mem_ker, hg_eq]
    change (((singularChainComplexObj T).XIsoOfEq hnext).inv.hom
      (((singularChainComplexObj T).d 2 1).hom c)) = 0
    rw [hdc, map_zero]
  let zH : singularHomologyObj.{u} T 2 :=
    (singularHomologyConcreteIso T 2).inv.hom (Submodule.Quotient.mk ⟨c, hker⟩)
  refine ⟨zH, fun α ↦ ?_⟩
  dsimp only [cocycleToRationalCohomology, zH, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hcancel :
      (singularHomologyConcreteIso T 2).hom.hom
        ((singularHomologyConcreteIso T 2).inv.hom
          (Submodule.Quotient.mk (p := LinearMap.range SC.moduleCatToCycles) ⟨c, hker⟩)) =
        Submodule.Quotient.mk ⟨c, hker⟩ := by
    simp
  rw [hcancel, Submodule.liftQ_apply]
  change cochainEquivChainDual T 2 α.val (c₁ - c₂) = α.val σ₁ - α.val σ₂
  rw [map_sub]
  have heval : ∀ σ : (TopCat.toSSet.obj T) _⦋2⦌,
      cochainEquivChainDual T 2 α.val
        (((TopCat.toSSet.obj T).ιChainComplex (R := RatCoeffObj.{u}) σ).hom (ULift.up 1)) =
        α.val σ := by
    intro σ
    exact congrFun ((cochainEquivChainDual T 2).left_inv α.val) σ
  rw [heval σ₁, heval σ₂]

/-- Primitive cube root of unity `ω = exp(2πi / 3) = -1/2 + (√3/2)i`. -/
private def cubeRootUnity : ℂ :=
  Complex.exp ((2 * π / 3 : ℝ) * Complex.I)

private lemma cubeRootUnity_re : cubeRootUnity.re = -(1 / 2 : ℝ) := by
  dsimp [cubeRootUnity]
  rw [Complex.exp_ofReal_mul_I_re]
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cubeRootUnity_im : cubeRootUnity.im = Real.sqrt 3 / 2 := by
  dsimp [cubeRootUnity]
  rw [Complex.exp_ofReal_mul_I_im]
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * π / 3)

private lemma cubeRootUnity_sq : cubeRootUnity * cubeRootUnity = star cubeRootUnity := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, cubeRootUnity_re,
      cubeRootUnity_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_im, cubeRootUnity_re,
      cubeRootUnity_im]
    ring

private lemma cubeRootUnity_cube : cubeRootUnity * star cubeRootUnity = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_cubeRootUnity]
  norm_num

/-- Equilateral triangle affine map `p : Δ² → ℂ` mapping vertices `0, 1, 2` to `1, ω, ω²`. -/
private def triMap (x : StdSimplex ℝ (Fin 3)) : ℂ :=
  (x.weights 0 : ℂ) + (x.weights 1 : ℂ) * cubeRootUnity + (x.weights 2 : ℂ) * star cubeRootUnity

private lemma continuous_triMap : Continuous triMap := by
  unfold triMap
  have hw : ∀ k : Fin 3, Continuous (fun x : StdSimplex ℝ (Fin 3) ↦ (x.weights k : ℂ)) :=
    fun k ↦ Complex.continuous_ofReal.comp (StdSimplex.continuous_weights_apply (R := ℝ) k)
  exact ((hw 0).add ((hw 1).mul continuous_const)).add ((hw 2).mul continuous_const)

/-- Radial boundary normalization `q(x) = triMap(x) / max(‖triMap(x)‖, 1/2)` mapping `Δ² → D²`
continuously with `‖q(x)‖ = 1` on every edge of `∂Δ²` and winding `+1`! -/
private def diskMap (x : StdSimplex ℝ (Fin 3)) : ℂ :=
  triMap x / Complex.ofReal (max ‖triMap x‖ (1 / 2 : ℝ))

private lemma max_norm_triMap_pos (x : StdSimplex ℝ (Fin 3)) :
    0 < max ‖triMap x‖ (1 / 2 : ℝ) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

private lemma continuous_diskMap : Continuous diskMap := by
  unfold diskMap
  refine continuous_triMap.div ?_ fun x ↦
    Complex.ofReal_ne_zero.mpr (max_norm_triMap_pos x).ne'
  exact Complex.continuous_ofReal.comp
    ((continuous_norm.comp continuous_triMap).max continuous_const)

private lemma weights_map_δ_apply (i : Fin 3) (x : StdSimplex ℝ (Fin 2)) (v : Fin 2) :
    (StdSimplex.map (SimplexCategory.δ i) x).weights ((SimplexCategory.δ i) v) = x.weights v := by
  have hinj : Function.Injective (fun k : Fin 2 ↦ (SimplexCategory.δ i) k) :=
    fun _ _ hab ↦ Fin.succAbove_right_injective hab
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective hinj x.weights v

private lemma weights_map_δ_missing (i : Fin 3) (x : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ i) x).weights i = 0 := by
  rw [StdSimplex.weights_map]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨k, hk⟩
  exact Fin.succAbove_ne i k hk

private lemma triMap_δ2 (x : StdSimplex ℝ (Fin 2)) :
    triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) =
      (x.weights 0 : ℂ) + (x.weights 1 : ℂ) * cubeRootUnity := by
  have hw0 : (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x).weights 0 = x.weights 0 :=
    weights_map_δ_apply 2 x 0
  have hw1 : (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x).weights 1 = x.weights 1 :=
    weights_map_δ_apply 2 x 1
  have hw2 : (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x).weights 2 = 0 :=
    weights_map_δ_missing 2 x
  dsimp [triMap]
  rw [hw0, hw1, hw2]
  simp

private lemma triMap_δ0 (x : StdSimplex ℝ (Fin 2)) :
    triMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x) =
      cubeRootUnity * triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) := by
  have hw0 : (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x).weights 0 = 0 :=
    weights_map_δ_missing 0 x
  have hw1 : (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x).weights 1 = x.weights 0 :=
    weights_map_δ_apply 0 x 0
  have hw2 : (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x).weights 2 = x.weights 1 :=
    weights_map_δ_apply 0 x 1
  rw [triMap_δ2]
  dsimp [triMap]
  rw [hw0, hw1, hw2, Complex.ofReal_zero, zero_add, mul_add, ← mul_assoc,
    mul_comm cubeRootUnity (x.weights 1 : ℂ), mul_assoc, cubeRootUnity_sq, Complex.star_def]
  ring

private lemma triMap_δ1 (x : StdSimplex ℝ (Fin 2)) :
    triMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x) =
      star (triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)) := by
  have hw0 : (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x).weights 0 = x.weights 0 :=
    weights_map_δ_apply 1 x 0
  have hw1 : (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x).weights 1 = 0 :=
    weights_map_δ_missing 1 x
  have hw2 : (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x).weights 2 = x.weights 1 :=
    weights_map_δ_apply 1 x 1
  rw [triMap_δ2]
  dsimp [triMap]
  rw [hw0, hw1, hw2, Complex.ofReal_zero, zero_mul, add_zero, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

private lemma half_le_norm_triMap_δ2 (x : StdSimplex ℝ (Fin 2)) :
    (1 / 2 : ℝ) ≤ ‖triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)‖ := by
  rw [triMap_δ2]
  have htot : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
  have hw1 : x.weights 1 = 1 - x.weights 0 := by linarith
  have hsq : (1 / 4 : ℝ) ≤
      Complex.normSq ((x.weights 0 : ℂ) + (x.weights 1 : ℂ) * cubeRootUnity) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, cubeRootUnity_re, Complex.add_im, Complex.mul_im, cubeRootUnity_im, zero_add]
    rw [hw1]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (x.weights 0 - 1 / 2 : ℝ)]
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg ((x.weights 0 : ℂ) + (x.weights 1 : ℂ) * cubeRootUnity)]

private lemma norm_diskMap_δ (i : Fin 3) (x : StdSimplex ℝ (Fin 2)) :
    ‖diskMap (StdSimplex.map (SimplexCategory.δ i) x)‖ = 1 := by
  have hge : (1 / 2 : ℝ) ≤ ‖triMap (StdSimplex.map (SimplexCategory.δ i) x)‖ := by
    fin_cases i
    · change (1 / 2 : ℝ) ≤ ‖triMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x)‖
      rw [triMap_δ0, norm_mul, norm_cubeRootUnity, one_mul]
      exact half_le_norm_triMap_δ2 x
    · change (1 / 2 : ℝ) ≤ ‖triMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x)‖
      rw [triMap_δ1, Complex.star_def, Complex.norm_conj]
      exact half_le_norm_triMap_δ2 x
    · exact half_le_norm_triMap_δ2 x
  have hpos : 0 < ‖triMap (StdSimplex.map (SimplexCategory.δ i) x)‖ :=
    lt_of_lt_of_le (by norm_num) hge
  dsimp [diskMap]
  rw [max_eq_left hge, norm_div, Complex.norm_of_nonneg hpos.le, div_self hpos.ne']

private lemma diskMap_δ0 (x : StdSimplex ℝ (Fin 2)) :
    diskMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x) =
      cubeRootUnity * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) := by
  dsimp [diskMap]
  rw [triMap_δ0, norm_mul, norm_cubeRootUnity, one_mul, mul_div_assoc]

private lemma diskMap_δ1 (x : StdSimplex ℝ (Fin 2)) :
    diskMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x) =
      (diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x))⁻¹ := by
  have hstar : diskMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x) =
      star (diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)) := by
    dsimp [diskMap]
    rw [triMap_δ1, Complex.star_def, Complex.norm_conj, map_div₀, Complex.conj_ofReal]
  rw [hstar]
  have h1 : ‖diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)‖ = 1 :=
    norm_diskMap_δ 2 x
  have hmul : diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) *
      star (diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', h1]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Exact Winding Number of `diskMap` on Edge `δ₂` is `+1/3`**! -/
private lemma edgeWinding_diskMap_δ2 :
    edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _))
      (norm_diskMap_δ 2) = 1 / 3 := by
  let rot : ℂ := Complex.exp ((-(π / 3) : ℝ) * Complex.I)
  have hrot_re : rot.re = 1 / 2 := by
    dsimp [rot]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
  have hrot_unit : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(π / 3))
  have hrot_mul_ω : rot * cubeRootUnity = Complex.exp ((π / 3 : ℝ) * Complex.I) := by
    dsimp [rot, cubeRootUnity]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrot_re_pos : ∀ x : StdSimplex ℝ (Fin 2),
      0 < (rot * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)).re := by
    intro x
    have hpos : 0 < max ‖triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)‖ (1 / 2 : ℝ) :=
      max_norm_triMap_pos _
    have hmul : rot * triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) =
        (x.weights 0 : ℂ) * rot + (x.weights 1 : ℂ) * Complex.exp ((π / 3 : ℝ) * Complex.I) := by
      rw [triMap_δ2, mul_add, mul_comm rot (x.weights 0 : ℂ),
        ← mul_assoc, mul_comm rot (x.weights 1 : ℂ), mul_assoc, hrot_mul_ω]
    have hre_tri :
        (rot * triMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)).re = 1 / 2 := by
      rw [hmul, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero,
        sub_zero, hrot_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      linarith [x.total_fin_two]
    dsimp [diskMap]
    rw [← mul_div_assoc, Complex.div_ofReal_re, hre_tri]
    positivity
  let θ : StdSimplex ℝ (Fin 2) → ℝ := fun x ↦
    1 / 6 + (rot * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)).arg / (2 * π)
  have hrot_disk_cont : Continuous (fun x : StdSimplex ℝ (Fin 2) ↦
      rot * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)) :=
    continuous_const.mul (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _))
  have hθ_cont : Continuous θ := by
    have harg : Continuous (fun y : StdSimplex ℝ (Fin 2) ↦
        (rot * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) y)).arg) :=
      continuous_iff_continuousAt.mpr fun x ↦
        ContinuousAt.comp (g := Complex.arg)
          (f := fun y : StdSimplex ℝ (Fin 2) ↦
            rot * diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) y))
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hrot_re_pos x))))
          hrot_disk_cont.continuousAt
    exact continuous_const.add (harg.div_const (2 * π))
  have hθ_eq : ∀ x,
      circleExp (θ x) = diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x) := by
    intro x
    dsimp [θ]
    rw [circleExp_add, circleExp_arg_div_two_pi (by
      rw [norm_mul, hrot_unit, norm_diskMap_δ, mul_one])]
    have hrot_inv : circleExp (1 / 6) * rot = 1 := by
      dsimp [circleExp, rot]
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast
      ring
    rw [← mul_assoc, hrot_inv, one_mul]
  rw [edgeWinding_eq_of_lift _ _ hθ_cont hθ_eq]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hdisk0 : diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (.single 0)) = 1 := by
    dsimp [diskMap]
    rw [triMap_δ2]
    have hw0 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0 = 1 := by simp
    have hw1 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 := by
      simp [StdSimplex.weights_single]
    rw [hw0, hw1, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, norm_one,
      max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), Complex.ofReal_one, div_one]
  have hdisk1 : diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (.single 1)) =
      cubeRootUnity := by
    dsimp [diskMap]
    rw [triMap_δ2]
    have hw0 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0 = 0 := by
      simp [StdSimplex.weights_single]
    have hw1 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1 := by simp
    rw [hw0, hw1, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, norm_cubeRootUnity,
      max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), Complex.ofReal_one, div_one]
  have harg0 : (rot * 1).arg = -(π / 3) := by
    rw [mul_one]
    dsimp [rot]
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    simp only [Set.mem_Ioc]
    constructor <;> linarith
  have harg1 : (rot * cubeRootUnity).arg = π / 3 := by
    rw [hrot_mul_ω, Complex.arg_exp_mul_I, toIocMod_eq_self]
    simp only [Set.mem_Ioc]
    constructor <;> linarith
  dsimp only [θ]
  rw [hdisk0, hdisk1, harg0, harg1]
  have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hpi.ne'
  field_simp [h2pi]
  ring

/-- **Exact Boundary Winding of `diskMap` on `∂Δ²` is `+1`**! -/
private lemma edgeWinding_diskMap_boundary :
    edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 0) -
    edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 1) +
    edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 2) = 1 := by
  let f2 : StdSimplex ℝ (Fin 2) → ℂ :=
    fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) x)
  have hf2c : Continuous f2 := continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)
  have hf2u : ∀ x, ‖f2 x‖ = 1 := norm_diskMap_δ 2
  have h0 :
      edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x))
        (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 0) = 1 / 3 := by
    have hmc : Continuous (fun x ↦ cubeRootUnity * f2 x) := continuous_const.mul hf2c
    have hmu : ∀ x, ‖cubeRootUnity * f2 x‖ = 1 := fun x ↦ by
      rw [norm_mul, norm_cubeRootUnity, hf2u x, mul_one]
    have heq := edgeWinding_congr
      (φ₁ := fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 0)
      hmc hmu diskMap_δ0
    rw [heq, edgeWinding_mul continuous_const (fun _ ↦ norm_cubeRootUnity) hf2c hf2u,
      edgeWinding_const norm_cubeRootUnity, zero_add]
    exact edgeWinding_diskMap_δ2
  have h1 :
      edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x))
        (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _))
        (norm_diskMap_δ 1) = -(1 / 3) := by
    have hic : Continuous (fun x ↦ (f2 x)⁻¹) :=
      hf2c.inv₀ fun x h0 ↦ by
        have h := hf2u x; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hiu : ∀ x, ‖(f2 x)⁻¹‖ = 1 := fun x ↦ by rw [norm_inv, hf2u x, inv_one]
    have heq := edgeWinding_congr
      (φ₁ := fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) x))
      (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ 1)
      hic hiu diskMap_δ1
    rw [heq, edgeWinding_inv hf2c hf2u]
    exact congrArg Neg.neg edgeWinding_diskMap_δ2
  rw [h0, h1, edgeWinding_diskMap_δ2]
  ring

/-- **Non-Triviality of the Canonical Hyperplane Class (`cpnHyperplaneClass N ≠ 0`, `∀ N ≥ 1`)**:
Evaluates `hopfChernCocycle N` on the explicit 2-simplex `ℂℙ¹` 2-cycle `σ₊ - σ₋` inside `ℂℙ^N`
to obtain the exact Chern degree `⟨c₁(𝒪(1)), [ℂℙ¹]⟩ = 1 ≠ 0`! -/
theorem cpnHyperplaneClass_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    cpnHyperplaneClass.{u} N ≠ 0 := by
  let i0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let vPlus : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ :=
    fun x ↦ Pi.single i0 (1 : ℂ) + Pi.single i1 (diskMap x)
  let vMinus : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ :=
    fun x ↦ Pi.single i0 (star (diskMap x)) + Pi.single i1 (1 : ℂ)
  have hvPlus_ne : ∀ x, vPlus x ≠ 0 := fun x h0 ↦ by
    have := congrFun h0 i0
    simp [vPlus, Pi.single_eq_same, Pi.single_eq_of_ne h01] at this
  have hvMinus_ne : ∀ x, vMinus x ≠ 0 := fun x h0 ↦ by
    have := congrFun h0 i1
    simp [vMinus, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm] at this
  have hvPlus_cont : Continuous vPlus := by
    rw [continuous_pi_iff]
    intro k
    dsimp [vPlus]
    by_cases hk1 : k = i1
    · subst hk1
      simp only [Pi.single_eq_same]
      exact continuous_const.add continuous_diskMap
    · simp only [Pi.single_eq_of_ne hk1, add_zero]
      exact continuous_const
  have hvMinus_cont : Continuous vMinus := by
    rw [continuous_pi_iff]
    intro k
    dsimp [vMinus]
    by_cases hk0 : k = i0
    · subst hk0
      simp only [Pi.single_eq_same]
      exact (Complex.continuous_conj.comp continuous_diskMap).add continuous_const
    · simp only [Pi.single_eq_of_ne hk0, zero_add]
      exact continuous_const
  let uPlus : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ := fun x ↦ normalizeVec (vPlus x)
  let uMinus : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ := fun x ↦ normalizeVec (vMinus x)
  have huPlus_cont : Continuous uPlus := continuous_normalizeVec hvPlus_cont hvPlus_ne
  have huMinus_cont : Continuous uMinus := continuous_normalizeVec hvMinus_cont hvMinus_ne
  have huPlus_unit : ∀ x, euclideanNormSq (uPlus x) = 1 :=
    fun x ↦ euclideanNormSq_normalizeVec (hvPlus_ne x)
  have huMinus_unit : ∀ x, euclideanNormSq (uMinus x) = 1 :=
    fun x ↦ euclideanNormSq_normalizeVec (hvMinus_ne x)
  let σPlus : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (CPNTop.{u} N) (op ⦋2⦌)).symm
      ⟨fun x ↦ ULift.up (Projectivization.mk ℂ (uPlus x) (unit_ne_zero (huPlus_unit x))),
        continuous_uliftUp.comp (Projectivization.continuous_mk huPlus_cont _)⟩
  let σMinus : (TopCat.toSSet.obj (CPNTop.{u} N)) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (CPNTop.{u} N) (op ⦋2⦌)).symm
      ⟨fun x ↦ ULift.up (Projectivization.mk ℂ (uMinus x) (unit_ne_zero (huMinus_unit x))),
        continuous_uliftUp.comp (Projectivization.continuous_mk huMinus_cont _)⟩
  have hσPlus_map : ∀ x, simplexMap σPlus x =
      Projectivization.mk ℂ (uPlus x) (unit_ne_zero (huPlus_unit x)) := fun x ↦ by
    dsimp [simplexMap, σPlus]
    rw [Equiv.apply_symm_apply]
    rfl
  have hσMinus_map : ∀ x, simplexMap σMinus x =
      Projectivization.mk ℂ (uMinus x) (unit_ne_zero (huMinus_unit x)) := fun x ↦ by
    dsimp [simplexMap, σMinus]
    rw [Equiv.apply_symm_apply]
    rfl
  -- On every boundary face `δ_i`, `uPlus(δ_i x) = diskMap(δ_i x) • uMinus(δ_i x)`!
  have hbd_rel : ∀ (i : Fin 3) (x : StdSimplex ℝ (Fin 2)),
      uPlus (StdSimplex.map (SimplexCategory.δ i) x) =
        diskMap (StdSimplex.map (SimplexCategory.δ i) x) •
          uMinus (StdSimplex.map (SimplexCategory.δ i) x) := by
    intro i x
    let p := StdSimplex.map (SimplexCategory.δ i) x
    have hnorm : ‖diskMap p‖ = 1 := norm_diskMap_δ i x
    have hq_mul_star : diskMap p * star (diskMap p) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hnorm]
      norm_num
    have hv_rel : vPlus p = diskMap p • vMinus p := by
      ext k
      dsimp [vPlus, vMinus]
      by_cases hk0 : k = i0
      · subst hk0
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero]
        exact hq_mul_star.symm
      · by_cases hk1 : k = i1
        · subst hk1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm]
        · simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
    have hns_eq : euclideanNormSq (vPlus p) = euclideanNormSq (vMinus p) := by
      rw [hv_rel, euclideanNormSq_smul, Complex.normSq_eq_norm_sq, hnorm, one_pow, one_mul]
    change ((Real.sqrt (euclideanNormSq (vPlus p)) : ℂ)⁻¹) • vPlus p =
      diskMap p • (((Real.sqrt (euclideanNormSq (vMinus p)) : ℂ)⁻¹) • vMinus p)
    rw [hns_eq, hv_rel, smul_comm]
  -- Hence `δ_i σPlus = δ_i σMinus` for all `i : Fin 3`!
  have hfaces : ∀ i : Fin 3,
      (TopCat.toSSet.obj (CPNTop.{u} N)).δ i σPlus =
        (TopCat.toSSet.obj (CPNTop.{u} N)).δ i σMinus := by
    intro i
    apply (TopCat.toSSetObjEquiv (CPNTop.{u} N) (op ⦋1⦌)).injective
    ext x
    change simplexMap ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σPlus) x =
      simplexMap ((TopCat.toSSet.obj (CPNTop.{u} N)).δ i σMinus) x
    rw [simplexMap_δ, simplexMap_δ, hσPlus_map, hσMinus_map, Projectivization.mk_eq_mk_iff']
    exact ⟨diskMap (StdSimplex.map (SimplexCategory.δ i) x), (hbd_rel i x).symm⟩
  -- Build the 2-cycle `[σPlus - σMinus] ∈ H₂(CPNTop N, ℚ)` and evaluate `cpnHyperplaneClass N`!
  obtain ⟨z, hz⟩ := exists_two_cycle_eval_diff σPlus σMinus hfaces
  intro hzero
  have heval0 : cpnHyperplaneClass.{u} N z = 0 := by rw [hzero]; rfl
  have heval_diff : cpnHyperplaneClass.{u} N z =
      hopfChernCocycle.{u} N σPlus - hopfChernCocycle.{u} N σMinus :=
    hz ⟨hopfChernCocycle.{u} N, hopfChernCocycle_mem_cocycles.{u} N⟩
  have hdiff_R :
      ((hopfChernCocycle.{u} N σPlus - hopfChernCocycle.{u} N σMinus : ℚ) : ℝ) = 1 := by
    rw [Rat.cast_sub,
      hopfChernCocycle_eq_of_lift σPlus huPlus_cont huPlus_unit (fun x _ ↦ (hσPlus_map x).symm),
      hopfChernCocycle_eq_of_lift σMinus huMinus_cont huMinus_unit (fun x _ ↦ (hσMinus_map x).symm)]
    dsimp only [hopfCofaceSum]
    have hface_diff : ∀ i : Fin 3,
        edgeWinding (hopfFaceRatio σPlus uPlus i) (continuous_hopfFaceRatio σPlus huPlus_cont i)
            (norm_hopfFaceRatio σPlus huPlus_unit (fun x _ ↦ (hσPlus_map x).symm) i) -
          edgeWinding (hopfFaceRatio σMinus uMinus i)
            (continuous_hopfFaceRatio σMinus huMinus_cont i)
            (norm_hopfFaceRatio σMinus huMinus_unit (fun x _ ↦ (hσMinus_map x).symm) i) =
          edgeWinding (fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ i) x))
            (continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)) (norm_diskMap_δ i) := by
      intro i
      have hfac : ∀ x, hopfFaceRatio σPlus uPlus i x =
          diskMap (StdSimplex.map (SimplexCategory.δ i) x) * hopfFaceRatio σMinus uMinus i x := by
        intro x
        dsimp [hopfFaceRatio]
        rw [hfaces i, hbd_rel i x, hermInner_smul_right]
      let g1 : StdSimplex ℝ (Fin 2) → ℂ :=
        fun x ↦ diskMap (StdSimplex.map (SimplexCategory.δ i) x)
      have hg1c : Continuous g1 := continuous_diskMap.comp (StdSimplex.continuous_map ℝ _)
      have hg1u : ∀ x, ‖g1 x‖ = 1 := norm_diskMap_δ i
      have hpc : Continuous (fun x ↦ g1 x * hopfFaceRatio σMinus uMinus i x) :=
        hg1c.mul (continuous_hopfFaceRatio σMinus huMinus_cont i)
      have hpu : ∀ x, ‖g1 x * hopfFaceRatio σMinus uMinus i x‖ = 1 := fun x ↦ by
        rw [norm_mul, hg1u x,
          norm_hopfFaceRatio σMinus huMinus_unit (fun x _ ↦ (hσMinus_map x).symm) i x, mul_one]
      have hsum := edgeWinding_congr
        (continuous_hopfFaceRatio σPlus huPlus_cont i)
        (norm_hopfFaceRatio σPlus huPlus_unit (fun x _ ↦ (hσPlus_map x).symm) i)
        hpc hpu hfac
      have hmul := edgeWinding_mul hg1c hg1u
        (continuous_hopfFaceRatio σMinus huMinus_cont i)
        (norm_hopfFaceRatio σMinus huMinus_unit (fun x _ ↦ (hσMinus_map x).symm) i)
      rw [hsum, hmul]
      ring
    linarith [hface_diff 0, hface_diff 1, hface_diff 2, edgeWinding_diskMap_boundary]
  have hdiff0 : hopfChernCocycle.{u} N σPlus - hopfChernCocycle.{u} N σMinus = 0 :=
    heval_diff.symm.trans heval0
  rw [hdiff0, Rat.cast_zero] at hdiff_R
  exact zero_ne_one hdiff_R

/-- **Sub-phase 3A-2 / 4B-2 Main Theorem (`projHyperplaneClass_ne_zero`)**:
For EVERY `N ≥ 1`, the canonical rational singular hyperplane class
`projHyperplaneClass.{u} N = c₁(𝒪_{ℙ^N}(1)) ∈ H²_sing(ℙ^N_ℂ(ℂ), ℚ)` is **provably non-zero**! -/
theorem projHyperplaneClass_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    projHyperplaneClass.{u} N ≠ 0 := by
  intro hzero
  apply cpnHyperplaneClass_ne_zero.{u} hN
  have hpull : singularCohomologyPullback (projSpaceToCPNTopIso.{u} N).inv 2
      (projHyperplaneClass.{u} N) = cpnHyperplaneClass.{u} N := by
    dsimp [projHyperplaneClass]
    rw [← LinearMap.comp_apply, ← singularCohomologyPullback_comp,
      (projSpaceToCPNTopIso.{u} N).inv_hom_id, singularCohomologyPullback_id, LinearMap.id_apply]
  rw [← hpull, hzero, map_zero]

/-- **Corollary**: For EVERY `N ≥ 1`, `H²_sing(ℙ^N_ℂ(ℂ), ℚ)` is non-trivial! -/
theorem nontrivial_projSpace_cohomology_two {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (RationalSingularCohomology (complexPointsTop (projSpaceToSpecC.{u} N)) 2) :=
  ⟨⟨projHyperplaneClass.{u} N, 0, projHyperplaneClass_ne_zero.{u} hN⟩⟩

-- === SECTION 6: Canonical Hyperplane Class Induced by Every Projective Embedding & Lefschetz Operator ===

end HodgeConjecture.Cohomology

namespace HodgeConjecture.Cycles

open HodgeConjecture.Cohomology CategoryTheory Limits AlgebraicGeometry

universe u

/-- The continuous `TopCat.{u}` morphism `X(ℂ) ⟶ ℙ^N_ℂ(ℂ)` induced by a projective closed immersion
`e : ProjectiveEmbedding toSpecC` (under the canonical projective analytic topologies). -/
def ProjectiveEmbedding.analyticTopMap {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    complexPointsTop toSpecC ⟶ complexPointsTop (projSpaceToSpecC.{u} e.ambientDim) :=
  complexPointsTopMap e.hom e.comm (continuous_map_of_isProjective e.hom e.comm)

/-- **Canonical Pullback Hyperplane Class `e^*(c₁(𝒪(1))) ∈ H²_sing(X(ℂ), ℚ)`** of any projective
embedding `e : ProjectiveEmbedding toSpecC`! -/
def ProjectiveEmbedding.hyperplaneClass {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    RationalSingularCohomology (complexPointsTop toSpecC) 2 :=
  singularCohomologyPullback e.analyticTopMap 2 (projHyperplaneClass.{u} e.ambientDim)

/-- **Canonical Step-by-Step Lefschetz Operator** `L_e(α) := α ⌣ e^*(c₁(𝒪(1)))` on
`RationalSingularCohomology (complexPointsTop toSpecC)` for ANY projective embedding `e`! -/
def ProjectiveEmbedding.canonicalLefschetzStep {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (p : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * (p + 1)) :=
  canonicalLefschetzOp (complexPointsTop toSpecC) e.hyperplaneClass p

/-- **Iterated Canonical Lefschetz Operator `L_e^k`**: applies `e.canonicalLefschetzStep` `k`
times starting from degree `2 * p` to degree `2 * (p + k)`! -/
def ProjectiveEmbedding.canonicalLefschetzPow {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (p k : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * (p + k)) :=
  match k with
  | 0 => LinearMap.id
  | k + 1 => (e.canonicalLefschetzStep (p + k)).comp (e.canonicalLefschetzPow p k)

lemma ProjectiveEmbedding.canonicalLefschetzPow_zero {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (p : ℕ) :
    e.canonicalLefschetzPow p 0 = LinearMap.id :=
  rfl

/-- Degree-equality cast for `RationalSingularCohomology` (equals `LinearMap.id` at `rfl`). -/
def cohomCast {T : TopCat.{u}} {m n : ℕ} (h : m = n) :
    RationalSingularCohomology T m →ₗ[ℚ] RationalSingularCohomology T n := by
  subst h
  exact LinearMap.id

/-- Recursive definition of `L_e^{d - p}` stepping from `p` to `p + 1`
(making `lefschetzToTopCanonical_dim` and `lefschetzToTopCanonical_step` immediate!). -/
def ProjectiveEmbedding.iterLefschetzToTop {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d k p : ℕ)
    (hk : d - p = k) (hp : p ≤ d) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * d) :=
  match k, hk with
  | 0, _ => cohomCast (by omega)
  | k + 1, _ =>
    (e.iterLefschetzToTop d k (p + 1) (by omega) (by omega)).comp (e.canonicalLefschetzStep p)

/-- **Canonical Top Lefschetz Operator `L_e^{d - p}`**:
equals `LinearMap.id` at `p = d`, factors as `L_e^{d - (p + 1)} ∘ L_e` for every `p + 1 ≤ d`,
and is `0` for `p > d`! -/
def ProjectiveEmbedding.lefschetzToTopCanonical {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (d p : ℕ) :
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (complexPointsTop toSpecC) (2 * d) :=
  if h : p ≤ d then e.iterLefschetzToTop d (d - p) p rfl h else 0

theorem ProjectiveEmbedding.lefschetzToTopCanonical_dim {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (d : ℕ) :
    e.lefschetzToTopCanonical d d = LinearMap.id := by
  unfold ProjectiveEmbedding.lefschetzToTopCanonical
  simp only [le_rfl, ↓reduceDIte]
  have haux : ∀ (k : ℕ) (hk : d - d = k),
      e.iterLefschetzToTop d k d hk le_rfl = LinearMap.id := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  exact haux (d - d) rfl

theorem ProjectiveEmbedding.lefschetzToTopCanonical_step {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) (d p : ℕ) (hp : p + 1 ≤ d) :
    (e.lefschetzToTopCanonical d (p + 1)).comp (e.canonicalLefschetzStep p) =
      e.lefschetzToTopCanonical d p := by
  unfold ProjectiveEmbedding.lefschetzToTopCanonical
  have hp0 : p ≤ d := Nat.le_of_succ_le hp
  simp only [hp, hp0, ↓reduceDIte]
  have haux : ∀ (k : ℕ) (hk : d - p = k),
      (e.iterLefschetzToTop d (d - (p + 1)) (p + 1) rfl hp).comp
          (e.canonicalLefschetzStep p) =
        e.iterLefschetzToTop d k p hk hp0 := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨d - (p + 1), by omega⟩
    have hk' : d - (p + 1) = k' := by omega
    subst hk'
    rfl
  exact haux (d - p) rfl

end HodgeConjecture.Cycles
