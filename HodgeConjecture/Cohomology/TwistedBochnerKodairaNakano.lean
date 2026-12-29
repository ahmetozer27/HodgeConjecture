/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.IntegralCechDolbeaultLineBundle
public import HodgeConjecture.Cohomology.CompactEllipticHodge

/-!
# Phase 26B (Module 26B-2): Line-Bundle-Valued `C^∞` Forms, Bochner–Kodaira–Nakano,
# Elliptic `∂̄`-Solver and Fixed-`ε`-Weighted Hörmander Global Holomorphic Section Theorem

This module builds the analytic PDE engine for the unconditional zero-free-variable Lefschetz `(1, 1)` theorem:

1. **Weight Twisting (`HermHolLineBundle.addWeight`), Holomorphic Sections
   (`HolomorphicLineBundleSection`), and Line-Bundle-Valued `C^∞` Forms
   (`LineBundleCInfForm`)**:
   - The `ddbarForm` curvature form of a global smooth real function
     (`Θ(E.addWeight ψ) = Θ(E) + ddbar ψ`).
   - `⋆_E`, `L_E`, `Λ_E`, bidegree projection `π_{p,q}` and Hermitian
     `L²_E` inner product (`lbL2Inner`).
   - Extraction of `HolomorphicLineBundleSection L` from `K_M⁻¹`-valued `∂̄`-closed `(d, 0)`-forms.
2. **Twisted Dolbeault Operators (`∂̄_E`, `∂_E`, `∂*_E`, `∂̄*_E`) and
   Bochner–Kodaira–Nakano**:
   - Twisted Kähler identities in local trivializations (`[Λ, ∂̄_E] = -i ∂*_E`,
     `[Λ, ∂_E] = i ∂̄*_E`), curvature commutator `(∂_E ∂̄_E + ∂̄_E ∂_E) α = (-2 i) • (Θ(E) ∧ α)`,
     and strict positivity inequality on `(d, 1)`-forms via the **Bochner–Kodaira–Nakano** identity.
3. **Global Elliptic Regularity & `L²` Solver for the Line-Bundle-Valued `∂̄`-Laplacian**:
   - `LbDbarH1`, Riesz weak solution, chartwise localization to `ManifoldH1`, and smooth solution
     satisfying `∂̄_E u = f` via `interior_elliptic_regularity_infty`
     (`‖u‖²_{L²(E)} ≤ (1 / (2 c)) ‖f‖²_{L²(E)}`).
4. **Fixed Smooth `ε`-Weighted Hörmander Construction
   (`exists_nonzero_holomorphic_section_twist`)**:
   - Without singular weights or an `ε → 0` limit, existence of a nonzero global holomorphic section
     of `L ⊗ 𝒪_X(k)` for every `L : HermHolLineBundle d X(ℂ)` via a single explicit choice of `ε₀ > 0`!
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles Topology Set Filter Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Weight Twisting, Holomorphic Sections, Bundle Forms and L²_E ===

section LineBundleFormsAndL2

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

lemma holChartTransition_contDiffOn
    {e₁ e₂ : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin d → ℂ) M) (he₂ : e₂ ∈ atlas (Fin d → ℂ) M) :
    ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
  intro z hz
  have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
    ⟨by simpa using hz, ⟨z, rfl⟩⟩
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.preimage_id, Set.inter_univ] using hmem

open Classical in
/-- Global `(1, 1)`-form `ddbarForm ψ = d(localChernConn ψ) = (i/2) ∂∂̄ ψ` associated to a
globally smooth real-valued function `ψ : M → ℝ`. -/
def ddbarForm (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    CInfDifferentialForm d M 2 :=
  { inChart := fun e _ w ↦
      if w ∈ e.target then extDeriv (localChernConn (ψ ∘ e.symm)) w else 0
    zero_outside := fun _ _ _ hw ↦ by simp [hw]
    contDiffOn := fun e he ↦
      (contDiffOn_extDeriv_localChernConn e.open_target (hψ e he)).congr fun _ hw ↦ by
        simp [hw]
    pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
      have hw1 : w ∈ e₁.target := hw.1
      have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
      simp only [hw1, hw2, ↓reduceIte]
      have htr_hol : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source :=
        holChartTransition_contDiffOn he₁ he₂
      let τ := e₁.symm.trans e₂
      have hev_conn : localChernConn (ψ ∘ e₁.symm) =ᶠ[𝓝 w]
          fun y ↦ (localChernConn (ψ ∘ e₂.symm) (τ y)).compContinuousLinearMap
            (fderiv ℝ τ y) := by
        filter_upwards [τ.open_source.mem_nhds hw] with y hy
        have hev_ψ : (ψ ∘ e₁.symm) =ᶠ[𝓝 y] (ψ ∘ e₂.symm) ∘ τ := by
          filter_upwards [τ.open_source.mem_nhds hy] with q hq
          have hq2 : e₁.symm q ∈ e₂.source := hq.2
          change ψ (e₁.symm q) = ψ (e₂.symm (e₂ (e₁.symm q)))
          rw [e₂.left_inv hq2]
        have hconn_eq : localChernConn (ψ ∘ e₁.symm) y =
            localChernConn ((ψ ∘ e₂.symm) ∘ τ) y := by
          ext v; rw [localChernConn_apply, localChernConn_apply, hev_ψ.fderiv_eq]
        rw [hconn_eq]
        exact localChernConn_comp_holomorphic
          ((htr_hol.contDiffAt (τ.open_source.mem_nhds hy)).differentiableAt (by simp))
          (((hψ e₂ he₂).contDiffAt (e₂.open_target.mem_nhds
            (e₂.map_source hy.2))).differentiableAt (by simp))
      have hconn₂_diff : DifferentiableAt ℝ (localChernConn (ψ ∘ e₂.symm)) (τ w) :=
        ((contDiffOn_localChernConn e₂.open_target (hψ e₂ he₂)).contDiffAt
          (e₂.open_target.mem_nhds hw2)).differentiableAt (by simp)
      have hτ_cdR : ContDiffAt ℝ ∞ τ w :=
        ((htr_hol.contDiffAt (τ.open_source.mem_nhds hw)).restrict_scalars ℝ).of_le (by simp)
      rw [hev_conn.extDeriv_eq, extDeriv_pullback hconn₂_diff hτ_cdR (by simp)] }

lemma ddbarForm_inChart_of_mem (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    (ddbarForm ψ hψ).inChart e he w = extDeriv (localChernConn (ψ ∘ e.symm)) w := by
  classical
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

lemma ddbarForm_real (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    cinfConjForm d M 2 (ddbarForm ψ hψ) = ddbarForm ψ hψ := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfConjForm_inChart, ddbarForm_inChart_of_mem ψ hψ he hw]
    exact extDeriv_localChernConn_real e.open_target (hψ e he) hw
  · rw [cinfConjForm_inChart, (ddbarForm ψ hψ).zero_outside e he w hw]; ext v; simp

lemma ddbarForm_mem_bidegree_one_one (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    ddbarForm ψ hψ ∈ CInfBidegreeForms d M 2 1 := by
  rw [mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
  intro e he w z v
  by_cases hw : w ∈ e.target
  · rw [ddbarForm_inChart_of_mem ψ hψ he hw]
    exact altTwoForm_oneOne_z_smul _
      (extDeriv_localChernConn_oneOne e.open_target (hψ e he) hw) z v
  · rw [(ddbarForm ψ hψ).zero_outside e he w hw]; simp

/-- Metric-weight twist `E.addWeight ψ`: adds a globally smooth real function `ψ : M → ℝ` to
every local weight `E.weight i` while keeping the underlying holomorphic line bundle identical. -/
def HermHolLineBundle.addWeight (E : HermHolLineBundle d M) (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    HermHolLineBundle d M where
  numOpens := E.numOpens
  cover := E.cover
  covers := E.covers
  trans := E.trans
  trans_hol := E.trans_hol
  trans_ne_zero := E.trans_ne_zero
  trans_self := E.trans_self
  trans_cocycle := E.trans_cocycle
  weight i x := E.weight i x + ψ x
  weight_smooth i e he := (E.weight_smooth i e he).add ((hψ e he).mono fun _ hw ↦ hw.1)
  metric_compat i j {x} hi hj := by
    rw [neg_add, Real.exp_add, neg_add, Real.exp_add, mul_right_comm, E.metric_compat i j hi hj]

theorem HermHolLineBundle.curvatureForm_addWeight (E : HermHolLineBundle d M) (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    (E.addWeight ψ hψ).curvatureForm = E.curvatureForm + ddbarForm ψ hψ := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := E.covers (e.symm w)
    rw [(E.addWeight ψ hψ).curvatureForm_inChart_of_mem he i hw hi,
      CInfDifferentialForm.inChart_add, E.curvatureForm_inChart_of_mem he i hw hi,
      ddbarForm_inChart_of_mem ψ hψ he hw]
    exact extDeriv_localChernConn_add (e.isOpen_inter_preimage_symm (E.cover i).isOpen)
      (E.weight_smooth i e he) ((hψ e he).mono fun _ hy ↦ hy.1) ⟨hw, hi⟩
  · rw [(E.addWeight ψ hψ).curvatureForm.zero_outside e he w hw,
      CInfDifferentialForm.inChart_add, E.curvatureForm.zero_outside e he w hw,
      (ddbarForm ψ hψ).zero_outside e he w hw, add_zero]

/-- **Global Holomorphic Section `s ∈ H⁰(M, L)`** of a Hermitian holomorphic line bundle `L`,
given by local holomorphic trivializations `localVal i : M → ℂ` satisfying
`s_i = g_{ij} s_j`. -/
structure HolomorphicLineBundleSection (L : HermHolLineBundle d M) where
  localVal : Fin L.numOpens → M → ℂ
  hol : ∀ (i : Fin L.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)),
    e ∈ atlas (Fin d → ℂ) M →
    ContDiffOn ℂ ∞ (localVal i ∘ e.symm) (e.target ∩ e.symm ⁻¹' (L.cover i : Set M))
  compat : ∀ (i j : Fin L.numOpens) {x : M}, x ∈ L.cover i → x ∈ L.cover j →
    localVal i x = L.trans i j x * localVal j x

namespace HolomorphicLineBundleSection

/-- Nonvanishing predicate at a point `x : M` (independent of trivializing open `L.cover i`). -/
def nonvanishingAt {L : HermHolLineBundle d M}
    (s : HolomorphicLineBundleSection L) (x : M) : Prop :=
  ∃ i : Fin L.numOpens, x ∈ L.cover i ∧ s.localVal i x ≠ 0

lemma nonvanishingAt_iff {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L)
    {x : M} {i : Fin L.numOpens} (hi : x ∈ L.cover i) :
    s.nonvanishingAt x ↔ s.localVal i x ≠ 0 := by
  constructor
  · rintro ⟨j, hj, hne⟩ h0
    have hcomp := s.compat j i hj hi
    rw [h0, mul_zero] at hcomp
    exact hne hcomp
  · intro hne
    exact ⟨i, hi, hne⟩

/-- Global non-zeroness of a holomorphic section: vanishes at not all points of `M`. -/
def isNonzero {L : HermHolLineBundle d M} (s : HolomorphicLineBundleSection L) : Prop :=
  ∃ x : M, s.nonvanishingAt x

end HolomorphicLineBundleSection

/-- **Smooth `C^∞` `k`-Form Valued in a Hermitian Holomorphic Line Bundle `E`**
(`Ω^k_{C^∞}(M, E)`), represented directly in atlas charts of `M` over each trivializing open
`E.cover i` with holomorphic cocycle gluing `α_i = E.trans i j • α_j`. -/
structure LineBundleCInfForm (E : HermHolLineBundle d M) (k : ℕ) where
  inChart : Fin E.numOpens → (e : OpenPartialHomeomorph M (Fin d → ℂ)) →
    e ∈ atlas (Fin d → ℂ) M → (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
  zero_outside : ∀ (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ),
    (w ∉ e.target ∨ e.symm w ∉ E.cover i) → inChart i e he w = 0
  contDiffOn : ∀ (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (he : e ∈ atlas (Fin d → ℂ) M),
    ContDiffOn ℝ ∞ (inChart i e he) (e.target ∩ e.symm ⁻¹' (E.cover i : Set M))
  pullback_compat : ∀ (i : Fin E.numOpens)
    (e₁ : OpenPartialHomeomorph M (Fin d → ℂ)) (he₁ : e₁ ∈ atlas (Fin d → ℂ) M)
    (e₂ : OpenPartialHomeomorph M (Fin d → ℂ)) (he₂ : e₂ ∈ atlas (Fin d → ℂ) M)
    (w : Fin d → ℂ), w ∈ (e₁.symm.trans e₂).source → e₁.symm w ∈ E.cover i →
    (inChart i e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
        (fderiv ℝ (e₁.symm.trans e₂) w) = inChart i e₁ he₁ w
  bundle_compat : ∀ (i j : Fin E.numOpens)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    (w : Fin d → ℂ), w ∈ e.target → e.symm w ∈ E.cover i → e.symm w ∈ E.cover j →
    inChart i e he w = (E.trans i j (e.symm w)) • inChart j e he w

namespace LineBundleCInfForm

variable {E : HermHolLineBundle d M} {k : ℕ}

@[ext]
lemma ext {α β : LineBundleCInfForm E k}
    (h : ∀ i e he w, α.inChart i e he w = β.inChart i e he w) : α = β := by
  cases α; cases β; simp only [mk.injEq]
  funext i e he w; exact h i e he w

lemma ext_on_mem {α β : LineBundleCInfForm E k}
    (h : ∀ i e he w, w ∈ e.target → e.symm w ∈ E.cover i →
      α.inChart i e he w = β.inChart i e he w) : α = β := by
  apply ext; intro i e he w
  by_cases hw : w ∈ e.target ∧ e.symm w ∈ E.cover i
  · exact h i e he w hw.1 hw.2
  · have hor : w ∉ e.target ∨ e.symm w ∉ E.cover i := not_and_or.mp hw
    rw [α.zero_outside i e he w hor, β.zero_outside i e he w hor]

instance : Zero (LineBundleCInfForm E k) where
  zero :=
    { inChart := fun _ _ _ _ ↦ 0
      zero_outside := fun _ _ _ _ _ ↦ rfl
      contDiffOn := fun _ _ _ ↦ contDiffOn_const
      pullback_compat := fun _ _ _ _ _ _ _ _ ↦ by ext _; rfl
      bundle_compat := fun _ _ _ _ _ _ _ _ ↦ (smul_zero _).symm }

instance : Add (LineBundleCInfForm E k) where
  add α β :=
    { inChart := fun i e he w ↦ α.inChart i e he w + β.inChart i e he w
      zero_outside := fun i e he w hw ↦ by
        rw [α.zero_outside i e he w hw, β.zero_outside i e he w hw, add_zero]
      contDiffOn := fun i e he ↦ (α.contDiffOn i e he).add (β.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        ext v
        change (α.inChart i e₂ he₂ _).compContinuousLinearMap _ v +
            (β.inChart i e₂ he₂ _).compContinuousLinearMap _ v =
          α.inChart i e₁ he₁ w v + β.inChart i e₁ he₁ w v
        rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi,
          β.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, β.bundle_compat i j e he w hw hi hj, smul_add] }

instance : Neg (LineBundleCInfForm E k) where
  neg α :=
    { inChart := fun i e he w ↦ -α.inChart i e he w
      zero_outside := fun i e he w hw ↦ by rw [α.zero_outside i e he w hw, neg_zero]
      contDiffOn := fun i e he ↦ (α.contDiffOn i e he).neg
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        ext v
        change -((α.inChart i e₂ he₂ _).compContinuousLinearMap _ v) =
          -(α.inChart i e₁ he₁ w v)
        rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, smul_neg] }

instance : Sub (LineBundleCInfForm E k) where
  sub α β :=
    { inChart := fun i e he w ↦ α.inChart i e he w - β.inChart i e he w
      zero_outside := fun i e he w hw ↦ by
        rw [α.zero_outside i e he w hw, β.zero_outside i e he w hw, sub_zero]
      contDiffOn := fun i e he ↦ (α.contDiffOn i e he).sub (β.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        ext v
        change (α.inChart i e₂ he₂ _).compContinuousLinearMap _ v -
            (β.inChart i e₂ he₂ _).compContinuousLinearMap _ v =
          α.inChart i e₁ he₁ w v - β.inChart i e₁ he₁ w v
        rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi,
          β.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, β.bundle_compat i j e he w hw hi hj, smul_sub] }

instance : SMul ℂ (LineBundleCInfForm E k) where
  smul c α :=
    { inChart := fun i e he w ↦ c • α.inChart i e he w
      zero_outside := fun i e he w hw ↦ by rw [α.zero_outside i e he w hw, smul_zero]
      contDiffOn := fun i e he ↦
        ContDiffOn.smul (𝕜 := ℝ) (contDiffOn_const (c := c)) (α.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        ext v
        change c * ((α.inChart i e₂ he₂ _).compContinuousLinearMap _ v) =
          c * (α.inChart i e₁ he₁ w v)
        rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, smul_comm] }

@[simp] lemma inChart_zero (i e he w) :
    (0 : LineBundleCInfForm E k).inChart i e he w = 0 := rfl
@[simp] lemma inChart_add (α β : LineBundleCInfForm E k) (i e he w) :
    (α + β).inChart i e he w = α.inChart i e he w + β.inChart i e he w := rfl
@[simp] lemma inChart_neg (α : LineBundleCInfForm E k) (i e he w) :
    (-α).inChart i e he w = -α.inChart i e he w := rfl
@[simp] lemma inChart_sub (α β : LineBundleCInfForm E k) (i e he w) :
    (α - β).inChart i e he w = α.inChart i e he w - β.inChart i e he w := rfl
@[simp] lemma inChart_smul (c : ℂ) (α : LineBundleCInfForm E k) (i e he w) :
    (c • α).inChart i e he w = c • α.inChart i e he w := rfl

instance : AddCommGroup (LineBundleCInfForm E k) where
  add_assoc _ _ _ := ext fun _ _ _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ _ _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ _ _ _ ↦ sub_eq_add_neg _ _

instance : Module ℂ (LineBundleCInfForm E k) where
  one_smul _ := ext fun _ _ _ _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ _ _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ _ _ ↦ zero_smul ℂ _

lemma inChart_sum {ι : Type*} (s : Finset ι) (f : ι → LineBundleCInfForm E k) (i e he w) :
    (∑ a ∈ s, f a).inChart i e he w = ∑ a ∈ s, (f a).inChart i e he w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, inChart_add, ih]

lemma eq_zero_of_gt (hk : 2 * d < k) (α : LineBundleCInfForm E k) : α = 0 := by
  apply ext; intro i e he w
  exact alt_eq_zero_of_gt_two_mul hk (α.inChart i e he w)

/-- Degree cast `LinearEquiv` for line-bundle-valued `C^∞` forms. -/
def castDeg {a b : ℕ} (h : a = b) :
    LineBundleCInfForm E a ≃ₗ[ℂ] LineBundleCInfForm E b where
  toFun α :=
    { inChart := fun i e he w ↦ altDomCast h (α.inChart i e he w)
      zero_outside := fun i e he w hw ↦ by rw [α.zero_outside i e he w hw, map_zero]
      contDiffOn := fun i e he ↦ by
        let L : ((Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ) →L[ℝ]
            ((Fin d → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := altDomCast h
              map_add' := fun _ _ ↦ map_add _ _ _
              map_smul' := fun r x ↦ by
                change altDomCast h ((r : ℂ) • x) = (r : ℂ) • altDomCast h x
                exact altDomCast_smul_complex h (r : ℂ) x }
            1 fun x ↦ by
              rw [one_mul]
              refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
              change ‖altDomCast h x v‖ ≤ _
              rw [altDomCast_apply]
              refine (x.le_opNorm _).trans_eq ?_
              congr 1; exact Fintype.prod_equiv (finCongr h) _ _ fun _ ↦ rfl
        exact L.contDiff.comp_contDiffOn (α.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        rw [altDomCast_compCLM, α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, altDomCast_smul_complex] }
  invFun β :=
    { inChart := fun i e he w ↦ altDomCast h.symm (β.inChart i e he w)
      zero_outside := fun i e he w hw ↦ by rw [β.zero_outside i e he w hw, map_zero]
      contDiffOn := fun i e he ↦ by
        let L : ((Fin d → ℂ) [⋀^Fin b]→L[ℝ] ℂ) →L[ℝ]
            ((Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := altDomCast h.symm
              map_add' := fun _ _ ↦ map_add _ _ _
              map_smul' := fun r x ↦ by
                change altDomCast h.symm ((r : ℂ) • x) = (r : ℂ) • altDomCast h.symm x
                exact altDomCast_smul_complex h.symm (r : ℂ) x }
            1 fun x ↦ by
              rw [one_mul]
              refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
              change ‖altDomCast h.symm x v‖ ≤ _
              rw [altDomCast_apply]
              refine (x.le_opNorm _).trans_eq ?_
              congr 1; exact Fintype.prod_equiv (finCongr h.symm) _ _ fun _ ↦ rfl
        exact L.contDiff.comp_contDiffOn (β.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        rw [altDomCast_compCLM, β.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [β.bundle_compat i j e he w hw hi hj, altDomCast_smul_complex] }
  left_inv _ := ext fun _ _ _ _ ↦ by ext _; rfl
  right_inv _ := ext fun _ _ _ _ ↦ by ext _; rfl
  map_add' _ _ := ext fun _ _ _ _ ↦ map_add _ _ _
  map_smul' c _ := ext fun _ _ _ _ ↦ altDomCast_smul_complex h c _

@[simp]
lemma inChart_castDeg {a b : ℕ} (h : a = b) (α : LineBundleCInfForm E a) (i e he w) :
    (castDeg h α).inChart i e he w = altDomCast h (α.inChart i e he w) := rfl

lemma castDeg_rfl (α : LineBundleCInfForm E k) : castDeg rfl α = α := by
  apply ext; intro i e he w; rw [inChart_castDeg, altDomCast_rfl]

lemma castDeg_castDeg {a b c : ℕ} (h1 : a = b) (h2 : b = c) (α : LineBundleCInfForm E a) :
    castDeg h2 (castDeg h1 α) = castDeg (h1.trans h2) α := by
  apply ext; intro i e he w; ext v; rfl

/-- Transport a line-bundle-valued form across a weight twist `E → E.addWeight ψ` (identity on
local expressions since `trans` and `cover` are unchanged!). -/
def toAddWeight (E : HermHolLineBundle d M) (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    (k : ℕ) :
    LineBundleCInfForm E k ≃ₗ[ℂ] LineBundleCInfForm (E.addWeight ψ hψ) k where
  toFun α :=
    { inChart := α.inChart
      zero_outside := α.zero_outside
      contDiffOn := α.contDiffOn
      pullback_compat := α.pullback_compat
      bundle_compat := α.bundle_compat }
  invFun α :=
    { inChart := α.inChart
      zero_outside := α.zero_outside
      contDiffOn := α.contDiffOn
      pullback_compat := α.pullback_compat
      bundle_compat := α.bundle_compat }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LineBundleCInfForm

open Classical in
/-- Multiplication of `LineBundleCInfForm E k` by a globally smooth real function `ρ : M → ℝ`. -/
def lbSmulFun (E : HermHolLineBundle d M) (k : ℕ) (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E k where
  toFun α :=
    { inChart := fun i e he w ↦
        if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • α.inChart i e he w
        else 0
      zero_outside := fun i e _ w hw ↦ by
        have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover i) := not_and_or.mpr hw
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      contDiffOn := fun i e he ↦ by
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
        have h1 : ContDiffOn ℝ ∞ (fun w ↦ (ρ (e.symm w) : ℂ)) V :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn ((hρ e he).mono Set.inter_subset_left)
        exact (ContDiffOn.smul (𝕜 := ℝ) h1 (α.contDiffOn i e he)).congr fun w hw ↦ by
          have hw1 : w ∈ e.target := hw.1
          have hw2 : e.symm w ∈ E.cover i := hw.2
          simp only [hw1, hw2, and_self, ↓reduceIte]; rfl
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        have hw1a : w ∈ e₁.target := hw.1
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        have hw2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [hw1a, hi, hw2a, and_self, ↓reduceIte, hpt]
        ext v
        change (ρ (e₁.symm w) : ℂ) *
            ((α.inChart i e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
              (fderiv ℝ (e₁.symm.trans e₂) w) v) =
          (ρ (e₁.symm w) : ℂ) * (α.inChart i e₁ he₁ w v)
        rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        simp only [hw, hi, hj, and_self, ↓reduceIte]
        rw [α.bundle_compat i j e he w hw hi hj, smul_comm] }
  map_add' α β := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • (α.inChart i e he w + β.inChart i e he w) else 0) =
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0) +
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • β.inChart i e he w else 0)
    simp only [hw, hi, and_self, ↓reduceIte, smul_add]
  map_smul' c α := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • (c • α.inChart i e he w) else 0) =
      c • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0)
    simp only [hw, hi, and_self, ↓reduceIte]
    exact smul_comm (ρ (e.symm w) : ℂ) c (α.inChart i e he w)

open Classical in
lemma lbSmulFun_inChart_of_mem {E : HermHolLineBundle d M} {k : ℕ} {ρ : M → ℝ}
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : LineBundleCInfForm E k) (i : Fin E.numOpens)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbSmulFun E k ρ hρ α).inChart i e he w = (ρ (e.symm w) : ℂ) • α.inChart i e he w := by
  dsimp only [lbSmulFun, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, hi, and_self, ↓reduceIte]

/-- Global `(p, k - p)`-bidegree projection on `LineBundleCInfForm E k`. -/
def lbBidegreeProj (E : HermHolLineBundle d M) (k p : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E k where
  toFun α :=
    { inChart := fun i e he w ↦ pointwiseBidegreeProj d k p (α.inChart i e he w)
      zero_outside := fun i e he w hw ↦ by rw [α.zero_outside i e he w hw, map_zero]
      contDiffOn := fun i e he ↦
        (pointwiseBidegreeProj d k p).contDiff.comp_contDiffOn (α.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        rw [pointwiseBidegreeProj_compCLM _ _ (chartTransition_fderiv_real_I_smul he₁ he₂ hw),
          α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, pointwiseBidegreeProj_smul_complex] }
  map_add' α β := LineBundleCInfForm.ext fun i e he w ↦
    map_add (pointwiseBidegreeProj d k p) (α.inChart i e he w) (β.inChart i e he w)
  map_smul' c α := LineBundleCInfForm.ext fun i e he w ↦
    pointwiseBidegreeProj_smul_complex c (α.inChart i e he w)

@[simp]
lemma lbBidegreeProj_inChart {E : HermHolLineBundle d M} {k p : ℕ} (α : LineBundleCInfForm E k)
    (i e he w) :
    (lbBidegreeProj E k p α).inChart i e he w =
      pointwiseBidegreeProj d k p (α.inChart i e he w) := rfl

lemma lbBidegreeProj_comp {E : HermHolLineBundle d M} {k p₁ p₂ : ℕ}
    (α : LineBundleCInfForm E k) :
    lbBidegreeProj E k p₁ (lbBidegreeProj E k p₂ α) =
      if p₁ = p₂ then lbBidegreeProj E k p₁ α else 0 := by
  apply LineBundleCInfForm.ext; intro i e he w
  have h := pointwiseBidegreeProj_comp (p₁ := p₁) (p₂ := p₂) (α.inChart i e he w)
  split_ifs at h ⊢ <;> exact h

lemma lbBidegreeProj_idem {E : HermHolLineBundle d M} {k p : ℕ} (α : LineBundleCInfForm E k) :
    lbBidegreeProj E k p (lbBidegreeProj E k p α) = lbBidegreeProj E k p α := by
  simpa using lbBidegreeProj_comp (p₁ := p) (p₂ := p) α

lemma sum_lbBidegreeProj {E : HermHolLineBundle d M} {k : ℕ} (α : LineBundleCInfForm E k) :
    ∑ p ∈ Finset.range (k + 1), lbBidegreeProj E k p α = α := by
  apply LineBundleCInfForm.ext; intro i e he w
  rw [LineBundleCInfForm.inChart_sum]
  exact sum_pointwiseBidegreeProj (α.inChart i e he w)

/-- Submodule `Ω^{p, k - p}_{C^∞}(M, E) ≤ Ω^k_{C^∞}(M, E)` of `E`-valued `(p, k-p)`-forms. -/
def LineBundleBidegreeForms (E : HermHolLineBundle d M) (k p : ℕ) :
    Submodule ℂ (LineBundleCInfForm E k) :=
  LinearMap.range (lbBidegreeProj E k p)

lemma mem_lbBidegreeForms_iff {E : HermHolLineBundle d M} {k p : ℕ}
    {α : LineBundleCInfForm E k} :
    α ∈ LineBundleBidegreeForms E k p ↔ lbBidegreeProj E k p α = α := by
  constructor
  · rintro ⟨β, rfl⟩; exact lbBidegreeProj_idem β
  · intro h; exact ⟨α, h⟩

lemma lbBidegreeForms_eq_bot_of_gt {E : HermHolLineBundle d M} {k p : ℕ}
    (hgt : d < p ∨ d < k - p) : LineBundleBidegreeForms E k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨α, rfl⟩
  apply LineBundleCInfForm.ext; intro i e he w
  exact pointwiseBidegreeProj_eq_zero_of_gt hgt (α.inChart i e he w)

/-- Left wedge product of an ordinary `C^∞` `r`-form `η` with an `E`-valued `k`-form `α`. -/
def lbWedgeLeft (E : HermHolLineBundle d M) (r k : ℕ) (η : CInfDifferentialForm d M r) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E (r + k) where
  toFun α :=
    { inChart := fun i e he w ↦ altWedge (η.inChart e he w) (α.inChart i e he w)
      zero_outside := fun i e he w hw ↦ by
        rw [α.zero_outside i e he w hw, altWedge_zero_right_form]
      contDiffOn := fun i e he ↦
        ((altWedgeCLM d r k).contDiff.comp_contDiffOn
          ((η.contDiffOn e he).mono Set.inter_subset_left)).clm_apply (α.contDiffOn i e he)
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        rw [altWedge_compContinuousLinearMap, η.pullback_compat e₁ he₁ e₂ he₂ w hw,
          α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        rw [α.bundle_compat i j e he w hw hi hj, altWedge_smul_right] }
  map_add' α β := LineBundleCInfForm.ext fun i e he w ↦ altWedge_add_right _ _ _
  map_smul' c α := LineBundleCInfForm.ext fun i e he w ↦ altWedge_smul_right c _ _

@[simp]
lemma lbWedgeLeft_inChart {E : HermHolLineBundle d M} {r k : ℕ}
    (η : CInfDifferentialForm d M r) (α : LineBundleCInfForm E k) (i e he w) :
    (lbWedgeLeft E r k η α).inChart i e he w =
      altWedge (η.inChart e he w) (α.inChart i e he w) :=
  rfl

lemma lbWedgeLeft_mem_bidegreeForms {E : HermHolLineBundle d M} {r k p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ r) (hp₂ : p₂ ≤ k) {η : CInfDifferentialForm d M r}
    {α : LineBundleCInfForm E k}
    (hη : η ∈ CInfBidegreeForms d M r p₁) (hα : α ∈ LineBundleBidegreeForms E k p₂) :
    lbWedgeLeft E r k η α ∈ LineBundleBidegreeForms E (r + k) (p₁ + p₂) := by
  rw [mem_lbBidegreeForms_iff]
  apply LineBundleCInfForm.ext; intro i e he w
  rw [lbBidegreeProj_inChart, lbWedgeLeft_inChart,
    pointwiseBidegreeProj_eq_self_iff (Nat.add_le_add hp₁ hp₂)]
  intro z v
  have hηz := (mem_cinfBidegreeForms_iff_z_smul hp₁).mp hη e he w z
  have hαp : pointwiseBidegreeProj d k p₂ (α.inChart i e he w) = α.inChart i e he w := by
    have := congrArg (fun γ ↦ γ.inChart i e he w) (mem_lbBidegreeForms_iff.mp hα)
    exact this
  have hαz := (pointwiseBidegreeProj_eq_self_iff hp₂ (α.inChart i e he w)).mp hαp z
  have hden : ((r.factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero r) (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hden
  rw [altWedge_eq_perm_sum, ← mul_assoc, mul_comm ((r.factorial * k.factorial : ℕ) : ℂ),
    mul_assoc, altWedge_eq_perm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hηz (fun a ↦ v (τ (Fin.castAdd k a))), hαz (fun b ↦ v (τ (Fin.natAdd r b)))]
  have hexp : r + k - (p₁ + p₂) = (r - p₁) + (k - p₂) := by omega
  rw [hexp, pow_add, pow_add]
  simp only [zsmul_eq_mul]
  ring

open Classical in
/-- Global Hodge star `⋆_E : Ω^k_{C^∞}(M, E) →ₗ[ℂ] Ω^{2d - k}_{C^∞}(M, E)` on `E`-valued
forms (acts fiberwise via `altHodgeStar`, hence `ℂ`-linear and bundle-compatible!). -/
def lbHodgeStar (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E (2 * d - k) :=
  if hk : k ≤ 2 * d then
    { toFun := fun α ↦
        { inChart := fun i e he w ↦
            if w ∈ e.target ∧ e.symm w ∈ E.cover i then
              altHodgeStar hk (g.kahlerForm.inChart e he w) (α.inChart i e he w)
            else 0
          zero_outside := fun i e he w hw ↦ by
            have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover i) := not_and_or.mpr hw
            exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
          contDiffOn := fun i e he ↦ by
            let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
            have hω : ContDiffOn ℝ ω (g.kahlerForm.inChart e he) V :=
              (g.kahlerForm.contDiffOn e he).mono Set.inter_subset_left
            have hα := α.contDiffOn i e he
            have hvol_cd :
                ContDiffOn ℝ ∞ (fun w ↦ volForm (g.kahlerForm.inChart e he w)) V := by
              have hfun : ∀ w ∈ V, volForm (g.kahlerForm.inChart e he w) =
                  (((d.factorial : ℂ)⁻¹) •
                    globalTwoFormPower g.kahlerForm d).inChart e he w := by
                intro w hw; dsimp [volForm]
                rw [globalTwoFormPower_inChart_of_mem _ d e he hw.1]
              exact (((((d.factorial : ℂ)⁻¹) •
                globalTwoFormPower g.kahlerForm d).contDiffOn e he).of_le (by simp) |>.mono
                  Set.inter_subset_left).congr hfun
            have hdet_ne : ∀ w ∈ V, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
              fun w hw ↦ (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w)
                (g.pos e he hw.1)).ne'
            let smulBilin : ℂ →L[ℝ]
                ((Fin d → ℂ) [⋀^Fin (2 * d - k)]→L[ℝ] ℂ) →L[ℝ]
                ((Fin d → ℂ) [⋀^Fin (2 * d - k)]→L[ℝ] ℂ) :=
              LinearMap.mkContinuous₂
                { toFun := fun c ↦
                    { toFun := fun η ↦ c • η
                      map_add' := fun _ _ ↦ smul_add c _ _
                      map_smul' := fun r η ↦ by ext v; simp [Complex.real_smul]; ring }
                  map_add' := fun _ _ ↦ by ext η v; simp [add_mul]
                  map_smul' := fun _ _ ↦ by ext η v; simp [Complex.real_smul, mul_assoc] }
                1 fun c η ↦ by
                  rw [one_mul]
                  exact ContinuousAlternatingMap.opNorm_le_bound _
                    (mul_nonneg (norm_nonneg c) (norm_nonneg η)) fun v ↦ by
                      simpa [mul_assoc] using
                        mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg c)
            have hraw : ContDiffOn ℝ ∞
                (fun w ↦ altHodgeStar hk (g.kahlerForm.inChart e he w)
                  (α.inChart i e he w)) V := by
              have heq :
                  (fun w ↦ altHodgeStar hk (g.kahlerForm.inChart e he w)
                    (α.inChart i e he w)) =
                  fun w ↦ (smulBilin ((k.factorial : ℂ)⁻¹))
                    (∑ I : Fin k → Fin (2 * d), ∑ J : Fin k → Fin (2 * d),
                      (smulBilin
                        ((((∏ r : Fin k,
                          (gramMatrix (g.kahlerForm.inChart e he w))⁻¹ (I r) (J r) : ℝ) :
                            ℂ)) *
                          (α.inChart i e he w (stdRealBasis d ∘ I))))
                        (altFixFirstCLM hk (stdRealBasis d ∘ J)
                          (volForm (g.kahlerForm.inChart e he w)))) := rfl
              rw [heq]
              refine (smulBilin ((k.factorial : ℂ)⁻¹)).contDiff.comp_contDiffOn ?_
              refine ContDiffOn.sum fun I _ ↦ ContDiffOn.sum fun J _ ↦ ?_
              have hsc : ContDiffOn ℝ ∞
                  (fun w ↦ (((∏ r : Fin k,
                      (gramMatrix (g.kahlerForm.inChart e he w))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                      (α.inChart i e he w (stdRealBasis d ∘ I))) V := by
                refine ContDiffOn.mul ?_ ?_
                · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
                    (contDiffOn_prod (t := Finset.univ) fun r _ ↦
                      (contDiffOn_gramMatrix_inv_entry hω hdet_ne (I r) (J r)).of_le (by simp))
                · exact (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                    (stdRealBasis d ∘ I)).contDiff.comp_contDiffOn hα
              have hff : ContDiffOn ℝ ∞
                  (fun w ↦ altFixFirstCLM hk (stdRealBasis d ∘ J)
                    (volForm (g.kahlerForm.inChart e he w))) V :=
                (altFixFirstCLM hk (stdRealBasis d ∘ J)).contDiff.comp_contDiffOn hvol_cd
              exact (smulBilin.contDiff.comp_contDiffOn hsc).clm_apply hff
            exact hraw.congr fun w hw ↦ by
              have hw1 : w ∈ e.target := hw.1
              have hw2 : e.symm w ∈ E.cover i := hw.2
              simp only [hw1, hw2, and_self, ↓reduceIte]
          pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
            have hw1a : w ∈ e₁.target := hw.1
            have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
            have hw2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
            have hw2b : e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i := by rwa [hpt]
            simp only [hw1a, hi, hw2a, hw2b, and_self, ↓reduceIte]
            have hG₀ :
                (gramMatrix (g.kahlerForm.inChart e₂ he₂ ((e₁.symm.trans e₂) w))).det ≠ 0 :=
              (det_gramMatrix_pos _ (g.real e₂ he₂ _) (g.oneOne e₂ he₂ _)
                (g.pos e₂ he₂ hw2a)).ne'
            rw [← altHodgeStar_compCLM hk _ hG₀ _
                (chartTransition_fderiv_real_I_smul he₁ he₂ hw)
                (det_chartTransition_pos he₁ he₂ hw).ne',
              g.kahlerForm.pullback_compat e₁ he₁ e₂ he₂ w hw,
              α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
          bundle_compat := fun i j e he w hw hi hj ↦ by
            simp only [hw, hi, hj, and_self, ↓reduceIte, α.bundle_compat i j e he w hw hi hj,
              map_smul] }
      map_add' := fun α β ↦ LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
        change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
            altHodgeStar hk (g.kahlerForm.inChart e he w)
              (α.inChart i e he w + β.inChart i e he w) else 0) =
          (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
            altHodgeStar hk (g.kahlerForm.inChart e he w) (α.inChart i e he w) else 0) +
          (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
            altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart i e he w) else 0)
        simp only [hw, hi, and_self, ↓reduceIte, map_add]
      map_smul' := fun c α ↦ LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
        change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
            altHodgeStar hk (g.kahlerForm.inChart e he w) (c • α.inChart i e he w) else 0) =
          c • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
            altHodgeStar hk (g.kahlerForm.inChart e he w) (α.inChart i e he w) else 0)
        simp only [hw, hi, and_self, ↓reduceIte, map_smul] }
  else 0

open Classical in
lemma lbHodgeStar_inChart_of_mem {k : ℕ} (hk : k ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (α : LineBundleCInfForm E k)
    (i : Fin E.numOpens) {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbHodgeStar g E k α).inChart i e he w =
      altHodgeStar hk (g.kahlerForm.inChart e he w) (α.inChart i e he w) := by
  dsimp only [lbHodgeStar]
  simp only [hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, hw, hi, and_self, ↓reduceIte]

lemma lbHodgeStar_hodgeStar {k : ℕ} (hk : k ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (α : LineBundleCInfForm E k) :
    LineBundleCInfForm.castDeg (by omega : 2 * d - (2 * d - k) = k)
        (lbHodgeStar g E (2 * d - k) (lbHodgeStar g E k α)) =
      ((-1 : ℂ) ^ k) • α := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  rw [LineBundleCInfForm.inChart_castDeg, LineBundleCInfForm.inChart_smul,
    lbHodgeStar_inChart_of_mem (Nat.sub_le (2 * d) k) g E _ i he hw hi,
    lbHodgeStar_inChart_of_mem hk g E α i he hw hi,
    altHodgeStar_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]

lemma lbHodgeStar_mem_bidegreeForms {k p : ℕ} (hk : k ≤ 2 * d) (hp : p ≤ k)
    (g : KahlerManifoldMetric d M) {E : HermHolLineBundle d M} {α : LineBundleCInfForm E k}
    (hα : α ∈ LineBundleBidegreeForms E k p) :
    lbHodgeStar g E k α ∈ LineBundleBidegreeForms E (2 * d - k) (d - (k - p)) := by
  by_cases hbound : p ≤ d ∧ k - p ≤ d
  · rw [mem_lbBidegreeForms_iff]
    apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
    rw [lbBidegreeProj_inChart, lbHodgeStar_inChart_of_mem hk g E α i he hw hi,
      pointwiseBidegreeProj_eq_self_iff (by omega : d - (k - p) ≤ 2 * d - k)]
    intro z v
    have hαp : pointwiseBidegreeProj d k p (α.inChart i e he w) = α.inChart i e he w :=
      congrArg (fun γ ↦ γ.inChart i e he w) (mem_lbBidegreeForms_iff.mp hα)
    have hαz := (pointwiseBidegreeProj_eq_self_iff hp (α.inChart i e he w)).mp hαp
    have hexp : 2 * d - k - (d - (k - p)) = d - p := by omega
    rw [hexp]
    exact altHodgeStar_bidegree_z_smul hk hp hbound.1 hbound.2
      (g.kahlerForm.inChart e he w) (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
      (α.inChart i e he w) hαz z v
  · have hgt : d < p ∨ d < k - p := by omega
    rw [lbBidegreeForms_eq_bot_of_gt hgt, Submodule.mem_bot] at hα
    rw [hα, map_zero]; exact Submodule.zero_mem _

/-- Global Lefschetz operator `L_E : Ω^k_{C^∞}(M, E) →ₗ[ℂ] Ω^{k+2}_{C^∞}(M, E)`
(`α ↦ ω ∧ α`). -/
def lbLefschetz (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E (k + 2) :=
  (LineBundleCInfForm.castDeg (by omega : 2 + k = k + 2)).toLinearMap.comp
    (lbWedgeLeft E 2 k (SmoothDifferentialForm.toCInf 2 g.kahlerForm))

lemma lbLefschetz_inChart (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {k : ℕ} (α : LineBundleCInfForm E k) (i e he w) :
    (lbLefschetz g E k α).inChart i e he w =
      altLefschetz (g.kahlerForm.inChart e he w) k (α.inChart i e he w) := rfl

/-- Global Dual Lefschetz operator `Λ_E : Ω^{k+2}_{C^∞}(M, E) →ₗ[ℂ] Ω^k_{C^∞}(M, E)`
(`β ↦ (-1)^k • ⋆_E (ω ∧ ⋆_E β)`). -/
def lbDualLefschetz (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E (k + 2) →ₗ[ℂ] LineBundleCInfForm E k :=
  if hk : k + 2 ≤ 2 * d then
    ((-1 : ℂ) ^ k) •
      (((LineBundleCInfForm.castDeg (by omega : 2 * d - (2 * d - k) = k)).toLinearMap.comp
        (lbHodgeStar g E (2 * d - k))).comp
        (((LineBundleCInfForm.castDeg
            (by omega : 2 + (2 * d - (k + 2)) = 2 * d - k)).toLinearMap.comp
          ((LineBundleCInfForm.castDeg
            (by omega : 2 * d - (k + 2) + 2 = 2 + (2 * d - (k + 2)))).toLinearMap.comp
            (lbLefschetz g E (2 * d - (k + 2))))).comp
          (lbHodgeStar g E (k + 2))))
  else 0

lemma lbDualLefschetz_inChart_of_mem (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {k : ℕ} (β : LineBundleCInfForm E (k + 2)) (i : Fin E.numOpens)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbDualLefschetz g E k β).inChart i e he w =
      altDualLefschetz (g.kahlerForm.inChart e he w) k (β.inChart i e he w) := by
  by_cases hk : k + 2 ≤ 2 * d
  · dsimp only [lbDualLefschetz]
    simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [LineBundleCInfForm.inChart_smul, LineBundleCInfForm.inChart_castDeg,
      lbHodgeStar_inChart_of_mem (by omega : 2 * d - k ≤ 2 * d) g E _ i he hw hi,
      LineBundleCInfForm.inChart_castDeg, LineBundleCInfForm.inChart_castDeg,
      lbLefschetz_inChart, lbHodgeStar_inChart_of_mem hk g E β i he hw hi,
      altDualLefschetz_of_le hk]
    congr 2
  · simp [lbDualLefschetz, altDualLefschetz, hk]

open Classical in
/-- Global top-degree `C^∞` form `⟨α, β⟩_E dV_g = e^{-φ_i} α_i ∧ ⋆(conj β_i)` for two
`LineBundleCInfForm E k` (independent of the trivializing open `E.cover i` by `E.metric_compat`!).
-/
def lbInnerTopForm (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (hk : k ≤ 2 * d) (α β : LineBundleCInfForm E k) : CInfDifferentialForm d M (2 * d) := by
  have hindep : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M)
      (i j : Fin E.numOpens) {w : Fin d → ℂ} (hw : w ∈ e.target)
      (hi : e.symm w ∈ E.cover i) (hj : e.symm w ∈ E.cover j),
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        altDomCast (by omega : k + (2 * d - k) = 2 * d)
          (altWedge (α.inChart i e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w)
              (conjAltForm (β.inChart i e he w)))) =
      (Real.exp (-E.weight j (e.symm w)) : ℂ) •
        altDomCast (by omega : k + (2 * d - k) = 2 * d)
          (altWedge (α.inChart j e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w)
              (conjAltForm (β.inChart j e he w)))) := by
    intro e he i j w hw hi hj
    rw [α.bundle_compat i j e he w hw hi hj, β.bundle_compat i j e he w hw hi hj,
      conjAltForm_smul_complex, map_smul, altWedge_smul_left, altWedge_smul_right,
      altDomCast_smul_complex, altDomCast_smul_complex, smul_smul, smul_smul]
    congr 1
    have hns : E.trans i j (e.symm w) * star (E.trans i j (e.symm w)) =
        ((Complex.normSq (E.trans i j (e.symm w)) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [mul_assoc, hns, ← Complex.ofReal_mul, E.metric_compat i j hi hj]
  exact
    { inChart := fun e he w ↦
        if w ∈ e.target then
          let i := (E.covers (e.symm w)).choose
          (Real.exp (-E.weight i (e.symm w)) : ℂ) •
            altDomCast (by omega : k + (2 * d - k) = 2 * d)
              (altWedge (α.inChart i e he w)
                (altHodgeStar hk (g.kahlerForm.inChart e he w)
                  (conjAltForm (β.inChart i e he w))))
        else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he w hw ↦ by
        let i := (E.covers (e.symm w)).choose
        have hi : e.symm w ∈ E.cover i := (E.covers (e.symm w)).choose_spec
        let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
        have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
        have hwVi : w ∈ Vi := ⟨hw, hi⟩
        have hwt_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
        have hβ_conj : ContDiffOn ℝ ∞ (fun y ↦ conjAltForm (β.inChart i e he y)) Vi := by
          let conjCLM : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ]
              ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
            LinearMap.mkContinuous
              { toFun := conjAltForm
                map_add' := fun _ _ ↦ by ext v; simp [conjAltForm]
                map_smul' := fun r a ↦ by ext v; simp [conjAltForm, Complex.real_smul] }
              1 fun a ↦ by
                rw [one_mul]
                refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg a) fun v ↦ ?_
                change ‖star (a v)‖ ≤ _
                rw [norm_star]; exact a.le_opNorm v
          exact conjCLM.contDiff.comp_contDiffOn (β.contDiffOn i e he)
        have hβstar_cd : ContDiffOn ℝ ∞
            (fun y ↦ altHodgeStar hk (g.kahlerForm.inChart e he y)
              (conjAltForm (β.inChart i e he y))) Vi := by
          have hvol_cd :
              ContDiffOn ℝ ∞ (fun y ↦ volForm (g.kahlerForm.inChart e he y)) Vi := by
            have hfun : ∀ y ∈ Vi, volForm (g.kahlerForm.inChart e he y) =
                (((d.factorial : ℂ)⁻¹) •
                  globalTwoFormPower g.kahlerForm d).inChart e he y := by
              intro y hy; dsimp [volForm]
              rw [globalTwoFormPower_inChart_of_mem _ d e he hy.1]
            exact (((((d.factorial : ℂ)⁻¹) •
              globalTwoFormPower g.kahlerForm d).contDiffOn e he).of_le (by simp) |>.mono
                Set.inter_subset_left).congr hfun
          have hdet_ne : ∀ y ∈ Vi, (gramMatrix (g.kahlerForm.inChart e he y)).det ≠ 0 :=
            fun y hy ↦ (det_gramMatrix_pos _ (g.real e he y) (g.oneOne e he y)
              (g.pos e he hy.1)).ne'
          let smulBilin : ℂ →L[ℝ]
              ((Fin d → ℂ) [⋀^Fin (2 * d - k)]→L[ℝ] ℂ) →L[ℝ]
              ((Fin d → ℂ) [⋀^Fin (2 * d - k)]→L[ℝ] ℂ) :=
            LinearMap.mkContinuous₂
              { toFun := fun c ↦
                  { toFun := fun η ↦ c • η
                    map_add' := fun _ _ ↦ smul_add c _ _
                    map_smul' := fun r η ↦ by ext v; simp [Complex.real_smul]; ring }
                map_add' := fun _ _ ↦ by ext η v; simp [add_mul]
                map_smul' := fun _ _ ↦ by ext η v; simp [Complex.real_smul, mul_assoc] }
              1 fun c η ↦ by
                rw [one_mul]
                exact ContinuousAlternatingMap.opNorm_le_bound _
                  (mul_nonneg (norm_nonneg c) (norm_nonneg η)) fun v ↦ by
                    simpa [mul_assoc] using
                      mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg c)
          have hω : ContDiffOn ℝ ω (g.kahlerForm.inChart e he) Vi :=
            (g.kahlerForm.contDiffOn e he).mono Set.inter_subset_left
          have heq :
              (fun y ↦ altHodgeStar hk (g.kahlerForm.inChart e he y)
                (conjAltForm (β.inChart i e he y))) =
              fun y ↦ (smulBilin ((k.factorial : ℂ)⁻¹))
                (∑ I : Fin k → Fin (2 * d), ∑ J : Fin k → Fin (2 * d),
                  (smulBilin
                    ((((∏ r : Fin k,
                      (gramMatrix (g.kahlerForm.inChart e he y))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                      (conjAltForm (β.inChart i e he y) (stdRealBasis d ∘ I))))
                    (altFixFirstCLM hk (stdRealBasis d ∘ J)
                      (volForm (g.kahlerForm.inChart e he y)))) := rfl
          rw [heq]
          refine (smulBilin ((k.factorial : ℂ)⁻¹)).contDiff.comp_contDiffOn ?_
          refine ContDiffOn.sum fun I _ ↦ ContDiffOn.sum fun J _ ↦ ?_
          have hsc : ContDiffOn ℝ ∞
              (fun y ↦ (((∏ r : Fin k,
                  (gramMatrix (g.kahlerForm.inChart e he y))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                  (conjAltForm (β.inChart i e he y) (stdRealBasis d ∘ I))) Vi :=
            (Complex.ofRealCLM.contDiff.comp_contDiffOn
              (contDiffOn_prod (t := Finset.univ) fun r _ ↦
                (contDiffOn_gramMatrix_inv_entry hω hdet_ne (I r) (J r)).of_le (by simp))).mul
              ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                (stdRealBasis d ∘ I)).contDiff.comp_contDiffOn hβ_conj)
          exact (smulBilin.contDiff.comp_contDiffOn hsc).clm_apply
            ((altFixFirstCLM hk (stdRealBasis d ∘ J)).contDiff.comp_contDiffOn hvol_cd)
        let castCLM : ((Fin d → ℂ) [⋀^Fin (k + (2 * d - k))]→L[ℝ] ℂ) →L[ℝ]
            ((Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := altDomCast (by omega : k + (2 * d - k) = 2 * d)
              map_add' := fun _ _ ↦ map_add _ _ _
              map_smul' := fun r x ↦ by
                change altDomCast _ ((r : ℂ) • x) = (r : ℂ) • altDomCast _ x
                exact altDomCast_smul_complex _ (r : ℂ) x }
            1 fun x ↦ by
              rw [one_mul]
              refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
              change ‖altDomCast _ x v‖ ≤ _
              rw [altDomCast_apply]
              refine (x.le_opNorm _).trans_eq ?_
              congr 1; exact Fintype.prod_equiv (finCongr _) _ _ fun _ ↦ rfl
        have hloc_cd : ContDiffOn ℝ ∞
            (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
              castCLM (altWedgeCLM d k (2 * d - k) (α.inChart i e he y)
                (altHodgeStar hk (g.kahlerForm.inChart e he y)
                  (conjAltForm (β.inChart i e he y))))) Vi :=
          ContDiffOn.smul (𝕜 := ℝ) hwt_cd
            (castCLM.contDiff.comp_contDiffOn
              (((altWedgeCLM d k (2 * d - k)).contDiff.comp_contDiffOn
                (α.contDiffOn i e he)).clm_apply hβstar_cd))
        have hev : (fun y ↦ if y ∈ e.target then
              let j := (E.covers (e.symm y)).choose
              (Real.exp (-E.weight j (e.symm y)) : ℂ) •
                altDomCast (by omega : k + (2 * d - k) = 2 * d)
                  (altWedge (α.inChart j e he y)
                    (altHodgeStar hk (g.kahlerForm.inChart e he y)
                      (conjAltForm (β.inChart j e he y))))
              else 0) =ᶠ[𝓝 w]
            (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
              castCLM (altWedgeCLM d k (2 * d - k) (α.inChart i e he y)
                (altHodgeStar hk (g.kahlerForm.inChart e he y)
                  (conjAltForm (β.inChart i e he y))))) := by
          filter_upwards [hVi_open.mem_nhds hwVi] with y hy
          simp only [hy.1, ↓reduceIte]
          exact hindep e he _ i hy.1 (E.covers (e.symm y)).choose_spec hy.2
        exact ((hloc_cd.contDiffAt (hVi_open.mem_nhds hwVi)).congr_of_eventuallyEq
          hev).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        simp only [hw1, hw2, ↓reduceIte]
        let i := (E.covers (e₁.symm w)).choose
        have hi1 : e₁.symm w ∈ E.cover i := (E.covers (e₁.symm w)).choose_spec
        have hi2 : e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i := by rwa [hpt]
        rw [hindep e₂ he₂ _ i hw2 (E.covers _).choose_spec hi2, hpt]
        have hG₀ :
            (gramMatrix (g.kahlerForm.inChart e₂ he₂ ((e₁.symm.trans e₂) w))).det ≠ 0 :=
          (det_gramMatrix_pos _ (g.real e₂ he₂ _) (g.oneOne e₂ he₂ _)
            (g.pos e₂ he₂ hw2)).ne'
        have hsm : ∀ (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ),
            (c • η).compContinuousLinearMap (fderiv ℝ (e₁.symm.trans e₂) w) =
              c • (η.compContinuousLinearMap (fderiv ℝ (e₁.symm.trans e₂) w)) :=
          fun _ _ ↦ by ext _; rfl
        rw [hsm, altDomCast_compCLM, altWedge_compContinuousLinearMap,
          ← altHodgeStar_compCLM hk _ hG₀ _ (chartTransition_fderiv_real_I_smul he₁ he₂ hw)
            (det_chartTransition_pos he₁ he₂ hw).ne',
          g.kahlerForm.pullback_compat e₁ he₁ e₂ he₂ w hw,
          α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi1]
        have hconj_pb :
            (conjAltForm (β.inChart i e₂ he₂ ((e₁.symm.trans e₂) w))).compContinuousLinearMap
              (fderiv ℝ (e₁.symm.trans e₂) w) =
            conjAltForm (β.inChart i e₁ he₁ w) := by
          ext v
          rw [← β.pullback_compat i e₁ he₁ e₂ he₂ w hw hi1]; rfl
        rw [hconj_pb] }

open Classical in
lemma lbInnerTopForm_inChart_of_mem (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {k : ℕ} (hk : k ≤ 2 * d) (α β : LineBundleCInfForm E k)
    (i : Fin E.numOpens) {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbInnerTopForm g E hk α β).inChart e he w =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        altDomCast (by omega : k + (2 * d - k) = 2 * d)
          (altWedge (α.inChart i e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w)
              (conjAltForm (β.inChart i e he w)))) := by
  dsimp only [lbInnerTopForm]
  simp only [hw, ↓reduceIte]
  let j := (E.covers (e.symm w)).choose
  have hj : e.symm w ∈ E.cover j := (E.covers (e.symm w)).choose_spec
  rw [α.bundle_compat j i e he w hw hj hi, β.bundle_compat j i e he w hw hj hi,
    conjAltForm_smul_complex, map_smul, altWedge_smul_left, altWedge_smul_right,
    altDomCast_smul_complex, altDomCast_smul_complex, smul_smul, smul_smul]
  congr 1
  have hns : E.trans j i (e.symm w) * star (E.trans j i (e.symm w)) =
      ((Complex.normSq (E.trans j i (e.symm w)) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [mul_assoc, hns, ← Complex.ofReal_mul, E.metric_compat j i hj hi]

/-- **Global Hermitian `L²_E` Inner Product on `LineBundleCInfForm E k`**
(`⟨α, β⟩_E := ∫_M e^{-φ_i} α_i ∧ ⋆(conj β_i)`). Linear in `α`, conjugate-linear in `β`! -/
def lbL2Inner [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ)
    (α β : LineBundleCInfForm E k) : ℂ :=
  if hk : k ≤ 2 * d then manifoldIntegral d M (lbInnerTopForm g E hk α β) else 0

lemma lbL2Inner_of_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ} (hk : k ≤ 2 * d)
    (α β : LineBundleCInfForm E k) :
    lbL2Inner g E k α β = manifoldIntegral d M (lbInnerTopForm g E hk α β) := by
  simp only [lbL2Inner, hk, ↓reduceDIte]

lemma lbL2Inner_add_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α₁ α₂ β : LineBundleCInfForm E k) :
    lbL2Inner g E k (α₁ + α₂) β = lbL2Inner g E k α₁ β + lbL2Inner g E k α₂ β := by
  by_cases hk : k ≤ 2 * d
  · rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, ← map_add]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, CInfDifferentialForm.inChart_add,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
        LineBundleCInfForm.inChart_add, altWedge_add_left, map_add, smul_add]
    · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw, CInfDifferentialForm.inChart_add,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw, add_zero]
  · simp [lbL2Inner, hk]

lemma lbL2Inner_smul_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (c : ℂ) (α β : LineBundleCInfForm E k) :
    lbL2Inner g E k (c • α) β = c * lbL2Inner g E k α β := by
  by_cases hk : k ≤ 2 * d
  · rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, ← smul_eq_mul c,
      ← (manifoldIntegral d M).map_smul c]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, CInfDifferentialForm.inChart_smul,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, LineBundleCInfForm.inChart_smul,
        altWedge_smul_left, altDomCast_smul_complex, smul_comm]
    · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw, CInfDifferentialForm.inChart_smul,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw, smul_zero]
  · simp [lbL2Inner, hk]

lemma lbL2Inner_add_right [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α β₁ β₂ : LineBundleCInfForm E k) :
    lbL2Inner g E k α (β₁ + β₂) = lbL2Inner g E k α β₁ + lbL2Inner g E k α β₂ := by
  by_cases hk : k ≤ 2 * d
  · rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, ← map_add]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, CInfDifferentialForm.inChart_add,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
        LineBundleCInfForm.inChart_add]
      have hconj_add : conjAltForm (β₁.inChart i e he w + β₂.inChart i e he w) =
          conjAltForm (β₁.inChart i e he w) + conjAltForm (β₂.inChart i e he w) := by
        ext v; simp [conjAltForm]
      rw [hconj_add, map_add, altWedge_add_right, map_add, smul_add]
    · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw, CInfDifferentialForm.inChart_add,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw, add_zero]
  · simp [lbL2Inner, hk]

lemma lbL2Inner_smul_right [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (c : ℂ) (α β : LineBundleCInfForm E k) :
    lbL2Inner g E k α (c • β) = star c * lbL2Inner g E k α β := by
  by_cases hk : k ≤ 2 * d
  · rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, ← smul_eq_mul (star c),
      ← (manifoldIntegral d M).map_smul (star c)]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, CInfDifferentialForm.inChart_smul,
        lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi, LineBundleCInfForm.inChart_smul,
        conjAltForm_smul_complex, map_smul, altWedge_smul_right, altDomCast_smul_complex, smul_comm]
    · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw, CInfDifferentialForm.inChart_smul,
        (lbInnerTopForm g E hk _ _).zero_outside e he w hw, smul_zero]
  · simp [lbL2Inner, hk]

@[simp]
lemma lbL2Inner_zero_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (β : LineBundleCInfForm E k) : lbL2Inner g E k 0 β = 0 := by
  simpa using lbL2Inner_smul_left g E 0 0 β

@[simp]
lemma lbL2Inner_zero_right [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) : lbL2Inner g E k α 0 = 0 := by
  simpa using lbL2Inner_smul_right g E 0 α 0

lemma lbL2Inner_sum_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LineBundleCInfForm E k) (β : LineBundleCInfForm E k) :
    lbL2Inner g E k (∑ a ∈ s, f a) β = ∑ a ∈ s, lbL2Inner g E k (f a) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lbL2Inner_add_left, ih]

lemma lbL2Inner_sum_right [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ} {ι : Type*}
    (α : LineBundleCInfForm E k) (s : Finset ι) (f : ι → LineBundleCInfForm E k) :
    lbL2Inner g E k α (∑ a ∈ s, f a) = ∑ a ∈ s, lbL2Inner g E k α (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lbL2Inner_add_right, ih]

lemma lbL2Inner_conj_symm [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α β : LineBundleCInfForm E k) :
    star (lbL2Inner g E k β α) = lbL2Inner g E k α β := by
  by_cases hk : k ≤ 2 * d
  · rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk, ← manifoldIntegral_conj]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [cinfConjForm_inChart, lbInnerTopForm_inChart_of_mem g E hk β α i he hw hi,
        lbInnerTopForm_inChart_of_mem g E hk α β i he hw hi, conjAltForm_smul_complex]
      have hstar_real : star ((Real.exp (-E.weight i (e.symm w)) : ℝ) : ℂ) =
          (Real.exp (-E.weight i (e.symm w)) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hstar_real]; congr 1
      have h1 := altWedge_hodgeStar hk (g.kahlerForm.inChart e he w) (g.real e he w)
        (g.oneOne e he w) (g.pos e he hw) (β.inChart i e he w) (conjAltForm (α.inChart i e he w))
      have h2 := altWedge_hodgeStar hk (g.kahlerForm.inChart e he w) (g.real e he w)
        (g.oneOne e he w) (g.pos e he hw) (α.inChart i e he w) (conjAltForm (β.inChart i e he w))
      have hconj_in : star (altInner (g.kahlerForm.inChart e he w) k
            (β.inChart i e he w) (conjAltForm (α.inChart i e he w))) =
          altInner (g.kahlerForm.inChart e he w) k
            (α.inChart i e he w) (conjAltForm (β.inChart i e he w)) := by
        rw [altInner_symm _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
          (α.inChart i e he w) (conjAltForm (β.inChart i e he w))]
        dsimp only [altInner]; rw [star_mul', star_sum]
        have hfact : star ((k.factorial : ℂ)⁻¹) = (k.factorial : ℂ)⁻¹ := by simp
        rw [hfact]; congr 1
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [star_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        simp only [star_mul', conjAltForm_apply, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_conj]
      rw [h1, h2, conjAltForm_smul_complex, volForm_conj _ (g.real e he w), hconj_in]
    · rw [cinfConjForm_inChart, (lbInnerTopForm g E hk β α).zero_outside e he w hw,
        (lbInnerTopForm g E hk α β).zero_outside e he w hw]; ext v; simp
  · simp [lbL2Inner, hk]

theorem lbL2Inner_self_pos [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    {α : LineBundleCInfForm E k} (hα : α ≠ 0) :
    0 < (lbL2Inner g E k α α).re := by
  have hk : k ≤ 2 * d := by
    by_contra hlt; exact hα (LineBundleCInfForm.eq_zero_of_gt (by omega) α)
  rw [lbL2Inner_of_le g E hk]
  have heval : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M)
      (i : Fin E.numOpens) {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i),
      ((lbInnerTopForm g E hk α α).inChart e he w (stdRealBasis d)).re =
        Real.exp (-E.weight i (e.symm w)) *
          (altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
            (conjAltForm (α.inChart i e he w))).re *
          volVal (g.kahlerForm.inChart e he w) := by
    intro e he i w hw hi
    rw [lbInnerTopForm_inChart_of_mem g E hk α α i he hw hi,
      altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re,
      (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).1,
      zero_mul, sub_zero, mul_assoc]
    rfl
  have hnn : ∀ e he w, w ∈ e.target →
      0 ≤ ((lbInnerTopForm g E hk α α).inChart e he w (stdRealBasis d)).re := by
    intro e he w hw
    obtain ⟨i, hi⟩ := E.covers (e.symm w)
    rw [heval e he i hw hi]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).2.1)
      (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).2.le
  have hex : ∃ i e he w,
      w ∈ e.target ∧ e.symm w ∈ E.cover i ∧ α.inChart i e he w ≠ 0 := by
    by_contra hall; push Not at hall
    apply hα
    exact LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ hall i e he w hw hi
  obtain ⟨i₀, e₀, he₀, w₀, hw₀, hi₀, hne₀⟩ := hex
  have hpos₀ :
      0 < ((lbInnerTopForm g E hk α α).inChart e₀ he₀ w₀ (stdRealBasis d)).re := by
    rw [heval e₀ he₀ i₀ hw₀ hi₀]
    exact mul_pos (mul_pos (Real.exp_pos _)
      ((altInner_self_nonneg_and_pos _ (g.real e₀ he₀ w₀) (g.oneOne e₀ he₀ w₀)
        (g.pos e₀ he₀ hw₀) _).2.2 hne₀))
      (kahlerTwoForm_volume_pos _ (g.real e₀ he₀ w₀) (g.oneOne e₀ he₀ w₀)
        (g.pos e₀ he₀ hw₀)).2
  exact manifoldIntegral_pos_of_pos (lbInnerTopForm g E hk α α) hnn he₀ hw₀ hpos₀

lemma lbL2Inner_self_nonneg [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) : 0 ≤ (lbL2Inner g E k α α).re := by
  by_cases hα : α = 0
  · subst hα; simp
  · exact (lbL2Inner_self_pos g E hα).le

lemma lbL2Inner_self_eq_zero_iff [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) : lbL2Inner g E k α α = 0 ↔ α = 0 := by
  constructor
  · intro h0; by_contra hne
    have hpos := lbL2Inner_self_pos g E hne
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  · rintro rfl; exact lbL2Inner_zero_left g E 0

theorem lbL2Inner_bidegree_eq_zero [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) (hne : p₁ ≠ p₂)
    {α β : LineBundleCInfForm E k}
    (hα : α ∈ LineBundleBidegreeForms E k p₁)
    (hβ : β ∈ LineBundleBidegreeForms E k p₂) :
    lbL2Inner g E k α β = 0 := by
  by_cases hk : k ≤ 2 * d
  · by_cases hbound : p₁ ≤ d ∧ k - p₁ ≤ d ∧ p₂ ≤ d ∧ k - p₂ ≤ d
    · rw [lbL2Inner_of_le g E hk]
      have htop0 : lbInnerTopForm g E hk α β = 0 := by
        apply CInfDifferentialForm.ext; intro e he w
        by_cases hw : w ∈ e.target
        · obtain ⟨i, hi⟩ := E.covers (e.symm w)
          rw [lbInnerTopForm_inChart_of_mem g E hk α β i he hw hi]
          have hαp : pointwiseBidegreeProj d k p₁ (α.inChart i e he w) = α.inChart i e he w :=
            congrArg (fun γ ↦ γ.inChart i e he w) (mem_lbBidegreeForms_iff.mp hα)
          have hβp : pointwiseBidegreeProj d k p₂ (β.inChart i e he w) = β.inChart i e he w :=
            congrArg (fun γ ↦ γ.inChart i e he w) (mem_lbBidegreeForms_iff.mp hβ)
          have hβconj : pointwiseBidegreeProj d k (k - p₂) (conjAltForm (β.inChart i e he w)) =
              conjAltForm (β.inChart i e he w) := by
            rw [pointwiseBidegreeProj_eq_self_iff (Nat.sub_le k p₂)]
            have hβz := (pointwiseBidegreeProj_eq_self_iff hp₂ _).mp hβp
            intro z v
            rw [conjAltForm_apply, conjAltForm_apply, hβz z v, Nat.sub_sub_self hp₂]
            simp only [star_mul', star_pow, star_star]; ring
          have hstar : pointwiseBidegreeProj d (2 * d - k) (d - p₂)
              (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (β.inChart i e he w))) =
              altHodgeStar hk (g.kahlerForm.inChart e he w)
                (conjAltForm (β.inChart i e he w)) := by
            rw [pointwiseBidegreeProj_eq_self_iff (by omega : d - p₂ ≤ 2 * d - k)]
            have hcz := (pointwiseBidegreeProj_eq_self_iff (Nat.sub_le k p₂) _).mp hβconj
            intro z v
            have hsub1 : d - (k - (k - p₂)) = d - p₂ := by omega
            have hsub2 : 2 * d - k - (d - p₂) = d - (k - p₂) := by omega
            rw [hsub2]
            simpa [hsub1] using altHodgeStar_bidegree_z_smul hk (Nat.sub_le k p₂)
              (by omega) (by omega) (g.kahlerForm.inChart e he w) (g.real e he w)
              (g.oneOne e he w) (g.pos e he hw) (conjAltForm (β.inChart i e he w)) hcz z v
          have hwedge : pointwiseBidegreeProj d (k + (2 * d - k)) (p₁ + (d - p₂))
              (altWedge (α.inChart i e he w)
                (altHodgeStar hk (g.kahlerForm.inChart e he w)
                  (conjAltForm (β.inChart i e he w)))) =
              altWedge (α.inChart i e he w)
                (altHodgeStar hk (g.kahlerForm.inChart e he w)
                  (conjAltForm (β.inChart i e he w))) := by
            rw [pointwiseBidegreeProj_eq_self_iff (by omega)]
            have hαz := (pointwiseBidegreeProj_eq_self_iff hp₁ _).mp hαp
            have hsz := (pointwiseBidegreeProj_eq_self_iff (by omega : d - p₂ ≤ 2 * d - k) _).mp
              hstar
            have hden : ((k.factorial * (2 * d - k).factorial : ℕ) : ℂ) ≠ 0 := by
              exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k)
                (Nat.factorial_ne_zero (2 * d - k))
            intro z v
            apply mul_left_cancel₀ hden
            rw [altWedge_eq_perm_sum, ← mul_assoc,
              mul_comm ((k.factorial * (2 * d - k).factorial : ℕ) : ℂ), mul_assoc,
              altWedge_eq_perm_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [hαz z (fun a ↦ v (τ (Fin.castAdd (2 * d - k) a))),
              hsz z (fun b ↦ v (τ (Fin.natAdd k b)))]
            have hexp :
                k + (2 * d - k) - (p₁ + (d - p₂)) = (k - p₁) + (2 * d - k - (d - p₂)) := by
              omega
            rw [hexp, pow_add, pow_add]; simp only [zsmul_eq_mul]; ring
          have hgt : d < p₁ + (d - p₂) ∨ d < k + (2 * d - k) - (p₁ + (d - p₂)) := by omega
          have hzero := pointwiseBidegreeProj_eq_zero_of_gt hgt
            (altWedge (α.inChart i e he w)
              (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (β.inChart i e he w))))
          rw [hwedge] at hzero
          rw [hzero, map_zero, smul_zero]; rfl
        · rw [(lbInnerTopForm g E hk α β).zero_outside e he w hw]; rfl
      rw [htop0, map_zero]
    · have hcases : (d < p₁ ∨ d < k - p₁) ∨ (d < p₂ ∨ d < k - p₂) := by omega
      rcases hcases with h1 | h2
      · rw [lbBidegreeForms_eq_bot_of_gt h1, Submodule.mem_bot] at hα
        rw [hα, lbL2Inner_zero_left]
      · rw [lbBidegreeForms_eq_bot_of_gt h2, Submodule.mem_bot] at hβ
        rw [hβ, lbL2Inner_zero_right]
  · simp [lbL2Inner, hk]

open Classical in
/-- **Localization to a Global `C^∞` Form (`lbSmulToGlobal`)**: multiplying the `i`-th local
component of `α : LineBundleCInfForm E k` by a smooth real function `ρ : M → ℝ` whose
topological support lies inside `E.cover i` produces a global `CInfDifferentialForm d M k`! -/
def lbSmulToGlobal (E : HermHolLineBundle d M) (k : ℕ) (i : Fin E.numOpens)
    (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    LineBundleCInfForm E k →ₗ[ℂ] CInfDifferentialForm d M k where
  toFun α :=
    { inChart := fun e he w ↦
        if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • α.inChart i e he w
        else 0
      zero_outside := fun e _ w hw ↦ by
        have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover i) := fun h ↦ hw h.1
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      contDiffOn := fun e he w hw ↦ by
        by_cases hi : e.symm w ∈ E.cover i
        · let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
          have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
          have hcd :
              ContDiffOn ℝ ∞ (fun y ↦ (ρ (e.symm y) : ℂ) • α.inChart i e he y) Vi :=
            ContDiffOn.smul (𝕜 := ℝ)
              (Complex.ofRealCLM.contDiff.comp_contDiffOn
                ((hρ e he).mono Set.inter_subset_left))
              (α.contDiffOn i e he)
          have hev : (fun y ↦ if y ∈ e.target ∧ e.symm y ∈ E.cover i then
                (ρ (e.symm y) : ℂ) • α.inChart i e he y else 0) =ᶠ[𝓝 w]
              fun y ↦ (ρ (e.symm y) : ℂ) • α.inChart i e he y := by
            filter_upwards [hVi_open.mem_nhds ⟨hw, hi⟩] with y hy
            have hy1 : y ∈ e.target := hy.1
            have hy2 : e.symm y ∈ E.cover i := hy.2
            simp only [hy1, hy2, and_self, ↓reduceIte]
          exact ((hcd.contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).congr_of_eventuallyEq
            hev).contDiffWithinAt
        · have hnotK : e.symm w ∉ tsupport ρ := fun h ↦ hi (hρ_sub h)
          let U_w : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (tsupport ρ)ᶜ
          have hUw_open : IsOpen U_w :=
            e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
          have hev0 : (fun y ↦ if y ∈ e.target ∧ e.symm y ∈ E.cover i then
                (ρ (e.symm y) : ℂ) • α.inChart i e he y else 0) =ᶠ[𝓝 w] 0 := by
            filter_upwards [hUw_open.mem_nhds ⟨hw, hnotK⟩] with y hy
            have hρ0 : ρ (e.symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
            split_ifs <;> simp [hρ0]
          exact ((contDiffAt_const
            (c := (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
            hev0).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        by_cases hi : e₁.symm w ∈ E.cover i
        · have h1a : w ∈ e₁.target := hw.1
          have h2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
          simp only [h1a, hi, h2a, and_self, ↓reduceIte, hpt]
          ext v
          change (ρ (e₁.symm w) : ℂ) *
              ((α.inChart i e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
                (fderiv ℝ (e₁.symm.trans e₂) w) v) =
            (ρ (e₁.symm w) : ℂ) * (α.inChart i e₁ he₁ w v)
          rw [α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
        · have h2b : e₂.symm ((e₁.symm.trans e₂) w) ∉ E.cover i := fun h ↦ hi (hpt ▸ h)
          simp only [hi, h2b, and_false, ↓reduceIte]; ext v; rfl }
  map_add' α β := CInfDifferentialForm.ext fun e he w ↦ by
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • (α.inChart i e he w + β.inChart i e he w) else 0) =
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0) +
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • β.inChart i e he w else 0)
    by_cases h : w ∈ e.target ∧ e.symm w ∈ E.cover i
    · simp only [h.1, h.2, and_self, ↓reduceIte, smul_add]
    · simp only [h, ↓reduceIte, add_zero]
  map_smul' c α := CInfDifferentialForm.ext fun e he w ↦ by
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • (c • α.inChart i e he w) else 0) =
      c • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0)
    by_cases h : w ∈ e.target ∧ e.symm w ∈ E.cover i
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      exact smul_comm (ρ (e.symm w) : ℂ) c (α.inChart i e he w)
    · simp only [h, ↓reduceIte, smul_zero]

open Classical in
lemma lbSmulToGlobal_inChart_of_mem {E : HermHolLineBundle d M} {k : ℕ} (i : Fin E.numOpens)
    {ρ : M → ℝ}
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) (α : LineBundleCInfForm E k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbSmulToGlobal E k i ρ hρ hρ_sub α).inChart e he w =
      (ρ (e.symm w) : ℂ) • α.inChart i e he w := by
  dsimp only [lbSmulToGlobal, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, hi, and_self, ↓reduceIte]

open Classical in
lemma lbSmulToGlobal_inChart_eq_zero_of_notMem {E : HermHolLineBundle d M} {k : ℕ}
    (i : Fin E.numOpens) {ρ : M → ℝ}
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) (α : LineBundleCInfForm E k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hnot : e.symm w ∉ tsupport ρ) :
    (lbSmulToGlobal E k i ρ hρ hρ_sub α).inChart e he w = 0 := by
  have hρ0 : ρ (e.symm w) = 0 := image_eq_zero_of_notMem_tsupport hnot
  dsimp only [lbSmulToGlobal, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [hρ0]

open Classical in
/-- **Extension of a Global `C^∞` Form Supported Inside `E.cover i` to `LineBundleCInfForm`**! -/
def globalToLbOfSupport (E : HermHolLineBundle d M) (k : ℕ) (i : Fin E.numOpens)
    (K : Set M) (hK_cl : IsClosed K) (hK_sub : K ⊆ (E.cover i : Set M))
    (η : CInfDifferentialForm d M k)
    (hη_supp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → η.inChart e he w = 0) :
    LineBundleCInfForm E k where
  inChart j e he w :=
    if w ∈ e.target ∧ e.symm w ∈ E.cover j ∧ e.symm w ∈ E.cover i then
      E.trans j i (e.symm w) • η.inChart e he w
    else 0
  zero_outside j e he w hw := by
    have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover j ∧ e.symm w ∈ E.cover i) := by
      rcases hw with h | h <;> intro hmem <;> exact h (by tauto)
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  contDiffOn j e he w hw := by
    by_cases hi : e.symm w ∈ E.cover i
    · let Vij : Set (Fin d → ℂ) :=
        e.target ∩ e.symm ⁻¹' ((E.cover j : Set M) ∩ (E.cover i : Set M))
      have hVij_open : IsOpen Vij :=
        e.isOpen_inter_preimage_symm ((E.cover j).isOpen.inter (E.cover i).isOpen)
      have hcd : ContDiffOn ℝ ∞ (fun y ↦ E.trans j i (e.symm y) • η.inChart e he y) Vij :=
        ContDiffOn.smul (𝕜 := ℝ) ((E.trans_hol j i e he).restrict_scalars ℝ)
          ((η.contDiffOn e he).mono Set.inter_subset_left)
      have hev : (fun y ↦
            if y ∈ e.target ∧ e.symm y ∈ E.cover j ∧ e.symm y ∈ E.cover i then
              E.trans j i (e.symm y) • η.inChart e he y else 0) =ᶠ[𝓝 w]
          fun y ↦ E.trans j i (e.symm y) • η.inChart e he y := by
        filter_upwards [hVij_open.mem_nhds ⟨hw.1, hw.2, hi⟩] with y hy
        have hy1 : y ∈ e.target := hy.1
        have hy2 : e.symm y ∈ E.cover j := hy.2.1
        have hy3 : e.symm y ∈ E.cover i := hy.2.2
        simp only [hy1, hy2, hy3, and_self, ↓reduceIte]
      exact ((hcd.contDiffAt (hVij_open.mem_nhds ⟨hw.1, hw.2, hi⟩)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hnotK : e.symm w ∉ K := fun h ↦ hi (hK_sub h)
      let U_w : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' Kᶜ
      have hUw_open : IsOpen U_w := e.isOpen_inter_preimage_symm hK_cl.isOpen_compl
      have hev0 : (fun y ↦
            if y ∈ e.target ∧ e.symm y ∈ E.cover j ∧ e.symm y ∈ E.cover i then
              E.trans j i (e.symm y) • η.inChart e he y else 0) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hUw_open.mem_nhds ⟨hw.1, hnotK⟩] with y hy
        split_ifs with h
        · rw [hη_supp e he y hy.1 hy.2, smul_zero]; rfl
        · rfl
      exact ((contDiffAt_const
        (c := (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
        hev0).contDiffWithinAt
  pullback_compat j e₁ he₁ e₂ he₂ w hw hj := by
    have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    by_cases hi : e₁.symm w ∈ E.cover i
    · have h1a : w ∈ e₁.target := hw.1
      have h2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
      simp only [h1a, hj, hi, h2a, and_self, ↓reduceIte, hpt]
      ext v
      change E.trans j i (e₁.symm w) *
          ((η.inChart e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
            (fderiv ℝ (e₁.symm.trans e₂) w) v) =
        E.trans j i (e₁.symm w) * (η.inChart e₁ he₁ w v)
      rw [η.pullback_compat e₁ he₁ e₂ he₂ w hw]
    · have h2c : e₂.symm ((e₁.symm.trans e₂) w) ∉ E.cover i := fun h ↦ hi (hpt ▸ h)
      simp only [hi, h2c, and_false, ↓reduceIte]; ext v; rfl
  bundle_compat j₁ j₂ e he w hw hj₁ hj₂ := by
    by_cases hi : e.symm w ∈ E.cover i
    · simp only [hw, hj₁, hj₂, hi, and_self, ↓reduceIte, smul_smul,
        E.trans_cocycle j₁ j₂ i hj₁ hj₂ hi]
    · simp only [hi, and_false, ↓reduceIte, smul_zero]

open Classical in
lemma globalToLbOfSupport_inChart_self (E : HermHolLineBundle d M) (k : ℕ) (i : Fin E.numOpens)
    (K : Set M) (hK_cl : IsClosed K) (hK_sub : K ⊆ (E.cover i : Set M))
    (η : CInfDifferentialForm d M k)
    (hη_supp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → η.inChart e he w = 0)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (globalToLbOfSupport E k i K hK_cl hK_sub η hη_supp).inChart i e he w =
      η.inChart e he w := by
  dsimp only [globalToLbOfSupport]
  simp only [hw, hi, and_self, ↓reduceIte, E.trans_self i hi, one_smul]

/-- Smooth cutoff bump `η : M → ℝ` supported inside an open set `U` and identically `1` on an
open neighborhood of a compact set `K ⊆ U` (constructed from a finite sum of `chartBumpToManifold`
bumps on compact Hausdorff `M`). -/
theorem exists_smooth_cutoff_one_on_compact [CompactSpace M] [T2Space M]
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (η : M → ℝ),
      (∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (η ∘ e.symm) e.target) ∧
      tsupport η ⊆ U ∧
      ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, η x = 1 := by
  classical
  -- Step 1: Cover `K` by finitely many small chart bumps supported inside `U`:
  have hpt : ∀ p ∈ K, ∃ (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (_he : e ∈ atlas (Fin d → ℂ) M) (x₀ : EucSpace (2 * d)) (r : ℝ) (_hr : 0 < r),
      p ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) ∧
      Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target ∧
      e.symm '' (eucRealCoordEquiv d '' Metric.closedBall x₀ r) ⊆ U := by
    intro p hp
    let e := chartAt (Fin d → ℂ) p
    have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    let x₀ : EucSpace (2 * d) := (eucRealCoordEquiv d).symm (e p)
    have hopen : IsOpen ((eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' U)) :=
      (e.isOpen_inter_preimage_symm hU).preimage (eucRealCoordEquiv d).continuous
    have hx₀ : x₀ ∈ (eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' U) := by
      have hsrc : p ∈ e.source := mem_chart_source _ _
      have heq : eucRealCoordEquiv d x₀ = e p := (eucRealCoordEquiv d).apply_symm_apply _
      refine ⟨?_, ?_⟩
      · rw [heq]; exact e.map_source hsrc
      · change e.symm (eucRealCoordEquiv d x₀) ∈ U
        rw [heq, e.left_inv hsrc]; exact hKU hp
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    refine ⟨e, he, x₀, R / 2, by positivity, ?_, ?_, ?_⟩
    · refine ⟨e p, ⟨x₀, Metric.mem_ball_self (by positivity),
        (eucRealCoordEquiv d).apply_symm_apply _⟩, e.left_inv (mem_chart_source _ _)⟩
    · intro x hx
      exact (hR_sub (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)).1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hR_sub (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)).2
  let openBallOf : (p : K) → Set M := fun p ↦
    let h := hpt p.val p.prop
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2))
  have hopen_ball : ∀ p : K, IsOpen (openBallOf p) := fun p ↦ by
    let h := hpt p.val p.prop
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    let hr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hball_sub : eucRealCoordEquiv d '' Metric.ball x₀ (r / 2) ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
    have hEq :
        openBallOf p = e.source ∩ e ⁻¹' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.map_target (hball_sub hw), by
          change e (e.symm w) ∈ eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)
          rw [e.right_inv (hball_sub hw)]; exact hw⟩
      · rintro ⟨hy, hwy⟩; exact ⟨e y, hwy, e.left_inv hy⟩
    rw [hEq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source
      ((eucRealCoordEquiv d).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover openBallOf hopen_ball
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩,
      (hpt p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩)
  -- Sum of smooth bumps `S(x) = ∑ p ∈ t, b_p(x)` satisfies `S ≥ 1` on `V`, `tsupport S ⊆ U`!
  -- Compose with a smooth 1D cutoff `φ : ℝ → ℝ` with `φ = 0` near `0`, `φ = 1` on `[1/2, ∞)`.
  let b : K → M → ℝ := fun p ↦
    let h := hpt p.val p.prop
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    let hr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    chartBumpToManifold e x₀ (r_in := r / 2) (r_out := 3 * r / 4) (by positivity) (by linarith)
  have hb_cd : ∀ p : K, ∀ e', e' ∈ atlas (Fin d → ℂ) M →
      ContDiffOn ℝ ∞ (b p ∘ e'.symm) e'.target := fun p ↦ by
    let h := hpt p.val p.prop
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    exact (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).1
  have hb_supp : ∀ p : K, tsupport (b p) ⊆ U := fun p ↦ by
    let h := hpt p.val p.prop
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hUsub := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hsub1 := (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).2.1
    refine hsub1.trans ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hUsub ⟨_, ⟨x, Metric.ball_subset_closedBall hx, rfl⟩, rfl⟩
  have hb_nn : ∀ (p : K) (x : M), 0 ≤ b p x := fun p x ↦ by
    dsimp only [b, chartBumpToManifold]
    split_ifs
    · exact ContDiffBump.nonneg _
    · exact le_rfl
  have hb_one : ∀ (p : K), ∀ x ∈ openBallOf p, b p x = 1 := fun p x hx ↦ by
    let h := hpt p.val p.prop
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have h1 := (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).2.2
    rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact h1 _ ⟨_, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, rfl⟩
  let S : M → ℝ := fun x ↦ ∑ p ∈ t, b p x
  let ψ1D : ℝ → ℝ := fun s ↦ 1 -
    (⟨(1 : ℝ) / 4, (3 : ℝ) / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) s
  have hψ1D_cd : ContDiff ℝ ∞ ψ1D := contDiff_const.sub (ContDiffBump.contDiff _)
  let η : M → ℝ := fun x ↦ ψ1D (S x)
  have hS_cd :
      ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (S ∘ e'.symm) e'.target :=
    fun e' he' ↦ ContDiffOn.sum fun p _ ↦ hb_cd p e' he'
  refine ⟨η, fun e' he' ↦ hψ1D_cd.comp_contDiffOn (hS_cd e' he'), ?_,
    ⋃ p ∈ t, openBallOf p, isOpen_biUnion fun p _ ↦ hopen_ball p, ht_cov, ?_⟩
  · -- `tsupport η ⊆ ⋃ p ∈ t, tsupport (b p) ⊆ U`:
    have hcl_U : IsClosed (⋃ p ∈ t, tsupport (b p)) :=
      t.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hsub_S : Function.support η ⊆ ⋃ p ∈ t, tsupport (b p) := by
      intro x hx
      by_contra hnot
      have hS0 : S x = 0 := Finset.sum_eq_zero fun p hp ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hnot (Set.mem_iUnion₂.mpr ⟨p, hp, hmem⟩)
      have hη0 : η x = 0 := by
        dsimp only [η, ψ1D]; rw [hS0]
        have h1 :
            (⟨(1 : ℝ) / 4, (3 : ℝ) / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) 0 =
            1 := ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
        linarith
      exact hx hη0
    exact (closure_minimal hsub_S hcl_U).trans (Set.iUnion₂_subset fun p _ ↦ hb_supp p)
  · intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨p₀, hp₀t, hxp₀⟩ := hx
    have hSge : 1 ≤ S x := by
      calc (1 : ℝ) = b p₀ x := (hb_one p₀ x hxp₀).symm
        _ ≤ ∑ p ∈ t, b p x := Finset.single_le_sum (fun p _ ↦ hb_nn p x) hp₀t
    have hb0 :
        (⟨(1 : ℝ) / 4, (3 : ℝ) / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))
          (S x) = 0 := ContDiffBump.zero_of_le_dist _ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
    dsimp only [η, ψ1D]; rw [hb0, sub_zero]

/-- **Finite Smooth Partition of Unity Subordinate to an Open Cover `E.cover`** on compact
Hausdorff `M`! -/
theorem exists_subordinate_partition_of_unity [CompactSpace M] [T2Space M]
    (E : HermHolLineBundle d M) :
    ∃ (ρ : Fin E.numOpens → M → ℝ),
      (∀ i e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ i ∘ e.symm) e.target) ∧
      (∀ i, tsupport (ρ i) ⊆ (E.cover i : Set M)) ∧
      (∀ i x, 0 ≤ ρ i x) ∧
      (∀ x, ∑ i : Fin E.numOpens, ρ i x = 1) := by
  classical
  -- Cover `M` by finitely many chart bumps `b_p` each supported inside some `E.cover (idx p)`:
  have hpt : ∀ p : M, ∃ (idx : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (_he : e ∈ atlas (Fin d → ℂ) M) (x₀ : EucSpace (2 * d)) (r : ℝ) (_hr : 0 < r),
      p ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) ∧
      Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target ∧
      e.symm '' (eucRealCoordEquiv d '' Metric.closedBall x₀ r) ⊆ (E.cover idx : Set M) := by
    intro p
    obtain ⟨idx, hidx⟩ := E.covers p
    let e := chartAt (Fin d → ℂ) p
    have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    let x₀ : EucSpace (2 * d) := (eucRealCoordEquiv d).symm (e p)
    have hopen : IsOpen
        ((eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' (E.cover idx : Set M))) :=
      (e.isOpen_inter_preimage_symm (E.cover idx).isOpen).preimage
        (eucRealCoordEquiv d).continuous
    have hx₀ :
        x₀ ∈ (eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' (E.cover idx : Set M)) := by
      have hsrc : p ∈ e.source := mem_chart_source _ _
      have heq : eucRealCoordEquiv d x₀ = e p := (eucRealCoordEquiv d).apply_symm_apply _
      refine ⟨?_, ?_⟩
      · rw [heq]; exact e.map_source hsrc
      · change e.symm (eucRealCoordEquiv d x₀) ∈ E.cover idx
        rw [heq, e.left_inv hsrc]; exact hidx
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    refine ⟨idx, e, he, x₀, R / 2, by positivity, ?_, ?_, ?_⟩
    · refine ⟨e p, ⟨x₀, Metric.mem_ball_self (by positivity),
        (eucRealCoordEquiv d).apply_symm_apply _⟩, e.left_inv (mem_chart_source _ _)⟩
    · intro x hx
      exact (hR_sub (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)).1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hR_sub (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)).2
  let idxOf : M → Fin E.numOpens := fun p ↦ (hpt p).choose
  let openBallOf : M → Set M := fun p ↦
    let h := (hpt p).choose_spec
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2))
  have hopen_ball : ∀ p : M, IsOpen (openBallOf p) := fun p ↦ by
    let h := (hpt p).choose_spec
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    let hr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hball_sub : eucRealCoordEquiv d '' Metric.ball x₀ (r / 2) ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
    have hEq :
        openBallOf p = e.source ∩ e ⁻¹' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.map_target (hball_sub hw), by
          change e (e.symm w) ∈ eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)
          rw [e.right_inv (hball_sub hw)]; exact hw⟩
      · rintro ⟨hy, hwy⟩; exact ⟨e y, hwy, e.left_inv hy⟩
    rw [hEq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source
      ((eucRealCoordEquiv d).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover openBallOf hopen_ball
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p,
      (hpt p).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩)
  let b : M → M → ℝ := fun p ↦
    let h := (hpt p).choose_spec
    let e := h.choose; let x₀ := h.choose_spec.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose_spec.choose
    let hr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    chartBumpToManifold e x₀ (r_in := r / 2) (r_out := 3 * r / 4) (by positivity) (by linarith)
  have hb_cd : ∀ p : M, ∀ e', e' ∈ atlas (Fin d → ℂ) M →
      ContDiffOn ℝ ∞ (b p ∘ e'.symm) e'.target := fun p ↦ by
    let h := (hpt p).choose_spec
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    exact (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).1
  have hb_supp : ∀ p : M, tsupport (b p) ⊆ (E.cover (idxOf p) : Set M) := fun p ↦ by
    let h := (hpt p).choose_spec
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hUsub := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hsub1 := (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).2.1
    refine hsub1.trans ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hUsub ⟨_, ⟨x, Metric.ball_subset_closedBall hx, rfl⟩, rfl⟩
  have hb_nn : ∀ p x : M, 0 ≤ b p x := fun p x ↦ by
    dsimp only [b, chartBumpToManifold]; split_ifs
    · exact ContDiffBump.nonneg _
    · exact le_rfl
  have hb_one : ∀ p : M, ∀ x ∈ openBallOf p, b p x = 1 := fun p x hx ↦ by
    let h := (hpt p).choose_spec
    let r := h.choose_spec.choose_spec.choose_spec.choose
    have hcb := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hr : 0 < r := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have h1 := (chartBumpToManifold_props h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
      (by positivity) (by linarith) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)).2.2
    rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact h1 _ ⟨_, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, rfl⟩
  let S : M → ℝ := fun x ↦ ∑ p ∈ t, b p x
  have hS_pos : ∀ x : M, 0 < S x := fun x ↦ by
    have hx := ht_cov (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨p₀, hp₀t, hxp₀⟩ := hx
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = b p₀ x := (hb_one p₀ x hxp₀).symm
      _ ≤ ∑ p ∈ t, b p x := Finset.single_le_sum (fun p _ ↦ hb_nn p x) hp₀t
  let num : Fin E.numOpens → M → ℝ :=
    fun i x ↦ ∑ p ∈ t.filter (fun p ↦ idxOf p = i), b p x
  let ρ : Fin E.numOpens → M → ℝ := fun i x ↦ num i x / S x
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro i e' he'
    have hnum_cd : ContDiffOn ℝ ∞ (num i ∘ e'.symm) e'.target :=
      ContDiffOn.sum fun p _ ↦ hb_cd p e' he'
    have hS_cd : ContDiffOn ℝ ∞ (S ∘ e'.symm) e'.target :=
      ContDiffOn.sum fun p _ ↦ hb_cd p e' he'
    exact hnum_cd.div hS_cd fun w _ ↦ (hS_pos (e'.symm w)).ne'
  · intro i
    have hcl : IsClosed (⋃ p ∈ t.filter (fun p ↦ idxOf p = i), tsupport (b p)) :=
      (t.filter (fun p ↦ idxOf p = i)).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hsub : Function.support (ρ i) ⊆
        ⋃ p ∈ t.filter (fun p ↦ idxOf p = i), tsupport (b p) := by
      intro x hx
      by_contra hnot
      have h0 : num i x = 0 := Finset.sum_eq_zero fun p hp ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hnot (Set.mem_iUnion₂.mpr ⟨p, hp, hmem⟩)
      exact hx (by simp [ρ, h0])
    refine (closure_minimal hsub hcl).trans (Set.iUnion₂_subset fun p hp ↦ ?_)
    have heq : idxOf p = i := (Finset.mem_filter.mp hp).2
    rw [← heq]; exact hb_supp p
  · intro i x
    exact div_nonneg (Finset.sum_nonneg fun p _ ↦ hb_nn p x) (hS_pos x).le
  · intro x
    dsimp only [ρ, num]
    rw [← Finset.sum_div]
    have hsum_eq :
        ∑ i : Fin E.numOpens, ∑ p ∈ t.filter (fun p ↦ idxOf p = i), b p x = S x :=
      Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := idxOf)
        (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ b p x)
    rw [hsum_eq, div_self (hS_pos x).ne']

/-- Explicit finite holomorphic chart cover of compact `M`, used to build the anticanonical
line bundle `K_M⁻¹` with directly exposed charts `chart a` for extracting holomorphic
sections! -/
structure FiniteHolomorphicChartCover (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] where
  count : ℕ
  chart : Fin count → OpenPartialHomeomorph M (Fin d → ℂ)
  chart_mem : ∀ a, chart a ∈ atlas (Fin d → ℂ) M
  covers : ∀ x : M, ∃ a, x ∈ (chart a).source

theorem exists_finiteHolomorphicChartCover (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [CompactSpace M] : Nonempty (FiniteHolomorphicChartCover d M) := by
  classical
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (chartAt (Fin d → ℂ) p).source)
    (fun p ↦ (chartAt (Fin d → ℂ) p).open_source)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source (Fin d → ℂ) x⟩)
  let eS : Fin S.card ≃ S := S.equivFin.symm
  exact ⟨{
    count := S.card
    chart := fun a ↦ chartAt (Fin d → ℂ) (eS a).val
    chart_mem := fun _ ↦ chart_mem_atlas _ _
    covers := fun x ↦ by
      obtain ⟨p, hpS, hxp⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
      exact ⟨eS.symm ⟨p, hpS⟩, by simpa using hxp⟩ }⟩

/-- Explicit anticanonical bundle `K_M⁻¹` over a `FiniteHolomorphicChartCover d M` with exposed
charts `cov.chart a`, transition `g_{ab}(x) = det_ℂ D(c_a ∘ c_b⁻¹)(c_b x)`, and weight
`φ_a(x) = -log(vol_g(c_a x)(stdRealBasis d))`. -/
def anticanonicalOfCover (g : KahlerManifoldMetric d M)
    (cov : FiniteHolomorphicChartCover d M) : HermHolLineBundle d M := by
  classical
  have htr_hol : ∀ (e₁ e₂ : OpenPartialHomeomorph M (Fin d → ℂ)),
      e₁ ∈ atlas (Fin d → ℂ) M → e₂ ∈ atlas (Fin d → ℂ) M →
      ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    intro e₁ e₂ he₁ he₂ z hz
    have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
      ⟨by simpa using hz, ⟨z, rfl⟩⟩
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id, Set.inter_univ] using hmem
  have hdet_cdC : ∀ (U : Set (Fin d → ℂ))
      (F : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)),
      ContDiffOn ℂ ∞ F U → ContDiffOn ℂ ∞ (fun w ↦ LinearMap.det (F w).toLinearMap) U := by
    intro U F hF
    let b := Pi.basisFun ℂ (Fin d)
    have hEq : (fun w ↦ LinearMap.det (F w).toLinearMap) = fun w ↦
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin d, F w (Pi.single a (1 : ℂ)) (σ a) := by
      funext w
      rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; congr 1
    rw [hEq]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun a _ ↦ ?_)
    exact ((ContinuousLinearMap.proj (R := ℂ) (σ a)).comp
      (ContinuousLinearMap.apply ℂ (Fin d → ℂ)
        (Pi.single a (1 : ℂ)))).contDiff.comp_contDiffOn hF
  exact
    { numOpens := cov.count
      cover := fun a ↦ ⟨(cov.chart a).source, (cov.chart a).open_source⟩
      covers := cov.covers
      trans := fun a b x ↦
        if x ∈ (cov.chart a).source ∩ (cov.chart b).source then
          LinearMap.det
            (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).toLinearMap
        else 1
      trans_hol := fun a b e he ↦ by
        let V : Set (Fin d → ℂ) :=
          e.target ∩ e.symm ⁻¹' ((cov.chart a).source ∩ (cov.chart b).source)
        have htr_ba : ContDiffOn ℂ ∞ ((cov.chart b).symm.trans (cov.chart a))
            ((cov.chart b).symm.trans (cov.chart a)).source :=
          (htr_hol (cov.chart b) (cov.chart a) (cov.chart_mem b) (cov.chart_mem a)).of_le (by simp)
        have hfd_ba : ContDiffOn ℂ ∞ (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)))
            ((cov.chart b).symm.trans (cov.chart a)).source :=
          (htr_ba.fderivWithin ((cov.chart b).symm.trans (cov.chart a)).open_source.uniqueDiffOn
            (by simp)).congr fun y hy ↦
            (fderivWithin_of_isOpen ((cov.chart b).symm.trans (cov.chart a)).open_source hy).symm
        have htr_eb : ContDiffOn ℂ ∞ (e.symm.trans (cov.chart b)) V :=
          ((htr_hol e (cov.chart b) he (cov.chart_mem b)).of_le (by simp)).mono
            fun _ hw ↦ ⟨hw.1, hw.2.2⟩
        have hmaps : Set.MapsTo (e.symm.trans (cov.chart b)) V
            ((cov.chart b).symm.trans (cov.chart a)).source :=
          fun w hw ↦ ⟨(cov.chart b).map_source hw.2.2, by
            change (cov.chart b).symm (cov.chart b (e.symm w)) ∈ (cov.chart a).source
            rw [(cov.chart b).left_inv hw.2.2]; exact hw.2.1⟩
        exact (hdet_cdC V _ (hfd_ba.comp htr_eb hmaps)).congr fun w hw ↦ by
          have hw2 : e.symm w ∈ (cov.chart a).source ∩ (cov.chart b).source := hw.2
          exact ite_eq_left_iff.mpr fun h ↦ absurd hw2 h
      trans_ne_zero := fun a b {x} ha hb ↦ by
        have ha' : x ∈ (cov.chart a).source := ha
        have hb' : x ∈ (cov.chart b).source := hb
        simp only [Set.mem_inter_iff, ha', hb', and_self, ↓reduceIte]
        have hmem : cov.chart b x ∈ ((cov.chart b).symm.trans (cov.chart a)).source :=
          ⟨(cov.chart b).map_source hb', by simpa [(cov.chart b).left_inv hb'] using ha'⟩
        have hpos := det_chartTransition_pos (cov.chart_mem b) (cov.chart_mem a) hmem
        have hdiffC :
            DifferentiableAt ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) :=
          ((htr_hol (cov.chart b) (cov.chart a) (cov.chart_mem b) (cov.chart_mem a)).contDiffAt
            (((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hmem)).differentiableAt
            (by simp)
        have hEq :
            (fderiv ℝ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).toLinearMap =
            (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
              (cov.chart b x)).toLinearMap.restrictScalars ℝ :=
          LinearMap.ext fun v ↦
            congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L v)
              (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
        rw [hEq, det_restrictScalars_complex] at hpos
        exact Complex.normSq_pos.mp hpos
      trans_self := fun a {x} ha ↦ by
        have ha' : x ∈ (cov.chart a).source := ha
        simp only [Set.mem_inter_iff, ha', and_self, ↓reduceIte]
        have hev : ((cov.chart a).symm.trans (cov.chart a)) =ᶠ[𝓝 (cov.chart a x)] id := by
          filter_upwards [(cov.chart a).open_target.mem_nhds ((cov.chart a).map_source ha')]
            with y hy
          exact (cov.chart a).right_inv hy
        rw [hev.fderiv_eq, fderiv_id]; exact LinearMap.det_id
      trans_cocycle := fun a b c {x} ha hb hc ↦ by
        have ha' : x ∈ (cov.chart a).source := ha
        have hb' : x ∈ (cov.chart b).source := hb
        have hc' : x ∈ (cov.chart c).source := hc
        simp only [Set.mem_inter_iff, ha', hb', hc', and_self, ↓reduceIte]
        have hcb : cov.chart c x ∈ ((cov.chart c).symm.trans (cov.chart b)).source :=
          ⟨(cov.chart c).map_source hc', by simpa [(cov.chart c).left_inv hc'] using hb'⟩
        have hba : cov.chart b x ∈ ((cov.chart b).symm.trans (cov.chart a)).source :=
          ⟨(cov.chart b).map_source hb', by simpa [(cov.chart b).left_inv hb'] using ha'⟩
        have hpt : ((cov.chart c).symm.trans (cov.chart b)) (cov.chart c x) = cov.chart b x := by
          change cov.chart b ((cov.chart c).symm (cov.chart c x)) = cov.chart b x
          rw [(cov.chart c).left_inv hc']
        have hd1 : DifferentiableAt ℂ ((cov.chart c).symm.trans (cov.chart b)) (cov.chart c x) :=
          ((htr_hol (cov.chart c) (cov.chart b) (cov.chart_mem c) (cov.chart_mem b)).contDiffAt
            (((cov.chart c).symm.trans (cov.chart b)).open_source.mem_nhds hcb)).differentiableAt
            (by simp)
        have hd2 : DifferentiableAt ℂ ((cov.chart b).symm.trans (cov.chart a))
            (((cov.chart c).symm.trans (cov.chart b)) (cov.chart c x)) := by
          rw [hpt]
          exact ((htr_hol (cov.chart b) (cov.chart a) (cov.chart_mem b)
            (cov.chart_mem a)).contDiffAt
            (((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hba)).differentiableAt
            (by simp)
        have hev : ((cov.chart c).symm.trans (cov.chart a)) =ᶠ[𝓝 (cov.chart c x)]
            ((cov.chart b).symm.trans (cov.chart a)) ∘
              ((cov.chart c).symm.trans (cov.chart b)) := by
          let W := ((cov.chart c).symm.trans (cov.chart b)).source ∩
            ((cov.chart c).symm.trans (cov.chart a)).source
          have hW_open : IsOpen W := ((cov.chart c).symm.trans (cov.chart b)).open_source.inter
            ((cov.chart c).symm.trans (cov.chart a)).open_source
          have hmemW : cov.chart c x ∈ W :=
            ⟨hcb, (cov.chart c).map_source hc', by simpa [(cov.chart c).left_inv hc'] using ha'⟩
          filter_upwards [hW_open.mem_nhds hmemW] with y hy
          have hyb : (cov.chart c).symm y ∈ (cov.chart b).source := hy.1.2
          change cov.chart a ((cov.chart c).symm y) =
            cov.chart a ((cov.chart b).symm (cov.chart b ((cov.chart c).symm y)))
          rw [(cov.chart b).left_inv hyb]
        have hfd : fderiv ℂ ((cov.chart c).symm.trans (cov.chart a)) (cov.chart c x) =
            (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).comp
              (fderiv ℂ ((cov.chart c).symm.trans (cov.chart b)) (cov.chart c x)) := by
          rw [hev.fderiv_eq, fderiv_comp (cov.chart c x) hd2 hd1, hpt]
        rw [hfd]; exact (LinearMap.det_comp _ _).symm
      weight := fun a x ↦
        if x ∈ (cov.chart a).source then
          -Real.log ((volForm (g.kahlerForm.inChart (cov.chart a) (cov.chart_mem a)
            (cov.chart a x)) (stdRealBasis d)).re)
        else 0
      weight_smooth := fun a e he ↦ by
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (cov.chart a).source
        have htr_ea : ContDiffOn ℝ ∞ (e.symm.trans (cov.chart a)) V :=
          ((htr_hol e (cov.chart a) he (cov.chart_mem a)).restrict_scalars ℝ).of_le (by simp)
        have hvol_cd : ContDiffOn ℝ ∞
            (fun y ↦ (volForm (g.kahlerForm.inChart (cov.chart a) (cov.chart_mem a) y)
              (stdRealBasis d)).re) (cov.chart a).target := by
          have hform : ContDiffOn ℝ ω
              (fun y ↦ volForm (g.kahlerForm.inChart (cov.chart a) (cov.chart_mem a) y))
              (cov.chart a).target := by
            have hEq : ∀ y ∈ (cov.chart a).target,
                volForm (g.kahlerForm.inChart (cov.chart a) (cov.chart_mem a) y) =
                (((d.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm d).inChart
                  (cov.chart a) (cov.chart_mem a) y := fun y hy ↦ by
              dsimp [volForm]
              rw [globalTwoFormPower_inChart_of_mem g.kahlerForm d (cov.chart a)
                (cov.chart_mem a) hy]
            exact ((((d.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm d).contDiffOn
              (cov.chart a) (cov.chart_mem a)).congr hEq
          exact ((Complex.reCLM.comp (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            (stdRealBasis d))).contDiff.comp_contDiffOn hform).of_le (by simp)
        exact (((hvol_cd.comp htr_ea fun _ hw ↦ (cov.chart a).map_source hw.2).log fun _ hw ↦
          (HermHolLineBundle.volForm_stdRealBasis_real_pos _ (g.real _ _ _) (g.oneOne _ _ _)
            (g.pos _ _ ((cov.chart a).map_source hw.2))).2.ne').neg).congr fun w hw ↦ by
          have hw2 : e.symm w ∈ (cov.chart a).source := hw.2
          exact ite_eq_left_iff.mpr fun h ↦ absurd hw2 h
      metric_compat := fun a b {x} ha hb ↦ by
        have ha' : x ∈ (cov.chart a).source := ha
        have hb' : x ∈ (cov.chart b).source := hb
        simp only [Set.mem_inter_iff, ha', hb', and_self, ↓reduceIte, neg_neg]
        have hpos_a := HermHolLineBundle.volForm_stdRealBasis_real_pos _
          (g.real (cov.chart a) (cov.chart_mem a) (cov.chart a x))
          (g.oneOne (cov.chart a) (cov.chart_mem a) (cov.chart a x))
          (g.pos (cov.chart a) (cov.chart_mem a) ((cov.chart a).map_source ha'))
        have hpos_b := HermHolLineBundle.volForm_stdRealBasis_real_pos _
          (g.real (cov.chart b) (cov.chart_mem b) (cov.chart b x))
          (g.oneOne (cov.chart b) (cov.chart_mem b) (cov.chart b x))
          (g.pos (cov.chart b) (cov.chart_mem b) ((cov.chart b).map_source hb'))
        rw [Real.exp_log hpos_a.2, Real.exp_log hpos_b.2]
        have hmem : cov.chart b x ∈ ((cov.chart b).symm.trans (cov.chart a)).source :=
          ⟨(cov.chart b).map_source hb', by simpa [(cov.chart b).left_inv hb'] using ha'⟩
        have hpt : ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) = cov.chart a x := by
          change cov.chart a ((cov.chart b).symm (cov.chart b x)) = cov.chart a x
          rw [(cov.chart b).left_inv hb']
        have hpb := g.kahlerForm.pullback_compat (cov.chart b) (cov.chart_mem b)
          (cov.chart a) (cov.chart_mem a) (cov.chart b x) hmem
        rw [hpt] at hpb
        have hvol_pb : volForm (g.kahlerForm.inChart (cov.chart b) (cov.chart_mem b)
              (cov.chart b x)) (stdRealBasis d) =
            ((LinearMap.det (fderiv ℝ ((cov.chart b).symm.trans (cov.chart a))
              (cov.chart b x)).toLinearMap : ℝ) : ℂ) *
              volForm (g.kahlerForm.inChart (cov.chart a) (cov.chart_mem a)
                (cov.chart a x)) (stdRealBasis d) := by
          rw [← hpb, volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          exact topAlt_compCLM_stdRealBasis _ _
        have hdiffC :
            DifferentiableAt ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) :=
          ((htr_hol (cov.chart b) (cov.chart a) (cov.chart_mem b) (cov.chart_mem a)).contDiffAt
            (((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hmem)).differentiableAt
            (by simp)
        have hdet_eq : LinearMap.det (fderiv ℝ ((cov.chart b).symm.trans (cov.chart a))
              (cov.chart b x)).toLinearMap =
            Complex.normSq (LinearMap.det (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
              (cov.chart b x)).toLinearMap) := by
          have hEq : (fderiv ℝ ((cov.chart b).symm.trans (cov.chart a))
                (cov.chart b x)).toLinearMap =
              (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
                (cov.chart b x)).toLinearMap.restrictScalars ℝ :=
            LinearMap.ext fun v ↦
              congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L v)
                (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
          rw [hEq, det_restrictScalars_complex]
        have hre := congrArg Complex.re hvol_pb
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdet_eq]
          at hre
        linarith }

/-- Standard complex basis vector tuple `fun r : Fin d ↦ Pi.single r (1 : ℂ)` on `ℂ^d`. -/
def stdComplexBasis (d : ℕ) : Fin d → (Fin d → ℂ) :=
  fun r ↦ Pi.single r (1 : ℂ)

/-- Any `(d, 0)`-form `η` on `ℂ^d` is `ℂ`-linear in every slot, hence scales by `det_ℂ A`
under pullback by any `ℂ`-linear map `A : ℂ^d →L[ℂ] ℂ^d`! -/
lemma topHolForm_compCLM_stdComplexBasis {n : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin n]→L[ℝ] ℂ)
    (hη : pointwiseBidegreeProj n n n η = η)
    (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    η (fun r ↦ A (stdComplexBasis n r)) =
      LinearMap.det A.toLinearMap * η (stdComplexBasis n) := by
  -- First prove `η` is `ℂ`-linear in every slot `j : Fin n`:
  have hslot_I : ∀ (v : Fin n → Fin n → ℂ) (j : Fin n),
      η (Function.update v j (Complex.I • v j)) = Complex.I * η v := by
    intro v j
    have hproj : η = pointwiseBidegreeProj n n n η := hη.symm
    have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
    have hη_slot : ∀ u : Fin n → Fin n → ℂ, η u = slotProjVal Finset.univ η u := fun u ↦ by
      have h1 := congrArg (fun f ↦ f u) hproj
      change η u =
        ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin n)), slotProjVal S η u at h1
      rw [hpow, Finset.sum_singleton] at h1
      exact h1
    rw [hη_slot, hη_slot, slotProjVal_update_smul]
    simp
  -- Build a `ℂ`-alternating map `ηC : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ` with the same `toFun`!
  let ηC : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ η v
      map_update_add' := @fun dec v i x y ↦ by
        obtain rfl : dec = instDecidableEqFin n := Subsingleton.elim _ _
        exact η.map_update_add v i x y
      map_update_smul' := @fun dec v i c x ↦ by
        obtain rfl : dec = instDecidableEqFin n := Subsingleton.elim _ _
        have hc : c • x = c.re • x + c.im • (Complex.I • x) := by
          ext m; change c * x m = (c.re : ℂ) * x m + (c.im : ℂ) * (Complex.I * x m)
          conv_lhs => rw [(Complex.re_add_im c).symm]
          ring
        have hupd_I : Function.update v i (Complex.I • x) =
            Function.update (Function.update v i x) i (Complex.I • Function.update v i x i) := by
          simp
        rw [hc, η.map_update_add, η.map_update_smul, η.map_update_smul, hupd_I, hslot_I]
        simp only [Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        conv_rhs => rw [(Complex.re_add_im c).symm]
        ring
      map_eq_zero_of_eq' := fun v i j hij hne ↦ η.map_eq_zero_of_eq v hij hne }
  -- Expand `ηC (A ∘ b)` in the standard basis `b = Pi.basisFun ℂ (Fin n)`:
  classical
  let b := Pi.basisFun ℂ (Fin n)
  have hb : ∀ r : Fin n, b r = stdComplexBasis n r := fun r ↦ Pi.basisFun_apply ℂ (Fin n) r
  have hvec : (fun r ↦ A (stdComplexBasis n r)) =
      fun r ↦ ∑ s : Fin n, A (b r) s • b s := by
    funext r; rw [← hb r]; exact (b.sum_repr (A (b r))).symm
  change ηC (fun r ↦ A (stdComplexBasis n r)) =
    LinearMap.det A.toLinearMap * ηC (stdComplexBasis n)
  rw [hvec]
  change ηC.toMultilinearMap (fun r ↦ ∑ s : Fin n, A (b r) s • b s) = _
  rw [ηC.toMultilinearMap.map_sum_finset]
  have hterm : ∀ t : Fin n → Fin n,
      ηC.toMultilinearMap (fun r ↦ A (b r) (t r) • b (t r)) =
        if ht : Function.Bijective t then
          ((Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤ) : ℂ) *
            (∏ r : Fin n, A (b r) (t r)) * ηC (stdComplexBasis n)
        else 0 := by
    intro t
    change ηC (fun r ↦ A (b r) (t r) • b (t r)) = _
    rw [ηC.map_smul_univ]
    by_cases ht : Function.Bijective t
    · simp only [ht, ↓reduceDIte]
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective t ht
      have hcomp : (fun r ↦ b (t r)) = stdComplexBasis n ∘ σ := by
        funext r; exact hb (t r)
      rw [hcomp, ηC.map_perm (stdComplexBasis n) σ]
      simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
      ring
    · simp only [ht, ↓reduceDIte]
      have hnotinj : ¬ Function.Injective t := fun hinj ↦
        ht (Finite.injective_iff_bijective.mp hinj)
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
      rw [ηC.map_eq_zero_of_eq _ (by simp [heq]) hne, smul_zero]
  simp_rw [hterm]
  have hfilt : (∑ x ∈ Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset (Fin n)),
      if ht : Function.Bijective x then
        ((Equiv.Perm.sign (Equiv.ofBijective x ht) : ℤ) : ℂ) *
          (∏ r : Fin n, A (b r) (x r)) * ηC (stdComplexBasis n)
      else 0) =
    ∑ x ∈ (Finset.univ : Finset (Fin n → Fin n)).filter Function.Bijective,
      if ht : Function.Bijective x then
        ((Equiv.Perm.sign (Equiv.ofBijective x ht) : ℤ) : ℂ) *
          (∏ r : Fin n, A (b r) (x r)) * ηC (stdComplexBasis n)
      else 0 := by
    rw [Fintype.piFinset_univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot ↦ ?_
    have hnb : ¬ Function.Bijective t :=
      fun hb ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    simp only [hnb, ↓reduceDIte]
  rw [hfilt, ← LinearMap.det_toMatrix b, Matrix.det_apply, Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun σ₁ _ σ₂ _ h ↦ Equiv.coe_fn_injective h)
    (fun t ht ↦ ⟨Equiv.ofBijective t (Finset.mem_filter.mp ht).2, Finset.mem_univ _, rfl⟩)
    fun σ _ ↦ ?_
  have hof : Equiv.ofBijective (σ : Fin n → Fin n) σ.bijective = σ := Equiv.ext fun _ ↦ rfl
  simp only [σ.bijective, ↓reduceDIte, hof, Units.smul_def, zsmul_eq_mul]
  congr 2
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [LinearMap.toMatrix_apply]; rfl

open Classical in
/-- **Canonical Section Extraction (`holomorphicSectionOfAnticanonicalTopForm`)**:
every `∂̄`-closed `(d, 0)`-form `σ` valued in `L ⊗ K_M⁻¹` (`K_M⁻¹ = anticanonicalOfCover g cov`)
yields a canonical `HolomorphicLineBundleSection L` whose value in trivialization `L.cover i` at
`x ∈ cov.chart a` is `σ_{(i, a)}(c_a)(c_a x)(stdComplexBasis d)`! -/
def holomorphicSectionOfAnticanonicalTopForm (g : KahlerManifoldMetric d M)
    (cov : FiniteHolomorphicChartCover d M) (L : HermHolLineBundle d M)
    (σ : LineBundleCInfForm (L.tensor (anticanonicalOfCover g cov)) d)
    (hσ_bideg : σ ∈ LineBundleBidegreeForms (L.tensor (anticanonicalOfCover g cov)) d d)
    (hσ_dbar : ∀ (p : Fin (L.tensor (anticanonicalOfCover g cov)).numOpens)
      (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target →
      e.symm w ∈ (L.tensor (anticanonicalOfCover g cov)).cover p →
      localDbar (σ.inChart p e he) w = 0) :
    HolomorphicLineBundleSection L := by
  let Kinv := anticanonicalOfCover g cov
  let E := L.tensor Kinv
  -- Independence of chart index `a` on `L.cover i ∩ (cov.chart a).source ∩ (cov.chart b).source`:
  have hindep : ∀ (i : Fin L.numOpens) (a b : Fin cov.count) {x : M},
      x ∈ L.cover i → x ∈ (cov.chart a).source → x ∈ (cov.chart b).source →
      σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a) (cov.chart a x)
          (stdComplexBasis d) =
        σ.inChart (finProdFinEquiv (i, b)) (cov.chart b) (cov.chart_mem b) (cov.chart b x)
          (stdComplexBasis d) := by
    intro i a b x hi ha hb
    let pa : Fin E.numOpens := finProdFinEquiv (i, a)
    let pb : Fin E.numOpens := finProdFinEquiv (i, b)
    have hpa : x ∈ E.cover pa := by
      change x ∈ L.cover (finProdFinEquiv.symm pa).1 ∧
        x ∈ (cov.chart (finProdFinEquiv.symm pa).2).source
      simp only [pa, Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
    have hpb : x ∈ E.cover pb := by
      change x ∈ L.cover (finProdFinEquiv.symm pb).1 ∧
        x ∈ (cov.chart (finProdFinEquiv.symm pb).2).source
      simp only [pb, Equiv.symm_apply_apply]; exact ⟨hi, hb⟩
    have hxa_t : cov.chart a x ∈ (cov.chart a).target := (cov.chart a).map_source ha
    have hsym_a : (cov.chart a).symm (cov.chart a x) = x := (cov.chart a).left_inv ha
    have hbc := σ.bundle_compat pa pb (cov.chart a) (cov.chart_mem a) (cov.chart a x)
      hxa_t (by rwa [hsym_a]) (by rwa [hsym_a])
    have htr_ab : E.trans pa pb x = Kinv.trans a b x := by
      change L.trans (finProdFinEquiv.symm pa).1 (finProdFinEquiv.symm pb).1 x *
          Kinv.trans (finProdFinEquiv.symm pa).2 (finProdFinEquiv.symm pb).2 x =
        Kinv.trans a b x
      simp only [pa, pb, Equiv.symm_apply_apply, L.trans_self i hi, one_mul]
    rw [hsym_a, htr_ab] at hbc
    have hmem_tr : cov.chart a x ∈ ((cov.chart a).symm.trans (cov.chart b)).source := by
      refine ⟨hxa_t, ?_⟩
      change (cov.chart a).symm (cov.chart a x) ∈ (cov.chart b).source
      rwa [hsym_a]
    have hpt_tr : ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x) = cov.chart b x := by
      change cov.chart b ((cov.chart a).symm (cov.chart a x)) = cov.chart b x; rw [hsym_a]
    have hpb_eq := σ.pullback_compat pb (cov.chart a) (cov.chart_mem a)
      (cov.chart b) (cov.chart_mem b) (cov.chart a x) hmem_tr (by rwa [hsym_a])
    rw [hpt_tr] at hpb_eq
    have htr_hol_ab : ContDiffOn ℂ ω ((cov.chart a).symm.trans (cov.chart b))
        ((cov.chart a).symm.trans (cov.chart b)).source :=
      holChartTransition_contDiffOn (cov.chart_mem a) (cov.chart_mem b)
    have hdiff_ab : DifferentiableAt ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x) :=
      (htr_hol_ab.contDiffAt
        (((cov.chart a).symm.trans (cov.chart b)).open_source.mem_nhds hmem_tr)).differentiableAt
        (by simp)
    have hfd_eq : fderiv ℝ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x) =
        (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x)).restrictScalars ℝ :=
      (hdiff_ab.hasFDerivAt.restrictScalars ℝ).fderiv
    have hσ_bideg_pb : pointwiseBidegreeProj d d d
        (σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x)) =
        σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x) :=
      congrArg (fun γ ↦ γ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x))
        (mem_lbBidegreeForms_iff.mp hσ_bideg)
    have hdet_mul := topHolForm_compCLM_stdComplexBasis _ hσ_bideg_pb
      (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x))
    have hKinv_val : Kinv.trans a b x =
        LinearMap.det (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
          (cov.chart b x)).toLinearMap := by
      dsimp [Kinv, anticanonicalOfCover]
      simp [ha, hb]
    have htr_hol_ba : ContDiffOn ℂ ω ((cov.chart b).symm.trans (cov.chart a))
        ((cov.chart b).symm.trans (cov.chart a)).source :=
      holChartTransition_contDiffOn (cov.chart_mem b) (cov.chart_mem a)
    have hmem_ba : cov.chart b x ∈ ((cov.chart b).symm.trans (cov.chart a)).source := by
      refine ⟨(cov.chart b).map_source hb, ?_⟩
      change (cov.chart b).symm (cov.chart b x) ∈ (cov.chart a).source
      rwa [(cov.chart b).left_inv hb]
    have hdiff_ba : DifferentiableAt ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) :=
      (htr_hol_ba.contDiffAt
        (((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hmem_ba)).differentiableAt
        (by simp)
    have hev_id : ((cov.chart b).symm.trans (cov.chart a)) ∘
        ((cov.chart a).symm.trans (cov.chart b)) =ᶠ[𝓝 (cov.chart a x)] id := by
      filter_upwards [((cov.chart a).symm.trans (cov.chart b)).open_source.mem_nhds hmem_tr]
        with y hy
      have hy2 : (cov.chart a).symm y ∈ (cov.chart b).source := hy.2
      change cov.chart a ((cov.chart b).symm (cov.chart b ((cov.chart a).symm y))) = y
      rw [(cov.chart b).left_inv hy2, (cov.chart a).right_inv hy.1]
    have hcomp_id : (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).comp
        (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x)) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      rw [← hpt_tr, ← fderiv_comp (cov.chart a x) (by rwa [hpt_tr]) hdiff_ab, hev_id.fderiv_eq,
        fderiv_id]
    have hdet_inv : Kinv.trans a b x *
        LinearMap.det (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b))
          (cov.chart a x)).toLinearMap = 1 := by
      rw [hKinv_val, ← LinearMap.det_comp]
      have hlm :
          (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).toLinearMap.comp
          (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x)).toLinearMap =
          LinearMap.id :=
        LinearMap.ext fun v ↦
          congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) ↦ L v) hcomp_id
      rw [hlm, LinearMap.det_id]
    calc σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x) (stdComplexBasis d)
        = Kinv.trans a b x * σ.inChart pb (cov.chart a) (cov.chart_mem a) (cov.chart a x)
            (stdComplexBasis d) := congrArg (fun f ↦ f (stdComplexBasis d)) hbc
      _ = Kinv.trans a b x *
            ((σ.inChart pb (cov.chart b) (cov.chart_mem b)
              (cov.chart b x)).compContinuousLinearMap
              (fderiv ℝ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x))
              (stdComplexBasis d)) := by rw [← hpb_eq]
      _ = Kinv.trans a b x * (LinearMap.det (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b))
            (cov.chart a x)).toLinearMap *
          σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x) (stdComplexBasis d)) := by
            rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd_eq]
            exact congrArg (Kinv.trans a b x * ·) hdet_mul
      _ = (Kinv.trans a b x * LinearMap.det (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b))
            (cov.chart a x)).toLinearMap) *
          σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x) (stdComplexBasis d) := by
            ring
      _ = σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x) (stdComplexBasis d) := by
            rw [hdet_inv, one_mul]
  exact
    { localVal := fun i x ↦
        let a := (cov.covers x).choose
        σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a) (cov.chart a x)
          (stdComplexBasis d)
      hol := fun i e he ↦ by
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover i : Set M)
        have hV_open : IsOpen V := e.isOpen_inter_preimage_symm (L.cover i).isOpen
        -- Prove `ContDiffOn ℝ ∞` and `I`-linearity of `fderiv ℝ` on `V`, then invoke
        -- `contDiffOn_complex_infty_of_real_I_linear`!
        have hloc_form : ∀ w ∈ V, ∃ (a : Fin cov.count) (W : Set (Fin d → ℂ)),
            IsOpen W ∧ w ∈ W ∧ W ⊆ V ∧
            (∀ y ∈ W, e.symm y ∈ (cov.chart a).source) ∧
            ∀ y ∈ W, (fun z ↦
              σ.inChart (finProdFinEquiv (i, (cov.covers (e.symm z)).choose))
                (cov.chart (cov.covers (e.symm z)).choose)
                (cov.chart_mem (cov.covers (e.symm z)).choose)
                (cov.chart (cov.covers (e.symm z)).choose (e.symm z))
                (stdComplexBasis d)) y =
              σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a)
                ((e.symm.trans (cov.chart a)) y) (stdComplexBasis d) := by
          intro w hw
          let a := (cov.covers (e.symm w)).choose
          have ha : e.symm w ∈ (cov.chart a).source := (cov.covers (e.symm w)).choose_spec
          let W := V ∩ (e.symm.trans (cov.chart a)).source
          have hW_open : IsOpen W := hV_open.inter (e.symm.trans (cov.chart a)).open_source
          refine ⟨a, W, hW_open, ⟨hw, hw.1, ha⟩, fun _ hy ↦ hy.1, fun _ hy ↦ hy.2.2,
            fun y hy ↦ ?_⟩
          exact hindep i (cov.covers (e.symm y)).choose a hy.1.2
            (cov.covers (e.symm y)).choose_spec hy.2.2
        -- First show `ContDiffOn ℝ ∞` on `V`:
        have hcdR : ContDiffOn ℝ ∞
            (fun z ↦ σ.inChart (finProdFinEquiv (i, (cov.covers (e.symm z)).choose))
              (cov.chart (cov.covers (e.symm z)).choose)
              (cov.chart_mem (cov.covers (e.symm z)).choose)
              (cov.chart (cov.covers (e.symm z)).choose (e.symm z))
              (stdComplexBasis d)) V := by
          intro w hw
          obtain ⟨a, W, hW_open, hwW, hWV, hWa, hWeq⟩ := hloc_form w hw
          have htr : ContDiffOn ℝ ∞ (e.symm.trans (cov.chart a)) W :=
            ((chartTransition_contDiffOn_real he (cov.chart_mem a)).of_le (by simp)).mono
              fun y hy ↦ ⟨(hWV hy).1, hWa y hy⟩
          have hmaps : Set.MapsTo (e.symm.trans (cov.chart a)) W
              ((cov.chart a).target ∩ (cov.chart a).symm ⁻¹'
                (E.cover (finProdFinEquiv (i, a)) : Set M)) := by
            intro y hy
            refine ⟨(cov.chart a).map_source (hWa y hy), ?_⟩
            change (cov.chart a).symm (cov.chart a (e.symm y)) ∈
                L.cover (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 ∧
              (cov.chart a).symm (cov.chart a (e.symm y)) ∈
                (cov.chart (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2).source
            simp only [Equiv.symm_apply_apply, (cov.chart a).left_inv (hWa y hy)]
            exact ⟨(hWV hy).2, hWa y hy⟩
          have hcomp : ContDiffOn ℝ ∞ (fun y ↦
              σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a)
                ((e.symm.trans (cov.chart a)) y) (stdComplexBasis d)) W :=
            ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
              (stdComplexBasis d)).contDiff.comp_contDiffOn
              (σ.contDiffOn (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a))).comp
              htr hmaps
          have hev : (fun z ↦ σ.inChart (finProdFinEquiv (i, (cov.covers (e.symm z)).choose))
                (cov.chart (cov.covers (e.symm z)).choose)
                (cov.chart_mem (cov.covers (e.symm z)).choose)
                (cov.chart (cov.covers (e.symm z)).choose (e.symm z))
                (stdComplexBasis d)) =ᶠ[𝓝 w]
              fun y ↦ σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a)
                ((e.symm.trans (cov.chart a)) y) (stdComplexBasis d) := by
            filter_upwards [hW_open.mem_nhds hwW] with y hy
            exact hWeq y hy
          exact ((hcomp.contDiffAt (hW_open.mem_nhds hwW)).congr_of_eventuallyEq
            hev).contDiffWithinAt
        -- Show `fderiv ℝ` is `I`-linear on `V` using `localDbar (σ.inChart ...) = 0`!
        refine contDiffOn_complex_infty_of_real_I_linear hV_open hcdR fun w hw ξ ↦ ?_
        obtain ⟨a, W, hW_open, hwW, hWV, hWa, hWeq⟩ := hloc_form w hw
        let pa : Fin E.numOpens := finProdFinEquiv (i, a)
        let τ := e.symm.trans (cov.chart a)
        let u := τ w
        have hu_t : u ∈ (cov.chart a).target := (cov.chart a).map_source (hWa w hwW)
        have hu_pa : (cov.chart a).symm u ∈ E.cover pa := by
          have hinv : (cov.chart a).symm u = e.symm w := (cov.chart a).left_inv (hWa w hwW)
          change (cov.chart a).symm u ∈ L.cover (finProdFinEquiv.symm pa).1 ∧
            (cov.chart a).symm u ∈ (cov.chart (finProdFinEquiv.symm pa).2).source
          simp only [pa, Equiv.symm_apply_apply, hinv]
          exact ⟨hw.2, hWa w hwW⟩
        have hσ_diff : DifferentiableAt ℝ (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u :=
          ((σ.contDiffOn pa (cov.chart a) (cov.chart_mem a)).contDiffAt
            (((cov.chart a).isOpen_inter_preimage_symm (E.cover pa).isOpen).mem_nhds
              ⟨hu_t, hu_pa⟩)).differentiableAt (by simp)
        -- From `localDbar (σ.inChart pa (cov.chart a)) u = 0`, extract `localDzBar = 0` on
        -- `stdComplexBasis d`, so `fderiv ℝ (fun y ↦ σ_pa(y)(stdComplexBasis d)) u` is `I`-lin!
        have hdb0 := hσ_dbar pa (cov.chart a) (cov.chart_mem a) u hu_t hu_pa
        rw [localDbar_eq_sum_dzBar hσ_diff] at hdb0
        have hdzb0 : ∀ j : Fin d, localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u j
            (stdComplexBasis d) = 0 := by
          intro j
          -- Evaluate `hdb0` on `(d + 1)`-tuple `Fin.cons (I • e_j) (stdComplexBasis d)`:
          -- Since each `localDzBar ... u m` is `(d, 0)` (differentiating `π_{d,0} σ = σ`),
          -- it is `ℂ`-linear in all `d` slots, so any two `ℂ`-dependent vectors give `0`!
          have hdzb_bideg : ∀ m : Fin d,
              pointwiseBidegreeProj d d d
                (localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u m) =
              localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u m := by
            intro m
            have hproj_eq : (fun y ↦ pointwiseBidegreeProj d d d
                (σ.inChart pa (cov.chart a) (cov.chart_mem a) y)) =
                σ.inChart pa (cov.chart a) (cov.chart_mem a) := by
              funext y
              exact congrArg (fun γ ↦ γ.inChart pa (cov.chart a) (cov.chart_mem a) y)
                (mem_lbBidegreeForms_iff.mp hσ_bideg)
            rw [← localDzBar_comp_clm (pointwiseBidegreeProj d d d)
              (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hσ_diff m, hproj_eq]
          have hkill_pair : ∀ (m : Fin d) (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
              pointwiseBidegreeProj d d d η = η →
              ∀ (v : Fin (d + 1) → Fin d → ℂ),
              (v = Fin.cons (α := fun _ ↦ Fin d → ℂ) (Complex.I • stdComplexBasis d j)
                (stdComplexBasis d)) →
              altDomCast (by omega : 1 + d = d + 1) (altWedge (dzBarForm d m) η) v =
                (if m = j then (-2 * Complex.I) * η (stdComplexBasis d) else 0) := by
            intro m η hη v hv
            subst hv
            rw [altWedge_one_left, Fin.sum_univ_succ]
            have hrem0 : (0 : Fin (d + 1)).removeNth
                (Fin.cons (α := fun _ ↦ Fin d → ℂ) (Complex.I • stdComplexBasis d j)
                  (stdComplexBasis d)) = stdComplexBasis d := by
              funext r; simp [Fin.removeNth]
            have hterm0 : ((-1 : ℂ) ^ (0 : Fin (d + 1)).val) *
                dzBarForm d m ![Complex.I • stdComplexBasis d j] * η (stdComplexBasis d) =
                if m = j then (-Complex.I) * η (stdComplexBasis d) else 0 := by
              simp only [Fin.val_zero, pow_zero, one_mul, dzBarForm_apply, Matrix.cons_val_zero,
                stdComplexBasis, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
                Complex.conj_I]
              by_cases hmj : m = j
              · subst hmj; simp
              · simp [hmj]
            have hrest : ∀ r : Fin d,
                ((-1 : ℂ) ^ r.succ.val) *
                  dzBarForm d m ![stdComplexBasis d r] *
                  η (r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                    (Complex.I • stdComplexBasis d j) (stdComplexBasis d))) =
                if r = j then
                  if m = j then (-Complex.I) * η (stdComplexBasis d) else 0
                else 0 := by
              intro r
              have : NeZero d := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩
              by_cases hrj : r = j
              · subst hrj
                -- Permute `r.succ.removeNth (cons (I • e_r) e)` via `r.cycleRange.symm`:
                have hperm_vec : r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                      (Complex.I • stdComplexBasis d r) (stdComplexBasis d)) =
                    (Function.update (stdComplexBasis d) r (Complex.I • stdComplexBasis d r)) ∘
                      r.cycleRange.symm := by
                  funext s
                  simp only [Function.comp_apply, Fin.removeNth]
                  by_cases hs0 : s.val = 0
                  · have hcr : r.cycleRange.symm s = r := by
                      apply r.cycleRange.injective
                      rw [Equiv.apply_symm_apply, Fin.cycleRange_self]
                      exact Fin.ext hs0
                    have hlt : s.castSucc < r.succ := by
                      simp [Fin.lt_def, hs0]
                    have hss : r.succ.succAbove s = 0 := by
                      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                      exact Fin.ext hs0
                    rw [hcr, Function.update_self, hss, Fin.cons_zero]
                  · by_cases hsr : s.val ≤ r.val
                    · let t : Fin d := ⟨s.val - 1, by omega⟩
                      have ht_lt : t < r := Fin.lt_def.mpr (by dsimp [t]; omega)
                      have ht_ne : t ≠ r := ne_of_lt ht_lt
                      have hcr : r.cycleRange.symm s = t := by
                        apply r.cycleRange.injective
                        rw [Equiv.apply_symm_apply, Fin.cycleRange_of_lt ht_lt]
                        apply Fin.ext
                        have hd1 : 1 < d := by have := r.isLt; omega
                        have htd : t.val + 1 < d := by have := r.isLt; dsimp [t]; omega
                        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hd1,
                          Nat.mod_eq_of_lt htd]
                        dsimp [t]; omega
                      have hlt : s.castSucc < r.succ := Fin.lt_def.mpr (by simp; omega)
                      have hss : r.succ.succAbove s = t.succ := by
                        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                        exact Fin.ext (by dsimp [t]; omega)
                      rw [hcr, Function.update_of_ne ht_ne, hss, Fin.cons_succ]
                    · have hgt : r < s := Fin.lt_def.mpr (by omega)
                      have hne : s ≠ r := ne_of_gt hgt
                      have hcr : r.cycleRange.symm s = s := by
                        apply r.cycleRange.injective
                        rw [Equiv.apply_symm_apply, Fin.cycleRange_of_gt hgt]
                      have hle : r.succ ≤ s.castSucc := Fin.le_def.mpr (by simp; omega)
                      have hss : r.succ.succAbove s = s.succ :=
                        Fin.succAbove_of_le_castSucc _ _ hle
                      rw [hcr, Function.update_of_ne hne, hss, Fin.cons_succ]
                rw [hperm_vec]
                have hp := η.toAlternatingMap.map_perm
                  (Function.update (stdComplexBasis d) r (Complex.I • stdComplexBasis d r))
                  r.cycleRange.symm
                change ((-1 : ℂ) ^ (r.val + 1)) * dzBarForm d m ![stdComplexBasis d r] *
                  η.toAlternatingMap _ = _
                have hsign : Equiv.Perm.sign r.cycleRange.symm = (-1 : ℤˣ) ^ r.val := by
                  change Equiv.Perm.sign r.cycleRange⁻¹ = _
                  rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange]
                rw [hp, hsign]
                -- Compute `η (update e r (I • e_r)) = I * η e` via `topHolForm_compCLM`:
                let A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
                  LinearMap.toContinuousLinearMap
                    { toFun := fun z k ↦ if k = r then Complex.I * z k else z k
                      map_add' := fun x y ↦ by
                        ext k; by_cases hkr : k = r <;> simp [hkr, mul_add]
                      map_smul' := fun c x ↦ by
                        ext k; by_cases hkr : k = r <;> simp [hkr]; ring }
                have hA_vec : (fun k ↦ A (stdComplexBasis d k)) =
                    Function.update (stdComplexBasis d) r (Complex.I • stdComplexBasis d r) := by
                  funext k; ext s
                  by_cases hkr : k = r
                  · subst hkr
                    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, A,
                      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                      stdComplexBasis]
                    by_cases hsk : s = k
                    · subst hsk; simp
                    · simp [hsk]
                  · rw [Function.update_of_ne hkr]
                    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
                      AddHom.coe_mk, stdComplexBasis]
                    by_cases hsk : s = k
                    · subst hsk; simp [hkr]
                    · rw [Pi.single_eq_of_ne hsk]; simp
                have hdetA : LinearMap.det A.toLinearMap = Complex.I := by
                  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin d))]
                  have hdiag :
                      LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
                        A.toLinearMap =
                      Matrix.diagonal (fun k : Fin d ↦ if k = r then Complex.I else 1) := by
                    ext s k
                    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
                      Matrix.diagonal_apply]
                    change (if s = r then Complex.I * (Pi.single k (1 : ℂ) : Fin d → ℂ) s
                      else (Pi.single k (1 : ℂ) : Fin d → ℂ) s) = _
                    by_cases hsk : s = k
                    · subst hsk; by_cases hsr : s = r <;> simp [hsr]
                    · rw [Pi.single_eq_of_ne hsk]; simp [hsk]
                  rw [hdiag, Matrix.det_diagonal, Finset.prod_ite_eq']
                  simp
                have hη_I : η (Function.update (stdComplexBasis d) r
                    (Complex.I • stdComplexBasis d r)) = Complex.I * η (stdComplexBasis d) := by
                  rw [← hA_vec, topHolForm_compCLM_stdComplexBasis η hη A, hdetA]
                change ((-1 : ℂ) ^ (r.val + 1)) * dzBarForm d m ![stdComplexBasis d r] *
                  (((-1 : ℤˣ) ^ r.val) • η (Function.update (stdComplexBasis d) r
                    (Complex.I • stdComplexBasis d r))) = _
                rw [hη_I]
                simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
                  zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, dzBarForm_apply,
                  Matrix.cons_val_zero, stdComplexBasis]
                have hsq : (-1 : ℂ) ^ (r.val + 1) * (-1 : ℂ) ^ r.val = -1 := by
                  rw [pow_succ, mul_assoc, mul_comm (-1 : ℂ), ← mul_assoc, ← pow_add,
                    ← two_mul, pow_mul]; norm_num
                by_cases hmr : m = r
                · subst hmr
                  simp only [Pi.single_eq_same, star_one, ↓reduceIte]
                  calc (-1 : ℂ) ^ (m.val + 1) * 1 *
                          ((-1 : ℂ) ^ m.val * (Complex.I * η (stdComplexBasis d)))
                      = ((-1 : ℂ) ^ (m.val + 1) * (-1 : ℂ) ^ m.val) *
                          (Complex.I * η (stdComplexBasis d)) := by ring
                    _ = (-Complex.I) * η (stdComplexBasis d) := by rw [hsq]; ring
                · simp [hmr]
              · -- `r ≠ j`: both `I • e_j` and `e_j` appear in `r.succ.removeNth ...`, so `η = 0`:
                have hzero : η (r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                    (Complex.I • stdComplexBasis d j) (stdComplexBasis d))) = 0 := by
                  -- Rank-deficient `ℂ`-linear map sending `e_0 ↦ I e_j`, `e_t ↦ e_j`:
                  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) r.isLt
                  let i0 : Fin d := ⟨0, hd_pos⟩
                  let t : Fin d := if hlt : j.val < r.val then ⟨j.val + 1, by omega⟩ else j
                  have ht_ne : t ≠ i0 := by
                    intro h0
                    have hv := congrArg Fin.val h0
                    dsimp only [t, i0] at hv
                    by_cases hlt : j.val < r.val
                    · simp only [hlt, ↓reduceDIte] at hv; omega
                    · simp only [hlt, ↓reduceDIte] at hv
                      have hne_v : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
                      omega
                  let A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
                    LinearMap.toContinuousLinearMap
                      { toFun := fun z ↦
                          ∑ k : Fin d, z k • (r.succ.removeNth
                            (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                              (Complex.I • stdComplexBasis d j) (stdComplexBasis d)) k)
                        map_add' := fun x y ↦ by
                          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
                        map_smul' := fun c x ↦ by
                          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
                            RingHom.id_apply] }
                  have hA_vec : (fun k ↦ A (stdComplexBasis d k)) =
                      r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                        (Complex.I • stdComplexBasis d j) (stdComplexBasis d)) := by
                    funext k
                    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
                      AddHom.coe_mk, stdComplexBasis]
                    rw [Finset.sum_eq_single k]
                    · simp
                    · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
                    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
                  have hA_ker :
                      A (stdComplexBasis d i0 - Complex.I • stdComplexBasis d t) = 0 := by
                    rw [map_sub, map_smul, congrFun hA_vec i0, congrFun hA_vec t]
                    have h0 : r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                        (Complex.I • stdComplexBasis d j) (stdComplexBasis d)) i0 =
                        Complex.I • stdComplexBasis d j := by
                      simp only [Fin.removeNth]
                      have hlt0 : i0.castSucc < r.succ := Fin.lt_def.mpr (by dsimp [i0]; omega)
                      have hss0 : r.succ.succAbove i0 = 0 := by
                        rw [Fin.succAbove_of_castSucc_lt _ _ hlt0]; exact Fin.ext rfl
                      rw [hss0, Fin.cons_zero]
                    have ht' : r.succ.removeNth (Fin.cons (α := fun _ ↦ Fin d → ℂ)
                        (Complex.I • stdComplexBasis d j) (stdComplexBasis d)) t =
                        stdComplexBasis d j := by
                      simp only [Fin.removeNth]
                      have hss : r.succ.succAbove t = j.succ := by
                        dsimp only [t]
                        split_ifs with hlt
                        · have h1 : (⟨j.val + 1, by omega⟩ : Fin d).castSucc < r.succ :=
                            Fin.lt_def.mpr (by simp; omega)
                          rw [Fin.succAbove_of_castSucc_lt _ _ h1]
                          exact Fin.ext rfl
                        · have hne_v : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
                          have h1 : r.succ ≤ j.castSucc := Fin.le_def.mpr (by simp; omega)
                          rw [Fin.succAbove_of_le_castSucc _ _ h1]
                      rw [hss, Fin.cons_succ]
                    rw [h0, ht', sub_self]
                  have hne_v :
                      stdComplexBasis d i0 - Complex.I • stdComplexBasis d t ≠ 0 := by
                    intro h0
                    have := congrFun h0 i0
                    simp [stdComplexBasis, Pi.single_eq_of_ne ht_ne.symm] at this
                  have hdet0 : LinearMap.det A.toLinearMap = 0 := by
                    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin d))]
                    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne_v, ?_⟩
                    have hmul' :
                        (LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
                          A.toLinearMap).mulVec
                          (stdComplexBasis d i0 - Complex.I • stdComplexBasis d t) =
                        A (stdComplexBasis d i0 - Complex.I • stdComplexBasis d t) := by
                      have hmul := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℂ (Fin d))
                        (Pi.basisFun ℂ (Fin d)) A.toLinearMap
                        (stdComplexBasis d i0 - Complex.I • stdComplexBasis d t)
                      exact hmul
                    rw [hmul', hA_ker]
                  rw [← hA_vec, topHolForm_compCLM_stdComplexBasis η hη A, hdet0, zero_mul]
                simp [hrj, hzero]
            simp only [Fin.cons_zero, Fin.cons_succ, hrem0, hterm0, hrest, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            split_ifs <;> ring
          have heval := congrArg (fun f : (Fin d → ℂ) [⋀^Fin (d + 1)]→L[ℝ] ℂ ↦
            f (Fin.cons (α := fun _ ↦ Fin d → ℂ) (Complex.I • stdComplexBasis d j)
              (stdComplexBasis d))) hdb0
          rw [ContinuousAlternatingMap.sum_apply] at heval
          change ∑ m : Fin d, _ = (0 : ℂ) at heval
          have hsum_eq : ∑ m : Fin d,
              altDomCast (by omega : 1 + d = d + 1)
                (altWedge (dzBarForm d m)
                  (localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u m))
                (Fin.cons (α := fun _ ↦ Fin d → ℂ) (Complex.I • stdComplexBasis d j)
                  (stdComplexBasis d)) =
              (-2 * Complex.I) *
                localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u j
                  (stdComplexBasis d) := by
            trans ∑ m : Fin d, if m = j then
                (-2 * Complex.I) *
                  localDzBar (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u m
                    (stdComplexBasis d)
              else 0
            · refine Finset.sum_congr rfl fun m _ ↦
                hkill_pair m _ (hdzb_bideg m) _ rfl
            · simp
          rw [hsum_eq] at heval
          have hne2i : (-2 * Complex.I : ℂ) ≠ 0 :=
            mul_ne_zero (by norm_num) Complex.I_ne_zero
          exact (mul_eq_zero.mp heval).resolve_left hne2i
        -- Now deduce `I`-linearity of `fderiv ℝ (fun y ↦ σ_pa y (stdComplexBasis d)) u`!
        let F_a : (Fin d → ℂ) → ℂ :=
          fun y ↦ σ.inChart pa (cov.chart a) (cov.chart_mem a) y (stdComplexBasis d)
        have hFa_diff : DifferentiableAt ℝ F_a u :=
          (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            (stdComplexBasis d)).differentiableAt.comp u hσ_diff
        have hFa_I : ∀ η : Fin d → ℂ, fderiv ℝ F_a u (Complex.I • η) =
            Complex.I • fderiv ℝ F_a u η := by
          intro η
          have hbasis_I : ∀ j : Fin d,
              fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) =
                Complex.I * fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val, by omega⟩) := by
            intro j
            have h0 := hdzb0 j
            dsimp only [localDzBar] at h0
            have hfd_ev : ∀ v : Fin d → ℂ,
                fderiv ℝ (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u v (stdComplexBasis d) =
                  fderiv ℝ F_a u v := fun v ↦ by
              have hc := ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                (stdComplexBasis d)).hasFDerivAt.comp u hσ_diff.hasFDerivAt).fderiv
              exact (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L v) hc).symm
            change (1 / 2 : ℂ) * (fderiv ℝ (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u
                (stdRealBasis d ⟨2 * j.val, by omega⟩) (stdComplexBasis d) +
              Complex.I * fderiv ℝ (σ.inChart pa (cov.chart a) (cov.chart_mem a)) u
                (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) (stdComplexBasis d)) = 0 at h0
            rw [hfd_ev, hfd_ev] at h0
            have hsum0 : fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val, by omega⟩) +
                Complex.I * fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) = 0 :=
              (mul_eq_zero.mp h0).resolve_left (by norm_num)
            linear_combination -Complex.I * hsum0 +
              fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) * Complex.I_mul_I
          -- Expand `η` in `stdRealBasis d`:
          have hη_exp : η = ∑ j : Fin d,
              ((η j).re • stdRealBasis d ⟨2 * j.val, by omega⟩ +
               (η j).im • stdRealBasis d ⟨2 * j.val + 1, by omega⟩) := by
            ext k
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
              stdRealBasis_even, stdRealBasis_odd]
            rw [Finset.sum_eq_single k]
            · simp only [Pi.single_eq_same, mul_one]
              exact (Complex.re_add_im (η k)).symm
            · intro j _ hjk
              simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro hnot; exact (hnot (Finset.mem_univ k)).elim
          have hIη_exp : Complex.I • η = ∑ j : Fin d,
              ((-(η j).im) • stdRealBasis d ⟨2 * j.val, by omega⟩ +
               (η j).re • stdRealBasis d ⟨2 * j.val + 1, by omega⟩) := by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply,
              Complex.real_smul, Complex.ofReal_neg, stdRealBasis_even, stdRealBasis_odd]
            rw [Finset.sum_eq_single k]
            · simp only [Pi.single_eq_same, mul_one]
              conv_lhs => rw [(Complex.re_add_im (η k)).symm]
              linear_combination ((η k).im : ℂ) * Complex.I_mul_I
            · intro j _ hjk
              simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro hnot; exact (hnot (Finset.mem_univ k)).elim
          conv_lhs => rw [hIη_exp]
          conv_rhs => rw [hη_exp]
          simp only [map_sum, map_add, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbasis_I j]
          simp only [Complex.real_smul, Complex.ofReal_neg]
          linear_combination -((η j).im : ℂ) *
            fderiv ℝ F_a u (stdRealBasis d ⟨2 * j.val, by omega⟩) * Complex.I_mul_I
        -- Finally pull back `I`-linearity from `F_a` at `u = τ w` to `w` along holomorphic `τ`!
        have hev_s : (fun z ↦ σ.inChart (finProdFinEquiv (i, (cov.covers (e.symm z)).choose))
              (cov.chart (cov.covers (e.symm z)).choose)
              (cov.chart_mem (cov.covers (e.symm z)).choose)
              (cov.chart (cov.covers (e.symm z)).choose (e.symm z))
              (stdComplexBasis d)) =ᶠ[𝓝 w] F_a ∘ τ := by
          filter_upwards [hW_open.mem_nhds hwW] with y hy
          exact hWeq y hy
        have hw_τ : w ∈ τ.source := by
          refine ⟨hw.1, ?_⟩
          change e.symm w ∈ (cov.chart a).source
          exact hWa w hwW
        have hτ_diffR : DifferentiableAt ℝ τ w :=
          ((chartTransition_contDiffOn_real he (cov.chart_mem a)).contDiffAt
            (τ.open_source.mem_nhds hw_τ)).differentiableAt (by simp)
        have hfd_s : fderiv ℝ ((fun x ↦
            let a := (cov.covers x).choose
            σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a)
              (cov.chart a x) (stdComplexBasis d)) ∘ e.symm) w =
            (fderiv ℝ F_a u).comp (fderiv ℝ τ w) := by
          have h1 : fderiv ℝ ((fun x ↦
              let a := (cov.covers x).choose
              σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a)
                (cov.chart a x) (stdComplexBasis d)) ∘ e.symm) w = fderiv ℝ (F_a ∘ τ) w :=
            Filter.EventuallyEq.fderiv_eq hev_s
          rw [h1, fderiv_comp w hFa_diff hτ_diffR]
        have h1 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L (Complex.I • ξ)) hfd_s
        have h2 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L ξ) hfd_s
        calc _ = (fderiv ℝ F_a u) ((fderiv ℝ τ w) (Complex.I • ξ)) := h1
          _ = Complex.I • (fderiv ℝ F_a u) ((fderiv ℝ τ w) ξ) := by
                rw [chartTransition_fderiv_real_I_smul he (cov.chart_mem a) hw_τ, hFa_I]
          _ = _ := congrArg (Complex.I • ·) h2.symm
      compat := fun i j {x} hi hj ↦ by
        let a := (cov.covers x).choose
        have ha : x ∈ (cov.chart a).source := (cov.covers x).choose_spec
        let pi : Fin E.numOpens := finProdFinEquiv (i, a)
        let pj : Fin E.numOpens := finProdFinEquiv (j, a)
        have hxa_t : cov.chart a x ∈ (cov.chart a).target := (cov.chart a).map_source ha
        have hsym_a : (cov.chart a).symm (cov.chart a x) = x := (cov.chart a).left_inv ha
        have hpi : (cov.chart a).symm (cov.chart a x) ∈ E.cover pi := by
          rw [hsym_a]
          change x ∈ L.cover (finProdFinEquiv.symm pi).1 ∧
            x ∈ (cov.chart (finProdFinEquiv.symm pi).2).source
          simp only [pi, Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
        have hpj : (cov.chart a).symm (cov.chart a x) ∈ E.cover pj := by
          rw [hsym_a]
          change x ∈ L.cover (finProdFinEquiv.symm pj).1 ∧
            x ∈ (cov.chart (finProdFinEquiv.symm pj).2).source
          simp only [pj, Equiv.symm_apply_apply]; exact ⟨hj, ha⟩
        have hbc := σ.bundle_compat pi pj (cov.chart a) (cov.chart_mem a) (cov.chart a x)
          hxa_t hpi hpj
        have htr : E.trans pi pj x = L.trans i j x := by
          change L.trans (finProdFinEquiv.symm pi).1 (finProdFinEquiv.symm pj).1 x *
              Kinv.trans (finProdFinEquiv.symm pi).2 (finProdFinEquiv.symm pj).2 x =
            L.trans i j x
          simp only [pi, pj, Equiv.symm_apply_apply, Kinv.trans_self a ha, mul_one]
        rw [hsym_a, htr] at hbc
        exact congrArg (fun f ↦ f (stdComplexBasis d)) hbc }

open Classical in
lemma holomorphicSectionOfAnticanonicalTopForm_localVal_eq (g : KahlerManifoldMetric d M)
    (cov : FiniteHolomorphicChartCover d M) (L : HermHolLineBundle d M)
    (σ : LineBundleCInfForm (L.tensor (anticanonicalOfCover g cov)) d)
    (hσ_bideg : σ ∈ LineBundleBidegreeForms (L.tensor (anticanonicalOfCover g cov)) d d)
    (hσ_dbar : ∀ (p : Fin (L.tensor (anticanonicalOfCover g cov)).numOpens)
      (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target →
      e.symm w ∈ (L.tensor (anticanonicalOfCover g cov)).cover p →
      localDbar (σ.inChart p e he) w = 0)
    (i : Fin L.numOpens) (a : Fin cov.count) {x : M}
    (hi : x ∈ L.cover i) (ha : x ∈ (cov.chart a).source) :
    (holomorphicSectionOfAnticanonicalTopForm g cov L σ hσ_bideg hσ_dbar).localVal i x =
      σ.inChart (finProdFinEquiv (i, a)) (cov.chart a) (cov.chart_mem a) (cov.chart a x)
        (stdComplexBasis d) := by
  dsimp only [holomorphicSectionOfAnticanonicalTopForm]
  let Kinv := anticanonicalOfCover g cov
  let E := L.tensor Kinv
  let b := (cov.covers x).choose
  have hb : x ∈ (cov.chart b).source := (cov.covers x).choose_spec
  let pb : Fin E.numOpens := finProdFinEquiv (i, b)
  let pa : Fin E.numOpens := finProdFinEquiv (i, a)
  have hxb_t : cov.chart b x ∈ (cov.chart b).target := (cov.chart b).map_source hb
  have hsym_b : (cov.chart b).symm (cov.chart b x) = x := (cov.chart b).left_inv hb
  have hpb : (cov.chart b).symm (cov.chart b x) ∈ E.cover pb := by
    rw [hsym_b]
    change x ∈ L.cover (finProdFinEquiv.symm pb).1 ∧
      x ∈ (cov.chart (finProdFinEquiv.symm pb).2).source
    simp only [pb, Equiv.symm_apply_apply]; exact ⟨hi, hb⟩
  have hpa : (cov.chart b).symm (cov.chart b x) ∈ E.cover pa := by
    rw [hsym_b]
    change x ∈ L.cover (finProdFinEquiv.symm pa).1 ∧
      x ∈ (cov.chart (finProdFinEquiv.symm pa).2).source
    simp only [pa, Equiv.symm_apply_apply]; exact ⟨hi, ha⟩
  have hbc := σ.bundle_compat pb pa (cov.chart b) (cov.chart_mem b) (cov.chart b x)
    hxb_t hpb hpa
  have htr_ba : E.trans pb pa x = Kinv.trans b a x := by
    change L.trans (finProdFinEquiv.symm pb).1 (finProdFinEquiv.symm pa).1 x *
        Kinv.trans (finProdFinEquiv.symm pb).2 (finProdFinEquiv.symm pa).2 x =
      Kinv.trans b a x
    simp only [pb, pa, Equiv.symm_apply_apply, L.trans_self i hi, one_mul]
  rw [hsym_b, htr_ba] at hbc
  have hmem_tr : cov.chart b x ∈ ((cov.chart b).symm.trans (cov.chart a)).source := by
    refine ⟨hxb_t, ?_⟩
    change (cov.chart b).symm (cov.chart b x) ∈ (cov.chart a).source
    rwa [hsym_b]
  have hpt_tr : ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) = cov.chart a x := by
    change cov.chart a ((cov.chart b).symm (cov.chart b x)) = cov.chart a x; rw [hsym_b]
  have hpb_eq := σ.pullback_compat pa (cov.chart b) (cov.chart_mem b)
    (cov.chart a) (cov.chart_mem a) (cov.chart b x) hmem_tr hpa
  rw [hpt_tr] at hpb_eq
  have htr_hol_ba : ContDiffOn ℂ ω ((cov.chart b).symm.trans (cov.chart a))
      ((cov.chart b).symm.trans (cov.chart a)).source :=
    holChartTransition_contDiffOn (cov.chart_mem b) (cov.chart_mem a)
  have hdiff_ba : DifferentiableAt ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) :=
    (htr_hol_ba.contDiffAt
      (((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hmem_tr)).differentiableAt
      (by simp)
  have hfd_eq : fderiv ℝ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x) =
      (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).restrictScalars ℝ :=
    (hdiff_ba.hasFDerivAt.restrictScalars ℝ).fderiv
  have hσ_bideg_pa : pointwiseBidegreeProj d d d
      (σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x)) =
      σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x) :=
    congrArg (fun γ ↦ γ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x))
      (mem_lbBidegreeForms_iff.mp hσ_bideg)
  have hdet_mul := topHolForm_compCLM_stdComplexBasis _ hσ_bideg_pa
    (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x))
  have hKinv_val : Kinv.trans b a x =
      LinearMap.det (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b))
        (cov.chart a x)).toLinearMap := by
    dsimp [Kinv, anticanonicalOfCover]; simp [ha, hb]
  have htr_hol_ab : ContDiffOn ℂ ω ((cov.chart a).symm.trans (cov.chart b))
      ((cov.chart a).symm.trans (cov.chart b)).source :=
    holChartTransition_contDiffOn (cov.chart_mem a) (cov.chart_mem b)
  have hmem_ab : cov.chart a x ∈ ((cov.chart a).symm.trans (cov.chart b)).source := by
    refine ⟨(cov.chart a).map_source ha, ?_⟩
    change (cov.chart a).symm (cov.chart a x) ∈ (cov.chart b).source
    rwa [(cov.chart a).left_inv ha]
  have hdiff_ab : DifferentiableAt ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x) :=
    (htr_hol_ab.contDiffAt
      (((cov.chart a).symm.trans (cov.chart b)).open_source.mem_nhds hmem_ab)).differentiableAt
      (by simp)
  have hev_id : ((cov.chart a).symm.trans (cov.chart b)) ∘
      ((cov.chart b).symm.trans (cov.chart a)) =ᶠ[𝓝 (cov.chart b x)] id := by
    filter_upwards [((cov.chart b).symm.trans (cov.chart a)).open_source.mem_nhds hmem_tr]
      with y hy
    have hy2 : (cov.chart b).symm y ∈ (cov.chart a).source := hy.2
    change cov.chart b ((cov.chart a).symm (cov.chart a ((cov.chart b).symm y))) = y
    rw [(cov.chart a).left_inv hy2, (cov.chart b).right_inv hy.1]
  have hcomp_id : (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x)).comp
      (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)) =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    rw [← hpt_tr, ← fderiv_comp (cov.chart b x) (by rwa [hpt_tr]) hdiff_ba, hev_id.fderiv_eq,
      fderiv_id]
  have hdet_inv : Kinv.trans b a x *
      LinearMap.det (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
        (cov.chart b x)).toLinearMap = 1 := by
    rw [hKinv_val, ← LinearMap.det_comp]
    have hlm :
        (fderiv ℂ ((cov.chart a).symm.trans (cov.chart b)) (cov.chart a x)).toLinearMap.comp
        (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x)).toLinearMap =
        LinearMap.id :=
      LinearMap.ext fun v ↦
        congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) ↦ L v) hcomp_id
    rw [hlm, LinearMap.det_id]
  calc σ.inChart pb (cov.chart b) (cov.chart_mem b) (cov.chart b x) (stdComplexBasis d)
      = Kinv.trans b a x * σ.inChart pa (cov.chart b) (cov.chart_mem b) (cov.chart b x)
          (stdComplexBasis d) := congrArg (fun f ↦ f (stdComplexBasis d)) hbc
    _ = Kinv.trans b a x *
          ((σ.inChart pa (cov.chart a) (cov.chart_mem a)
            (cov.chart a x)).compContinuousLinearMap
            (fderiv ℝ ((cov.chart b).symm.trans (cov.chart a)) (cov.chart b x))
            (stdComplexBasis d)) := by rw [← hpb_eq]
    _ = Kinv.trans b a x * (LinearMap.det (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
          (cov.chart b x)).toLinearMap *
        σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x) (stdComplexBasis d)) := by
          rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd_eq]
          exact congrArg (Kinv.trans b a x * ·) hdet_mul
    _ = (Kinv.trans b a x * LinearMap.det (fderiv ℂ ((cov.chart b).symm.trans (cov.chart a))
          (cov.chart b x)).toLinearMap) *
        σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x) (stdComplexBasis d) := by
          ring
    _ = σ.inChart pa (cov.chart a) (cov.chart_mem a) (cov.chart a x) (stdComplexBasis d) := by
          rw [hdet_inv, one_mul]

end LineBundleFormsAndL2

-- === SECTION 2: Twisted Dolbeault Operators, Kähler Identities and Bochner–Kodaira–Nakano ===

section TwistedDolbeaultOperators

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

/-- On an open set `s`, `extDeriv η` is `ContDiffOn ℝ ∞` whenever `η` is `ContDiffOn ℝ ∞`. -/
lemma contDiffOn_extDeriv_infty_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {η : E → E [⋀^Fin k]→L[ℝ] ℂ} {s : Set E} (hs : IsOpen s)
    (hη : ContDiffOn ℝ ∞ η s) :
    ContDiffOn ℝ ∞ (extDeriv η) s := by
  have hfderiv : ContDiffOn ℝ ∞ (fderivWithin ℝ η s) s :=
    hη.fderivWithin hs.uniqueDiffOn (by simp)
  have hclm : ContDiffOn ℝ ∞
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (fderivWithin ℝ η s x)) s :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn hfderiv
  refine hclm.congr fun x hx ↦ ?_
  change extDeriv η x = ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ η s x)
  rw [extDeriv, fderivWithin_of_isOpen hs hx]

lemma contDiffOn_localDel_of_open {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {s : Set (Fin n → ℂ)}
    (hs : IsOpen s) (hη : ContDiffOn ℝ ∞ η s) :
    ContDiffOn ℝ ∞ (localDel η) s := by
  refine ContDiffOn.sum fun p _ ↦ ?_
  exact (pointwiseBidegreeProj n (k + 1) (p + 1)).contDiff.comp_contDiffOn
    (contDiffOn_extDeriv_infty_of_open hs
      ((pointwiseBidegreeProj n k p).contDiff.comp_contDiffOn hη))

lemma contDiffOn_localDbar_of_open {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {s : Set (Fin n → ℂ)}
    (hs : IsOpen s) (hη : ContDiffOn ℝ ∞ η s) :
    ContDiffOn ℝ ∞ (localDbar η) s := by
  refine ContDiffOn.sum fun p _ ↦ ?_
  exact (pointwiseBidegreeProj n (k + 1) p).contDiff.comp_contDiffOn
    (contDiffOn_extDeriv_infty_of_open hs
      ((pointwiseBidegreeProj n k p).contDiff.comp_contDiffOn hη))

lemma localDz_comp_clm {n k₁ k₂ : ℕ}
    (L : ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k₂]→L[ℝ] ℂ))
    (hL_C : ∀ (c : ℂ) (x : (Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ), L (c • x) = c • L x)
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) (j : Fin n) :
    localDz (fun y ↦ L (α y)) w j = L (localDz α w j) := by
  dsimp only [localDz]
  have hf : fderiv ℝ (fun y ↦ L (α y)) w = L.comp (fderiv ℝ α w) :=
    (L.hasFDerivAt.comp w hα.hasFDerivAt).fderiv
  rw [hf, hL_C, map_sub, hL_C]
  rfl

lemma pointwiseBidegreeProj_altWedge_dzForm_26b {n k p : ℕ} (hp : p ≤ k) (j : Fin n)
    {η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : pointwiseBidegreeProj n k p η = η) :
    pointwiseBidegreeProj n (k + 1) (p + 1)
        (altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) η)) =
      altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) η) := by
  rw [pointwiseBidegreeProj_eq_self_iff (by omega : p + 1 ≤ k + 1)]
  intro z v
  rw [altWedge_one_left, altWedge_one_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hηz := (pointwiseBidegreeProj_eq_self_iff hp η).mp hη z (i.removeNth v)
  have hrem : i.removeNth (fun r ↦ z • v r) = fun r ↦ z • i.removeNth v r := rfl
  rw [hrem, hηz]
  simp only [dzForm_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
  have he : k + 1 - (p + 1) = k - p := by omega
  rw [he, pow_succ]; ring

lemma pointwiseBidegreeProj_altWedge_dzBarForm_26b {n k p : ℕ} (hp : p ≤ k) (j : Fin n)
    {η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : pointwiseBidegreeProj n k p η = η) :
    pointwiseBidegreeProj n (k + 1) p
        (altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) η)) =
      altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) η) := by
  rw [pointwiseBidegreeProj_eq_self_iff (by omega : p ≤ k + 1)]
  intro z v
  rw [altWedge_one_left, altWedge_one_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hηz := (pointwiseBidegreeProj_eq_self_iff hp η).mp hη z (i.removeNth v)
  have hrem : i.removeNth (fun r ↦ z • v r) = fun r ↦ z • i.removeNth v r := rfl
  rw [hrem, hηz]
  simp only [dzBarForm_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, star_mul']
  have he : k + 1 - p = (k - p) + 1 := by omega
  rw [he, pow_succ]; ring

/-- **Exact Wirtinger Formula for `localDel`**:
`localDel α w = ∑ j : Fin n, dz_j ∧ localDz α w j` for EVERY differentiable `α` at `w`! -/
theorem localDel_eq_sum_dz {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    localDel α w =
      ∑ j : Fin n,
        altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) (localDz α w j)) := by
  dsimp only [localDel]
  have hpiece : ∀ p ∈ Finset.range (k + 1),
      pointwiseBidegreeProj n (k + 1) (p + 1)
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (α y)) w) =
        ∑ j : Fin n,
          altDomCast (by omega : 1 + k = k + 1)
            (altWedge (dzForm n j) (pointwiseBidegreeProj n k p (localDz α w j))) := by
    intro p hp
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hdiffp : DifferentiableAt ℝ (fun y ↦ pointwiseBidegreeProj n k p (α y)) w :=
      (pointwiseBidegreeProj n k p).differentiableAt.comp w hα
    rw [extDeriv_eq_sum_dz_add_dzBar hdiffp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdz := localDz_comp_clm (pointwiseBidegreeProj n k p)
      (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hα j
    have hdzb := localDzBar_comp_clm (pointwiseBidegreeProj n k p)
      (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hα j
    have hp1 : pointwiseBidegreeProj n k p (pointwiseBidegreeProj n k p (localDz α w j)) =
        pointwiseBidegreeProj n k p (localDz α w j) := by
      simpa using pointwiseBidegreeProj_comp (p₁ := p) (p₂ := p) (localDz α w j)
    have hp2 : pointwiseBidegreeProj n k p (pointwiseBidegreeProj n k p (localDzBar α w j)) =
        pointwiseBidegreeProj n k p (localDzBar α w j) := by
      simpa using pointwiseBidegreeProj_comp (p₁ := p) (p₂ := p) (localDzBar α w j)
    rw [map_add, hdz, hdzb, ← pointwiseBidegreeProj_altWedge_dzBarForm_26b hple j hp2,
      pointwiseBidegreeProj_comp, ite_eq_right (by omega : p + 1 ≠ p), add_zero,
      pointwiseBidegreeProj_altWedge_dzForm_26b hple j hp1]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum_w :
      ∑ p ∈ Finset.range (k + 1),
          altDomCast (by omega : 1 + k = k + 1)
            (altWedge (dzForm n j) (pointwiseBidegreeProj n k p (localDz α w j))) =
        altDomCast (by omega : 1 + k = k + 1)
          (altWedge (dzForm n j)
            (∑ p ∈ Finset.range (k + 1), pointwiseBidegreeProj n k p (localDz α w j))) := by
    rw [← map_sum]; congr 1
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
        ∑ p ∈ s, altWedge (dzForm n j) (f p) = altWedge (dzForm n j) (∑ p ∈ s, f p) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]
    exact hgen (Finset.range (k + 1)) _
  rw [hsum_w, sum_pointwiseBidegreeProj]

lemma extDeriv_eq_localDel_add_localDbar {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    extDeriv α w = localDel α w + localDbar α w := by
  rw [extDeriv_eq_sum_dz_add_dzBar hα, localDel_eq_sum_dz hα, localDbar_eq_sum_dzBar hα,
    Finset.sum_add_distrib]

lemma localDel_eq_of_eventuallyEq {n k : ℕ}
    {F G : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (h : F =ᶠ[𝓝 w] G) :
    localDel F w = localDel G w := by
  dsimp only [localDel]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact (h.fun_comp (pointwiseBidegreeProj n k p)).extDeriv_eq

lemma localDel_pullback {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {z₀ : Fin n → ℂ}
    (hη : DifferentiableAt ℝ η (Φ z₀))
    (hΦ : ContDiffAt ℝ ω Φ z₀)
    (hΦ_I : ∀ᶠ z in 𝓝 z₀, ∀ v, fderiv ℝ Φ z (Complex.I • v) = Complex.I • fderiv ℝ Φ z v) :
    localDel (fun z ↦ (η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) z₀ =
      (localDel η (Φ z₀)).compContinuousLinearMap (fderiv ℝ Φ z₀) := by
  dsimp only [localDel]
  have hsum_comp :
      (∑ p ∈ Finset.range (k + 1),
        pointwiseBidegreeProj n (k + 1) (p + 1)
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) =
      ∑ p ∈ Finset.range (k + 1),
        (pointwiseBidegreeProj n (k + 1) (p + 1)
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) := by ext v; simp
  rw [hsum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner :
      (fun z ↦ pointwiseBidegreeProj n k p ((η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z))) =ᶠ[
        𝓝 z₀]
      fun z ↦ (pointwiseBidegreeProj n k p (η (Φ z))).compContinuousLinearMap (fderiv ℝ Φ z) := by
    filter_upwards [hΦ_I] with z hz
    exact (pointwiseBidegreeProj_compCLM (η (Φ z)) (fderiv ℝ Φ z) hz).symm
  let fp : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun y ↦ pointwiseBidegreeProj n k p (η y)
  have hfp : DifferentiableAt ℝ fp (Φ z₀) :=
    (pointwiseBidegreeProj n k p).differentiableAt.comp (Φ z₀) hη
  rw [hinner.extDeriv_eq, extDeriv_pullback hfp hΦ (by simp),
    ← pointwiseBidegreeProj_compCLM _ (fderiv ℝ Φ z₀) hΦ_I.self_of_nhds]

lemma localDbar_pullback_eventually {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {z₀ : Fin n → ℂ}
    (hη : DifferentiableAt ℝ η (Φ z₀))
    (hΦ : ContDiffAt ℝ ω Φ z₀)
    (hΦ_I : ∀ᶠ z in 𝓝 z₀, ∀ v, fderiv ℝ Φ z (Complex.I • v) = Complex.I • fderiv ℝ Φ z v) :
    localDbar (fun z ↦ (η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) z₀ =
      (localDbar η (Φ z₀)).compContinuousLinearMap (fderiv ℝ Φ z₀) := by
  dsimp only [localDbar]
  have hsum_comp :
      (∑ p ∈ Finset.range (k + 1),
        pointwiseBidegreeProj n (k + 1) p
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) =
      ∑ p ∈ Finset.range (k + 1),
        (pointwiseBidegreeProj n (k + 1) p
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) := by ext v; simp
  rw [hsum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner :
      (fun z ↦ pointwiseBidegreeProj n k p ((η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z))) =ᶠ[
        𝓝 z₀]
      fun z ↦ (pointwiseBidegreeProj n k p (η (Φ z))).compContinuousLinearMap (fderiv ℝ Φ z) := by
    filter_upwards [hΦ_I] with z hz
    exact (pointwiseBidegreeProj_compCLM (η (Φ z)) (fderiv ℝ Φ z) hz).symm
  let fp : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun y ↦ pointwiseBidegreeProj n k p (η y)
  have hfp : DifferentiableAt ℝ fp (Φ z₀) :=
    (pointwiseBidegreeProj n k p).differentiableAt.comp (Φ z₀) hη
  rw [hinner.extDeriv_eq, extDeriv_pullback hfp hΦ (by simp),
    ← pointwiseBidegreeProj_compCLM _ (fderiv ℝ Φ z₀) hΦ_I.self_of_nhds]

lemma localDbar_add {n k : ℕ}
    {α β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) (hβ : DifferentiableAt ℝ β w) :
    localDbar (fun y ↦ α y + β y) w = localDbar α w + localDbar β w := by
  rw [localDbar_eq_sum_dzBar (hα.fun_add hβ), localDbar_eq_sum_dzBar hα, localDbar_eq_sum_dzBar hβ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdzb : localDzBar (fun y ↦ α y + β y) w j = localDzBar α w j + localDzBar β w j := by
    dsimp only [localDzBar]
    change (1 / 2 : ℂ) • (fderiv ℝ (α + β) w _ + Complex.I • fderiv ℝ (α + β) w _) = _
    rw [(hα.hasFDerivAt.add hβ.hasFDerivAt).fderiv, _root_.add_apply, _root_.add_apply]
    simp only [smul_add]; abel
  rw [hdzb, altWedge_add_right, map_add]

lemma localDel_add {n k : ℕ}
    {α β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) (hβ : DifferentiableAt ℝ β w) :
    localDel (fun y ↦ α y + β y) w = localDel α w + localDel β w := by
  rw [localDel_eq_sum_dz (hα.fun_add hβ), localDel_eq_sum_dz hα, localDel_eq_sum_dz hβ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdz : localDz (fun y ↦ α y + β y) w j = localDz α w j + localDz β w j := by
    dsimp only [localDz]
    change (1 / 2 : ℂ) • (fderiv ℝ (α + β) w _ - Complex.I • fderiv ℝ (α + β) w _) = _
    rw [(hα.hasFDerivAt.add hβ.hasFDerivAt).fderiv, _root_.add_apply, _root_.add_apply]
    simp only [smul_add, smul_sub]; abel
  rw [hdz, altWedge_add_right, map_add]

/-- Multiplication by a holomorphic function commutes with `localDbar`! -/
theorem localDbar_smul_hol {n k : ℕ} {f : (Fin n → ℂ) → ℂ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f w) (hα : DifferentiableAt ℝ α w) :
    localDbar (fun y ↦ f y • α y) w = f w • localDbar α w := by
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ f y • α y) w :=
    differentiableAt_altForm_of_apply fun v ↦
      (hf.restrictScalars ℝ).mul
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hα)
  rw [localDbar_eq_sum_dzBar hprod_diff, localDbar_eq_sum_dzBar hα, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdzb : localDzBar (fun y ↦ f y • α y) w j = f w • localDzBar α w j := by
    ext v
    have hev : ∀ (β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
        DifferentiableAt ℝ β w →
        localDzBar β w j v =
          (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ β y v) w (stdRealBasis n ⟨2 * j.val, by omega⟩) +
            Complex.I * fderiv ℝ (fun y ↦ β y v) w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) :=
      fun β hβ ↦ by
        dsimp only [localDzBar]
        have h1 : ∀ u, fderiv ℝ β w u v = fderiv ℝ (fun y ↦ β y v) w u := fun u ↦ by
          have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).hasFDerivAt.comp w
            hβ.hasFDerivAt).fderiv
          exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
        change (1 / 2 : ℂ) * (fderiv ℝ β w _ v + Complex.I * fderiv ℝ β w _ v) = _
        rw [h1, h1]
    rw [hev _ hprod_diff, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hev _ hα]
    have hαv : DifferentiableAt ℝ (fun y ↦ α y v) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hα
    have hmul := (hf.hasFDerivAt.restrictScalars ℝ).fun_mul hαv.hasFDerivAt
    have hfun : (fun y ↦ (f y • α y) v) = fun y ↦ f y * α y v := rfl
    rw [hfun, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_eq_mul, stdRealBasis_even, stdRealBasis_odd]
    have hodd : (Pi.single j Complex.I : Fin n → ℂ) = Complex.I • Pi.single j (1 : ℂ) := by
      ext m; by_cases hm : m = j <;> simp [hm]
    rw [hodd, (fderiv ℂ f w).map_smul, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * (α w v) * (fderiv ℂ f w (Pi.single j (1 : ℂ))) *
      Complex.I_mul_I
  rw [hdzb, altWedge_smul_right, altDomCast_smul_complex]

/-- Multiplication by an antiholomorphic function `star ∘ h` commutes with `localDel`!
(Key trick for 6-line `bundle_compat` of the Chern connection `(1, 0)`-operator `∂_E`!) -/
theorem localDel_smul_antihol {n k : ℕ} {h : (Fin n → ℂ) → ℂ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hh : DifferentiableAt ℂ h w) (hα : DifferentiableAt ℝ α w) :
    localDel (fun y ↦ star (h y) • α y) w = star (h w) • localDel α w := by
  have hstar_fd : HasFDerivAt (fun y ↦ star (h y))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ h w).restrictScalars ℝ)) w :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w (hh.hasFDerivAt.restrictScalars ℝ)
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ star (h y) • α y) w :=
    differentiableAt_altForm_of_apply fun v ↦
      hstar_fd.differentiableAt.mul
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hα)
  rw [localDel_eq_sum_dz hprod_diff, localDel_eq_sum_dz hα, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdz : localDz (fun y ↦ star (h y) • α y) w j = star (h w) • localDz α w j := by
    ext v
    have hev : ∀ (β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
        DifferentiableAt ℝ β w →
        localDz β w j v =
          (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ β y v) w (stdRealBasis n ⟨2 * j.val, by omega⟩) -
            Complex.I * fderiv ℝ (fun y ↦ β y v) w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) :=
      fun β hβ ↦ by
        dsimp only [localDz]
        have h1 : ∀ u, fderiv ℝ β w u v = fderiv ℝ (fun y ↦ β y v) w u := fun u ↦ by
          have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).hasFDerivAt.comp w
            hβ.hasFDerivAt).fderiv
          exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
        change (1 / 2 : ℂ) * (fderiv ℝ β w _ v - Complex.I * fderiv ℝ β w _ v) = _
        rw [h1, h1]
    rw [hev _ hprod_diff, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hev _ hα]
    have hαv : DifferentiableAt ℝ (fun y ↦ α y v) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hα
    have hmul := hstar_fd.fun_mul hαv.hasFDerivAt
    have hfun : (fun y ↦ (star (h y) • α y) v) = fun y ↦ star (h y) * α y v := rfl
    rw [hfun, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, stdRealBasis_even, stdRealBasis_odd]
    have hodd : (Pi.single j Complex.I : Fin n → ℂ) = Complex.I • Pi.single j (1 : ℂ) := by
      ext m; by_cases hm : m = j <;> simp [hm]
    rw [hodd, (fderiv ℂ h w).map_smul, smul_eq_mul, map_mul, Complex.conj_I]
    linear_combination (1 / 2 : ℂ) * (α w v) *
      (starRingEnd ℂ (fderiv ℂ h w (Pi.single j (1 : ℂ)))) * Complex.I_mul_I
  rw [hdz, altWedge_smul_right, altDomCast_smul_complex]

lemma localDbar_bidegree {n k p : ℕ} (hp : p ≤ k)
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w)
    (hbi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj n k p (α y) = α y) :
    pointwiseBidegreeProj n (k + 1) p (localDbar α w) = localDbar α w := by
  rw [localDbar_eq_sum_dzBar hα, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdzb_bi : pointwiseBidegreeProj n k p (localDzBar α w j) = localDzBar α w j := by
    rw [← localDzBar_comp_clm (pointwiseBidegreeProj n k p)
      (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hα j]
    dsimp only [localDzBar]
    rw [Filter.EventuallyEq.fderiv_eq hbi]
  exact pointwiseBidegreeProj_altWedge_dzBarForm_26b hp j hdzb_bi

lemma localDel_bidegree {n k p : ℕ} (hp : p ≤ k)
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w)
    (hbi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj n k p (α y) = α y) :
    pointwiseBidegreeProj n (k + 1) (p + 1) (localDel α w) = localDel α w := by
  rw [localDel_eq_sum_dz hα, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdz_bi : pointwiseBidegreeProj n k p (localDz α w j) = localDz α w j := by
    rw [← localDz_comp_clm (pointwiseBidegreeProj n k p)
      (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hα j]
    dsimp only [localDz]
    rw [Filter.EventuallyEq.fderiv_eq hbi]
  exact pointwiseBidegreeProj_altWedge_dzForm_26b hp j hdz_bi

/-- Local double-complex identities on any open set `U ⊆ ℂ^n`:
`∂² = 0`, `∂̄² = 0`, and `∂ ∂̄ + ∂̄ ∂ = 0` for every `C^∞` local `k`-form on `U`! -/
theorem localDolbeault_identities {n k : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} (hα : ContDiffOn ℝ ∞ α U)
    {w : Fin n → ℂ} (hw : w ∈ U) :
    localDel (localDel α) w = 0 ∧
    localDbar (localDbar α) w = 0 ∧
    localDel (localDbar α) w + localDbar (localDel α) w = 0 := by
  have hpure : ∀ p ∈ Finset.range (k + 1),
      let β := fun y ↦ pointwiseBidegreeProj n k p (α y)
      localDel (localDel β) w = 0 ∧
      localDbar (localDbar β) w = 0 ∧
      localDel (localDbar β) w + localDbar (localDel β) w = 0 := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ_cd : ContDiffOn ℝ ∞ β U :=
      (pointwiseBidegreeProj n k p).contDiff.comp_contDiffOn hα
    have hdβ_cd : ContDiffOn ℝ ∞ (localDel β) U := contDiffOn_localDel_of_open hU hβ_cd
    have hbβ_cd : ContDiffOn ℝ ∞ (localDbar β) U := contDiffOn_localDbar_of_open hU hβ_cd
    have hβ_bi : ∀ y ∈ U, pointwiseBidegreeProj n k p (β y) = β y := fun y _ ↦ by
      simpa [β] using pointwiseBidegreeProj_comp (p₁ := p) (p₂ := p) (α y)
    have hdβ_bi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj n (k + 1) (p + 1) (localDel β y) =
        localDel β y := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact localDel_bidegree hple ((hβ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        (by filter_upwards [hU.mem_nhds hy] with q hq; exact hβ_bi q hq)
    have hbβ_bi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj n (k + 1) p (localDbar β y) =
        localDbar β y := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact localDbar_bidegree hple ((hβ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        (by filter_upwards [hU.mem_nhds hy] with q hq; exact hβ_bi q hq)
    have hdβ_diff : DifferentiableAt ℝ (localDel β) w :=
      (hdβ_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hbβ_diff : DifferentiableAt ℝ (localDbar β) w :=
      (hbβ_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hdd := localDel_bidegree (by omega : p + 1 ≤ k + 1) hdβ_diff hdβ_bi
    have hbb := localDbar_bidegree (by omega : p ≤ k + 1) hbβ_diff hbβ_bi
    have hdb := localDel_bidegree (by omega : p ≤ k + 1) hbβ_diff hbβ_bi
    have hbd := localDbar_bidegree (by omega : p + 1 ≤ k + 1) hdβ_diff hdβ_bi
    have hev_ext : extDeriv β =ᶠ[𝓝 w] fun y ↦ localDel β y + localDbar β y := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact extDeriv_eq_localDel_add_localDbar
        ((hβ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
    have hsum0 : localDel (localDel β) w +
        (localDel (localDbar β) w + localDbar (localDel β) w) +
        localDbar (localDbar β) w = 0 := by
      have hsq : extDeriv (extDeriv β) w = 0 :=
        extDeriv_extDeriv_apply ((hβ_cd.contDiffAt (hU.mem_nhds hw)).of_le
          (by simp : (2 : WithTop ℕ∞) ≤ ∞)) (by norm_num)
      rw [hev_ext.extDeriv_eq, extDeriv_eq_localDel_add_localDbar (hdβ_diff.fun_add hbβ_diff),
        localDel_add hdβ_diff hbβ_diff, localDbar_add hdβ_diff hbβ_diff] at hsq
      rw [← hsq]; abel
    have hkill : ∀ {q r : ℕ} {η : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ},
        pointwiseBidegreeProj n (k + 2) r η = η → q ≠ r →
        pointwiseBidegreeProj n (k + 2) q η = 0 := fun hη hqr ↦ by
      rw [← hη, pointwiseBidegreeProj_comp, ite_eq_right hqr]
    have h1 : localDel (localDel β) w = 0 := by
      have h := congrArg (pointwiseBidegreeProj n (k + 2) (p + 2)) hsum0
      rw [map_add, map_add, map_add, map_zero, hdd, hkill hdb (by omega), hkill hbd (by omega),
        hkill hbb (by omega)] at h
      simpa using h
    have h2 : localDbar (localDbar β) w = 0 := by
      have h := congrArg (pointwiseBidegreeProj n (k + 2) p) hsum0
      rw [map_add, map_add, map_add, map_zero, hkill hdd (by omega), hkill hdb (by omega),
        hkill hbd (by omega), hbb] at h
      simpa using h
    have h3 : localDel (localDbar β) w + localDbar (localDel β) w = 0 := by
      rw [h1, h2, zero_add, add_zero] at hsum0; exact hsum0
    exact ⟨h1, h2, h3⟩
  have hsum_α : α = fun y ↦ ∑ p ∈ Finset.range (k + 1), pointwiseBidegreeProj n k p (α y) :=
    funext fun y ↦ (sum_pointwiseBidegreeProj (α y)).symm
  have hdel_sum : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
      (∀ p ∈ s, ContDiffOn ℝ ∞ (f p) U) →
      ∀ y ∈ U, localDel (fun q ↦ ∑ p ∈ s, f p q) y = ∑ p ∈ s, localDel (f p) y := by
    intro s f hf y hy; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun q : Fin n → ℂ ↦ ∑ p ∈ (∅ : Finset ℕ), f p q) =
          fun _ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := funext fun _ ↦ rfl
      rw [h0, Finset.sum_empty, localDel_eq_sum_dz (differentiableAt_const _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : localDz (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) y j = 0 := by
        simp [localDz]
      rw [this, altWedge_zero_right_form, map_zero]
    | insert a s ha ih =>
      have hfn : (fun q ↦ ∑ p ∈ insert a s, f p q) =
          fun q ↦ f a q + ∑ p ∈ s, f p q := funext fun q ↦ Finset.sum_insert ha
      have hfa : DifferentiableAt ℝ (f a) y :=
        ((hf a (Finset.mem_insert_self a s)).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hfs : ContDiffOn ℝ ∞ (fun q ↦ ∑ p ∈ s, f p q) U :=
        ContDiffOn.sum fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
      rw [hfn, localDel_add hfa ((hfs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)),
        Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]
  have hdbar_sum : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
      (∀ p ∈ s, ContDiffOn ℝ ∞ (f p) U) →
      ∀ y ∈ U, localDbar (fun q ↦ ∑ p ∈ s, f p q) y = ∑ p ∈ s, localDbar (f p) y := by
    intro s f hf y hy; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun q : Fin n → ℂ ↦ ∑ p ∈ (∅ : Finset ℕ), f p q) =
          fun _ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := funext fun _ ↦ rfl
      rw [h0, Finset.sum_empty, localDbar_eq_sum_dzBar (differentiableAt_const _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : localDzBar (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) y j = 0 := by
        simp [localDzBar]
      rw [this, altWedge_zero_right_form, map_zero]
    | insert a s ha ih =>
      have hfn : (fun q ↦ ∑ p ∈ insert a s, f p q) =
          fun q ↦ f a q + ∑ p ∈ s, f p q := funext fun q ↦ Finset.sum_insert ha
      have hfa : DifferentiableAt ℝ (f a) y :=
        ((hf a (Finset.mem_insert_self a s)).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hfs : ContDiffOn ℝ ∞ (fun q ↦ ∑ p ∈ s, f p q) U :=
        ContDiffOn.sum fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
      rw [hfn, localDbar_add hfa ((hfs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)),
        Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]
  have hdel_sum1 : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)),
      (∀ p ∈ s, DifferentiableAt ℝ (f p) w) →
      localDel (fun q ↦ ∑ p ∈ s, f p q) w = ∑ p ∈ s, localDel (f p) w := by
    intro s f hf; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun q : Fin n → ℂ ↦ ∑ p ∈ (∅ : Finset ℕ), f p q) =
          fun _ ↦ (0 : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) := funext fun _ ↦ rfl
      rw [h0, Finset.sum_empty, localDel_eq_sum_dz (differentiableAt_const _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : localDz (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) w j = 0 := by
        simp [localDz]
      rw [this, altWedge_zero_right_form, map_zero]
    | insert a s ha ih =>
      have hfn : (fun q ↦ ∑ p ∈ insert a s, f p q) =
          fun q ↦ f a q + ∑ p ∈ s, f p q := funext fun q ↦ Finset.sum_insert ha
      rw [hfn, localDel_add (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
        Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]
  have hdbar_sum1 : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)),
      (∀ p ∈ s, DifferentiableAt ℝ (f p) w) →
      localDbar (fun q ↦ ∑ p ∈ s, f p q) w = ∑ p ∈ s, localDbar (f p) w := by
    intro s f hf; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun q : Fin n → ℂ ↦ ∑ p ∈ (∅ : Finset ℕ), f p q) =
          fun _ ↦ (0 : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) := funext fun _ ↦ rfl
      rw [h0, Finset.sum_empty, localDbar_eq_sum_dzBar (differentiableAt_const _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : localDzBar (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) w j =
          0 := by
        simp [localDzBar]
      rw [this, altWedge_zero_right_form, map_zero]
    | insert a s ha ih =>
      have hfn : (fun q ↦ ∑ p ∈ insert a s, f p q) =
          fun q ↦ f a q + ∑ p ∈ s, f p q := funext fun q ↦ Finset.sum_insert ha
      rw [hfn, localDbar_add (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
        Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]
  have hβ_cd : ∀ p, ContDiffOn ℝ ∞ (fun y ↦ pointwiseBidegreeProj n k p (α y)) U := fun p ↦
    (pointwiseBidegreeProj n k p).contDiff.comp_contDiffOn hα
  have hev_del : localDel α =ᶠ[𝓝 w] fun y ↦
      ∑ p ∈ Finset.range (k + 1),
        localDel (fun q ↦ pointwiseBidegreeProj n k p (α q)) y := by
    filter_upwards [hU.mem_nhds hw] with y hy
    conv_lhs => rw [hsum_α]
    exact hdel_sum (Finset.range (k + 1)) _ (fun p _ ↦ hβ_cd p) y hy
  have hev_dbar : localDbar α =ᶠ[𝓝 w] fun y ↦
      ∑ p ∈ Finset.range (k + 1),
        localDbar (fun q ↦ pointwiseBidegreeProj n k p (α q)) y := by
    filter_upwards [hU.mem_nhds hw] with y hy
    conv_lhs => rw [hsum_α]
    exact hdbar_sum (Finset.range (k + 1)) _ (fun p _ ↦ hβ_cd p) y hy
  have hdel_diff : ∀ p,
      DifferentiableAt ℝ (localDel (fun q ↦ pointwiseBidegreeProj n k p (α q))) w := fun p ↦
    ((contDiffOn_localDel_of_open hU (hβ_cd p)).contDiffAt
      (hU.mem_nhds hw)).differentiableAt (by simp)
  have hdbar_diff : ∀ p,
      DifferentiableAt ℝ (localDbar (fun q ↦ pointwiseBidegreeProj n k p (α q))) w := fun p ↦
    ((contDiffOn_localDbar_of_open hU (hβ_cd p)).contDiffAt
      (hU.mem_nhds hw)).differentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [localDel_eq_of_eventuallyEq hev_del, hdel_sum1 _ _ fun p _ ↦ hdel_diff p]
    exact Finset.sum_eq_zero fun p hp ↦ (hpure p hp).1
  · rw [localDbar_eq_of_eventuallyEq hev_dbar, hdbar_sum1 _ _ fun p _ ↦ hdbar_diff p]
    exact Finset.sum_eq_zero fun p hp ↦ (hpure p hp).2.1
  · rw [localDel_eq_of_eventuallyEq hev_dbar, localDbar_eq_of_eventuallyEq hev_del,
      hdel_sum1 _ _ fun p _ ↦ hdbar_diff p, hdbar_sum1 _ _ fun p _ ↦ hdel_diff p,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p hp ↦ (hpure p hp).2.2

open Classical in
/-- **Global Twisted Antiholomorphic Differential `∂̄_E : Ω^k(M, E) →ₗ[ℂ] Ω^{k+1}(M, E)`**:
acts componentwise as `localDbar` in every holomorphic trivialization `E.cover i` (well-defined
across overlaps because `E.trans i j` is holomorphic!). -/
def lbDbar (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E (k + 1) where
  toFun α :=
    { inChart := fun i e he w ↦
        if w ∈ e.target ∧ e.symm w ∈ E.cover i then localDbar (α.inChart i e he) w else 0
      zero_outside := fun i e _ w hw ↦ by
        have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover i) := not_and_or.mpr hw
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      contDiffOn := fun i e he ↦ by
        let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
        have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
        exact (contDiffOn_localDbar_of_open hVi_open (α.contDiffOn i e he)).congr fun w hw ↦ by
          have hw1 : w ∈ e.target := hw.1
          have hw2 : e.symm w ∈ E.cover i := hw.2
          simp only [hw1, hw2, and_self, ↓reduceIte]
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        have hw1a : w ∈ e₁.target := hw.1
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        have hw2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        have hw2b : e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i := by rwa [hpt]
        simp only [hw1a, hi, hw2a, hw2b, and_self, ↓reduceIte]
        let τ := e₁.symm.trans e₂
        let W : Set (Fin d → ℂ) := τ.source ∩ e₁.symm ⁻¹' (E.cover i : Set M)
        have hW_open : IsOpen W := by
          have : W = τ.source ∩ (e₁.target ∩ e₁.symm ⁻¹' (E.cover i : Set M)) := by
            ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
          rw [this]
          exact τ.open_source.inter (e₁.isOpen_inter_preimage_symm (E.cover i).isOpen)
        have hev : α.inChart i e₁ he₁ =ᶠ[𝓝 w]
            fun y ↦ (α.inChart i e₂ he₂ (τ y)).compContinuousLinearMap (fderiv ℝ τ y) := by
          filter_upwards [hW_open.mem_nhds ⟨hw, hi⟩] with y hy
          exact (α.pullback_compat i e₁ he₁ e₂ he₂ y hy.1 hy.2).symm
        let V₂ : Set (Fin d → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (E.cover i : Set M)
        have hV₂_open : IsOpen V₂ := e₂.isOpen_inter_preimage_symm (E.cover i).isOpen
        have hα₂_diff : DifferentiableAt ℝ (α.inChart i e₂ he₂) (τ w) :=
          ((α.contDiffOn i e₂ he₂).contDiffAt (hV₂_open.mem_nhds ⟨hw2a, hw2b⟩)).differentiableAt
            (by simp)
        have hτ_hol : ContDiffOn ℂ ω τ τ.source := holChartTransition_contDiffOn he₁ he₂
        have hτ_cdR : ContDiffAt ℝ ω τ w :=
          (hτ_hol.contDiffAt (τ.open_source.mem_nhds hw)).restrict_scalars ℝ
        have hτ_I : ∀ᶠ y in 𝓝 w, ∀ v,
            fderiv ℝ τ y (Complex.I • v) = Complex.I • fderiv ℝ τ y v := by
          filter_upwards [τ.open_source.mem_nhds hw] with y hy v
          exact chartTransition_fderiv_real_I_smul he₁ he₂ hy v
        rw [localDbar_eq_of_eventuallyEq hev, localDbar_pullback_eventually hα₂_diff hτ_cdR hτ_I]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        simp only [hw, hi, hj, and_self, ↓reduceIte]
        let Vij : Set (Fin d → ℂ) :=
          e.target ∩ e.symm ⁻¹' ((E.cover i : Set M) ∩ (E.cover j : Set M))
        have hVij_open : IsOpen Vij :=
          e.isOpen_inter_preimage_symm ((E.cover i).isOpen.inter (E.cover j).isOpen)
        have hwVij : w ∈ Vij := ⟨hw, hi, hj⟩
        have hev : α.inChart i e he =ᶠ[𝓝 w]
            fun y ↦ (E.trans i j ∘ e.symm) y • α.inChart j e he y := by
          filter_upwards [hVij_open.mem_nhds hwVij] with y hy
          exact α.bundle_compat i j e he y hy.1 hy.2.1 hy.2.2
        have hg_diff : DifferentiableAt ℂ (E.trans i j ∘ e.symm) w :=
          ((E.trans_hol i j e he).contDiffAt (hVij_open.mem_nhds hwVij)).differentiableAt (by simp)
        let Vj : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover j : Set M)
        have hVj_open : IsOpen Vj := e.isOpen_inter_preimage_symm (E.cover j).isOpen
        have hαj_diff : DifferentiableAt ℝ (α.inChart j e he) w :=
          ((α.contDiffOn j e he).contDiffAt (hVj_open.mem_nhds ⟨hw, hj⟩)).differentiableAt (by simp)
        rw [localDbar_eq_of_eventuallyEq hev, localDbar_smul_hol hg_diff hαj_diff]
        rfl }
  map_add' α β := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hα : DifferentiableAt ℝ (α.inChart i e he) w :=
      ((α.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    have hβ : DifferentiableAt ℝ (β.inChart i e he) w :=
      ((β.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        localDbar (fun y ↦ α.inChart i e he y + β.inChart i e he y) w else 0) =
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then localDbar (α.inChart i e he) w else 0) +
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then localDbar (β.inChart i e he) w else 0)
    simp only [hw, hi, and_self, ↓reduceIte, localDbar_add hα hβ]
  map_smul' c α := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hα : DifferentiableAt ℝ (α.inChart i e he) w :=
      ((α.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        localDbar (fun y ↦ c • α.inChart i e he y) w else 0) =
      c • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then localDbar (α.inChart i e he) w else 0)
    simp only [hw, hi, and_self, ↓reduceIte, localDbar_smul_hol (differentiableAt_const c) hα]

open Classical in
lemma lbDbar_inChart_of_mem {E : HermHolLineBundle d M} {k : ℕ} (α : LineBundleCInfForm E k)
    (i : Fin E.numOpens) {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbDbar E k α).inChart i e he w = localDbar (α.inChart i e he) w := by
  dsimp only [lbDbar, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, hi, and_self, ↓reduceIte]

lemma lbDbar_castDeg {E : HermHolLineBundle d M} {a b : ℕ} (h : a = b)
    (α : LineBundleCInfForm E a) :
    lbDbar E b (LineBundleCInfForm.castDeg h α) =
      LineBundleCInfForm.castDeg (congrArg (· + 1) h) (lbDbar E a α) := by
  subst h; rw [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.castDeg_rfl]

theorem lbDbar_sq {E : HermHolLineBundle d M} {k : ℕ} (α : LineBundleCInfForm E k) :
    lbDbar E (k + 1) (lbDbar E k α) = 0 := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
  have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
  have hev : (lbDbar E k α).inChart i e he =ᶠ[𝓝 w] localDbar (α.inChart i e he) := by
    filter_upwards [hVi_open.mem_nhds ⟨hw, hi⟩] with y hy
    exact lbDbar_inChart_of_mem α i he hy.1 hy.2
  rw [lbDbar_inChart_of_mem _ i he hw hi, localDbar_eq_of_eventuallyEq hev,
    (localDolbeault_identities hVi_open (α.contDiffOn i e he) ⟨hw, hi⟩).2.1]
  rfl

lemma lbDbar_mem_bidegreeForms {E : HermHolLineBundle d M} {k p : ℕ} (hp : p ≤ k)
    {α : LineBundleCInfForm E k} (hα : α ∈ LineBundleBidegreeForms E k p) :
    lbDbar E k α ∈ LineBundleBidegreeForms E (k + 1) p := by
  rw [mem_lbBidegreeForms_iff]
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
  have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
  have hα_diff : DifferentiableAt ℝ (α.inChart i e he) w :=
    ((α.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
  have hα_bi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj d k p (α.inChart i e he y) =
      α.inChart i e he y := Filter.Eventually.of_forall fun y ↦
    congrArg (fun γ ↦ γ.inChart i e he y) (mem_lbBidegreeForms_iff.mp hα)
  rw [lbBidegreeProj_inChart, lbDbar_inChart_of_mem α i he hw hi,
    localDbar_bidegree hp hα_diff hα_bi]

lemma lbDbar_toAddWeight (E : HermHolLineBundle d M) (ψ : M → ℝ)
    (hψ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    {k : ℕ} (α : LineBundleCInfForm E k) :
    lbDbar (E.addWeight ψ hψ) k (LineBundleCInfForm.toAddWeight E ψ hψ k α) =
      LineBundleCInfForm.toAddWeight E ψ hψ (k + 1) (lbDbar E k α) := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  rw [lbDbar_inChart_of_mem _ i he hw hi]
  change localDbar (α.inChart i e he) w = (lbDbar E k α).inChart i e he w
  exact (lbDbar_inChart_of_mem α i he hw hi).symm

open Classical in
/-- **Global Chern-Connection `(1, 0)`-Differential `∂_E : Ω^k(M, E) →ₗ[ℂ] Ω^{k+1}(M, E)`**:
locally `∂_E(α)_i = e^{φ_i} ∂(e^{-φ_i} α_i)`. Bundle compatibility follows directly from
`localDel_smul_antihol` and `E.metric_compat`! -/
def lbDel (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E (k + 1) where
  toFun α :=
    { inChart := fun i e he w ↦
        if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (Real.exp (E.weight i (e.symm w)) : ℂ) •
            localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w
        else 0
      zero_outside := fun i e _ w hw ↦ by
        have hnot : ¬ (w ∈ e.target ∧ e.symm w ∈ E.cover i) := not_and_or.mpr hw
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      contDiffOn := fun i e he ↦ by
        let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
        have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
        have hpos_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (E.weight i (e.symm y)) : ℂ)) Vi :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).exp
        have hneg_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
        have hwt_cd : ContDiffOn ℝ ∞
            (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) Vi :=
          ContDiffOn.smul (𝕜 := ℝ) hneg_cd (α.contDiffOn i e he)
        exact (ContDiffOn.smul (𝕜 := ℝ) hpos_cd
          (contDiffOn_localDel_of_open hVi_open hwt_cd)).congr fun w hw ↦ by
            have hw1 : w ∈ e.target := hw.1
            have hw2 : e.symm w ∈ E.cover i := hw.2
            simp only [hw1, hw2, and_self, ↓reduceIte]; rfl
      pullback_compat := fun i e₁ he₁ e₂ he₂ w hw hi ↦ by
        have hw1a : w ∈ e₁.target := hw.1
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        have hw2a : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        have hw2b : e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i := by rwa [hpt]
        simp only [hw1a, hi, hw2a, and_self, ↓reduceIte, hpt]
        let τ := e₁.symm.trans e₂
        let W : Set (Fin d → ℂ) := τ.source ∩ e₁.symm ⁻¹' (E.cover i : Set M)
        have hW_open : IsOpen W := by
          have : W = τ.source ∩ (e₁.target ∩ e₁.symm ⁻¹' (E.cover i : Set M)) := by
            ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
          rw [this]
          exact τ.open_source.inter (e₁.isOpen_inter_preimage_symm (E.cover i).isOpen)
        have hev : (fun y ↦ (Real.exp (-E.weight i (e₁.symm y)) : ℂ) • α.inChart i e₁ he₁ y) =ᶠ[
              𝓝 w]
            fun y ↦ ((Real.exp (-E.weight i (e₂.symm (τ y))) : ℂ) •
              α.inChart i e₂ he₂ (τ y)).compContinuousLinearMap (fderiv ℝ τ y) := by
          filter_upwards [hW_open.mem_nhds ⟨hw, hi⟩] with y hy
          have hpty : e₂.symm (τ y) = e₁.symm y := e₂.left_inv hy.1.2
          rw [hpty]
          ext v
          change (Real.exp (-E.weight i (e₁.symm y)) : ℂ) * α.inChart i e₁ he₁ y v =
            (Real.exp (-E.weight i (e₁.symm y)) : ℂ) *
              ((α.inChart i e₂ he₂ (τ y)).compContinuousLinearMap (fderiv ℝ τ y) v)
          rw [α.pullback_compat i e₁ he₁ e₂ he₂ y hy.1 hy.2]
        let V₂ : Set (Fin d → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (E.cover i : Set M)
        have hV₂_open : IsOpen V₂ := e₂.isOpen_inter_preimage_symm (E.cover i).isOpen
        have hneg₂_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e₂.symm y)) : ℂ)) V₂ :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e₂ he₂).neg.exp
        have hη₂_diff : DifferentiableAt ℝ
            (fun y ↦ (Real.exp (-E.weight i (e₂.symm y)) : ℂ) • α.inChart i e₂ he₂ y) (τ w) :=
          ((ContDiffOn.smul (𝕜 := ℝ) hneg₂_cd (α.contDiffOn i e₂ he₂)).contDiffAt
            (hV₂_open.mem_nhds ⟨hw2a, hw2b⟩)).differentiableAt (by simp)
        have hτ_hol : ContDiffOn ℂ ω τ τ.source := holChartTransition_contDiffOn he₁ he₂
        have hτ_cdR : ContDiffAt ℝ ω τ w :=
          (hτ_hol.contDiffAt (τ.open_source.mem_nhds hw)).restrict_scalars ℝ
        have hτ_I : ∀ᶠ y in 𝓝 w, ∀ v,
            fderiv ℝ τ y (Complex.I • v) = Complex.I • fderiv ℝ τ y v := by
          filter_upwards [τ.open_source.mem_nhds hw] with y hy v
          exact chartTransition_fderiv_real_I_smul he₁ he₂ hy v
        have hsm_pb : ∀ (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
            (c • η).compContinuousLinearMap (fderiv ℝ τ w) =
              c • (η.compContinuousLinearMap (fderiv ℝ τ w)) := fun _ _ ↦ by ext _; rfl
        rw [hsm_pb, localDel_eq_of_eventuallyEq hev, localDel_pullback hη₂_diff hτ_cdR hτ_I]
      bundle_compat := fun i j e he w hw hi hj ↦ by
        simp only [hw, hi, hj, and_self, ↓reduceIte]
        let Vij : Set (Fin d → ℂ) :=
          e.target ∩ e.symm ⁻¹' ((E.cover i : Set M) ∩ (E.cover j : Set M))
        have hVij_open : IsOpen Vij :=
          e.isOpen_inter_preimage_symm ((E.cover i).isOpen.inter (E.cover j).isOpen)
        have hwVij : w ∈ Vij := ⟨hw, hi, hj⟩
        have hfactor : ∀ {x : M}, x ∈ E.cover i → x ∈ E.cover j →
            (Real.exp (-E.weight i x) : ℂ) * E.trans i j x =
              star (E.trans j i x) * (Real.exp (-E.weight j x) : ℂ) := fun {x} hxi hxj ↦ by
          have hmc := congrArg (fun r : ℝ ↦ (r : ℂ)) (E.metric_compat i j hxi hxj)
          rw [Complex.ofReal_mul] at hmc
          have hns : ((Complex.normSq (E.trans i j x) : ℝ) : ℂ) =
              E.trans i j x * star (E.trans i j x) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hns] at hmc
          have hinv : star (E.trans i j x) * star (E.trans j i x) = 1 := by
            rw [← star_mul, E.trans_mul_symm j i hxj hxi, star_one]
          calc (Real.exp (-E.weight i x) : ℂ) * E.trans i j x
              = (Real.exp (-E.weight i x) : ℂ) * (E.trans i j x *
                  (star (E.trans i j x) * star (E.trans j i x))) := by rw [hinv, mul_one]
            _ = ((Real.exp (-E.weight i x) : ℂ) * (E.trans i j x * star (E.trans i j x))) *
                  star (E.trans j i x) := by ring
            _ = (Real.exp (-E.weight j x) : ℂ) * star (E.trans j i x) := by rw [hmc]
            _ = star (E.trans j i x) * (Real.exp (-E.weight j x) : ℂ) := by ring
        have hev : (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) =ᶠ[
              𝓝 w]
            fun y ↦ star ((E.trans j i ∘ e.symm) y) •
              ((Real.exp (-E.weight j (e.symm y)) : ℂ) • α.inChart j e he y) := by
          filter_upwards [hVij_open.mem_nhds hwVij] with y hy
          rw [α.bundle_compat i j e he y hy.1 hy.2.1 hy.2.2, smul_smul, smul_smul,
            hfactor hy.2.1 hy.2.2]; rfl
        have hji_diff : DifferentiableAt ℂ (E.trans j i ∘ e.symm) w := by
          have hhol := E.trans_hol j i e he
          have hVji_open : IsOpen
              (e.target ∩ e.symm ⁻¹' ((E.cover j : Set M) ∩ (E.cover i : Set M))) :=
            e.isOpen_inter_preimage_symm ((E.cover j).isOpen.inter (E.cover i).isOpen)
          exact (hhol.contDiffAt (hVji_open.mem_nhds ⟨hw, hj, hi⟩)).differentiableAt (by simp)
        let Vj : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover j : Set M)
        have hVj_open : IsOpen Vj := e.isOpen_inter_preimage_symm (E.cover j).isOpen
        have hnegj_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight j (e.symm y)) : ℂ)) Vj :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth j e he).neg.exp
        have hαj_diff : DifferentiableAt ℝ
            (fun y ↦ (Real.exp (-E.weight j (e.symm y)) : ℂ) • α.inChart j e he y) w :=
          ((ContDiffOn.smul (𝕜 := ℝ) hnegj_cd (α.contDiffOn j e he)).contDiffAt
            (hVj_open.mem_nhds ⟨hw, hj⟩)).differentiableAt (by simp)
        rw [localDel_eq_of_eventuallyEq hev, localDel_smul_antihol hji_diff hαj_diff,
          smul_smul, smul_smul]
        congr 1
        have hexp_i : (Real.exp (E.weight i (e.symm w)) : ℂ) *
            (Real.exp (-E.weight i (e.symm w)) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            Complex.ofReal_one]
        have hexp_j : (Real.exp (-E.weight j (e.symm w)) : ℂ) *
            (Real.exp (E.weight j (e.symm w)) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            Complex.ofReal_one]
        calc (Real.exp (E.weight i (e.symm w)) : ℂ) * star (E.trans j i (e.symm w))
            = (Real.exp (E.weight i (e.symm w)) : ℂ) *
                (star (E.trans j i (e.symm w)) * (Real.exp (-E.weight j (e.symm w)) : ℂ)) *
                (Real.exp (E.weight j (e.symm w)) : ℂ) := by
                  linear_combination -((Real.exp (E.weight i (e.symm w)) : ℂ) *
                    star (E.trans j i (e.symm w))) * hexp_j
          _ = (Real.exp (E.weight i (e.symm w)) : ℂ) *
                ((Real.exp (-E.weight i (e.symm w)) : ℂ) * E.trans i j (e.symm w)) *
                (Real.exp (E.weight j (e.symm w)) : ℂ) := by rw [← hfactor hi hj]
          _ = ((Real.exp (E.weight i (e.symm w)) : ℂ) * (Real.exp (-E.weight i (e.symm w)) : ℂ)) *
                (E.trans i j (e.symm w) * (Real.exp (E.weight j (e.symm w)) : ℂ)) := by ring
          _ = E.trans i j (e.symm w) * (Real.exp (E.weight j (e.symm w)) : ℂ) := by
                rw [hexp_i, one_mul] }
  map_add' α β := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hneg_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
    have hα : DifferentiableAt ℝ
        (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w :=
      ((ContDiffOn.smul (𝕜 := ℝ) hneg_cd (α.contDiffOn i e he)).contDiffAt
        (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    have hβ : DifferentiableAt ℝ
        (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • β.inChart i e he y) w :=
      ((ContDiffOn.smul (𝕜 := ℝ) hneg_cd (β.contDiffOn i e he)).contDiffAt
        (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (Real.exp (E.weight i (e.symm w)) : ℂ) •
          localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
            (α.inChart i e he y + β.inChart i e he y)) w else 0) =
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (Real.exp (E.weight i (e.symm w)) : ℂ) •
          localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w
        else 0) +
      (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (Real.exp (E.weight i (e.symm w)) : ℂ) •
          localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • β.inChart i e he y) w
        else 0)
    simp only [hw, hi, and_self, ↓reduceIte, smul_add, localDel_add hα hβ]
  map_smul' c α := LineBundleCInfForm.ext_on_mem fun i e he w hw hi ↦ by
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hneg_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
    have hα : DifferentiableAt ℝ
        (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w :=
      ((ContDiffOn.smul (𝕜 := ℝ) hneg_cd (α.contDiffOn i e he)).contDiffAt
        (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
    change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (Real.exp (E.weight i (e.symm w)) : ℂ) •
          localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
            (c • α.inChart i e he y)) w else 0) =
      c • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
        (Real.exp (E.weight i (e.symm w)) : ℂ) •
          localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w
        else 0)
    simp only [hw, hi, and_self, ↓reduceIte]
    have hfun : (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • (c • α.inChart i e he y)) =
        fun y ↦ star (star c) •
          ((Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) := by
      funext y; rw [star_star, smul_comm]
    rw [hfun, localDel_smul_antihol (differentiableAt_const (star c)) hα, star_star, smul_comm]

open Classical in
lemma lbDel_inChart_of_mem {E : HermHolLineBundle d M} {k : ℕ} (α : LineBundleCInfForm E k)
    (i : Fin E.numOpens) {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbDel E k α).inChart i e he w =
      (Real.exp (E.weight i (e.symm w)) : ℂ) •
        localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w := by
  dsimp only [lbDel, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, hi, and_self, ↓reduceIte]

lemma lbDel_castDeg {E : HermHolLineBundle d M} {a b : ℕ} (h : a = b)
    (α : LineBundleCInfForm E a) :
    lbDel E b (LineBundleCInfForm.castDeg h α) =
      LineBundleCInfForm.castDeg (congrArg (· + 1) h) (lbDel E a α) := by
  subst h; rw [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.castDeg_rfl]

theorem lbDel_sq {E : HermHolLineBundle d M} {k : ℕ} (α : LineBundleCInfForm E k) :
    lbDel E (k + 1) (lbDel E k α) = 0 := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
  have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
  have hneg_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
  have hwt_cd : ContDiffOn ℝ ∞
      (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) Vi :=
    ContDiffOn.smul (𝕜 := ℝ) hneg_cd (α.contDiffOn i e he)
  have hev : (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • (lbDel E k α).inChart i e he y) =ᶠ[
        𝓝 w]
      localDel (fun q ↦ (Real.exp (-E.weight i (e.symm q)) : ℂ) • α.inChart i e he q) := by
    filter_upwards [hVi_open.mem_nhds ⟨hw, hi⟩] with y hy
    rw [lbDel_inChart_of_mem α i he hy.1 hy.2, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [lbDel_inChart_of_mem _ i he hw hi, localDel_eq_of_eventuallyEq hev,
    (localDolbeault_identities hVi_open hwt_cd ⟨hw, hi⟩).1, smul_zero]
  rfl

lemma lbDel_mem_bidegreeForms {E : HermHolLineBundle d M} {k p : ℕ} (hp : p ≤ k)
    {α : LineBundleCInfForm E k} (hα : α ∈ LineBundleBidegreeForms E k p) :
    lbDel E k α ∈ LineBundleBidegreeForms E (k + 1) (p + 1) := by
  rw [mem_lbBidegreeForms_iff]
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
  have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
  have hneg_cd : ContDiffOn ℝ ∞ (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ)) Vi :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (E.weight_smooth i e he).neg.exp
  have hwt_diff : DifferentiableAt ℝ
      (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w :=
    ((ContDiffOn.smul (𝕜 := ℝ) hneg_cd (α.contDiffOn i e he)).contDiffAt
      (hVi_open.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
  have hwt_bi : ∀ᶠ y in 𝓝 w, pointwiseBidegreeProj d k p
      ((Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) =
      (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y :=
    Filter.Eventually.of_forall fun y ↦ by
      have hEq : pointwiseBidegreeProj d k p (α.inChart i e he y) = α.inChart i e he y :=
        congrArg (fun γ ↦ γ.inChart i e he y) (mem_lbBidegreeForms_iff.mp hα)
      rw [pointwiseBidegreeProj_smul_complex, hEq]
  rw [lbBidegreeProj_inChart, lbDel_inChart_of_mem α i he hw hi,
    pointwiseBidegreeProj_smul_complex, localDel_bidegree hp hwt_diff hwt_bi]

lemma lbCastDeg_mem_bidegreeForms {E : HermHolLineBundle d M} {a b p : ℕ} (h : a = b)
    {α : LineBundleCInfForm E a} (hα : α ∈ LineBundleBidegreeForms E a p) :
    LineBundleCInfForm.castDeg h α ∈ LineBundleBidegreeForms E b p := by
  subst h; rwa [LineBundleCInfForm.castDeg_rfl]

lemma lbHodgeStar_castDeg {a b : ℕ} (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (h : a = b) (α : LineBundleCInfForm E a) :
    lbHodgeStar g E b (LineBundleCInfForm.castDeg h α) =
      LineBundleCInfForm.castDeg (by omega : 2 * d - a = 2 * d - b) (lbHodgeStar g E a α) := by
  subst h; rw [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.castDeg_rfl]

lemma lbHodgeStar_castDeg_hodgeStar {a b : ℕ} (ha : a ≤ 2 * d) (hab : 2 * d - a = b)
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (ζ : LineBundleCInfForm E a) :
    lbHodgeStar g E b (LineBundleCInfForm.castDeg hab (lbHodgeStar g E a ζ)) =
      ((-1 : ℂ) ^ a) • LineBundleCInfForm.castDeg (by omega : a = 2 * d - b) ζ := by
  subst hab
  have hinv := lbHodgeStar_hodgeStar ha g E ζ
  apply LineBundleCInfForm.ext; intro i e he w; ext v
  have hpt := congrArg (fun f : LineBundleCInfForm E a ↦
      f.inChart i e he w (v ∘ finCongr (by omega : a = 2 * d - (2 * d - a)))) hinv
  have hfc :
      (v ∘ finCongr (by omega : a = 2 * d - (2 * d - a))) ∘
        finCongr (by omega : 2 * d - (2 * d - a) = a) = v := by funext j; rfl
  simpa only [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.inChart_castDeg,
    LineBundleCInfForm.inChart_smul, altDomCast_apply,
    ContinuousAlternatingMap.smul_apply, hfc] using hpt

/-- **Global Formal Adjoint `∂*_E = -⋆_E ∘ ∂̄_E ∘ ⋆_E`** on `LineBundleCInfForm E (k + 1)`. -/
def lbDelStar (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E (k + 1) →ₗ[ℂ] LineBundleCInfForm E k :=
  if hk : k + 1 ≤ 2 * d then
    -(((LineBundleCInfForm.castDeg
        (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)).toLinearMap.comp
      (lbHodgeStar g E (2 * d - (k + 1) + 1))).comp
      ((lbDbar E (2 * d - (k + 1))).comp (lbHodgeStar g E (k + 1))))
  else 0

/-- **Global Formal Adjoint `∂̄*_E = -⋆_E ∘ ∂_E ∘ ⋆_E`** on `LineBundleCInfForm E (k + 1)`. -/
def lbDbarStar (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E (k + 1) →ₗ[ℂ] LineBundleCInfForm E k :=
  if hk : k + 1 ≤ 2 * d then
    -(((LineBundleCInfForm.castDeg
        (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)).toLinearMap.comp
      (lbHodgeStar g E (2 * d - (k + 1) + 1))).comp
      ((lbDel E (2 * d - (k + 1))).comp (lbHodgeStar g E (k + 1))))
  else 0

theorem lbDelStar_sq (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (β : LineBundleCInfForm E (k + 2)) :
    lbDelStar g E k (lbDelStar g E (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * d
  · have hk1 : k + 1 ≤ 2 * d := by omega
    dsimp only [lbDelStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [lbHodgeStar_castDeg_hodgeStar (by omega) (by omega) g E,
      map_smul, lbDbar_castDeg, lbDbar_sq, map_zero, smul_zero, map_zero, map_zero]
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, map_zero, map_zero]

theorem lbDbarStar_sq (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (β : LineBundleCInfForm E (k + 2)) :
    lbDbarStar g E k (lbDbarStar g E (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * d
  · have hk1 : k + 1 ≤ 2 * d := by omega
    dsimp only [lbDbarStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [lbHodgeStar_castDeg_hodgeStar (by omega) (by omega) g E,
      map_smul, lbDel_castDeg, lbDel_sq, map_zero, smul_zero, map_zero, map_zero]
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, map_zero, map_zero]

lemma lbDelStar_mem_bidegreeForms {k r : ℕ} (hr : r ≤ k + 1)
    (g : KahlerManifoldMetric d M) {E : HermHolLineBundle d M} {β : LineBundleCInfForm E (k + 1)}
    (hβ : β ∈ LineBundleBidegreeForms E (k + 1) r) :
    (r = 0 → lbDelStar g E k β = 0) ∧
    (1 ≤ r → lbDelStar g E k β ∈ LineBundleBidegreeForms E k (r - 1)) := by
  by_cases hk : k + 1 ≤ 2 * d
  · by_cases hbound : r ≤ d ∧ k + 1 - r ≤ d
    · have hstar := lbHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdbar := lbDbar_mem_bidegreeForms (by omega) hstar
      constructor
      · intro hr0; subst hr0
        have hgt : d < (2 * d - (k + 1) + 1) - (d - (k + 1 - 0)) := by omega
        rw [lbBidegreeForms_eq_bot_of_gt (Or.inr hgt), Submodule.mem_bot] at hdbar
        dsimp only [lbDelStar]
        simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply, hdbar, map_zero,
          neg_zero]
      · intro hr1
        have hstar2 := lbHodgeStar_mem_bidegreeForms
          (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (by omega) g hdbar
        have hsub : d - (2 * d - (k + 1) + 1 - (d - (k + 1 - r))) = r - 1 := by omega
        rw [hsub] at hstar2
        dsimp only [lbDelStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (lbCastDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : d < r ∨ d < k + 1 - r := by omega
      rw [lbBidegreeForms_eq_bot_of_gt hgt, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

lemma lbDbarStar_mem_bidegreeForms {k r : ℕ} (hr : r ≤ k + 1)
    (g : KahlerManifoldMetric d M) {E : HermHolLineBundle d M} {β : LineBundleCInfForm E (k + 1)}
    (hβ : β ∈ LineBundleBidegreeForms E (k + 1) r) :
    (r = k + 1 → lbDbarStar g E k β = 0) ∧
    (r ≤ k → lbDbarStar g E k β ∈ LineBundleBidegreeForms E k r) := by
  by_cases hk : k + 1 ≤ 2 * d
  · by_cases hbound : r ≤ d ∧ k + 1 - r ≤ d
    · have hstar := lbHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdel := lbDel_mem_bidegreeForms (by omega) hstar
      constructor
      · intro hrk; subst hrk
        have hgt : d < d - (k + 1 - (k + 1)) + 1 := by omega
        rw [lbBidegreeForms_eq_bot_of_gt (Or.inl hgt), Submodule.mem_bot] at hdel
        dsimp only [lbDbarStar]
        simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply, hdel, map_zero,
          neg_zero]
      · intro hrk
        have hstar2 := lbHodgeStar_mem_bidegreeForms
          (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (by omega) g hdel
        have hsub : d - (2 * d - (k + 1) + 1 - (d - (k + 1 - r) + 1)) = r := by omega
        rw [hsub] at hstar2
        dsimp only [lbDbarStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (lbCastDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : d < r ∨ d < k + 1 - r := by omega
      rw [lbBidegreeForms_eq_bot_of_gt hgt, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

/-- **Twisted `∂̄`-Laplacian `Δ''_E = ∂̄_E ∂̄*_E + ∂̄*_E ∂̄_E`** on `LineBundleCInfForm E k`. -/
def lbLaplacianDbar (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) :
    (k : ℕ) → LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E k
  | 0 => (lbDbarStar g E 0).comp (lbDbar E 0)
  | k + 1 =>
      (lbDbar E k).comp (lbDbarStar g E k) + (lbDbarStar g E (k + 1)).comp (lbDbar E (k + 1))

/-- **Twisted `∂`-Laplacian `Δ'_E = ∂_E ∂*_E + ∂*_E ∂_E`** on `LineBundleCInfForm E k`. -/
def lbLaplacianDel (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) :
    (k : ℕ) → LineBundleCInfForm E k →ₗ[ℂ] LineBundleCInfForm E k
  | 0 => (lbDelStar g E 0).comp (lbDel E 0)
  | k + 1 =>
      (lbDel E k).comp (lbDelStar g E k) + (lbDelStar g E (k + 1)).comp (lbDel E (k + 1))

lemma lbLaplacianDbar_mem_bidegreeForms {k p : ℕ} (hp : p ≤ k)
    (g : KahlerManifoldMetric d M) {E : HermHolLineBundle d M} {α : LineBundleCInfForm E k}
    (hα : α ∈ LineBundleBidegreeForms E k p) :
    lbLaplacianDbar g E k α ∈ LineBundleBidegreeForms E k p := by
  cases k with
  | zero =>
    dsimp only [lbLaplacianDbar, LinearMap.comp_apply]
    exact (lbDbarStar_mem_bidegreeForms (by omega) g (lbDbar_mem_bidegreeForms hp hα)).2 hp
  | succ m =>
    dsimp only [lbLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    refine Submodule.add_mem _ ?_
      ((lbDbarStar_mem_bidegreeForms (by omega) g (lbDbar_mem_bidegreeForms hp hα)).2 hp)
    by_cases hpm : p ≤ m
    · exact lbDbar_mem_bidegreeForms hpm ((lbDbarStar_mem_bidegreeForms hp g hα).2 hpm)
    · have hpeq : p = m + 1 := by omega
      rw [(lbDbarStar_mem_bidegreeForms hp g hα).1 hpeq, map_zero]
      exact Submodule.zero_mem _

theorem lbLaplacianDbar_comm_bidegreeProj {k p : ℕ}
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (α : LineBundleCInfForm E k) :
    lbBidegreeProj E k p (lbLaplacianDbar g E k α) =
      lbLaplacianDbar g E k (lbBidegreeProj E k p α) := by
  by_cases hp : p ≤ k
  · conv_lhs => rw [← sum_lbBidegreeProj α]
    rw [map_sum, map_sum]
    have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single p]
    · exact mem_lbBidegreeForms_iff.mp (lbLaplacianDbar_mem_bidegreeForms hp g ⟨α, rfl⟩)
    · intro r hr hrp
      have hrl : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmem := lbLaplacianDbar_mem_bidegreeForms hrl g (α := lbBidegreeProj E k r α) ⟨α, rfl⟩
      rw [← mem_lbBidegreeForms_iff.mp hmem, lbBidegreeProj_comp, ite_eq_right (Ne.symm hrp)]
    · intro hnot; exact (hnot hp_mem).elim
  · have hbot : LineBundleBidegreeForms E k p = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨γ, rfl⟩
      apply LineBundleCInfForm.ext; intro i e he w; ext v
      have hemp : Finset.powersetCard p (Finset.univ : Finset (Fin k)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simpa using (by omega : k < p))
      change ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)),
        slotProjVal S (γ.inChart i e he w) v = 0
      rw [hemp, Finset.sum_empty]
    have h1 : lbBidegreeProj E k p (lbLaplacianDbar g E k α) = 0 := by
      have : lbBidegreeProj E k p (lbLaplacianDbar g E k α) ∈ LineBundleBidegreeForms E k p :=
        ⟨_, rfl⟩
      rwa [hbot, Submodule.mem_bot] at this
    have h2 : lbBidegreeProj E k p α = 0 := by
      have : lbBidegreeProj E k p α ∈ LineBundleBidegreeForms E k p := ⟨_, rfl⟩
      rwa [hbot, Submodule.mem_bot] at this
    rw [h1, h2, map_zero]

lemma localDbar_zero {n k : ℕ} (w : Fin n → ℂ) :
    localDbar (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w = 0 := by
  rw [localDbar_eq_sum_dzBar (differentiableAt_const _)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : localDzBar (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w j = 0 := by
    simp [localDzBar]
  rw [h0, altWedge_zero_right_form, map_zero]

lemma localDel_zero {n k : ℕ} (w : Fin n → ℂ) :
    localDel (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w = 0 := by
  rw [localDel_eq_sum_dz (differentiableAt_const _)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : localDz (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w j = 0 := by
    simp [localDz]
  rw [h0, altWedge_zero_right_form, map_zero]

lemma cinfDel_inChart_of_mem {k : ℕ} (α : CInfDifferentialForm d M k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    (cinfDel d M k α).inChart e he w = localDel (α.inChart e he) w := by
  dsimp only [cinfDel, localDel]
  rw [LinearMap.sum_apply, CInfDifferentialForm.inChart_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [LinearMap.comp_apply, cinfBidegreeProj_inChart,
    cinfExtDeriv_inChart_of_mem _ e he hw]
  rfl

open Classical in
/-- Smooth real weight-multiplied cutoff `x ↦ if x ∈ E.cover i then exp(-φ_i x) * η x else 0`,
globally `C^∞` on `M` whenever `tsupport η ⊆ E.cover i`. -/
def lbWeightCutoff (E : HermHolLineBundle d M) (i : Fin E.numOpens) (η : M → ℝ) : M → ℝ :=
  fun x ↦ if x ∈ E.cover i then Real.exp (-E.weight i x) * η x else 0

open Classical in
lemma lbWeightCutoff_tsupport (E : HermHolLineBundle d M) (i : Fin E.numOpens) (η : M → ℝ) :
    tsupport (lbWeightCutoff E i η) ⊆ tsupport η := by
  refine closure_mono fun x hx ↦ ?_
  rw [Function.mem_support] at hx ⊢
  intro hη0
  apply hx
  dsimp only [lbWeightCutoff]
  split_ifs <;> simp [hη0]

open Classical in
lemma lbWeightCutoff_smooth (E : HermHolLineBundle d M) (i : Fin E.numOpens) {η : M → ℝ}
    (hη : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (η ∘ e.symm) e.target)
    (hη_sub : tsupport η ⊆ (E.cover i : Set M)) :
    ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (lbWeightCutoff E i η ∘ e.symm) e.target := by
  intro e he w hw
  by_cases hi : e.symm w ∈ E.cover i
  · let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ Real.exp (-E.weight i (e.symm y)) * η (e.symm y)) Vi :=
      (E.weight_smooth i e he).neg.exp.mul ((hη e he).mono Set.inter_subset_left)
    have hev : (lbWeightCutoff E i η ∘ e.symm) =ᶠ[𝓝 w]
        fun y ↦ Real.exp (-E.weight i (e.symm y)) * η (e.symm y) := by
      filter_upwards [hVi_open.mem_nhds ⟨hw, hi⟩] with y hy
      have hy2 : e.symm y ∈ E.cover i := hy.2
      simp only [Function.comp_apply, lbWeightCutoff, hy2, ↓reduceIte]
    exact ((hcd.contDiffAt (hVi_open.mem_nhds ⟨hw, hi⟩)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  · have hnotK : e.symm w ∉ tsupport η := fun h ↦ hi (hη_sub h)
    let U_w : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (tsupport η)ᶜ
    have hUw_open : IsOpen U_w := e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
    have hev0 : (lbWeightCutoff E i η ∘ e.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hUw_open.mem_nhds ⟨hw, hnotK⟩] with y hy
      have hη0 : η (e.symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
      change (if e.symm y ∈ E.cover i then _ else 0) = 0
      split_ifs <;> simp [hη0]
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0).contDiffWithinAt

open Classical in
lemma lbWeightCutoff_of_mem (E : HermHolLineBundle d M) (i : Fin E.numOpens) (η : M → ℝ)
    {x : M} (hi : x ∈ E.cover i) :
    lbWeightCutoff E i η x = Real.exp (-E.weight i x) * η x := by
  dsimp only [lbWeightCutoff]; simp only [hi, ↓reduceIte]

lemma lbDbarStar_inChart_of_mem {k : ℕ} (hk : k + 1 ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (β : LineBundleCInfForm E (k + 1)) (i : Fin E.numOpens)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbDbarStar g E k β).inChart i e he w =
      -(altDomCast (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)
        (altHodgeStar (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (g.kahlerForm.inChart e he w)
          ((lbDel E (2 * d - (k + 1)) (lbHodgeStar g E (k + 1) β)).inChart i e he w))) := by
  dsimp only [lbDbarStar]
  simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LineBundleCInfForm.inChart_neg, LineBundleCInfForm.inChart_castDeg,
    lbHodgeStar_inChart_of_mem (by omega) g E _ i he hw hi]

lemma lbDelStar_inChart_of_mem {k : ℕ} (hk : k + 1 ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (β : LineBundleCInfForm E (k + 1)) (i : Fin E.numOpens)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbDelStar g E k β).inChart i e he w =
      -(altDomCast (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)
        (altHodgeStar (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (g.kahlerForm.inChart e he w)
          ((lbDbar E (2 * d - (k + 1)) (lbHodgeStar g E (k + 1) β)).inChart i e he w))) := by
  dsimp only [lbDelStar]
  simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LineBundleCInfForm.inChart_neg, LineBundleCInfForm.inChart_castDeg,
    lbHodgeStar_inChart_of_mem (by omega) g E _ i he hw hi]

lemma cinfDbarStar_inChart_of_mem {k : ℕ} (hk : k + 1 ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (β : CInfDifferentialForm d M (k + 1))
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    (cinfDbarStar g k β).inChart e he w =
      -(altDomCast (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)
        (altHodgeStar (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (g.kahlerForm.inChart e he w)
          ((cinfDel d M (2 * d - (k + 1)) (cinfHodgeStar g (k + 1) β)).inChart e he w))) := by
  dsimp only [cinfDbarStar]
  simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change -(altDomCast _ ((cinfHodgeStar g (2 * d - (k + 1) + 1) _).inChart e he w)) = _
  rw [cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw]

lemma cinfDelStar_inChart_of_mem {k : ℕ} (hk : k + 1 ≤ 2 * d)
    (g : KahlerManifoldMetric d M) (β : CInfDifferentialForm d M (k + 1))
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    (cinfDelStar g k β).inChart e he w =
      -(altDomCast (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)
        (altHodgeStar (by omega : 2 * d - (k + 1) + 1 ≤ 2 * d) (g.kahlerForm.inChart e he w)
          ((cinfDbar d M (2 * d - (k + 1)) (cinfHodgeStar g (k + 1) β)).inChart e he w))) := by
  dsimp only [cinfDelStar]
  simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change -(altDomCast _ ((cinfHodgeStar g (2 * d - (k + 1) + 1) _).inChart e he w)) = _
  rw [cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw]

/-- **Global `L²_E` Formal Adjointness for `∂̄_E`**:
`⟨∂̄_E α, β⟩_E = ⟨α, ∂̄*_E β⟩_E` on every compact Hausdorff Kähler manifold `(M, g)`! -/
theorem lbL2Inner_dbar_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) (β : LineBundleCInfForm E (k + 1)) :
    lbL2Inner g E (k + 1) (lbDbar E k α) β = lbL2Inner g E k α (lbDbarStar g E k β) := by
  by_cases hk : k + 1 ≤ 2 * d
  · have hk0 : k ≤ 2 * d := by omega
    obtain ⟨ρ, hρ_cd, hρ_supp, _, hρ_sum⟩ := exists_subordinate_partition_of_unity E
    have hα_decomp : α = ∑ i : Fin E.numOpens, lbSmulFun E k (ρ i) (hρ_cd i) α := by
      apply LineBundleCInfForm.ext_on_mem; intro j e he w hw hj
      rw [LineBundleCInfForm.inChart_sum]
      have hterm : ∀ i : Fin E.numOpens,
          (lbSmulFun E k (ρ i) (hρ_cd i) α).inChart j e he w =
            (ρ i (e.symm w) : ℂ) • α.inChart j e he w := fun i ↦
        lbSmulFun_inChart_of_mem (hρ_cd i) α j he hw hj
      simp_rw [hterm, ← Finset.sum_smul]
      have h1 : (∑ i : Fin E.numOpens, (ρ i (e.symm w) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hρ_sum (e.symm w), Complex.ofReal_one]
      rw [h1, one_smul]
    conv_lhs => rw [hα_decomp, map_sum, lbL2Inner_sum_left]
    conv_rhs => rw [hα_decomp, lbL2Inner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let αi := lbSmulFun E k (ρ i) (hρ_cd i) α
    obtain ⟨η, hη_cd, hη_sub, V, hV_open, hts_V, hη_one⟩ :=
      exists_smooth_cutoff_one_on_compact (d := d) isClosed_closure.isCompact
        (E.cover i).isOpen (hρ_supp i)
    have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
      hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
    let wη := lbWeightCutoff E i η
    have hwη_cd := lbWeightCutoff_smooth E i hη_cd hη_sub
    have hwη_sub : tsupport wη ⊆ (E.cover i : Set M) :=
      (lbWeightCutoff_tsupport E i η).trans hη_sub
    let A : CInfDifferentialForm d M k := lbSmulToGlobal E k i (ρ i) (hρ_cd i) (hρ_supp i) α
    let B : CInfDifferentialForm d M (k + 1) := lbSmulToGlobal E (k + 1) i wη hwη_cd hwη_sub β
    have hadj := cinfFormL2Inner_dbar_left g A B
    rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk0] at hadj
    rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk0]
    have hLHS : lbInnerTopForm g E hk (lbDbar E k αi) β =
        CInfDifferentialForm.castDeg (by omega : (k + 1) + (2 * d - (k + 1)) = 2 * d)
          (cinfWedge d M (k + 1) (2 * d - (k + 1)) (cinfDbar d M k A)
            (cinfHodgeStar g (k + 1) (cinfConjForm d M (k + 1) B))) := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · by_cases hV : e.symm w ∈ V
        · have hi : e.symm w ∈ E.cover i := hV_sub hV
          let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
          have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
          have hevA : A.inChart e he =ᶠ[𝓝 w] αi.inChart i e he := by
            filter_upwards [hW_open.mem_nhds ⟨hw, hV⟩] with y hy
            rw [lbSmulToGlobal_inChart_of_mem i (hρ_cd i) (hρ_supp i) α he hy.1 (hV_sub hy.2),
              lbSmulFun_inChart_of_mem (hρ_cd i) α i he hy.1 (hV_sub hy.2)]
          have hB_w : B.inChart e he w =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) • β.inChart i e he w := by
            rw [lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub β he hw hi,
              lbWeightCutoff_of_mem E i η hi, hη_one _ hV, mul_one]
          rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfDbar_inChart_of_mem A he hw, lbDbar_inChart_of_mem αi i he hw hi,
            localDbar_eq_of_eventuallyEq hevA,
            cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart, hB_w,
            conjAltForm_smul_complex]
          have hstar_r : star ((Real.exp (-E.weight i (e.symm w)) : ℝ) : ℂ) =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [hstar_r, map_smul, altWedge_smul_right, altDomCast_smul_complex]
        · have hnot_ts : e.symm w ∉ tsupport (ρ i) := fun h ↦ hV (hts_V h)
          let U0 : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (tsupport (ρ i))ᶜ
          have hU0_open : IsOpen U0 := e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
          obtain ⟨j, hj⟩ := E.covers (e.symm w)
          have hevA0 : A.inChart e he =ᶠ[𝓝 w]
              fun _ ↦ (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := by
            filter_upwards [hU0_open.mem_nhds ⟨hw, hnot_ts⟩] with y hy
            exact lbSmulToGlobal_inChart_eq_zero_of_notMem i (hρ_cd i) (hρ_supp i) α he hy.2
          let Uj : Set (Fin d → ℂ) := U0 ∩ e.symm ⁻¹' (E.cover j : Set M)
          have hUj_open : IsOpen Uj := by
            have : Uj = e.target ∩ e.symm ⁻¹' ((tsupport (ρ i))ᶜ ∩ (E.cover j : Set M)) := by
              ext y; simp [Uj, U0, and_assoc]
            rw [this]
            exact e.isOpen_inter_preimage_symm
              (isClosed_closure.isOpen_compl.inter (E.cover j).isOpen)
          have hevα0 : αi.inChart j e he =ᶠ[𝓝 w]
              fun _ ↦ (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := by
            filter_upwards [hUj_open.mem_nhds ⟨⟨hw, hnot_ts⟩, hj⟩] with y hy
            rw [lbSmulFun_inChart_of_mem (hρ_cd i) α j he hy.1.1 hy.2,
              image_eq_zero_of_notMem_tsupport hy.1.2, Complex.ofReal_zero, zero_smul]
          rw [lbInnerTopForm_inChart_of_mem g E hk _ _ j he hw hj,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfDbar_inChart_of_mem A he hw, lbDbar_inChart_of_mem αi j he hw hj,
            localDbar_eq_of_eventuallyEq hevA0, localDbar_eq_of_eventuallyEq hevα0,
            localDbar_zero, altWedge_zero_left_form, altWedge_zero_left_form, map_zero, smul_zero]
      · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw,
          (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
    have hRHS : lbInnerTopForm g E hk0 αi (lbDbarStar g E k β) =
        CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
          (cinfWedge d M k (2 * d - k) A
            (cinfHodgeStar g k (cinfConjForm d M k (cinfDbarStar g k B)))) := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · by_cases hV : e.symm w ∈ V
        · have hi : e.symm w ∈ E.cover i := hV_sub hV
          let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
          have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
          have hA_w : A.inChart e he w = αi.inChart i e he w := by
            rw [lbSmulToGlobal_inChart_of_mem i (hρ_cd i) (hρ_supp i) α he hw hi,
              lbSmulFun_inChart_of_mem (hρ_cd i) α i he hw hi]
          have hevStarB : (cinfHodgeStar g (k + 1) B).inChart e he =ᶠ[𝓝 w]
              fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
                (lbHodgeStar g E (k + 1) β).inChart i e he y := by
            filter_upwards [hW_open.mem_nhds ⟨hw, hV⟩] with y hy
            have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
            rw [cinfHodgeStar_inChart_of_mem hk g B e he hy.1,
              lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub β he hy.1 hyi,
              lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one,
              map_smul, lbHodgeStar_inChart_of_mem hk g E β i he hy.1 hyi]
          have hdel_eq :
              (cinfDel d M (2 * d - (k + 1)) (cinfHodgeStar g (k + 1) B)).inChart e he w =
                (Real.exp (-E.weight i (e.symm w)) : ℂ) •
                  (lbDel E (2 * d - (k + 1)) (lbHodgeStar g E (k + 1) β)).inChart i e he w := by
            rw [cinfDel_inChart_of_mem _ he hw, localDel_eq_of_eventuallyEq hevStarB,
              lbDel_inChart_of_mem _ i he hw hi, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
          have hdbs_eq : (cinfDbarStar g k B).inChart e he w =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) •
                (lbDbarStar g E k β).inChart i e he w := by
            rw [cinfDbarStar_inChart_of_mem hk g B he hw, hdel_eq, map_smul,
              altDomCast_smul_complex, ← smul_neg, lbDbarStar_inChart_of_mem hk g E β i he hw hi]
          rw [lbInnerTopForm_inChart_of_mem g E hk0 _ _ i he hw hi,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfHodgeStar_inChart_of_mem hk0 g _ e he hw, cinfConjForm_inChart,
            hA_w, hdbs_eq, conjAltForm_smul_complex]
          have hstar_r : star ((Real.exp (-E.weight i (e.symm w)) : ℝ) : ℂ) =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [hstar_r, map_smul, altWedge_smul_right, altDomCast_smul_complex]
        · have hnot_ts : e.symm w ∉ tsupport (ρ i) := fun h ↦ hV (hts_V h)
          obtain ⟨j, hj⟩ := E.covers (e.symm w)
          have hA0 : A.inChart e he w = 0 :=
            lbSmulToGlobal_inChart_eq_zero_of_notMem i (hρ_cd i) (hρ_supp i) α he hnot_ts
          have hα0 : αi.inChart j e he w = 0 := by
            rw [lbSmulFun_inChart_of_mem (hρ_cd i) α j he hw hj,
              image_eq_zero_of_notMem_tsupport hnot_ts, Complex.ofReal_zero, zero_smul]
          rw [lbInnerTopForm_inChart_of_mem g E hk0 _ _ j he hw hj,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hA0, hα0,
            altWedge_zero_left_form, altWedge_zero_left_form, map_zero, smul_zero]
      · rw [(lbInnerTopForm g E hk0 _ _).zero_outside e he w hw,
          (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
    rw [hLHS, hRHS]
    exact hadj
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, lbL2Inner_zero_right, map_zero,
      lbL2Inner_zero_right]

/-- **Global `L²_E` Formal Adjointness for `∂_E`**:
`⟨∂_E α, β⟩_E = ⟨α, ∂*_E β⟩_E` on every compact Hausdorff Kähler manifold `(M, g)`! -/
theorem lbL2Inner_del_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) (β : LineBundleCInfForm E (k + 1)) :
    lbL2Inner g E (k + 1) (lbDel E k α) β = lbL2Inner g E k α (lbDelStar g E k β) := by
  by_cases hk : k + 1 ≤ 2 * d
  · have hk0 : k ≤ 2 * d := by omega
    obtain ⟨ρ, hρ_cd, hρ_supp, _, hρ_sum⟩ := exists_subordinate_partition_of_unity E
    have hα_decomp : α = ∑ i : Fin E.numOpens, lbSmulFun E k (ρ i) (hρ_cd i) α := by
      apply LineBundleCInfForm.ext_on_mem; intro j e he w hw hj
      rw [LineBundleCInfForm.inChart_sum]
      have hterm : ∀ i : Fin E.numOpens,
          (lbSmulFun E k (ρ i) (hρ_cd i) α).inChart j e he w =
            (ρ i (e.symm w) : ℂ) • α.inChart j e he w := fun i ↦
        lbSmulFun_inChart_of_mem (hρ_cd i) α j he hw hj
      simp_rw [hterm, ← Finset.sum_smul]
      have h1 : (∑ i : Fin E.numOpens, (ρ i (e.symm w) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hρ_sum (e.symm w), Complex.ofReal_one]
      rw [h1, one_smul]
    conv_lhs => rw [hα_decomp, map_sum, lbL2Inner_sum_left]
    conv_rhs => rw [hα_decomp, lbL2Inner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let αi := lbSmulFun E k (ρ i) (hρ_cd i) α
    obtain ⟨η, hη_cd, hη_sub, V, hV_open, hts_V, hη_one⟩ :=
      exists_smooth_cutoff_one_on_compact (d := d) isClosed_closure.isCompact
        (E.cover i).isOpen (hρ_supp i)
    have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
      hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
    let wρ := lbWeightCutoff E i (ρ i)
    have hwρ_cd := lbWeightCutoff_smooth E i (hρ_cd i) (hρ_supp i)
    have hwρ_sub : tsupport wρ ⊆ (E.cover i : Set M) :=
      (lbWeightCutoff_tsupport E i (ρ i)).trans (hρ_supp i)
    let A : CInfDifferentialForm d M k := lbSmulToGlobal E k i wρ hwρ_cd hwρ_sub α
    let B : CInfDifferentialForm d M (k + 1) := lbSmulToGlobal E (k + 1) i η hη_cd hη_sub β
    have hadj := cinfFormL2Inner_del_left g A B
    rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk0] at hadj
    rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk0]
    have hLHS : lbInnerTopForm g E hk (lbDel E k αi) β =
        CInfDifferentialForm.castDeg (by omega : (k + 1) + (2 * d - (k + 1)) = 2 * d)
          (cinfWedge d M (k + 1) (2 * d - (k + 1)) (cinfDel d M k A)
            (cinfHodgeStar g (k + 1) (cinfConjForm d M (k + 1) B))) := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · by_cases hV : e.symm w ∈ V
        · have hi : e.symm w ∈ E.cover i := hV_sub hV
          let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
          have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
          have hevA : A.inChart e he =ᶠ[𝓝 w]
              fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • αi.inChart i e he y := by
            filter_upwards [hW_open.mem_nhds ⟨hw, hV⟩] with y hy
            have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
            rw [lbSmulToGlobal_inChart_of_mem i hwρ_cd hwρ_sub α he hy.1 hyi,
              lbWeightCutoff_of_mem E i (ρ i) hyi, Complex.ofReal_mul, mul_smul,
              lbSmulFun_inChart_of_mem (hρ_cd i) α i he hy.1 hyi]
          have hB_w : B.inChart e he w = β.inChart i e he w := by
            rw [lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub β he hw hi, hη_one _ hV,
              Complex.ofReal_one, one_smul]
          have hdel_eq : (cinfDel d M k A).inChart e he w =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) • (lbDel E k αi).inChart i e he w := by
            rw [cinfDel_inChart_of_mem A he hw, localDel_eq_of_eventuallyEq hevA,
              lbDel_inChart_of_mem αi i he hw hi, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
          rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hdel_eq,
            cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart, hB_w,
            altWedge_smul_left, altDomCast_smul_complex]
        · have hnot_ts : e.symm w ∉ tsupport (ρ i) := fun h ↦ hV (hts_V h)
          let U0 : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (tsupport (ρ i))ᶜ
          have hU0_open : IsOpen U0 := e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
          obtain ⟨j, hj⟩ := E.covers (e.symm w)
          have hevA0 : A.inChart e he =ᶠ[𝓝 w]
              fun _ ↦ (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := by
            filter_upwards [hU0_open.mem_nhds ⟨hw, hnot_ts⟩] with y hy
            exact lbSmulToGlobal_inChart_eq_zero_of_notMem i hwρ_cd hwρ_sub α he
              fun h ↦ hy.2 (lbWeightCutoff_tsupport E i (ρ i) h)
          let Uj : Set (Fin d → ℂ) := U0 ∩ e.symm ⁻¹' (E.cover j : Set M)
          have hUj_open : IsOpen Uj := by
            have : Uj = e.target ∩ e.symm ⁻¹' ((tsupport (ρ i))ᶜ ∩ (E.cover j : Set M)) := by
              ext y; simp [Uj, U0, and_assoc]
            rw [this]
            exact e.isOpen_inter_preimage_symm
              (isClosed_closure.isOpen_compl.inter (E.cover j).isOpen)
          have hevα0 : (fun y ↦ (Real.exp (-E.weight j (e.symm y)) : ℂ) • αi.inChart j e he y) =ᶠ[
                𝓝 w]
              fun _ ↦ (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) := by
            filter_upwards [hUj_open.mem_nhds ⟨⟨hw, hnot_ts⟩, hj⟩] with y hy
            rw [lbSmulFun_inChart_of_mem (hρ_cd i) α j he hy.1.1 hy.2,
              image_eq_zero_of_notMem_tsupport hy.1.2, Complex.ofReal_zero, zero_smul, smul_zero]
          rw [lbInnerTopForm_inChart_of_mem g E hk _ _ j he hw hj,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfDel_inChart_of_mem A he hw, lbDel_inChart_of_mem αi j he hw hj,
            localDel_eq_of_eventuallyEq hevA0, localDel_eq_of_eventuallyEq hevα0,
            localDel_zero, smul_zero, altWedge_zero_left_form, altWedge_zero_left_form,
            map_zero, smul_zero]
      · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw,
          (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
    have hRHS : lbInnerTopForm g E hk0 αi (lbDelStar g E k β) =
        CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
          (cinfWedge d M k (2 * d - k) A
            (cinfHodgeStar g k (cinfConjForm d M k (cinfDelStar g k B)))) := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · by_cases hV : e.symm w ∈ V
        · have hi : e.symm w ∈ E.cover i := hV_sub hV
          let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
          have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
          have hA_w : A.inChart e he w =
              (Real.exp (-E.weight i (e.symm w)) : ℂ) • αi.inChart i e he w := by
            rw [lbSmulToGlobal_inChart_of_mem i hwρ_cd hwρ_sub α he hw hi,
              lbWeightCutoff_of_mem E i (ρ i) hi, Complex.ofReal_mul, mul_smul,
              lbSmulFun_inChart_of_mem (hρ_cd i) α i he hw hi]
          have hevStarB : (cinfHodgeStar g (k + 1) B).inChart e he =ᶠ[𝓝 w]
              (lbHodgeStar g E (k + 1) β).inChart i e he := by
            filter_upwards [hW_open.mem_nhds ⟨hw, hV⟩] with y hy
            have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
            rw [cinfHodgeStar_inChart_of_mem hk g B e he hy.1,
              lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub β he hy.1 hyi,
              hη_one _ hy.2, Complex.ofReal_one, one_smul,
              lbHodgeStar_inChart_of_mem hk g E β i he hy.1 hyi]
          have hdls_eq : (cinfDelStar g k B).inChart e he w =
              (lbDelStar g E k β).inChart i e he w := by
            rw [cinfDelStar_inChart_of_mem hk g B he hw, cinfDbar_inChart_of_mem _ he hw,
              localDbar_eq_of_eventuallyEq hevStarB, lbDelStar_inChart_of_mem hk g E β i he hw hi,
              lbDbar_inChart_of_mem _ i he hw hi]
          rw [lbInnerTopForm_inChart_of_mem g E hk0 _ _ i he hw hi,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hA_w,
            cinfHodgeStar_inChart_of_mem hk0 g _ e he hw, cinfConjForm_inChart, hdls_eq,
            altWedge_smul_left, altDomCast_smul_complex]
        · have hnot_ts : e.symm w ∉ tsupport (ρ i) := fun h ↦ hV (hts_V h)
          obtain ⟨j, hj⟩ := E.covers (e.symm w)
          have hA0 : A.inChart e he w = 0 :=
            lbSmulToGlobal_inChart_eq_zero_of_notMem i hwρ_cd hwρ_sub α he
              fun h ↦ hnot_ts (lbWeightCutoff_tsupport E i (ρ i) h)
          have hα0 : αi.inChart j e he w = 0 := by
            rw [lbSmulFun_inChart_of_mem (hρ_cd i) α j he hw hj,
              image_eq_zero_of_notMem_tsupport hnot_ts, Complex.ofReal_zero, zero_smul]
          rw [lbInnerTopForm_inChart_of_mem g E hk0 _ _ j he hw hj,
            CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hA0, hα0,
            altWedge_zero_left_form, altWedge_zero_left_form, map_zero, smul_zero]
      · rw [(lbInnerTopForm g E hk0 _ _).zero_outside e he w hw,
          (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
    rw [hLHS, hRHS]
    exact hadj
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, lbL2Inner_zero_right, map_zero,
      lbL2Inner_zero_right]

/-- **Global `L²_E` Adjointness of `L_E` and `Λ_E`**: `⟨L_E α, β⟩_E = ⟨α, Λ_E β⟩_E`. -/
theorem lbL2Inner_lefschetz_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {k : ℕ}
    (α : LineBundleCInfForm E k) (β : LineBundleCInfForm E (k + 2)) :
    lbL2Inner g E (k + 2) (lbLefschetz g E k α) β =
      lbL2Inner g E k α (lbDualLefschetz g E k β) := by
  by_cases hk : k + 2 ≤ 2 * d
  · have hk0 : k ≤ 2 * d := by omega
    rw [lbL2Inner_of_le g E hk, lbL2Inner_of_le g E hk0]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · obtain ⟨i, hi⟩ := E.covers (e.symm w)
      rw [lbInnerTopForm_inChart_of_mem g E hk _ _ i he hw hi,
        lbInnerTopForm_inChart_of_mem g E hk0 _ _ i he hw hi,
        lbLefschetz_inChart, lbDualLefschetz_inChart_of_mem g E β i he hw hi,
        altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        altWedge_hodgeStar hk0 _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        ← altDualLefschetz_conj _ (g.real e he w),
        altInner_lefschetz_left _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
    · rw [(lbInnerTopForm g E hk _ _).zero_outside e he w hw,
        (lbInnerTopForm g E hk0 _ _).zero_outside e he w hw]
  · rw [LineBundleCInfForm.eq_zero_of_gt (by omega) β, lbL2Inner_zero_right, map_zero,
      lbL2Inner_zero_right]

/-- **Twisted Kähler Identity (`∂̄_E`, degree `1 → 0`)**: `Λ_E(∂̄_E α) = (-i) • ∂*_E α`. -/
theorem lb_kahler_identity_dbar_zero [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (α : LineBundleCInfForm E 1) :
    lbDualLefschetz g E 0 (lbDbar E 1 α) = (-Complex.I) • lbDelStar g E 0 α := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  obtain ⟨η, hη_cd, hη_sub, V, hV_open, hpt_V, hη_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) isCompact_singleton (E.cover i).isOpen
      (Set.singleton_subset_iff.mpr hi)
  have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
    hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
  let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
  have hwW : w ∈ W := ⟨hw, hpt_V (Set.mem_singleton _)⟩
  let A : CInfDifferentialForm d M 1 := lbSmulToGlobal E 1 i η hη_cd hη_sub α
  have hevA : A.inChart e he =ᶠ[𝓝 w] α.inChart i e he := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    rw [lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub α he hy.1 (hV_sub hy.2),
      hη_one _ hy.2, Complex.ofReal_one, one_smul]
  have hglob := congrArg (fun γ ↦ γ.inChart e he w) (cinf_kahler_identity_dbar_zero g A)
  rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfDbar_inChart_of_mem A he hw,
    localDbar_eq_of_eventuallyEq hevA, CInfDifferentialForm.inChart_smul] at hglob
  rw [lbDualLefschetz_inChart_of_mem g E _ i he hw hi, lbDbar_inChart_of_mem α i he hw hi,
    LineBundleCInfForm.inChart_smul, hglob]
  congr 1
  by_cases hk : 1 ≤ 2 * d
  · have hevStar : (cinfHodgeStar g 1 A).inChart e he =ᶠ[𝓝 w]
        (lbHodgeStar g E 1 α).inChart i e he := by
      filter_upwards [hW_open.mem_nhds hwW] with y hy
      rw [cinfHodgeStar_inChart_of_mem hk g A e he hy.1,
        lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub α he hy.1 (hV_sub hy.2),
        hη_one _ hy.2, Complex.ofReal_one, one_smul,
        lbHodgeStar_inChart_of_mem hk g E α i he hy.1 (hV_sub hy.2)]
    rw [cinfDelStar_inChart_of_mem hk g A he hw, cinfDbar_inChart_of_mem _ he hw,
      localDbar_eq_of_eventuallyEq hevStar, lbDelStar_inChart_of_mem hk g E α i he hw hi,
      lbDbar_inChart_of_mem _ i he hw hi]
  · simp [cinfDelStar, lbDelStar, hk]

/-- **Twisted Kähler Identity (`∂̄_E`, degree `m + 2 → m + 1`)**:
`[Λ_E, ∂̄_E] α = (-i) • ∂*_E α`. -/
theorem lb_kahler_identity_dbar_succ [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {m : ℕ}
    (α : LineBundleCInfForm E (m + 2)) :
    lbDualLefschetz g E (m + 1) (lbDbar E (m + 2) α) -
      lbDbar E m (lbDualLefschetz g E m α) =
      (-Complex.I) • lbDelStar g E (m + 1) α := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  obtain ⟨η, hη_cd, hη_sub, V, hV_open, hpt_V, hη_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) isCompact_singleton (E.cover i).isOpen
      (Set.singleton_subset_iff.mpr hi)
  have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
    hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
  let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
  have hwW : w ∈ W := ⟨hw, hpt_V (Set.mem_singleton _)⟩
  let A : CInfDifferentialForm d M (m + 2) := lbSmulToGlobal E (m + 2) i η hη_cd hη_sub α
  have hevA : A.inChart e he =ᶠ[𝓝 w] α.inChart i e he := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    rw [lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub α he hy.1 (hV_sub hy.2),
      hη_one _ hy.2, Complex.ofReal_one, one_smul]
  have hevLam : (cinfDualLefschetz g m A).inChart e he =ᶠ[𝓝 w]
      (lbDualLefschetz g E m α).inChart i e he := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    rw [cinfDualLefschetz_inChart_of_mem g A e he hy.1,
      lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub α he hy.1 (hV_sub hy.2),
      hη_one _ hy.2, Complex.ofReal_one, one_smul,
      lbDualLefschetz_inChart_of_mem g E α i he hy.1 (hV_sub hy.2)]
  have hglob := congrArg (fun γ ↦ γ.inChart e he w) (cinf_kahler_identity_dbar_succ g A)
  change (cinfDualLefschetz g (m + 1) (cinfDbar d M (m + 2) A)).inChart e he w -
      (cinfDbar d M m (cinfDualLefschetz g m A)).inChart e he w =
    (-Complex.I) • (cinfDelStar g (m + 1) A).inChart e he w at hglob
  rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfDbar_inChart_of_mem A he hw,
    cinfDbar_inChart_of_mem _ he hw, localDbar_eq_of_eventuallyEq hevA,
    localDbar_eq_of_eventuallyEq hevLam] at hglob
  rw [LineBundleCInfForm.inChart_sub, lbDualLefschetz_inChart_of_mem g E _ i he hw hi,
    lbDbar_inChart_of_mem α i he hw hi, lbDbar_inChart_of_mem _ i he hw hi,
    LineBundleCInfForm.inChart_smul, hglob]
  congr 1
  by_cases hk : m + 2 ≤ 2 * d
  · have hevStar : (cinfHodgeStar g (m + 2) A).inChart e he =ᶠ[𝓝 w]
        (lbHodgeStar g E (m + 2) α).inChart i e he := by
      filter_upwards [hW_open.mem_nhds hwW] with y hy
      rw [cinfHodgeStar_inChart_of_mem hk g A e he hy.1,
        lbSmulToGlobal_inChart_of_mem i hη_cd hη_sub α he hy.1 (hV_sub hy.2),
        hη_one _ hy.2, Complex.ofReal_one, one_smul,
        lbHodgeStar_inChart_of_mem hk g E α i he hy.1 (hV_sub hy.2)]
    rw [cinfDelStar_inChart_of_mem hk g A he hw, cinfDbar_inChart_of_mem _ he hw,
      localDbar_eq_of_eventuallyEq hevStar, lbDelStar_inChart_of_mem hk g E α i he hw hi,
      lbDbar_inChart_of_mem _ i he hw hi]
  · simp [cinfDelStar, lbDelStar, hk]

/-- **Twisted Kähler Identity (`∂_E`, degree `1 → 0`)**: `Λ_E(∂_E α) = i • ∂̄*_E α`. -/
theorem lb_kahler_identity_del_zero [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (α : LineBundleCInfForm E 1) :
    lbDualLefschetz g E 0 (lbDel E 1 α) = Complex.I • lbDbarStar g E 0 α := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  obtain ⟨η, hη_cd, hη_sub, V, hV_open, hpt_V, hη_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) isCompact_singleton (E.cover i).isOpen
      (Set.singleton_subset_iff.mpr hi)
  have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
    hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
  let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
  have hwW : w ∈ W := ⟨hw, hpt_V (Set.mem_singleton _)⟩
  let wη := lbWeightCutoff E i η
  have hwη_cd := lbWeightCutoff_smooth E i hη_cd hη_sub
  have hwη_sub : tsupport wη ⊆ (E.cover i : Set M) :=
    (lbWeightCutoff_tsupport E i η).trans hη_sub
  let A : CInfDifferentialForm d M 1 := lbSmulToGlobal E 1 i wη hwη_cd hwη_sub α
  have hevA : A.inChart e he =ᶠ[𝓝 w]
      fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
    rw [lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub α he hy.1 hyi,
      lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one]
  have hglob := congrArg (fun γ ↦ γ.inChart e he w) (cinf_kahler_identity_del_zero g A)
  rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfDel_inChart_of_mem A he hw,
    localDel_eq_of_eventuallyEq hevA, CInfDifferentialForm.inChart_smul] at hglob
  have hLHS : altDualLefschetz (g.kahlerForm.inChart e he w) 0
      (localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w) =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        (lbDualLefschetz g E 0 (lbDel E 1 α)).inChart i e he w := by
    rw [lbDualLefschetz_inChart_of_mem g E _ i he hw hi, lbDel_inChart_of_mem α i he hw hi,
      map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  have hRHS : (cinfDbarStar g 0 A).inChart e he w =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) • (lbDbarStar g E 0 α).inChart i e he w := by
    by_cases hk : 1 ≤ 2 * d
    · have hevStar : (cinfHodgeStar g 1 A).inChart e he =ᶠ[𝓝 w]
          fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
            (lbHodgeStar g E 1 α).inChart i e he y := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
        rw [cinfHodgeStar_inChart_of_mem hk g A e he hy.1,
          lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub α he hy.1 hyi,
          lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one, map_smul,
          lbHodgeStar_inChart_of_mem hk g E α i he hy.1 hyi]
      rw [cinfDbarStar_inChart_of_mem hk g A he hw, cinfDel_inChart_of_mem _ he hw,
        localDel_eq_of_eventuallyEq hevStar, lbDbarStar_inChart_of_mem hk g E α i he hw hi,
        lbDel_inChart_of_mem _ i he hw hi, map_smul, altDomCast_smul_complex, smul_neg,
        smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_smul]
    · simp [cinfDbarStar, lbDbarStar, hk]
  rw [hLHS, hRHS, smul_comm Complex.I] at hglob
  have hne : (Real.exp (-E.weight i (e.symm w)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact smul_right_injective _ hne hglob

/-- **Twisted Kähler Identity (`∂_E`, degree `m + 2 → m + 1`)**:
`[Λ_E, ∂_E] α = i • ∂̄*_E α`. -/
theorem lb_kahler_identity_del_succ [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {m : ℕ}
    (α : LineBundleCInfForm E (m + 2)) :
    lbDualLefschetz g E (m + 1) (lbDel E (m + 2) α) -
      lbDel E m (lbDualLefschetz g E m α) =
      Complex.I • lbDbarStar g E (m + 1) α := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  obtain ⟨η, hη_cd, hη_sub, V, hV_open, hpt_V, hη_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) isCompact_singleton (E.cover i).isOpen
      (Set.singleton_subset_iff.mpr hi)
  have hV_sub : V ⊆ (E.cover i : Set M) := fun x hx ↦
    hη_sub (subset_closure (by simp [Function.mem_support, hη_one x hx]))
  let W : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' V
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hV_open
  have hwW : w ∈ W := ⟨hw, hpt_V (Set.mem_singleton _)⟩
  let wη := lbWeightCutoff E i η
  have hwη_cd := lbWeightCutoff_smooth E i hη_cd hη_sub
  have hwη_sub : tsupport wη ⊆ (E.cover i : Set M) :=
    (lbWeightCutoff_tsupport E i η).trans hη_sub
  let A : CInfDifferentialForm d M (m + 2) := lbSmulToGlobal E (m + 2) i wη hwη_cd hwη_sub α
  have hevA : A.inChart e he =ᶠ[𝓝 w]
      fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
    rw [lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub α he hy.1 hyi,
      lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one]
  have hevLam : (cinfDualLefschetz g m A).inChart e he =ᶠ[𝓝 w]
      fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
        (lbDualLefschetz g E m α).inChart i e he y := by
    filter_upwards [hW_open.mem_nhds hwW] with y hy
    have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
    rw [cinfDualLefschetz_inChart_of_mem g A e he hy.1,
      lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub α he hy.1 hyi,
      lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one, map_smul,
      lbDualLefschetz_inChart_of_mem g E α i he hy.1 hyi]
  have hglob := congrArg (fun γ ↦ γ.inChart e he w) (cinf_kahler_identity_del_succ g A)
  change (cinfDualLefschetz g (m + 1) (cinfDel d M (m + 2) A)).inChart e he w -
      (cinfDel d M m (cinfDualLefschetz g m A)).inChart e he w =
    Complex.I • (cinfDbarStar g (m + 1) A).inChart e he w at hglob
  rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfDel_inChart_of_mem A he hw,
    cinfDel_inChart_of_mem _ he hw, localDel_eq_of_eventuallyEq hevA,
    localDel_eq_of_eventuallyEq hevLam] at hglob
  have hL1 : altDualLefschetz (g.kahlerForm.inChart e he w) (m + 1)
      (localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • α.inChart i e he y) w) =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        (lbDualLefschetz g E (m + 1) (lbDel E (m + 2) α)).inChart i e he w := by
    rw [lbDualLefschetz_inChart_of_mem g E _ i he hw hi, lbDel_inChart_of_mem α i he hw hi,
      map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  have hL2 : localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
        (lbDualLefschetz g E m α).inChart i e he y) w =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        (lbDel E m (lbDualLefschetz g E m α)).inChart i e he w := by
    rw [lbDel_inChart_of_mem _ i he hw hi, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hRHS : (cinfDbarStar g (m + 1) A).inChart e he w =
      (Real.exp (-E.weight i (e.symm w)) : ℂ) •
        (lbDbarStar g E (m + 1) α).inChart i e he w := by
    by_cases hk : m + 2 ≤ 2 * d
    · have hevStar : (cinfHodgeStar g (m + 2) A).inChart e he =ᶠ[𝓝 w]
          fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) •
            (lbHodgeStar g E (m + 2) α).inChart i e he y := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        have hyi : e.symm y ∈ E.cover i := hV_sub hy.2
        rw [cinfHodgeStar_inChart_of_mem hk g A e he hy.1,
          lbSmulToGlobal_inChart_of_mem i hwη_cd hwη_sub α he hy.1 hyi,
          lbWeightCutoff_of_mem E i η hyi, hη_one _ hy.2, mul_one, map_smul,
          lbHodgeStar_inChart_of_mem hk g E α i he hy.1 hyi]
      rw [cinfDbarStar_inChart_of_mem hk g A he hw, cinfDel_inChart_of_mem _ he hw,
        localDel_eq_of_eventuallyEq hevStar, lbDbarStar_inChart_of_mem hk g E α i he hw hi,
        lbDel_inChart_of_mem _ i he hw hi, map_smul, altDomCast_smul_complex, smul_neg,
        smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_smul]
    · simp [cinfDbarStar, lbDbarStar, hk]
  rw [hL1, hL2, ← smul_sub, hRHS, smul_comm Complex.I] at hglob
  have hne : (Real.exp (-E.weight i (e.symm w)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact smul_right_injective _ hne hglob

lemma altWedge_altDomCast_right {n p q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin q₁]→L[ℝ] ℂ) :
    altWedge α (altDomCast hq β) = altDomCast (by omega : p + q₁ = p + q₂) (altWedge α β) := by
  subst hq; rw [altDomCast_rfl, altDomCast_rfl]

lemma altWedge_altDomCast_left {n p₁ p₂ q : ℕ} (hp : p₁ = p₂)
    (α : (Fin n → ℂ) [⋀^Fin p₁]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (altDomCast hp α) β = altDomCast (by omega : p₁ + q = p₂ + q) (altWedge α β) := by
  subst hp; rw [altDomCast_rfl, altDomCast_rfl]

lemma altDomCast_comp_eq {n a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altDomCast h2 (altDomCast h1 η) = altDomCast (h1.trans h2) η := by
  subst h1; subst h2; rfl

lemma altWedge_neg_left {n p q : ℕ}
    (α : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    altWedge (-α) β = -(altWedge α β) := by
  simpa using altWedge_smul_left (-1 : ℂ) α β

lemma altWedge_one_one_assoc {n k : ℕ}
    (θ₁ θ₂ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (γ : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : 1 + (k + 1) = k + 2)
        (altWedge θ₁ (altDomCast (by omega : 1 + k = k + 1) (altWedge θ₂ γ))) =
      altDomCast (by omega : 2 + k = k + 2) (altWedge (altWedge θ₁ θ₂) γ) := by
  rw [altWedge_altDomCast_right, altDomCast_comp_eq, ← altWedge_assoc, altDomCast_comp_eq]

lemma altWedge_one_one_swap {n k : ℕ}
    (θ₁ θ₂ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (γ : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : 1 + (k + 1) = k + 2)
        (altWedge θ₁ (altDomCast (by omega : 1 + k = k + 1) (altWedge θ₂ γ))) =
      -(altDomCast (by omega : 1 + (k + 1) = k + 2)
        (altWedge θ₂ (altDomCast (by omega : 1 + k = k + 1) (altWedge θ₁ γ)))) := by
  rw [altWedge_one_one_assoc, altWedge_one_one_assoc]
  have hc := altWedge_comm θ₂ θ₁
  rw [altDomCast_rfl] at hc
  simp only [mul_one, pow_one, neg_one_smul] at hc
  rw [hc, altWedge_neg_left, map_neg]

/-- Local Leibniz rule for `localDel` acting on `(f y : ℂ) • β y` with real-valued `f`. -/
lemma localDel_smul_real_fun {n k : ℕ} {f : (Fin n → ℂ) → ℝ}
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (hβ : DifferentiableAt ℝ β w) :
    localDel (fun y ↦ (f y : ℂ) • β y) w =
      altDomCast (by omega : 1 + k = k + 1)
        (altWedge
          (localDel (fun y ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (f y : ℂ)) w)
          (β w)) +
      (f w : ℂ) • localDel β w := by
  let fC : (Fin n → ℂ) → ℂ := fun y ↦ (f y : ℂ)
  have hfC : DifferentiableAt ℝ fC w := Complex.ofRealCLM.differentiableAt.comp w hf
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ fC y • β y) w :=
    differentiableAt_altForm_of_apply fun v ↦
      hfC.mul ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hβ)
  let c : Fin n → ℂ := fun j ↦
    (1 / 2 : ℂ) * (fderiv ℝ fC w (stdRealBasis n ⟨2 * j.val, by omega⟩) -
      Complex.I * fderiv ℝ fC w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩))
  have hdz : ∀ j : Fin n, localDz (fun y ↦ fC y • β y) w j =
      c j • β w + fC w • localDz β w j := fun j ↦ by
    ext v
    have hev : ∀ (γ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
        DifferentiableAt ℝ γ w →
        localDz γ w j v =
          (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ γ y v) w (stdRealBasis n ⟨2 * j.val, by omega⟩) -
            Complex.I * fderiv ℝ (fun y ↦ γ y v) w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) :=
      fun γ hγ ↦ by
        dsimp only [localDz]
        have h1 : ∀ u, fderiv ℝ γ w u v = fderiv ℝ (fun y ↦ γ y v) w u := fun u ↦ by
          have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).hasFDerivAt.comp w
            hγ.hasFDerivAt).fderiv
          exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
        change (1 / 2 : ℂ) * (fderiv ℝ γ w _ v - Complex.I * fderiv ℝ γ w _ v) = _
        rw [h1, h1]
    rw [hev _ hprod_diff, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, hev _ hβ]
    have hβv : DifferentiableAt ℝ (fun y ↦ β y v) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hβ
    have hmul := hfC.hasFDerivAt.fun_mul hβv.hasFDerivAt
    have hfun : (fun y ↦ (fC y • β y) v) = fun y ↦ fC y * β y v := rfl
    rw [hfun, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, c]
    ring
  have hf0_diff : DifferentiableAt ℝ
      (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w :=
    differentiableAt_altForm_of_apply fun _ ↦ hfC
  have hdel0 : localDel (fun y ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w =
      ∑ j : Fin n, c j • dzForm n j := by
    rw [localDel_eq_sum_dz hf0_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdz0 : localDz (fun y ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w j ![] = c j := by
      dsimp only [localDz, c]
      have h1 : ∀ u, fderiv ℝ (fun y ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w u ![] =
          fderiv ℝ fC w u := fun u ↦ by
        have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
          (![] : Fin 0 → Fin n → ℂ)).hasFDerivAt.comp w hf0_diff.hasFDerivAt).fderiv
        exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
      change (1 / 2 : ℂ) *
        ((fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w
          (stdRealBasis n ⟨2 * j.val, by omega⟩)) ![] -
        Complex.I *
          (fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w
            (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) ![]) = _
      rw [h1, h1]
    ext v
    have hv : v = ![v 0] := by ext r; fin_cases r; rfl
    rw [hv, altWedge_one_left, Fin.sum_univ_one]
    have hrem : (0 : Fin 1).removeNth ![v 0] = ![] := by ext r; exact r.elim0
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, hrem, hdz0,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have hwedge_sum : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ),
      altWedge (∑ j ∈ s, g j) (β w) = ∑ j ∈ s, altWedge (g j) (β w) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]
  change localDel (fun y ↦ fC y • β y) w = _
  rw [localDel_eq_sum_dz hprod_diff, localDel_eq_sum_dz hβ, hdel0, hwedge_sum, map_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdz j, altWedge_add_right, altWedge_smul_right, altWedge_smul_right, altWedge_smul_left,
    map_add, altDomCast_smul_complex, altDomCast_smul_complex]

/-- Local graded Leibniz rule for `localDbar` acting on a `1`-form wedged with a `k`-form:
`∂̄(η ∧ β) = (∂̄ η) ∧ β - η ∧ (∂̄ β)`. -/
lemma localDbar_wedge_one_left {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)}
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hη : DifferentiableAt ℝ η w) (hβ : DifferentiableAt ℝ β w) :
    localDbar (fun y ↦ altDomCast (by omega : 1 + k = k + 1) (altWedge (η y) (β y))) w =
      altDomCast (by omega : 2 + k = k + 2) (altWedge (localDbar η w) (β w)) -
      altDomCast (by omega : 1 + (k + 1) = k + 2) (altWedge (η w) (localDbar β w)) := by
  let castCLM : ((Fin n → ℂ) [⋀^Fin (1 + k)]→L[ℝ] ℂ) →L[ℝ]
      ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
    (altDomCast (by omega : 1 + k = k + 1)).toContinuousLinearMap
  have hcomp_has : HasFDerivAt
      (fun y ↦ altDomCast (by omega : 1 + k = k + 1) (altWedge (η y) (β y)))
      (castCLM.comp (((altWedgeCLM n 1 k).isBoundedBilinearMap.deriv (η w, β w)).comp
        ((fderiv ℝ η w).prod (fderiv ℝ β w)))) w := by
    have hbil : HasFDerivAt (fun y ↦ altWedge (η y) (β y))
        (((altWedgeCLM n 1 k).isBoundedBilinearMap.deriv (η w, β w)).comp
          ((fderiv ℝ η w).prod (fderiv ℝ β w))) w := by
      change HasFDerivAt ((fun p : ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) ×
          ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) ↦ altWedgeCLM n 1 k p.1 p.2) ∘
          fun y ↦ (η y, β y)) _ w
      exact ((altWedgeCLM n 1 k).isBoundedBilinearMap.hasFDerivAt (η w, β w)).comp w
        (hη.hasFDerivAt.prodMk hβ.hasFDerivAt)
    exact castCLM.hasFDerivAt.comp w hbil
  have hdzb : ∀ j : Fin n,
      localDzBar (fun y ↦ altDomCast (by omega : 1 + k = k + 1) (altWedge (η y) (β y))) w j =
        altDomCast (by omega : 1 + k = k + 1) (altWedge (localDzBar η w j) (β w)) +
        altDomCast (by omega : 1 + k = k + 1) (altWedge (η w) (localDzBar β w j)) := fun j ↦ by
    dsimp only [localDzBar]
    rw [hcomp_has.fderiv]
    have heval : ∀ u : Fin n → ℂ,
        (castCLM.comp (((altWedgeCLM n 1 k).isBoundedBilinearMap.deriv (η w, β w)).comp
          ((fderiv ℝ η w).prod (fderiv ℝ β w)))) u =
        altDomCast (by omega : 1 + k = k + 1) (altWedge (η w) (fderiv ℝ β w u)) +
        altDomCast (by omega : 1 + k = k + 1) (altWedge (fderiv ℝ η w u) (β w)) := fun u ↦ by
      change altDomCast _ (altWedge (η w) (fderiv ℝ β w u) + altWedge (fderiv ℝ η w u) (β w)) = _
      rw [map_add]
    rw [heval, heval, altWedge_smul_left, altWedge_smul_right, altWedge_add_left,
      altWedge_add_right, altWedge_smul_left, altWedge_smul_right,
      altDomCast_smul_complex, altDomCast_smul_complex, map_add, map_add]
    simp only [smul_add, altDomCast_smul_complex]; abel
  have hwedge_sum_l : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ),
      altWedge (∑ j ∈ s, g j) (β w) = ∑ j ∈ s, altWedge (g j) (β w) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]
  have hwedge_sum_r : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
      altWedge (η w) (∑ j ∈ s, g j) = ∑ j ∈ s, altWedge (η w) (g j) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]
  rw [localDbar_eq_sum_dzBar hcomp_has.differentiableAt, localDbar_eq_sum_dzBar hη,
    localDbar_eq_sum_dzBar hβ, hwedge_sum_l, hwedge_sum_r, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdzb j, altWedge_add_right, map_add, altWedge_one_one_assoc, altWedge_one_one_swap,
    sub_eq_add_neg]
  congr 1

/-- Local curvature identity: `-(∂̄(∂ φ) w) = (-2 i) • d(localChernConn φ) w`! -/
lemma localDbar_localDel_eq_curv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {w : Fin n → ℂ} (hw : w ∈ U) :
    -(localDbar (localDel (fun y ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (φ y : ℂ))) w) =
      (-2 * Complex.I) • extDeriv (localChernConn φ) w := by
  let φ0 : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
    fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (φ y : ℂ)
  change -(localDbar (localDel φ0) w) = _
  have hφ0_cd : ContDiffOn ℝ ∞ φ0 U := by
    let emb : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) c
          map_add' := fun _ _ ↦ by ext _; rfl
          map_smul' := fun _ _ ↦ by ext _; rfl }
        1 fun c ↦ by
          rw [one_mul]
          refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg c) fun _ ↦ by simp
    exact emb.contDiff.comp_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ)
  have hdel_cd : ContDiffOn ℝ ∞ (localDel φ0) U := contDiffOn_localDel_of_open hU hφ0_cd
  have hdbar_cd : ContDiffOn ℝ ∞ (localDbar φ0) U := contDiffOn_localDbar_of_open hU hφ0_cd
  have hdel_diff : DifferentiableAt ℝ (localDel φ0) w :=
    (hdel_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hdbar_diff : DifferentiableAt ℝ (localDbar φ0) w :=
    (hdbar_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hev : localChernConn φ =ᶠ[𝓝 w]
      fun y ↦ (Complex.I / 4 : ℂ) • (localDbar φ0 y - localDel φ0 y) := by
    filter_upwards [hU.mem_nhds hw] with y hy
    have hφy : DifferentiableAt ℝ φ y := (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    ext v
    have hv : v = ![v 0] := by ext r; fin_cases r; rfl
    rw [hv, localChernConn_eq_I_div_four_dbar_sub_del hφy (v 0)]
    have h0_proj : ∀ q, pointwiseBidegreeProj n 0 0 (φ0 q) = φ0 q := fun q ↦ by
      rw [pointwiseBidegreeProj_eq_self_iff le_rfl]; intro z u; simp [φ0]
    have hdbar_y : localDbar φ0 y = pointwiseBidegreeProj n 1 0 (extDeriv φ0 y) := by
      dsimp only [localDbar]; rw [Finset.sum_range_one]
      have hfn : (fun q ↦ pointwiseBidegreeProj n 0 0 (φ0 q)) = φ0 := funext h0_proj
      rw [hfn]
    have hdel_y : localDel φ0 y = pointwiseBidegreeProj n 1 1 (extDeriv φ0 y) := by
      dsimp only [localDel]; rw [Finset.sum_range_one]
      have hfn : (fun q ↦ pointwiseBidegreeProj n 0 0 (φ0 q)) = φ0 := funext h0_proj
      rw [hfn]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul,
      hdbar_y, hdel_y]
  have hid := localDolbeault_identities hU hφ0_cd hw
  have hdiff_sub : DifferentiableAt ℝ (fun y ↦ localDbar φ0 y - localDel φ0 y) w :=
    hdbar_diff.fun_sub hdel_diff
  have hsm_cd : DifferentiableAt ℝ (fun y ↦ (Complex.I / 4 : ℂ) •
      (localDbar φ0 y - localDel φ0 y)) w :=
    differentiableAt_altForm_of_apply fun v ↦
      (differentiableAt_const (Complex.I / 4 : ℂ)).mul
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hdiff_sub)
  have hdel_neg : localDel (fun y ↦ -localDel φ0 y) w = -(localDel (localDel φ0) w) := by
    have h1 := localDel_smul_antihol (differentiableAt_const (-1 : ℂ)) hdel_diff
    simpa only [star_neg, star_one, neg_one_smul] using h1
  have hdbar_neg : localDbar (fun y ↦ -localDel φ0 y) w = -(localDbar (localDel φ0) w) := by
    have h1 := localDbar_smul_hol (differentiableAt_const (-1 : ℂ)) hdel_diff
    simpa only [neg_one_smul] using h1
  have hcurv : extDeriv (localChernConn φ) w =
      (Complex.I / 4 : ℂ) • (-(localDbar (localDel φ0) w) - localDbar (localDel φ0) w) := by
    rw [hev.extDeriv_eq, extDeriv_eq_localDel_add_localDbar hsm_cd]
    have h1 : localDel (fun y ↦ (Complex.I / 4 : ℂ) • (localDbar φ0 y - localDel φ0 y)) w =
        (Complex.I / 4 : ℂ) • localDel (fun y ↦ localDbar φ0 y - localDel φ0 y) w := by
      have h := localDel_smul_antihol (differentiableAt_const (star (Complex.I / 4 : ℂ))) hdiff_sub
      simpa only [star_star] using h
    have h2 : localDbar (fun y ↦ (Complex.I / 4 : ℂ) • (localDbar φ0 y - localDel φ0 y)) w =
        (Complex.I / 4 : ℂ) • localDbar (fun y ↦ localDbar φ0 y - localDel φ0 y) w :=
      localDbar_smul_hol (differentiableAt_const (Complex.I / 4 : ℂ)) hdiff_sub
    have hsub_eq : (fun y ↦ localDbar φ0 y - localDel φ0 y) =
        fun y ↦ localDbar φ0 y + (-localDel φ0 y) := funext fun y ↦ sub_eq_add_neg _ _
    rw [h1, h2, hsub_eq, localDel_add hdbar_diff hdel_diff.fun_neg,
      localDbar_add hdbar_diff hdel_diff.fun_neg, hdel_neg, hdbar_neg, hid.1, hid.2.1,
      neg_zero, add_zero, zero_add (-localDbar (localDel φ0) w), ← smul_add]
    have hanti : localDel (localDbar φ0) w = -(localDbar (localDel φ0) w) :=
      eq_neg_of_add_eq_zero_left hid.2.2
    rw [hanti, sub_eq_add_neg]
  rw [hcurv, smul_smul]
  have hcoeff : (-2 * Complex.I) * (Complex.I / 4 : ℂ) = (1 / 2 : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
  rw [hcoeff]
  ext v; simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul]; ring

/-- **Curvature Anticommutator Formula (`∂_E ∂̄_E + ∂̄_E ∂_E = -2 i • Θ(E) ∧ ·`)**! -/
theorem lbDel_dbar_add_dbar_del {E : HermHolLineBundle d M} {k : ℕ}
    (α : LineBundleCInfForm E k) :
    lbDel E (k + 1) (lbDbar E k α) + lbDbar E (k + 1) (lbDel E k α) =
      (-2 * Complex.I) • LineBundleCInfForm.castDeg (by omega : 2 + k = k + 2)
        (lbWedgeLeft E 2 k E.curvatureForm α) := by
  apply LineBundleCInfForm.ext_on_mem; intro i e he w hw hi
  let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (E.cover i : Set M)
  have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (E.cover i).isOpen
  have hwVi : w ∈ Vi := ⟨hw, hi⟩
  let φ : (Fin d → ℂ) → ℝ := E.weight i ∘ e.symm
  have hφ_cd : ContDiffOn ℝ ∞ φ Vi := E.weight_smooth i e he
  let φ0 : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
    fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (φ y : ℂ)
  have hφ0_cd : ContDiffOn ℝ ∞ φ0 Vi := by
    let emb : ℂ →L[ℝ] ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c
          map_add' := fun _ _ ↦ by ext _; rfl
          map_smul' := fun _ _ ↦ by ext _; rfl }
        1 fun c ↦ by
          rw [one_mul]
          refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg c) fun _ ↦ by simp
    exact emb.contDiff.comp_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ_cd)
  let dφ : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) := localDel φ0
  have hdφ_cd : ContDiffOn ℝ ∞ dφ Vi := contDiffOn_localDel_of_open hVi_open hφ0_cd
  have hlbDel_eq : ∀ {m : ℕ} (γ : LineBundleCInfForm E m) {y : Fin d → ℂ}, y ∈ Vi →
      (lbDel E m γ).inChart i e he y =
        localDel (γ.inChart i e he) y -
          altDomCast (by omega : 1 + m = m + 1) (altWedge (dφ y) (γ.inChart i e he y)) := by
    intro m γ y hy
    have hφy : DifferentiableAt ℝ φ y :=
      (hφ_cd.contDiffAt (hVi_open.mem_nhds hy)).differentiableAt (by simp)
    have hγy : DifferentiableAt ℝ (γ.inChart i e he) y :=
      ((γ.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds hy)).differentiableAt (by simp)
    rw [lbDel_inChart_of_mem γ i he hy.1 hy.2]
    change (Real.exp (φ y) : ℂ) •
        localDel (fun q ↦ (Real.exp (-φ q) : ℂ) • γ.inChart i e he q) y = _
    rw [localDel_smul_real_fun (f := fun q ↦ Real.exp (-φ q)) hφy.neg.exp hγy, smul_add, smul_smul]
    have hexp1 : (Real.exp (φ y) : ℂ) * (Real.exp (-φ y) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hdexp : localDel (fun q ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (Real.exp (-φ q) : ℂ)) y =
        (-(Real.exp (-φ y) : ℂ)) • dφ y := by
      have hfd : fderiv ℝ (fun q ↦ (Real.exp (-φ q) : ℂ)) y =
          (-(Real.exp (-φ y) : ℂ)) • fderiv ℝ (fun q ↦ (φ q : ℂ)) y := by
        have h1 : HasFDerivAt (fun q ↦ Real.exp (-φ q))
            (-(Real.exp (-φ y) • fderiv ℝ φ y)) y := by
          have h := (Real.hasDerivAt_exp (-φ y)).comp_hasFDerivAt y hφy.hasFDerivAt.fun_neg
          simpa only [Function.comp_def, smul_neg] using h
        have h2 := Complex.ofRealCLM.hasFDerivAt.comp y h1
        have h3 := Complex.ofRealCLM.hasFDerivAt.comp y hφy.hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ fun q ↦ Real.exp (-φ q)) y =
          (-(Real.exp (-φ y) : ℂ)) • fderiv ℝ (Complex.ofRealCLM ∘ φ) y
        rw [h2.fderiv, h3.fderiv]
        ext u; simp [Complex.real_smul]
      have hdiff_exp : DifferentiableAt ℝ (fun q ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (Real.exp (-φ q) : ℂ)) y :=
        differentiableAt_altForm_of_apply fun _ ↦
          Complex.ofRealCLM.differentiableAt.comp y hφy.neg.exp
      have hdiff_φ0 : DifferentiableAt ℝ φ0 y :=
        (hφ0_cd.contDiffAt (hVi_open.mem_nhds hy)).differentiableAt (by simp)
      dsimp only [dφ]
      rw [localDel_eq_sum_dz hdiff_exp, localDel_eq_sum_dz hdiff_φ0, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← altDomCast_smul_complex, ← altWedge_smul_right]
      congr 2; ext v
      have hv0 : v = ![] := by ext r; exact r.elim0
      rw [hv0]
      have hev1 : ∀ u, fderiv ℝ (fun q ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (Real.exp (-φ q) : ℂ)) y u ![] =
          fderiv ℝ (fun q ↦ (Real.exp (-φ q) : ℂ)) y u := fun u ↦ by
        have hc := ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          (![] : Fin 0 → Fin d → ℂ)).hasFDerivAt.comp y hdiff_exp.hasFDerivAt).fderiv
        exact (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
      have hev2 : ∀ u, fderiv ℝ φ0 y u ![] = fderiv ℝ (fun q ↦ (φ q : ℂ)) y u := fun u ↦ by
        have hc := ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          (![] : Fin 0 → Fin d → ℂ)).hasFDerivAt.comp y hdiff_φ0.hasFDerivAt).fderiv
        exact (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
      dsimp only [localDz]
      change (1 / 2 : ℂ) *
          ((fderiv ℝ (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (Real.exp (-φ q) : ℂ)) y (stdRealBasis d ⟨2 * j.val, by omega⟩)) ![] -
            Complex.I *
              (fderiv ℝ (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                (Real.exp (-φ q) : ℂ)) y (stdRealBasis d ⟨2 * j.val + 1, by omega⟩)) ![]) =
        (-(Real.exp (-φ y) : ℂ)) * ((1 / 2 : ℂ) *
          ((fderiv ℝ φ0 y (stdRealBasis d ⟨2 * j.val, by omega⟩)) ![] -
            Complex.I * (fderiv ℝ φ0 y (stdRealBasis d ⟨2 * j.val + 1, by omega⟩)) ![]))
      rw [hev1, hev1, hev2, hev2, hfd]
      simp only [_root_.smul_apply, smul_eq_mul]; ring
    rw [hexp1, one_smul, hdexp, altWedge_smul_left, altDomCast_smul_complex, smul_smul]
    have hneg1 : (Real.exp (φ y) : ℂ) * -(Real.exp (-φ y) : ℂ) = -1 := by
      linear_combination -hexp1
    rw [hneg1, neg_one_smul]; abel
  have hev_lbDel : (lbDel E k α).inChart i e he =ᶠ[𝓝 w]
      fun y ↦ localDel (α.inChart i e he) y +
        (-altDomCast (by omega : 1 + k = k + 1) (altWedge (dφ y) (α.inChart i e he y))) := by
    filter_upwards [hVi_open.mem_nhds hwVi] with y hy
    rw [hlbDel_eq α hy, sub_eq_add_neg]
  have hev_lbDbar : (lbDbar E k α).inChart i e he =ᶠ[𝓝 w] localDbar (α.inChart i e he) := by
    filter_upwards [hVi_open.mem_nhds hwVi] with y hy
    exact lbDbar_inChart_of_mem α i he hy.1 hy.2
  have hα_diff : DifferentiableAt ℝ (α.inChart i e he) w :=
    ((α.contDiffOn i e he).contDiffAt (hVi_open.mem_nhds hwVi)).differentiableAt (by simp)
  have hdφ_diff : DifferentiableAt ℝ dφ w :=
    (hdφ_cd.contDiffAt (hVi_open.mem_nhds hwVi)).differentiableAt (by simp)
  have hdelα_diff : DifferentiableAt ℝ (localDel (α.inChart i e he)) w :=
    ((contDiffOn_localDel_of_open hVi_open (α.contDiffOn i e he)).contDiffAt
      (hVi_open.mem_nhds hwVi)).differentiableAt (by simp)
  have hwedge_diff : DifferentiableAt ℝ
      (fun y ↦ altDomCast (by omega : 1 + k = k + 1) (altWedge (dφ y) (α.inChart i e he y))) w := by
    let castCLM : ((Fin d → ℂ) [⋀^Fin (1 + k)]→L[ℝ] ℂ) →L[ℝ]
        ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
      (altDomCast (by omega : 1 + k = k + 1)).toContinuousLinearMap
    exact (castCLM.hasFDerivAt.comp w
      (((altWedgeCLM d 1 k).isBoundedBilinearMap.hasFDerivAt (dφ w, α.inChart i e he w)).comp w
        (hdφ_diff.hasFDerivAt.prodMk hα_diff.hasFDerivAt))).differentiableAt
  have hdbar_neg : localDbar (fun y ↦ -altDomCast (by omega : 1 + k = k + 1)
        (altWedge (dφ y) (α.inChart i e he y))) w =
      -(localDbar (fun y ↦ altDomCast (by omega : 1 + k = k + 1)
        (altWedge (dφ y) (α.inChart i e he y))) w) := by
    have h := localDbar_smul_hol (differentiableAt_const (-1 : ℂ)) hwedge_diff
    simpa only [neg_one_smul] using h
  rw [LineBundleCInfForm.inChart_add, LineBundleCInfForm.inChart_smul,
    LineBundleCInfForm.inChart_castDeg, lbWedgeLeft_inChart,
    E.curvatureForm_inChart_of_mem he i hw hi, hlbDel_eq (lbDbar E k α) hwVi,
    lbDbar_inChart_of_mem (lbDel E k α) i he hw hi, localDel_eq_of_eventuallyEq hev_lbDbar,
    lbDbar_inChart_of_mem α i he hw hi, localDbar_eq_of_eventuallyEq hev_lbDel,
    localDbar_add hdelα_diff hwedge_diff.fun_neg, hdbar_neg,
    localDbar_wedge_one_left hdφ_diff hα_diff]
  have hid := (localDolbeault_identities hVi_open (α.contDiffOn i e he) hwVi).2.2
  have hcurv := localDbar_localDel_eq_curv hVi_open hφ_cd hwVi
  have hrearr :
      (localDel (localDbar (α.inChart i e he)) w -
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (dφ w) (localDbar (α.inChart i e he) w))) +
      (localDbar (localDel (α.inChart i e he)) w +
        -(altDomCast (by omega : 2 + k = k + 2)
            (altWedge (localDbar dφ w) (α.inChart i e he w)) -
          altDomCast (by omega : 1 + (k + 1) = k + 2)
            (altWedge (dφ w) (localDbar (α.inChart i e he) w)))) =
      (localDel (localDbar (α.inChart i e he)) w + localDbar (localDel (α.inChart i e he)) w) +
        altDomCast (by omega : 2 + k = k + 2)
          (altWedge (-(localDbar dφ w)) (α.inChart i e he w)) := by
    rw [altWedge_neg_left, map_neg]; abel
  rw [hrearr, hid, zero_add, hcurv, altWedge_smul_left, altDomCast_smul_complex]

/-- **Bochner–Kodaira–Nakano Identity (degree `m + 2`)**:
`Δ''_E α - Δ'_E α = 2 • (Θ(E) ∧ Λ_E α - Λ_E (Θ(E) ∧ α))`! -/
theorem lbLaplacianDbar_sub_del_eq_curv_comm [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) {m : ℕ}
    (α : LineBundleCInfForm E (m + 2)) :
    lbLaplacianDbar g E (m + 2) α - lbLaplacianDel g E (m + 2) α =
      (2 : ℂ) •
        (LineBundleCInfForm.castDeg (by omega : 2 + m = m + 2)
            (lbWedgeLeft E 2 m E.curvatureForm (lbDualLefschetz g E m α)) -
         lbDualLefschetz g E (m + 2)
           (LineBundleCInfForm.castDeg (by omega : 2 + (m + 2) = m + 4)
             (lbWedgeLeft E 2 (m + 2) E.curvatureForm α))) := by
  suffices h : (-Complex.I) • (lbLaplacianDel g E (m + 2) α - lbLaplacianDbar g E (m + 2) α) =
      (-Complex.I) •
        ((-2 : ℂ) •
          (LineBundleCInfForm.castDeg (by omega : 2 + m = m + 2)
              (lbWedgeLeft E 2 m E.curvatureForm (lbDualLefschetz g E m α)) -
           lbDualLefschetz g E (m + 2)
             (LineBundleCInfForm.castDeg (by omega : 2 + (m + 2) = m + 4)
               (lbWedgeLeft E 2 (m + 2) E.curvatureForm α)))) by
    have heq := smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) h
    have hneg := congrArg Neg.neg heq
    simpa only [neg_sub, ← neg_smul, neg_neg] using hneg
  have hnegI_sub : ∀ x y : LineBundleCInfForm E (m + 2),
      (-Complex.I) • (x - y) = (-Complex.I) • x + Complex.I • y := fun x y ↦ by
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  rw [hnegI_sub]
  dsimp only [lbLaplacianDel, lbLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
  rw [smul_add, smul_add,
    ← map_smul (lbDel E (m + 1)) (-Complex.I) (lbDelStar g E (m + 1) α),
    ← map_smul (lbDbar E (m + 1)) Complex.I (lbDbarStar g E (m + 1) α),
    ← lb_kahler_identity_dbar_succ g E α,
    ← lb_kahler_identity_dbar_succ g E (lbDel E (m + 2) α),
    ← lb_kahler_identity_del_succ g E α,
    ← lb_kahler_identity_del_succ g E (lbDbar E (m + 2) α),
    map_sub, map_sub]
  have hsum :
      lbDel E (m + 1) (lbDualLefschetz g E (m + 1) (lbDbar E (m + 2) α)) -
        lbDel E (m + 1) (lbDbar E m (lbDualLefschetz g E m α)) +
      (lbDualLefschetz g E (m + 2) (lbDbar E (m + 3) (lbDel E (m + 2) α)) -
        lbDbar E (m + 1) (lbDualLefschetz g E (m + 1) (lbDel E (m + 2) α))) +
      (lbDbar E (m + 1) (lbDualLefschetz g E (m + 1) (lbDel E (m + 2) α)) -
        lbDbar E (m + 1) (lbDel E m (lbDualLefschetz g E m α)) +
      (lbDualLefschetz g E (m + 2) (lbDel E (m + 3) (lbDbar E (m + 2) α)) -
        lbDel E (m + 1) (lbDualLefschetz g E (m + 1) (lbDbar E (m + 2) α)))) =
      lbDualLefschetz g E (m + 2)
        (lbDel E (m + 3) (lbDbar E (m + 2) α) +
          lbDbar E (m + 3) (lbDel E (m + 2) α)) -
      (lbDel E (m + 1) (lbDbar E m (lbDualLefschetz g E m α)) +
        lbDbar E (m + 1) (lbDel E m (lbDualLefschetz g E m α))) := by
    rw [map_add]; abel
  rw [hsum, lbDel_dbar_add_dbar_del α, lbDel_dbar_add_dbar_del (lbDualLefschetz g E m α),
    map_smul, ← smul_sub, smul_smul]
  have hc : (-Complex.I) * (-2 : ℂ) = 2 * Complex.I := by ring
  rw [hc, show (-2 * Complex.I : ℂ) = -(2 * Complex.I) by ring, neg_smul, ← smul_neg, neg_sub]

/-- **Bochner–Kodaira–Nakano Identity on `(d, 1)`-Forms (`1 ≤ d`)**:
the `Λ_E(Θ(E) ∧ u)` term vanishes identically by bidegree (`(d + 1, 2)` vanishes on `ℂ^d`)! -/
theorem lbLaplacianDbar_sub_del_d1 [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {u : LineBundleCInfForm E (d + 1)} (hu : u ∈ LineBundleBidegreeForms E (d + 1) d) :
    lbLaplacianDbar g E (d + 1) u - lbLaplacianDel g E (d + 1) u =
      (2 : ℂ) • LineBundleCInfForm.castDeg (by omega : 2 + (d - 1) = d + 1)
        (lbWedgeLeft E 2 (d - 1) E.curvatureForm
          (lbDualLefschetz g E (d - 1) (LineBundleCInfForm.castDeg (by omega : d + 1 = (d - 1) + 2)
            u))) := by
  have heq : (d - 1) + 2 = d + 1 := by omega
  let u' := LineBundleCInfForm.castDeg heq.symm u
  have hbkn := lbLaplacianDbar_sub_del_eq_curv_comm g E u'
  have hvan : lbWedgeLeft E 2 ((d - 1) + 2) E.curvatureForm u' = 0 := by
    have hu' : u' ∈ LineBundleBidegreeForms E ((d - 1) + 2) d :=
      lbCastDeg_mem_bidegreeForms heq.symm hu
    have hw := lbWedgeLeft_mem_bidegreeForms (by omega : 1 ≤ 2) (by omega : d ≤ (d - 1) + 2)
      E.curvatureForm_mem_bidegree_one_one hu'
    rw [lbBidegreeForms_eq_bot_of_gt (Or.inl (by omega : d < 1 + d)), Submodule.mem_bot] at hw
    exact hw
  rw [hvan, map_zero, map_zero, sub_zero] at hbkn
  have hcast := congrArg (LineBundleCInfForm.castDeg heq) hbkn
  rw [map_sub, map_smul, LineBundleCInfForm.castDeg_castDeg] at hcast
  have hLapDbar : ∀ {a b : ℕ} (h : a = b) (γ : LineBundleCInfForm E a),
      LineBundleCInfForm.castDeg h (lbLaplacianDbar g E a γ) =
        lbLaplacianDbar g E b (LineBundleCInfForm.castDeg h γ) := fun h γ ↦ by
    subst h; rw [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.castDeg_rfl]
  have hLapDel : ∀ {a b : ℕ} (h : a = b) (γ : LineBundleCInfForm E a),
      LineBundleCInfForm.castDeg h (lbLaplacianDel g E a γ) =
        lbLaplacianDel g E b (LineBundleCInfForm.castDeg h γ) := fun h γ ↦ by
    subst h; rw [LineBundleCInfForm.castDeg_rfl, LineBundleCInfForm.castDeg_rfl]
  rw [hLapDbar heq u', hLapDel heq u'] at hcast
  have hu_back : LineBundleCInfForm.castDeg heq u' = u := by
    dsimp only [u']; rw [LineBundleCInfForm.castDeg_castDeg, LineBundleCInfForm.castDeg_rfl]
  rw [hu_back] at hcast
  exact hcast

/-- Global nonnegativity of `manifoldIntegral` for any top-degree form with pointwise nonnegative
real part on `stdRealBasis d`! -/
lemma manifoldIntegral_re_nonneg_of_nonneg [CompactSpace M] [T2Space M]
    (Ω : CInfDifferentialForm d M (2 * d))
    (hnn : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → 0 ≤ (Ω.inChart e he w (stdRealBasis d)).re) :
    0 ≤ (manifoldIntegral d M Ω).re := by
  by_cases hex : ∃ (e₀ : OpenPartialHomeomorph M (Fin d → ℂ)) (he₀ : e₀ ∈ atlas (Fin d → ℂ) M)
      (w₀ : Fin d → ℂ), w₀ ∈ e₀.target ∧ 0 < (Ω.inChart e₀ he₀ w₀ (stdRealBasis d)).re
  · obtain ⟨e₀, he₀, w₀, hw₀, hpos₀⟩ := hex
    exact (manifoldIntegral_pos_of_pos Ω hnn he₀ hw₀ hpos₀).le
  · push Not at hex
    have hre0 : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
        (w : Fin d → ℂ), w ∈ e.target → (Ω.inChart e he w (stdRealBasis d)).re = 0 :=
      fun e he w hw ↦ le_antisymm (hex e he w hw) (hnn e he w hw)
    let Ωre : CInfDifferentialForm d M (2 * d) := (1 / 2 : ℂ) • (Ω + cinfConjForm d M (2 * d) Ω)
    have hΩre0 : Ωre = 0 := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · apply alt_ext_on_stdRealBasis; intro I
        by_cases hinj : Function.Injective I
        · let σ : Equiv.Perm (Fin (2 * d)) :=
            Equiv.ofBijective I (Finite.injective_iff_bijective.mp hinj)
          have hI : stdRealBasis d ∘ I = stdRealBasis d ∘ σ := rfl
          rw [hI]
          have hperm := (Ωre.inChart e he w).toAlternatingMap.map_perm (stdRealBasis d) σ
          change (Ωre.inChart e he w).toAlternatingMap (stdRealBasis d ∘ σ) = 0
          rw [hperm]
          have hval0 : Ωre.inChart e he w (stdRealBasis d) = 0 := by
            dsimp only [Ωre]
            rw [CInfDifferentialForm.inChart_smul, CInfDifferentialForm.inChart_add,
              cinfConjForm_inChart, ContinuousAlternatingMap.smul_apply,
              ContinuousAlternatingMap.add_apply, conjAltForm_apply, smul_eq_mul,
              Complex.star_def, Complex.add_conj, hre0 e he w hw]
            simp
          change (Equiv.Perm.sign σ : ℤ) • Ωre.inChart e he w (stdRealBasis d) = 0
          rw [hval0, smul_zero]
        · rw [Function.not_injective_iff] at hinj
          obtain ⟨a, b, hab, hne⟩ := hinj
          exact (Ωre.inChart e he w).map_eq_zero_of_eq _ (congrArg (stdRealBasis d) hab) hne
      · rw [Ωre.zero_outside e he w hw]; rfl
    have hint := congrArg (manifoldIntegral d M) hΩre0
    dsimp only [Ωre] at hint
    rw [map_zero, map_smul, map_add, manifoldIntegral_conj, smul_eq_mul, Complex.star_def,
      Complex.add_conj] at hint
    have hre : ((manifoldIntegral d M Ω).re : ℂ) = 0 := by
      push_cast at hint; linear_combination hint
    exact (Complex.ofReal_eq_zero.mp hre).symm.le

/-- Canonical flat holomorphic volume `(n, 0)`-form `Ω_n = dz_0 ∧ … ∧ dz_{n-1}` (`det`). -/
def stdTopHolForm (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  ({ toMultilinearMap :=
      (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap.restrictScalars ℝ
     map_eq_zero_of_eq' :=
      (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).map_eq_zero_of_eq' } :
    AlternatingMap ℝ (Fin n → ℂ) ℂ (Fin n)).mkContinuous (n.factorial : ℝ) fun v ↦ by
      change ‖(Matrix.of v).det‖ ≤ (n.factorial : ℝ) * ∏ i : Fin n, ‖v i‖
      rw [Matrix.det_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (Matrix.of v) (σ i) i‖ ≤
            ∏ i : Fin n, ‖v i‖ := fun σ ↦ by
        rw [zsmul_eq_mul, norm_mul]
        have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, norm_prod]
        calc ∏ i : Fin n, ‖v (σ i) i‖
            ≤ ∏ i : Fin n, ‖v (σ i)‖ := by
              gcongr with i _; exact norm_le_pi_norm (v (σ i)) i
          _ = ∏ i : Fin n, ‖v i‖ := Fintype.prod_equiv σ _ _ fun _ ↦ rfl
      refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
      simp [Fintype.card_perm, Fintype.card_fin]

lemma stdTopHolForm_apply (n : ℕ) (v : Fin n → Fin n → ℂ) :
    stdTopHolForm n v = (Matrix.of v).det := rfl

lemma stdTopHolForm_stdComplexBasis (n : ℕ) :
    stdTopHolForm n (stdComplexBasis n) = 1 := by
  rw [stdTopHolForm_apply]
  have h1 : Matrix.of (stdComplexBasis n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext r c
    change (Pi.single r (1 : ℂ) : Fin n → ℂ) c = (1 : Matrix (Fin n) (Fin n) ℂ) r c
    by_cases h : r = c
    · subst h; simp
    · simp [Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]
  rw [h1, Matrix.det_one]

lemma stdTopHolForm_bidegree (n : ℕ) :
    pointwiseBidegreeProj n n n (stdTopHolForm n) = stdTopHolForm n := by
  rw [pointwiseBidegreeProj_eq_self_iff le_rfl]
  intro z v
  have hm : Matrix.of (fun j : Fin n ↦ z • v j) = z • Matrix.of v := by ext r c; rfl
  rw [stdTopHolForm_apply, stdTopHolForm_apply, hm, Matrix.det_smul, Fintype.card_fin]
  simp

lemma stdTopHolForm_ne_zero (n : ℕ) : stdTopHolForm n ≠ 0 := by
  intro h0
  have h := congrArg (fun f : (Fin n → ℂ) [⋀^Fin n]→L[ℝ] ℂ ↦ f (stdComplexBasis n)) h0
  rw [stdTopHolForm_stdComplexBasis] at h
  exact one_ne_zero h

lemma topHolForm_eq_smul_stdTopHolForm {n : ℕ} {η : (Fin n → ℂ) [⋀^Fin n]→L[ℝ] ℂ}
    (hη : pointwiseBidegreeProj n n n η = η) :
    η = (η (stdComplexBasis n)) • stdTopHolForm n := by
  ext v
  let A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ ∑ k : Fin n, z k • v k
        map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hAv : (fun k ↦ A (stdComplexBasis n k)) = v := by
    funext k
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      stdComplexBasis]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) A.toLinearMap =
      (Matrix.of v).transpose := by
    ext r c
    rw [LinearMap.toMatrix_apply]
    have hbc : Pi.basisFun ℂ (Fin n) c = stdComplexBasis n c := by
      ext k; simp [stdComplexBasis, Pi.basisFun_apply]
    change (A (Pi.basisFun ℂ (Fin n) c)) r = v c r
    rw [hbc, congrFun hAv c]
  have hdet : LinearMap.det A.toLinearMap = stdTopHolForm n v := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin n)), hmat, Matrix.det_transpose,
      stdTopHolForm_apply]
  have htop := topHolForm_compCLM_stdComplexBasis η hη A
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hdet, mul_comm, ← htop]
  exact congrArg η hAv.symm

lemma dzForm_stdRealBasis_even {n : ℕ} (j m : Fin n) :
    dzForm n j ![stdRealBasis n ⟨2 * m.val, by omega⟩] = if j = m then 1 else 0 := by
  rw [dzForm_apply, Matrix.cons_val_zero, stdRealBasis_even]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

lemma dzForm_stdRealBasis_odd {n : ℕ} (j m : Fin n) :
    dzForm n j ![stdRealBasis n ⟨2 * m.val + 1, by omega⟩] =
      if j = m then Complex.I else 0 := by
  rw [dzForm_apply, Matrix.cons_val_zero, stdRealBasis_odd]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

lemma altContractDual_dzForm {n k : ℕ} (j : Fin n)
    (η : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContractDual (dzForm n j) η =
      altContract (stdRealBasis n ⟨2 * j.val, by omega⟩) η +
        Complex.I • altContract (stdRealBasis n ⟨2 * j.val + 1, by omega⟩) η := by
  rw [altContractDual_apply]
  rw [← Fintype.sum_equiv (finTwoMulEquiv n).symm
    (fun p : Fin n × Fin 2 ↦
      dzForm n j ![stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩] •
        altContract (stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩) η) _
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one,
    dzForm_stdRealBasis_even, dzForm_stdRealBasis_odd]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm; have hne : j ≠ m := hm.symm; simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

lemma altContract_self {n k : ℕ} (u : Fin n → ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altContract u (altContract u β) = 0 := by
  ext v
  change β (Fin.cons u (Fin.cons u v)) = 0
  exact β.map_eq_zero_of_eq (Fin.cons u (Fin.cons u v)) (i := 0) (j := 1) rfl (by simp)

lemma altContract_swap {n k : ℕ} (u w : Fin n → ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altContract u (altContract w β) = -(altContract w (altContract u β)) := by
  ext v
  change β (Fin.cons w (Fin.cons u v)) = -(β (Fin.cons u (Fin.cons w v)))
  have hsw : Fin.cons (α := fun _ ↦ Fin n → ℂ) u (Fin.cons w v) ∘ Equiv.swap (0 : Fin (k + 2)) 1 =
      Fin.cons w (Fin.cons u v) := by
    funext r
    refine Fin.cases (by simp) (fun r' ↦ Fin.cases (by simp) (fun r'' ↦ ?_) r') r
    have h0 : r''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
    have h1 : r''.succ.succ ≠ (1 : Fin (k + 2)) := by
      intro h; exact Fin.succ_ne_zero r'' (Fin.succ_injective _ h)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [← hsw]
  exact β.map_swap (Fin.cons u (Fin.cons w v)) (by simp)

lemma altDualLefschetz_stdKahler_eq_sum_dzBar_dz {n k : ℕ}
    (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) k β =
      (Complex.I / 2 : ℂ) • ∑ m : Fin n,
        altContractDual (dzBarForm n m) (altContractDual (dzForm n m) β) := by
  rw [altDualLefschetz_stdKahler_eq_sum_contract, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [altContractDual_dzForm, map_add, map_smul, altContractDual_dzBarForm,
    altContractDual_dzBarForm, altContract_self, altContract_self,
    altContract_swap (stdRealBasis n ⟨2 * m.val, by omega⟩)
      (stdRealBasis n ⟨2 * m.val + 1, by omega⟩) β]
  ext v
  have hz0 : (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) v = 0 := rfl
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply, hz0, smul_eq_mul]
  linear_combination (altContract (stdRealBasis n ⟨2 * m.val + 1, by omega⟩)
    (altContract (stdRealBasis n ⟨2 * m.val, by omega⟩) β) v) * Complex.I_mul_I

lemma altContractDual_dzForm_stdTopHolForm {m : ℕ} (j : Fin (m + 1)) :
    altContractDual (dzForm (m + 1) j) (stdTopHolForm (m + 1)) = 0 := by
  rw [altContractDual_dzForm]
  ext v
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    altContract_apply, altContract_apply, stdTopHolForm_apply, stdTopHolForm_apply,
    stdRealBasis_even, stdRealBasis_odd]
  have hI : (Pi.single j Complex.I : Fin (m + 1) → ℂ) = Complex.I • Pi.single j (1 : ℂ) := by
    ext r; by_cases hr : r = j <;> simp [hr]
  rw [hI]
  let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) (Pi.single j (1 : ℂ)) v)
  have hrow : Matrix.of (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ)
        (Complex.I • Pi.single j (1 : ℂ)) v) =
      M₀.updateRow 0 (Complex.I • Pi.single j (1 : ℂ)) := by
    ext r c; refine Fin.cases (by simp [M₀]) (fun r' ↦ by simp [M₀, Fin.succ_ne_zero]) r
  have hu : M₀.updateRow 0 (Pi.single j (1 : ℂ)) = M₀ := by
    ext r c; refine Fin.cases (by simp [M₀]) (fun r' ↦ by simp [M₀, Fin.succ_ne_zero]) r
  change M₀.det + Complex.I * (Matrix.of (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ)
      (Complex.I • Pi.single j (1 : ℂ)) v)).det = 0
  rw [hrow, Matrix.det_updateRow_smul, hu]
  linear_combination M₀.det * Complex.I_mul_I

/-- Every `(m + 1, 1)`-form `u` on `ℂ^{m + 1}` expands canonically as
`u = (1/2) • ∑ k, (D_k u (stdComplexBasis)) • (dz̄_k ∧ Ω_{m+1})`! -/
theorem topBidegOneForm_expand {m : ℕ} {u : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ}
    (hu : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) u = u) :
    u = (1 / 2 : ℂ) • ∑ k : Fin (m + 1),
      (altContractDual (dzForm (m + 1) k) u (stdComplexBasis (m + 1))) •
        altDomCast (by omega : 1 + (m + 1) = m + 2)
          (altWedge (dzBarForm (m + 1) k) (stdTopHolForm (m + 1))) := by
  let E_b : Fin (m + 1) → (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ := fun k ↦
    altDomCast (by omega : 1 + (m + 1) = m + 2)
      (altWedge (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)))
  have hD_bideg : ∀ k : Fin (m + 1),
      pointwiseBidegreeProj (m + 1) (m + 1) (m + 1) (altContractDual (dzForm (m + 1) k) u) =
        altContractDual (dzForm (m + 1) k) u := by
    intro k
    rw [pointwiseBidegreeProj_eq_self_iff le_rfl]
    intro z v
    have huz := (pointwiseBidegreeProj_eq_self_iff (by omega : m + 1 ≤ m + 2) u).mp hu z
    by_cases hz : z = 0
    · subst hz
      have hv0 : (fun j : Fin (m + 1) ↦ (0 : ℂ) • v j) =
          Function.update (fun j : Fin (m + 1) ↦ (0 : ℂ) • v j) 0 0 := by
        funext j; by_cases hj : j = 0 <;> simp [hj]
      rw [hv0, ContinuousAlternatingMap.map_update_zero]
      simp [zero_pow (Nat.succ_ne_zero m)]
    · have hstar_ne : star z ≠ 0 := by simpa using hz
      apply mul_left_cancel₀ hstar_ne
      have hexp1 : z • stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩ =
          z.re • stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩ +
          z.im • stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩ := by
        ext r; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul,
          stdRealBasis_even, stdRealBasis_odd]
        by_cases hr : r = k
        · subst hr; simp only [Pi.single_eq_same, mul_one]; exact (Complex.re_add_im z).symm
        · simp [Pi.single_eq_of_ne hr]
      have hexp2 : z • stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩ =
          (-z.im) • stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩ +
          z.re • stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩ := by
        ext r; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, Complex.ofReal_neg,
          smul_eq_mul, stdRealBasis_even, stdRealBasis_odd]
        by_cases hr : r = k
        · subst hr; simp only [Pi.single_eq_same, mul_one]
          conv_lhs => rw [(Complex.re_add_im z).symm]
          linear_combination (z.im : ℂ) * Complex.I_mul_I
        · simp [Pi.single_eq_of_ne hr]
      have hcons_smul : ∀ (a : Fin (m + 1) → ℂ),
          Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) (z • a) (fun j ↦ z • v j) =
            fun r ↦ z • Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) a v r := fun a ↦ by
        funext r; refine Fin.cases rfl (fun _ ↦ rfl) r
      have h1 := huz (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩) v)
      have h2 := huz (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩) v)
      rw [← hcons_smul, hexp1] at h1
      rw [← hcons_smul, hexp2] at h2
      have hlin : ∀ (a b : Fin (m + 1) → ℂ) (r₁ r₂ : ℝ),
          u (Fin.cons (r₁ • a + r₂ • b) (fun j ↦ z • v j)) =
            (r₁ : ℂ) * u (Fin.cons a (fun j ↦ z • v j)) +
            (r₂ : ℂ) * u (Fin.cons b (fun j ↦ z • v j)) := fun a b r₁ r₂ ↦ by
        have hu1 : Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) (r₁ • a + r₂ • b) (fun j ↦ z • v j) =
            Function.update (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) 0 (fun j ↦ z • v j)) 0
              (r₁ • a + r₂ • b) := by funext r; refine Fin.cases rfl (fun _ ↦ rfl) r
        rw [hu1, u.map_update_add, u.map_update_smul, u.map_update_smul, Complex.real_smul,
          Complex.real_smul]
        congr 2 <;> apply congrArg u <;> (funext r; refine Fin.cases rfl (fun _ ↦ rfl) r)
      rw [hlin] at h1 h2
      have hcomb : star z * (u (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩)
            (fun j ↦ z • v j)) +
          Complex.I * u (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩)
            (fun j ↦ z • v j))) =
          star z * (z ^ (m + 1) * (u (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩) v) +
            Complex.I * u (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩) v))) := by
        have hsz : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have he12 : m + 2 - (m + 1) = 1 := by omega
        rw [he12, pow_one] at h1 h2
        rw [Complex.ofReal_neg] at h2
        conv_lhs => rw [hsz]
        linear_combination h1 + Complex.I * h2 -
          (z.im : ℂ) * u (Fin.cons (stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩)
            (fun j ↦ z • v j)) * Complex.I_mul_I
      simpa only [altContractDual_dzForm, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, altContract_apply,
        Nat.sub_self, pow_zero, mul_one] using hcomb
  have hD_E : ∀ j k : Fin (m + 1),
      altContractDual (dzForm (m + 1) j) (E_b k) =
        (if j = k then (2 : ℂ) else 0) • stdTopHolForm (m + 1) := by
    intro j k
    have hzero := altContractDual_dzForm_stdTopHolForm j
    dsimp only [E_b]
    rw [altContractDual_dzForm, altContract_altWedge_one_left_succ,
      altContract_altWedge_one_left_succ, dzBarForm_stdRealBasis_even,
      dzBarForm_stdRealBasis_odd]
    have hkill : altDomCast (by omega : 1 + m = m + 1)
          (altWedge (dzBarForm (m + 1) k)
            (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩) (stdTopHolForm (m + 1)))) +
        Complex.I • altDomCast (by omega : 1 + m = m + 1)
          (altWedge (dzBarForm (m + 1) k)
            (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
              (stdTopHolForm (m + 1)))) = 0 := by
      rw [← altDomCast_smul_complex, ← altWedge_smul_right, ← map_add, ← altWedge_add_right,
        ← altContractDual_dzForm, hzero, altWedge_zero_right_form, map_zero]
    have hrearr :
        ((if k = j then (1 : ℂ) else 0) • stdTopHolForm (m + 1) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩)
                (stdTopHolForm (m + 1))))) +
        Complex.I • ((if k = j then (-Complex.I) else 0) • stdTopHolForm (m + 1) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
                (stdTopHolForm (m + 1))))) =
        ((if k = j then (1 : ℂ) else 0) + Complex.I * (if k = j then (-Complex.I) else 0)) •
            stdTopHolForm (m + 1) -
          (altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩)
                (stdTopHolForm (m + 1)))) +
          Complex.I • altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
                (stdTopHolForm (m + 1))))) := by
      rw [smul_sub, smul_smul, add_smul]; abel
    rw [hrearr, hkill, sub_zero]
    congr 1
    by_cases hjk : j = k
    · subst hjk; simp [Complex.I_mul_I]; norm_num
    · have hkj : k ≠ j := Ne.symm hjk; simp [hjk, hkj]
  let η : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ :=
    u - (1 / 2 : ℂ) • ∑ k : Fin (m + 1),
      (altContractDual (dzForm (m + 1) k) u (stdComplexBasis (m + 1))) • E_b k
  suffices hη0 : η = 0 from sub_eq_zero.mp hη0
  have hη_bideg : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) η = η := by
    dsimp only [η]
    rw [map_sub, hu, pointwiseBidegreeProj_smul_complex, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pointwiseBidegreeProj_smul_complex,
      pointwiseBidegreeProj_altWedge_dzBarForm_26b le_rfl k (stdTopHolForm_bidegree (m + 1))]
  have hη_D0 : ∀ j : Fin (m + 1), altContractDual (dzForm (m + 1) j) η = 0 := fun j ↦ by
    dsimp only [η]
    rw [map_sub, map_smul, map_sum]
    have hsum : ∑ k : Fin (m + 1),
        altContractDual (dzForm (m + 1) j)
          ((altContractDual (dzForm (m + 1) k) u (stdComplexBasis (m + 1))) • E_b k) =
        (2 : ℂ) • ((altContractDual (dzForm (m + 1) j) u (stdComplexBasis (m + 1))) •
          stdTopHolForm (m + 1)) := by
      rw [Finset.sum_eq_single j]
      · rw [map_smul, hD_E j j]; simp only [↓reduceIte]; rw [smul_comm]
      · intro k _ hkj
        rw [map_smul, hD_E j k, ite_eq_right_iff.mpr (fun h ↦ (hkj h.symm).elim),
          zero_smul, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    rw [hsum, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul,
      ← topHolForm_eq_smul_stdTopHolForm (hD_bideg j), sub_self]
  have hη_I_slot0 : ∀ (a : Fin (m + 1) → ℂ) (v : Fin (m + 1) → Fin (m + 1) → ℂ),
      η (Fin.cons (Complex.I • a) v) = Complex.I * η (Fin.cons a v) := by
    intro a v
    have hbas : ∀ j : Fin (m + 1),
        η (Fin.cons (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩) v) =
          Complex.I * η (Fin.cons (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩) v) := fun j ↦ by
      have h0 := congrArg (fun f : (Fin (m + 1) → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ f v) (hη_D0 j)
      rw [altContractDual_dzForm, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, altContract_apply, altContract_apply]
        at h0
      change η (Fin.cons _ v) + Complex.I * η (Fin.cons _ v) = 0 at h0
      linear_combination -Complex.I * h0 +
        η (Fin.cons (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩) v) * Complex.I_mul_I
    have ha_exp : a = ∑ j : Fin (m + 1),
        ((a j).re • stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩ +
         (a j).im • stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩) := by
      ext r; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        stdRealBasis_even, stdRealBasis_odd]
      rw [Finset.sum_eq_single r]
      · simp only [Pi.single_eq_same, mul_one]; exact (Complex.re_add_im (a r)).symm
      · intro j _ hjr; simp [Pi.single_eq_of_ne (Ne.symm hjr)]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    have hIa_exp : Complex.I • a = ∑ j : Fin (m + 1),
        ((-(a j).im) • stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩ +
         (a j).re • stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩) := by
      ext r; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply,
        Complex.real_smul, Complex.ofReal_neg, stdRealBasis_even, stdRealBasis_odd]
      rw [Finset.sum_eq_single r]
      · simp only [Pi.single_eq_same, mul_one]
        conv_lhs => rw [(Complex.re_add_im (a r)).symm]
        linear_combination ((a r).im : ℂ) * Complex.I_mul_I
      · intro j _ hjr; simp [Pi.single_eq_of_ne (Ne.symm hjr)]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    let L0 : (Fin (m + 1) → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun x ↦ η (Fin.cons x v)
        map_add' := fun x y ↦ by
          have hu : Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) (x + y) v =
              Function.update (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) 0 v) 0 (x + y) := by
            funext r; refine Fin.cases rfl (fun _ ↦ rfl) r
          rw [hu, η.map_update_add]
          congr 1 <;> apply congrArg η <;> (funext r; refine Fin.cases rfl (fun _ ↦ rfl) r)
        map_smul' := fun r x ↦ by
          have hu : Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) (r • x) v =
              Function.update (Fin.cons (α := fun _ ↦ Fin (m + 1) → ℂ) 0 v) 0 (r • x) := by
            funext s; refine Fin.cases rfl (fun _ ↦ rfl) s
          rw [hu, η.map_update_smul]
          congr 1; apply congrArg η; funext s; refine Fin.cases rfl (fun _ ↦ rfl) s }
    change L0 (Complex.I • a) = Complex.I * L0 a
    conv_lhs => rw [hIa_exp]
    conv_rhs => rw [ha_exp]
    simp only [map_sum, map_add, map_smul, Complex.real_smul, Complex.ofReal_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (-(a j).im : ℂ) * η (Fin.cons _ v) + ((a j).re : ℂ) * η (Fin.cons _ v) =
      Complex.I * (((a j).re : ℂ) * η (Fin.cons _ v) + ((a j).im : ℂ) * η (Fin.cons _ v))
    rw [hbas j]
    linear_combination -((a j).im : ℂ) *
      η (Fin.cons (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩) v) * Complex.I_mul_I
  have hη_I_slot : ∀ (r : Fin (m + 2)) (v : Fin (m + 2) → Fin (m + 1) → ℂ),
      η (Function.update v r (Complex.I • v r)) = Complex.I * η v := by
    intro r v
    by_cases hr : r = 0
    · subst hr
      have hv0 : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      have hupd : Function.update v 0 (Complex.I • v 0) =
          Fin.cons (Complex.I • v 0) (Fin.tail v) := by
        funext j; refine Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_ne_zero]; rfl) j
      have h1 := hη_I_slot0 (v 0) (Fin.tail v)
      rw [← hupd, ← hv0] at h1; exact h1
    · have hsw1 : η ((Function.update v r (Complex.I • v r)) ∘ Equiv.swap (0 : Fin (m + 2)) r) =
          -(η (Function.update v r (Complex.I • v r))) :=
        η.map_swap (Function.update v r (Complex.I • v r)) (Ne.symm hr)
      have hsw2 : η (v ∘ Equiv.swap (0 : Fin (m + 2)) r) = -(η v) :=
        η.map_swap v (Ne.symm hr)
      have harg : (Function.update v r (Complex.I • v r)) ∘ Equiv.swap (0 : Fin (m + 2)) r =
          Function.update (v ∘ Equiv.swap (0 : Fin (m + 2)) r) 0
            (Complex.I • (v ∘ Equiv.swap (0 : Fin (m + 2)) r) 0) := by
        funext j
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hjr : j = r
          · subst hjr; simp [Function.update_of_ne (Ne.symm hr), hr]
          · simp [Equiv.swap_apply_of_ne_of_ne hj0 hjr, hjr, hj0]
      have h0 : η (Function.update (v ∘ Equiv.swap (0 : Fin (m + 2)) r) 0
            (Complex.I • (v ∘ Equiv.swap (0 : Fin (m + 2)) r) 0)) =
          Complex.I * η (v ∘ Equiv.swap (0 : Fin (m + 2)) r) := by
        let w := v ∘ Equiv.swap (0 : Fin (m + 2)) r
        have hw0 : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
        have hupd : Function.update w 0 (Complex.I • w 0) =
            Fin.cons (Complex.I • w 0) (Fin.tail w) := by
          funext j; refine Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_ne_zero]; rfl) j
        have h1 := hη_I_slot0 (w 0) (Fin.tail w)
        rw [← hupd, ← hw0] at h1; exact h1
      rw [← harg, hsw1, hsw2] at h0
      linear_combination -h0
  ext v
  have hI_all : ∀ (s : Finset (Fin (m + 2))),
      η (fun r ↦ if r ∈ s then Complex.I • v r else v r) = Complex.I ^ s.card * η v := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hupd : (fun r ↦ if r ∈ insert a s then Complex.I • v r else v r) =
          Function.update (fun r ↦ if r ∈ s then Complex.I • v r else v r) a
            (Complex.I • (fun r ↦ if r ∈ s then Complex.I • v r else v r) a) := by
        funext r
        by_cases hra : r = a
        · subst hra; simp [ha]
        · simp [hra]
      rw [hupd, hη_I_slot a, ih, Finset.card_insert_of_notMem ha, pow_succ]; ring
  have h1 : η (fun r ↦ Complex.I • v r) = Complex.I ^ (m + 2) * η v := by
    simpa using hI_all Finset.univ
  have h2 := (pointwiseBidegreeProj_eq_self_iff (by omega : m + 1 ≤ m + 2) η).mp hη_bideg
    Complex.I v
  have he1 : m + 2 - (m + 1) = 1 := by omega
  rw [he1, pow_one, Complex.star_def, Complex.conj_I] at h2
  have hmul0 : (2 * Complex.I ^ (m + 2)) * η v = 0 := by
    have heq : Complex.I ^ (m + 2) * η v = -(Complex.I ^ (m + 2) * η v) := by
      calc Complex.I ^ (m + 2) * η v = η (fun r ↦ Complex.I • v r) := h1.symm
        _ = Complex.I ^ (m + 1) * -Complex.I * η v := h2
        _ = -(Complex.I ^ (m + 2) * η v) := by rw [pow_succ]; ring
    linear_combination heq
  have hne : (2 * Complex.I ^ (m + 2) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ Complex.I_ne_zero)
  exact (mul_eq_zero.mp hmul0).resolve_left hne

/-- Pointwise curvature action `Θ ∧ Λ_std u` on flat `(m + 1, 1)`-forms in terms of the
Hermitian matrix `hermitianMatrixOfTwoForm Θ`. -/
lemma stdKahler_wedge_dualLefschetz_d1_curv {m : ℕ}
    (Θ : (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hΘ_real : ∀ a b, (Θ ![a, b]).im = 0)
    (hΘ_J : ∀ a b, Θ ![Complex.I • a, Complex.I • b] = Θ ![a, b])
    {u : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ}
    (hu : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) u = u) :
    altDomCast (by omega : 2 + m = m + 2)
      (altWedge Θ (altDualLefschetz (stdKahlerAltForm (m + 1)) m u)) =
      (1 / 2 : ℂ) • ∑ k : Fin (m + 1),
        (altContractDual (dzForm (m + 1) k) u (stdComplexBasis (m + 1))) •
        ∑ s : Fin (m + 1), hermitianMatrixOfTwoForm Θ s k •
          altDomCast (by omega : 1 + (m + 1) = m + 2)
            (altWedge (dzBarForm (m + 1) s) (stdTopHolForm (m + 1))) := by
  have haltWedge_sub_right : ∀ {p q : ℕ} (α : (Fin (m + 1) → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
      (β γ : (Fin (m + 1) → ℂ) [⋀^Fin q]→L[ℝ] ℂ),
      altWedge α (β - γ) = altWedge α β - altWedge α γ := fun α β γ ↦ by
    rw [sub_eq_add_neg, altWedge_add_right, show -γ = (-1 : ℂ) • γ by simp,
      altWedge_smul_right, neg_one_smul, ← sub_eq_add_neg]
  let E_b : Fin (m + 1) → (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ := fun k ↦
    altDomCast (by omega : 1 + (m + 1) = m + 2)
      (altWedge (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)))
  -- Step 1: `Λ_std E_k = i • D̄_k Ω_{m+1}`:
  have hLam_E : ∀ k : Fin (m + 1),
      altDualLefschetz (stdKahlerAltForm (m + 1)) m (E_b k) =
        Complex.I • altContractDual (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)) := by
    intro k
    rw [altDualLefschetz_stdKahler_eq_sum_dzBar_dz]
    have hD_E : ∀ j : Fin (m + 1),
        altContractDual (dzForm (m + 1) j) (E_b k) =
          (if j = k then (2 : ℂ) else 0) • stdTopHolForm (m + 1) := by
      intro j
      dsimp only [E_b]
      rw [altContractDual_dzForm, altContract_altWedge_one_left_succ,
        altContract_altWedge_one_left_succ, dzBarForm_stdRealBasis_even,
        dzBarForm_stdRealBasis_odd]
      have hzero := altContractDual_dzForm_stdTopHolForm j
      have hkill : altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩) (stdTopHolForm (m + 1)))) +
          Complex.I • altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm (m + 1) k)
              (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
                (stdTopHolForm (m + 1)))) = 0 := by
        rw [← altDomCast_smul_complex, ← altWedge_smul_right, ← map_add, ← altWedge_add_right,
          ← altContractDual_dzForm, hzero, altWedge_zero_right_form, map_zero]
      have hrearr :
          ((if k = j then (1 : ℂ) else 0) • stdTopHolForm (m + 1) -
            altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzBarForm (m + 1) k)
                (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩)
                  (stdTopHolForm (m + 1))))) +
          Complex.I • ((if k = j then (-Complex.I) else 0) • stdTopHolForm (m + 1) -
            altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzBarForm (m + 1) k)
                (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
                  (stdTopHolForm (m + 1))))) =
          ((if k = j then (1 : ℂ) else 0) + Complex.I * (if k = j then (-Complex.I) else 0)) •
              stdTopHolForm (m + 1) -
            (altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzBarForm (m + 1) k)
                (altContract (stdRealBasis (m + 1) ⟨2 * j.val, by omega⟩)
                  (stdTopHolForm (m + 1)))) +
            Complex.I • altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzBarForm (m + 1) k)
                (altContract (stdRealBasis (m + 1) ⟨2 * j.val + 1, by omega⟩)
                  (stdTopHolForm (m + 1))))) := by
        rw [smul_sub, smul_smul, add_smul]; abel
      rw [hrearr, hkill, sub_zero]
      congr 1
      by_cases hjk : j = k
      · subst hjk; simp [Complex.I_mul_I]; norm_num
      · have hkj : k ≠ j := Ne.symm hjk; simp [hjk, hkj]
    rw [Finset.sum_eq_single k]
    · rw [hD_E k]; simp [smul_smul]
    · intro j _ hjk
      rw [hD_E j, ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), zero_smul, map_zero]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  -- Step 2: `dz_r ∧ D̄_k Ω_{m+1} = 2 δ_{kr} Ω_{m+1}`:
  have hdz_Dbar : ∀ k r : Fin (m + 1),
      altDomCast (by omega : 1 + m = m + 1)
        (altWedge (dzForm (m + 1) r)
          (altContractDual (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)))) =
        (if k = r then (2 : ℂ) else 0) • stdTopHolForm (m + 1) := by
    intro k r
    have hvan : altDomCast (by omega : 1 + (m + 1) = m + 2)
        (altWedge (dzForm (m + 1) r) (stdTopHolForm (m + 1))) = 0 := by
      have hbi := pointwiseBidegreeProj_altWedge_dzForm_26b le_rfl r
        (stdTopHolForm_bidegree (m + 1))
      rw [← hbi]
      exact pointwiseBidegreeProj_eq_zero_of_gt (Or.inl (by omega)) _
    have h0 := congrArg (altContractDual (dzBarForm (m + 1) k)) hvan
    rw [map_zero, altContractDual_dzBarForm, altContract_altWedge_one_left_succ,
      altContract_altWedge_one_left_succ, dzForm_stdRealBasis_even, dzForm_stdRealBasis_odd] at h0
    have hrearr :
        ((if r = k then (1 : ℂ) else 0) • stdTopHolForm (m + 1) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzForm (m + 1) r)
              (altContract (stdRealBasis (m + 1) ⟨2 * k.val, by omega⟩)
                (stdTopHolForm (m + 1))))) -
        Complex.I • ((if r = k then Complex.I else 0) • stdTopHolForm (m + 1) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzForm (m + 1) r)
              (altContract (stdRealBasis (m + 1) ⟨2 * k.val + 1, by omega⟩)
                (stdTopHolForm (m + 1))))) =
        ((if r = k then (1 : ℂ) else 0) - Complex.I * (if r = k then Complex.I else 0)) •
            stdTopHolForm (m + 1) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzForm (m + 1) r)
              (altContractDual (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)))) := by
      rw [altContractDual_dzBarForm, haltWedge_sub_right, altWedge_smul_right, map_sub,
        altDomCast_smul_complex, smul_sub, smul_smul, sub_smul]; abel
    rw [hrearr] at h0
    have heq := (sub_eq_zero.mp h0).symm
    rw [heq]
    congr 1
    by_cases hkr : k = r
    · subst hkr; simp [Complex.I_mul_I]; norm_num
    · have hrk : r ≠ k := Ne.symm hkr; simp [hkr, hrk]
  -- Step 3: `Θ ∧ Λ_std E_k = ∑ s, H_{s k} • E_s`:
  have hΘ_Lam_E : ∀ k : Fin (m + 1),
      altDomCast (by omega : 2 + m = m + 2)
        (altWedge Θ (altDualLefschetz (stdKahlerAltForm (m + 1)) m (E_b k))) =
        ∑ s : Fin (m + 1), hermitianMatrixOfTwoForm Θ s k • E_b s := by
    intro k
    have hwedge_sum_l : ∀ {ι : Type} (s : Finset ι)
        (f : ι → (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
        (γ : (Fin (m + 1) → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
        altWedge (∑ a ∈ s, f a) γ = ∑ a ∈ s, altWedge (f a) γ := by
      intro ι s f γ; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]
    conv_lhs => rw [twoForm_eq_sum_dz_wedge_dzBar Θ hΘ_real hΘ_J]
    rw [altWedge_smul_left, altDomCast_smul_complex, hwedge_sum_l, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hwedge_sum_l, map_sum, Finset.smul_sum, Finset.sum_eq_single k]
    · rw [hLam_E k, altWedge_smul_left, altWedge_smul_right, altDomCast_smul_complex,
        altDomCast_smul_complex, ← altWedge_one_one_assoc, altWedge_one_one_swap, hdz_Dbar k k]
      simp only [↓reduceIte, altWedge_smul_right, altDomCast_smul_complex, smul_neg, smul_smul]
      have hsc : (Complex.I / 2 : ℂ) * (hermitianMatrixOfTwoForm Θ s k * (Complex.I * 2)) =
          -(hermitianMatrixOfTwoForm Θ s k) := by
        linear_combination (hermitianMatrixOfTwoForm Θ s k) * Complex.I_mul_I
      rw [hsc, neg_smul, neg_neg]
    · intro r _ hrk
      rw [hLam_E k, altWedge_smul_left, altWedge_smul_right, altDomCast_smul_complex,
        altDomCast_smul_complex, ← altWedge_one_one_assoc, altWedge_one_one_swap,
        hdz_Dbar k r, ite_eq_right_iff.mpr (fun h ↦ (hrk h.symm).elim), zero_smul,
        altWedge_zero_right_form, map_zero, neg_zero, smul_zero, smul_zero, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  have hwedge_sum_r : ∀ {ι : Type} (s : Finset ι)
      (f : ι → (Fin (m + 1) → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
      altWedge Θ (∑ a ∈ s, f a) = ∑ a ∈ s, altWedge Θ (f a) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]
  conv_lhs => rw [topBidegOneForm_expand hu]
  rw [map_smul, map_sum, altWedge_smul_right, altDomCast_smul_complex, hwedge_sum_r, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, altWedge_smul_right, altDomCast_smul_complex, hΘ_Lam_E k]

/-- **Exact Flat-Space Pointwise Nakano Identity on `(m + 1, 1)`-Forms**:
`⟨Θ ∧ Λ_std u, ū⟩_std = K · Θ(v_u, i v_u)` with `K = (1/2) ⟨Ω_{m+1}, Ω̄_{m+1}⟩_std > 0`! -/
theorem pointwise_nakano_d1_std {m : ℕ}
    (Θ : (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hΘ_real : ∀ a b, (Θ ![a, b]).im = 0)
    (hΘ_J : ∀ a b, Θ ![Complex.I • a, Complex.I • b] = Θ ![a, b])
    {u : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ}
    (hu : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) u = u) :
    let v_u : Fin (m + 1) → ℂ :=
      fun k ↦ altContractDual (dzForm (m + 1) k) u (stdComplexBasis (m + 1))
    altInner (stdKahlerAltForm (m + 1)) (m + 2)
      (altDomCast (by omega : 2 + m = m + 2)
        (altWedge Θ (altDualLefschetz (stdKahlerAltForm (m + 1)) m u)))
      (conjAltForm u) =
      ((1 / 2 : ℂ) * altInner (stdKahlerAltForm (m + 1)) (m + 1)
          (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1)))) *
        Θ ![v_u, Complex.I • v_u] := by
  intro v_u
  have haltWedge_sub_right : ∀ {p q : ℕ} (α : (Fin (m + 1) → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
      (β γ : (Fin (m + 1) → ℂ) [⋀^Fin q]→L[ℝ] ℂ),
      altWedge α (β - γ) = altWedge α β - altWedge α γ := fun α β γ ↦ by
    rw [sub_eq_add_neg, altWedge_add_right, show -γ = (-1 : ℂ) • γ by simp,
      altWedge_smul_right, neg_one_smul, ← sub_eq_add_neg]
  let E_b : Fin (m + 1) → (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ := fun k ↦
    altDomCast (by omega : 1 + (m + 1) = m + 2)
      (altWedge (dzBarForm (m + 1) k) (stdTopHolForm (m + 1)))
  -- Step 4: `⟨E_s, conj E_t⟩_std = 2 δ_{s t} ⟨Ω_{m+1}, conj Ω_{m+1}⟩_std`:
  have hinner_E : ∀ s t : Fin (m + 1),
      altInner (stdKahlerAltForm (m + 1)) (m + 2) (E_b s) (conjAltForm (E_b t)) =
        (if s = t then (2 : ℂ) else 0) *
          altInner (stdKahlerAltForm (m + 1)) (m + 1)
            (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1))) := by
    intro s t
    dsimp only [E_b]
    rw [altInner_stdKahler_wedge_one_left]
    have hconj_dzb : conjAltForm (dzBarForm (m + 1) t) = dzForm (m + 1) t := by
      ext v; simp [conjAltForm, dzBarForm, dzForm]
    have hconj_Et : conjAltForm (altDomCast (by omega : 1 + (m + 1) = m + 2)
          (altWedge (dzBarForm (m + 1) t) (stdTopHolForm (m + 1)))) =
        altDomCast (by omega : 1 + (m + 1) = m + 2)
          (altWedge (dzForm (m + 1) t) (conjAltForm (stdTopHolForm (m + 1)))) := by
      have hcc : ∀ {a b : ℕ} (h : a = b) (γ : (Fin (m + 1) → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
          conjAltForm (altDomCast h γ) = altDomCast h (conjAltForm γ) := fun h γ ↦ by
        subst h; rfl
      rw [hcc, conjAltForm_altWedge, hconj_dzb]
    have hDbar_conj : altContractDual (dzBarForm (m + 1) s)
        (conjAltForm (stdTopHolForm (m + 1))) = 0 := by
      have h0 := congrArg conjAltForm (altContractDual_dzForm_stdTopHolForm s)
      have hcomm : conjAltForm (altContractDual (dzForm (m + 1) s) (stdTopHolForm (m + 1))) =
          altContractDual (dzBarForm (m + 1) s) (conjAltForm (stdTopHolForm (m + 1))) := by
        rw [altContractDual_dzForm, altContractDual_dzBarForm]
        ext v; simp [conjAltForm, altContract_apply, sub_eq_add_neg]
      have hconj0 : conjAltForm (0 : (Fin (m + 1) → ℂ) [⋀^Fin m]→L[ℝ] ℂ) = 0 := by
        ext v; simp [conjAltForm]
      rw [hcomm, hconj0] at h0; exact h0
    have hDbar_Et : altContractDual (dzBarForm (m + 1) s)
          (conjAltForm (altDomCast (by omega : 1 + (m + 1) = m + 2)
            (altWedge (dzBarForm (m + 1) t) (stdTopHolForm (m + 1))))) =
        (if s = t then (2 : ℂ) else 0) • conjAltForm (stdTopHolForm (m + 1)) := by
      rw [hconj_Et, altContractDual_dzBarForm, altContract_altWedge_one_left_succ,
        altContract_altWedge_one_left_succ, dzForm_stdRealBasis_even, dzForm_stdRealBasis_odd]
      have hkill : altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzForm (m + 1) t)
              (altContract (stdRealBasis (m + 1) ⟨2 * s.val, by omega⟩)
                (conjAltForm (stdTopHolForm (m + 1))))) -
          Complex.I • altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzForm (m + 1) t)
              (altContract (stdRealBasis (m + 1) ⟨2 * s.val + 1, by omega⟩)
                (conjAltForm (stdTopHolForm (m + 1))))) = 0 := by
        rw [← altDomCast_smul_complex, ← altWedge_smul_right, ← map_sub, ← haltWedge_sub_right,
          ← altContractDual_dzBarForm, hDbar_conj, altWedge_zero_right_form, map_zero]
      have hrearr :
          ((if t = s then (1 : ℂ) else 0) • conjAltForm (stdTopHolForm (m + 1)) -
            altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzForm (m + 1) t)
                (altContract (stdRealBasis (m + 1) ⟨2 * s.val, by omega⟩)
                  (conjAltForm (stdTopHolForm (m + 1)))))) -
          Complex.I • ((if t = s then Complex.I else 0) • conjAltForm (stdTopHolForm (m + 1)) -
            altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzForm (m + 1) t)
                (altContract (stdRealBasis (m + 1) ⟨2 * s.val + 1, by omega⟩)
                  (conjAltForm (stdTopHolForm (m + 1)))))) =
          ((if t = s then (1 : ℂ) else 0) - Complex.I * (if t = s then Complex.I else 0)) •
              conjAltForm (stdTopHolForm (m + 1)) -
            (altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzForm (m + 1) t)
                (altContract (stdRealBasis (m + 1) ⟨2 * s.val, by omega⟩)
                  (conjAltForm (stdTopHolForm (m + 1))))) -
            Complex.I • altDomCast (by omega : 1 + m = m + 1)
              (altWedge (dzForm (m + 1) t)
                (altContract (stdRealBasis (m + 1) ⟨2 * s.val + 1, by omega⟩)
                  (conjAltForm (stdTopHolForm (m + 1)))))) := by
        rw [smul_sub, smul_smul, sub_smul]; abel
      rw [hrearr, hkill, sub_zero]
      congr 1
      by_cases hst : s = t
      · subst hst; simp [Complex.I_mul_I]; norm_num
      · have hts : t ≠ s := Ne.symm hst; simp [hst, hts]
    rw [hDbar_Et, altInner_stdKahler, altInner_stdKahler]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ by ring
  -- Step 5: Expand `u = (1/2) ∑ k, v_u k • E_k` and evaluate `Θ ![v_u, I • v_u]`!
  have hinner_sum_l : ∀ {ι : Type} (s : Finset ι)
      (f : ι → (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ)
      (γ : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm (m + 1)) (m + 2) (∑ a ∈ s, f a) γ =
        ∑ a ∈ s, altInner (stdKahlerAltForm (m + 1)) (m + 2) (f a) γ := by
    intro ι s f γ; classical
    induction s using Finset.induction_on with
    | empty => simp [altInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [altInner_stdKahler, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun I _ ↦ by
        simp only [ContinuousAlternatingMap.add_apply]; ring
  have hinner_sum_r : ∀ {ι : Type} (s : Finset ι)
      (γ : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ)
      (f : ι → (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm (m + 1)) (m + 2) γ (∑ a ∈ s, f a) =
        ∑ a ∈ s, altInner (stdKahlerAltForm (m + 1)) (m + 2) γ (f a) := by
    intro ι s γ f; classical
    induction s using Finset.induction_on with
    | empty => simp [altInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [altInner_stdKahler, ContinuousAlternatingMap.add_apply, ← mul_add,
        ← Finset.sum_add_distrib]
  have hinner_smul_l : ∀ (c : ℂ) (α β : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm (m + 1)) (m + 2) (c • α) β =
        c * altInner (stdKahlerAltForm (m + 1)) (m + 2) α β := fun c α β ↦ by
    simp only [altInner_stdKahler, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm]
  have hinner_smul_r : ∀ (c : ℂ) (α β : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm (m + 1)) (m + 2) α (c • β) =
        c * altInner (stdKahlerAltForm (m + 1)) (m + 2) α β := fun c α β ↦ by
    simp only [altInner_stdKahler, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ by ring
  have hΘ_u : altDomCast (by omega : 2 + m = m + 2)
      (altWedge Θ (altDualLefschetz (stdKahlerAltForm (m + 1)) m u)) =
      (1 / 2 : ℂ) • ∑ k : Fin (m + 1), v_u k •
        ∑ s : Fin (m + 1), hermitianMatrixOfTwoForm Θ s k • E_b s :=
    stdKahler_wedge_dualLefschetz_d1_curv Θ hΘ_real hΘ_J hu
  have hconj_u : conjAltForm u =
      (1 / 2 : ℂ) • ∑ t : Fin (m + 1), star (v_u t) • conjAltForm (E_b t) := by
    conv_lhs => rw [topBidegOneForm_expand hu]
    rw [conjAltForm_smul_complex]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [h12]; congr 1
    ext v; simp [conjAltForm, v_u, E_b]
  have hΘ_eval : Θ ![v_u, Complex.I • v_u] =
      ∑ s : Fin (m + 1), ∑ k : Fin (m + 1),
        hermitianMatrixOfTwoForm Θ s k * v_u k * star (v_u s) := by
    conv_lhs => rw [twoForm_eq_sum_dz_wedge_dzBar Θ hΘ_real hΘ_J]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hw := altWedge_one_left (dzForm (m + 1) k) (dzBarForm (m + 1) s) ![v_u, Complex.I • v_u]
    have hr1 : Fin.removeNth (1 : Fin 2) ![v_u, Complex.I • v_u] = ![v_u] := by
      funext r; fin_cases r; rfl
    have hval : altWedge (dzForm (m + 1) k) (dzBarForm (m + 1) s) ![v_u, Complex.I • v_u] =
        (-2 * Complex.I) * (v_u k * star (v_u s)) := by
      have h1 : altWedge (dzForm (m + 1) k) (dzBarForm (m + 1) s) ![v_u, Complex.I • v_u] =
          v_u k * star (Complex.I * v_u s) - (Complex.I * v_u k) * star (v_u s) := by
        simpa [altDomCast_apply, Fin.sum_univ_two, Fin.succAbove_zero, hr1,
          dzForm_apply, dzBarForm_apply, sub_eq_add_neg] using hw
      rw [h1, star_mul', Complex.star_def, Complex.conj_I]; ring
    rw [hval]
    linear_combination -(hermitianMatrixOfTwoForm Θ s k * v_u k * star (v_u s)) * Complex.I_mul_I
  rw [hΘ_u, hconj_u, hinner_smul_l, hinner_smul_r, hinner_sum_l, hΘ_eval]
  simp_rw [hinner_smul_l, hinner_sum_l, hinner_smul_l, hinner_sum_r, hinner_smul_r, hinner_E]
  have hcollapse :
      ∑ k : Fin (m + 1), v_u k * ∑ s : Fin (m + 1), hermitianMatrixOfTwoForm Θ s k *
        ∑ t : Fin (m + 1), star (v_u t) * ((if s = t then (2 : ℂ) else 0) *
          altInner (stdKahlerAltForm (m + 1)) (m + 1)
            (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1)))) =
      (2 : ℂ) * altInner (stdKahlerAltForm (m + 1)) (m + 1)
          (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1))) *
        ∑ s : Fin (m + 1), ∑ k : Fin (m + 1),
          hermitianMatrixOfTwoForm Θ s k * v_u k * star (v_u s) := by
    have hinner_t : ∀ s : Fin (m + 1),
        ∑ t : Fin (m + 1), star (v_u t) * ((if s = t then (2 : ℂ) else 0) *
          altInner (stdKahlerAltForm (m + 1)) (m + 1)
            (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1)))) =
        (2 : ℂ) * altInner (stdKahlerAltForm (m + 1)) (m + 1)
            (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1))) * star (v_u s) := by
      intro s
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro t _ hts; simp [Ne.symm hts]
      · intro hnot; exact (hnot (Finset.mem_univ s)).elim
    simp_rw [hinner_t, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcollapse]; ring

/-- **Pointwise Nakano Curvature Lower Bound on `(m + 1, 1)`-Forms for ANY Kähler Metric `ω₀`**! -/
theorem pointwise_nakano_d1_le {m : ℕ}
    (ω₀ Θ : (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hω_real : ∀ a b, (ω₀ ![a, b]).im = 0)
    (hω_J : ∀ a b, ω₀ ![Complex.I • a, Complex.I • b] = ω₀ ![a, b])
    (hω_pos : ∀ a ≠ 0, 0 < (ω₀ ![a, Complex.I • a]).re)
    (hΘ_real : ∀ a b, (Θ ![a, b]).im = 0)
    (hΘ_J : ∀ a b, Θ ![Complex.I • a, Complex.I • b] = Θ ![a, b])
    {c : ℝ} (hcurv : ∀ v : Fin (m + 1) → ℂ,
      c * (ω₀ ![v, Complex.I • v]).re ≤ (Θ ![v, Complex.I • v]).re)
    {u : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ}
    (hu : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) u = u) :
    c * (altInner ω₀ (m + 2) u (conjAltForm u)).re ≤
      (altInner ω₀ (m + 2)
        (altDomCast (by omega : 2 + m = m + 2) (altWedge Θ (altDualLefschetz ω₀ m u)))
        (conjAltForm u)).re := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hω_real hω_J hω_pos
  let TR : (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) :=
    (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hTR_I : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := by
    have hinv : TR.toLinearMap * (T.symm.toLinearMap.restrictScalars ℝ) = 1 :=
      LinearMap.ext fun v ↦ T.apply_symm_apply v
    have hmul := congrArg LinearMap.det hinv
    rw [map_mul, map_one] at hmul
    exact left_ne_zero_of_mul_eq_one hmul
  have hdetG0 : (gramMatrix ω₀).det ≠ 0 :=
    (det_gramMatrix_pos ω₀ hω_real hω_J hω_pos).ne'
  have hinner_pb : ∀ (α β : (Fin (m + 1) → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ),
      altInner ω₀ (m + 2) α β =
        altInner (stdKahlerAltForm (m + 1)) (m + 2)
          (α.compContinuousLinearMap TR) (β.compContinuousLinearMap TR) := fun α β ↦ by
    have hk : m + 2 ≤ 2 * (m + 1) := by omega
    have hstd_real : ∀ a b, (stdKahlerAltForm (m + 1) ![a, b]).im = 0 := fun a b ↦ by
      rw [stdKahlerAltForm_apply]; simp
    have hstd_J : ∀ a b, stdKahlerAltForm (m + 1) ![Complex.I • a, Complex.I • b] =
        stdKahlerAltForm (m + 1) ![a, b] := fun a b ↦ by
      rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
        stdHermitianInner_smul_right]; simp
    have hstd_pos : ∀ a ≠ 0, 0 < (stdKahlerAltForm (m + 1) ![a, Complex.I • a]).re := fun a ha ↦ by
      rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
      simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
        one_mul, zero_add, Complex.re_sum, Complex.ofReal_re]
      have hex : ∃ j : Fin (m + 1), a j ≠ 0 := by
        by_contra hall; push Not at hall; exact ha (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (a j)) (Finset.mem_univ j₀))
    have h1 := altWedge_hodgeStar hk ω₀ hω_real hω_J hω_pos α β
    have h2 := altWedge_hodgeStar hk (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos
      (α.compContinuousLinearMap TR) (β.compContinuousLinearMap TR)
    have hvol_pb : (volForm ω₀).compContinuousLinearMap TR =
        volForm (stdKahlerAltForm (m + 1)) := by
      have hpow : ∀ k : ℕ, (altTwoFormPower ω₀ k).compContinuousLinearMap TR =
          altTwoFormPower (stdKahlerAltForm (m + 1)) k := fun k ↦ by
        induction k with
        | zero => ext _; rfl
        | succ k ih =>
          change (altDomCast _ (altWedge (altTwoFormPower ω₀ k) ω₀)).compContinuousLinearMap TR = _
          rw [altDomCast_compCLM, altWedge_compContinuousLinearMap, ih, hT]; rfl
      change (((m + 1).factorial : ℂ)⁻¹ • altTwoFormPower ω₀ (m + 1)).compContinuousLinearMap TR = _
      have hsm : ∀ (c : ℂ) (γ : (Fin (m + 1) → ℂ) [⋀^Fin (2 * (m + 1))]→L[ℝ] ℂ),
          (c • γ).compContinuousLinearMap TR = c • (γ.compContinuousLinearMap TR) :=
        fun _ _ ↦ by ext _; rfl
      rw [hsm, hpow (m + 1)]; rfl
    have hpb := congrArg (fun γ : (Fin (m + 1) → ℂ) [⋀^Fin (2 * (m + 1))]→L[ℝ] ℂ ↦
      γ.compContinuousLinearMap TR (stdRealBasis (m + 1))) h1
    have hsm : ∀ (c : ℂ) (γ : (Fin (m + 1) → ℂ) [⋀^Fin (2 * (m + 1))]→L[ℝ] ℂ),
        (c • γ).compContinuousLinearMap TR (stdRealBasis (m + 1)) =
          c * (γ.compContinuousLinearMap TR (stdRealBasis (m + 1))) := fun _ _ ↦ rfl
    rw [altDomCast_compCLM, altWedge_compContinuousLinearMap,
      ← altHodgeStar_compCLM hk ω₀ hdetG0 TR hTR_I hTR_det β, hT, h2, hsm, hvol_pb] at hpb
    simpa [volForm_stdKahler_basis] using hpb.symm
  let u' := u.compContinuousLinearMap TR
  let Θ' := Θ.compContinuousLinearMap TR
  have hu' : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) u' = u' := by
    dsimp only [u']; rw [← pointwiseBidegreeProj_compCLM u TR hTR_I, hu]
  have hΘ'_real : ∀ a b, (Θ' ![a, b]).im = 0 := fun a b ↦ by
    have hc : TR ∘ ![a, b] = ![TR a, TR b] := by funext r; fin_cases r <;> rfl
    dsimp only [Θ']; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc]
    exact hΘ_real (TR a) (TR b)
  have hΘ'_J : ∀ a b, Θ' ![Complex.I • a, Complex.I • b] = Θ' ![a, b] := fun a b ↦ by
    have hc1 : TR ∘ ![Complex.I • a, Complex.I • b] = ![Complex.I • TR a, Complex.I • TR b] := by
      funext r; fin_cases r <;> simp [hTR_I]
    have hc2 : TR ∘ ![a, b] = ![TR a, TR b] := by funext r; fin_cases r <;> rfl
    dsimp only [Θ']
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hc1, hc2, hΘ_J]
  have hconj_pb : (conjAltForm u).compContinuousLinearMap TR = conjAltForm u' := by ext v; rfl
  have hcurv_pb : altInner ω₀ (m + 2)
      (altDomCast (by omega : 2 + m = m + 2) (altWedge Θ (altDualLefschetz ω₀ m u)))
      (conjAltForm u) =
      altInner (stdKahlerAltForm (m + 1)) (m + 2)
        (altDomCast (by omega : 2 + m = m + 2)
          (altWedge Θ' (altDualLefschetz (stdKahlerAltForm (m + 1)) m u')))
        (conjAltForm u') := by
    rw [hinner_pb, hconj_pb, altDomCast_compCLM, altWedge_compContinuousLinearMap,
      ← altDualLefschetz_compCLM ω₀ hdetG0 TR hTR_I hTR_det u, hT]
  have hstd_real : ∀ a b, (stdKahlerAltForm (m + 1) ![a, b]).im = 0 := fun a b ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ a b, stdKahlerAltForm (m + 1) ![Complex.I • a, Complex.I • b] =
      stdKahlerAltForm (m + 1) ![a, b] := fun a b ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]; simp
  have hstd_pos : ∀ a ≠ 0, 0 < (stdKahlerAltForm (m + 1) ![a, Complex.I • a]).re := fun a ha ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin (m + 1), a j ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (a j)) (Finset.mem_univ j₀))
  -- Also apply `stdKahler_wedge_dualLefschetz_d1_curv` to `stdKahlerAltForm`: `ω_std ∧ Λ u' = u'`!
  have hω_Lam_u' : altDomCast (by omega : 2 + m = m + 2)
      (altWedge (stdKahlerAltForm (m + 1)) (altDualLefschetz (stdKahlerAltForm (m + 1)) m u')) =
      u' := by
    rw [stdKahler_wedge_dualLefschetz_d1_curv (stdKahlerAltForm (m + 1)) hstd_real hstd_J hu']
    conv_rhs => rw [topBidegOneForm_expand hu']
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · rw [hermitianMatrixOfTwoForm_stdKahler k k]; simp
    · intro s _ hsk
      rw [hermitianMatrixOfTwoForm_stdKahler s k, ite_eq_right_iff.mpr (fun h ↦ (hsk h).elim),
        zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  have hK_props := altInner_self_nonneg_and_pos (stdKahlerAltForm (m + 1)) hstd_real hstd_J hstd_pos
    (stdTopHolForm (m + 1))
  let K : ℂ := (1 / 2 : ℂ) * altInner (stdKahlerAltForm (m + 1)) (m + 1)
    (stdTopHolForm (m + 1)) (conjAltForm (stdTopHolForm (m + 1)))
  have hK_im : K.im = 0 := by dsimp only [K]; simp [Complex.mul_im, hK_props.1]
  have hK_pos : 0 < K.re := by
    have hpos := hK_props.2.2 (stdTopHolForm_ne_zero (m + 1))
    dsimp only [K]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im, zero_div, zero_mul, sub_zero]
    linarith
  let v_u : Fin (m + 1) → ℂ :=
    fun k ↦ altContractDual (dzForm (m + 1) k) u' (stdComplexBasis (m + 1))
  have hEq1 : altInner (stdKahlerAltForm (m + 1)) (m + 2)
      (altDomCast (by omega : 2 + m = m + 2)
        (altWedge Θ' (altDualLefschetz (stdKahlerAltForm (m + 1)) m u')))
      (conjAltForm u') = K * Θ' ![v_u, Complex.I • v_u] :=
    pointwise_nakano_d1_std Θ' hΘ'_real hΘ'_J hu'
  have hEq2 : altInner (stdKahlerAltForm (m + 1)) (m + 2) u' (conjAltForm u') =
      K * (stdKahlerAltForm (m + 1)) ![v_u, Complex.I • v_u] := by
    have h := pointwise_nakano_d1_std (stdKahlerAltForm (m + 1)) hstd_real hstd_J hu'
    rwa [hω_Lam_u'] at h
  have hre1 : (K * Θ' ![v_u, Complex.I • v_u]).re = K.re * (Θ' ![v_u, Complex.I • v_u]).re := by
    rw [Complex.mul_re, hK_im, zero_mul, sub_zero]
  have hre2 : (K * (stdKahlerAltForm (m + 1)) ![v_u, Complex.I • v_u]).re =
      K.re * ((stdKahlerAltForm (m + 1)) ![v_u, Complex.I • v_u]).re := by
    rw [Complex.mul_re, hK_im, zero_mul, sub_zero]
  rw [hcurv_pb, hEq1, hinner_pb u (conjAltForm u), hconj_pb, hEq2, hre1, hre2,
    ← mul_assoc, mul_comm c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
  have hcurv' := hcurv (TR v_u)
  have hc1 : TR ∘ ![v_u, Complex.I • v_u] = ![TR v_u, Complex.I • TR v_u] := by
    funext r; fin_cases r <;> simp [hTR_I]
  have hω_eval : (stdKahlerAltForm (m + 1)) ![v_u, Complex.I • v_u] =
      ω₀ ![TR v_u, Complex.I • TR v_u] := by
    rw [← hT, ContinuousAlternatingMap.compContinuousLinearMap_apply, hc1]
  have hΘ_eval : Θ' ![v_u, Complex.I • v_u] = Θ ![TR v_u, Complex.I • TR v_u] := by
    dsimp only [Θ']; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc1]
  rw [hω_eval, hΘ_eval]
  exact hcurv'

/-- **GLOBAL BOCHNER–KODAIRA–NAKANO INEQUALITY ON `(d, 1)`-FORMS (`1 ≤ d`)**:
whenever a Hermitian holomorphic line bundle `E` over a compact Hausdorff Kähler `d`-manifold
`(M, g)` has curvature `Θ(E) ≥ c • ω_g`, every `E`-valued `(d, 1)`-form `u` satisfies
`2 c ‖u‖²_{L²(E)} ≤ ‖∂̄_E u‖²_{L²(E)} + ‖∂̄*_E u‖²_{L²(E)}`! -/
theorem bochner_kodaira_nakano_ineq [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ}
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    {u : LineBundleCInfForm E (d + 1)}
    (hu : u ∈ LineBundleBidegreeForms E (d + 1) d) :
    2 * c * (lbL2Inner g E (d + 1) u u).re ≤
      (lbL2Inner g E (d + 2) (lbDbar E (d + 1) u) (lbDbar E (d + 1) u)).re +
      (lbL2Inner g E d (lbDbarStar g E d u) (lbDbarStar g E d u)).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hLap_dbar : lbL2Inner g E (m + 2) (lbLaplacianDbar g E (m + 2) u) u =
      lbL2Inner g E (m + 3) (lbDbar E (m + 2) u) (lbDbar E (m + 2) u) +
      lbL2Inner g E (m + 1) (lbDbarStar g E (m + 1) u) (lbDbarStar g E (m + 1) u) := by
    have h1 : lbL2Inner g E (m + 2) (lbDbarStar g E (m + 2) (lbDbar E (m + 2) u)) u =
        lbL2Inner g E (m + 3) (lbDbar E (m + 2) u) (lbDbar E (m + 2) u) := by
      rw [← lbL2Inner_conj_symm, ← lbL2Inner_dbar_left, lbL2Inner_conj_symm]
    have h2 : lbL2Inner g E (m + 2) (lbDbar E (m + 1) (lbDbarStar g E (m + 1) u)) u =
        lbL2Inner g E (m + 1) (lbDbarStar g E (m + 1) u) (lbDbarStar g E (m + 1) u) :=
      lbL2Inner_dbar_left g E _ _
    dsimp only [lbLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [lbL2Inner_add_left, h1, h2, add_comm]
  have hLap_del : lbL2Inner g E (m + 2) (lbLaplacianDel g E (m + 2) u) u =
      lbL2Inner g E (m + 3) (lbDel E (m + 2) u) (lbDel E (m + 2) u) +
      lbL2Inner g E (m + 1) (lbDelStar g E (m + 1) u) (lbDelStar g E (m + 1) u) := by
    have h1 : lbL2Inner g E (m + 2) (lbDelStar g E (m + 2) (lbDel E (m + 2) u)) u =
        lbL2Inner g E (m + 3) (lbDel E (m + 2) u) (lbDel E (m + 2) u) := by
      rw [← lbL2Inner_conj_symm, ← lbL2Inner_del_left, lbL2Inner_conj_symm]
    have h2 : lbL2Inner g E (m + 2) (lbDel E (m + 1) (lbDelStar g E (m + 1) u)) u =
        lbL2Inner g E (m + 1) (lbDelStar g E (m + 1) u) (lbDelStar g E (m + 1) u) :=
      lbL2Inner_del_left g E _ _
    dsimp only [lbLaplacianDel, LinearMap.add_apply, LinearMap.comp_apply]
    rw [lbL2Inner_add_left, h1, h2, add_comm]
  have hdel_nn : 0 ≤ (lbL2Inner g E (m + 2) (lbLaplacianDel g E (m + 2) u) u).re := by
    rw [hLap_del, Complex.add_re]
    exact add_nonneg (lbL2Inner_self_nonneg g E _) (lbL2Inner_self_nonneg g E _)
  have hbkn := lbLaplacianDbar_sub_del_d1 (by omega : 1 ≤ m + 1) g E hu
  have hbkn_in := congrArg (fun γ ↦ lbL2Inner g E (m + 2) γ u) hbkn
  rw [show lbLaplacianDbar g E (m + 2) u - lbLaplacianDel g E (m + 2) u =
        lbLaplacianDbar g E (m + 2) u + (-1 : ℂ) • lbLaplacianDel g E (m + 2) u by
        rw [neg_one_smul, sub_eq_add_neg],
    lbL2Inner_add_left, lbL2Inner_smul_left, lbL2Inner_smul_left] at hbkn_in
  have hre_bkn :
      (lbL2Inner g E (m + 2) (lbLaplacianDbar g E (m + 2) u) u).re -
        (lbL2Inner g E (m + 2) (lbLaplacianDel g E (m + 2) u) u).re =
      2 * (lbL2Inner g E (m + 2)
        (LineBundleCInfForm.castDeg (by omega : 2 + m = m + 2)
          (lbWedgeLeft E 2 m E.curvatureForm
            (lbDualLefschetz g E m (LineBundleCInfForm.castDeg rfl u)))) u).re := by
    have hre := congrArg Complex.re hbkn_in
    simpa [Complex.add_re, Complex.mul_re, sub_eq_add_neg] using hre
  -- Global integral inequality via `pointwise_nakano_d1_le` and `manifoldIntegral_re_nonneg`:
  have hhk : m + 2 ≤ 2 * (m + 1) := by omega
  let curvForm : LineBundleCInfForm E (m + 2) :=
    LineBundleCInfForm.castDeg (by omega : 2 + m = m + 2)
      (lbWedgeLeft E 2 m E.curvatureForm (lbDualLefschetz g E m u))
  have hcurv_int :
      c * (lbL2Inner g E (m + 2) u u).re ≤ (lbL2Inner g E (m + 2) curvForm u).re := by
    rw [lbL2Inner_of_le g E hhk, lbL2Inner_of_le g E hhk]
    have hdiff_nn : 0 ≤ (manifoldIntegral (m + 1) M
        (lbInnerTopForm g E hhk curvForm u - (c : ℂ) • lbInnerTopForm g E hhk u u)).re := by
      refine manifoldIntegral_re_nonneg_of_nonneg _ fun e he w hw ↦ ?_
      obtain ⟨i, hi⟩ := E.covers (e.symm w)
      have hu_pt : pointwiseBidegreeProj (m + 1) (m + 2) (m + 1) (u.inChart i e he w) =
          u.inChart i e he w :=
        congrArg (fun γ ↦ γ.inChart i e he w) (mem_lbBidegreeForms_iff.mp hu)
      have hΘ_real : ∀ a b, (E.curvatureForm.inChart e he w ![a, b]).im = 0 := fun a b ↦ by
        have h := congrArg (fun γ ↦ γ.inChart e he w ![a, b]) E.curvatureForm_real
        rw [cinfConjForm_inChart, conjAltForm_apply] at h
        have him := congrArg Complex.im h
        simp at him; linarith
      have hΘ_J : ∀ a b, E.curvatureForm.inChart e he w ![Complex.I • a, Complex.I • b] =
          E.curvatureForm.inChart e he w ![a, b] := fun a b ↦ by
        have h := (mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)).mp
          E.curvatureForm_mem_bidegree_one_one e he w Complex.I ![a, b]
        have hvec : (fun j : Fin 2 ↦ Complex.I • ![a, b] j) =
            ![Complex.I • a, Complex.I • b] := by
          funext j; fin_cases j <;> rfl
        rw [hvec] at h
        simpa [Complex.star_def, Complex.conj_I, Complex.I_mul_I] using h
      have hpt := pointwise_nakano_d1_le (g.kahlerForm.inChart e he w)
        (E.curvatureForm.inChart e he w) (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
        hΘ_real hΘ_J (hcurv e he w hw) hu_pt
      have hcurv_ch : curvForm.inChart i e he w =
          altDomCast (by omega : 2 + m = m + 2)
            (altWedge (E.curvatureForm.inChart e he w)
              (altDualLefschetz (g.kahlerForm.inChart e he w) m (u.inChart i e he w))) := by
        dsimp only [curvForm]
        rw [LineBundleCInfForm.inChart_castDeg, lbWedgeLeft_inChart,
          lbDualLefschetz_inChart_of_mem g E u i he hw hi]
      have hvol_eq : volForm (g.kahlerForm.inChart e he w) (stdRealBasis (m + 1)) =
          (volVal (g.kahlerForm.inChart e he w) : ℂ) :=
        Complex.ext rfl (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
          (g.pos e he hw)).1
      have hvol_pos := (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
        (g.pos e he hw)).2
      change 0 ≤ ((lbInnerTopForm g E hhk curvForm u).inChart e he w (stdRealBasis (m + 1)) -
        (c : ℂ) * (lbInnerTopForm g E hhk u u).inChart e he w (stdRealBasis (m + 1))).re
      rw [lbInnerTopForm_inChart_of_mem g E hhk curvForm u i he hw hi,
        lbInnerTopForm_inChart_of_mem g E hhk u u i he hw hi,
        altWedge_hodgeStar hhk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        altWedge_hodgeStar hhk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw), hcurv_ch]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol_eq, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
      have hfac : Real.exp (-E.weight i (e.symm w)) *
            ((altInner (g.kahlerForm.inChart e he w) (m + 2)
              (altDomCast (by omega : 2 + m = m + 2)
                (altWedge (E.curvatureForm.inChart e he w)
                  (altDualLefschetz (g.kahlerForm.inChart e he w) m (u.inChart i e he w))))
              (conjAltForm (u.inChart i e he w))).re *
              volVal (g.kahlerForm.inChart e he w)) -
          c * (Real.exp (-E.weight i (e.symm w)) *
            ((altInner (g.kahlerForm.inChart e he w) (m + 2)
              (u.inChart i e he w) (conjAltForm (u.inChart i e he w))).re *
              volVal (g.kahlerForm.inChart e he w))) =
          Real.exp (-E.weight i (e.symm w)) * volVal (g.kahlerForm.inChart e he w) *
            ((altInner (g.kahlerForm.inChart e he w) (m + 2)
              (altDomCast (by omega : 2 + m = m + 2)
                (altWedge (E.curvatureForm.inChart e he w)
                  (altDualLefschetz (g.kahlerForm.inChart e he w) m (u.inChart i e he w))))
              (conjAltForm (u.inChart i e he w))).re -
            c * (altInner (g.kahlerForm.inChart e he w) (m + 2)
              (u.inChart i e he w) (conjAltForm (u.inChart i e he w))).re) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hvol_pos.le) (sub_nonneg.mpr hpt)
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff_nn
    linarith
  rw [LineBundleCInfForm.castDeg_rfl] at hre_bkn
  rw [hLap_dbar, Complex.add_re] at hre_bkn
  linarith

end TwistedDolbeaultOperators

end HodgeConjecture.Cohomology
