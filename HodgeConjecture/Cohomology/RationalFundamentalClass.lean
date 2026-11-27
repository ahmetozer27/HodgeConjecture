/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.RelativeAndCompactCohomology
public import HodgeConjecture.Cohomology.DeRhamCupProduct
public import HodgeConjecture.Cohomology.ProjectiveGoodCover
public import HodgeConjecture.Cohomology.FiniteCohomologyAndPoincare
public import HodgeConjecture.Cohomology.CompactEllipticHodge

/-!
# Faz 23 (Modül 23C): Rasyonel Temel Sınıf `[X(ℂ)]`, Rasyonel `traceTop` & Rasyonel Poincaré İkiliği

Bu modül, **Faz 23 (Alt-Faz 4C)** aşamasını tamamlar ve sıfır-tuzak yol haritasında Madde 4 için
aşağıdaki evrensel sonuçları **HER** pürüzsüz projektif $X / \mathrm{Spec}\,\mathbb{C}$ varyetesi
üzerinde sıfır `sorry` ve sıfır özel `axiom` ile kanıtlar:

1. **Dışbükey Grafik Açıklarında Kompakt Destekli Kohomoloji**:
   - `puncturedRn (m + 2)` ve radyal deformasyon geriçekimi + bağıl eksizyon (`excisionEquiv`) ile
     her dışbükey grafik açığı $W \subseteq M$ üzerinde $H^k_c(W, \mathbb{Q}) = 0$ ($k \ne 2d$) ve
     $\dim_{\mathbb{C}} H^{2d}_{c, \mathrm{sm}}(W, \mathbb{C}) = 1$.
2. **Tek Afin $2d$-Simpleks $\sigma_0$ ile Yerel Rasyonellik**:
   - Her boş-olmayan dışbükey grafik açığı $W$ içinde tek bir pozitif yönlü afin $2d$-simpleks
     $\sigma_0 \subset W$ ve iç kısmında destekli $\int_W \omega = 1$ tümsek formu $\omega$ ile her
     $\alpha \in H^{2d}_c(W, \mathbb{Q})$ için `1 ⊗ α = (q : ℂ) • [ω]` ($q \in \mathbb{Q}$).
3. **İyi Örtü Kompakt Mayer–Vietoris Tümevarımı & Evrensel Üst-Derece Sıfırlanması**:
   - Her pürüzsüz projektif $X / \mathrm{Spec}\,\mathbb{C}$ için dışbükey-grafik iyi örtüsü
     (`exists_chartConvexGoodCover_smoothProjective`), tüm $k > 2d$ için
     `Subsingleton (H^k_{sing}(X(ℂ), ℚ))` ve top derece surjektivitesi.
4. **Kanonik Rasyonel `traceTop`, Temel Sınıf `[X(ℂ)]` & Kalibrasyonlar**:
   - `smoothProjective_canonicalTraceTop : H^{2d}_{sing}(X(ℂ), ℚ) →ₗ[ℚ] ℚ` (`≠ 0`),
     `smoothProjective_canonicalTraceTop_cast`, `smoothProjective_singularHomology_finite`,
     `smoothProjective_fundamentalClass`, $\mathrm{Spec}\,\mathbb{C}$ ve $\mathbb{P}^N_{\mathbb{C}}$
     kalibrasyonları.
5. **Tam Rasyonel Poincaré İkiliği & Evrensel Betti Simetrisi**:
   - `cinfDeRhamPoincarePairing_nondegenerate`, `smoothProjective_rationalPoincarePairing`,
     `smoothProjective_rationalPoincareDuality` (`H^k_{sing} ≃ₗ[ℚ] H_{2d - k}`) ve
     `smoothProjective_betti_symmetry`.
6. **`SmoothProjectiveHodgePackage` Nokta-Notasyonu Sarmalayıcıları**.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry AlgebraicTopology
open Manifold TopologicalSpace Set Opposite MeasureTheory Convexity
open scoped Simplicial ContDiff Manifold Topology

universe u

-- === BÖLÜM 1: Delinmiş Öklid Uzayları & Dışbükey Grafik Açıklarında Kompakt Kohomoloji ===

section PuncturedAndChartConvex

/-- Smooth singular cohomology profile of `puncturedRn 1 = ℝ¹ \ {0}`:
two connected components (`H⁰ ≃ ℂ × ℂ`) and vanishing in all positive degrees. -/
private lemma puncturedRn_one_smooth_props :
    (∃ e : RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) 0 ≃ₗ[ℂ] ℂ × ℂ,
      ∀ c, e (constZeroSmoothCohom (Fin 1 → ℝ) (puncturedRn.{u} 1) c) = (c, c)) ∧
    (∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) (k + 1))) := by
  let Um_amb : Opens (ULift.{u} (Fin 1 → ℝ)) :=
    ⟨{x | x.down 0 < 0}, isOpen_Iio.preimage ((continuous_apply 0).comp continuous_uliftDown)⟩
  let Up_amb : Opens (ULift.{u} (Fin 1 → ℝ)) :=
    ⟨{x | 0 < x.down 0}, isOpen_Ioi.preimage ((continuous_apply 0).comp continuous_uliftDown)⟩
  have hlem : Um_amb ≤ puncturedRn.{u} 1 := fun x hx h0 ↦ by
    have : x.down 0 = 0 := congrFun h0 0; linarith [show x.down 0 < 0 from hx]
  have hlep : Up_amb ≤ puncturedRn.{u} 1 := fun x hx h0 ↦ by
    have : x.down 0 = 0 := congrFun h0 0; linarith [show 0 < x.down 0 from hx]
  let Um : Opens (puncturedRn.{u} 1) :=
    ⟨Subtype.val ⁻¹' (Um_amb : Set _), Um_amb.isOpen.preimage continuous_subtypeVal⟩
  let Up : Opens (puncturedRn.{u} 1) :=
    ⟨Subtype.val ⁻¹' (Up_amb : Set _), Up_amb.isOpen.preimage continuous_subtypeVal⟩
  have hcov : Um ⊔ Up = ⊤ := by
    apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    have h0 : x.down 0 ≠ 0 := fun h ↦ hx (funext fun j ↦ by fin_cases j; exact h)
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have hEmpty : IsEmpty (Um ⊓ Up : Opens (puncturedRn.{u} 1)) :=
    ⟨fun ⟨⟨x, _⟩, h1, h2⟩ ↦ by linarith [show x.down 0 < 0 from h1, show 0 < x.down 0 from h2]⟩
  have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Um_amb : Set _),
      Um_amb.isOpen.preimage continuous_uliftUp⟩ (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    refine ⟨by change (-1 : ℝ) < 0; norm_num, fun x hx t ht ↦ ?_⟩
    change -1 + t * (x 0 - -1) < 0
    have hx0 : x 0 < 0 := hx
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · nlinarith [ht.2]
  have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Up_amb : Set _),
      Up_amb.isOpen.preimage continuous_uliftUp⟩ (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    refine ⟨by change (0 : ℝ) < 1; norm_num, fun x hx t ht ↦ ?_⟩
    change 0 < 1 + t * (x 0 - 1)
    have hx0 : 0 < x 0 := hx
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · nlinarith [ht.2]
  let em_amb := uliftStarShapedHomotopyEquiv.{u} Um_amb (fun _ : Fin 1 ↦ (-1 : ℝ)) hstarm
  let ep_amb := uliftStarShapedHomotopyEquiv.{u} Up_amb (fun _ : Fin 1 ↦ (1 : ℝ)) hstarp
  let dm := opensPullbackDiffeo (E := Fin 1 → ℝ) hlem
  let dp := opensPullbackDiffeo (E := Fin 1 → ℝ) hlep
  have hUm_0 : Function.Bijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) :=
    (constZeroSmoothCohom_bijective_iff dm).mp
      ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
  have hUp_0 : Function.Bijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) :=
    (constZeroSmoothCohom_bijective_iff dp).mp
      ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
  have hUm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) Um (k + 1)) :=
    fun k ↦ by
      have := realSmoothSingularCohomology_punit_succ.{u} k
      have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
      exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
  have hUp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) Up (k + 1)) :=
    fun k ↦ by
      have := realSmoothSingularCohomology_punit_succ.{u} k
      have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
      exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
  constructor
  · have : Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ)
        (Um ⊓ Up : Opens (puncturedRn.{u} 1)) 0) :=
      realSmoothSingular_subsingleton_of_isEmpty (E := Fin 1 → ℝ) 0
    have hsurj : Function.Surjective (mvSmoothI (Fin 1 → ℝ) Um Up 0) := fun y ↦
      (mvSmooth_exact_ip hcov 0 y).mp (Subsingleton.elim _ _)
    let eI : RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) 0 ≃ₗ[ℂ]
        RealSmoothSingularCohomology (Fin 1 → ℝ) Um 0 ×
        RealSmoothSingularCohomology (Fin 1 → ℝ) Up 0 :=
      LinearEquiv.ofBijective (mvSmoothI (Fin 1 → ℝ) Um Up 0) ⟨mvSmoothI_zero_injective hcov, hsurj⟩
    let em := (LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) hUm_0).symm
    let ep := (LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) hUp_0).symm
    refine ⟨eI.trans (em.prodCongr ep), fun c ↦ ?_⟩
    exact Prod.ext
      ((LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) hUm_0).symm_apply_apply c)
      ((LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) hUp_0).symm_apply_apply c)
  · intro k
    have := hUm_succ k
    have := hUp_succ k
    have : Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ)
        (Um ⊓ Up : Opens (puncturedRn.{u} 1)) k) :=
      realSmoothSingular_subsingleton_of_isEmpty (E := Fin 1 → ℝ) k
    exact subsingleton_of_exact (mvSmooth_exact_δi hcov k)

/-- Smooth singular cohomology profile of `puncturedRn (n + 2) = ℝ^{n+2} \ {0}` (`∀ n : ℕ`):
1D constants in degree `0`, 1D top sphere cohomology in degree `n + 1`, and `0` in all other
degrees! -/
theorem puncturedRn_smooth_cohom_props (n : ℕ) :
    Function.Bijective (constZeroSmoothCohom (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2))) ∧
    Nonempty (RealSmoothSingularCohomology (Fin (n + 2) → ℝ)
      (puncturedRn.{u} (n + 2)) (n + 1) ≃ₗ[ℂ] ℂ) ∧
    (∀ k, k ≠ 0 → k ≠ n + 1 →
      Subsingleton (RealSmoothSingularCohomology (Fin (n + 2) → ℝ)
        (puncturedRn.{u} (n + 2)) k)) := by
  induction n with
  | zero =>
    let Wp_amb : Opens (ULift.{u} (Fin 2 → ℝ)) :=
      ⟨{x | ¬ (x.down 0 ≤ 0 ∧ x.down 1 = 0)},
        ((isClosed_Iic.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage ((continuous_apply 1).comp
            continuous_uliftDown))).isOpen_compl⟩
    let Wm_amb : Opens (ULift.{u} (Fin 2 → ℝ)) :=
      ⟨{x | ¬ (0 ≤ x.down 0 ∧ x.down 1 = 0)},
        ((isClosed_Ici.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage ((continuous_apply 1).comp
            continuous_uliftDown))).isOpen_compl⟩
    have hlep : Wp_amb ≤ puncturedRn.{u} 2 := fun x hx h0 ↦ hx ⟨by rw [h0]; rfl, congrFun h0 1⟩
    have hlem : Wm_amb ≤ puncturedRn.{u} 2 := fun x hx h0 ↦ hx ⟨by rw [h0]; rfl, congrFun h0 1⟩
    let Wp : Opens (puncturedRn.{u} 2) :=
      ⟨Subtype.val ⁻¹' (Wp_amb : Set _), Wp_amb.isOpen.preimage continuous_subtypeVal⟩
    let Wm : Opens (puncturedRn.{u} 2) :=
      ⟨Subtype.val ⁻¹' (Wm_amb : Set _), Wm_amb.isOpen.preimage continuous_subtypeVal⟩
    have hcov : Wp ⊔ Wm = ⊤ := by
      apply Opens.ext; ext ⟨x, hx⟩
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      by_cases h1 : x.down 1 = 0
      · have h0 : x.down 0 ≠ 0 := fun h ↦ hx (funext fun j ↦ by fin_cases j <;> assumption)
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr fun h ↦ by linarith [h.1]
        · exact Or.inl fun h ↦ by linarith [h.1]
      · exact Or.inl fun h ↦ h1 h.2
    have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Wp_amb : Set _),
        Wp_amb.isOpen.preimage continuous_uliftUp⟩ (![(1 : ℝ), 0] : Fin 2 → ℝ) := by
      refine ⟨fun h ↦ by norm_num at h, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 1 + t * (x 0 - 1) ≤ 0 := hbad.1
      have h1 : t * x 1 = 0 := by
        have h2 : (0 : ℝ) + t * (x 1 - 0) = 0 := hbad.2; linarith
      rcases mul_eq_zero.mp h1 with rfl | hx1
      · linarith
      · have hx0 : 0 < x 0 := lt_of_not_ge fun hle ↦ hx ⟨hle, hx1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Wm_amb : Set _),
        Wm_amb.isOpen.preimage continuous_uliftUp⟩ (![(-1 : ℝ), 0] : Fin 2 → ℝ) := by
      refine ⟨fun h ↦ by norm_num at h, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 0 ≤ -1 + t * (x 0 - -1) := hbad.1
      have h1 : t * x 1 = 0 := by
        have h2 : (0 : ℝ) + t * (x 1 - 0) = 0 := hbad.2; linarith
      rcases mul_eq_zero.mp h1 with rfl | hx1
      · linarith
      · have hx0 : x 0 < 0 := lt_of_not_ge fun hge ↦ hx ⟨hge, hx1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    let ep_amb := uliftStarShapedHomotopyEquiv.{u} Wp_amb (![(1 : ℝ), 0] : Fin 2 → ℝ) hstarp
    let em_amb := uliftStarShapedHomotopyEquiv.{u} Wm_amb (![(-1 : ℝ), 0] : Fin 2 → ℝ) hstarm
    let dp := opensPullbackDiffeo (E := Fin 2 → ℝ) hlep
    let dm := opensPullbackDiffeo (E := Fin 2 → ℝ) hlem
    have hInter_ne : ∀ x : (Wp_amb ⊓ Wm_amb : Opens (ULift.{u} (Fin 2 → ℝ))), x.val.down 1 ≠ 0 := by
      intro x h1
      rcases le_total (x.val.down 0) 0 with hle | hge
      · exact x.prop.1 ⟨hle, h1⟩
      · exact x.prop.2 ⟨hge, h1⟩
    let toP1 : RealSmoothMap (Fin 2 → ℝ) (Fin 1 → ℝ) (Wp_amb ⊓ Wm_amb : Opens _)
        (puncturedRn.{u} 1) :=
      RealSmoothMap.ofULiftOpen (fun x : Fin 2 → ℝ ↦ ![x 1])
        (fun x h0 ↦ hInter_ne x (congrFun h0 0))
        (contDiff_pi.mpr fun j ↦ by
          fin_cases j; exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
    let fromP1 : RealSmoothMap (Fin 1 → ℝ) (Fin 2 → ℝ) (puncturedRn.{u} 1)
        (Wp_amb ⊓ Wm_amb : Opens _) :=
      RealSmoothMap.ofULiftOpen (fun y : Fin 1 → ℝ ↦ ![0, y 0])
        (fun y ↦
          have hy0 : y.val.down 0 ≠ 0 := fun h ↦ y.prop (funext fun j ↦ by fin_cases j; exact h)
          ⟨fun h ↦ hy0 h.2, fun h ↦ hy0 h.2⟩)
        (contDiff_pi.mpr fun j ↦ by
          fin_cases j
          · exact contDiff_const
          · exact contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).contDiffOn
    let eInter_amb : RealSmoothHomotopyEquiv (Fin 2 → ℝ) (Fin 1 → ℝ)
        (Wp_amb ⊓ Wm_amb : Opens _) (puncturedRn.{u} 1) :=
      { toFun := toP1
        invFun := fromP1
        left_inv := RealSmoothHomotopy.ofULiftOpen
          (fun t (x : Fin 2 → ℝ) ↦ ![Real.smoothTransition t * x 0, x 1])
          (fun _ x ↦ ⟨fun h ↦ hInter_ne x h.2, fun h ↦ hInter_ne x h.2⟩)
          (contDiff_pi.mpr fun j ↦ by
            fin_cases j
            · change ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.smoothTransition p.1 * p.2 0)
              exact (Real.smoothTransition.contDiff.comp contDiff_fst).mul
                ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd)
            · change ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1)
              exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd).contDiffOn
          (fun x ↦ by
            funext j; fin_cases j
            · change Real.smoothTransition 0 * x.val.down 0 = 0
              rw [Real.smoothTransition.zero, zero_mul]
            · rfl)
          (fun x ↦ by
            funext j; fin_cases j
            · change Real.smoothTransition 1 * x.val.down 0 = x.val.down 0
              rw [Real.smoothTransition.one, one_mul]
            · rfl)
        right_inv := RealSmoothHomotopy.ofULiftOpen (fun _ y ↦ y) (fun _ y ↦ y.prop)
          contDiff_snd.contDiffOn
          (fun y ↦ funext fun j ↦ by fin_cases j; rfl) (fun _ ↦ rfl) }
    have hEq_inter : (Wp ⊓ Wm : Opens (puncturedRn.{u} 2)) =
        ⟨Subtype.val ⁻¹' ((Wp_amb ⊓ Wm_amb : Opens _) : Set _),
          (Wp_amb ⊓ Wm_amb).isOpen.preimage continuous_subtypeVal⟩ := by ext ⟨_, _⟩; rfl
    let dInter := opensPullbackDiffeo (E := Fin 2 → ℝ)
      (show Wp_amb ⊓ Wm_amb ≤ puncturedRn.{u} 2 from inf_le_left.trans hlep)
    let dEq := opensEqDiffeo (E := Fin 2 → ℝ) hEq_inter
    let eI_eq (m : ℕ) :
        RealSmoothSingularCohomology (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) m ≃ₗ[ℂ]
          RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) m :=
      (dEq.smoothSingularEquiv m).symm.trans
        ((dInter.smoothSingularEquiv m).trans (eInter_amb.smoothSingularEquiv m).symm)
    have hWp_0 : Function.Bijective (constZeroSmoothCohom (Fin 2 → ℝ) Wp) :=
      (constZeroSmoothCohom_bijective_iff dp).mp
        ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWm_0 : Function.Bijective (constZeroSmoothCohom (Fin 2 → ℝ) Wm) :=
      (constZeroSmoothCohom_bijective_iff dm).mp
        ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ) Wp (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
    have hWm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ) Wm (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
    have : Nonempty (Wp ⊓ Wm : Opens (puncturedRn.{u} 2)) :=
      ⟨⟨⟨ULift.up ![0, 1], fun h ↦ by have := congrFun h 1; norm_num at this⟩,
        fun h ↦ by norm_num at h, fun h ↦ by norm_num at h⟩⟩
    obtain ⟨⟨eP1_0, heP1_0⟩, hP1_succ⟩ := puncturedRn_one_smooth_props.{u}
    refine ⟨mvSmooth_constZero_bijective_of_nonempty_inter hcov hWp_0 hWm_0, ?_, ?_⟩
    · have := hWp_succ 0
      have := hWm_succ 0
      have heI0_const : ∀ c, eP1_0 (eI_eq 0 (constZeroSmoothCohom (Fin 2 → ℝ)
          (Wp ⊓ Wm : Opens _) c)) = (c, c) := fun c ↦ by
        have h1 : eI_eq 0 (constZeroSmoothCohom (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) c) =
            constZeroSmoothCohom (Fin 1 → ℝ) (puncturedRn.{u} 1) c := by
          dsimp only [eI_eq, LinearEquiv.trans_apply]
          have hdEq : (dEq.smoothSingularEquiv 0).symm
              (constZeroSmoothCohom (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) c) =
              constZeroSmoothCohom (Fin 2 → ℝ) _ c :=
            (dEq.smoothSingularEquiv 0).injective (by
              rw [LinearEquiv.apply_symm_apply]
              exact realSmoothSingularCohomologyPullback_constZero dEq.toFun c)
          rw [hdEq]
          have hdInt : dInter.smoothSingularEquiv 0 (constZeroSmoothCohom (Fin 2 → ℝ) _ c) =
              constZeroSmoothCohom (Fin 2 → ℝ) (Wp_amb ⊓ Wm_amb : Opens _) c :=
            realSmoothSingularCohomologyPullback_constZero dInter.toFun c
          rw [hdInt]
          exact (eInter_amb.smoothSingularEquiv 0).injective (by
            rw [LinearEquiv.apply_symm_apply]
            exact realSmoothSingularCohomologyPullback_constZero eInter_amb.toFun c)
        rw [h1, heP1_0 c]
      exact mvSmooth_H1_equiv_C_of_two_components hcov hWp_0 hWm_0
        ((eI_eq 0).trans eP1_0) heI0_const
    · intro k hk0 hk1
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        cases k' with
        | zero => exact absurd rfl hk1
        | succ m =>
          have := hWp_succ (m + 1)
          have := hWm_succ (m + 1)
          have := hP1_succ m
          have : Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ)
              (Wp ⊓ Wm : Opens _) (m + 1)) := (eI_eq (m + 1)).injective.subsingleton
          exact subsingleton_of_exact (mvSmooth_exact_δi hcov (m + 1))
  | succ n ih =>
    obtain ⟨ih_0, ⟨ih_top⟩, ih_sub⟩ := ih
    let Wp_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ)) :=
      ⟨{x | ¬ (x.down 0 ≤ 0 ∧ Fin.tail x.down = 0)},
        ((isClosed_Iic.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage
            ((continuous_pi fun j : Fin (n + 2) ↦ continuous_apply j.succ).comp
              continuous_uliftDown))).isOpen_compl⟩
    let Wm_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ)) :=
      ⟨{x | ¬ (0 ≤ x.down 0 ∧ Fin.tail x.down = 0)},
        ((isClosed_Ici.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage
            ((continuous_pi fun j : Fin (n + 2) ↦ continuous_apply j.succ).comp
              continuous_uliftDown))).isOpen_compl⟩
    have hlep : Wp_amb ≤ puncturedRn.{u} (n + 3) := fun x hx h0 ↦
      hx ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
    have hlem : Wm_amb ≤ puncturedRn.{u} (n + 3) := fun x hx h0 ↦
      hx ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
    let Wp : Opens (puncturedRn.{u} (n + 3)) :=
      ⟨Subtype.val ⁻¹' (Wp_amb : Set _), Wp_amb.isOpen.preimage continuous_subtypeVal⟩
    let Wm : Opens (puncturedRn.{u} (n + 3)) :=
      ⟨Subtype.val ⁻¹' (Wm_amb : Set _), Wm_amb.isOpen.preimage continuous_subtypeVal⟩
    have hcov : Wp ⊔ Wm = ⊤ := by
      apply Opens.ext; ext ⟨x, hx⟩
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      by_cases ht : Fin.tail x.down = 0
      · have h0 : x.down 0 ≠ 0 := fun h ↦ hx (by
          funext j; refine Fin.cases h (fun i ↦ congrFun ht i) j)
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr fun h ↦ by linarith [h.1]
        · exact Or.inl fun h ↦ by linarith [h.1]
      · exact Or.inl fun h ↦ ht h.2
    let e0p : Fin (n + 3) → ℝ := Pi.single 0 (1 : ℝ)
    let e0m : Fin (n + 3) → ℝ := Pi.single 0 (-1 : ℝ)
    have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Wp_amb : Set _),
        Wp_amb.isOpen.preimage continuous_uliftUp⟩ e0p := by
      refine ⟨fun h ↦ by have := h.1; simp [e0p] at this; linarith, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 1 + t * (x 0 - 1) ≤ 0 := by simpa [e0p] using hbad.1
      have htail : ∀ i : Fin (n + 2), t * x i.succ = 0 := fun i ↦ by
        have hi := congrFun hbad.2 i
        have he : e0p i.succ = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
        simpa [Fin.tail, he] using hi
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · linarith
      · have hxtail : Fin.tail x = 0 := funext fun i ↦ (mul_eq_zero.mp (htail i)).resolve_left
          htpos.ne'
        have hx0 : 0 < x 0 := lt_of_not_ge fun hle ↦ hx ⟨hle, hxtail⟩
        nlinarith [ht.2]
    have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Wm_amb : Set _),
        Wm_amb.isOpen.preimage continuous_uliftUp⟩ e0m := by
      refine ⟨fun h ↦ by have := h.1; simp [e0m] at this; linarith, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 0 ≤ -1 + t * (x 0 - -1) := by simpa [e0m] using hbad.1
      have htail : ∀ i : Fin (n + 2), t * x i.succ = 0 := fun i ↦ by
        have hi := congrFun hbad.2 i
        have he : e0m i.succ = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
        simpa [Fin.tail, he] using hi
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · linarith
      · have hxtail : Fin.tail x = 0 := funext fun i ↦ (mul_eq_zero.mp (htail i)).resolve_left
          htpos.ne'
        have hx0 : x 0 < 0 := lt_of_not_ge fun hge ↦ hx ⟨hge, hxtail⟩
        nlinarith [ht.2]
    let ep_amb := uliftStarShapedHomotopyEquiv.{u} Wp_amb e0p hstarp
    let em_amb := uliftStarShapedHomotopyEquiv.{u} Wm_amb e0m hstarm
    let dp := opensPullbackDiffeo (E := Fin (n + 3) → ℝ) hlep
    let dm := opensPullbackDiffeo (E := Fin (n + 3) → ℝ) hlem
    have hInter_ne : ∀ x : (Wp_amb ⊓ Wm_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ))),
        Fin.tail x.val.down ≠ 0 := by
      intro x ht
      rcases le_total (x.val.down 0) 0 with hle | hge
      · exact x.prop.1 ⟨hle, ht⟩
      · exact x.prop.2 ⟨hge, ht⟩
    let toPn : RealSmoothMap (Fin (n + 3) → ℝ) (Fin (n + 2) → ℝ) (Wp_amb ⊓ Wm_amb : Opens _)
        (puncturedRn.{u} (n + 2)) :=
      RealSmoothMap.ofULiftOpen Fin.tail (fun x ↦ hInter_ne x)
        (contDiff_pi.mpr fun j : Fin (n + 2) ↦
          contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) j.succ).contDiffOn
    let fromPn : RealSmoothMap (Fin (n + 2) → ℝ) (Fin (n + 3) → ℝ) (puncturedRn.{u} (n + 2))
        (Wp_amb ⊓ Wm_amb : Opens _) :=
      RealSmoothMap.ofULiftOpen (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ))
        (fun y ↦ ⟨fun h ↦ y.prop (by simpa using h.2), fun h ↦ y.prop (by simpa using h.2)⟩)
        (contDiff_pi.mpr fun j : Fin (n + 3) ↦ Fin.cases contDiff_const
          (fun i : Fin (n + 2) ↦ contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) i) j).contDiffOn
    let eInter_amb : RealSmoothHomotopyEquiv (Fin (n + 3) → ℝ) (Fin (n + 2) → ℝ)
        (Wp_amb ⊓ Wm_amb : Opens _) (puncturedRn.{u} (n + 2)) :=
      { toFun := toPn
        invFun := fromPn
        left_inv := RealSmoothHomotopy.ofULiftOpen
          (fun t x ↦ Fin.cons (α := fun _ ↦ ℝ) (Real.smoothTransition t * x 0) (Fin.tail x))
          (fun _ x ↦ ⟨fun h ↦ hInter_ne x (by simpa using h.2),
            fun h ↦ hInter_ne x (by simpa using h.2)⟩)
          (ContDiff.contDiffOn (contDiff_pi.mpr fun j : Fin (n + 3) ↦ by
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
            · change ContDiff ℝ ∞
                (fun p : ℝ × (Fin (n + 3) → ℝ) ↦ Real.smoothTransition p.1 * p.2 0)
              exact (Real.smoothTransition.contDiff.comp contDiff_fst).mul
                ((contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) 0).comp contDiff_snd)
            · change ContDiff ℝ ∞ (fun p : ℝ × (Fin (n + 3) → ℝ) ↦ p.2 i.succ)
              exact (contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) i.succ).comp contDiff_snd))
          (fun x ↦ by
            change Fin.cons (Real.smoothTransition 0 * x.val.down 0) (Fin.tail x.val.down) =
              Fin.cons 0 (Fin.tail x.val.down)
            rw [Real.smoothTransition.zero, zero_mul])
          (fun x ↦ by
            change Fin.cons (Real.smoothTransition 1 * x.val.down 0) (Fin.tail x.val.down) =
              x.val.down
            rw [Real.smoothTransition.one, one_mul, Fin.cons_self_tail])
        right_inv := RealSmoothHomotopy.ofULiftOpen (fun _ y ↦ y) (fun _ y ↦ y.prop)
          contDiff_snd.contDiffOn
          (fun y ↦ (Fin.tail_cons (α := fun _ ↦ ℝ) (0 : ℝ) y.val.down).symm)
          (fun _ ↦ rfl) }
    have hEq_inter : (Wp ⊓ Wm : Opens (puncturedRn.{u} (n + 3))) =
        ⟨Subtype.val ⁻¹' ((Wp_amb ⊓ Wm_amb : Opens _) : Set _),
          (Wp_amb ⊓ Wm_amb).isOpen.preimage continuous_subtypeVal⟩ := by ext ⟨_, _⟩; rfl
    let dInter := opensPullbackDiffeo (E := Fin (n + 3) → ℝ)
      (show Wp_amb ⊓ Wm_amb ≤ puncturedRn.{u} (n + 3) from inf_le_left.trans hlep)
    let dEq := opensEqDiffeo (E := Fin (n + 3) → ℝ) hEq_inter
    let eI_eq (m : ℕ) :
        RealSmoothSingularCohomology (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _) m ≃ₗ[ℂ]
          RealSmoothSingularCohomology (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2)) m :=
      (dEq.smoothSingularEquiv m).symm.trans
        ((dInter.smoothSingularEquiv m).trans (eInter_amb.smoothSingularEquiv m).symm)
    have hWp_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) Wp) :=
      (constZeroSmoothCohom_bijective_iff dp).mp
        ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWm_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) Wm) :=
      (constZeroSmoothCohom_bijective_iff dm).mp
        ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hI_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _)) :=
      (constZeroSmoothCohom_bijective_iff dEq).mpr
        ((constZeroSmoothCohom_bijective_iff dInter).mp
          ((constZeroSmoothCohom_bijective_iff eInter_amb).mpr ih_0))
    have hWp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ) Wp (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
    have hWm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ) Wm (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
    have : Nonempty (Wp ⊓ Wm : Opens (puncturedRn.{u} (n + 3))) := by
      let y0 : Fin (n + 3) → ℝ := Pi.single (1 : Fin (n + 3)) (1 : ℝ)
      have hy0_tail : Fin.tail y0 ≠ 0 := fun h ↦ by
        have := congrFun h (0 : Fin (n + 2)); simp [Fin.tail, y0] at this
      exact ⟨⟨⟨ULift.up y0, fun h ↦ hy0_tail (congrArg Fin.tail h)⟩,
        fun h ↦ hy0_tail h.2, fun h ↦ hy0_tail h.2⟩⟩
    have hδ0 : mvSmoothDelta (Fin (n + 3) → ℝ) hcov 0 = 0 :=
      mvSmoothDelta_zero_eq_zero_of_constZero hcov hI_0
    refine ⟨mvSmooth_constZero_bijective_of_nonempty_inter hcov hWp_0 hWm_0, ?_, ?_⟩
    · have := hWp_succ n
      have := hWm_succ n
      have := hWp_succ (n + 1)
      have := hWm_succ (n + 1)
      let eδ := linearEquiv_of_exact_subsingleton_sides
        (mvSmooth_exact_pδ (E := Fin (n + 3) → ℝ) hcov (n + 1))
        (mvSmooth_exact_δi (E := Fin (n + 3) → ℝ) hcov (n + 1))
      exact ⟨eδ.symm.trans ((eI_eq (n + 1)).trans ih_top)⟩
    · intro k hk0 hkTop
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        cases k' with
        | zero =>
          have := hWp_succ 0
          have := hWm_succ 0
          exact subsingleton_of_exact_zero_left (mvSmooth_exact_δi hcov 0) hδ0
        | succ m =>
          have := hWp_succ (m + 1)
          have := hWm_succ (m + 1)
          have := ih_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
          have : Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ)
              (Wp ⊓ Wm : Opens _) (m + 1)) := (eI_eq (m + 1)).injective.subsingleton
          exact subsingleton_of_exact (mvSmooth_exact_δi hcov (m + 1))

private lemma subsingleton_of_complexification_subsingleton {V : Type*} [AddCommGroup V]
    [Module ℚ V] [Subsingleton (Complexification V)] : Subsingleton V := by
  classical
  refine subsingleton_iff_forall_eq 0 |>.mpr fun v ↦ ?_
  by_contra hv
  let b := Module.Basis.ofVectorSpace ℚ V
  have hcoord : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (b.repr.injective (Finsupp.ext fun i ↦ by rw [hall i, map_zero, Finsupp.zero_apply]))
  obtain ⟨i, hi⟩ := hcoord
  let f : V →ₗ[ℚ] ℚ := b.coord i
  let F : Complexification V →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : ℂ ↦
          { toFun := fun u : V ↦ c * (f u : ℂ)
            map_add' := fun x y ↦ by rw [map_add, Rat.cast_add, mul_add]
            map_smul' := fun q u ↦ by
              rw [map_smul, RingHom.id_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def]; ring }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun u ↦ add_mul c₁ c₂ _
        map_smul' := fun a c ↦ LinearMap.ext fun u ↦ by
          change (a * c) * (f u : ℂ) = a * (c * (f u : ℂ)); ring }
  have h0 : F (complexificationMap V v) = 0 := by
    rw [Subsingleton.elim (complexificationMap V v) 0, map_zero]
  have hf0 : (f v : ℂ) = 0 := by simpa [F, complexificationMap] using h0
  exact hi (Rat.cast_eq_zero.mp hf0)

/-- Rational singular cohomology vanishing on `puncturedRn (n + 2)` in all degrees
`k ≠ 0, k ≠ n + 1` (derived directly from `puncturedRn_singularToSmoothSingular_bijective`!). -/
theorem puncturedRn_rational_subsingleton (n k : ℕ) (hk0 : k ≠ 0) (hkTop : k ≠ n + 1) :
    Subsingleton (RationalSingularCohomology (TopCat.of (puncturedRn.{u} (n + 2))) k) := by
  have hsub := (puncturedRn_smooth_cohom_props.{u} n).2.2 k hk0 hkTop
  have hbij := puncturedRn_singularToSmoothSingular_bijective.{u} (n + 1) k
  have : Subsingleton
      (Complexification (RationalSingularCohomology (TopCat.of (puncturedRn.{u} (n + 2))) k)) :=
    hbij.1.subsingleton
  exact subsingleton_of_complexification_subsingleton

/-- Smooth `L²` squared norm `∑ i, (x i)²` on `Fin m → ℝ`. -/
private def eucSqNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i) ^ 2

private lemma eucSqNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ eucSqNorm x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma eucSqNorm_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < eucSqNorm x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma eucSqNorm_smul {m : ℕ} (t : ℝ) (x : Fin m → ℝ) :
    eucSqNorm (t • x) = t ^ 2 * eucSqNorm x := by
  dsimp only [eucSqNorm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (t * x i) ^ 2 = t ^ 2 * (x i) ^ 2
  ring

private lemma contDiff_eucSqNorm (m : ℕ) : ContDiff ℝ ∞ (eucSqNorm (m := m)) :=
  ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).pow 2

private lemma eucSqNorm_le_mul_norm_sq {m : ℕ} (x : Fin m → ℝ) :
    eucSqNorm x ≤ (m : ℝ) * ‖x‖ ^ 2 := by
  calc
    eucSqNorm x = ∑ i : Fin m, ‖x i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _ : Fin m, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = (m : ℝ) * ‖x‖ ^ 2 := by simp

private lemma norm_sq_le_eucSqNorm {m : ℕ} (x : Fin m → ℝ) :
    ‖x‖ ^ 2 ≤ eucSqNorm x := by
  rw [Pi.norm_def]
  have hle : ∀ i : Fin m, ‖x i‖ ^ 2 ≤ eucSqNorm x := fun i ↦ by
    have h1 : ‖x i‖ ^ 2 = (x i) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have hsup : ((Finset.univ.sup fun i : Fin m ↦ ‖x i‖₊ : NNReal) : ℝ) ^ 2 ≤ eucSqNorm x := by
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hm fun i : Fin m ↦ ‖x i‖₊
      rw [hi]
      exact hle i
    · rw [Finset.not_nonempty_iff_eq_empty.mp hm, Finset.sup_empty]
      simp [eucSqNorm_nonneg]
  exact hsup

/-- For any compact convex set `K ⊆ Fin m → ℝ` containing `0` with `0 ∉ Kᶜ`, scaling any point
`x ∉ K` by `t ≥ 1` stays outside `K`! -/
private lemma smul_notMem_of_convex_zero_mem {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : Convex ℝ K) (h0 : (0 : Fin m → ℝ) ∈ K) {x : Fin m → ℝ} (hx : x ∉ K)
    {t : ℝ} (ht : 1 ≤ t) : t • x ∉ K := by
  intro htx
  apply hx
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcomb : (1 - t⁻¹) • (0 : Fin m → ℝ) + t⁻¹ • (t • x) ∈ K :=
    hK h0 htx (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (inv_nonneg.mpr htpos.le) (by ring)
  simpa [smul_smul, inv_mul_cancel₀ htpos.ne'] using hcomb

/-- For any compact convex `K ⊆ Fin m → ℝ` containing `0` and `R > 0` such that `K` lies inside the
Euclidean open ball `{x | eucSqNorm x < R²}`, the inclusion
`(ℝ^m \ {x | eucSqNorm x ≤ R²}) ↪ (ℝ^m \ K)` is a smooth homotopy equivalence! -/
private def radialRetractHomotopyEquiv {m : ℕ} (K : Set (Fin m → ℝ)) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0K : (0 : Fin m → ℝ) ∈ K)
    (R : ℝ) (hR : 0 < R) (hKR : ∀ x ∈ K, eucSqNorm x ≤ R ^ 2) :
    let U_K : Opens (ULift.{u} (Fin m → ℝ)) :=
      ⟨{p | p.down ∉ K}, hK_closed.isOpen_compl.preimage continuous_uliftDown⟩
    let U_R : Opens (ULift.{u} (Fin m → ℝ)) :=
      ⟨{p | R ^ 2 < eucSqNorm p.down},
        (isOpen_lt continuous_const (contDiff_eucSqNorm m).continuous).preimage
          continuous_uliftDown⟩
    RealSmoothHomotopyEquiv (Fin m → ℝ) (Fin m → ℝ) U_R U_K := by
  intro U_K U_R
  have hR_sub : ∀ p : U_R, p.val.down ∉ K := fun p hmem ↦
    not_le_of_gt (show R ^ 2 < eucSqNorm p.val.down from p.prop) (hKR p.val.down hmem)
  have hK_ne0 : ∀ p : U_K, p.val.down ≠ 0 := fun p h0 ↦ p.prop (h0 ▸ h0K)
  have hR_ne0 : ∀ p : U_R, p.val.down ≠ 0 := fun p h0 ↦ hR_sub p (h0 ▸ h0K)
  let push (s : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
    (1 + Real.smoothTransition s * (R / Real.sqrt (eucSqNorm x))) • x
  have hpush_factor_ge :
      ∀ (s : ℝ) (x : Fin m → ℝ), 1 ≤ 1 + Real.smoothTransition s * (R / Real.sqrt (eucSqNorm x)) :=
    fun s x ↦ le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg s) (div_nonneg hR.le (Real.sqrt_nonneg _)))
  have hpush_cd : ∀ (U : Opens (ULift.{u} (Fin m → ℝ))),
      (∀ p : U, p.val.down ≠ 0) →
      ContDiffOn ℝ ∞ (Function.uncurry push)
        (Set.univ ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} (Fin m → ℝ))))) := by
    intro U hne
    have hsq_pos : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} (Fin m → ℝ)))),
        eucSqNorm p.2 ≠ 0 := fun p hp ↦
      (eucSqNorm_pos_of_ne_zero (hne ⟨ULift.up p.2, hp.2⟩)).ne'
    have hsqrt_cd : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin m → ℝ) ↦ Real.sqrt (eucSqNorm p.2))
        (Set.univ ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} (Fin m → ℝ))))) := by
      refine ContDiffOn.sqrt ((contDiff_eucSqNorm m).comp contDiff_snd).contDiffOn hsq_pos
    have hsqrt_ne : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} (Fin m → ℝ)))),
        Real.sqrt (eucSqNorm p.2) ≠ 0 := fun p hp ↦
      (Real.sqrt_pos.mpr (eucSqNorm_pos_of_ne_zero (hne ⟨ULift.up p.2, hp.2⟩))).ne'
    have hfac : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin m → ℝ) ↦
        1 + Real.smoothTransition p.1 * (R / Real.sqrt (eucSqNorm p.2)))
        (Set.univ ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} (Fin m → ℝ))))) :=
      contDiffOn_const.add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
          (contDiffOn_const.div hsqrt_cd hsqrt_ne))
    exact hfac.smul contDiff_snd.contDiffOn
  have hpush1_gt : ∀ x : Fin m → ℝ, x ≠ 0 → R ^ 2 < eucSqNorm (push 1 x) := fun x hx ↦ by
    have hpos : 0 < Real.sqrt (eucSqNorm x) := Real.sqrt_pos.mpr (eucSqNorm_pos_of_ne_zero hx)
    have hfac : 1 + Real.smoothTransition 1 * (R / Real.sqrt (eucSqNorm x)) =
        (Real.sqrt (eucSqNorm x) + R) / Real.sqrt (eucSqNorm x) := by
      rw [Real.smoothTransition.one, one_mul]; field_simp [hpos.ne']
    dsimp only [push]
    rw [hfac, eucSqNorm_smul, div_pow, Real.sq_sqrt (eucSqNorm_nonneg x),
      div_mul_cancel₀ _ (eucSqNorm_pos_of_ne_zero hx).ne']
    nlinarith
  have hpush_cd1 : ContDiffOn ℝ ∞ (push 1) (ULift.up ⁻¹' (U_K : Set (ULift.{u} (Fin m → ℝ)))) := by
    have hcomp := (hpush_cd U_K hK_ne0).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx ↦ ⟨Set.mem_univ (1 : ℝ), hx⟩)
    exact hcomp
  let incl : RealSmoothMap (Fin m → ℝ) (Fin m → ℝ) U_R U_K :=
    RealSmoothMap.ofULiftOpen id hR_sub contDiff_id.contDiffOn
  let retr : RealSmoothMap (Fin m → ℝ) (Fin m → ℝ) U_K U_R :=
    RealSmoothMap.ofULiftOpen (push 1) (fun p ↦ hpush1_gt p.val.down (hK_ne0 p)) hpush_cd1
  have hcd_rev_R : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ push (1 - t) x))
      (Set.univ ×ˢ (ULift.up ⁻¹' (U_R : Set (ULift.{u} (Fin m → ℝ))))) :=
    (hpush_cd U_R hR_ne0).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq ↦ ⟨Set.mem_univ _, hq.2⟩)
  have hcd_rev_K : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ push (1 - t) x))
      (Set.univ ×ˢ (ULift.up ⁻¹' (U_K : Set (ULift.{u} (Fin m → ℝ))))) :=
    (hpush_cd U_K hK_ne0).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq ↦ ⟨Set.mem_univ _, hq.2⟩)
  exact
    { toFun := incl
      invFun := retr
      left_inv := RealSmoothHomotopy.ofULiftOpen (fun t x ↦ push (1 - t) x)
        (fun t p ↦ by
          change R ^ 2 < eucSqNorm (push (1 - t) p.val.down)
          rw [eucSqNorm_smul]
          have h1 : 1 ≤ (1 + Real.smoothTransition (1 - t) *
              (R / Real.sqrt (eucSqNorm p.val.down))) ^ 2 := by
            have := hpush_factor_ge (1 - t) p.val.down; nlinarith
          have hp : R ^ 2 < eucSqNorm p.val.down := p.prop
          nlinarith [eucSqNorm_nonneg p.val.down])
        hcd_rev_R
        (fun p ↦ by change push (1 - 0) p.val.down = push 1 p.val.down; rw [sub_zero])
        (fun p ↦ by
          change (1 + Real.smoothTransition (1 - 1) * _) • p.val.down = p.val.down
          rw [sub_self, Real.smoothTransition.zero, zero_mul, add_zero, one_smul])
      right_inv := RealSmoothHomotopy.ofULiftOpen (fun t x ↦ push (1 - t) x)
        (fun t p ↦ smul_notMem_of_convex_zero_mem hK_conv h0K p.prop (hpush_factor_ge (1 - t) _))
        hcd_rev_K
        (fun p ↦ by change push (1 - 0) p.val.down = push 1 p.val.down; rw [sub_zero])
        (fun p ↦ by
          change (1 + Real.smoothTransition (1 - 1) * _) • p.val.down = p.val.down
          rw [sub_self, Real.smoothTransition.zero, zero_mul, add_zero, one_smul]) }

/-- For any compact convex `K ⊆ Fin (n + 2) → ℝ` containing `0`, the open complement
`U_K = {p | p.down ∉ K}` has the exact same smooth and rational singular cohomology as
`puncturedRn (n + 2)` (via two radial retractions `U_R ↪ U_K` and `U_R ↪ puncturedRn`, ZERO
homotopy concatenation needed!). -/
private lemma complConvex_cohom_props {n : ℕ}
    (K : Set (Fin (n + 2) → ℝ)) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0K : (0 : Fin (n + 2) → ℝ) ∈ K) :
    let U_K : Opens (ULift.{u} (Fin (n + 2) → ℝ)) :=
      ⟨{p | p.down ∉ K}, hK_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
    Function.Bijective (constZeroSmoothCohom (Fin (n + 2) → ℝ) U_K) ∧
    Nonempty (RealSmoothSingularCohomology (Fin (n + 2) → ℝ) U_K (n + 1) ≃ₗ[ℂ] ℂ) ∧
    (∀ k, k ≠ 0 → k ≠ n + 1 →
      Subsingleton (RealSmoothSingularCohomology (Fin (n + 2) → ℝ) U_K k)) ∧
    (∀ k, k ≠ 0 → k ≠ n + 1 →
      Subsingleton (RationalSingularCohomology (TopCat.of U_K) k)) := by
  intro U_K
  obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin (n + 2) → ℝ)
  let R : ℝ := Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2) + 1
  have hR_pos : 0 < R := by positivity
  have hKR : ∀ x ∈ K, eucSqNorm x ≤ R ^ 2 := fun x hx ↦ by
    have hnx : ‖x‖ ≤ max B 1 := by
      have h1 : dist x 0 ≤ B := Metric.mem_closedBall.mp (hB hx)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left B 1)
    have hsq : eucSqNorm x ≤ ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 :=
      (eucSqNorm_le_mul_norm_sq x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnx 2) (Nat.cast_nonneg _))
    have hRle : ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 ≤ R ^ 2 := by
      have hnn : 0 ≤ ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 := by positivity
      have h1 : Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2) ≤ R := by dsimp [R]; linarith
      calc
        ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 =
            (Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact hsq.trans hRle
  have h0R : ∀ x ∈ ({0} : Set (Fin (n + 2) → ℝ)), eucSqNorm x ≤ R ^ 2 := by
    rintro _ rfl
    change ∑ _ : Fin (n + 2), ((0 : ℝ) ^ 2) ≤ R ^ 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact sq_nonneg R
  let e1 := radialRetractHomotopyEquiv.{u} K hK_comp.isClosed hK_conv h0K R hR_pos hKR
  let e2 := radialRetractHomotopyEquiv.{u} {0} isClosed_singleton (convex_singleton 0)
    (Set.mem_singleton 0) R hR_pos h0R
  have hEq : (⟨{p | p.down ∉ ({0} : Set (Fin (n + 2) → ℝ))},
      isClosed_singleton.isOpen_compl.preimage continuous_uliftDown⟩ :
      Opens (ULift.{u} (Fin (n + 2) → ℝ))) = puncturedRn.{u} (n + 2) := by
    apply Opens.ext; ext p; rfl
  let e3 := opensEqDiffeo (E := Fin (n + 2) → ℝ) hEq
  obtain ⟨hp0, ⟨hpTop⟩, hpSub⟩ := puncturedRn_smooth_cohom_props.{u} n
  have hsm (k : ℕ) :
      RealSmoothSingularCohomology (Fin (n + 2) → ℝ) U_K k ≃ₗ[ℂ]
        RealSmoothSingularCohomology (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2)) k :=
    (e1.smoothSingularEquiv k).trans
      ((e2.smoothSingularEquiv k).symm.trans (e3.smoothSingularEquiv k).symm)
  have hrat (k : ℕ) :
      RationalSingularCohomology (TopCat.of U_K) k ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of (puncturedRn.{u} (n + 2))) k :=
    (e1.rationalSingularEquiv k).trans
      ((e2.rationalSingularEquiv k).symm.trans (e3.rationalSingularEquiv k).symm)
  refine ⟨?_, ⟨(hsm (n + 1)).trans hpTop⟩, ?_, ?_⟩
  · have h3 := (constZeroSmoothCohom_bijective_iff e3).mpr hp0
    have h2 := (constZeroSmoothCohom_bijective_iff e2).mpr h3
    exact (constZeroSmoothCohom_bijective_iff e1).mp h2
  · intro k hk0 hkTop
    have := hpSub k hk0 hkTop
    exact (hsm k).injective.subsingleton
  · intro k hk0 hkTop
    have := puncturedRn_rational_subsingleton.{u} n k hk0 hkTop
    exact (hrat k).injective.subsingleton

/-- For any two compact convex sets `K₁ ⊆ K₂ ⊆ Fin m → ℝ` containing `0`, the open inclusion
`U_{K₂} ↪ U_{K₁}` induces bijections on both smooth and rational singular cohomology in all
degrees! -/
private lemma complConvex_inclusion_bijective {m : ℕ}
    {K₁ K₂ : Set (Fin m → ℝ)} (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁)
    (h0K₁ : (0 : Fin m → ℝ) ∈ K₁)
    (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂) (hK₁₂ : K₁ ⊆ K₂) :
    let U₁ : Opens (ULift.{u} (Fin m → ℝ)) :=
      ⟨{p | p.down ∉ K₁}, hK₁_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
    let U₂ : Opens (ULift.{u} (Fin m → ℝ)) :=
      ⟨{p | p.down ∉ K₂}, hK₂_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
    let incl : RealSmoothMap (Fin m → ℝ) (Fin m → ℝ) U₂ U₁ :=
      RealSmoothMap.ofULiftOpen id (fun p h1 ↦ p.prop (hK₁₂ h1)) contDiff_id.contDiffOn
    (∀ k, Function.Bijective (realSmoothSingularCohomologyPullback incl k)) ∧
    (∀ k, Function.Bijective
      (singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) k)) := by
  intro U₁ U₂ incl
  obtain ⟨B, hB⟩ := hK₂_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R : ℝ := Real.sqrt ((m : ℝ) * (max B 1) ^ 2) + 1
  have hR_pos : 0 < R := by positivity
  have hK₂R : ∀ x ∈ K₂, eucSqNorm x ≤ R ^ 2 := fun x hx ↦ by
    have hnx : ‖x‖ ≤ max B 1 := by
      have h1 : dist x 0 ≤ B := Metric.mem_closedBall.mp (hB hx)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left B 1)
    have hsq : eucSqNorm x ≤ (m : ℝ) * (max B 1) ^ 2 :=
      (eucSqNorm_le_mul_norm_sq x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnx 2) (Nat.cast_nonneg _))
    have hRle : (m : ℝ) * (max B 1) ^ 2 ≤ R ^ 2 := by
      have hnn : 0 ≤ (m : ℝ) * (max B 1) ^ 2 := by positivity
      have h1 : Real.sqrt ((m : ℝ) * (max B 1) ^ 2) ≤ R := by dsimp [R]; linarith
      calc
        (m : ℝ) * (max B 1) ^ 2 = (Real.sqrt ((m : ℝ) * (max B 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact hsq.trans hRle
  have hK₁R : ∀ x ∈ K₁, eucSqNorm x ≤ R ^ 2 := fun x hx ↦ hK₂R x (hK₁₂ hx)
  let e1 := radialRetractHomotopyEquiv.{u} K₁ hK₁_comp.isClosed hK₁_conv h0K₁ R hR_pos hK₁R
  let e2 := radialRetractHomotopyEquiv.{u} K₂ hK₂_comp.isClosed hK₂_conv (hK₁₂ h0K₁) R hR_pos hK₂R
  have hcomp : incl.comp e2.toFun = e1.toFun := RealSmoothMap.ext fun _ ↦ Subtype.ext rfl
  constructor
  · intro k
    have hb1 : Function.Bijective (realSmoothSingularCohomologyPullback e1.toFun k) :=
      (e1.smoothSingularEquiv k).bijective
    have hb2 : Function.Bijective (realSmoothSingularCohomologyPullback e2.toFun k) :=
      (e2.smoothSingularEquiv k).bijective
    have hEq : (realSmoothSingularCohomologyPullback e2.toFun k).comp
        (realSmoothSingularCohomologyPullback incl k) =
        realSmoothSingularCohomologyPullback e1.toFun k := by
      rw [← realSmoothSingularCohomologyPullback_comp, hcomp]
    have hfun : (realSmoothSingularCohomologyPullback e2.toFun k ∘
        realSmoothSingularCohomologyPullback incl k) =
        realSmoothSingularCohomologyPullback e1.toFun k := congrArg DFunLike.coe hEq
    refine ⟨fun x y hxy ↦ hb1.1 ?_, fun y ↦ ?_⟩
    · rw [← hfun]; exact congrArg (realSmoothSingularCohomologyPullback e2.toFun k) hxy
    · obtain ⟨x, hx⟩ := hb1.2 (realSmoothSingularCohomologyPullback e2.toFun k y)
      refine ⟨x, hb2.1 ?_⟩
      change (realSmoothSingularCohomologyPullback e2.toFun k ∘
        realSmoothSingularCohomologyPullback incl k) x = _
      rw [hfun, hx]
  · intro k
    have hb1 : Function.Bijective
        (singularCohomologyPullback (TopCat.ofHom ⟨e1.toFun.toFun, e1.toFun.continuous⟩) k) :=
      (e1.rationalSingularEquiv k).bijective
    have hb2 : Function.Bijective
        (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩) k) :=
      (e2.rationalSingularEquiv k).bijective
    have htop : TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩ ≫
        TopCat.ofHom ⟨incl.toFun, incl.continuous⟩ =
        TopCat.ofHom ⟨e1.toFun.toFun, e1.toFun.continuous⟩ := by
      ext x; rfl
    have hEq : (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩)
        k).comp (singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) k) =
        singularCohomologyPullback (TopCat.ofHom ⟨e1.toFun.toFun, e1.toFun.continuous⟩) k := by
      rw [← singularCohomologyPullback_comp, htop]
    have hfun : (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩) k
        ∘ singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) k) =
        singularCohomologyPullback (TopCat.ofHom ⟨e1.toFun.toFun, e1.toFun.continuous⟩) k :=
      congrArg DFunLike.coe hEq
    refine ⟨fun x y hxy ↦ hb1.1 ?_, fun y ↦ ?_⟩
    · rw [← hfun]
      exact congrArg
        (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩) k) hxy
    · obtain ⟨x, hx⟩ := hb1.2
        (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩) k y)
      refine ⟨x, hb2.1 ?_⟩
      change (singularCohomologyPullback (TopCat.ofHom ⟨e2.toFun.toFun, e2.toFun.continuous⟩) k ∘
        singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) k) x = _
      rw [hfun, hx]

/-- Relative cohomology of `(ULift (Fin (n+2) → ℝ), K_ulᶜ)` for a compact convex `K` with `0 ∈ K`:
vanishes for `k ≠ n + 2` (in both `ℚ`-singular and `ℂ`-smooth-singular), is 1-dimensional over `ℂ`
in degree `k = n + 2`, and `relativeMono` for `K₁ ⊆ K₂` is bijective in every degree! -/
private lemma euc_relativeConvex_props {n : ℕ}
    (K : Set (Fin (n + 2) → ℝ)) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0K : (0 : Fin (n + 2) → ℝ) ∈ K) :
    let E := Fin (n + 2) → ℝ
    let M := ULift.{u} E
    let K_ul : Set M := ULift.up '' K
    (∀ k, k ≠ n + 2 → Subsingleton ((smoothSimplexFamily E M).RelativeCohomology ℂ K_ulᶜ k)) ∧
    (∀ k, k ≠ n + 2 → Subsingleton ((contSimplexFamily M).RelativeCohomology ℚ K_ulᶜ k)) ∧
    Nonempty ((smoothSimplexFamily E M).RelativeCohomology ℂ K_ulᶜ (n + 2) ≃ₗ[ℂ] ℂ) := by
  intro E M K_ul
  have hK_ul_comp : IsCompact K_ul := hK_comp.image continuous_uliftUp
  let U_K : Opens M :=
    ⟨{p | p.down ∉ K}, hK_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
  have hU_K_eq : (U_K : Set M) = K_ulᶜ := by
    ext ⟨x⟩
    simp only [Set.mem_compl_iff, Set.mem_image, K_ul, U_K]
    constructor
    · rintro hx ⟨y, hy, hyx⟩
      exact hx ((congrArg ULift.down hyx) ▸ hy)
    · intro h hx
      exact h ⟨x, hx, rfl⟩
  -- Smooth contractibility of `M = ULift E` via `⊤ : Opens M`:
  have hM_star : IsStarShaped (⟨ULift.up ⁻¹' ((⊤ : Opens M) : Set M),
      isOpen_univ⟩ : Opens E) (0 : E) := ⟨trivial, fun _ _ _ _ ↦ trivial⟩
  let eTop := uliftStarShapedHomotopyEquiv.{u} (⊤ : Opens M) (0 : E) hM_star
  let dTop : RealSmoothHomotopyEquiv E E (⊤ : Opens M) M :=
    RealSmoothHomotopyEquiv.ofDiffeo (RealSmoothMap.opensSubtypeVal (E := E) (⊤ : Opens M))
      (RealSmoothMap.ofLocalChart (fun x : M ↦ ⟨x, trivial⟩)
        (Continuous.subtype_mk continuous_id fun _ ↦ trivial)
        fun x ↦ ⟨chartAt E x, chart_mem_atlas E x, chartAt E (⟨x, trivial⟩ : (⊤ : Opens M)),
          chart_mem_atlas E _, mem_chart_source E x, mem_chart_source E _,
          contDiffAt_id⟩)
      (fun _ ↦ Subtype.ext rfl) (fun _ ↦ rfl)
  have hM_0 : Function.Bijective (constZeroSmoothCohom E M) :=
    (constZeroSmoothCohom_bijective_iff dTop).mp
      ((constZeroSmoothCohom_bijective_iff eTop).mpr constZeroSmoothCohom_punit_bijective.{u})
  have hM_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology E M (k + 1)) := fun k ↦ by
    have := realSmoothSingularCohomology_punit_succ.{u} k
    have := (eTop.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
    exact (dTop.smoothSingularEquiv (k + 1)).injective.subsingleton
  obtain ⟨hUK_0, ⟨hUK_top⟩, hUK_sub, hUK_rat_sub⟩ :=
    complConvex_cohom_props.{u} K hK_comp hK_conv h0K
  -- Bridge `smoothSimplexFamily E M` relative pair SES `(M, U_K)` to smooth singular cohomology:
  let F := smoothSimplexFamily E M
  let S := F.relativePairSES ℂ (U_K : Set M)
  have hcast (k : ℕ) :
      F.RelativeCohomology ℂ K_ulᶜ k ≃ₗ[ℂ] F.RelativeCohomology ℂ (U_K : Set M) k :=
    F.relativeCast ℂ hU_K_eq.symm k
  let eM (k : ℕ) : (F.cochainComplex ℂ).H k ≃ₗ[ℂ] RealSmoothSingularCohomology E M k :=
    (realSmoothSingularCohomologyEquivFamily E M k).symm
  let eU (k : ℕ) :
      (F.subsetCochainComplex ℂ (U_K : Set M)).H k ≃ₗ[ℂ] RealSmoothSingularCohomology E U_K k :=
    (F.subsetOpensCohomEquiv ℂ U_K k).trans
      ((smoothRestrictOpensCohomEquiv U_K k).trans
        (realSmoothSingularCohomologyEquivFamily E U_K k).symm)
  have hM_sub (k : ℕ) : Subsingleton ((F.cochainComplex ℂ).H (k + 1)) := by
    have := hM_succ k; exact (eM (k + 1)).injective.subsingleton
  have hU_sub (k : ℕ) (hk0 : k ≠ 0) (hkT : k ≠ n + 1) :
      Subsingleton ((F.subsetCochainComplex ℂ (U_K : Set M)).H k) := by
    have := hUK_sub k hk0 hkT; exact (eU k).injective.subsingleton
  -- Degree 0 restriction `p_0 : H^0(M) → H^0(U_K)` is bijective (`constZeroSmoothCohom`):
  have hp0_bij : Function.Bijective (S.p.cohom 0) := by
    have hcomm : ∀ c : ℂ, eU 0 (S.p.cohom 0 ((eM 0).symm (constZeroSmoothCohom E M c))) =
        constZeroSmoothCohom E U_K c := fun _ ↦ rfl
    have hcomp : (eU 0).toLinearMap.comp ((S.p.cohom 0).comp
        ((eM 0).symm.toLinearMap.comp (constZeroSmoothCohom E M))) =
        constZeroSmoothCohom E U_K := LinearMap.ext hcomm
    have hb_lhs : Function.Bijective
        (eU 0 ∘ S.p.cohom 0 ∘ ((eM 0).symm ∘ constZeroSmoothCohom E M)) := by
      have : (eU 0 ∘ S.p.cohom 0 ∘ ((eM 0).symm ∘ constZeroSmoothCohom E M)) =
          constZeroSmoothCohom E U_K := congrArg DFunLike.coe hcomp
      rw [this]; exact hUK_0
    have h1 : Function.Bijective ((eM 0).symm ∘ constZeroSmoothCohom E M) :=
      (eM 0).symm.bijective.comp hM_0
    have h2 : Function.Bijective (S.p.cohom 0 ∘ ((eM 0).symm ∘ constZeroSmoothCohom E M)) := by
      refine ⟨fun x y hxy ↦ hb_lhs.1 (congrArg (eU 0) hxy), fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := hb_lhs.2 (eU 0 y)
      exact ⟨x, (eU 0).injective hx⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x', rfl⟩ := h1.2 x
      obtain ⟨y', rfl⟩ := h1.2 y
      exact congrArg _ (h2.1 hxy)
    · obtain ⟨x', hx'⟩ := h2.2 y
      exact ⟨((eM 0).symm ∘ constZeroSmoothCohom E M) x', hx'⟩
  -- Smooth singular cohomology results on `(M, K_ulᶜ)`:
  have hSm_sub : ∀ k, k ≠ n + 2 → Subsingleton (F.RelativeCohomology ℂ K_ulᶜ k) := by
    intro k hk
    have hsubU : Subsingleton (F.RelativeCohomology ℂ (U_K : Set M) k) := by
      cases k with
      | zero =>
        refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
        have hi_inj : Function.Injective (S.i.cohom 0) := by
          intro a b hab
          have h0 : S.i.cohom 0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have hsub : a - b = 0 := by
            obtain ⟨⟨φ, hφ⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
            rw [← heq] at h0
            have h0d : (F.cochainComplex ℂ).d 0 (S.i.f 0 φ) = 0 := by
              rw [S.i.comm, show (F.relativeCochainComplex ℂ (U_K : Set M)).d 0 φ = 0 from hφ,
                map_zero]
            have h0' : (F.cochainComplex ℂ).mkClass (S.i.f 0 φ) h0d = 0 := h0
            rw [(F.cochainComplex ℂ).mkClass_eq_zero_zero] at h0'
            have hφ0 : φ = 0 := S.i_inj 0 (h0'.trans (map_zero _).symm)
            rw [← heq]
            change (Submodule.Quotient.mk ⟨φ, hφ⟩ : F.RelativeCohomology ℂ (U_K : Set M) 0) = 0
            rw [Submodule.Quotient.mk_eq_zero]; exact Subtype.ext hφ0
          exact sub_eq_zero.mp hsub
        apply hi_inj
        rw [map_zero]
        apply hp0_bij.1
        rw [map_zero]
        exact (S.exact_i_p 0 (S.i.cohom 0 x)).mpr ⟨x, rfl⟩
      | succ k' =>
        cases k' with
        | zero =>
          have := hM_sub 0
          refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
          obtain ⟨y, hy⟩ := (S.exact_δ_i 0 x).mp (Subsingleton.elim _ _)
          obtain ⟨z, hz⟩ := hp0_bij.2 y
          rw [← hy, ← hz]
          exact (S.exact_p_δ 0 (S.p.cohom 0 z)).mpr ⟨z, rfl⟩
        | succ m =>
          have := hM_sub m
          have := hM_sub (m + 1)
          have := hU_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
          exact subsingleton_of_exact (S.exact_δ_i (m + 1))
    exact (hcast k).injective.subsingleton
  have hSm_top : Nonempty (F.RelativeCohomology ℂ K_ulᶜ (n + 2) ≃ₗ[ℂ] ℂ) := by
    have := hM_sub n
    have := hM_sub (n + 1)
    let eδ := linearEquiv_of_exact_subsingleton_sides (S.exact_p_δ (n + 1)) (S.exact_δ_i (n + 1))
    exact ⟨(hcast (n + 2)).trans (eδ.symm.trans ((eU (n + 1)).trans hUK_top))⟩
  -- Rational singular cohomology vanishing directly via `Sℚ` + `hUK_rat_sub` (fast, zero timeout!):
  have hRat_sub : ∀ k, k ≠ n + 2 →
      Subsingleton ((contSimplexFamily M).RelativeCohomology ℚ K_ulᶜ k) := by
    intro k hk
    let Fℚ := contSimplexFamily M
    let Sℚ := Fℚ.relativePairSES ℚ (U_K : Set M)
    let eMℚ (r : ℕ) : (Fℚ.cochainComplex ℚ).H r ≃ₗ[ℚ] RationalSingularCohomology (TopCat.of M) r :=
      (singularCohomologyGroupEquivFamily M r).symm.trans
        (singularCohomologyEquivRational (TopCat.of M) r)
    let eUℚ (r : ℕ) : (Fℚ.subsetCochainComplex ℚ (U_K : Set M)).H r ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of U_K) r :=
      (Fℚ.subsetOpensCohomEquiv ℚ U_K r).trans
        ((singularCohomologyGroupEquivFamily U_K r).symm.trans
          (singularCohomologyEquivRational (TopCat.of U_K) r))
    have hMℚ_0 : (Fℚ.cochainComplex ℚ).H 0 ≃ₗ[ℚ] ℚ :=
      (eMℚ 0).trans ((dTop.rationalSingularEquiv 0).trans
        ((eTop.rationalSingularEquiv 0).symm.trans rationalSingularCohomology_punit_zero.{u}))
    have hMℚ_succ (r : ℕ) : Subsingleton ((Fℚ.cochainComplex ℚ).H (r + 1)) := by
      have := rationalSingularCohomology_punit_succ.{u} r
      have := (eTop.rationalSingularEquiv (r + 1)).symm.injective.subsingleton
      have := (dTop.rationalSingularEquiv (r + 1)).injective.subsingleton
      exact (eMℚ (r + 1)).injective.subsingleton
    have hUℚ_sub (r : ℕ) (hr0 : r ≠ 0) (hrT : r ≠ n + 1) :
        Subsingleton ((Fℚ.subsetCochainComplex ℚ (U_K : Set M)).H r) := by
      have := hUK_rat_sub r hr0 hrT
      exact (eUℚ r).injective.subsingleton
    -- `H^0(M, ℚ) → H^0(U_K, ℚ)` is injective (since `U_K` is nonempty) and both have `finrank = 1`:
    have hp0ℚ_bij : Function.Bijective (Sℚ.p.cohom 0) := by
      obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
      let x₀ : E := Pi.single 0 (max B 1 + 1)
      have hx₀ : x₀ ∉ K := fun hmem ↦ by
        have h1 : dist x₀ 0 ≤ B := Metric.mem_closedBall.mp (hB hmem)
        rw [dist_zero_right] at h1
        have h2 : ‖x₀ 0‖ ≤ ‖x₀‖ := norm_le_pi_norm x₀ 0
        have h3 : x₀ 0 = max B 1 + 1 := Pi.single_eq_same 0 _
        rw [h3, Real.norm_of_nonneg (by positivity)] at h2
        linarith [le_max_left B 1]
      -- Constant-1 0-cocycle on `M` generates `H^0(M, ℚ)` and restricts to nonzero on `x₀ ∈ U_K`:
      let c1 : (Fℚ.cochainComplex ℚ).obj 0 := fun _ ↦ 1
      have hc1_d : (Fℚ.cochainComplex ℚ).d 0 c1 = 0 := funext fun _ ↦ by
        change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
        rw [Fin.sum_univ_two]; norm_num
      let oneM : (Fℚ.cochainComplex ℚ).H 0 := (Fℚ.cochainComplex ℚ).mkClass c1 hc1_d
      have hone_ne : Sℚ.p.cohom 0 oneM ≠ 0 := by
        intro h0
        rw [SimpleCochainHom.cohom_mk,
          (Fℚ.subsetCochainComplex ℚ (U_K : Set M)).mkClass_eq_zero_zero] at h0
        let σ₀ : Fℚ.SubsetSimplex (U_K : Set M) 0 :=
          ⟨⟨(TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)).symm
              (ContinuousMap.const _ (ULift.up x₀)),
            trivial⟩, by
            rintro _ ⟨z, rfl⟩
            change x₀ ∉ K
            simpa [Equiv.apply_symm_apply] using hx₀⟩
        have hval := congrFun h0 σ₀
        exact one_ne_zero hval
      -- Show `Module.finrank ℚ H^0(U_K, ℚ) = 1` via `realSingularToSmoothSingular` on `U_K`:
      have hUK_sg0 : Function.Bijective (realSingularToSmoothSingular E U_K 0) := by
        let R : ℝ := Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2) + 1
        have hR_pos : 0 < R := by positivity
        have hKR : ∀ x ∈ K, eucSqNorm x ≤ R ^ 2 := fun x hx ↦ by
          have hnx : ‖x‖ ≤ max B 1 := by
            have h1 : dist x 0 ≤ B := Metric.mem_closedBall.mp (hB hx)
            rw [dist_zero_right] at h1; exact h1.trans (le_max_left B 1)
          have hsq : eucSqNorm x ≤ ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 :=
            (eucSqNorm_le_mul_norm_sq x).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnx 2)
                (Nat.cast_nonneg _))
          have hRle : ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 ≤ R ^ 2 := by
            have hnn : 0 ≤ ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 := by positivity
            have h1 : Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2) ≤ R := by dsimp [R]; linarith
            calc
              ((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2 =
                  (Real.sqrt (((n + 2 : ℕ) : ℝ) * (max B 1) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
              _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          exact hsq.trans hRle
        have h0R : ∀ x ∈ ({0} : Set E), eucSqNorm x ≤ R ^ 2 := by
          rintro _ rfl
          change ∑ _ : Fin (n + 2), ((0 : ℝ) ^ 2) ≤ R ^ 2
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
          exact sq_nonneg R
        let e1 := radialRetractHomotopyEquiv.{u} K hK_comp.isClosed hK_conv h0K R hR_pos hKR
        let e2 := radialRetractHomotopyEquiv.{u} {0} isClosed_singleton (convex_singleton 0)
          (Set.mem_singleton 0) R hR_pos h0R
        have hEq : (⟨{p | p.down ∉ ({0} : Set E)},
            isClosed_singleton.isOpen_compl.preimage continuous_uliftDown⟩ : Opens M) =
            puncturedRn.{u} (n + 2) := by apply Opens.ext; ext p; rfl
        let e3 := opensEqDiffeo (E := E) hEq
        have h3 := (e3.realSingularToSmoothSingular_bijective_iff 0).mpr
          (puncturedRn_singularToSmoothSingular_bijective.{u} (n + 1) 0)
        have h2 := (e2.realSingularToSmoothSingular_bijective_iff 0).mpr h3
        exact (e1.realSingularToSmoothSingular_bijective_iff 0).mp h2
      have hUℚ_fin : Module.Finite ℚ ((Fℚ.subsetCochainComplex ℚ (U_K : Set M)).H 0) := by
        have hC_fin : Module.Finite ℂ
            (Complexification (RationalSingularCohomology (TopCat.of U_K) 0)) :=
          Module.Finite.equiv ((LinearEquiv.ofBijective _ hUK_sg0).trans
            (LinearEquiv.ofBijective (constZeroSmoothCohom E U_K) hUK_0).symm).symm
        have hQ_fin : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U_K) 0) :=
          module_finite_of_complexification_finite_rat hC_fin
        exact Module.Finite.equiv (eUℚ 0).symm
      have hMℚ_fin : Module.Finite ℚ ((Fℚ.cochainComplex ℚ).H 0) :=
        Module.Finite.equiv hMℚ_0.symm
      have hrankU : Module.finrank ℚ ((Fℚ.subsetCochainComplex ℚ (U_K : Set M)).H 0) = 1 := by
        have hrankC : Module.finrank ℂ
            (Complexification (RationalSingularCohomology (TopCat.of U_K) 0)) = 1 := by
          have eC := (LinearEquiv.ofBijective _ hUK_sg0).trans
            (LinearEquiv.ofBijective (constZeroSmoothCohom E U_K) hUK_0).symm
          exact eC.finrank_eq.trans (Module.finrank_self ℂ)
        have hQ_fin : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U_K) 0) :=
          Module.Finite.equiv (eUℚ 0)
        -- Use `Module.Basis` of `H^0(U_K, ℚ)` to equate `finrank ℚ` and `finrank ℂ`:
        let bQ := Module.finBasis ℚ (RationalSingularCohomology (TopCat.of U_K) 0)
        let bC :
            Module.Basis (Fin (Module.finrank ℚ (RationalSingularCohomology (TopCat.of U_K) 0)))
              ℂ (Complexification (RationalSingularCohomology (TopCat.of U_K) 0)) :=
          bQ.baseChange ℂ
        have hfin_eq : Module.finrank ℂ
            (Complexification (RationalSingularCohomology (TopCat.of U_K) 0)) =
            Module.finrank ℚ (RationalSingularCohomology (TopCat.of U_K) 0) := by
          rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]
        rw [(eUℚ 0).finrank_eq, ← hfin_eq, hrankC]
      have hrankM : Module.finrank ℚ ((Fℚ.cochainComplex ℚ).H 0) = 1 :=
        hMℚ_0.finrank_eq.trans (Module.finrank_self ℚ)
      have hinj : Function.Injective (Sℚ.p.cohom 0) := by
        intro a b hab
        have hdiff : Sℚ.p.cohom 0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
        -- Since `oneM ≠ 0` and `finrank = 1`, `a - b = q • oneM` for some `q : ℚ`:
        have honeM_ne : oneM ≠ 0 := fun h ↦ hone_ne (by rw [h, map_zero])
        let q : ℚ := hMℚ_0 (a - b) / hMℚ_0 oneM
        have hq : a - b = q • oneM := by
          apply hMℚ_0.injective
          rw [map_smul, smul_eq_mul]
          have hne : hMℚ_0 oneM ≠ 0 :=
            fun h ↦ honeM_ne (hMℚ_0.injective (h.trans (map_zero _).symm))
          exact (div_mul_cancel₀ _ hne).symm
        rw [hq, map_smul] at hdiff
        rcases smul_eq_zero.mp hdiff with hq0 | hbad
        · rw [hq0, zero_smul] at hq; exact sub_eq_zero.mp hq
        · exact (hone_ne hbad).elim
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hrankM.trans hrankU.symm)).mp hinj⟩
    have hsubU : Subsingleton (Fℚ.RelativeCohomology ℚ (U_K : Set M) k) := by
      cases k with
      | zero =>
        refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
        have hi_inj : Function.Injective (Sℚ.i.cohom 0) := by
          intro a b hab
          have h0 : Sℚ.i.cohom 0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have hsub : a - b = 0 := by
            obtain ⟨⟨φ, hφ⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
            rw [← heq] at h0
            have h0d : (Fℚ.cochainComplex ℚ).d 0 (Sℚ.i.f 0 φ) = 0 := by
              rw [Sℚ.i.comm, show (Fℚ.relativeCochainComplex ℚ (U_K : Set M)).d 0 φ = 0 from hφ,
                map_zero]
            have h0' : (Fℚ.cochainComplex ℚ).mkClass (Sℚ.i.f 0 φ) h0d = 0 := h0
            rw [(Fℚ.cochainComplex ℚ).mkClass_eq_zero_zero] at h0'
            have hφ0 : φ = 0 := Sℚ.i_inj 0 (h0'.trans (map_zero _).symm)
            rw [← heq]
            change (Submodule.Quotient.mk ⟨φ, hφ⟩ : Fℚ.RelativeCohomology ℚ (U_K : Set M) 0) = 0
            rw [Submodule.Quotient.mk_eq_zero]; exact Subtype.ext hφ0
          exact sub_eq_zero.mp hsub
        apply hi_inj; rw [map_zero]; apply hp0ℚ_bij.1; rw [map_zero]
        exact (Sℚ.exact_i_p 0 (Sℚ.i.cohom 0 x)).mpr ⟨x, rfl⟩
      | succ k' =>
        cases k' with
        | zero =>
          have := hMℚ_succ 0
          refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
          obtain ⟨y, hy⟩ := (Sℚ.exact_δ_i 0 x).mp (Subsingleton.elim _ _)
          obtain ⟨z, hz⟩ := hp0ℚ_bij.2 y
          rw [← hy, ← hz]
          exact (Sℚ.exact_p_δ 0 (Sℚ.p.cohom 0 z)).mpr ⟨z, rfl⟩
        | succ m =>
          have := hMℚ_succ m
          have := hMℚ_succ (m + 1)
          have := hUℚ_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
          exact subsingleton_of_exact (Sℚ.exact_δ_i (m + 1))
    exact (Fℚ.relativeCast ℚ hU_K_eq.symm k).injective.subsingleton
  exact ⟨hSm_sub, hRat_sub, hSm_top⟩

/-- For two compact convex sets `K₁ ⊆ K₂ ⊆ Fin m → ℝ` containing `0`, the relative transition map
`H^k(ℝ^m, K₁ᶜ) → H^k(ℝ^m, K₂ᶜ)` is BIJECTIVE in every degree `k` (for BOTH `ℚ`-singular and
`ℂ`-smooth-singular)! -/
private lemma euc_relativeMono_bijective {m : ℕ}
    {K₁ K₂ : Set (Fin m → ℝ)} (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁)
    (h0K₁ : (0 : Fin m → ℝ) ∈ K₁)
    (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂) (hK₁₂ : K₁ ⊆ K₂) (k : ℕ) :
    let E := Fin m → ℝ
    let M := ULift.{u} E
    let K₁_ul : Set M := ULift.up '' K₁
    let K₂_ul : Set M := ULift.up '' K₂
    have hsub : K₂_ulᶜ ⊆ K₁_ulᶜ := Set.compl_subset_compl.mpr (Set.image_mono hK₁₂)
    Function.Bijective ((smoothSimplexFamily E M).relativeMono ℂ hsub k) ∧
    Function.Bijective ((contSimplexFamily M).relativeMono ℚ hsub k) := by
  intro E M K₁_ul K₂_ul hsub
  obtain ⟨hSm_incl, hRat_incl⟩ :=
    complConvex_inclusion_bijective.{u} hK₁_comp hK₁_conv h0K₁ hK₂_comp hK₂_conv hK₁₂
  let U₁ : Opens M :=
    ⟨{p | p.down ∉ K₁}, hK₁_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
  let U₂ : Opens M :=
    ⟨{p | p.down ∉ K₂}, hK₂_comp.isClosed.isOpen_compl.preimage continuous_uliftDown⟩
  have hU₁_eq : (U₁ : Set M) = K₁_ulᶜ := by
    ext ⟨x⟩
    simp only [Set.mem_compl_iff, Set.mem_image, K₁_ul, U₁]
    exact ⟨fun hx ⟨y, hy, hyx⟩ ↦ hx ((congrArg ULift.down hyx) ▸ hy), fun h hx ↦ h ⟨x, hx, rfl⟩⟩
  have hU₂_eq : (U₂ : Set M) = K₂_ulᶜ := by
    ext ⟨x⟩
    simp only [Set.mem_compl_iff, Set.mem_image, K₂_ul, U₂]
    exact ⟨fun hx ⟨y, hy, hyx⟩ ↦ hx ((congrArg ULift.down hyx) ▸ hy), fun h hx ↦ h ⟨x, hx, rfl⟩⟩
  let incl : RealSmoothMap E E U₂ U₁ :=
    RealSmoothMap.ofULiftOpen id (fun p h1 ↦ p.prop (hK₁₂ h1)) contDiff_id.contDiffOn
  let mkSubsetCast : ∀ (K : Type) [Field K] (F : SimplexFamily M) {A₁ A₂ : Set M} (h : A₁ = A₂)
      (r : ℕ), (F.subsetCochainComplex K A₁).H r ≃ₗ[K] (F.subsetCochainComplex K A₂).H r := by
    intro K _ F A₁ A₂ h r
    subst h
    exact LinearEquiv.refl K _
  constructor
  · let F := smoothSimplexFamily E M
    let fId : SimplexFamilyMap F F := SimplexFamilyMap.ofRealSmooth (RealSmoothMap.id E M)
    have hmaps : Set.MapsTo fId.toFun K₂_ulᶜ K₁_ulᶜ := fun _ hx ↦ hsub hx
    have hEq_rel : (fId.pullbackRelativeHom ℂ hmaps).cohom k = F.relativeMono ℂ hsub k := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    rw [← hEq_rel]
    refine fId.relativePair_homotopy_bijective ℂ hmaps (fun r ↦ ?_) (fun r ↦ ?_) k
    · have hid : (fId.pullbackCochainHom ℂ).cohom r = LinearMap.id := by
        apply LinearMap.ext; intro x
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl
      rw [hid]; exact Function.bijective_id
    · let e1 := (F.subsetOpensCohomEquiv ℂ U₁ r).trans
        ((smoothRestrictOpensCohomEquiv U₁ r).trans
          (realSmoothSingularCohomologyEquivFamily E U₁ r).symm)
      let e2 := (F.subsetOpensCohomEquiv ℂ U₂ r).trans
        ((smoothRestrictOpensCohomEquiv U₂ r).trans
          (realSmoothSingularCohomologyEquivFamily E U₂ r).symm)
      let c1 := mkSubsetCast ℂ F hU₁_eq.symm r
      let c2 := mkSubsetCast ℂ F hU₂_eq.symm r
      have hcomm :
          e2.toLinearMap.comp (c2.toLinearMap.comp ((fId.pullbackSubsetHom ℂ hmaps).cohom r)) =
            (realSmoothSingularCohomologyPullback incl r).comp
              (e1.toLinearMap.comp c1.toLinearMap) := by
        have hgen : ∀ (A₁ A₂ : Set M) (h1 : A₁ = (U₁ : Set M)) (h2 : A₂ = (U₂ : Set M))
            (hm : Set.MapsTo fId.toFun A₂ A₁),
            e2.toLinearMap.comp ((mkSubsetCast ℂ F h2 r).toLinearMap.comp
                ((fId.pullbackSubsetHom ℂ hm).cohom r)) =
              (realSmoothSingularCohomologyPullback incl r).comp
                (e1.toLinearMap.comp (mkSubsetCast ℂ F h1 r).toLinearMap) := by
          rintro _ _ rfl rfl hm
          apply LinearMap.ext; intro x
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl
        exact hgen K₁_ulᶜ K₂_ulᶜ hU₁_eq.symm hU₂_eq.symm hmaps
      have hEq_fun : (fId.pullbackSubsetHom ℂ hmaps).cohom r =
          (c2.symm.toLinearMap.comp e2.symm.toLinearMap).comp
            ((realSmoothSingularCohomologyPullback incl r).comp
              (e1.toLinearMap.comp c1.toLinearMap)) := by
        apply LinearMap.ext; intro x
        have h := LinearMap.congr_fun hcomm x
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h ⊢
        rw [← h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      rw [hEq_fun]
      exact (c2.symm.bijective.comp e2.symm.bijective).comp
        ((hSm_incl r).comp (e1.bijective.comp c1.bijective))
  · let F := contSimplexFamily M
    let fId : SimplexFamilyMap F F := SimplexFamilyMap.ofContinuous id continuous_id
    have hmaps : Set.MapsTo fId.toFun K₂_ulᶜ K₁_ulᶜ := fun _ hx ↦ hsub hx
    have hEq_rel : (fId.pullbackRelativeHom ℚ hmaps).cohom k = F.relativeMono ℚ hsub k := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    rw [← hEq_rel]
    refine fId.relativePair_homotopy_bijective ℚ hmaps (fun r ↦ ?_) (fun r ↦ ?_) k
    · have hid : (fId.pullbackCochainHom ℚ).cohom r = LinearMap.id := by
        apply LinearMap.ext; intro x
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl
      rw [hid]; exact Function.bijective_id
    · let e1 := (F.subsetOpensCohomEquiv ℚ U₁ r).trans
        ((singularCohomologyGroupEquivFamily U₁ r).symm.trans
          (singularCohomologyEquivRational (TopCat.of U₁) r))
      let e2 := (F.subsetOpensCohomEquiv ℚ U₂ r).trans
        ((singularCohomologyGroupEquivFamily U₂ r).symm.trans
          (singularCohomologyEquivRational (TopCat.of U₂) r))
      let c1 := mkSubsetCast ℚ F hU₁_eq.symm r
      let c2 := mkSubsetCast ℚ F hU₂_eq.symm r
      have hcomm :
          e2.toLinearMap.comp (c2.toLinearMap.comp ((fId.pullbackSubsetHom ℚ hmaps).cohom r)) =
            (singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) r).comp
              (e1.toLinearMap.comp c1.toLinearMap) := by
        have hgen : ∀ (A₁ A₂ : Set M) (h1 : A₁ = (U₁ : Set M)) (h2 : A₂ = (U₂ : Set M))
            (hm : Set.MapsTo fId.toFun A₂ A₁),
            e2.toLinearMap.comp ((mkSubsetCast ℚ F h2 r).toLinearMap.comp
                ((fId.pullbackSubsetHom ℚ hm).cohom r)) =
              (singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) r).comp
                (e1.toLinearMap.comp (mkSubsetCast ℚ F h1 r).toLinearMap) := by
          rintro _ _ rfl rfl hm
          apply LinearMap.ext; intro x
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          let q1 : SingularCohomologyGroup (TopCat.of U₁) r :=
            (singularCohomologyGroupEquivFamily U₁ r).symm
              ((F.subsetOpensCohomEquiv ℚ U₁ r) (Submodule.Quotient.mk z))
          let q2 : SingularCohomologyGroup (TopCat.of U₂) r :=
            (singularCohomologyGroupEquivFamily U₂ r).symm
              ((F.subsetOpensCohomEquiv ℚ U₂ r)
                ((fId.pullbackSubsetHom ℚ hm).cohom r (Submodule.Quotient.mk z)))
          have hq : singularCohomologyGroupPullback
              (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) r q1 = q2 := rfl
          change singularCohomologyEquivRational (TopCat.of U₂) r q2 =
            singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) r
              (singularCohomologyEquivRational (TopCat.of U₁) r q1)
          rw [← hq, singularCohomologyEquivRational_pullback]
        exact hgen K₁_ulᶜ K₂_ulᶜ hU₁_eq.symm hU₂_eq.symm hmaps
      have hEq_fun : (fId.pullbackSubsetHom ℚ hmaps).cohom r =
          (c2.symm.toLinearMap.comp e2.symm.toLinearMap).comp
            ((singularCohomologyPullback (TopCat.ofHom ⟨incl.toFun, incl.continuous⟩) r).comp
              (e1.toLinearMap.comp c1.toLinearMap)) := by
        apply LinearMap.ext; intro x
        have h := LinearMap.congr_fun hcomm x
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h ⊢
        rw [← h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      rw [hEq_fun]
      exact (c2.symm.bijective.comp e2.symm.bijective).comp
        ((hRat_incl r).comp (e1.bijective.comp c1.bijective))

/-- Every closed `L∞`-ball `Metric.closedBall x r` (`r > 0`) in `Fin m → ℝ` is contained in the
convex hull of its `2^m` hypercube corners (which all lie inside `Metric.closedBall x r`). -/
private lemma closedBall_subset_convexHull_corners {m : ℕ} (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    let corners : (Fin m → Bool) → (Fin m → ℝ) :=
      fun b i ↦ if b i then x i + r else x i - r
    (∀ b, corners b ∈ Metric.closedBall x r) ∧
      Metric.closedBall x r ⊆ convexHull ℝ (Set.range corners) := by
  intro corners
  have hmem : ∀ b, corners b ∈ Metric.closedBall x r := fun b ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    change ‖corners b i - x i‖ ≤ r
    dsimp only [corners]
    cases b i <;> simp [abs_of_pos hr]
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le] at hy
  let t : Fin m → ℝ := fun i ↦ (y i - (x i - r)) / (2 * r)
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ by
    have h1 : |y i - x i| ≤ r := by simpa [Real.norm_eq_abs] using hy i
    have h2 : -r ≤ y i - x i := (abs_le.mp h1).1
    exact div_nonneg (by linarith) (by positivity)
  have ht1 : ∀ i, t i ≤ 1 := fun i ↦ by
    have h1 : |y i - x i| ≤ r := by simpa [Real.norm_eq_abs] using hy i
    have h2 : y i - x i ≤ r := (abs_le.mp h1).2
    rw [div_le_one (by positivity)]; linarith
  have hcomb : ∀ i, (1 - t i) * (x i - r) + t i * (x i + r) = y i := fun i ↦ by
    dsimp only [t]; field_simp [hr.ne']; ring
  let w : (Fin m → Bool) → ℝ := fun b ↦ ∏ i : Fin m, if b i then t i else 1 - t i
  have hw_nn : ∀ b ∈ (Finset.univ : Finset (Fin m → Bool)), 0 ≤ w b := fun b _ ↦
    Finset.prod_nonneg fun i _ ↦ by
      cases b i
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [ht1 i]
      · simp only [↓reduceIte]; exact ht0 i
  have hw_sum : ∑ b ∈ (Finset.univ : Finset (Fin m → Bool)), w b = 1 := by
    have h := Fintype.prod_sum (fun (i : Fin m) (c : Bool) ↦ if c then t i else 1 - t i)
    rw [← h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]; simp
  have hcm_eq : (Finset.univ : Finset (Fin m → Bool)).centerMass w corners = y := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let g : Fin m → Bool → ℝ := fun i c ↦
      (if c then t i else 1 - t i) * (if i = j then (if c then x j + r else x j - r) else 1)
    have hterm : ∀ b : Fin m → Bool, w b * corners b j = ∏ i : Fin m, g i (b i) := fun b ↦ by
      dsimp only [g, w]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite_eq' Finset.univ j (fun i ↦ if b i then x j + r else x j - r)]
      simp [corners]
    simp_rw [hterm]
    rw [← Fintype.prod_sum g]
    have hprod_j : ∀ i : Fin m, (∑ c : Bool, g i c) = if i = j then y j else 1 := fun i ↦ by
      rw [Fintype.sum_bool]
      by_cases hij : i = j
      · subst hij; simp only [g, ↓reduceIte, Bool.false_eq_true]; linarith [hcomb i]
      · simp only [g, hij, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [hprod_j]
    rw [Finset.prod_ite_eq' Finset.univ j (fun _ ↦ y j)]
    simp
  rw [← hcm_eq]
  exact Finset.centerMass_mem_convexHull _ hw_nn (by linarith) fun b _ ↦ Set.mem_range_self b

/-- Every compact subset `C` of an open convex set `Ω ⊆ Fin m → ℝ` containing `0` is contained in a
compact convex subset `K ⊆ Ω` containing `0`. -/
private lemma exists_compact_convex_superset {m : ℕ} {Ω : Set (Fin m → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (h0Ω : (0 : Fin m → ℝ) ∈ Ω)
    {C : Set (Fin m → ℝ)} (hC_comp : IsCompact C) (hC_sub : C ⊆ Ω) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧ Convex ℝ K ∧ (0 : Fin m → ℝ) ∈ K ∧ C ⊆ K ∧ K ⊆ Ω := by
  classical
  have hball : ∀ x ∈ C, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ω := fun x hx ↦ by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ_open x (hC_sub hx)
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith
  choose r hr_pos hr_sub using fun x : C ↦ hball x.val x.prop
  obtain ⟨T, hT⟩ := hC_comp.elim_finite_subcover
    (fun x : C ↦ Metric.ball x.val (r x))
    (fun x ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
  let corners (x : C) : (Fin m → Bool) → (Fin m → ℝ) :=
    fun b i ↦ if b i then x.val i + r x else x.val i - r x
  let S : Set (Fin m → ℝ) := ({0} : Set (Fin m → ℝ)) ∪ ⋃ x ∈ T, Set.range (corners x)
  have hS_fin : S.Finite :=
    (Set.finite_singleton 0).union (T.finite_toSet.biUnion fun x _ ↦ Set.finite_range (corners x))
  have hS_sub : S ⊆ Ω := by
    intro y hy
    rcases hy with rfl | hyU
    · exact h0Ω
    · rw [Set.mem_iUnion₂] at hyU
      obtain ⟨x, _, b, rfl⟩ := hyU
      exact hr_sub x ((closedBall_subset_convexHull_corners x.val (hr_pos x)).1 b)
  refine ⟨convexHull ℝ S, Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS_fin, convex_convexHull ℝ S,
    subset_convexHull ℝ S (Or.inl rfl), fun y hy ↦ ?_, convexHull_min hS_sub hΩ_conv⟩
  obtain ⟨x, hxT, hyB⟩ := Set.mem_iUnion₂.mp (hT hy)
  have hyCH : y ∈ convexHull ℝ (Set.range (corners x)) :=
    (closedBall_subset_convexHull_corners x.val (hr_pos x)).2 (Metric.ball_subset_closedBall hyB)
  exact convexHull_mono (fun z hz ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxT, hz⟩)) hyCH

/-- Mutual-inverse `SimplexFamilyMap`s induce a `LinearEquiv` on relative cohomology! -/
private def SimplexFamilyMap.relativeEquivOfInv {M₁ M₂ : Type u} [TopologicalSpace M₁]
    [TopologicalSpace M₂] {F₁ : SimplexFamily M₁} {F₂ : SimplexFamily M₂}
    (K : Type*) [Field K]
    (f : SimplexFamilyMap F₁ F₂) (g : SimplexFamilyMap F₂ F₁)
    (hgf : ∀ x, g.toFun (f.toFun x) = x) (hfg : ∀ y, f.toFun (g.toFun y) = y)
    {A₁ : Set M₁} {A₂ : Set M₂}
    (hfA : Set.MapsTo f.toFun A₁ A₂) (hgA : Set.MapsTo g.toFun A₂ A₁) (k : ℕ) :
    F₂.RelativeCohomology K A₂ k ≃ₗ[K] F₁.RelativeCohomology K A₁ k :=
  LinearEquiv.ofLinearMap
    ((f.pullbackRelativeHom K hfA).cohom k)
    ((g.pullbackRelativeHom K hgA).cohom k)
    (by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      change z.val.val (g.mapSimplex (f.mapSimplex σ)) = z.val.val σ
      apply congrArg z.val.val; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋k⦌)).injective
      ext t; exact hgf _)
    (by
      apply LinearMap.ext; intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      change z.val.val (f.mapSimplex (g.mapSimplex σ)) = z.val.val σ
      apply congrArg z.val.val; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋k⦌)).injective
      ext t; exact hfg _)

/-- A real-`C^∞`-compatible chart on a complex `d`-manifold `M` (closed under restriction to open
submanifolds `V : Opens M`). -/
def IsSmoothChart (d : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    (c : OpenPartialHomeomorph M (Fin d → ℂ)) : Prop :=
  ∀ e ∈ atlas (Fin d → ℂ) M,
    ContDiffOn ℝ ∞ (c.symm.trans e) (c.symm.trans e).source ∧
    ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source

private lemma isSmoothChart_of_mem_atlas {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {c : OpenPartialHomeomorph M (Fin d → ℂ)} (hc : c ∈ atlas (Fin d → ℂ) M) :
    IsSmoothChart d c := by
  let _ := isManifold_real_infty d M
  intro e he
  exact ⟨realChartTransition_contDiffOn hc he, realChartTransition_contDiffOn he hc⟩

/-- Compact subset of a chart-convex open `W ⊆ c.source` corresponding to `K_E ⊆ Ω_R`. -/
private def chartConvexCompactSet {d : ℕ} {M : Type u} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M (Fin d → ℂ)) (W : Opens M) (z₀ : M)
    (K_E : Set (Fin (2 * d) → ℝ)) : Set W :=
  { p | (realCoordEquiv d).symm (c p.val - c z₀) ∈ K_E }

private lemma isCompact_chartConvexCompactSet {d : ℕ} {M : Type u} [TopologicalSpace M]
    {c : OpenPartialHomeomorph M (Fin d → ℂ)} {W : Opens M} (hW_sub : (W : Set M) ⊆ c.source)
    {z₀ : M} {K_E : Set (Fin (2 * d) → ℝ)} (hK_comp : IsCompact K_E)
    (hK_sub : ∀ x ∈ K_E, c z₀ + realCoordEquiv d x ∈ c.target ∩ c.symm ⁻¹' (W : Set M)) :
    IsCompact (chartConvexCompactSet c W z₀ K_E) := by
  let g : (Fin (2 * d) → ℝ) → M := fun x ↦ c.symm (c z₀ + realCoordEquiv d x)
  have hg_cont : ContinuousOn g K_E :=
    c.continuousOn_symm.comp (continuous_const.add (realCoordEquiv d).continuous).continuousOn
      fun x hx ↦ (hK_sub x hx).1
  have himg_comp : IsCompact (g '' K_E) := hK_comp.image_of_continuousOn hg_cont
  have himg_eq : (Subtype.val : W → M) '' chartConvexCompactSet c W z₀ K_E = g '' K_E := by
    ext m; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(realCoordEquiv d).symm (c p.val - c z₀), hp, ?_⟩
      change c.symm (c z₀ + realCoordEquiv d ((realCoordEquiv d).symm (c p.val - c z₀))) = p.val
      rw [(realCoordEquiv d).apply_symm_apply, add_sub_cancel, c.left_inv (hW_sub p.prop)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨g x, (hK_sub x hx).2⟩, ?_, rfl⟩
      change (realCoordEquiv d).symm (c (c.symm (c z₀ + realCoordEquiv d x)) - c z₀) ∈ K_E
      rw [c.right_inv (hK_sub x hx).1, add_sub_cancel_left, (realCoordEquiv d).symm_apply_apply]
      exact hx
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert himg_comp using 1

/-- **Section 1b — Compactly Supported Cohomology of Any Chart-Convex Nonempty Open `W ⊆ M`**:
On ANY Hausdorff complex `d`-manifold `M` and ANY nonempty open `W ⊆ c.source` whose chart image
is convex (`z₀ ∈ W`), for ANY compact convex `K₀_E ⊆ Ω_R` containing `0`:
1. `H^k_c(W, ℚ) = 0` and `H^k_{c,sm}(W, ℂ) = 0` for all `k ≠ 2 * d`;
2. `relativeToCompact K₀_W` is **bijective** in degree `2 * d` for BOTH `ℚ`-singular and
   `ℂ`-smooth-singular cohomology;
3. `H^{2d}_{sm}(W, K₀_Wᶜ) ≃ₗ[ℂ] ℂ` (1-dimensional)! -/
private theorem chartConvex_compactCohom_props {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    {c : OpenPartialHomeomorph M (Fin d → ℂ)} (hc : IsSmoothChart d c)
    (W : Opens M) (hW_sub : (W : Set M) ⊆ c.source)
    (hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)))
    {z₀ : M} (hz₀ : z₀ ∈ W)
    {K₀_E : Set (Fin (2 * d) → ℝ)} (hK₀_comp : IsCompact K₀_E) (hK₀_conv : Convex ℝ K₀_E)
    (h0K₀ : (0 : Fin (2 * d) → ℝ) ∈ K₀_E)
    (hK₀_sub : ∀ x ∈ K₀_E, c z₀ + realCoordEquiv d x ∈ c.target ∩ c.symm ⁻¹' (W : Set M)) :
    letI := isManifold_real_infty d M
    let K₀_W := chartConvexCompactSet c W z₀ K₀_E
    have hK₀_W : IsCompact K₀_W := isCompact_chartConvexCompactSet hW_sub hK₀_comp hK₀_sub
    (∀ k, k ≠ 2 * d → Subsingleton (RationalCompactCohomology W k)) ∧
    (∀ k, k ≠ 2 * d → Subsingleton (RealSmoothCompactCohomology (Fin d → ℂ) W k)) ∧
    Function.Bijective ((contSimplexFamily W).relativeToCompact ℚ hK₀_W (2 * d)) ∧
    Function.Bijective ((smoothSimplexFamily (Fin d → ℂ) W).relativeToCompact ℂ hK₀_W (2 * d)) ∧
    Nonempty ((smoothSimplexFamily (Fin d → ℂ) W).RelativeCohomology ℂ K₀_Wᶜ (2 * d) ≃ₗ[ℂ] ℂ) := by
  let _ := isManifold_real_infty d M
  intro K₀_W hK₀_W
  cases d with
  | zero =>
    -- Case `d = 0`: `W` is a singleton (`Unique W`, hence `CompactSpace W`) and `K₀_W = Set.univ`!
    have hsubW : Subsingleton W := ⟨fun a b ↦ Subtype.ext (c.injOn (hW_sub a.prop) (hW_sub b.prop)
      (Subsingleton.elim (c a.val) (c b.val)))⟩
    have : Unique W := ⟨⟨⟨z₀, hz₀⟩⟩, fun a ↦ Subsingleton.elim a _⟩
    have hK₀_univ : K₀_W = Set.univ := by
      ext p; simp only [Set.mem_univ, iff_true]
      change (realCoordEquiv 0).symm (c p.val - c z₀) ∈ K₀_E
      have h0eq : (realCoordEquiv 0).symm (c p.val - c z₀) = (0 : Fin (2 * 0) → ℝ) :=
        funext fun i ↦ Fin.elim0 i
      rwa [h0eq]
    let eW_pt : RealSmoothHomotopyEquiv (Fin 0 → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1} :=
      { toFun := RealSmoothMap.const PUnit.unit
        invFun := RealSmoothMap.const ⟨z₀, hz₀⟩
        left_inv :=
          { homotopy :=
              letI := realProdChartedSpace ℝ (Fin 0 → ℂ) ℝ W
              letI := isManifold_real_prod ℝ (Fin 0 → ℂ) ℝ W
              RealSmoothMap.const ⟨z₀, hz₀⟩
            map_zero := fun _ ↦ rfl
            map_one := fun _ ↦ Subsingleton.elim _ _ }
        right_inv :=
          { homotopy :=
              letI := realProdChartedSpace ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
              letI := isManifold_real_prod ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
              RealSmoothMap.const PUnit.unit
            map_zero := fun _ ↦ rfl
            map_one := fun _ ↦ rfl } }
    have hRat_sub : ∀ k, k ≠ 0 → Subsingleton (RationalCompactCohomology W k) := fun k hk ↦ by
      cases k with
      | zero => exact (hk rfl).elim
      | succ k' =>
        have := rationalSingularCohomology_punit_succ.{u} k'
        have := (eW_pt.rationalSingularEquiv (k' + 1)).symm.injective.subsingleton
        exact (rationalCompactCohomologyEquivOfCompact W (k' + 1)).injective.subsingleton
    have hSm_sub : ∀ k, k ≠ 0 → Subsingleton (RealSmoothCompactCohomology (Fin 0 → ℂ) W k) :=
      fun k hk ↦ by
        cases k with
        | zero => exact (hk rfl).elim
        | succ k' =>
          have := realSmoothSingularCohomology_punit_succ.{u} k'
          have := (eW_pt.smoothSingularEquiv (k' + 1)).symm.injective.subsingleton
          exact (realSmoothCompactCohomologyEquivOfCompact (Fin 0 → ℂ) W
            (k' + 1)).injective.subsingleton
    -- On `CompactSpace W` with `K₀_W = Set.univ`, `relativeToCompact` is bijective in degree `0`:
    have hbij_gen : ∀ (K : Type) [Field K] (F : SimplexFamily W),
        Function.Bijective (F.relativeToCompact K hK₀_W 0) := fun K _ F ↦ by
      have hsurj : Function.Surjective (F.relativeToCompact K hK₀_W 0) := fun x ↦ by
        obtain ⟨C, hC, y, rfl⟩ := F.exists_compact_representative K 0 x
        have hsub : C ⊆ K₀_W := by rw [hK₀_univ]; exact Set.subset_univ C
        exact ⟨F.relativeMono K (Set.compl_subset_compl.mpr hsub) 0 y,
          F.relativeToCompact_comp_mono K hC hK₀_W hsub 0 y⟩
      have hinj : Function.Injective (F.relativeToCompact K hK₀_W 0) := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨C, hC, hK_sub_C, h0⟩ := (F.relativeToCompact_eq_zero_iff K hK₀_W 0 y).mp hy
        have hEqC : C = K₀_W := Set.Subset.antisymm (hK₀_univ ▸ Set.subset_univ C) hK_sub_C
        subst hEqC
        have hid : F.relativeMono K (Set.compl_subset_compl.mpr hK_sub_C) 0 y = y := by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
        exact hid.symm.trans h0
      exact ⟨hinj, hsurj⟩
    have hSm_top : Nonempty
        ((smoothSimplexFamily (Fin 0 → ℂ) W).RelativeCohomology ℂ K₀_Wᶜ 0 ≃ₗ[ℂ] ℂ) := by
      have e1 := LinearEquiv.ofBijective _ (hbij_gen ℂ (smoothSimplexFamily (Fin 0 → ℂ) W))
      have e2 := realSmoothCompactCohomologyEquivOfCompact (Fin 0 → ℂ) W 0
      have e3 := (eW_pt.smoothSingularEquiv 0).symm
      have e4 := (LinearEquiv.ofBijective _ constZeroSmoothCohom_punit_bijective.{u}).symm
      exact ⟨e1.trans (e2.trans (e3.trans e4))⟩
    exact ⟨hRat_sub, hSm_sub, hbij_gen ℚ (contSimplexFamily W),
      hbij_gen ℂ (smoothSimplexFamily (Fin 0 → ℂ) W), hSm_top⟩
  | succ d' =>
    -- Case `d = d' + 1`, so `2 * d = 2 * d' + 2`!
    let m : ℕ := 2 * (d' + 1)
    let E_R := Fin m → ℝ
    let M_E := ULift.{u} E_R
    let Ω_R : Set E_R :=
      { x | c z₀ + realCoordEquiv (d' + 1) x ∈ c.target ∩ c.symm ⁻¹' (W : Set M) }
    have hΩ_open : IsOpen Ω_R :=
      (c.isOpen_inter_preimage_symm W.isOpen).preimage
        (continuous_const.add (realCoordEquiv (d' + 1)).continuous)
    have hΩ_conv : Convex ℝ Ω_R := by
      intro x hx y hy a b ha hb hab
      change c z₀ + realCoordEquiv (d' + 1) (a • x + b • y) ∈ c.target ∩ c.symm ⁻¹' (W : Set M)
      have hlin : c z₀ + realCoordEquiv (d' + 1) (a • x + b • y) =
          a • (c z₀ + realCoordEquiv (d' + 1) x) + b • (c z₀ + realCoordEquiv (d' + 1) y) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        have h1 : a • c z₀ + b • c z₀ = c z₀ := by rw [← add_smul, hab, one_smul]
        abel_nf; rw [← add_smul, hab, one_smul]; abel
      rw [hlin]
      exact hconv hx hy ha hb hab
    have h0Ω : (0 : E_R) ∈ Ω_R := by
      change c z₀ + realCoordEquiv (d' + 1) 0 ∈ c.target ∩ c.symm ⁻¹' (W : Set M)
      rw [map_zero, add_zero]
      exact ⟨c.map_source (hW_sub hz₀), by
        change c.symm (c z₀) ∈ W; rw [c.left_inv (hW_sub hz₀)]; exact hz₀⟩
    let Ω_ul : Opens M_E := ⟨ULift.down ⁻¹' Ω_R, hΩ_open.preimage continuous_uliftDown⟩
    -- Build mutually inverse `RealSmoothMap`s `fwdW : W → Ω_ul` and `bwdW : Ω_ul → W`:
    have hfwd_mem : ∀ p : W, ULift.up ((realCoordEquiv (d' + 1)).symm (c p.val - c z₀)) ∈ Ω_ul :=
      fun p ↦ by
        dsimp only [Ω_ul, Ω_R]
        change c z₀ + realCoordEquiv (d' + 1) ((realCoordEquiv (d' + 1)).symm (c p.val - c z₀)) ∈
          c.target ∩ c.symm ⁻¹' (W : Set M)
        rw [(realCoordEquiv (d' + 1)).apply_symm_apply, add_sub_cancel]
        exact ⟨c.map_source (hW_sub p.prop), by
          change c.symm (c p.val) ∈ W; rw [c.left_inv (hW_sub p.prop)]; exact p.prop⟩
    let fwdW : RealSmoothMap (Fin (d' + 1) → ℂ) E_R W Ω_ul :=
      RealSmoothMap.ofLocalChart
        (fun p ↦ ⟨ULift.up ((realCoordEquiv (d' + 1)).symm (c p.val - c z₀)), hfwd_mem p⟩)
        (Continuous.subtype_mk
          (continuous_uliftUp.comp ((realCoordEquiv (d' + 1)).symm.continuous.comp
            ((c.continuousOn_toFun.comp_continuous continuous_subtypeVal
              (fun p ↦ hW_sub p.prop)).sub continuous_const)))
          hfwd_mem)
        fun p ↦ by
          let q : Ω_ul := ⟨ULift.up ((realCoordEquiv (d' + 1)).symm (c p.val - c z₀)), hfwd_mem p⟩
          let eM := chartAt (Fin (d' + 1) → ℂ) p.val
          let e₁ := chartAt (Fin (d' + 1) → ℂ) p
          let e₂ := chartAt E_R q
          refine ⟨e₁, chart_mem_atlas _ p, e₂, chart_mem_atlas _ q,
            mem_chart_source _ p, mem_chart_source _ q, ?_⟩
          have hmem : e₁ p ∈ (eM.symm.trans c).source :=
            ⟨eM.map_source (mem_chart_source _ p.val), by
              change eM.symm (eM p.val) ∈ c.source
              rw [eM.left_inv (mem_chart_source _ p.val)]; exact hW_sub p.prop⟩
          have hev : (e₂ ∘ (fun z : W ↦ (⟨ULift.up ((realCoordEquiv (d' + 1)).symm
              (c z.val - c z₀)), hfwd_mem z⟩ : Ω_ul)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)]
              (fun u ↦ (realCoordEquiv (d' + 1)).symm ((eM.symm.trans c) u - c z₀)) := by
            filter_upwards [e₁.open_target.mem_nhds
              (e₁.map_source (mem_chart_source _ p))] with u hu
            have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨p⟩ hu
            change (realCoordEquiv (d' + 1)).symm (c (e₁.symm u).val - c z₀) =
              (realCoordEquiv (d' + 1)).symm (c (eM.symm u) - c z₀)
            rw [hval]
          have hcd : ContDiffAt ℝ ∞
              (fun u ↦ (realCoordEquiv (d' + 1)).symm ((eM.symm.trans c) u - c z₀)) (e₁ p) :=
            (realCoordEquiv (d' + 1)).symm.contDiff.contDiffAt.comp (e₁ p)
              ((((hc eM (chart_mem_atlas _ p.val)).2).contDiffAt
                ((eM.symm.trans c).open_source.mem_nhds hmem)).sub contDiffAt_const)
          exact hcd.congr_of_eventuallyEq hev
    let bwdW : RealSmoothMap E_R (Fin (d' + 1) → ℂ) Ω_ul W :=
      RealSmoothMap.ofLocalChart
        (fun q ↦ ⟨c.symm (c z₀ + realCoordEquiv (d' + 1) q.val.down), q.prop.2⟩)
        (Continuous.subtype_mk
          (c.continuousOn_invFun.comp_continuous
            (continuous_const.add ((realCoordEquiv (d' + 1)).continuous.comp
              (continuous_uliftDown.comp continuous_subtypeVal)))
            fun q ↦ q.prop.1)
          fun q ↦ q.prop.2)
        fun q ↦ by
          let p : W := ⟨c.symm (c z₀ + realCoordEquiv (d' + 1) q.val.down), q.prop.2⟩
          let e₁ := chartAt E_R q
          let eM := chartAt (Fin (d' + 1) → ℂ) p.val
          let e₂ := chartAt (Fin (d' + 1) → ℂ) p
          refine ⟨e₁, chart_mem_atlas _ q, e₂, chart_mem_atlas _ p,
            mem_chart_source _ q, mem_chart_source _ p, ?_⟩
          have hmem : c z₀ + realCoordEquiv (d' + 1) q.val.down ∈ (c.symm.trans eM).source :=
            ⟨q.prop.1, mem_chart_source _ p.val⟩
          have hev : (e₂ ∘ (fun z : Ω_ul ↦ (⟨c.symm (c z₀ + realCoordEquiv (d' + 1) z.val.down),
              z.prop.2⟩ : W)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ q)]
              (fun u ↦ (c.symm.trans eM) (c z₀ + realCoordEquiv (d' + 1) u)) := by
            filter_upwards [e₁.open_target.mem_nhds
              (e₁.map_source (mem_chart_source _ q))] with u hu
            have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
            change eM (c.symm (c z₀ + realCoordEquiv (d' + 1) (e₁.symm u).val.down)) =
              eM (c.symm (c z₀ + realCoordEquiv (d' + 1) u))
            rw [hsym]
          have hcd : ContDiffAt ℝ ∞
              (fun u ↦ (c.symm.trans eM) (c z₀ + realCoordEquiv (d' + 1) u)) (e₁ q) :=
            (((hc eM (chart_mem_atlas _ p.val)).1).contDiffAt
              ((c.symm.trans eM).open_source.mem_nhds hmem)).comp (e₁ q)
              (contDiffAt_const.add (realCoordEquiv (d' + 1)).contDiff.contDiffAt)
          exact hcd.congr_of_eventuallyEq hev
    have hbf : ∀ p : W, bwdW.toFun (fwdW.toFun p) = p := fun p ↦ Subtype.ext <| by
      change c.symm (c z₀ + realCoordEquiv (d' + 1) ((realCoordEquiv (d' + 1)).symm
        (c p.val - c z₀))) = p.val
      rw [(realCoordEquiv (d' + 1)).apply_symm_apply, add_sub_cancel, c.left_inv (hW_sub p.prop)]
    have hfb : ∀ q : Ω_ul, fwdW.toFun (bwdW.toFun q) = q := fun q ↦ Subtype.ext <| ULift.ext <| by
      change (realCoordEquiv (d' + 1)).symm (c (c.symm (c z₀ + realCoordEquiv (d' + 1) q.val.down))
        - c z₀) = q.val.down
      rw [c.right_inv q.prop.1, add_sub_cancel_left, (realCoordEquiv (d' + 1)).symm_apply_apply]
    -- Helper: for ANY compact convex `K ⊆ Ω_R` with `0 ∈ K`, transfer `H^k(M_E, K_ulᶜ)` to
    -- `H^k(W, K_Wᶜ)` via `excisionEquiv` + `relativeEquivOfInv`!
    let fSm : SimplexFamilyMap (smoothSimplexFamily (Fin (d' + 1) → ℂ) W)
        (smoothSimplexFamily E_R Ω_ul) := SimplexFamilyMap.ofRealSmooth fwdW
    let gSm : SimplexFamilyMap (smoothSimplexFamily E_R Ω_ul)
        (smoothSimplexFamily (Fin (d' + 1) → ℂ) W) := SimplexFamilyMap.ofRealSmooth bwdW
    let fQ : SimplexFamilyMap (contSimplexFamily W) (contSimplexFamily Ω_ul) :=
      SimplexFamilyMap.ofContinuous fwdW.toFun fwdW.continuous
    let gQ : SimplexFamilyMap (contSimplexFamily Ω_ul) (contSimplexFamily W) :=
      SimplexFamilyMap.ofContinuous bwdW.toFun bwdW.continuous
    have hK_maps : ∀ {K : Set E_R},
        let K_W := chartConvexCompactSet c W z₀ K
        let K_ul : Set M_E := ULift.up '' K
        let K_Ω : Set Ω_ul := Subtype.val ⁻¹' K_ul
        Set.MapsTo fwdW.toFun K_Wᶜ K_Ωᶜ ∧ Set.MapsTo bwdW.toFun K_Ωᶜ K_Wᶜ := by
      intro K K_W K_ul K_Ω
      constructor
      · intro p hp hmem
        apply hp
        obtain ⟨x, hx, heq⟩ := hmem
        have h1 : x = (realCoordEquiv (d' + 1)).symm (c p.val - c z₀) := congrArg ULift.down heq
        change (realCoordEquiv (d' + 1)).symm (c p.val - c z₀) ∈ K
        rw [← h1]; exact hx
      · intro q hq hmem
        apply hq
        refine ⟨q.val.down, ?_, rfl⟩
        change (realCoordEquiv (d' + 1)).symm (c (c.symm (c z₀ + realCoordEquiv (d' + 1)
          q.val.down)) - c z₀) ∈ K at hmem
        rwa [c.right_inv q.prop.1, add_sub_cancel_left,
          (realCoordEquiv (d' + 1)).symm_apply_apply] at hmem
    -- Build canonical `LinearEquiv`s `H^k(M_E, K_ulᶜ) ≃ₗ H^k(W, K_Wᶜ)` for BOTH `ℂ` and `ℚ`:
    let fRes : SimplexFamilyMap (smoothSimplexFamily E_R Ω_ul)
        ((smoothSimplexFamily E_R M_E).restrictOpens Ω_ul) :=
      { toFun := id
        continuous := continuous_id
        map_mem := fun {k} {σ} hσ ↦ by
          have hid : (TopCat.toSSet.map (TopCat.ofHom ⟨id, continuous_id⟩)).app (op ⦋k⦌) σ = σ := by
            apply (TopCat.toSSetObjEquiv (TopCat.of Ω_ul) (op ⦋k⦌)).injective; ext _; rfl
          rw [hid]
          exact ((smoothRestrictOpensEquiv Ω_ul k).symm ⟨σ, hσ⟩).prop }
    let gRes : SimplexFamilyMap ((smoothSimplexFamily E_R M_E).restrictOpens Ω_ul)
        (smoothSimplexFamily E_R Ω_ul) :=
      { toFun := id
        continuous := continuous_id
        map_mem := fun {k} {σ} hσ ↦ by
          have hid : (TopCat.toSSet.map (TopCat.ofHom ⟨id, continuous_id⟩)).app (op ⦋k⦌) σ = σ := by
            apply (TopCat.toSSetObjEquiv (TopCat.of Ω_ul) (op ⦋k⦌)).injective; ext _; rfl
          rw [hid]
          exact (smoothRestrictOpensEquiv Ω_ul k ⟨σ, hσ⟩).prop }
    let relEquivSm {K : Set E_R} (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_R) (k : ℕ) :
        (smoothSimplexFamily E_R M_E).RelativeCohomology ℂ (ULift.up '' K)ᶜ k ≃ₗ[ℂ]
          (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).RelativeCohomology ℂ
            (chartConvexCompactSet c W z₀ K)ᶜ k := by
      have hK_ul_comp : IsCompact (ULift.up '' K : Set M_E) := hK_comp.image continuous_uliftUp
      have hK_ul_sub : (ULift.up '' K : Set M_E) ⊆ (Ω_ul : Set M_E) := by
        rintro _ ⟨x, hx, rfl⟩; exact hK_sub hx
      let eExc := (smoothSimplexFamily E_R M_E).excisionEquiv ℂ Ω_ul hK_ul_comp.isClosed
        hK_ul_sub k
      let eRes := fRes.relativeEquivOfInv ℂ gRes (fun _ ↦ rfl) (fun _ ↦ rfl)
        (A₁ := Subtype.val ⁻¹' (ULift.up '' K : Set M_E)ᶜ)
        (A₂ := Subtype.val ⁻¹' (ULift.up '' K : Set M_E)ᶜ) (fun _ h ↦ h) (fun _ h ↦ h) k
      let eDiffeo :=
        fSm.relativeEquivOfInv ℂ gSm hbf hfb (hK_maps (K := K)).1 (hK_maps (K := K)).2 k
      exact eExc.trans (eRes.trans eDiffeo)
    let relEquivQ {K : Set E_R} (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_R) (k : ℕ) :
        (contSimplexFamily M_E).RelativeCohomology ℚ (ULift.up '' K)ᶜ k ≃ₗ[ℚ]
          (contSimplexFamily W).RelativeCohomology ℚ
            (chartConvexCompactSet c W z₀ K)ᶜ k := by
      have hK_ul_comp : IsCompact (ULift.up '' K : Set M_E) := hK_comp.image continuous_uliftUp
      have hK_ul_sub : (ULift.up '' K : Set M_E) ⊆ (Ω_ul : Set M_E) := by
        rintro _ ⟨x, hx, rfl⟩; exact hK_sub hx
      let eExc := (contSimplexFamily M_E).excisionEquiv ℚ Ω_ul hK_ul_comp.isClosed hK_ul_sub k
      let eDiffeo := fQ.relativeEquivOfInv ℚ gQ hbf hfb (hK_maps (K := K)).1 (hK_maps (K := K)).2 k
      exact eExc.trans eDiffeo
    -- Naturality of `relEquivSm` / `relEquivQ` with respect to `relativeMono` for `K₁ ⊆ K₂`:
    have hnatSm : ∀ {K₁ K₂ : Set E_R} (h1c : IsCompact K₁) (h1s : K₁ ⊆ Ω_R)
        (h2c : IsCompact K₂) (h2s : K₂ ⊆ Ω_R) (h12 : K₁ ⊆ K₂) (k : ℕ) (x : _),
        (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
            (Set.compl_subset_compl.mpr (fun _ hp ↦ h12 hp)) k (relEquivSm h1c h1s k x) =
          relEquivSm h2c h2s k
            ((smoothSimplexFamily E_R M_E).relativeMono ℂ
              (Set.compl_subset_compl.mpr (Set.image_mono h12)) k x) := by
      intro K₁ K₂ h1c h1s h2c h2s h12 k x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    have hnatQ : ∀ {K₁ K₂ : Set E_R} (h1c : IsCompact K₁) (h1s : K₁ ⊆ Ω_R)
        (h2c : IsCompact K₂) (h2s : K₂ ⊆ Ω_R) (h12 : K₁ ⊆ K₂) (k : ℕ) (x : _),
        (contSimplexFamily W).relativeMono ℚ
            (Set.compl_subset_compl.mpr (fun _ hp ↦ h12 hp)) k (relEquivQ h1c h1s k x) =
          relEquivQ h2c h2s k
            ((contSimplexFamily M_E).relativeMono ℚ
              (Set.compl_subset_compl.mpr (Set.image_mono h12)) k x) := by
      intro K₁ K₂ h1c h1s h2c h2s h12 k x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    -- Helper: enlarge ANY compact `C_W ⊆ W` to `chartConvexCompactSet c W z₀ K` containing `K₀_W`:
    have henlarge : ∀ (C_W : Set W), IsCompact C_W →
        ∃ K : Set E_R, IsCompact K ∧ Convex ℝ K ∧ (0 : E_R) ∈ K ∧ K₀_E ⊆ K ∧ K ⊆ Ω_R ∧
          C_W ⊆ chartConvexCompactSet c W z₀ K := fun C_W hC_W ↦ by
      let C_E : Set E_R := (fun p : W ↦ (fwdW.toFun p).val.down) '' C_W
      have hC_E_comp : IsCompact C_E :=
        hC_W.image (continuous_uliftDown.comp (continuous_subtypeVal.comp fwdW.continuous))
      have hC_E_sub : C_E ⊆ Ω_R := by rintro _ ⟨p, _, rfl⟩; exact (fwdW.toFun p).prop
      obtain ⟨K, hKc, hKcv, h0K, hsub, hKΩ⟩ := exists_compact_convex_superset hΩ_open hΩ_conv h0Ω
        (hC_E_comp.union hK₀_comp) (Set.union_subset hC_E_sub hK₀_sub)
      refine ⟨K, hKc, hKcv, h0K, Set.subset_union_right.trans hsub, hKΩ, fun p hp ↦ ?_⟩
      exact hsub (Or.inl ⟨p, hp, rfl⟩)
    -- (1) Vanishing for `k ≠ 2 * (d' + 1)` in BOTH `ℚ` and `ℂ`:
    have hRat_sub : ∀ k, k ≠ 2 * (d' + 1) → Subsingleton (RationalCompactCohomology W k) := by
      intro k hk
      refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
      obtain ⟨C_W, hC_W, y, rfl⟩ := (contSimplexFamily W).exists_compact_representative ℚ k x
      obtain ⟨K, hKc, hKcv, h0K, _, hKΩ, hCW_K⟩ := henlarge C_W hC_W
      have hKW_comp : IsCompact (chartConvexCompactSet c W z₀ K) :=
        isCompact_chartConvexCompactSet hW_sub hKc hKΩ
      rw [← (contSimplexFamily W).relativeToCompact_comp_mono ℚ hC_W hKW_comp hCW_K k y]
      have hsub_M := (euc_relativeConvex_props.{u} (n := 2 * d') K hKc hKcv h0K).2.1 k (by omega)
      have : Subsingleton ((contSimplexFamily W).RelativeCohomology ℚ
          (chartConvexCompactSet c W z₀ K)ᶜ k) := (relEquivQ hKc hKΩ k).symm.injective.subsingleton
      rw [Subsingleton.elim ((contSimplexFamily W).relativeMono ℚ
        (Set.compl_subset_compl.mpr hCW_K) k y) 0, map_zero]
    have hSm_sub : ∀ k, k ≠ 2 * (d' + 1) →
        Subsingleton (RealSmoothCompactCohomology (Fin (d' + 1) → ℂ) W k) := by
      intro k hk
      refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
      obtain ⟨C_W, hC_W, y, rfl⟩ :=
        (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).exists_compact_representative ℂ k x
      obtain ⟨K, hKc, hKcv, h0K, _, hKΩ, hCW_K⟩ := henlarge C_W hC_W
      have hKW_comp : IsCompact (chartConvexCompactSet c W z₀ K) :=
        isCompact_chartConvexCompactSet hW_sub hKc hKΩ
      rw [← (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeToCompact_comp_mono ℂ hC_W hKW_comp
        hCW_K k y]
      have hsub_M := (euc_relativeConvex_props.{u} (n := 2 * d') K hKc hKcv h0K).1 k (by omega)
      have : Subsingleton ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).RelativeCohomology ℂ
          (chartConvexCompactSet c W z₀ K)ᶜ k) := (relEquivSm hKc hKΩ k).symm.injective.subsingleton
      rw [Subsingleton.elim ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
        (Set.compl_subset_compl.mpr hCW_K) k y) 0, map_zero]
    -- (2) Bijectivity of `relativeToCompact hK₀_W` in top degree `m = 2 * (d' + 1)`:
    have hK₀_mono_bij : ∀ {K : Set E_R} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKΩ : K ⊆ Ω_R)
        (hK₀K : K₀_E ⊆ K),
        Function.Bijective ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
          (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
            fun _ hp ↦ hK₀K hp)) m) ∧
        Function.Bijective ((contSimplexFamily W).relativeMono ℚ
          (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
            fun _ hp ↦ hK₀K hp)) m) := by
      intro K hKc hKcv hKΩ hK₀K
      obtain ⟨hSmM, hQM⟩ := euc_relativeMono_bijective.{u} hK₀_comp hK₀_conv h0K₀ hKc hKcv hK₀K m
      constructor
      · have hfac : (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
              (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
                fun _ hp ↦ hK₀K hp)) m =
            (relEquivSm hKc hKΩ m).toLinearMap.comp
              (((smoothSimplexFamily E_R M_E).relativeMono ℂ
                (Set.compl_subset_compl.mpr (Set.image_mono hK₀K)) m).comp
                (relEquivSm hK₀_comp hK₀_sub m).symm.toLinearMap) := by
          apply LinearMap.ext; intro x
          have h := hnatSm hK₀_comp hK₀_sub hKc hKΩ hK₀K m ((relEquivSm hK₀_comp hK₀_sub m).symm x)
          simpa using h
        rw [hfac]
        exact (relEquivSm hKc hKΩ m).bijective.comp
          (hSmM.comp (relEquivSm hK₀_comp hK₀_sub m).symm.bijective)
      · have hfac : (contSimplexFamily W).relativeMono ℚ
              (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
                fun _ hp ↦ hK₀K hp)) m =
            (relEquivQ hKc hKΩ m).toLinearMap.comp
              (((contSimplexFamily M_E).relativeMono ℚ
                (Set.compl_subset_compl.mpr (Set.image_mono hK₀K)) m).comp
                (relEquivQ hK₀_comp hK₀_sub m).symm.toLinearMap) := by
          apply LinearMap.ext; intro x
          have h := hnatQ hK₀_comp hK₀_sub hKc hKΩ hK₀K m ((relEquivQ hK₀_comp hK₀_sub m).symm x)
          simpa using h
        rw [hfac]
        exact (relEquivQ hKc hKΩ m).bijective.comp
          (hQM.comp (relEquivQ hK₀_comp hK₀_sub m).symm.bijective)
    have hRat_bij : Function.Bijective ((contSimplexFamily W).relativeToCompact ℚ hK₀_W m) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨C_W, hC_W, hK₀C, h0C⟩ :=
          ((contSimplexFamily W).relativeToCompact_eq_zero_iff ℚ hK₀_W m y).mp hy
        obtain ⟨K, hKc, hKcv, _, hK₀K, hKΩ, hCW_K⟩ := henlarge C_W hC_W
        have hmono0 : (contSimplexFamily W).relativeMono ℚ
            (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
              fun _ hp ↦ hK₀K hp)) m y = 0 := by
          have hpush := congrArg ((contSimplexFamily W).relativeMono ℚ
            (Set.compl_subset_compl.mpr hCW_K) m) h0C
          rw [map_zero] at hpush
          have hcomp : (contSimplexFamily W).relativeMono ℚ
                (Set.compl_subset_compl.mpr hCW_K) m
                ((contSimplexFamily W).relativeMono ℚ (Set.compl_subset_compl.mpr hK₀C) m y) =
              (contSimplexFamily W).relativeMono ℚ
                (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
                  fun _ hp ↦ hK₀K hp)) m y := by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
          exact hcomp.symm.trans hpush
        exact (hK₀_mono_bij hKc hKcv hKΩ hK₀K).2.1 (hmono0.trans (map_zero _).symm)
      · intro x
        obtain ⟨C_W, hC_W, y, rfl⟩ := (contSimplexFamily W).exists_compact_representative ℚ m x
        obtain ⟨K, hKc, hKcv, _, hK₀K, hKΩ, hCW_K⟩ := henlarge C_W hC_W
        have hKW_comp : IsCompact (chartConvexCompactSet c W z₀ K) :=
          isCompact_chartConvexCompactSet hW_sub hKc hKΩ
        let yK := (contSimplexFamily W).relativeMono ℚ (Set.compl_subset_compl.mpr hCW_K) m y
        obtain ⟨y₀, hy₀⟩ := (hK₀_mono_bij hKc hKcv hKΩ hK₀K).2.2 yK
        refine ⟨y₀, ?_⟩
        rw [← (contSimplexFamily W).relativeToCompact_comp_mono ℚ hK₀_W hKW_comp
            (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from fun _ hp ↦ hK₀K hp) m y₀, hy₀]
        exact (contSimplexFamily W).relativeToCompact_comp_mono ℚ hC_W hKW_comp hCW_K m y
    have hSm_bij : Function.Bijective
        ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeToCompact ℂ hK₀_W m) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨C_W, hC_W, hK₀C, h0C⟩ :=
          ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeToCompact_eq_zero_iff ℂ hK₀_W m y).mp
            hy
        obtain ⟨K, hKc, hKcv, _, hK₀K, hKΩ, hCW_K⟩ := henlarge C_W hC_W
        have hmono0 : (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
            (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
              fun _ hp ↦ hK₀K hp)) m y = 0 := by
          have hpush := congrArg ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
            (Set.compl_subset_compl.mpr hCW_K) m) h0C
          rw [map_zero] at hpush
          have hcomp : (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
                (Set.compl_subset_compl.mpr hCW_K) m
                ((smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
                  (Set.compl_subset_compl.mpr hK₀C) m y) =
              (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
                (Set.compl_subset_compl.mpr (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from
                  fun _ hp ↦ hK₀K hp)) m y := by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
          exact hcomp.symm.trans hpush
        exact (hK₀_mono_bij hKc hKcv hKΩ hK₀K).1.1 (hmono0.trans (map_zero _).symm)
      · intro x
        obtain ⟨C_W, hC_W, y, rfl⟩ :=
          (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).exists_compact_representative ℂ m x
        obtain ⟨K, hKc, hKcv, _, hK₀K, hKΩ, hCW_K⟩ := henlarge C_W hC_W
        have hKW_comp : IsCompact (chartConvexCompactSet c W z₀ K) :=
          isCompact_chartConvexCompactSet hW_sub hKc hKΩ
        let yK := (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeMono ℂ
          (Set.compl_subset_compl.mpr hCW_K) m y
        obtain ⟨y₀, hy₀⟩ := (hK₀_mono_bij hKc hKcv hKΩ hK₀K).1.2 yK
        refine ⟨y₀, ?_⟩
        rw [← (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeToCompact_comp_mono ℂ hK₀_W
            hKW_comp (show K₀_W ⊆ chartConvexCompactSet c W z₀ K from fun _ hp ↦ hK₀K hp) m y₀, hy₀]
        exact (smoothSimplexFamily (Fin (d' + 1) → ℂ) W).relativeToCompact_comp_mono ℂ hC_W
          hKW_comp hCW_K m y
    obtain ⟨eTop⟩ := (euc_relativeConvex_props.{u} (n := 2 * d') K₀_E hK₀_comp hK₀_conv h0K₀).2.2
    exact ⟨hRat_sub, hSm_sub, hRat_bij, hSm_bij, ⟨(relEquivSm hK₀_comp hK₀_sub m).symm.trans eTop⟩⟩

end PuncturedAndChartConvex

-- === BÖLÜM 2: Tek Afin 2d-Simpleks σ₀ ve Birim Tümsek 2d-Formu ile Yerel Rasyonellik ===

section LocalRationality

/-- Standard constant complex-valued top alternating form `dz₁ ∧ dȳ₁ ∧ ...` on `Fin d → ℂ`,
normalized so `stdTopAltForm d (stdRealBasis d) = 1`. -/
private def stdTopAltForm (d : ℕ) : (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ :=
  let a : (Fin d → ℂ) [⋀^Fin (2 * d)]→ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap.compAlternatingMap (stdRealBasis d).det
  a.mkContinuous
    ((Fintype.card (Equiv.Perm (Fin (2 * d))) : ℝ) *
      ‖(realCoordEquiv d).symm.toContinuousLinearMap‖ ^ (2 * d))
    (fun v ↦ by
      change ‖(((stdRealBasis d).det v : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Module.Basis.det_apply, Matrix.det_apply]
      have hcoord : ∀ (i j : Fin (2 * d)),
          (stdRealBasis d).toMatrix v j i = (realCoordEquiv d).symm (v i) j := fun i j ↦ rfl
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin (2 * d)),
          ‖Equiv.Perm.sign σ • ∏ i : Fin (2 * d), (stdRealBasis d).toMatrix v (σ i) i‖ ≤
            ‖(realCoordEquiv d).symm.toContinuousLinearMap‖ ^ (2 * d) * ∏ i : Fin (2 * d), ‖v i‖ :=
        fun σ ↦ by
          rw [Units.smul_def, zsmul_eq_mul, norm_mul,
            show ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
            one_mul, norm_prod]
          have hpow : ‖(realCoordEquiv d).symm.toContinuousLinearMap‖ ^ (2 * d) *
              ∏ i : Fin (2 * d), ‖v i‖ =
              ∏ i : Fin (2 * d), (‖(realCoordEquiv d).symm.toContinuousLinearMap‖ * ‖v i‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow]
          have hterm_le : ∀ i : Fin (2 * d),
              ‖(stdRealBasis d).toMatrix v (σ i) i‖ ≤
                ‖(realCoordEquiv d).symm.toContinuousLinearMap‖ * ‖v i‖ := fun i ↦ by
            rw [hcoord i (σ i)]
            exact (norm_le_pi_norm _ (σ i)).trans
              ((realCoordEquiv d).symm.toContinuousLinearMap.le_opNorm (v i))
          have hprod : ∀ s : Finset (Fin (2 * d)),
              ∏ i ∈ s, ‖(stdRealBasis d).toMatrix v (σ i) i‖ ≤
                ∏ i ∈ s, (‖(realCoordEquiv d).symm.toContinuousLinearMap‖ * ‖v i‖) := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          exact hprod Finset.univ
      refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])

private lemma stdTopAltForm_stdRealBasis (d : ℕ) :
    stdTopAltForm d (stdRealBasis d) = 1 := by
  change (((stdRealBasis d).det (stdRealBasis d) : ℝ) : ℂ) = 1
  rw [Module.Basis.det_self, Complex.ofReal_one]

/-- Every compactly supported top `2d`-form on a complex `d`-manifold is automatically closed. -/
lemma compactCInfExtDeriv_top_eq_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    (η : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M (2 * d)) :
    letI := isManifold_real_infty d M
    compactCInfExtDeriv (Fin d → ℂ) M (2 * d) η = 0 := by
  let _ := isManifold_real_infty d M
  apply Subtype.ext; apply RealCInfForm.ext; intro e he w
  exact alt_eq_zero_of_gt_two_mul (by omega : 2 * d < 2 * d + 1) _

/-- **BÖLÜM 2 ANA TEOREMİ (`chartConvex_exists_unitBump_and_ratScalar`)**:
For **EVERY** Hausdorff complex `d`-manifold `M`, **EVERY** nonempty chart-convex open `W ⊆ M`,
and **EVERY** rational compactly supported top class `α ∈ H^{2d}_c(W, ℚ)`, there exists a compactly
supported `C^∞` `2d`-form `η` on `W` with `∫_W η = 1` and a rational scalar `q : ℚ` such that
`1 ⊗ α = (q : ℂ) • [η]` in `H^{2d}_{c,sm}(W, ℂ)`! -/
theorem chartConvex_exists_unitBump_and_ratScalar {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    {c : OpenPartialHomeomorph M (Fin d → ℂ)} (hc : IsSmoothChart d c)
    (W : Opens M) (hW_sub : (W : Set M) ⊆ c.source)
    (hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)))
    {z₀ : M} (hz₀ : z₀ ∈ W)
    (α : RationalCompactCohomology W (2 * d)) :
    letI := isManifold_real_infty d M
    ∃ (η : CompactCInfForm (Fin d → ℂ) W (2 * d)) (q : ℚ),
      compactManifoldIntegral d W η = 1 ∧
      compactSingularToSmoothSingular (Fin d → ℂ) W (2 * d) (complexificationMap _ α) =
        (q : ℂ) • compactDeRhamToSmoothSingular (Fin d → ℂ) W (2 * d)
          (compactCInfDeRhamClass η (compactCInfExtDeriv_top_eq_zero η)) := by
  let _ := isManifold_real_infty d M
  cases d with
  | zero =>
    -- Case `d = 0`: `W` is `Unique` (`CompactSpace W`), `ω = const 1` has `∫_W ω = 1`!
    classical
    have hsubW : Subsingleton W := ⟨fun a b ↦ Subtype.ext (c.injOn (hW_sub a.prop) (hW_sub b.prop)
      (Subsingleton.elim (c a.val) (c b.val)))⟩
    have : Unique W := ⟨⟨⟨z₀, hz₀⟩⟩, fun a ↦ Subsingleton.elim a _⟩
    let one0 : (Fin 0 → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℂ) (Fin 0) (1 : ℂ)
    let ω0_raw : RealCInfForm (Fin 0 → ℂ) W 0 :=
      { inChart := fun e _ w ↦ if w ∈ e.target then one0 else 0
        zero_outside := fun _ _ _ hw ↦ by simp [hw]
        contDiffOn := fun _ _ ↦ (contDiffOn_const (c := one0)).congr fun _ hw ↦ by simp [hw]
        pullback_compat := fun e₁ _ e₂ _ w hw ↦ by
          change (if (e₁.symm.trans e₂) w ∈ e₂.target then one0 else 0).compContinuousLinearMap _ =
            if w ∈ e₁.target then one0 else 0
          have h1 : w ∈ e₁.target := hw.1
          have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
          simp only [h1, h2, ↓reduceIte]; ext _; rfl }
    let ω0 : CompactCInfForm (Fin 0 → ℂ) W 0 :=
      ⟨ω0_raw, Set.univ, isCompact_univ, fun _ hx _ _ _ ↦ (hx trivial).elim⟩
    have hint0 : compactManifoldIntegral 0 W ω0 = 1 := by
      let eW := chartAt (Fin 0 → ℂ) (default : W)
      have heW : eW ∈ atlas (Fin 0 → ℂ) W := chart_mem_atlas _ _
      rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset heW ω0 isCompact_univ
        (fun x _ ↦ by rw [Subsingleton.elim x default]; exact mem_chart_source _ _)
        (fun _ _ _ _ h ↦ (h trivial).elim)]
      dsimp only [chartIntegral]
      have htgt : eW.target = Set.univ := by
        ext w; simp only [Set.mem_univ, iff_true]
        have h0 := eW.map_source (mem_chart_source (Fin 0 → ℂ) (default : W))
        rwa [Subsingleton.elim (eW default) w] at h0
      rw [htgt]
      have hfun : (fun w : Fin 0 → ℂ ↦
          ((cinfFormEquivReal 0 W 0).symm ω0.val).inChart eW heW w (stdRealBasis 0)) =
          fun _ ↦ (1 : ℂ) := funext fun w ↦ by
        change (if w ∈ eW.target then one0 else 0) (stdRealBasis 0) = 1
        rw [htgt]; simp [one0]
      rw [hfun, MeasureTheory.setIntegral_const]
      have huniv : (Set.univ : Set (Fin 0 → ℂ)) =
          Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) := by ext x; simp
      have hvol : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
        rw [huniv]
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ))
          (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) = 1
        rw [Measure.pi_pi]; simp
      rw [Measure.real, hvol, ENNReal.toReal_one, one_smul]
    -- Evaluate `α` at the unique 0-simplex `σ₀` of `W`:
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
    let σ₀_raw : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋0⦌)).symm (ContinuousMap.const _ (default : W))
    let q : ℚ := z.val.val ⟨σ₀_raw, trivial⟩
    refine ⟨ω0, q, hint0, ?_⟩
    rw [((contSimplexFamily W).compactCochainComplex ℚ).mk_eq_mkClass z]
    change compactSingularToSmoothSingular (Fin 0 → ℂ) W 0 (1 ⊗ₜ[ℚ] _) = _
    rw [compactSingularToSmoothSingular_tmul, one_smul]
    change Submodule.Quotient.mk _ = (q : ℂ) • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    have hσ_eq : σ.val = σ₀_raw := by
      apply (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋0⦌)).injective
      apply ContinuousMap.ext; intro t; exact Subsingleton.elim (α := W) _ _
    have hLHS : ((z.val.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) = (q : ℂ) := by
      dsimp only [q]; rw [hσ_eq]
    have hRHS : realCInfSimplexIntegral (Fin 0 → ℂ) W 0 σ ω0.val = 1 := by
      have hagree : ∀ (x : Fin 0 → ℝ) (hx : x ∈ stdEuclideanSimplex 0),
          (default : W) = (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋0⦌) σ.val)
            (simplexEmbedToStd 0 ⟨x, hx⟩) := fun _ _ ↦ Subsingleton.elim (α := W) _ _
      rw [realCInfSimplexIntegral_eq_of_ext σ isOpen_univ (Set.subset_univ _) continuousOn_const
        hagree (fun _ _ ↦ contDiffOn_const)]
      dsimp only [euclideanSimplexIntegral]
      rw [realPullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
        (fun _ _ ↦ contDiffOn_const) ω0.val (chart_mem_atlas _ _) (Set.mem_univ 0)
        (mem_chart_source _ _)]
      have hmem : chartAt (Fin 0 → ℂ) (default : W) default ∈
          (chartAt (Fin 0 → ℂ) (default : W)).target :=
        (chartAt (Fin 0 → ℂ) (default : W)).map_source (mem_chart_source _ _)
      change (if chartAt (Fin 0 → ℂ) (default : W) default ∈
          (chartAt (Fin 0 → ℂ) (default : W)).target then one0 else 0) _ = 1
      simp [hmem, one0]
    change ((z.val.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) =
      (q : ℂ) * realCInfSimplexIntegral (Fin 0 → ℂ) W 0 σ ω0.val
    rw [hLHS, hRHS, mul_one]
  | succ d' =>
    -- Case `d = d' + 1`, so `m = 2 * (d' + 1) ≥ 2`!
    let d := d' + 1
    let m : ℕ := 2 * d
    let p₀ : W := ⟨z₀, hz₀⟩
    let w₀ : Fin d → ℂ := c z₀
    let e₀W : OpenPartialHomeomorph W (Fin d → ℂ) := chartAt (Fin d → ℂ) p₀
    have he₀W : e₀W ∈ atlas (Fin d → ℂ) W := chart_mem_atlas _ p₀
    let v₀ : Fin d → ℂ := e₀W p₀
    let Ω_R : Set (Fin m → ℝ) :=
      { x | w₀ + realCoordEquiv d x ∈ c.target ∩ c.symm ⁻¹' (W : Set M) }
    have hΩ_open : IsOpen Ω_R :=
      (c.isOpen_inter_preimage_symm W.isOpen).preimage
        (continuous_const.add (realCoordEquiv d).continuous)
    have h0Ω : (0 : Fin m → ℝ) ∈ Ω_R := by
      change w₀ + realCoordEquiv d 0 ∈ c.target ∩ c.symm ⁻¹' (W : Set M)
      rw [map_zero, add_zero]
      exact ⟨c.map_source (hW_sub hz₀), by
        change c.symm (c z₀) ∈ W; rw [c.left_inv (hW_sub hz₀)]; exact hz₀⟩
    -- Pick `r_e > 0` so `v₀ + realCoordEquiv d '' closedBall 0 r_e ⊆ e₀W.target`:
    let Ω_e : Set (Fin m → ℝ) := { y | v₀ + realCoordEquiv d y ∈ e₀W.target }
    have hΩe_open : IsOpen Ω_e :=
      e₀W.open_target.preimage (continuous_const.add (realCoordEquiv d).continuous)
    have h0Ωe : (0 : Fin m → ℝ) ∈ Ω_e := by
      change v₀ + realCoordEquiv d 0 ∈ e₀W.target
      rw [map_zero, add_zero]; exact e₀W.map_source (mem_chart_source _ p₀)
    obtain ⟨r_e_open, hr_e_open_pos, hr_e_open_sub⟩ := Metric.isOpen_iff.mp hΩe_open 0 h0Ωe
    let r_e : ℝ := r_e_open / 2
    have hr_e_pos : 0 < r_e := half_pos hr_e_open_pos
    have hball_re_sub : Metric.closedBall (0 : Fin m → ℝ) r_e ⊆ Ω_e := fun y hy ↦
      hr_e_open_sub (by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; dsimp only [r_e] at hy; linarith)
    -- Barycenter `bary ∈ int(Δ^m)` and radius `δ > 0` with `closedBall bary δ ⊆ int(Δ^m)`:
    let bary : Fin m → ℝ := fun _ ↦ 1 / ((m + 1 : ℕ) : ℝ)
    let δ : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_bary : δ < 1 / ((m + 1 : ℕ) : ℝ) := by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hcb_bary_sub : Metric.closedBall bary δ ⊆ stdEuclideanSimplexInterior m := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ_pos.le] at hx
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj : |x j - bary j| ≤ δ := by simpa [Real.norm_eq_abs] using hx j
        have h1 : -δ ≤ x j - bary j := (abs_le.mp hj).1
        dsimp only [bary] at h1; linarith
      · have hle : ∑ j : Fin m, x j ≤ ∑ _j : Fin m, (1 / ((m + 1 : ℕ) : ℝ) + δ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj : |x j - bary j| ≤ δ := by simpa [Real.norm_eq_abs] using hx j
            have h1 : x j - bary j ≤ δ := (abs_le.mp hj).2
            dsimp only [bary] at h1; linarith
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        have hlt : (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ) + δ) < 1 := by
          dsimp only [δ]
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hsq : 0 < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hcalc : (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ) + 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
              ((m : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
            field_simp [hm_pos.ne']
          rw [hcalc, div_lt_one hsq]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
    -- Scale `ρ = r_e / 2`:
    let ρ : ℝ := r_e / 2
    have hρ_pos : 0 < ρ := half_pos hr_e_pos
    -- Pick `r_K > 0` so `K₀_E ⊆ Ω_R` and `K₀_W ⊆ e₀W.source ∩ {‖e₀W - v₀‖ < ρδ/2}`:
    let V_W : Set W :=
      e₀W.source ∩ e₀W ⁻¹' ((fun w ↦ (realCoordEquiv d).symm (w - v₀)) ⁻¹'
        Metric.ball (0 : Fin m → ℝ) (ρ * (δ / 2)))
    have hVW_open : IsOpen V_W :=
      e₀W.continuousOn.isOpen_inter_preimage e₀W.open_source
        (Metric.isOpen_ball.preimage ((realCoordEquiv d).symm.continuous.comp
          (continuous_id.sub continuous_const)))
    have hp₀_VW : p₀ ∈ V_W := ⟨mem_chart_source _ p₀, by
      change (realCoordEquiv d).symm (e₀W p₀ - v₀) ∈ Metric.ball 0 (ρ * (δ / 2))
      rw [sub_self, map_zero]; exact Metric.mem_ball_self (by positivity)⟩
    classical
    let ψ_c : (Fin m → ℝ) → W := fun x ↦
      if hx : x ∈ Ω_R then ⟨c.symm (w₀ + realCoordEquiv d x), hx.2⟩ else p₀
    have hψ_cont : ContinuousOn ψ_c Ω_R := by
      have h1 : ContinuousOn (fun x ↦ c.symm (w₀ + realCoordEquiv d x)) Ω_R :=
        c.continuousOn_symm.comp (continuous_const.add (realCoordEquiv d).continuous).continuousOn
          fun x hx ↦ hx.1
      rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
      refine (Continuous.subtype_mk h1 fun x ↦ x.prop.2).congr fun x ↦ Subtype.ext ?_
      change c.symm (w₀ + realCoordEquiv d x.val) = (ψ_c x.val).val
      simp [ψ_c, x.prop]
    have hU_K_open : IsOpen (Ω_R ∩ ψ_c ⁻¹' V_W) :=
      hψ_cont.isOpen_inter_preimage hΩ_open hVW_open
    have h0_UK : (0 : Fin m → ℝ) ∈ Ω_R ∩ ψ_c ⁻¹' V_W := by
      refine ⟨h0Ω, ?_⟩
      have hψ0 : ψ_c 0 = p₀ := Subtype.ext <| by
        simp only [ψ_c, h0Ω, ↓reduceDIte, map_zero, add_zero]
        exact c.left_inv (hW_sub hz₀)
      change ψ_c 0 ∈ V_W; rw [hψ0]; exact hp₀_VW
    obtain ⟨r_K_open, hr_K_open_pos, hr_K_open_sub⟩ := Metric.isOpen_iff.mp hU_K_open 0 h0_UK
    let r_K : ℝ := r_K_open / 2
    have hr_K_pos : 0 < r_K := half_pos hr_K_open_pos
    let K₀_E : Set (Fin m → ℝ) := Metric.closedBall (0 : Fin m → ℝ) r_K
    have hK₀_comp : IsCompact K₀_E := isCompact_closedBall _ _
    have hK₀_conv : Convex ℝ K₀_E := convex_closedBall _ _
    have h0K₀ : (0 : Fin m → ℝ) ∈ K₀_E := Metric.mem_closedBall_self hr_K_pos.le
    have hK₀_sub_UK : K₀_E ⊆ Ω_R ∩ ψ_c ⁻¹' V_W := fun x hx ↦
      hr_K_open_sub (by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; dsimp only [r_K] at hx; linarith)
    have hK₀_sub_Ω : K₀_E ⊆ Ω_R := fun x hx ↦ (hK₀_sub_UK hx).1
    let K₀_W : Set W := chartConvexCompactSet c W z₀ K₀_E
    have hK₀_W : IsCompact K₀_W :=
      isCompact_chartConvexCompactSet hW_sub hK₀_comp (fun x hx ↦ hK₀_sub_Ω hx)
    have hK₀_VW : K₀_W ⊆ V_W := fun p hp ↦ by
      let x := (realCoordEquiv d).symm (c p.val - w₀)
      have hx : x ∈ K₀_E := hp
      have hψx : ψ_c x = p := Subtype.ext <| by
        simp only [ψ_c, hK₀_sub_Ω hx, ↓reduceDIte, x, (realCoordEquiv d).apply_symm_apply,
          add_sub_cancel]
        exact c.left_inv (hW_sub p.prop)
      rw [← hψx]; exact (hK₀_sub_UK hx).2
    have hK₀_e₀ : K₀_W ⊆ e₀W.source := fun p hp ↦ (hK₀_VW hp).1
    obtain ⟨_, _, hRat_bij, hSm_bij, ⟨eTop⟩⟩ :=
      chartConvex_compactCohom_props hc W hW_sub hconv hz₀ hK₀_comp hK₀_conv h0K₀ hK₀_sub_Ω
    -- Build the single positively oriented affine `2d`-simplex `σ₀` in `e₀W`-coordinates on `W`:
    let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ ρ • (x - bary)
    let U_σ : Set (Fin m → ℝ) := φ ⁻¹' Metric.ball (0 : Fin m → ℝ) r_e
    have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).const_smul ρ
    have hUσ_open : IsOpen U_σ := Metric.isOpen_ball.preimage hφ_cont
    have hΔ_sub_Uσ : stdEuclideanSimplex m ⊆ U_σ := fun x hx ↦ by
      change dist (ρ • (x - bary)) 0 < r_e
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have hxb : ‖x - bary‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        have hx0 : 0 ≤ x j := hx.1 j
        have hx1 : x j ≤ 1 := (Finset.single_le_sum (fun i _ ↦ hx.1 i) (Finset.mem_univ j)).trans
          hx.2
        have hb0 : 0 ≤ bary j := by dsimp only [bary]; positivity
        have hb1 : bary j ≤ 1 := by
          dsimp only [bary]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos m
        exact ⟨by linarith, by linarith⟩
      dsimp only [ρ]; nlinarith
    have hUσ_Ωe : ∀ x ∈ U_σ, φ x ∈ Ω_e := fun x hx ↦ hball_re_sub (Metric.ball_subset_closedBall hx)
    let g₀ : (Fin m → ℝ) → W := fun x ↦
      if x ∈ U_σ then e₀W.symm (v₀ + realCoordEquiv d (φ x)) else p₀
    have hg₀_eq : ∀ x ∈ U_σ, g₀ x = e₀W.symm (v₀ + realCoordEquiv d (φ x)) := fun x hx ↦ by
      simp [g₀, hx]
    have hg₀_cont : ContinuousOn g₀ U_σ :=
      (e₀W.continuousOn_symm.comp
        (continuous_const.add ((realCoordEquiv d).continuous.comp hφ_cont)).continuousOn
        fun x hx ↦ hUσ_Ωe x hx).congr fun x hx ↦ hg₀_eq x hx
    have hg₀_cd : ∀ e ∈ atlas (Fin d → ℂ) W,
        ContDiffOn ℝ ∞ (e ∘ g₀) (U_σ ∩ g₀ ⁻¹' e.source) := by
      intro e he x ⟨hxU, hxe⟩
      have hopenV : IsOpen (U_σ ∩ g₀ ⁻¹' e.source) :=
        hg₀_cont.isOpen_inter_preimage hUσ_open e.open_source
      have htr : ContDiffAt ℝ ∞ (e₀W.symm.trans e) (v₀ + realCoordEquiv d (φ x)) :=
        (realChartTransition_contDiffOn he₀W he).contDiffAt
          ((e₀W.symm.trans e).open_source.mem_nhds ⟨hUσ_Ωe x hxU, by
            change e₀W.symm (v₀ + realCoordEquiv d (φ x)) ∈ e.source
            rw [← hg₀_eq x hxU]; exact hxe⟩)
      have haff_cd : ContDiffAt ℝ ∞ (fun y ↦ v₀ + realCoordEquiv d (φ y)) x :=
        contDiffAt_const.add ((realCoordEquiv d).contDiff.contDiffAt.comp x
          ((contDiffAt_id.sub contDiffAt_const).const_smul ρ))
      have hev : (e ∘ g₀) =ᶠ[𝓝 x]
          ((e₀W.symm.trans e) ∘ (fun y ↦ v₀ + realCoordEquiv d (φ y))) := by
        filter_upwards [hopenV.mem_nhds ⟨hxU, hxe⟩] with y hy
        change e (g₀ y) = e (e₀W.symm (v₀ + realCoordEquiv d (φ y)))
        rw [hg₀_eq y hy.1]
      exact ((htr.comp x haff_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    let σ₀_cont : C(StdSimplex ℝ (Fin (m + 1)), W) :=
      ⟨fun t ↦ g₀ (stdToEuclideanSimplex m t),
        hg₀_cont.comp_continuous (continuous_stdToEuclideanSimplex m)
          (fun t ↦ hΔ_sub_Uσ (stdToEuclideanSimplex_mem m t))⟩
    let σ₀_raw : (TopCat.toSSet.obj (TopCat.of W)) _⦋m⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)).symm σ₀_cont
    have hσ₀_agree : ∀ (x : Fin m → ℝ) (hx : x ∈ stdEuclideanSimplex m),
        g₀ x = (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌) σ₀_raw)
          (simplexEmbedToStd m ⟨x, hx⟩) := fun x hx ↦ by
      dsimp only [σ₀_raw, σ₀_cont]
      rw [Equiv.apply_symm_apply]
      change g₀ x = g₀ (stdToEuclideanSimplex m (simplexEmbedToStd m ⟨x, hx⟩))
      rw [stdToEuclideanSimplex_simplexEmbedToStd]
    let σ₀ : (smoothSimplexFamily (Fin d → ℂ) W).Simplex m :=
      ⟨σ₀_raw, ⟨U_σ, g₀, hUσ_open, hΔ_sub_Uσ, hg₀_cont, hσ₀_agree, hg₀_cd⟩⟩
    -- Every boundary face `δ_i σ₀` lies strictly outside `K₀_W`!
    have hface_miss : ∀ (i : Fin (m + 1)) (t : StdSimplex ℝ (Fin m)),
        (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m - 1⦌)
          ((contSimplexFamily W).face i ⟨σ₀_raw, trivial⟩).val) t ∈ K₀_Wᶜ := by
      intro i t hmem
      let t_m : StdSimplex ℝ (Fin (m + 1)) :=
        StdSimplex.map (SimplexCategory.δ i).toOrderHom t
      let x : Fin m → ℝ := stdToEuclideanSimplex m t_m
      have hxΔ : x ∈ stdEuclideanSimplex m := stdToEuclideanSimplex_mem m t_m
      have hx_not_int : x ∉ stdEuclideanSimplexInterior m := by
        intro hint
        have hpos_i : 0 < simplexEmbed m x i := by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · rw [simplexEmbed_zero]; linarith [hint.2]
          · rw [simplexEmbed_succ]; exact hint.1 j
        have hzero_i : simplexEmbed m x i = 0 := by
          have h1 : (simplexEmbedToStd m ⟨x, hxΔ⟩).weights i = t_m.weights i := by
            rw [simplexEmbedToStd_stdToEuclideanSimplex]
          rw [simplexEmbedToStd_weights] at h1
          rw [h1]
          change (StdSimplex.map (SimplexCategory.δ i).toOrderHom t).weights i = 0
          change Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom t.weights i = 0
          apply Finsupp.mapDomain_of_notMem_range
          rintro ⟨a, ha⟩
          exact Fin.succAbove_ne i a ha
        linarith
      have hx_gt : δ < ‖x - bary‖ := by
        by_contra hle; push Not at hle
        exact hx_not_int (hcb_bary_sub (by rwa [Metric.mem_closedBall, dist_eq_norm]))
      have hpt : (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m - 1⦌)
          ((contSimplexFamily W).face i ⟨σ₀_raw, trivial⟩).val) t = g₀ x := rfl
      rw [hpt] at hmem
      have hcoord : (realCoordEquiv d).symm (e₀W (g₀ x) - v₀) = φ x := by
        rw [hg₀_eq x (hΔ_sub_Uσ hxΔ), e₀W.right_inv (hUσ_Ωe x (hΔ_sub_Uσ hxΔ)),
          add_sub_cancel_left, (realCoordEquiv d).symm_apply_apply]
      have hnorm_lt : ‖φ x‖ < ρ * (δ / 2) := by
        have h1 : (realCoordEquiv d).symm (e₀W (g₀ x) - v₀) ∈
            Metric.ball (0 : Fin m → ℝ) (ρ * (δ / 2)) := (hK₀_VW hmem).2
        rw [hcoord, Metric.mem_ball, dist_zero_right] at h1
        exact h1
      have hnorm_eq : ‖φ x‖ = ρ * ‖x - bary‖ := by
        dsimp only [φ]; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      rw [hnorm_eq] at hnorm_lt
      nlinarith
    -- Build well-defined evaluation functionals `evℚ` and `evℂ` on `H^{2d}(W, K₀_Wᶜ)` at `σ₀`!
    let evℚ : (contSimplexFamily W).RelativeCohomology ℚ K₀_Wᶜ m →ₗ[ℚ] ℚ :=
      Submodule.liftQ (((contSimplexFamily W).relativeCochainComplex ℚ K₀_Wᶜ).B m)
        { toFun := fun φ ↦ φ.val.val ⟨σ₀_raw, trivial⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (by
          intro φ hφ
          rw [LinearMap.mem_ker]
          change φ.val.val ⟨σ₀_raw, trivial⟩ = 0
          obtain ⟨ψ, hψ⟩ := hφ
          have hval : φ.val.val ⟨σ₀_raw, trivial⟩ =
              ∑ i : Fin (m + 1), ((-1 : ℚ) ^ i.val) *
                ψ.val ((contSimplexFamily W).face i ⟨σ₀_raw, trivial⟩) := by
            have := congrFun (congrArg Subtype.val hψ) ⟨σ₀_raw, trivial⟩
            exact this.symm
          rw [hval]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hmiss : (contSimplexFamily W).simplexRange
              ((contSimplexFamily W).face i ⟨σ₀_raw, trivial⟩) ⊆ K₀_Wᶜ := by
            rintro _ ⟨t, rfl⟩; exact hface_miss i t
          rw [ψ.prop _ hmiss, mul_zero])
    let evℂ : (smoothSimplexFamily (Fin d → ℂ) W).RelativeCohomology ℂ K₀_Wᶜ m →ₗ[ℂ] ℂ :=
      Submodule.liftQ (((smoothSimplexFamily (Fin d → ℂ) W).relativeCochainComplex ℂ K₀_Wᶜ).B m)
        { toFun := fun φ ↦ φ.val.val σ₀
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (by
          intro φ hφ
          rw [LinearMap.mem_ker]
          change φ.val.val σ₀ = 0
          obtain ⟨ψ, hψ⟩ := hφ
          have hval : φ.val.val σ₀ =
              ∑ i : Fin (m + 1), ((-1 : ℂ) ^ i.val) *
                ψ.val ((smoothSimplexFamily (Fin d → ℂ) W).face i σ₀) := by
            have := congrFun (congrArg Subtype.val hψ) σ₀
            exact this.symm
          rw [hval]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hmiss : (smoothSimplexFamily (Fin d → ℂ) W).simplexRange
              ((smoothSimplexFamily (Fin d → ℂ) W).face i σ₀) ⊆ K₀_Wᶜ := by
            rintro _ ⟨t, rfl⟩; exact hface_miss i t
          rw [ψ.prop _ hmiss, mul_zero])
    have hev_compat : ∀ x : (contSimplexFamily W).RelativeCohomology ℚ K₀_Wᶜ m,
        evℂ (relativeSingularToSmoothSingular (Fin d → ℂ) W K₀_Wᶜ m (complexificationMap _ x)) =
          (evℚ x : ℂ) := fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [((contSimplexFamily W).relativeCochainComplex ℚ K₀_Wᶜ).mk_eq_mkClass z]
      change evℂ (relativeSingularToSmoothSingular (Fin d → ℂ) W K₀_Wᶜ m (1 ⊗ₜ[ℚ] _)) = _
      rw [relativeSingularToSmoothSingular_tmul, one_smul]
      rfl
    -- Pick `r_b > 0` so the `e₀W`-bump `f_bump` has support strictly inside `e₀W '' K₀_W` and
    -- inside `v₀ + realCoordEquiv d '' ball 0 (ρ * (δ / 2))`!
    let U_b : Set (Fin d → ℂ) :=
      (e₀W.target ∩ (fun w ↦ (realCoordEquiv d).symm (c (e₀W.symm w).val - w₀)) ⁻¹'
        Metric.ball (0 : Fin m → ℝ) r_K) ∩
      ((fun w ↦ (realCoordEquiv d).symm (w - v₀)) ⁻¹'
        Metric.ball (0 : Fin m → ℝ) (ρ * (δ / 2)))
    have hUb_open : IsOpen U_b := by
      have h1 : ContinuousOn (fun w ↦ (realCoordEquiv d).symm (c (e₀W.symm w).val - w₀))
          e₀W.target :=
        ((realCoordEquiv d).symm.continuous.comp
          (continuous_id.sub continuous_const)).continuousOn.comp
          (c.continuousOn.comp (continuous_subtypeVal.comp_continuousOn e₀W.continuousOn_symm)
            fun w _ ↦ hW_sub (e₀W.symm w).prop)
          fun _ _ ↦ Set.mem_univ _
      exact (h1.isOpen_inter_preimage e₀W.open_target Metric.isOpen_ball).inter
        (Metric.isOpen_ball.preimage ((realCoordEquiv d).symm.continuous.comp
          (continuous_id.sub continuous_const)))
    have hv₀_Ub : v₀ ∈ U_b := by
      have hv₀_t : v₀ ∈ e₀W.target := e₀W.map_source (mem_chart_source _ p₀)
      have hsym0 : e₀W.symm v₀ = p₀ := e₀W.left_inv (mem_chart_source _ p₀)
      refine ⟨⟨hv₀_t, ?_⟩, ?_⟩
      · change (realCoordEquiv d).symm (c (e₀W.symm v₀).val - w₀) ∈ Metric.ball 0 r_K
        rw [hsym0]; change (realCoordEquiv d).symm (w₀ - w₀) ∈ Metric.ball 0 r_K
        rw [sub_self, map_zero]; exact Metric.mem_ball_self hr_K_pos
      · change (realCoordEquiv d).symm (v₀ - v₀) ∈ Metric.ball 0 (ρ * (δ / 2))
        rw [sub_self, map_zero]; exact Metric.mem_ball_self (by positivity)
    have hpre_Ub_open :
        IsOpen ((fun u : EuclideanSpace ℝ (Fin m) ↦ v₀ + eucCoordEquiv d u) ⁻¹' U_b) :=
      hUb_open.preimage (continuous_const.add (eucCoordEquiv d).continuous)
    have h0_pre_Ub : (0 : EuclideanSpace ℝ (Fin m)) ∈
        (fun u : EuclideanSpace ℝ (Fin m) ↦ v₀ + eucCoordEquiv d u) ⁻¹' U_b := by
      change v₀ + eucCoordEquiv d 0 ∈ U_b
      rw [map_zero, add_zero]; exact hv₀_Ub
    obtain ⟨r_b_open, hr_b_open_pos, hr_b_open_sub⟩ :=
      Metric.isOpen_iff.mp hpre_Ub_open 0 h0_pre_Ub
    let r_b : ℝ := r_b_open / 2
    have hrb_pos : 0 < r_b := half_pos hr_b_open_pos
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
      ⟨r_b / 2, r_b, half_pos hrb_pos, half_lt_self hrb_pos⟩
    let f_bump : (Fin d → ℂ) → ℝ := fun w ↦ χ ((eucCoordEquiv d).symm (w - v₀))
    have hf_bump_cd : ContDiff ℝ ∞ f_bump :=
      χ.contDiff.comp ((eucCoordEquiv d).symm.contDiff.comp (contDiff_id.sub contDiff_const))
    have hf_bump_nn : ∀ w, 0 ≤ f_bump w := fun _ ↦ χ.nonneg
    have hf_bump_Ub : ∀ w, f_bump w ≠ 0 → w ∈ U_b := by
      intro w hne
      have hle : ‖(eucCoordEquiv d).symm (w - v₀)‖ ≤ r_b := by
        by_contra hgt; push Not at hgt
        exact hne (χ.zero_of_le_dist (by rw [dist_zero_right]; exact hgt.le))
      have hmem : (eucCoordEquiv d).symm (w - v₀) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_b_open := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp only [r_b] at hle; linarith
      have h1 := hr_b_open_sub hmem
      change v₀ + eucCoordEquiv d ((eucCoordEquiv d).symm (w - v₀)) ∈ U_b at h1
      rwa [(eucCoordEquiv d).apply_symm_apply, add_sub_cancel] at h1
    have hf_bump_supp : ∀ w, f_bump w ≠ 0 → w ∈ e₀W.target ∧ e₀W.symm w ∈ K₀_W := fun w hne ↦ by
      have hUb := hf_bump_Ub w hne
      refine ⟨hUb.1.1, ?_⟩
      change (realCoordEquiv d).symm (c (e₀W.symm w).val - w₀) ∈ Metric.closedBall 0 r_K
      exact Metric.ball_subset_closedBall hUb.1.2
    -- Build `ω_raw : CompactCInfForm (Fin d → ℂ) W m` by pulling back `(f_bump w) • stdTopAltForm`
    -- along the actual atlas chart `e₀W ∈ atlas (Fin d → ℂ) W`!
    let ω_raw_form : RealCInfForm (Fin d → ℂ) W m :=
      { inChart := fun eW _ w ↦
          if w ∈ eW.target ∧ eW.symm w ∈ e₀W.source then
            (f_bump (e₀W (eW.symm w)) : ℂ) •
              (stdTopAltForm d).compContinuousLinearMap (fderiv ℝ (eW.symm.trans e₀W) w)
          else 0
        zero_outside := fun _ _ _ hw ↦ by simp [hw]
        contDiffOn := fun eW heW w hw ↦ by
          by_cases hsrc : eW.symm w ∈ e₀W.source
          · have hopenV : IsOpen (eW.symm.trans e₀W).source := (eW.symm.trans e₀W).open_source
            have hwV : w ∈ (eW.symm.trans e₀W).source := ⟨hw, hsrc⟩
            have htr_cd : ContDiffOn ℝ ∞ (eW.symm.trans e₀W) (eW.symm.trans e₀W).source :=
              realChartTransition_contDiffOn heW he₀W
            have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (eW.symm.trans e₀W)) w := by
              have hfw := htr_cd.fderivWithin hopenV.uniqueDiffOn (m := ∞) (by simp)
              have hev : fderiv ℝ (eW.symm.trans e₀W) =ᶠ[𝓝 w]
                  fderivWithin ℝ (eW.symm.trans e₀W) (eW.symm.trans e₀W).source := by
                filter_upwards [hopenV.mem_nhds hwV] with v hv
                exact (fderivWithin_of_isOpen hopenV hv).symm
              exact (hfw.contDiffAt (hopenV.mem_nhds hwV)).congr_of_eventuallyEq hev
            have hfb_at : ContDiffAt ℝ ∞ (fun u ↦ (f_bump ((eW.symm.trans e₀W) u) : ℂ)) w :=
              Complex.ofRealCLM.contDiff.contDiffAt.comp w
                (hf_bump_cd.contDiffAt.comp w (htr_cd.contDiffAt (hopenV.mem_nhds hwV)))
            have halt_cd : ContDiffAt ℝ ∞
                (fun u ↦ (stdTopAltForm d).compContinuousLinearMap
                  (fderiv ℝ (eW.symm.trans e₀W) u)) w := by
              have hcm : ContDiff ℝ ∞
                  (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                    (stdTopAltForm d).compContinuousLinearMap L) := by
                let b := Module.finBasis ℝ (Fin d → ℂ)
                let coords : ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ]
                    ((Fin m → Fin (Module.finrank ℝ (Fin d → ℂ))) → ℂ) :=
                  { toFun := fun η t ↦ η (b ∘ t)
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun _ _ ↦ rfl }
                have hcoords_inj : Function.Injective coords := by
                  intro η₁ η₂ hEq; ext v
                  have hb_exp : ∀ (η : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (u : Fin m → Fin d → ℂ),
                      η u = ∑ t : Fin m → Fin (Module.finrank ℝ (Fin d → ℂ)),
                        (∏ j : Fin m, b.repr (u j) (t j)) • η (b ∘ t) := fun η u ↦ by
                    have hu : u = fun j ↦ ∑ i, b.repr (u j) i • b i :=
                      funext fun j ↦ (b.sum_repr (u j)).symm
                    conv_lhs => rw [hu]
                    change η.toAlternatingMap.toMultilinearMap
                        (fun j ↦ ∑ i ∈ Finset.univ, b.repr (u j) i • b i) = _
                    rw [MultilinearMap.map_sum_finset]
                    refine Finset.sum_congr rfl fun t _ ↦ ?_
                    change η (fun j ↦ b.repr (u j) (t j) • b (t j)) = _
                    rw [η.map_smul_univ]; rfl
                  rw [hb_exp η₁ v, hb_exp η₂ v]
                  exact Finset.sum_congr rfl fun t _ ↦ congrArg _ (congrFun hEq t)
                have : Module.Finite ℝ ((Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) :=
                  Module.Finite.of_injective coords hcoords_inj
                obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
                  (LinearMap.ker_eq_bot.mpr hcoords_inj)
                let recCLM := recLin.toContinuousLinearMap
                have hcd_coords : ContDiff ℝ ∞
                    (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                      coords ((stdTopAltForm d).compContinuousLinearMap L)) := by
                  rw [contDiff_pi]; intro t
                  change ContDiff ℝ ∞ (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                    stdTopAltForm d (fun j ↦ L (b (t j))))
                  have h1 : ContDiff ℝ ∞ (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                      (fun j : Fin m ↦ L (b (t j)))) :=
                    contDiff_pi.mpr fun j ↦
                      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (b (t j))).contDiff
                  exact (stdTopAltForm d).toContinuousMultilinearMap.contDiff.comp h1
                have hcd_eq :
                    (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                      recCLM (coords ((stdTopAltForm d).compContinuousLinearMap L))) =
                    (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦
                      (stdTopAltForm d).compContinuousLinearMap L) :=
                  funext fun L ↦ LinearMap.congr_fun hrec _
                rw [← hcd_eq]
                exact recCLM.contDiff.comp hcd_coords
              exact hcm.contDiffAt.comp w hfd_cd
            have hev : (fun u ↦ if u ∈ eW.target ∧ eW.symm u ∈ e₀W.source then
                  (f_bump (e₀W (eW.symm u)) : ℂ) •
                    (stdTopAltForm d).compContinuousLinearMap (fderiv ℝ (eW.symm.trans e₀W) u)
                  else 0) =ᶠ[𝓝 w]
                (fun u ↦ (f_bump ((eW.symm.trans e₀W) u) : ℂ) •
                  (stdTopAltForm d).compContinuousLinearMap (fderiv ℝ (eW.symm.trans e₀W) u)) := by
              filter_upwards [hopenV.mem_nhds hwV] with u hu
              split_ifs with hcond
              · rfl
              · exact (hcond ⟨hu.1, hu.2⟩).elim
            exact ((hfb_at.smul halt_cd).congr_of_eventuallyEq hev).contDiffWithinAt
          · have hopen_out : IsOpen (eW.target ∩ eW.symm ⁻¹' K₀_Wᶜ) :=
              eW.isOpen_inter_preimage_symm hK₀_W.isClosed.isOpen_compl
            have hw_out : w ∈ eW.target ∩ eW.symm ⁻¹' K₀_Wᶜ :=
              ⟨hw, fun hmem ↦ hsrc (hK₀_e₀ hmem)⟩
            have hev0 : (fun u ↦ if u ∈ eW.target ∧ eW.symm u ∈ e₀W.source then
                  (f_bump (e₀W (eW.symm u)) : ℂ) •
                    (stdTopAltForm d).compContinuousLinearMap (fderiv ℝ (eW.symm.trans e₀W) u)
                  else 0) =ᶠ[𝓝 w] (fun _ ↦ 0) := by
              filter_upwards [hopen_out.mem_nhds hw_out] with u hu
              split_ifs with hcond
              · have hfb0 : f_bump (e₀W (eW.symm u)) = 0 := by
                  by_contra hne
                  have hmemK := (hf_bump_supp _ hne).2
                  rw [e₀W.left_inv hcond.2] at hmemK
                  exact hu.2 hmemK
                rw [hfb0, Complex.ofReal_zero, zero_smul]
              · rfl
            exact (contDiffAt_const.congr_of_eventuallyEq hev0).contDiffWithinAt
        pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
          have hw1 : w ∈ e₁.target := hw.1
          have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
          have hsym : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
          by_cases hsrc : e₁.symm w ∈ e₀W.source
          · have hcond1 : w ∈ e₁.target ∧ e₁.symm w ∈ e₀W.source := ⟨hw1, hsrc⟩
            have hcond2 : (e₁.symm.trans e₂) w ∈ e₂.target ∧
                e₂.symm ((e₁.symm.trans e₂) w) ∈ e₀W.source := ⟨hw2, hsym.symm ▸ hsrc⟩
            simp only [hcond1, hcond2, hsym]
            have hchain : fderiv ℝ (e₁.symm.trans e₀W) w =
                (fderiv ℝ (e₂.symm.trans e₀W) ((e₁.symm.trans e₂) w)).comp
                  (fderiv ℝ (e₁.symm.trans e₂) w) := by
              have hopen := (e₁.symm.trans e₂).open_source
              have hev : (e₁.symm.trans e₀W) =ᶠ[𝓝 w]
                  ((e₂.symm.trans e₀W) ∘ (e₁.symm.trans e₂)) := by
                filter_upwards [hopen.mem_nhds hw] with u hu
                have hu2 : e₁.symm u ∈ e₂.source := hu.2
                change e₀W (e₁.symm u) = e₀W (e₂.symm (e₂ (e₁.symm u)))
                rw [e₂.left_inv hu2]
              have hd_tr : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
                ((realChartTransition_contDiffOn he₁ he₂).contDiffAt
                  (hopen.mem_nhds hw)).differentiableAt (by simp)
              have hd_2 : DifferentiableAt ℝ (e₂.symm.trans e₀W) ((e₁.symm.trans e₂) w) :=
                ((realChartTransition_contDiffOn he₂ he₀W).contDiffAt
                  ((e₂.symm.trans e₀W).open_source.mem_nhds hcond2)).differentiableAt (by simp)
              rw [hev.fderiv_eq, fderiv_comp w hd_2 hd_tr]
            rw [hchain]; ext v; rfl
          · have hcond1 : ¬(w ∈ e₁.target ∧ e₁.symm w ∈ e₀W.source) := fun h ↦ hsrc h.2
            have hcond2 : ¬((e₁.symm.trans e₂) w ∈ e₂.target ∧
                e₂.symm ((e₁.symm.trans e₂) w) ∈ e₀W.source) := fun h ↦ hsrc (hsym ▸ h.2)
            simp only [hcond1, hcond2, ↓reduceIte]; ext v; rfl }
    have hω_raw_supp : ∀ p ∉ K₀_W, ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ))
        (heW : eW ∈ atlas (Fin d → ℂ) W), p ∈ eW.source → ω_raw_form.inChart eW heW (eW p) = 0 := by
      intro p hp eW heW hpe
      change (if eW p ∈ eW.target ∧ eW.symm (eW p) ∈ e₀W.source then _ else 0) = 0
      split_ifs with hcond
      · rw [eW.left_inv hpe]
        have hfb0 : f_bump (e₀W p) = 0 := by
          by_contra hne
          have hmemK := (hf_bump_supp (e₀W p) hne).2
          rw [e₀W.left_inv (eW.left_inv hpe ▸ hcond.2)] at hmemK
          exact hp hmemK
        rw [hfb0, Complex.ofReal_zero, zero_smul]
      · rfl
    let ω_raw : CompactCInfForm (Fin d → ℂ) W m := ⟨ω_raw_form, K₀_W, hK₀_W, hω_raw_supp⟩
    have he₀W_inChart : ∀ w ∈ e₀W.target,
        ω_raw.val.inChart e₀W he₀W w = (f_bump w : ℂ) • stdTopAltForm d := fun w hw ↦ by
      change (if w ∈ e₀W.target ∧ e₀W.symm w ∈ e₀W.source then _ else 0) = _
      split_ifs with hcond
      · rw [e₀W.right_inv hw]
        have hev : (e₀W.symm.trans e₀W) =ᶠ[𝓝 w] id := by
          filter_upwards [e₀W.open_target.mem_nhds hw] with u hu; exact e₀W.right_inv hu
        rw [hev.fderiv_eq, fderiv_id]
        ext v; rfl
      · exact (hcond ⟨hw, e₀W.map_target hw⟩).elim
    -- Compute (A) `compactManifoldIntegral d W ω_raw = (I_real : ℂ)` with `I_real > 0`:
    let I_real : ℝ := ∫ w : Fin d → ℂ, f_bump w
    have hfb_cs : HasCompactSupport f_bump :=
      χ.hasCompactSupport.comp_homeomorph
        ((Homeomorph.subRight v₀).trans (eucCoordEquiv d).symm.toHomeomorph)
    have hfb_int : MeasureTheory.Integrable f_bump :=
      hf_bump_cd.continuous.integrable_of_hasCompactSupport hfb_cs
    have hI_pos : 0 < I_real := by
      have hpos0 : 0 < f_bump v₀ := by
        dsimp only [f_bump]
        rw [sub_self, map_zero,
          χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
        exact zero_lt_one
      exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
        hf_bump_cd.continuous hfb_int hf_bump_nn hpos0.ne'
    have hint_M : compactManifoldIntegral d W ω_raw = (I_real : ℂ) := by
      rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset he₀W ω_raw hK₀_W hK₀_e₀
        (fun e' he' w hw hnot ↦ CompactCInfForm.vanish_inChart hω_raw_supp e' he' hw hnot)]
      dsimp only [chartIntegral]
      have hcongr : (∫ w in e₀W.target,
          ((cinfFormEquivReal d W m).symm ω_raw.val).inChart e₀W he₀W w (stdRealBasis d)) =
          ∫ w in e₀W.target, (f_bump w : ℂ) :=
        MeasureTheory.setIntegral_congr_fun e₀W.open_target.measurableSet fun w hw ↦ by
          change ω_raw.val.inChart e₀W he₀W w (stdRealBasis d) = (f_bump w : ℂ)
          rw [he₀W_inChart w hw]
          change (f_bump w : ℂ) * stdTopAltForm d (stdRealBasis d) = (f_bump w : ℂ)
          rw [stdTopAltForm_stdRealBasis, mul_one]
      rw [hcongr]
      have hout : ∀ w ∉ e₀W.target, (f_bump w : ℂ) = 0 := fun w hw ↦ by
        by_contra hne
        have hfb_ne : f_bump w ≠ 0 := fun h0 ↦ hne (by rw [h0, Complex.ofReal_zero])
        exact hw (hf_bump_supp w hfb_ne).1
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      exact Complex.ofRealCLM.integral_comp_comm hfb_int
    -- Compute (B) `realCInfSimplexIntegral σ₀ ω_raw.val = (I_real : ℂ)`!
    have hint_σ : realCInfSimplexIntegral (Fin d → ℂ) W m σ₀ ω_raw.val = (I_real : ℂ) := by
      rw [realCInfSimplexIntegral_eq_of_ext σ₀ hUσ_open hΔ_sub_Uσ hg₀_cont hσ₀_agree hg₀_cd
        ω_raw.val]
      change ∫ x in stdEuclideanSimplex m,
        realPullbackAlongSmoothMap (Fin d → ℂ) W m m U_σ g₀ ω_raw.val x
          (fun j ↦ Pi.single j (1 : ℝ)) = (I_real : ℂ)
      have hpt_σ : ∀ x ∈ stdEuclideanSimplex m,
          realPullbackAlongSmoothMap (Fin d → ℂ) W m m U_σ g₀ ω_raw.val x
            (fun j ↦ Pi.single j (1 : ℝ)) =
            (ρ ^ m : ℂ) * (f_bump (v₀ + realCoordEquiv d (φ x)) : ℂ) := fun x hx ↦ by
        have hxU : x ∈ U_σ := hΔ_sub_Uσ hx
        have hgx_src : g₀ x ∈ e₀W.source := by
          rw [hg₀_eq x hxU]; exact e₀W.map_target (hUσ_Ωe x hxU)
        rw [realPullbackAlongSmoothMap_chart_indep hUσ_open hg₀_cont hg₀_cd ω_raw.val he₀W hxU
          hgx_src]
        have heg₀ : ∀ y ∈ U_σ, e₀W (g₀ y) = v₀ + realCoordEquiv d (φ y) := fun y hy ↦ by
          rw [hg₀_eq y hy, e₀W.right_inv (hUσ_Ωe y hy)]
        have hev_eg : (e₀W ∘ g₀) =ᶠ[𝓝 x] fun y ↦ v₀ + ρ • realCoordEquiv d (y - bary) := by
          filter_upwards [hUσ_open.mem_nhds hxU] with y hy
          change e₀W (g₀ y) = _
          rw [heg₀ y hy]; dsimp only [φ]; rw [map_smul]
        have hfd_eg : fderiv ℝ (e₀W ∘ g₀) x = ρ • (realCoordEquiv d).toContinuousLinearMap := by
          rw [hev_eg.fderiv_eq]
          have h1 : HasFDerivAt (fun y : Fin m → ℝ ↦ v₀ + ρ • realCoordEquiv d (y - bary))
              (ρ • (realCoordEquiv d).toContinuousLinearMap) x := by
            have ha := ((realCoordEquiv d).toContinuousLinearMap.hasFDerivAt (x := x - bary)).comp x
              ((hasFDerivAt_id x).sub (hasFDerivAt_const bary x))
            simpa using (hasFDerivAt_const v₀ x).add (ha.const_smul ρ)
          exact h1.fderiv
        rw [heg₀ x hxU, he₀W_inChart _ (hUσ_Ωe x hxU), hfd_eg]
        change (f_bump (v₀ + realCoordEquiv d (φ x)) : ℂ) *
            stdTopAltForm d (fun j ↦ ρ • realCoordEquiv d (Pi.single j (1 : ℝ))) = _
        have hbasis : (fun j : Fin m ↦ ρ • realCoordEquiv d (Pi.single j (1 : ℝ))) =
            fun j ↦ ρ • stdRealBasis d j := funext fun j ↦ by
          rw [stdRealBasis_eq_realCoordEquiv_single]
        rw [hbasis, (stdTopAltForm d).map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, stdTopAltForm_stdRealBasis, Complex.real_smul, Complex.ofReal_pow]
        ring
      rw [MeasureTheory.setIntegral_congr_fun (isCompact_stdEuclideanSimplex m).measurableSet hpt_σ]
      have hout_Δ : ∀ x ∉ stdEuclideanSimplex m,
          (ρ ^ m : ℂ) * (f_bump (v₀ + realCoordEquiv d (φ x)) : ℂ) = 0 := fun x hx ↦ by
        by_contra hne
        have hfb_ne : f_bump (v₀ + realCoordEquiv d (φ x)) ≠ 0 :=
          fun h0 ↦ hne (by rw [h0, Complex.ofReal_zero, mul_zero])
        have hmem := (hf_bump_Ub _ hfb_ne).2
        change (realCoordEquiv d).symm (v₀ + realCoordEquiv d (φ x) - v₀) ∈
          Metric.ball (0 : Fin m → ℝ) (ρ * (δ / 2)) at hmem
        rw [add_sub_cancel_left, (realCoordEquiv d).symm_apply_apply, Metric.mem_ball,
          dist_zero_right] at hmem
        have hxb : ‖x - bary‖ ≤ δ := by
          dsimp only [φ] at hmem
          rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at hmem
          nlinarith
        exact hx (stdEuclideanSimplexInterior_subset m
          (hcb_bary_sub (by rwa [Metric.mem_closedBall, dist_eq_norm])))
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout_Δ]
      have hscale : (∫ x : Fin m → ℝ, (ρ ^ m : ℂ) * (f_bump (v₀ + realCoordEquiv d (φ x)) : ℂ)) =
          ∫ y : Fin m → ℝ, (f_bump (v₀ + realCoordEquiv d y) : ℂ) := by
        have h1 : (∫ x : Fin m → ℝ, (ρ ^ m : ℂ) * (f_bump (v₀ + realCoordEquiv d (φ x)) : ℂ)) =
            (ρ ^ m : ℂ) •
              ∫ x : Fin m → ℝ, (f_bump (v₀ + realCoordEquiv d (ρ • (x - bary))) : ℂ) :=
          MeasureTheory.integral_const_mul _ _
        rw [h1, MeasureTheory.integral_sub_right_eq_self
          (fun x : Fin m → ℝ ↦ (f_bump (v₀ + realCoordEquiv d (ρ • x)) : ℂ)) bary]
        rw [Measure.integral_comp_smul volume
          (fun y : Fin m → ℝ ↦ (f_bump (v₀ + realCoordEquiv d y) : ℂ)) ρ]
        have hdim : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
        rw [hdim, _root_.abs_of_pos (inv_pos.mpr (pow_pos hρ_pos m)), Complex.real_smul,
          smul_eq_mul, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_pow,
          mul_inv_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hρ_pos.ne')), one_mul]
      rw [hscale]
      have hmp := (measurePreserving_realCoordEquiv d).integral_comp'
        (f := (realCoordEquiv d).toHomeomorph.toMeasurableEquiv)
        (g := fun w : Fin d → ℂ ↦ (f_bump (v₀ + w) : ℂ))
      change ∫ y : Fin (2 * d) → ℝ,
        (f_bump (v₀ + (realCoordEquiv d).toHomeomorph.toMeasurableEquiv y) : ℂ) = (I_real : ℂ)
      rw [hmp, MeasureTheory.integral_add_left_eq_self (fun w : Fin d → ℂ ↦ (f_bump w : ℂ)) v₀]
      exact Complex.ofRealCLM.integral_comp_comm hfb_int
    -- Rescale `η := ((I_real : ℂ)⁻¹) • ω_raw`, so `∫_W η = 1` AND `∫_{σ₀} η = 1`!
    let η : CompactCInfForm (Fin d → ℂ) W m := ((I_real : ℂ)⁻¹) • ω_raw
    have hI_ne : (I_real : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_pos.ne'
    have hη_int : compactManifoldIntegral d W η = 1 := by
      dsimp only [η]; rw [map_smul, hint_M, smul_eq_mul, inv_mul_cancel₀ hI_ne]
    have hη_σ : realCInfSimplexIntegral (Fin d → ℂ) W m σ₀ η.val = 1 := by
      dsimp only [η]
      change realCInfSimplexIntegral (Fin d → ℂ) W m σ₀ (((I_real : ℂ)⁻¹) • ω_raw.val) = 1
      rw [map_smul, hint_σ, smul_eq_mul, inv_mul_cancel₀ hI_ne]
    -- Lift `α` along `relativeToCompact_ℚ K₀_W`, set `q := evℚ α_rel`, conclude by 1D injectivity:
    obtain ⟨α_rel, hα_rel⟩ := hRat_bij.2 α
    let q : ℚ := evℚ α_rel
    refine ⟨η, q, hη_int, ?_⟩
    have hη_supp : ∀ p ∉ K₀_W, ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ))
        (heW : eW ∈ atlas (Fin d → ℂ) W), p ∈ eW.source → η.val.inChart eW heW (eW p) = 0 := by
      intro p hp eW heW hpe
      change ((I_real : ℂ)⁻¹) • ω_raw_form.inChart eW heW (eW p) = 0
      rw [hω_raw_supp p hp eW heW hpe, smul_zero]
    let φ_η : ((smoothSimplexFamily (Fin d → ℂ) W).relativeCochainComplex ℂ K₀_Wᶜ).obj m :=
      ⟨realCInfDeRhamCochainMap (Fin d → ℂ) W m η.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint η.val hη_supp σ hσ⟩
    have hφ_η_d : ((smoothSimplexFamily (Fin d → ℂ) W).relativeCochainComplex ℂ K₀_Wᶜ).d m φ_η =
        0 := by
      apply Subtype.ext
      change realSmoothSingularCoboundary (Fin d → ℂ) W m
        (realCInfDeRhamCochainMap (Fin d → ℂ) W m η.val) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap]
      have hd0 : realCInfExtDeriv (Fin d → ℂ) W m η.val = 0 :=
        congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η)
      rw [hd0, map_zero]
    let u_rel : (smoothSimplexFamily (Fin d → ℂ) W).RelativeCohomology ℂ K₀_Wᶜ m :=
      ((smoothSimplexFamily (Fin d → ℂ) W).relativeCochainComplex ℂ K₀_Wᶜ).mkClass φ_η hφ_η_d
    let v_rel : (smoothSimplexFamily (Fin d → ℂ) W).RelativeCohomology ℂ K₀_Wᶜ m :=
      relativeSingularToSmoothSingular (Fin d → ℂ) W K₀_Wᶜ m (complexificationMap _ α_rel)
    have hu_ev : evℂ u_rel = 1 := hη_σ
    have hv_ev : evℂ v_rel = (q : ℂ) := hev_compat α_rel
    have hev_inj : Function.Injective evℂ := by
      intro x₁ x₂ hEq
      have hdiff : evℂ (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hu_ne : eTop u_rel ≠ 0 := fun h0 ↦ by
        have : u_rel = 0 := eTop.injective (h0.trans (map_zero _).symm)
        rw [this, map_zero] at hu_ev; exact zero_ne_one hu_ev
      let lam : ℂ := eTop (x₁ - x₂) / eTop u_rel
      have hlam : x₁ - x₂ = lam • u_rel := by
        apply eTop.injective; rw [map_smul, smul_eq_mul]; exact (div_mul_cancel₀ _ hu_ne).symm
      rw [hlam, map_smul, hu_ev, smul_eq_mul, mul_one] at hdiff
      rw [hdiff, zero_smul] at hlam
      exact sub_eq_zero.mp hlam
    have hrel_eq : v_rel = (q : ℂ) • u_rel := by
      apply hev_inj
      rw [hv_ev, map_smul, hu_ev, smul_eq_mul, mul_one]
    have hLHS_push : (smoothSimplexFamily (Fin d → ℂ) W).relativeToCompact ℂ hK₀_W m v_rel =
        compactSingularToSmoothSingular (Fin d → ℂ) W m (complexificationMap _ α) := by
      rw [← hα_rel]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α_rel
      dsimp only [v_rel]
      rw [((contSimplexFamily W).relativeCochainComplex ℚ K₀_Wᶜ).mk_eq_mkClass z]
      change (smoothSimplexFamily (Fin d → ℂ) W).relativeToCompact ℂ hK₀_W m
          (relativeSingularToSmoothSingular (Fin d → ℂ) W K₀_Wᶜ m (1 ⊗ₜ[ℚ] _)) =
        compactSingularToSmoothSingular (Fin d → ℂ) W m (1 ⊗ₜ[ℚ] _)
      rw [relativeSingularToSmoothSingular_tmul, one_smul, SimplexFamily.relativeToCompact,
        SimpleCochainHom.cohom_mk, SimplexFamily.relativeToCompact, SimpleCochainHom.cohom_mk,
        compactSingularToSmoothSingular_tmul, one_smul]
      rfl
    have hRHS_push : (smoothSimplexFamily (Fin d → ℂ) W).relativeToCompact ℂ hK₀_W m u_rel =
        compactDeRhamToSmoothSingular (Fin d → ℂ) W m
          (compactCInfDeRhamClass η (compactCInfExtDeriv_top_eq_zero η)) := rfl
    rw [← hLHS_push, hrel_eq, map_smul, hRHS_push]

end LocalRationality

-- === BÖLÜM 3: Dışbükey-Grafik İyi Örtüsü & Kompakt Mayer–Vietoris Tümevarımı ===

section ChartConvexGoodCoverMV

private lemma mem_finset_inf_opens {α β : Type*} [TopologicalSpace β] {s : Finset α}
    (hs : s.Nonempty) (U : α → Opens β) (x : β) :
    x ∈ s.inf U ↔ ∀ i ∈ s, x ∈ U i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons]
    simp only [Opens.mem_inf, Finset.mem_cons, forall_eq_or_imp, ih]

private lemma mem_finset_sup_opens {α β : Type*} [TopologicalSpace β] (s : Finset α)
    (U : α → Opens β) (x : β) :
    x ∈ s.sup U ↔ ∃ i ∈ s, x ∈ U i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    simp only [Opens.mem_sup, Finset.mem_insert, exists_eq_or_imp, ih]

/-- An open set `W : Opens M` on a complex `d`-manifold is **chart-convex** if it lies inside a
single smooth-compatible chart `c` whose image `c.target ∩ c.symm ⁻¹' W` is convex. -/
def IsChartConvexOpen (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    (W : Opens M) : Prop :=
  ∃ (c : OpenPartialHomeomorph M (Fin d → ℂ)),
    IsSmoothChart d c ∧ (W : Set M) ⊆ c.source ∧
      Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M))

/-- A finite open cover `U : Fin r → Opens M` is a **chart-convex good cover** if every nonempty
finite intersection `s.inf U` (whenever nonempty as a subset of `M`) is chart-convex. -/
def IsChartConvexGoodCover (d : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    (r : ℕ) (U : Fin r → Opens M) : Prop :=
  Finset.univ.sup U = ⊤ ∧
    ∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
      IsChartConvexOpen d M (s.inf U)

/-- **Universal Finite Chart-Convex Good Cover for EVERY Smooth Projective Variety `X / Spec ℂ`**:
same Euclidean-ball cover as `exists_goodCover_smoothProjective`, directly retaining the chart and
convexity witnesses! -/
theorem exists_chartConvexGoodCover_smoothProjective {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∃ (r : ℕ) (U : Fin r → Opens (ComplexPoints toSpecC)),
      IsChartConvexGoodCover d r U := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  by_cases hne : Nonempty (ComplexPoints toSpecC)
  · let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
    let Φ := smoothProjectiveEuclideanEmbed e
    have hΦ_cont : Continuous Φ := (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).continuous
    have hloc := fun x ↦ exists_local_convex_ball_chart (d := d) e x
    let ρ : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose
    let η : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose_spec.choose
    have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ (hloc x).choose_spec.choose_spec.1
    have hη_pos : ∀ x, 0 < η x := fun x ↦ (hloc x).choose_spec.choose_spec.2.1
    have hρ_sub : ∀ x, Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) ⊆
        (chartAt (Fin d → ℂ) x).target :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.1
    have hpre_sub : ∀ x, Φ ⁻¹' Metric.ball (Φ x) (3 * η x) ⊆
        (chartAt (Fin d → ℂ) x).symm '' Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.1
    have hconv_loc : ∀ x p, p ∈ Metric.ball (Φ x) (3 * η x) →
        ConvexOn ℝ (Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x))
          (fun u ↦ ‖Φ ((chartAt (Fin d → ℂ) x).symm u) - p‖ ^ 2) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.2
    obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : ComplexPoints toSpecC ↦ Φ ⁻¹' Metric.ball (Φ x) (η x))
      (fun x ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hη_pos x)⟩)
    have hT_ne : T.Nonempty := by
      obtain ⟨x₀⟩ := hne
      obtain ⟨x, hxT, _⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ x₀))
      exact ⟨x, hxT⟩
    let r₀ : ℝ := (T.inf' hT_ne η) / 2
    have hr₀_pos : 0 < r₀ := by
      apply half_pos
      rw [Finset.lt_inf'_iff]
      exact fun x _ ↦ hη_pos x
    have hr₀_le : ∀ x ∈ T, r₀ ≤ η x / 2 := fun x hx ↦
      div_le_div_of_nonneg_right (Finset.inf'_le η hx) (by norm_num)
    obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun y : ComplexPoints toSpecC ↦ Φ ⁻¹' Metric.ball (Φ y) r₀)
      (fun y ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hr₀_pos⟩)
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let U : Fin S.card → Opens (ComplexPoints toSpecC) :=
      fun i ↦ ⟨Φ ⁻¹' Metric.ball (Φ (eS i).val) r₀, Metric.isOpen_ball.preimage hΦ_cont⟩
    refine ⟨S.card, U, ?_, ?_⟩
    · ext z
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨y, hyS, hyz⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ z))
      have hmem : z ∈ U (eS.symm ⟨y, hyS⟩) := by simpa [U] using hyz
      exact (Finset.le_sup (f := U) (Finset.mem_univ (eS.symm ⟨y, hyS⟩))) hmem
    · intro s hs ⟨z₀, hz₀⟩
      obtain ⟨x, hxT, hxz₀⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ z₀))
      have hz₀_dist : dist (Φ z₀) (Φ x) < η x := Metric.mem_ball.mp hxz₀
      have hcenter : ∀ i ∈ s, Φ (eS i).val ∈ Metric.ball (Φ x) (3 * η x) := fun i hi ↦ by
        have hz₀_i : dist (Φ z₀) (Φ (eS i).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z₀).mp hz₀ i hi)
        rw [Metric.mem_ball]
        have htri := dist_triangle (Φ (eS i).val) (Φ z₀) (Φ x)
        rw [dist_comm (Φ (eS i).val) (Φ z₀)] at htri
        linarith [hr₀_le x hxT, hη_pos x]
      let c := chartAt (Fin d → ℂ) x
      let B : Set (Fin d → ℂ) := Metric.ball (c x) (ρ x)
      have hW_ball : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.symm '' B := by
        intro z hz
        have ⟨i₀, hi₀⟩ := hs
        have hz_i₀ : dist (Φ z) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z).mp hz i₀ hi₀)
        have hz₀_i₀ : dist (Φ z₀) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z₀).mp hz₀ i₀ hi₀)
        have hzx : Φ z ∈ Metric.ball (Φ x) (3 * η x) := by
          rw [Metric.mem_ball]
          have h1 := dist_triangle (Φ z) (Φ (eS i₀).val) (Φ x)
          have h2 := dist_triangle (Φ (eS i₀).val) (Φ z₀) (Φ x)
          rw [dist_comm (Φ (eS i₀).val) (Φ z₀)] at h2
          linarith [hr₀_le x hxT, hη_pos x]
        exact hpre_sub x hzx
      have hW_src : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.source := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := hW_ball hz
        exact c.map_target (hρ_sub x hu)
      have hΩ_eq :
          c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) =
            B ∩ ⋂ i ∈ s, { u | u ∈ B ∧ ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2 } := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu_t, hu_W⟩
          obtain ⟨u', hu'B, hu'_eq⟩ := hW_ball hu_W
          have huB : u ∈ B := by
            have heq : u' = u := by
              have := congrArg c hu'_eq
              rwa [c.right_inv (hρ_sub x hu'B), c.right_inv hu_t] at this
            rwa [← heq]
          refine ⟨huB, fun i hi ↦ ⟨huB, ?_⟩⟩
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val‖ < r₀ := by
            have hmem := (mem_finset_inf_opens hs U _).mp hu_W i hi
            simpa [dist_eq_norm] using Metric.mem_ball.mp hmem
          exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
        · rintro ⟨huB, hall⟩
          refine ⟨hρ_sub x huB, (mem_finset_inf_opens hs U (c.symm u)).mpr fun i hi ↦ ?_⟩
          have hsq : ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2 := (hall i hi).2
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val‖ < r₀ := by
            nlinarith [norm_nonneg (Φ (c.symm u) - Φ (eS i).val)]
          simpa [U, Metric.mem_ball, dist_eq_norm] using hlt
      have hΩ_conv :
          Convex ℝ (c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _)) := by
        rw [hΩ_eq]
        refine (convex_ball (c x) (ρ x)).inter (convex_iInter fun i ↦ convex_iInter fun hi ↦ ?_)
        exact convex_sublevel_norm_sq (hconv_loc x (Φ (eS i).val) (hcenter i hi)) r₀
      exact ⟨c, isSmoothChart_of_mem_atlas (chart_mem_atlas _ x), hW_src, hΩ_conv⟩
  · refine ⟨0, Fin.elim0, ?_, ?_⟩
    · ext x; exact (hne ⟨x⟩).elim
    · intro _ _ ⟨x, _⟩; exact (hne ⟨x⟩).elim

/-- Helper: chart-convexity transfers directly to an open subset `W ≤ V` viewed as an open set
inside the submanifold `V : Opens M`! -/
private lemma isChartConvexOpen_preimage {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] {V W : Opens M} (hWV : W ≤ V)
    (hW : IsChartConvexOpen d M W)
    (hW_ne : ((⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ : Opens V) :
      Set V).Nonempty) :
    IsChartConvexOpen d V
      ⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ := by
  let _ := isManifold_real_infty d M
  obtain ⟨c, hc, hW_src, hconv⟩ := hW
  obtain ⟨z₀, _⟩ := hW_ne
  let cV : OpenPartialHomeomorph V (Fin d → ℂ) := c.subtypeRestr ⟨z₀⟩
  have hcV : IsSmoothChart d cV := by
    intro eV heV
    constructor
    · intro u hu
      let p : V := cV.symm u
      let eV_p := chartAt (Fin d → ℂ) p
      have heV_p : eV_p ∈ atlas (Fin d → ℂ) V := chart_mem_atlas _ p
      let eM := chartAt (Fin d → ℂ) p.val
      have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p.val
      have hopenN : IsOpen (cV.target ∩ cV.symm ⁻¹' (eV.source ∩ eV_p.source)) :=
        cV.isOpen_inter_preimage_symm (eV.open_source.inter eV_p.open_source)
      have huN : u ∈ cV.target ∩ cV.symm ⁻¹' (eV.source ∩ eV_p.source) :=
        ⟨hu.1, hu.2, mem_chart_source _ p⟩
      have hu_val : (cV.symm u).val = c.symm u := c.subtypeRestr_symm_apply ⟨z₀⟩ hu.1
      have hu_c : u ∈ (c.symm.trans eM).source :=
        ⟨hu.1.1, by
          change c.symm u ∈ eM.source
          rw [← hu_val]; exact mem_chart_source _ p.val⟩
      have htr1 : ContDiffAt ℝ ∞ (c.symm.trans eM) u :=
        (hc eM heM).1.contDiffAt ((c.symm.trans eM).open_source.mem_nhds hu_c)
      have htr2 : ContDiffAt ℝ ∞ (eV_p.symm.trans eV) (eV_p p) :=
        (realChartTransition_contDiffOn heV_p heV).contDiffAt
          ((eV_p.symm.trans eV).open_source.mem_nhds ⟨eV_p.map_source (mem_chart_source _ p), by
            change eV_p.symm (eV_p p) ∈ eV.source
            rw [eV_p.left_inv (mem_chart_source _ p)]; exact hu.2⟩)
      have hev : (cV.symm.trans eV) =ᶠ[𝓝 u] ((eV_p.symm.trans eV) ∘ (c.symm.trans eM)) := by
        filter_upwards [hopenN.mem_nhds huN] with v hv
        have hval : (cV.symm v).val = c.symm v := c.subtypeRestr_symm_apply ⟨z₀⟩ hv.1
        have h1 : (c.symm.trans eM) v = eV_p (cV.symm v) := by
          change eM (c.symm v) = eM (cV.symm v).val; rw [hval]
        change eV (cV.symm v) = eV (eV_p.symm ((c.symm.trans eM) v))
        rw [h1, eV_p.left_inv hv.2.2]
      have hmid : (c.symm.trans eM) u = eV_p p := by
        change eM (c.symm u) = eM p.val; rw [← hu_val]
      exact (((hmid ▸ htr2).comp u htr1).congr_of_eventuallyEq hev).contDiffWithinAt
    · intro u hu
      let p : V := eV.symm u
      let eV_p := chartAt (Fin d → ℂ) p
      have heV_p : eV_p ∈ atlas (Fin d → ℂ) V := chart_mem_atlas _ p
      let eM := chartAt (Fin d → ℂ) p.val
      have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p.val
      have hopenN : IsOpen (eV.target ∩ eV.symm ⁻¹' (cV.source ∩ eV_p.source)) :=
        eV.isOpen_inter_preimage_symm (cV.open_source.inter eV_p.open_source)
      have huN : u ∈ eV.target ∩ eV.symm ⁻¹' (cV.source ∩ eV_p.source) :=
        ⟨hu.1, hu.2, mem_chart_source _ p⟩
      have htr1 : ContDiffAt ℝ ∞ (eV.symm.trans eV_p) u :=
        (realChartTransition_contDiffOn heV heV_p).contDiffAt
          ((eV.symm.trans eV_p).open_source.mem_nhds
            ⟨hu.1, show eV.symm u ∈ eV_p.source from mem_chart_source _ p⟩)
      have htr2 : ContDiffAt ℝ ∞ (eM.symm.trans c) (eM p.val) :=
        (hc eM heM).2.contDiffAt
          ((eM.symm.trans c).open_source.mem_nhds ⟨eM.map_source (mem_chart_source _ p.val), by
            change eM.symm (eM p.val) ∈ c.source
            rw [eM.left_inv (mem_chart_source _ p.val)]
            have hsrc : p ∈ cV.source := hu.2
            rw [c.subtypeRestr_source ⟨z₀⟩] at hsrc
            exact hsrc⟩)
      have hev : (eV.symm.trans cV) =ᶠ[𝓝 u] ((eM.symm.trans c) ∘ (eV.symm.trans eV_p)) := by
        filter_upwards [hopenN.mem_nhds huN] with v hv
        have hv2 : (eV.symm v).val ∈ eM.source := by
          have h : eV.symm v ∈ (eM.subtypeRestr ⟨p⟩).source := hv.2.2
          rw [eM.subtypeRestr_source ⟨p⟩] at h
          exact h
        change c (eV.symm v).val = c (eM.symm (eM (eV.symm v).val))
        rw [eM.left_inv hv2]
      have hmid : (eV.symm.trans eV_p) u = eM p.val := rfl
      exact (((hmid ▸ htr2).comp u htr1).congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨cV, hcV, fun p hp ↦ ?_, ?_⟩
  · rw [c.subtypeRestr_source ⟨z₀⟩]; exact hW_src hp
  · have hEq : cV.target ∩ cV.symm ⁻¹'
        ((⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ : Opens V) :
          Set V) = c.target ∩ c.symm ⁻¹' (W : Set M) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Opens.coe_mk]
      constructor
      · rintro ⟨hwV, hwW⟩
        have hval : (cV.symm w).val = c.symm w := c.subtypeRestr_symm_apply ⟨z₀⟩ hwV
        rw [hval] at hwW
        exact ⟨hwV.1, hwW⟩
      · rintro ⟨hwt, hwW⟩
        have hwV : w ∈ cV.target :=
          ⟨hwt, by rw [Set.mem_preimage, V.openPartialHomeomorphSubtypeCoe_target]; exact hWV hwW⟩
        have hval : (cV.symm w).val = c.symm w := c.subtypeRestr_symm_apply ⟨z₀⟩ hwV
        exact ⟨hwV, by rw [hval]; exact hwW⟩
    rw [hEq]
    exact hconv

/-- Helper: compactly supported cohomology of an empty topological space is `Subsingleton` in every
degree `k : ℕ`! -/
private lemma rationalCompactCohomology_subsingleton_of_isEmpty {M : Type u} [TopologicalSpace M]
    [IsEmpty M] (k : ℕ) : Subsingleton (RationalCompactCohomology M k) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
  have h0Δ : (0 : Fin k → ℝ) ∈ stdEuclideanSimplex k := ⟨fun _ ↦ le_rfl, by simp⟩
  exact IsEmpty.elim ‹IsEmpty M›
    ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val) (simplexEmbedToStd k ⟨0, h0Δ⟩))

/-- **Compactly Supported Mayer–Vietoris Induction Over Any Finite Chart-Convex Good Cover**:
for ANY `r : ℕ`, ANY Hausdorff complex `d`-manifold `N`, and ANY chart-convex good cover
`U : Fin r → Opens N`:
1. `∀ k > 2 * d, Subsingleton (RationalCompactCohomology N k)`;
2. `∀ α : RationalCompactCohomology N (2 * d), ∃ γ q, compactSingularToSmoothSingular (1 ⊗ α) =`
   `compactDeRhamToSmoothSingular γ ∧ compactDeRhamTraceTop d N γ = (q : ℂ)`! -/
private theorem compactMV_induction_of_chartConvexGoodCover (d : ℕ) :
    ∀ (r : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
      [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N] [T2Space N]
      (U : Fin r → Opens N), IsChartConvexGoodCover d r U →
      letI := isManifold_real_infty d N
      (∀ k, 2 * d < k → Subsingleton (RationalCompactCohomology N k)) ∧
      (∀ α : RationalCompactCohomology N (2 * d),
        ∃ (γ : CompactCInfDeRhamCohomology (Fin d → ℂ) N (2 * d)) (q : ℚ),
          compactSingularToSmoothSingular (Fin d → ℂ) N (2 * d) (complexificationMap _ α) =
            compactDeRhamToSmoothSingular (Fin d → ℂ) N (2 * d) γ ∧
          compactDeRhamTraceTop d N γ = (q : ℂ)) := by
  intro r
  induction r with
  | zero =>
    intro N _ _ _ _ U hgood
    let _ := isManifold_real_infty d N
    have : IsEmpty N := ⟨fun x ↦ by
      have htop : x ∈ (⊤ : Opens N) := trivial
      rw [← hgood.1] at htop
      have hbot : (Finset.univ : Finset (Fin 0)).sup U = ⊥ := by simp
      rw [hbot] at htop
      exact htop⟩
    refine ⟨fun k _ ↦ rationalCompactCohomology_subsingleton_of_isEmpty k, fun α ↦ ?_⟩
    have h0 : α = 0 :=
      @Subsingleton.elim _ (rationalCompactCohomology_subsingleton_of_isEmpty (2 * d)) α 0
    refine ⟨0, 0, ?_, by simp⟩
    rw [h0, map_zero, map_zero, map_zero]
  | succ r' ih =>
    intro N _ _ _ _ U hgood
    let _ := isManifold_real_infty d N
    have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (Fin d → ℂ) N
    let A : Opens N := U 0
    let B : Opens N := Finset.univ.sup (fun i : Fin r' ↦ U i.succ)
    have hAB : A ⊔ B = ⊤ := by
      rw [← hgood.1]
      apply Opens.ext; ext x
      simp only [Opens.coe_sup, Set.mem_union]
      constructor
      · rintro (hxA | hxB)
        · exact (Finset.le_sup (f := U) (Finset.mem_univ (0 : Fin (r' + 1)))) hxA
        · have hx' : ∃ i : Fin r', x ∈ U i.succ := by
            simpa [B, mem_finset_sup_opens] using hxB
          obtain ⟨i, hi⟩ := hx'
          exact (Finset.le_sup (f := U) (Finset.mem_univ i.succ)) hi
      · intro hx
        have hx' : ∃ j : Fin (r' + 1), x ∈ U j := by simpa [mem_finset_sup_opens] using hx
        obtain ⟨j, hj⟩ := hx'
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · exact Or.inl hj
        · exact Or.inr ((Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i)) hj)
    -- (a) Properties on `A`:
    have hA_van : ∀ k, 2 * d < k → Subsingleton (RationalCompactCohomology A k) := by
      intro k hk
      by_cases hne : (A : Set N).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hA_cc : IsChartConvexOpen d N A := by
          have h1 : ({0} : Finset (Fin (r' + 1))).inf U = A := by simp [A]
          rw [← h1]
          exact hgood.2 {0} (Finset.singleton_nonempty 0) (by simpa [h1] using ⟨z₀, hz₀⟩)
        obtain ⟨c, hc, hA_src, hconv⟩ := hA_cc
        have h0_mem : ∀ x ∈ ({0} : Set (Fin (2 * d) → ℝ)),
            c z₀ + realCoordEquiv d x ∈ c.target ∩ c.symm ⁻¹' (A : Set N) := by
          rintro _ rfl; rw [map_zero, add_zero]
          exact ⟨c.map_source (hA_src hz₀), by
            change c.symm (c z₀) ∈ A; rw [c.left_inv (hA_src hz₀)]; exact hz₀⟩
        exact (chartConvex_compactCohom_props hc A hA_src hconv hz₀ isCompact_singleton
          (convex_singleton 0) (Set.mem_singleton 0) h0_mem).1 k (by omega)
      · have : IsEmpty A := ⟨fun p ↦ hne ⟨p.val, p.prop⟩⟩
        exact rationalCompactCohomology_subsingleton_of_isEmpty k
    have hA_rep : ∀ α : RationalCompactCohomology A (2 * d),
        ∃ (γ : CompactCInfDeRhamCohomology (Fin d → ℂ) A (2 * d)) (q : ℚ),
          compactSingularToSmoothSingular (Fin d → ℂ) A (2 * d) (complexificationMap _ α) =
            compactDeRhamToSmoothSingular (Fin d → ℂ) A (2 * d) γ ∧
          compactDeRhamTraceTop d A γ = (q : ℂ) := by
      intro α
      by_cases hne : (A : Set N).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hA_cc : IsChartConvexOpen d N A := by
          have h1 : ({0} : Finset (Fin (r' + 1))).inf U = A := by simp [A]
          rw [← h1]
          exact hgood.2 {0} (Finset.singleton_nonempty 0) (by simpa [h1] using ⟨z₀, hz₀⟩)
        obtain ⟨c, hc, hA_src, hconv⟩ := hA_cc
        obtain ⟨η, q, hint, hcmp⟩ :=
          chartConvex_exists_unitBump_and_ratScalar hc A hA_src hconv hz₀ α
        refine ⟨(q : ℂ) • compactCInfDeRhamClass η (compactCInfExtDeriv_top_eq_zero η), q, ?_, ?_⟩
        · rw [map_smul]; exact hcmp
        · rw [map_smul, compactDeRhamTraceTop_mkClass, hint, smul_eq_mul, mul_one]
      · have : IsEmpty A := ⟨fun p ↦ hne ⟨p.val, p.prop⟩⟩
        have h0 : α = 0 :=
          @Subsingleton.elim _ (rationalCompactCohomology_subsingleton_of_isEmpty (2 * d)) α 0
        refine ⟨0, 0, ?_, by simp⟩
        rw [h0, map_zero, map_zero, map_zero]
    -- (b) Build chart-convex good covers on `B` and `A ⊓ B` of size `r'` and apply IH!
    let U_B : Fin r' → Opens B := fun i ↦
      ⟨Subtype.val ⁻¹' (U i.succ : Set N), (U i.succ).isOpen.preimage continuous_subtypeVal⟩
    have hgood_B : IsChartConvexGoodCover d r' U_B := by
      constructor
      · apply Opens.ext; ext ⟨x, hx⟩
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        have hx' : ∃ i : Fin r', x ∈ U i.succ := by simpa [B, mem_finset_sup_opens] using hx
        obtain ⟨i, hi⟩ := hx'
        exact (Finset.le_sup (f := U_B) (Finset.mem_univ i)) hi
      · intro s hs hne
        let s' : Finset (Fin (r' + 1)) := s.image Fin.succ
        have hs'_ne : s'.Nonempty := hs.image Fin.succ
        have hinf_eq : s.inf U_B =
            ⟨Subtype.val ⁻¹' ((s'.inf U : Opens N) : Set N),
              (s'.inf U).isOpen.preimage continuous_subtypeVal⟩ := by
          apply Opens.ext; ext ⟨x, hx⟩
          change ⟨x, hx⟩ ∈ s.inf U_B ↔ x ∈ s'.inf U
          rw [mem_finset_inf_opens hs U_B ⟨x, hx⟩, mem_finset_inf_opens hs'_ne U x]
          constructor
          · intro h j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            exact h i hi
          · intro h i hi
            exact h i.succ (Finset.mem_image_of_mem Fin.succ hi)
        rw [hinf_eq] at hne ⊢
        have hW_le : s'.inf U ≤ B := by
          obtain ⟨i₀, hi₀⟩ := hs
          exact (Finset.inf_le (f := U) (Finset.mem_image_of_mem Fin.succ hi₀)).trans
            (Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i₀))
        have hW_ne : ((s'.inf U : Opens N) : Set N).Nonempty := by
          obtain ⟨p, hp⟩ := hne; exact ⟨p.val, hp⟩
        exact isChartConvexOpen_preimage hW_le (hgood.2 s' hs'_ne hW_ne) hne
    let U_AB : Fin r' → Opens (A ⊓ B : Opens N) := fun i ↦
      ⟨Subtype.val ⁻¹' (U i.succ : Set N), (U i.succ).isOpen.preimage continuous_subtypeVal⟩
    have hgood_AB : IsChartConvexGoodCover d r' U_AB := by
      constructor
      · apply Opens.ext; ext ⟨x, hx⟩
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        have hx' : ∃ i : Fin r', x ∈ U i.succ := by simpa [B, mem_finset_sup_opens] using hx.2
        obtain ⟨i, hi⟩ := hx'
        exact (Finset.le_sup (f := U_AB) (Finset.mem_univ i)) hi
      · intro s hs hne
        let s' : Finset (Fin (r' + 1)) := insert 0 (s.image Fin.succ)
        have hs'_ne : s'.Nonempty := Finset.insert_nonempty 0 _
        have hinf_eq : s.inf U_AB =
            ⟨Subtype.val ⁻¹' ((s'.inf U : Opens N) : Set N),
              (s'.inf U).isOpen.preimage continuous_subtypeVal⟩ := by
          apply Opens.ext; ext ⟨x, hx⟩
          change ⟨x, hx⟩ ∈ s.inf U_AB ↔ x ∈ s'.inf U
          rw [mem_finset_inf_opens hs U_AB ⟨x, hx⟩, mem_finset_inf_opens hs'_ne U x]
          constructor
          · intro h j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact hx.1
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
              exact h i hi
          · intro h i hi
            exact h i.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ hi))
        rw [hinf_eq] at hne ⊢
        have hW_le : s'.inf U ≤ A ⊓ B := by
          obtain ⟨i₀, hi₀⟩ := hs
          exact le_inf (Finset.inf_le (f := U) (Finset.mem_insert_self 0 _))
            ((Finset.inf_le (f := U)
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ hi₀))).trans
              (Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i₀)))
        have hW_ne : ((s'.inf U : Opens N) : Set N).Nonempty := by
          obtain ⟨p, hp⟩ := hne; exact ⟨p.val, hp⟩
        exact isChartConvexOpen_preimage hW_le (hgood.2 s' hs'_ne hW_ne) hne
    obtain ⟨hB_van, hB_rep⟩ := ih B U_B hgood_B
    obtain ⟨hAB_van, _⟩ := ih (A ⊓ B : Opens N) U_AB hgood_AB
    -- (c) Conclude vanishing `k > 2d` and top-degree de Rham rationality on `N` via 23A compact MV!
    refine ⟨fun k hk ↦ ?_, fun α ↦ ?_⟩
    · have : Subsingleton (((contSimplexFamily N).restrictOpens A).CompactCohomology ℚ k) := by
        have := hA_van k hk
        exact (contRestrictOpensCompactEquiv A k).injective.subsingleton
      have : Subsingleton (((contSimplexFamily N).restrictOpens B).CompactCohomology ℚ k) := by
        have := hB_van k hk
        exact (contRestrictOpensCompactEquiv B k).injective.subsingleton
      have : Subsingleton
          (((contSimplexFamily N).restrictOpens (A ⊓ B)).CompactCohomology ℚ (k + 1)) := by
        have := hAB_van (k + 1) (by omega)
        exact (contRestrictOpensCompactEquiv (A ⊓ B) (k + 1)).injective.subsingleton
      exact (contSimplexFamily N).compactMV_subsingleton_of_sides ℚ hAB k
    · have : Subsingleton
          (((contSimplexFamily N).restrictOpens (A ⊓ B)).CompactCohomology ℚ (2 * d + 1)) := by
        have := hAB_van (2 * d + 1) (by omega)
        exact (contRestrictOpensCompactEquiv (A ⊓ B) (2 * d + 1)).injective.subsingleton
      obtain ⟨⟨αA_r, αB_r⟩, hα_eq⟩ :=
        (contSimplexFamily N).compactMV_surjective_of_inter_subsingleton ℚ hAB (2 * d) α
      let αA : RationalCompactCohomology A (2 * d) := contRestrictOpensCompactEquiv A (2 * d) αA_r
      let αB : RationalCompactCohomology B (2 * d) := contRestrictOpensCompactEquiv B (2 * d) αB_r
      obtain ⟨γA, qA, hγA_cmp, hγA_tr⟩ := hA_rep αA
      obtain ⟨γB, qB, hγB_cmp, hγB_tr⟩ := hB_rep αB
      let γ : CompactCInfDeRhamCohomology (Fin d → ℂ) N (2 * d) :=
        compactCInfExtendByZero (Fin d → ℂ) A (2 * d) γA -
          compactCInfExtendByZero (Fin d → ℂ) B (2 * d) γB
      refine ⟨γ, qA - qB, ?_, ?_⟩
      · have hα_split : α = rationalCompactExtendByZero A (2 * d) αA -
            rationalCompactExtendByZero B (2 * d) αB := hα_eq.symm
        rw [hα_split, map_sub, map_sub]
        have hA_ext := LinearMap.congr_fun
          (compactSingularToSmoothSingular_extendByZero (Fin d → ℂ) A (2 * d))
          (complexificationMap _ αA)
        have hB_ext := LinearMap.congr_fun
          (compactSingularToSmoothSingular_extendByZero (Fin d → ℂ) B (2 * d))
          (complexificationMap _ αB)
        have hAdR_ext := LinearMap.congr_fun
          (compactDeRhamToSmoothSingular_extendByZero (Fin d → ℂ) A (2 * d)) γA
        have hBdR_ext := LinearMap.congr_fun
          (compactDeRhamToSmoothSingular_extendByZero (Fin d → ℂ) B (2 * d)) γB
        simp only [LinearMap.comp_apply] at hA_ext hB_ext hAdR_ext hBdR_ext
        have hbcA : LinearMap.baseChange ℂ (rationalCompactExtendByZero A (2 * d))
            (complexificationMap _ αA) =
            complexificationMap _ (rationalCompactExtendByZero A (2 * d) αA) := rfl
        have hbcB : LinearMap.baseChange ℂ (rationalCompactExtendByZero B (2 * d))
            (complexificationMap _ αB) =
            complexificationMap _ (rationalCompactExtendByZero B (2 * d) αB) := rfl
        rw [← hbcA, ← hbcB, ← hA_ext, ← hB_ext, hγA_cmp, hγB_cmp, hAdR_ext, hBdR_ext, ← map_sub]
      · dsimp only [γ]
        rw [map_sub]
        have h1 := LinearMap.congr_fun (compactDeRhamTraceTop_extendByZero (n := d) A) γA
        have h2 := LinearMap.congr_fun (compactDeRhamTraceTop_extendByZero (n := d) B) γB
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2, hγA_tr, hγB_tr, Rat.cast_sub]

/-- **UNIVERSAL UPPER-DEGREE RATIONAL COHOMOLOGY VANISHING (`k > 2d`)**:
For **EVERY** smooth projective variety `X / Spec ℂ` of relative dimension `d` and **EVERY**
degree `k > 2 * d`, `H^k_{sing}(X(ℂ), ℚ) = 0` (`Subsingleton`)! -/
theorem smoothProjective_rationalSingularCohomology_subsingleton_of_gt
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : 2 * d < k) :
    Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  obtain ⟨r, U, hgood⟩ :=
    exists_chartConvexGoodCover_smoothProjective (d := d) (toSpecC := toSpecC)
  have hsub := (compactMV_induction_of_chartConvexGoodCover d r (ComplexPoints toSpecC) U hgood).1
    k hk
  exact (rationalCompactCohomologyEquivOfCompact (ComplexPoints toSpecC) k).symm.injective
    |>.subsingleton

end ChartConvexGoodCoverMV

-- === BÖLÜM 4: Kanonik Rasyonel traceTop, Temel Sınıf [X(ℂ)] & Somut Kalibrasyonlar ===

section RationalTraceAndFundamentalClass

/-- **THE RATIONALITY THEOREM FOR `smoothProjective_canonicalTraceTopC`**:
For **EVERY** smooth projective variety `X / Spec ℂ` of relative dimension `d` and **EVERY**
rational top-degree singular cohomology class `α ∈ H^{2d}_{sing}(X(ℂ), ℚ)`, its canonical
oriented manifold integral `smoothProjective_canonicalTraceTopC (1 ⊗ α)` is a **RATIONAL NUMBER**!
-/
theorem smoothProjective_canonicalTraceTopC_mem_rat
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d)) :
    ∃ q : ℚ,
      smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC)
        (complexificationMap _ α) = (q : ℂ) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  obtain ⟨r, U, hgood⟩ :=
    exists_chartConvexGoodCover_smoothProjective (d := d) (toSpecC := toSpecC)
  let α_c : RationalCompactCohomology M (2 * d) :=
    (rationalCompactCohomologyEquivOfCompact M (2 * d)).symm α
  obtain ⟨γ_c, q, hcmp, htr⟩ :=
    (compactMV_induction_of_chartConvexGoodCover d r M U hgood).2 α_c
  refine ⟨q, ?_⟩
  let γ_dR : CInfDeRhamCohomology d M (2 * d) :=
    (cinfDeRhamEquivReal d M (2 * d)).symm
      (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d) γ_c)
  -- Show `smoothProjective_deRhamIso (2 * d) γ_dR = complexificationMap _ α`:
  have hiso_eq : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d) γ_dR =
      complexificationMap _ α := by
    apply (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC)
      (2 * d)).1
    have hL : singularToSmoothSingular d M (2 * d)
        (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d) γ_dR) =
        cinfDeRhamToSmoothSingular d M (2 * d) γ_dR := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc :=
        (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular d M (2 * d))
        (singularToSmoothSingular_bijective_of_goodCover (2 * d) hgc)).apply_symm_apply _
    rw [hL]
    have h1 := LinearMap.congr_fun
      (compactDeRhamToSmoothSingular_eq_of_compact (Fin d → ℂ) M (2 * d)) γ_c
    have h2 := LinearMap.congr_fun
      (compactSingularToSmoothSingular_eq_of_compact (Fin d → ℂ) M (2 * d))
      (complexificationMap _ α_c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
    have hbc :
        LinearMap.baseChange ℂ (rationalCompactCohomologyEquivOfCompact M (2 * d)).toLinearMap
          (complexificationMap _ α_c) = complexificationMap _ α := by
      change (1 : ℂ) ⊗ₜ[ℚ] (rationalCompactCohomologyEquivOfCompact M (2 * d) α_c) = _
      dsimp only [α_c]; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hbc] at h2
    have hRHS_eq : singularToSmoothSingular d M (2 * d) (complexificationMap _ α) =
        realSingularToSmoothSingular (Fin d → ℂ) M (2 * d) (complexificationMap _ α) := by
      rw [realSingularToSmoothSingular_eq_complex d M (2 * d)]; rfl
    have hLHS_eq : cinfDeRhamToSmoothSingular d M (2 * d) γ_dR =
        realCInfDeRhamToSmoothSingular (Fin d → ℂ) M (2 * d)
          (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d) γ_c) := by
      change realCInfDeRhamToSmoothSingular (Fin d → ℂ) M (2 * d)
        (cinfDeRhamEquivReal d M (2 * d) γ_dR) = _
      dsimp only [γ_dR]; rw [LinearEquiv.apply_symm_apply]
    rw [hLHS_eq, hRHS_eq, ← h1, ← h2, hcmp]
  -- Evaluate `smoothProjective_canonicalTraceTopC`:
  dsimp only [smoothProjective_canonicalTraceTopC]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hiso_eq, LinearEquiv.symm_apply_apply]
  have htr_c := LinearMap.congr_fun (compactDeRhamTraceTop_eq_cinfDeRhamTraceTop_of_compact d M) γ_c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htr_c
  exact htr_c.symm.trans htr

/-- **UNCONDITIONAL CANONICAL RATIONAL TOP-DEGREE ORIENTATION TRACE**
`smoothProjective_canonicalTraceTop : H^{2d}_{sing}(X(ℂ), ℚ) →ₗ[ℚ] ℚ` for **EVERY** smooth
projective variety `X / Spec ℂ` (ZERO free fields, ZERO extra hypotheses)! -/
def smoothProjective_canonicalTraceTop
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d) →ₗ[ℚ] ℚ where
  toFun α := (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC) α).choose
  map_add' α β := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_add,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        (α + β)).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        α).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        β).choose_spec.symm,
      map_add, map_add]
  map_smul' r α := by
    apply Rat.cast_injective (α := ℂ)
    rw [RingHom.id_apply, smul_eq_mul, Rat.cast_mul,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        (r • α)).choose_spec.symm,
      (smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC)
        α).choose_spec.symm]
    have hsm : complexificationMap _ (r • α) = (r : ℂ) • complexificationMap _ α := by
      change (1 : ℂ) ⊗ₜ[ℚ] (r • α) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] α)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        Algebra.smul_def, smul_eq_mul, mul_one, mul_one]; rfl
    rw [hsm, map_smul, smul_eq_mul]

/-- **Exact Complexification Compatibility**:
`((smoothProjective_canonicalTraceTop α : ℚ) : ℂ) = smoothProjective_canonicalTraceTopC (1 ⊗ α)`!
-/
theorem smoothProjective_canonicalTraceTop_cast
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d)) :
    ((smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) α : ℚ) : ℂ) =
      smoothProjective_canonicalTraceTopC (d := d) (toSpecC := toSpecC)
        (complexificationMap _ α) :=
  ((smoothProjective_canonicalTraceTopC_mem_rat (d := d) (toSpecC := toSpecC) α).choose_spec).symm

/-- **UNIVERSAL NON-VANISHING OF `smoothProjective_canonicalTraceTop`** on EVERY nonempty smooth
projective variety `X / Spec ℂ`! -/
theorem smoothProjective_canonicalTraceTop_ne_zero
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    [Nonempty (ComplexPoints toSpecC)] :
    smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) ≠ 0 := by
  intro h0
  apply smoothProjective_canonicalTraceTopC_ne_zero (d := d) (toSpecC := toSpecC)
  apply LinearMap.ext; intro x
  rw [LinearMap.zero_apply]
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | tmul c α =>
    have htm : c ⊗ₜ[ℚ] α = c • complexificationMap _ α := by
      change c ⊗ₜ[ℚ] α = c • ((1 : ℂ) ⊗ₜ[ℚ] α)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm, map_smul, ← smoothProjective_canonicalTraceTop_cast (d := d) (toSpecC := toSpecC) α,
      h0, LinearMap.zero_apply, Rat.cast_zero, smul_zero]

/-- If the dual space `V^*` of a `K`-vector space `V` is finite-dimensional, then `V` itself is
finite-dimensional! -/
theorem module_finite_of_dual_finite {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K (Module.Dual K V)] :
    Module.Finite K V := by
  let b := Module.Basis.ofVectorSpace K V
  let eDual : Module.Dual K V ≃ₗ[K] (Module.Basis.ofVectorSpaceIndex K V → K) :=
    (b.constr K).symm
  have : Module.Finite K (Module.Basis.ofVectorSpaceIndex K V → K) :=
    Module.Finite.equiv eDual
  let inc : (Module.Basis.ofVectorSpaceIndex K V →₀ K) →ₗ[K]
      (Module.Basis.ofVectorSpaceIndex K V → K) := Finsupp.lcoeFun
  have hinc_inj : Function.Injective inc := DFunLike.coe_injective
  have : Module.Finite K (Module.Basis.ofVectorSpaceIndex K V →₀ K) :=
    Module.Finite.of_injective inc hinc_inj
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne :
      Module.Basis (Module.Basis.ofVectorSpaceIndex K V) K
        (Module.Basis.ofVectorSpaceIndex K V →₀ K))
  exact Module.Finite.of_basis b

/-- **UNIVERSAL FINITE-DIMENSIONALITY OF RATIONAL SINGULAR HOMOLOGY**:
for **EVERY** smooth projective variety `X / Spec ℂ` and **EVERY** degree `k : ℕ`,
`H_k(X(ℂ), ℚ)` is finite-dimensional over `ℚ`! -/
theorem smoothProjective_singularHomology_finite
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    Module.Finite ℚ (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) k : Type u) := by
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  exact module_finite_of_dual_finite (K := ℚ)
    (V := (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) k : Type u))

/-- **UNCONDITIONAL CANONICAL RATIONAL FUNDAMENTAL CLASS `[X(ℂ)] ∈ H_{2d}(X(ℂ), ℚ)`**:
uniquely characterized by `⟨α, [X(ℂ)]⟩ = smoothProjective_canonicalTraceTop α` for all
`α ∈ H^{2d}_{sing}(X(ℂ), ℚ)`, constructed via the double-dual isomorphism `Module.evalEquiv`! -/
def smoothProjective_fundamentalClass
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] :
    (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) (2 * d) : Type u) :=
  haveI := smoothProjective_singularHomology_finite (d := d) (toSpecC := toSpecC) (2 * d)
  (Module.evalEquiv ℚ
    (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) (2 * d) : Type u)).symm
      (smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC))

/-- **Universal Evaluation Identity `⟨α, [X(ℂ)]⟩ = traceTop(α)`** for EVERY
`α ∈ H^{2d}_{sing}(X(ℂ), ℚ)`! -/
theorem eval_smoothProjective_fundamentalClass
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d)) :
    α (smoothProjective_fundamentalClass (d := d) (toSpecC := toSpecC)) =
      smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC) α := by
  have := smoothProjective_singularHomology_finite (d := d) (toSpecC := toSpecC) (2 * d)
  have h := LinearMap.congr_fun
    ((Module.evalEquiv ℚ
      (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) (2 * d) : Type u)).apply_symm_apply
        (smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC))) α
  exact h

/-- **UNIVERSAL NON-VANISHING OF THE FUNDAMENTAL CLASS `[X(ℂ)] ≠ 0`** on EVERY nonempty smooth
projective variety `X / Spec ℂ`! -/
theorem smoothProjective_fundamentalClass_ne_zero
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    [Nonempty (ComplexPoints toSpecC)] :
    smoothProjective_fundamentalClass (d := d) (toSpecC := toSpecC) ≠ 0 := by
  intro h0
  apply smoothProjective_canonicalTraceTop_ne_zero (d := d) (toSpecC := toSpecC)
  apply LinearMap.ext; intro α
  rw [← eval_smoothProjective_fundamentalClass (d := d) (toSpecC := toSpecC) α, h0, map_zero,
    LinearMap.zero_apply]

-- --- Somut Kalibrasyonlar (`Spec ℂ`, `ℙ¹_ℂ`, `ℙ^N_ℂ`) ---

/-- **Concrete Calibration 1 (`ℙ⁰_ℂ ≃ Spec ℂ`)**: on the point variety `ℙ⁰_ℂ`,
`smoothProjective_canonicalTraceTop (rationalSingularCupUnit _) = 1`! -/
theorem specComplex_canonicalTraceTop_eq :
    smoothProjective_canonicalTraceTop (d := 0) (toSpecC := projSpaceToSpecC.{u} 0)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 0)))) = 1 := by
  let := smoothProjectiveChartedSpace 0 (projSpaceToSpecC.{u} 0)
  let := smoothProjectiveIsManifold 0 (projSpaceToSpecC.{u} 0)
  let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
  have : Unique M₀ := projSpaceZeroUnique.{u}
  apply Rat.cast_injective (α := ℂ)
  rw [smoothProjective_canonicalTraceTop_cast (d := 0) (toSpecC := projSpaceToSpecC.{u} 0),
    Rat.cast_one]
  -- Show `smoothProjective_deRhamIso 0 [const 1] = 1 ⊗ rationalSingularCupUnit`:
  let one0 : (Fin 0 → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℂ) (Fin 0) (1 : ℂ)
  classical
  let f1 : CInfDifferentialForm 0 M₀ 0 :=
    { inChart := fun e _ w ↦ if w ∈ e.target then one0 else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun _ _ ↦ (contDiffOn_const (c := one0)).congr fun _ hw ↦ by simp [hw]
      pullback_compat := fun e₁ _ e₂ _ w hw ↦ by
        change (if (e₁.symm.trans e₂) w ∈ e₂.target then one0 else 0).compContinuousLinearMap _ =
          if w ∈ e₁.target then one0 else 0
        have h1 : w ∈ e₁.target := hw.1
        have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [h1, h2, ↓reduceIte]; ext _; rfl }
  have hf1_d : cinfExtDeriv 0 M₀ 0 f1 = 0 :=
    cinfDifferentialForm_eq_zero_of_gt (by omega : 2 * 0 < 1) _
  let _ := isManifold_real_infty 0 M₀
  have hiso : smoothProjective_deRhamIso (d := 0) (toSpecC := projSpaceToSpecC.{u} 0) 0
      (cinfDeRhamClass f1 hf1_d) =
      complexificationMap _ (rationalSingularCupUnit (TopCat.of M₀)) := by
    apply (smoothProjective_singularToSmoothSingular_bijective (d := 0)
      (toSpecC := projSpaceToSpecC.{u} 0) 0).1
    have hL : singularToSmoothSingular 0 M₀ 0
        (smoothProjective_deRhamIso (d := 0) (toSpecC := projSpaceToSpecC.{u} 0) 0
          (cinfDeRhamClass f1 hf1_d)) =
        cinfDeRhamToSmoothSingular 0 M₀ 0 (cinfDeRhamClass f1 hf1_d) := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective (d := 0)
        (toSpecC := projSpaceToSpecC.{u} 0)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular 0 M₀ 0)
        (singularToSmoothSingular_bijective_of_goodCover 0 hgc)).apply_symm_apply _
    rw [hL]
    change cinfDeRhamToSmoothSingular 0 M₀ 0 (cinfDeRhamClass f1 hf1_d) =
      singularToSmoothSingular 0 M₀ 0 (1 ⊗ₜ[ℚ] rationalSingularCupUnit (TopCat.of M₀))
    rw [rationalSingularCupUnit, singularToSmoothSingular_mk, one_smul]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; funext σ
    have hagree : ∀ (x : Fin 0 → ℝ) (hx : x ∈ stdEuclideanSimplex 0),
        (default : M₀) = (TopCat.toSSetObjEquiv (TopCat.of M₀) (op ⦋0⦌) σ.val)
          (simplexEmbedToStd 0 ⟨x, hx⟩) := fun _ _ ↦ Subsingleton.elim (α := M₀) _ _
    change realCInfSimplexIntegral (Fin 0 → ℂ) M₀ 0 σ (cinfFormEquivReal 0 M₀ 0 f1) =
      ((singularCochainOne (TopCat.of M₀) σ.val : ℚ) : ℂ)
    rw [realCInfSimplexIntegral_eq_of_ext σ isOpen_univ (Set.subset_univ _) continuousOn_const
      hagree (fun _ _ ↦ contDiffOn_const)]
    dsimp only [euclideanSimplexIntegral, singularCochainOne]
    rw [realPullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
      (fun _ _ ↦ contDiffOn_const) (cinfFormEquivReal 0 M₀ 0 f1) (chart_mem_atlas _ _)
      (Set.mem_univ 0) (mem_chart_source _ _), Rat.cast_one]
    have hmem := (chartAt (Fin 0 → ℂ) (default : M₀)).map_source (mem_chart_source _ _)
    change ((if chartAt (Fin 0 → ℂ) (default : M₀) default ∈
        (chartAt (Fin 0 → ℂ) (default : M₀)).target then one0 else 0).compContinuousLinearMap _)
        Fin.elim0 = 1
    simp only [hmem, ↓reduceIte]; simp [one0]
  dsimp only [smoothProjective_canonicalTraceTopC]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hiso, LinearEquiv.symm_apply_apply,
    cinfDeRhamTraceTop_cinfDeRhamClass]
  -- Evaluate `manifoldIntegral 0 M₀ f1 = 1` via `compactManifoldIntegral`:
  let f1c : CompactCInfForm (Fin 0 → ℂ) M₀ 0 :=
    ⟨cinfFormEquivReal 0 M₀ 0 f1, Set.univ, isCompact_univ, fun _ h _ _ _ ↦ (h trivial).elim⟩
  have hm := compactManifoldIntegral_eq_manifoldIntegral_of_compact f1c
  have hf1_eq : (cinfFormEquivReal 0 M₀ 0).symm f1c.val = f1 :=
    (cinfFormEquivReal 0 M₀ 0).symm_apply_apply f1
  rw [hf1_eq] at hm
  rw [← hm]
  let e0 := chartAt (Fin 0 → ℂ) (default : M₀)
  have he0 : e0 ∈ atlas (Fin 0 → ℂ) M₀ := chart_mem_atlas _ _
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset he0 f1c isCompact_univ
    (fun x _ ↦ by rw [Subsingleton.elim x default]; exact mem_chart_source _ _)
    (fun _ _ _ _ h ↦ (h trivial).elim)]
  dsimp only [chartIntegral]
  have htgt : e0.target = Set.univ := by
    ext w; simp only [Set.mem_univ, iff_true]
    have h0 := e0.map_source (mem_chart_source (Fin 0 → ℂ) (default : M₀))
    rwa [Subsingleton.elim (e0 default) w] at h0
  rw [htgt]
  have hfun : (fun w : Fin 0 → ℂ ↦
      ((cinfFormEquivReal 0 M₀ 0).symm f1c.val).inChart e0 he0 w (stdRealBasis 0)) =
      fun _ ↦ (1 : ℂ) := funext fun w ↦ by
    rw [hf1_eq]; change (if w ∈ e0.target then one0 else 0) (stdRealBasis 0) = 1
    rw [htgt]; simp [one0]
  rw [hfun, MeasureTheory.setIntegral_const]
  have huniv : (Set.univ : Set (Fin 0 → ℂ)) =
      Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) := by ext x; simp
  have hvol : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
    rw [huniv]
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ))
      (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) = 1
    rw [Measure.pi_pi]; simp
  rw [Measure.real, hvol, ENNReal.toReal_one, one_smul]

/-- The identity projective embedding `id : ℙ^N_ℂ ↪ ℙ^N_ℂ`. -/
def projSpaceIdEmbedding (N : ℕ) : ProjectiveEmbedding (projSpaceToSpecC.{u} N) where
  ambientDim := N
  hom := 𝟙 (ProjSpaceComplex.{u} N)
  isClosedImmersion := inferInstance
  comm := Category.id_comp _

/-- **Concrete Calibration 2 (`ℙ^N_ℂ`, ALL `N : ℕ`)**:
The top-degree Lefschetz power `L^N(1) = c₁(𝒪_{ℙ^N}(1))^N ∈ H^{2N}_{sing}(ℙ^N_ℂ(ℂ), ℚ)` has
**strictly positive** rational canonical orientation trace (`> 0`)! -/
theorem projSpace_canonicalTraceTop_hyperplaneClass_pow_pos (N : ℕ) :
    0 < smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
      (cohomCast (by omega : 2 * (0 + N) = 2 * N)
        ((projSpaceIdEmbedding.{u} N).canonicalLefschetzPow 0 N
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N)))))) := by
  let := smoothProjectiveChartedSpace N (projSpaceToSpecC.{u} N)
  let := smoothProjectiveIsManifold N (projSpaceToSpecC.{u} N)
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  let eId := projSpaceIdEmbedding.{u} N
  -- Compare `smoothProjective_deRhamIso (2 * m) [ω_FS^m]` with `π^m • (1 ⊗ L^m(1))` inductively!
  let ι := eId.holomorphicImmersion (d := N)
  have hcast_cup : ∀ {a b : ℕ} (hab : a = b)
      (u : RationalSingularCohomology (TopCat.of M) a)
      (v : RationalSingularCohomology (TopCat.of M) 2),
      cohomCast (congrArg (· + 2) hab) (rationalSingularCupProduct (TopCat.of M) a 2 u v) =
        rationalSingularCupProduct (TopCat.of M) b 2 (cohomCast hab u) v := by
    rintro a _ rfl u v; rfl
  have hpow_iso : ∀ (m : ℕ),
      smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) (2 * m)
          (deRhamToCInfDeRham N M (2 * m)
            (deRhamClass (globalTwoFormPower ι.inducedKahlerForm m)
              (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed m))) =
        ((Real.pi : ℂ) ^ m) • complexificationMap _
          (cohomCast (by omega : 2 * (0 + m) = 2 * m)
            (eId.canonicalLefschetzPow 0 m (rationalSingularCupUnit (TopCat.of M)))) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, one_smul]
      apply (smoothProjective_singularToSmoothSingular_bijective (d := N)
        (toSpecC := projSpaceToSpecC.{u} N) 0).1
      let u0 : CInfDeRhamCohomology N M 0 :=
        deRhamToCInfDeRham N M 0
          (deRhamClass (globalTwoFormPower ι.inducedKahlerForm 0)
            (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed 0))
      have hL : singularToSmoothSingular N M 0
          (smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) 0 u0) =
          cinfDeRhamToSmoothSingular N M 0 u0 := by
        dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.trans_apply]
        let hgc := (exists_goodCover_smoothProjective (d := N)
          (toSpecC := projSpaceToSpecC.{u} N)).choose_spec.choose_spec
        exact (LinearEquiv.ofBijective (singularToSmoothSingular N M 0)
          (singularToSmoothSingular_bijective_of_goodCover 0 hgc)).apply_symm_apply _
      change singularToSmoothSingular N M 0
          (smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) 0 u0) = _
      rw [hL]
      have hcomp := LinearMap.congr_fun (cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham N M 0)
        (deRhamClass (globalTwoFormPower ι.inducedKahlerForm 0)
          (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed 0))
      simp only [LinearMap.comp_apply] at hcomp
      change cinfDeRhamToSmoothSingular N M 0 u0 = _
      dsimp only [u0]
      rw [hcomp]
      change deRhamToSmoothSingular N M 0 _ =
        singularToSmoothSingular N M 0 (1 ⊗ₜ[ℚ] rationalSingularCupUnit (TopCat.of M))
      rw [rationalSingularCupUnit, singularToSmoothSingular_mk, one_smul]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; funext σ
      change simplexIntegral N M 0 σ (globalUnitZeroForm N M) =
        ((singularCochainOne (TopCat.of M) σ.val : ℚ) : ℂ)
      obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := σ.prop
      rw [simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd]
      dsimp only [euclideanSimplexIntegral, singularCochainOne]
      have h0Δ : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
      rw [pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd _ (chart_mem_atlas _ _) (hsub h0Δ)
        (mem_chart_source _ _), Rat.cast_one]
      have hmem := (chartAt (Fin N → ℂ) (g 0)).map_source (mem_chart_source _ _)
      classical
      change ((if chartAt (Fin N → ℂ) (g 0) (g 0) ∈ (chartAt (Fin N → ℂ) (g 0)).target then
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ) else 0)
          |>.compContinuousLinearMap _) Fin.elim0 = 1
      simp only [hmem, ↓reduceIte]; simp
    | succ m ih =>
      have hstep_dR :
          deRhamToCInfDeRham N M (2 * (m + 1))
              (deRhamClass (globalTwoFormPower ι.inducedKahlerForm (m + 1))
                (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed (m + 1))) =
            cinfDeRhamWedge N M (2 * m) 2
              (deRhamToCInfDeRham N M (2 * m)
                (deRhamClass (globalTwoFormPower ι.inducedKahlerForm m)
                  (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed m)))
              (deRhamToCInfDeRham N M 2
                (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)) := by
        change cinfDeRhamClass _ _ = cinfDeRhamClass _ _
        congr 1
      have hK_iso : smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) 2
          (deRhamToCInfDeRham N M 2
            (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)) =
          (Real.pi : ℂ) • complexificationMap _ eId.hyperplaneClass := by
        apply (smoothProjective_singularToSmoothSingular_bijective (d := N)
          (toSpecC := projSpaceToSpecC.{u} N) 2).1
        let uK : CInfDeRhamCohomology N M 2 :=
          deRhamToCInfDeRham N M 2
            (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)
        have hL : singularToSmoothSingular N M 2
            (smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) 2 uK) =
            cinfDeRhamToSmoothSingular N M 2 uK := by
          dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
            LinearEquiv.trans_apply]
          let hgc := (exists_goodCover_smoothProjective (d := N)
            (toSpecC := projSpaceToSpecC.{u} N)).choose_spec.choose_spec
          exact (LinearEquiv.ofBijective (singularToSmoothSingular N M 2)
            (singularToSmoothSingular_bijective_of_goodCover 2 hgc)).apply_symm_apply _
        change singularToSmoothSingular N M 2
            (smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) 2 uK) = _
        rw [hL, map_smul]
        exact smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := N) eId
      rw [hstep_dR]
      have hwedge := smoothProjective_deRhamIso_wedge_eq_cup (d := N)
        (toSpecC := projSpaceToSpecC.{u} N)
        (deRhamToCInfDeRham N M (2 * m)
          (deRhamClass (globalTwoFormPower ι.inducedKahlerForm m)
            (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed m)))
        (deRhamToCInfDeRham N M 2
          (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed))
      change smoothProjective_deRhamIso (d := N) (toSpecC := projSpaceToSpecC.{u} N) (2 * m + 2) _ =
        _
      rw [hwedge, ih, hK_iso, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
        mul_comm (Real.pi : ℂ) _, ← pow_succ, complexSingularCupProduct_complexificationMap]
      congr 2
      exact (hcast_cup (by omega : 2 * (0 + m) = 2 * m)
        (eId.canonicalLefschetzPow 0 m (rationalSingularCupUnit (TopCat.of M)))
        eId.hyperplaneClass).symm
  -- Apply `smoothProjective_canonicalTraceTopC` to `hpow_iso N` & `inducedVolumeForm_integral_pos`:
  let topClass : RationalSingularCohomology (TopCat.of M) (2 * N) :=
    cohomCast (by omega : 2 * (0 + N) = 2 * N)
      (eId.canonicalLefschetzPow 0 N (rationalSingularCupUnit (TopCat.of M)))
  have hvol_eq : smoothManifoldIntegral N M ι.inducedVolumeForm =
      ((Nat.factorial N : ℂ)⁻¹) *
        smoothProjective_canonicalTraceTopC (d := N) (toSpecC := projSpaceToSpecC.{u} N)
          (((Real.pi : ℂ) ^ N) • complexificationMap _ topClass) := by
    rw [← hpow_iso N]
    dsimp only [smoothProjective_canonicalTraceTopC]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    have hcomp := LinearMap.congr_fun (cinfDeRhamTraceTop_comp_deRhamToCInfDeRham N M)
      (deRhamClass (globalTwoFormPower ι.inducedKahlerForm N)
        (globalExtDeriv_twoFormPower_of_closed ι.inducedKahlerForm_closed N))
    simp only [LinearMap.comp_apply, deRhamTraceTop_deRhamClass] at hcomp
    rw [hcomp]
    dsimp only [HolomorphicImmersion.inducedVolumeForm]
    rw [map_smul, smul_eq_mul]
  have hpos := inducedVolumeForm_integral_pos ι
  rw [hvol_eq, map_smul, ← smoothProjective_canonicalTraceTop_cast (d := N)
    (toSpecC := projSpaceToSpecC.{u} N), smul_eq_mul] at hpos
  have hre : (((Nat.factorial N : ℂ)⁻¹) *
      ((Real.pi : ℂ) ^ N *
        ((smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
          topClass : ℚ) : ℂ))).re =
      (Nat.factorial N : ℝ)⁻¹ * (Real.pi ^ N *
        (smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
          topClass : ℝ)) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hpos
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hpi_pos : (0 : ℝ) < Real.pi ^ N := pow_pos Real.pi_pos N
  have hq_real : (0 : ℝ) <
      (smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
        topClass : ℝ) := by
    by_contra hle; push Not at hle
    have hle1 : Real.pi ^ N *
        (smoothProjective_canonicalTraceTop (d := N) (toSpecC := projSpaceToSpecC.{u} N)
          topClass : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpi_pos.le hle
    have hle2 := mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hle1
    linarith
  exact_mod_cast hq_real

/-- **Holomorphic-Bijection Invariance of `smoothManifoldIntegral`**:
for any bijective holomorphic map `f : M₁ → M₂` between compact Hausdorff complex `n`-manifolds
and any smooth top `(2n)`-form `ω` on `M₂`,
`smoothManifoldIntegral n M₁ (pullbackForm f (2 * n) ω) = smoothManifoldIntegral n M₂ ω`! -/
theorem smoothManifoldIntegral_pullback_eq_of_holomorphicBijection {n : ℕ}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁] [CompactSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n → ℂ) M₂]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₂] [CompactSpace M₂] [T2Space M₂]
    (f : HolomorphicMap n n M₁ M₂) (hf_bij : Function.Bijective f.toFun)
    (η : SmoothDifferentialForm n M₂ (2 * n)) :
    smoothManifoldIntegral n M₁ (pullbackForm f (2 * n) η) =
      smoothManifoldIntegral n M₂ η := by
  classical
  have hf_cont : Continuous f.toFun := f.contMDiff.continuous
  let eH : M₁ ≃ₜ M₂ := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f.toFun hf_bij)
  have heH_apply : ∀ x, eH x = f.toFun x := fun _ ↦ rfl
  obtain ⟨P₁⟩ := exists_finiteChartPartitionOfUnity n M₁
  obtain ⟨P₂⟩ := exists_finiteChartPartitionOfUnity n M₂
  have hP₁_cont : ∀ i : Fin P₁.count, Continuous (P₁.func i) := fun i ↦ by
    rw [continuous_iff_continuousAt]; intro x
    let e := chartAt (Fin n → ℂ) x
    have hc : ContinuousAt (P₁.func i ∘ e.symm) (e x) :=
      ((P₁.contDiffOn_chart i e (chart_mem_atlas _ x)).contDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))).continuousAt
    have h1 : ContinuousAt ((P₁.func i ∘ e.symm) ∘ e) x :=
      hc.comp (e.continuousAt (mem_chart_source _ x))
    exact h1.congr (by
      filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x)] with y hy
      change P₁.func i (e.symm (e y)) = P₁.func i y; rw [e.left_inv hy])
  have hP₂_cont : ∀ j : Fin P₂.count, Continuous (P₂.func j) := fun j ↦ by
    rw [continuous_iff_continuousAt]; intro x
    let e := chartAt (Fin n → ℂ) x
    have hc : ContinuousAt (P₂.func j ∘ e.symm) (e x) :=
      ((P₂.contDiffOn_chart j e (chart_mem_atlas _ x)).contDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))).continuousAt
    have h1 : ContinuousAt ((P₂.func j ∘ e.symm) ∘ e) x :=
      hc.comp (e.continuousAt (mem_chart_source _ x))
    exact h1.congr (by
      filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x)] with y hy
      change P₂.func j (e.symm (e y)) = P₂.func j y; rw [e.left_inv hy])
  have hint_sum : ∀ {α : Type} (s : Finset α) (U : Set (Fin n → ℂ))
      (g : α → (Fin n → ℂ) → ℂ),
      (∀ a ∈ s, MeasureTheory.IntegrableOn (g a) U volume) →
      (∫ w in U, ∑ a ∈ s, g a w) = ∑ a ∈ s, ∫ w in U, g a w := by
    intro α s U g hg
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int := hg a (Finset.mem_insert_self a t)
      have ht_int : MeasureTheory.IntegrableOn (fun w ↦ ∑ b ∈ t, g b w) U volume := by
        have h1 : ∀ t' : Finset α, (∀ b ∈ t', MeasureTheory.IntegrableOn (g b) U volume) →
            MeasureTheory.IntegrableOn (fun w ↦ ∑ b ∈ t', g b w) U volume := by
          intro t' ht'
          induction t' using Finset.induction with
          | empty => simp
          | insert c u hc ihu =>
            simp_rw [Finset.sum_insert hc]
            exact (ht' c (Finset.mem_insert_self c u)).add
              (ihu fun b hb ↦ ht' b (Finset.mem_insert_of_mem hb))
        exact h1 t fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      rw [MeasureTheory.integral_add ha_int ht_int,
        ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
  change manifoldIntegral n M₁ ((pullbackForm f (2 * n) η).toCInf (2 * n)) =
    manifoldIntegral n M₂ (η.toCInf (2 * n))
  rw [manifoldIntegral_eq_sum_of_partition P₁, manifoldIntegral_eq_sum_of_partition P₂]
  dsimp only [partitionIntegral]
  -- Expand each chart integral on `M₁` using `∑ j, P₂.func j (f x) = 1`, and on `M₂` using
  -- `∑ i, P₁.func i (eH.symm y) = 1`, then match term `(i, j)` via change of variables!
  have hterm : ∀ (i : Fin P₁.count) (j : Fin P₂.count),
      (∫ w in (P₁.chart i).target,
          ((P₁.func i ((P₁.chart i).symm w) * P₂.func j (f.toFun ((P₁.chart i).symm w)) : ℝ) : ℂ) *
            ((pullbackForm f (2 * n) η).inChart (P₁.chart i) (P₁.chart_mem i) w
              (stdRealBasis n))) =
        ∫ y in (P₂.chart j).target,
          ((P₁.func i (eH.symm ((P₂.chart j).symm y)) * P₂.func j ((P₂.chart j).symm y) : ℝ) : ℂ) *
            (η.inChart (P₂.chart j) (P₂.chart_mem j) y (stdRealBasis n)) := by
    intro i j
    let e₁ := P₁.chart i
    let e₂ := P₂.chart j
    have he₁ := P₁.chart_mem i
    have he₂ := P₂.chart_mem j
    let S : Set (Fin n → ℂ) := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
    have hS_open : IsOpen S :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage hf_cont)
    let φ : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ e₂ (f.toFun (e₁.symm w))
    have hφ_inj : Set.InjOn φ S := fun w₁ hw₁ w₂ hw₂ hEq ↦ by
      have h1 : f.toFun (e₁.symm w₁) = f.toFun (e₁.symm w₂) :=
        e₂.injOn hw₁.2 hw₂.2 hEq
      have h2 : e₁.symm w₁ = e₁.symm w₂ := hf_bij.1 h1
      exact e₁.symm.injOn hw₁.1 hw₂.1 h2
    have hφ_img : φ '' S = e₂.target ∩ e₂.symm ⁻¹' (eH.symm ⁻¹' e₁.source) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨e₂.map_source hw.2, ?_⟩
        change eH.symm (e₂.symm (e₂ (f.toFun (e₁.symm w)))) ∈ e₁.source
        rw [e₂.left_inv hw.2, ← heH_apply, eH.symm_apply_apply]
        exact e₁.map_target hw.1
      · rintro ⟨hy_t, hy_1⟩
        let x : M₁ := eH.symm (e₂.symm y)
        have hx_1 : x ∈ e₁.source := hy_1
        have hfx : f.toFun x = e₂.symm y := by rw [← heH_apply]; exact eH.apply_symm_apply _
        refine ⟨e₁ x, ⟨e₁.map_source hx_1, ?_⟩, ?_⟩
        · change f.toFun (e₁.symm (e₁ x)) ∈ e₂.source
          rw [e₁.left_inv hx_1, hfx]; exact e₂.map_target hy_t
        · change e₂ (f.toFun (e₁.symm (e₁ x))) = y
          rw [e₁.left_inv hx_1, hfx, e₂.right_inv hy_t]
    have hLHS_rest :
        (∫ w in e₁.target,
            ((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
              ((pullbackForm f (2 * n) η).inChart e₁ he₁ w (stdRealBasis n))) =
          ∫ w in S,
            ((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
              ((pullbackForm f (2 * n) η).inChart e₁ he₁ w (stdRealBasis n)) := by
      refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        e₁.open_target.nullMeasurableSet (fun _ hw ↦ hw.1) (Filter.Eventually.of_forall ?_)
      intro w ⟨hw1, hnot⟩
      have hnot2 : f.toFun (e₁.symm w) ∉ e₂.source := fun h2 ↦ hnot ⟨hw1, h2⟩
      have hp0 : P₂.func j (f.toFun (e₁.symm w)) = 0 := by
        by_contra hne; exact hnot2 (P₂.tsupport_subset j (subset_tsupport _ hne))
      simp [hp0]
    have hRHS_rest :
        (∫ y in e₂.target,
            ((P₁.func i (eH.symm (e₂.symm y)) * P₂.func j (e₂.symm y) : ℝ) : ℂ) *
              (η.inChart e₂ he₂ y (stdRealBasis n))) =
          ∫ y in φ '' S,
            ((P₁.func i (eH.symm (e₂.symm y)) * P₂.func j (e₂.symm y) : ℝ) : ℂ) *
              (η.inChart e₂ he₂ y (stdRealBasis n)) := by
      rw [hφ_img]
      refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        e₂.open_target.nullMeasurableSet (fun _ hy ↦ hy.1) (Filter.Eventually.of_forall ?_)
      intro y ⟨hy2, hnot⟩
      have hnot1 : eH.symm (e₂.symm y) ∉ e₁.source := fun h1 ↦ hnot ⟨hy2, h1⟩
      have hp0 : P₁.func i (eH.symm (e₂.symm y)) = 0 := by
        by_contra hne; exact hnot1 (P₁.tsupport_subset i (subset_tsupport _ hne))
      simp [hp0]
    rw [hLHS_rest, hRHS_rest]
    have hφ_cdC : ContDiffOn ℂ ∞ φ S := (f.contDiffOn_inCharts he₁ he₂).of_le (by simp)
    have hφ_fderiv : ∀ w ∈ S, HasFDerivWithinAt φ (fderiv ℝ φ w) S w := fun w hw ↦
      ((((hφ_cdC.restrict_scalars ℝ).contDiffAt (hS_open.mem_nhds hw)).differentiableAt
        (by simp)).hasFDerivAt).hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hS_open.measurableSet hφ_fderiv hφ_inj]
    refine MeasureTheory.setIntegral_congr_fun hS_open.measurableSet fun w hw ↦ ?_
    have hdiffC : DifferentiableAt ℂ φ w :=
      (hφ_cdC.contDiffAt (hS_open.mem_nhds hw)).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ φ w = (fderiv ℂ φ w).restrictScalars ℝ :=
      (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
    have hdet_nn : 0 ≤ LinearMap.det (fderiv ℝ φ w).toLinearMap := by
      rw [hfd_eq]; exact det_restrictScalars_complex_nonneg (fderiv ℂ φ w).toLinearMap
    have habs : |(fderiv ℝ φ w).det| = LinearMap.det (fderiv ℝ φ w).toLinearMap :=
      abs_of_nonneg hdet_nn
    have hsym_eq : eH.symm (e₂.symm (φ w)) = e₁.symm w := by
      change eH.symm (e₂.symm (e₂ (f.toFun (e₁.symm w)))) = e₁.symm w
      rw [e₂.left_inv hw.2, ← heH_apply, eH.symm_apply_apply]
    have hsym_e2 : e₂.symm (φ w) = f.toFun (e₁.symm w) := e₂.left_inv hw.2
    rw [hsym_eq, hsym_e2, habs, Complex.real_smul,
      pullbackForm_inChart_of_mem f η he₁ he₂ hw.1 hw.2]
    change _ = ((LinearMap.det (fderiv ℝ φ w).toLinearMap : ℝ) : ℂ) *
      (((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
        (η.inChart e₂ he₂ (φ w) (stdRealBasis n)))
    have hdet_pull :
        ((η.inChart e₂ he₂ (φ w)).compContinuousLinearMap (fderiv ℝ φ w)) (stdRealBasis n) =
          ((LinearMap.det (fderiv ℝ φ w).toLinearMap : ℝ) : ℂ) *
            (η.inChart e₂ he₂ (φ w) (stdRealBasis n)) :=
      topAlt_compCLM_stdRealBasis (η.inChart e₂ he₂ (φ w)) (fderiv ℝ φ w)
    change ((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
      ((η.inChart e₂ he₂ (φ w)).compContinuousLinearMap (fderiv ℝ φ w)) (stdRealBasis n) = _
    rw [hdet_pull]; ring
  -- Sum over `j` on `M₁` and over `i` on `M₂`:
  have hL_sum : ∀ i : Fin P₁.count,
      chartIntegral (P₁.chart i) (P₁.chart_mem i)
          (cinfSmulFun (P₁.func i) (P₁.contDiffOn_chart i)
            ((pullbackForm f (2 * n) η).toCInf (2 * n))) =
        ∑ j : Fin P₂.count,
          ∫ w in (P₁.chart i).target,
            ((P₁.func i ((P₁.chart i).symm w) *
              P₂.func j (f.toFun ((P₁.chart i).symm w)) : ℝ) : ℂ) *
              ((pullbackForm f (2 * n) η).inChart (P₁.chart i) (P₁.chart_mem i) w
                (stdRealBasis n)) := by
    intro i
    let e₁ := P₁.chart i
    have he₁ := P₁.chart_mem i
    let gL : Fin P₂.count → (Fin n → ℂ) → ℂ := fun j w ↦
      ((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
        ((pullbackForm f (2 * n) η).inChart e₁ he₁ w (stdRealBasis n))
    have hint_j : ∀ j : Fin P₂.count,
        MeasureTheory.IntegrableOn (gL j) e₁.target volume := by
      intro j
      have hK_comp : IsCompact (e₁ '' tsupport (P₁.func i)) :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn
          (e₁.continuousOn.mono (P₁.tsupport_subset i))
      let g : (Fin n → ℂ) → ℂ := fun w ↦ if w ∈ e₁.target then gL j w else 0
      have hsupp_g : Function.support g ⊆ e₁ '' tsupport (P₁.func i) := by
        intro w hw
        by_cases hwt : w ∈ e₁.target
        · rw [Function.mem_support] at hw
          have hp_ne : P₁.func i (e₁.symm w) ≠ 0 := fun h0 ↦ hw (by simp [g, gL, hwt, h0])
          exact ⟨e₁.symm w, subset_tsupport _ hp_ne, e₁.right_inv hwt⟩
        · exact (hw (by simp [g, hwt])).elim
      have hcont_g : Continuous g := by
        rw [continuous_iff_continuousAt]; intro w
        by_cases hwt : w ∈ e₁.target
        · have hc1 : ContinuousAt (fun u ↦ P₁.func i (e₁.symm u)) w :=
            ((P₁.contDiffOn_chart i e₁ he₁).contDiffAt (e₁.open_target.mem_nhds hwt)).continuousAt
          have hc2 : ContinuousAt (fun u ↦ P₂.func j (f.toFun (e₁.symm u))) w :=
            ((hP₂_cont j).comp hf_cont).continuousAt.comp
              (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hwt))
          have hc3 : ContinuousAt
              (fun u ↦ (pullbackForm f (2 * n) η).inChart e₁ he₁ u (stdRealBasis n)) w :=
            (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
              (stdRealBasis n)).continuous.continuousAt.comp
              (((pullbackForm f (2 * n) η).contDiffOn e₁ he₁).continuousOn.continuousAt
                (e₁.open_target.mem_nhds hwt))
          have hc_prod : ContinuousAt (gL j) w :=
            (Complex.ofRealCLM.continuous.continuousAt.comp (hc1.mul hc2)).mul hc3
          exact hc_prod.congr (by
            filter_upwards [e₁.open_target.mem_nhds hwt] with u hu; simp [g, hu])
        · have hnotK : w ∉ e₁ '' tsupport (P₁.func i) := by
            rintro ⟨x, hx, rfl⟩; exact hwt (e₁.map_source (P₁.tsupport_subset i hx))
          have hev : g =ᶠ[𝓝 w] 0 := by
            filter_upwards [(hK_comp.isClosed.isOpen_compl).mem_nhds hnotK] with z hz
            by_contra hne; exact hz (hsupp_g hne)
          exact continuousAt_const.congr hev.symm
      have hcs : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_g
      exact ((hcont_g.integrable_of_hasCompactSupport hcs).integrableOn).congr_fun
        (fun w hw ↦ by simp [g, hw]) e₁.open_target.measurableSet
    dsimp only [chartIntegral]
    refine Eq.trans ?_ (hint_sum Finset.univ e₁.target gL fun j _ ↦ hint_j j)
    refine MeasureTheory.setIntegral_congr_fun e₁.open_target.measurableSet fun w hw ↦ ?_
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
    change (P₁.func i (e₁.symm w) : ℂ) *
        ((pullbackForm f (2 * n) η).inChart e₁ he₁ w (stdRealBasis n)) = ∑ j, gL j w
    dsimp only [gL]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, P₂.sum_eq_one, mul_one]
  have hR_sum : ∀ j : Fin P₂.count,
      chartIntegral (P₂.chart j) (P₂.chart_mem j)
          (cinfSmulFun (P₂.func j) (P₂.contDiffOn_chart j) (η.toCInf (2 * n))) =
        ∑ i : Fin P₁.count,
          ∫ y in (P₂.chart j).target,
            ((P₁.func i (eH.symm ((P₂.chart j).symm y)) *
              P₂.func j ((P₂.chart j).symm y) : ℝ) : ℂ) *
              (η.inChart (P₂.chart j) (P₂.chart_mem j) y (stdRealBasis n)) := by
    intro j
    let e₂ := P₂.chart j
    have he₂ := P₂.chart_mem j
    let gR : Fin P₁.count → (Fin n → ℂ) → ℂ := fun i y ↦
      ((P₁.func i (eH.symm (e₂.symm y)) * P₂.func j (e₂.symm y) : ℝ) : ℂ) *
        (η.inChart e₂ he₂ y (stdRealBasis n))
    have hint_i : ∀ i : Fin P₁.count,
        MeasureTheory.IntegrableOn (gR i) e₂.target volume := by
      intro i
      have hK_comp : IsCompact (e₂ '' tsupport (P₂.func j)) :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn
          (e₂.continuousOn.mono (P₂.tsupport_subset j))
      let g : (Fin n → ℂ) → ℂ := fun y ↦ if y ∈ e₂.target then gR i y else 0
      have hsupp_g : Function.support g ⊆ e₂ '' tsupport (P₂.func j) := by
        intro y hy
        by_cases hyt : y ∈ e₂.target
        · rw [Function.mem_support] at hy
          have hp_ne : P₂.func j (e₂.symm y) ≠ 0 := fun h0 ↦ hy (by simp [g, gR, hyt, h0])
          exact ⟨e₂.symm y, subset_tsupport _ hp_ne, e₂.right_inv hyt⟩
        · exact (hy (by simp [g, hyt])).elim
      have hcont_g : Continuous g := by
        rw [continuous_iff_continuousAt]; intro y
        by_cases hyt : y ∈ e₂.target
        · have hc1 : ContinuousAt (fun u ↦ P₁.func i (eH.symm (e₂.symm u))) y :=
            ((hP₁_cont i).comp eH.symm.continuous).continuousAt.comp
              (e₂.continuousOn_symm.continuousAt (e₂.open_target.mem_nhds hyt))
          have hc2 : ContinuousAt (fun u ↦ P₂.func j (e₂.symm u)) y :=
            ((P₂.contDiffOn_chart j e₂ he₂).contDiffAt (e₂.open_target.mem_nhds hyt)).continuousAt
          have hc3 : ContinuousAt (fun u ↦ η.inChart e₂ he₂ u (stdRealBasis n)) y :=
            (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
              (stdRealBasis n)).continuous.continuousAt.comp
              ((η.contDiffOn e₂ he₂).continuousOn.continuousAt
                (e₂.open_target.mem_nhds hyt))
          have hc_prod : ContinuousAt (gR i) y :=
            (Complex.ofRealCLM.continuous.continuousAt.comp (hc1.mul hc2)).mul hc3
          exact hc_prod.congr (by
            filter_upwards [e₂.open_target.mem_nhds hyt] with u hu; simp [g, hu])
        · have hnotK : y ∉ e₂ '' tsupport (P₂.func j) := by
            rintro ⟨x, hx, rfl⟩; exact hyt (e₂.map_source (P₂.tsupport_subset j hx))
          have hev : g =ᶠ[𝓝 y] 0 := by
            filter_upwards [(hK_comp.isClosed.isOpen_compl).mem_nhds hnotK] with z hz
            by_contra hne; exact hz (hsupp_g hne)
          exact continuousAt_const.congr hev.symm
      have hcs : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_g
      exact ((hcont_g.integrable_of_hasCompactSupport hcs).integrableOn).congr_fun
        (fun y hy ↦ by simp [g, hy]) e₂.open_target.measurableSet
    dsimp only [chartIntegral]
    refine Eq.trans ?_ (hint_sum Finset.univ e₂.target gR fun i _ ↦ hint_i i)
    refine MeasureTheory.setIntegral_congr_fun e₂.open_target.measurableSet fun y hy ↦ ?_
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hy]
    change (P₂.func j (e₂.symm y) : ℂ) * (η.inChart e₂ he₂ y (stdRealBasis n)) = ∑ i, gR i y
    dsimp only [gR]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul, P₁.sum_eq_one, one_mul]
  calc ∑ i : Fin P₁.count,
        chartIntegral (P₁.chart i) (P₁.chart_mem i)
          (cinfSmulFun (P₁.func i) (P₁.contDiffOn_chart i)
            ((pullbackForm f (2 * n) η).toCInf (2 * n)))
      = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
          ∫ w in (P₁.chart i).target,
            ((P₁.func i ((P₁.chart i).symm w) *
              P₂.func j (f.toFun ((P₁.chart i).symm w)) : ℝ) : ℂ) *
              ((pullbackForm f (2 * n) η).inChart (P₁.chart i) (P₁.chart_mem i) w
                (stdRealBasis n)) := Finset.sum_congr rfl fun i _ ↦ hL_sum i
    _ = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
          ∫ y in (P₂.chart j).target,
            ((P₁.func i (eH.symm ((P₂.chart j).symm y)) *
              P₂.func j ((P₂.chart j).symm y) : ℝ) : ℂ) *
              (η.inChart (P₂.chart j) (P₂.chart_mem j) y (stdRealBasis n)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = ∑ j : Fin P₂.count, ∑ i : Fin P₁.count,
          ∫ y in (P₂.chart j).target,
            ((P₁.func i (eH.symm ((P₂.chart j).symm y)) *
              P₂.func j ((P₂.chart j).symm y) : ℝ) : ℂ) *
              (η.inChart (P₂.chart j) (P₂.chart_mem j) y (stdRealBasis n)) := Finset.sum_comm
    _ = ∑ j : Fin P₂.count,
          chartIntegral (P₂.chart j) (P₂.chart_mem j)
            (cinfSmulFun (P₂.func j) (P₂.contDiffOn_chart j) (η.toCInf (2 * n))) :=
        Finset.sum_congr rfl fun j _ ↦ (hR_sum j).symm

/-- **Exact Integral `∫_{ℙ¹_ℂ} ω_FS = π`**:
computed cleanly via a radial 2-chart partition of unity `(ρ₀, 1 - ρ₀)`, polar coordinates
(`integral_comp_polarCoord_symm`), the inversion `r ↦ r⁻¹` on `(0, ∞)`, and 1D FTC on
`G(r) = -(2 (1 + r²))⁻¹`! -/
theorem smoothManifoldIntegral_fubiniStudy_projSpaceOne :
    smoothManifoldIntegral 1 (ComplexPoints (projSpaceToSpecC.{u} 1))
      (fubiniStudyGlobalForm.{u} 1) = (Real.pi : ℂ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ULift.{u} ℂ)
  let M := ComplexPoints (projSpaceToSpecC.{u} 1)
  let e0 := projSpaceOpenChart.{u} 1 (0 : Fin 2)
  let e1 := projSpaceOpenChart.{u} 1 (1 : Fin 2)
  have he0 : e0 ∈ atlas (Fin 1 → ℂ) M := ⟨0, rfl⟩
  have he1 : e1 ∈ atlas (Fin 1 → ℂ) M := ⟨1, rfl⟩
  have he0_tgt : e0.target = Set.univ := projSpaceOpenChart_target.{u} 1 0
  have he1_tgt : e1.target = Set.univ := projSpaceOpenChart_target.{u} 1 1
  -- Transition on `e0 ∩ e1`: `(e1.symm.trans e0) u 0 = (u 0)⁻¹`:
  have htr10 : ∀ u : Fin 1 → ℂ, u 0 ≠ 0 →
      e1.symm u ∈ e0.source ∧ e0 (e1.symm u) 0 = (u 0)⁻¹ := fun u hu ↦ by
    have hmem : e1.symm u ∈ e0.source := by
      by_contra hnot
      have hnot0 : (e1.symm u).toSchemePoint ∉ projBasicOpen.{u} 1 0 := hnot
      have hEq := projSpaceOpenChart_symm_apply.{u} 1 1 u
      have hv_ne : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u ≠ 0 := fun h0 ↦ by
        have := congrFun h0 1; simp at this
      have hmem0 : (cpnToProjComplexPoints.{u} 1
          (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u)
            hv_ne)).toSchemePoint ∈ projBasicOpen.{u} 1 0 := by
        change _ ∈ Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X 0)
        intro hmem_p
        have hval := (mem_toSchemePoint_cpnToProj_iff.{u} _ hv_ne (mem_projGrading_X.{u} 1 0)).mp
          hmem_p
        rw [evalProjRing_X] at hval
        exact hu (show u 0 = 0 from congrArg ULift.down hval)
      rw [← hEq] at hmem0
      exact hnot0 hmem0
    have htr := (projSpaceOpenChart_transition_eq.{u} (N := 1) 1 0 ⟨Set.mem_univ u, hmem⟩).2
    refine ⟨hmem, ?_⟩
    have h0 := congrFun htr 0
    have h1 : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u 0 = u 0 := rfl
    have h2 : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u 1 = 1 := rfl
    change e0 (e1.symm u) 0 = _ at h0
    rw [h0]
    change (Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u 1) /
      (Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u 0) = (u 0)⁻¹
    rw [h1, h2, one_div]
  have htr01 : ∀ w : Fin 1 → ℂ, w 0 ≠ 0 →
      e0.symm w ∈ e1.source ∧ e1 (e0.symm w) 0 = (w 0)⁻¹ := fun w hw ↦ by
    have hmem : e0.symm w ∈ e1.source := by
      by_contra hnot
      have hEq := projSpaceOpenChart_symm_apply.{u} 1 0 w
      have hv_ne : Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0; simp at this
      have hmem1 : (cpnToProjComplexPoints.{u} 1
          (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w)
            hv_ne)).toSchemePoint ∈ projBasicOpen.{u} 1 1 := by
        change _ ∈ Proj.basicOpen (projGrading.{u} 1) (MvPolynomial.X 1)
        intro hmem_p
        have hval := (mem_toSchemePoint_cpnToProj_iff.{u} _ hv_ne (mem_projGrading_X.{u} 1 1)).mp
          hmem_p
        rw [evalProjRing_X] at hval
        exact hw (show w 0 = 0 from congrArg ULift.down hval)
      rw [← hEq] at hmem1
      exact hnot hmem1
    have htr := (projSpaceOpenChart_transition_eq.{u} (N := 1) 0 1 ⟨Set.mem_univ w, hmem⟩).2
    refine ⟨hmem, ?_⟩
    have h0 := congrFun htr 0
    have h1 : Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w 0 = 1 := rfl
    have h2 : Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w 1 = w 0 := rfl
    change e1 (e0.symm w) 0 = _ at h0
    rw [h0]
    change (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w 0) /
      (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) (1 : ℂ) w 1) = (w 0)⁻¹
    rw [h1, h2, one_div]
  have hcov : ∀ z : M, z ∈ e0.source ∨ z ∈ e1.source := fun z ↦ by
    have hmem := mem_chart_source (Fin 1 → ℂ) z
    obtain ⟨i, hi⟩ := chart_mem_atlas (Fin 1 → ℂ) z
    fin_cases i
    · left; rwa [hi] at hmem
    · right; rwa [hi] at hmem
  -- Smooth radial bump `ψ : ContDiffBump (0 : ℝ)` with inner radius `1/2`, outer radius `1`:
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  classical
  let ρ₀ : M → ℝ := fun z ↦ if z ∈ e0.source then ψ (Complex.normSq (e0 z 0)) else 0
  let ρ₁ : M → ℝ := fun z ↦ 1 - ρ₀ z
  have hρ₀_e0 : ∀ w : Fin 1 → ℂ, ρ₀ (e0.symm w) = ψ (Complex.normSq (w 0)) := fun w ↦ by
    have hs : e0.symm w ∈ e0.source := e0.map_target (Set.mem_univ w)
    have hr : e0 (e0.symm w) = w := e0.right_inv (Set.mem_univ w)
    simp only [ρ₀, hs, ↓reduceIte, hr]
  have hρ₀_e1_zero : ∀ u : Fin 1 → ℂ, Complex.normSq (u 0) < 1 → ρ₀ (e1.symm u) = 0 := by
    intro u hu
    by_cases hu0 : u 0 = 0
    · by_cases hs : e1.symm u ∈ e0.source
      · exfalso
        have htr := (projSpaceOpenChart_transition_eq.{u} (N := 1) 1 0 ⟨Set.mem_univ u, hs⟩).1
        have h1 : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) u 0 = u 0 := rfl
        rw [h1] at htr
        exact htr hu0
      · simp [ρ₀, hs]
    · obtain ⟨hs, hval⟩ := htr10 u hu0
      simp only [ρ₀, hs, ↓reduceIte, hval, map_inv₀]
      have hpos : 0 < Complex.normSq (u 0) := Complex.normSq_pos.mpr hu0
      have hge1 : 1 ≤ (Complex.normSq (u 0))⁻¹ := (one_le_inv₀ hpos).mpr hu.le
      exact ψ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)]; exact hge1)
  have hρ₀_e1_ne : ∀ u : Fin 1 → ℂ, u 0 ≠ 0 →
      ρ₀ (e1.symm u) = ψ ((Complex.normSq (u 0))⁻¹) := fun u hu ↦ by
    obtain ⟨hs, hval⟩ := htr10 u hu
    simp only [ρ₀, hs, ↓reduceIte, hval, map_inv₀]
  have hnormSq_cd : ContDiff ℝ ∞ (fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0)) := by
    have heq : (fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0)) =
        fun w ↦ (Complex.reCLM (w 0)) ^ 2 + (Complex.imCLM (w 0)) ^ 2 := funext fun w ↦ by
      simp [Complex.normSq_apply, sq]
    rw [heq]
    have h0 : ContDiff ℝ ∞ (fun w : Fin 1 → ℂ ↦ w 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff
    exact ((Complex.reCLM.contDiff.comp h0).pow 2).add ((Complex.imCLM.contDiff.comp h0).pow 2)
  have hρ₀_cd : ∀ e ∈ atlas (Fin 1 → ℂ) M, ContDiffOn ℝ ∞ (ρ₀ ∘ e.symm) e.target := by
    rintro e ⟨i, rfl⟩
    fin_cases i
    · change ContDiffOn ℝ ∞ (ρ₀ ∘ e0.symm) e0.target
      have heq : ρ₀ ∘ e0.symm = fun w ↦ ψ (Complex.normSq (w 0)) := funext hρ₀_e0
      rw [heq]; exact (ψ.contDiff.comp hnormSq_cd).contDiffOn
    · change ContDiffOn ℝ ∞ (ρ₀ ∘ e1.symm) e1.target
      intro u _
      by_cases hu : Complex.normSq (u 0) < 1
      · have hopen : IsOpen (Set.ofPred fun v : Fin 1 → ℂ ↦ Complex.normSq (v 0) < 1) :=
          isOpen_lt hnormSq_cd.continuous continuous_const
        have hev : (ρ₀ ∘ e1.symm) =ᶠ[𝓝 u] 0 := by
          filter_upwards [hopen.mem_nhds hu] with v hv; exact hρ₀_e1_zero v hv
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
      · push Not at hu
        have hopen : IsOpen (Set.ofPred fun v : Fin 1 → ℂ ↦ 0 < Complex.normSq (v 0)) :=
          isOpen_lt continuous_const hnormSq_cd.continuous
        have hu_pos : 0 < Complex.normSq (u 0) := by linarith
        have hev : (ρ₀ ∘ e1.symm) =ᶠ[𝓝 u] fun v ↦ ψ ((Complex.normSq (v 0))⁻¹) := by
          filter_upwards [hopen.mem_nhds hu_pos] with v hv
          exact hρ₀_e1_ne v (Complex.normSq_pos.mp hv)
        have hcd : ContDiffAt ℝ ∞ (fun v ↦ ψ ((Complex.normSq (v 0))⁻¹)) u :=
          ψ.contDiff.contDiffAt.comp u ((hnormSq_cd.contDiffAt).inv hu_pos.ne')
        exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hρ₁_cd : ∀ e ∈ atlas (Fin 1 → ℂ) M, ContDiffOn ℝ ∞ (ρ₁ ∘ e.symm) e.target := fun e he ↦
    contDiffOn_const.sub (hρ₀_cd e he)
  -- Compact supports `K₀ ⊆ e0.source` and `K₁ ⊆ e1.source`:
  let ηFS := (fubiniStudyGlobalForm.{u} 1).toCInf 2
  have hω_split : ηFS = cinfSmulFun ρ₀ hρ₀_cd ηFS + cinfSmulFun ρ₁ hρ₁_cd ηFS := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hwt : w ∈ e.target
    · change ηFS.inChart e he w =
        (cinfSmulFun ρ₀ hρ₀_cd ηFS).inChart e he w + (cinfSmulFun ρ₁ hρ₁_cd ηFS).inChart e he w
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hwt, cinfSmulFun_inChart_of_mem _ _ _ _ hwt,
        ← add_smul, ← Complex.ofReal_add]
      have h1 : ρ₀ (e.symm w) + ρ₁ (e.symm w) = 1 := by dsimp only [ρ₁]; ring
      rw [h1, Complex.ofReal_one, one_smul]
    · change ηFS.inChart e he w =
        (cinfSmulFun ρ₀ hρ₀_cd ηFS).inChart e he w + (cinfSmulFun ρ₁ hρ₁_cd ηFS).inChart e he w
      rw [ηFS.zero_outside e he w hwt, (cinfSmulFun ρ₀ hρ₀_cd ηFS).zero_outside e he w hwt,
        (cinfSmulFun ρ₁ hρ₁_cd ηFS).zero_outside e he w hwt, add_zero]
  let K₀ : Set M := e0.symm '' Metric.closedBall (0 : Fin 1 → ℂ) 1
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : Fin 1 → ℂ) 1).image_of_continuousOn
      (e0.continuousOn_symm.mono fun _ _ ↦ Set.mem_univ _)
  have hK₀_sub : K₀ ⊆ e0.source := by
    rintro _ ⟨w, _, rfl⟩; exact e0.map_target (Set.mem_univ w)
  have hK₀_supp : ∀ (e' : OpenPartialHomeomorph M (Fin 1 → ℂ)) (he' : e' ∈ atlas (Fin 1 → ℂ) M)
      (w : Fin 1 → ℂ), w ∈ e'.target → e'.symm w ∉ K₀ →
      (cinfSmulFun ρ₀ hρ₀_cd ηFS).inChart e' he' w = 0 := by
    intro e' he' w hwt hnot
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hwt]
    have h0 : ρ₀ (e'.symm w) = 0 := by
      by_cases hs : e'.symm w ∈ e0.source
      · simp only [ρ₀, hs, ↓reduceIte]
        have hgt : 1 < ‖e0 (e'.symm w) 0‖ := by
          by_contra hle; push Not at hle
          apply hnot
          refine ⟨e0 (e'.symm w), ?_, e0.left_inv hs⟩
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; fin_cases j; exact hle
        have hge1 : 1 ≤ Complex.normSq (e0 (e'.symm w) 0) := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith
        exact ψ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.normSq_nonneg _)]; exact hge1)
      · simp [ρ₀, hs]
    rw [h0, Complex.ofReal_zero, zero_smul]
  let K₁ : Set M := e1.symm '' Metric.closedBall (0 : Fin 1 → ℂ) 2
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : Fin 1 → ℂ) 2).image_of_continuousOn
      (e1.continuousOn_symm.mono fun _ _ ↦ Set.mem_univ _)
  have hK₁_sub : K₁ ⊆ e1.source := by
    rintro _ ⟨u, _, rfl⟩; exact e1.map_target (Set.mem_univ u)
  have hK₁_supp : ∀ (e' : OpenPartialHomeomorph M (Fin 1 → ℂ)) (he' : e' ∈ atlas (Fin 1 → ℂ) M)
      (w : Fin 1 → ℂ), w ∈ e'.target → e'.symm w ∉ K₁ →
      (cinfSmulFun ρ₁ hρ₁_cd ηFS).inChart e' he' w = 0 := by
    intro e' he' w hwt hnot
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hwt]
    have h1 : ρ₀ (e'.symm w) = 1 := by
      let z := e'.symm w
      change ρ₀ z = 1
      by_cases hs1 : z ∈ e1.source
      · have hgt : 2 < ‖e1 z 0‖ := by
          by_contra hle; push Not at hle
          apply hnot
          refine ⟨e1 z, ?_, e1.left_inv hs1⟩
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
          intro j; fin_cases j; exact hle
        have hu_ne : e1 z 0 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hgt; linarith
        have hEq := hρ₀_e1_ne (e1 z) hu_ne
        rw [e1.left_inv hs1] at hEq
        rw [hEq]
        have hnsq : 4 < Complex.normSq (e1 z 0) := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith
        have hle : (Complex.normSq (e1 z 0))⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact ψ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (by linarith))]
          exact hle)
      · have hs0 : z ∈ e0.source := (hcov z).resolve_right hs1
        have hw0 : e0 z 0 = 0 := by
          by_contra hne
          have hmem1 := (htr01 (e0 z) hne).1
          rw [e0.left_inv hs0] at hmem1
          exact hs1 hmem1
        simp only [ρ₀, hs0, ↓reduceIte, hw0, map_zero]
        exact ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have h0 : ρ₁ (e'.symm w) = 0 := by dsimp only [ρ₁]; rw [h1, sub_self]
    rw [h0, Complex.ofReal_zero, zero_smul]
  have hsplit_int :
      smoothManifoldIntegral 1 M (fubiniStudyGlobalForm.{u} 1) =
        chartIntegral e0 he0 (cinfSmulFun ρ₀ hρ₀_cd ηFS) +
          chartIntegral e1 he1 (cinfSmulFun ρ₁ hρ₁_cd ηFS) := by
    change manifoldIntegral 1 M ηFS = _
    conv_lhs => rw [hω_split]
    rw [map_add,
      manifoldIntegral_eq_chartIntegral_of_support_subset he0 _ K₀ hK₀_comp hK₀_sub hK₀_supp,
      manifoldIntegral_eq_chartIntegral_of_support_subset he1 _ K₁ hK₁_comp hK₁_sub hK₁_supp]
  rw [hsplit_int]
  -- Evaluate `ηFS` on `stdRealBasis 1` in both charts `e0` and `e1`:
  have hω_eval : ∀ (i : Fin 2) (w : Fin 1 → ℂ),
      ηFS.inChart (projSpaceOpenChart.{u} 1 i) ⟨i, rfl⟩ w (stdRealBasis 1) =
        (((1 + Complex.normSq (w 0)) ^ 2 : ℝ)⁻¹ : ℂ) := fun i w ↦ by
    change fubiniStudyAltForm w (stdRealBasis 1) = _
    have hvec : (stdRealBasis 1 : Fin 2 → Fin 1 → ℂ) =
        ![stdRealBasis 1 (0 : Fin 2), stdRealBasis 1 (1 : Fin 2)] := by
      ext k; fin_cases k <;> rfl
    rw [hvec, fubiniStudyAltForm_apply]
    have hw_eq : w = Pi.single (0 : Fin 1) (w 0) := by
      ext j; fin_cases j; simp
    have hb0 : stdRealBasis 1 (0 : Fin 2) = Pi.single (0 : Fin 1) (1 : ℂ) := by
      rw [stdRealBasis_eq_realCoordEquiv_single]; ext j; fin_cases j
      apply Complex.ext <;> simp [realCoordEquiv]
    have hb1 : stdRealBasis 1 (1 : Fin 2) = Pi.single (0 : Fin 1) Complex.I := by
      rw [stdRealBasis_eq_realCoordEquiv_single]; ext j; fin_cases j
      apply Complex.ext <;> simp [realCoordEquiv]
    rw [hb0, hb1]
    conv_lhs => rw [hw_eq]
    rw [fubiniStudyKahlerForm_single]
    simp [one_div]
  -- Measure-preserving identification `ePair : (ℝ × ℝ) ≃ᵐ (Fin 1 → ℂ)`:
  let ePair : (ℝ × ℝ) ≃ᵐ (Fin 1 → ℂ) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (realCoordEquiv 1).toHomeomorph.toMeasurableEquiv
  have hePair_mp : MeasureTheory.MeasurePreserving ePair volume volume :=
    (measurePreserving_realCoordEquiv 1).comp
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hePair_nsq : ∀ p : ℝ × ℝ, Complex.normSq (ePair p 0) = p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
    have hre : (ePair p 0).re = p.1 := by
      change ((realCoordEquiv 1) ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) 0).re = p.1
      simp [realCoordEquiv]
    have him : (ePair p 0).im = p.2 := by
      change ((realCoordEquiv 1) ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) 0).im = p.2
      simp [realCoordEquiv]
    rw [Complex.normSq_apply, hre, him, sq, sq]
  -- Helper: polar-coordinate reduction for any radial integrand `g : ℝ → ℝ` on `ℝ × ℝ`:
  have hpolar : ∀ g : ℝ → ℝ,
      (∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2)) =
        (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2) := fun g ↦ by
    rw [← integral_comp_polarCoord_symm]
    have h1 : (∫ p in polarCoord.target,
          p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (fun r : ℝ ↦ r * g (r ^ 2)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2
          ∂(volume.prod volume) := by
      rw [polarCoord_target]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        fun p _ ↦ ?_
      have hr2 : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        have hcs := Real.cos_sq_add_sin_sq p.2
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 * 1 := by rw [hcs]
          _ = p.1 ^ 2 := mul_one _
      rw [hr2, smul_eq_mul, mul_one]
    rw [h1, MeasureTheory.setIntegral_prod_mul
      (f := fun r : ℝ ↦ r * g (r ^ 2)) (g := fun _ : ℝ ↦ (1 : ℝ))]
    have htheta : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring
    rw [htheta, mul_comm]
  -- Evaluate `chartIntegral e0` and `chartIntegral e1` as `Complex.ofReal` of 1D radial integrals:
  let f0 : ℝ → ℝ := fun s ↦ ψ s * ((1 + s) ^ 2)⁻¹
  let f1 : ℝ → ℝ := fun s ↦ (if s = 0 then 1 else 1 - ψ s⁻¹) * ((1 + s) ^ 2)⁻¹
  have hI0 : chartIntegral e0 he0 (cinfSmulFun ρ₀ hρ₀_cd ηFS) =
      (((2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f0 (r ^ 2) : ℝ) : ℂ) := by
    dsimp only [chartIntegral]
    rw [he0_tgt, MeasureTheory.setIntegral_univ]
    have hfun :
        (fun w : Fin 1 → ℂ ↦ (cinfSmulFun ρ₀ hρ₀_cd ηFS).inChart e0 he0 w (stdRealBasis 1)) =
        fun w ↦ (f0 (Complex.normSq (w 0)) : ℂ) := funext fun w ↦ by
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ (Set.mem_univ w)]
      change (ρ₀ (e0.symm w) : ℂ) * ηFS.inChart e0 he0 w (stdRealBasis 1) = _
      rw [hρ₀_e0 w, hω_eval 0 w, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [hfun,
      ← hePair_mp.integral_comp' (f := ePair)
        (g := fun w : Fin 1 → ℂ ↦ (f0 (Complex.normSq (w 0)) : ℂ))]
    have hpair : (fun p : ℝ × ℝ ↦ (f0 (Complex.normSq (ePair p 0)) : ℂ)) =
        fun p ↦ (f0 (p.1 ^ 2 + p.2 ^ 2) : ℂ) := funext fun p ↦ by rw [hePair_nsq p]
    rw [hpair]
    have hf0_int : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ f0 (p.1 ^ 2 + p.2 ^ 2)) := by
      have hden_cont : Continuous (fun p : ℝ × ℝ ↦ (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2) := by fun_prop
      have hcont : Continuous (fun p : ℝ × ℝ ↦ f0 (p.1 ^ 2 + p.2 ^ 2)) :=
        (ψ.continuous.comp (by fun_prop)).mul
          (hden_cont.inv₀ fun p ↦
            pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (p.1 ^ 2 + p.2 ^ 2)).ne')
      have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ f0 (p.1 ^ 2 + p.2 ^ 2)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 1) ?_
        intro p hp
        rw [Function.mem_support] at hp
        have hψ_ne : ψ (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := fun h0 ↦ hp (by simp [f0, h0])
        have hlt : p.1 ^ 2 + p.2 ^ 2 < 1 := by
          by_contra hge; push Not at hge
          exact hψ_ne (ψ.zero_of_le_dist (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hge))
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (by rw [Real.norm_eq_abs]; nlinarith [sq_abs p.1, sq_nonneg p.2])
          (by rw [Real.norm_eq_abs]; nlinarith [sq_abs p.2, sq_nonneg p.1])
      exact hcont.integrable_of_hasCompactSupport hcs
    have hre := Complex.ofRealCLM.integral_comp_comm hf0_int
    change (∫ p : ℝ × ℝ, Complex.ofRealCLM (f0 (p.1 ^ 2 + p.2 ^ 2))) = _
    rw [hre]
    exact congrArg ((↑) : ℝ → ℂ) (hpolar f0)
  have hI1 : chartIntegral e1 he1 (cinfSmulFun ρ₁ hρ₁_cd ηFS) =
      (((2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f1 (r ^ 2) : ℝ) : ℂ) := by
    dsimp only [chartIntegral]
    rw [he1_tgt, MeasureTheory.setIntegral_univ]
    have hfun :
        (fun u : Fin 1 → ℂ ↦ (cinfSmulFun ρ₁ hρ₁_cd ηFS).inChart e1 he1 u (stdRealBasis 1)) =
        fun u ↦ (f1 (Complex.normSq (u 0)) : ℂ) := funext fun u ↦ by
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ (Set.mem_univ u)]
      change (ρ₁ (e1.symm u) : ℂ) * ηFS.inChart e1 he1 u (stdRealBasis 1) = _
      rw [hω_eval 1 u, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 2; dsimp only [f1, ρ₁]
      by_cases hu0 : u 0 = 0
      · have hnsq0 : Complex.normSq (u 0) = 0 := by rw [hu0, map_zero]
        have hρ0 : ρ₀ (e1.symm u) = 0 := hρ₀_e1_zero u (by rw [hnsq0]; norm_num)
        simp [hnsq0, hρ0]
      · have hnsq_ne : Complex.normSq (u 0) ≠ 0 := (Complex.normSq_pos.mpr hu0).ne'
        simp only [hnsq_ne, ↓reduceIte, hρ₀_e1_ne u hu0]
    rw [hfun,
      ← hePair_mp.integral_comp' (f := ePair)
        (g := fun u : Fin 1 → ℂ ↦ (f1 (Complex.normSq (u 0)) : ℂ))]
    have hpair : (fun p : ℝ × ℝ ↦ (f1 (Complex.normSq (ePair p 0)) : ℂ)) =
        fun p ↦ (f1 (p.1 ^ 2 + p.2 ^ 2) : ℂ) := funext fun p ↦ by rw [hePair_nsq p]
    rw [hpair]
    have hf1_int : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ f1 (p.1 ^ 2 + p.2 ^ 2)) := by
      have hcont : Continuous (fun p : ℝ × ℝ ↦ f1 (p.1 ^ 2 + p.2 ^ 2)) := by
        have heq_f1 : (fun p : ℝ × ℝ ↦ f1 (p.1 ^ 2 + p.2 ^ 2)) =
            fun p ↦ ρ₁ (e1.symm (ePair p)) * ((1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2)⁻¹ := funext fun p ↦ by
          dsimp only [f1, ρ₁]
          by_cases hp0 : ePair p 0 = 0
          · have hnsq0 : p.1 ^ 2 + p.2 ^ 2 = 0 := by rw [← hePair_nsq p, hp0, map_zero]
            have hρ0 : ρ₀ (e1.symm (ePair p)) = 0 :=
              hρ₀_e1_zero (ePair p) (by rw [hp0, map_zero]; norm_num)
            simp [hnsq0, hρ0]
          · have hnsq_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
              rw [← hePair_nsq p]; exact (Complex.normSq_pos.mpr hp0).ne'
            simp only [hnsq_ne, ↓reduceIte, hρ₀_e1_ne (ePair p) hp0, hePair_nsq p]
        rw [heq_f1]
        have hρ1_cont : Continuous (fun p : ℝ × ℝ ↦ ρ₁ (e1.symm (ePair p))) := by
          have hc := (hρ₁_cd e1 he1).continuousOn
          rw [he1_tgt, continuousOn_univ] at hc
          have hePair_cont : Continuous ePair :=
            (realCoordEquiv 1).continuous.comp
              (continuous_pi fun i ↦ by
                fin_cases i <;> [exact continuous_fst; exact continuous_snd])
          exact hc.comp hePair_cont
        have hden_cont : Continuous (fun p : ℝ × ℝ ↦ (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2) := by fun_prop
        exact hρ1_cont.mul
          (hden_cont.inv₀ fun p ↦
            pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (p.1 ^ 2 + p.2 ^ 2)).ne')
      have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ f1 (p.1 ^ 2 + p.2 ^ 2)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2) ?_
        intro p hp
        rw [Function.mem_support] at hp
        have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by linarith
          have hinv : (p.1 ^ 2 + p.2 ^ 2)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hψ1 : ψ (p.1 ^ 2 + p.2 ^ 2)⁻¹ = 1 := ψ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
              abs_of_pos (inv_pos.mpr (by linarith))]
            exact hinv)
          exact hp (by simp [f1, hne, hψ1])
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (by rw [Real.norm_eq_abs]; nlinarith [sq_abs p.1, sq_nonneg p.2])
          (by rw [Real.norm_eq_abs]; nlinarith [sq_abs p.2, sq_nonneg p.1])
      exact hcont.integrable_of_hasCompactSupport hcs
    have hre := Complex.ofRealCLM.integral_comp_comm hf1_int
    change (∫ p : ℝ × ℝ, Complex.ofRealCLM (f1 (p.1 ^ 2 + p.2 ^ 2))) = _
    rw [hre]
    exact congrArg ((↑) : ℝ → ℂ) (hpolar f1)
  rw [hI0, hI1, ← Complex.ofReal_add]
  -- Now prove `(2π) * (∫ r > 0, r * f0(r²) + ∫ r > 0, r * f1(r²)) = π`!
  congr 1
  rw [← mul_add]
  -- Step 1: `∫ r in Ioi 0, r * ((1 + r²)²)⁻¹ = 1 / 2` by 1D FTC (`G(r) = -(2 * (1 + r²))⁻¹`):
  let G : ℝ → ℝ := fun r ↦ -(2 * (1 + r ^ 2))⁻¹
  have hG_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt G (r * ((1 + r ^ 2) ^ 2)⁻¹) r := fun r _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x ^ 2)) (4 * r) r := by
      have h1 := ((hasDerivAt_pow 2 r).const_add 1).const_mul 2
      convert h1 using 1; ring
    have hne : 2 * (1 + r ^ 2) ≠ 0 := by positivity
    convert (hd.inv hne).neg using 1
    field_simp [hne]; ring
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    fun r hr ↦ (hG_deriv r hr).continuousAt.continuousWithinAt
  have hG_tendsto_top : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ 2 * (1 + r ^ 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_const_nhds.add_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa [G] using (tendsto_inv_atTop_zero.comp h1).neg
  have htot_int : MeasureTheory.IntegrableOn (fun r : ℝ ↦ r * ((1 + r ^ 2) ^ 2)⁻¹) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg (hG_cont 0 le_rfl)
      (fun r hr ↦ hG_deriv r (Set.Ioi_subset_Ici_self hr))
      (fun r hr ↦ by have : 0 < r := hr; positivity) hG_tendsto_top
  have htot_eq : (∫ r in Set.Ioi (0 : ℝ), r * ((1 + r ^ 2) ^ 2)⁻¹) = 1 / 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv htot_int hG_tendsto_top]
    norm_num [G]
  -- Step 2: By `r ↦ r⁻¹` on `Ioi 0`,
  -- `∫ r > 0, r * ψ((r²)⁻¹) * ((1 + r²)²)⁻¹ = ∫ t > 0, t * f0(t²)`!
  have hinv_eq :
      (∫ r in Set.Ioi (0 : ℝ), r * (ψ (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹)) =
        ∫ t in Set.Ioi (0 : ℝ), t * f0 (t ^ 2) := by
    have himg : (Inv.inv : ℝ → ℝ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact inv_pos.mpr hx
      · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (Inv.inv : ℝ → ℝ) (-(x ^ 2)⁻¹) (Set.Ioi 0) x :=
      fun x hx ↦ (hasDerivAt_inv (Set.mem_Ioi.mp hx).ne').hasDerivWithinAt
    have hinj : Set.InjOn (Inv.inv : ℝ → ℝ) (Set.Ioi (0 : ℝ)) := fun x _ y _ h ↦ inv_injective h
    conv_rhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hr_pos 2)), smul_eq_mul]
    dsimp only [f0]
    rw [inv_pow]
    field_simp [hr_pos.ne']; ring
  -- Step 3: Split `r * f1(r²) = r * ((1 + r²)²)⁻¹ - r * ψ((r²)⁻¹) * ((1 + r²)²)⁻¹` on `Ioi 0`!
  have h1_rad_int :
      MeasureTheory.IntegrableOn (fun r : ℝ ↦ r * (ψ (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹))
        (Set.Ioi 0) := by
    have hden_cont : Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ 2) := by fun_prop
    have hcont : ContinuousOn (fun r : ℝ ↦ r * (ψ (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹)) (Set.Ioi 0) :=
      continuousOn_id.mul
        ((ψ.continuous.comp_continuousOn ((continuousOn_pow 2).inv₀ fun r hr ↦
          pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne')).mul
          ((hden_cont.inv₀ fun r ↦
            pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + r ^ 2).ne').continuousOn))
    refine htot_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := ψ.nonneg (x := (r ^ 2)⁻¹); positivity)]
    have hψ1 : ψ (r ^ 2)⁻¹ ≤ 1 := ψ.le_one
    have hpos : 0 ≤ r * ((1 + r ^ 2) ^ 2)⁻¹ := by positivity
    nlinarith
  have hf1_eq :
      (∫ r in Set.Ioi (0 : ℝ), r * f1 (r ^ 2)) =
        (∫ r in Set.Ioi (0 : ℝ), r * ((1 + r ^ 2) ^ 2)⁻¹) -
          ∫ r in Set.Ioi (0 : ℝ), r * (ψ (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹) := by
    have hcongr : (∫ r in Set.Ioi (0 : ℝ), r * f1 (r ^ 2)) =
        ∫ r in Set.Ioi (0 : ℝ),
          (r * ((1 + r ^ 2) ^ 2)⁻¹ - r * (ψ (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne'
        dsimp only [f1]; simp only [hne, ↓reduceIte]; ring
    rw [hcongr, MeasureTheory.integral_sub htot_int h1_rad_int]
  rw [hf1_eq, hinv_eq, htot_eq]
  ring

/-- **Concrete Calibration 3 (`ℙ¹_ℂ`, Exact Unit Trace `traceTop(c₁(𝒪_{ℙ¹}(1))) = 1`)**:
On the Riemann sphere `ℙ¹_ℂ`, the rational canonical orientation trace of the hyperplane Chern
class `c₁(𝒪_{ℙ¹}(1)) = projHyperplaneClass 1 ∈ H²_{sing}(ℙ¹_ℂ(ℂ), ℚ)` equals **`1`**! -/
theorem projSpaceOne_canonicalTraceTop_hyperplaneClass :
    smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)
      (projHyperplaneClass.{u} 1) = 1 := by
  let := smoothProjectiveChartedSpace 1 (projSpaceToSpecC.{u} 1)
  let := smoothProjectiveIsManifold 1 (projSpaceToSpecC.{u} 1)
  let M := ComplexPoints (projSpaceToSpecC.{u} 1)
  let eId := projSpaceIdEmbedding.{u} 1
  have hH_eq : eId.hyperplaneClass = projHyperplaneClass.{u} 1 := by
    let fId : complexPointsTop (projSpaceToSpecC.{u} 1) ⟶
        complexPointsTop (projSpaceToSpecC.{u} 1) := eId.analyticTopMap
    change singularCohomologyPullback fId 2 (projHyperplaneClass.{u} 1) =
      projHyperplaneClass.{u} 1
    have hmap : fId = 𝟙 (complexPointsTop (projSpaceToSpecC.{u} 1)) := by
      apply TopCat.ext; intro x; exact ComplexPoints.map_id (projSpaceToSpecC.{u} 1) x
    rw [hmap, singularCohomologyPullback_id]; rfl
  let ι := eId.holomorphicImmersion (d := 1)
  have hK_iso : smoothProjective_deRhamIso (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 2
      (deRhamToCInfDeRham 1 M 2
        (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)) =
      (Real.pi : ℂ) • complexificationMap _ (projHyperplaneClass.{u} 1) := by
    rw [← hH_eq]
    apply (smoothProjective_singularToSmoothSingular_bijective (d := 1)
      (toSpecC := projSpaceToSpecC.{u} 1) 2).1
    let uK : CInfDeRhamCohomology 1 M 2 :=
      deRhamToCInfDeRham 1 M 2 (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)
    have hL : singularToSmoothSingular 1 M 2
        (smoothProjective_deRhamIso (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 2 uK) =
        cinfDeRhamToSmoothSingular 1 M 2 uK := by
      dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
        LinearEquiv.trans_apply]
      let hgc := (exists_goodCover_smoothProjective (d := 1)
        (toSpecC := projSpaceToSpecC.{u} 1)).choose_spec.choose_spec
      exact (LinearEquiv.ofBijective (singularToSmoothSingular 1 M 2)
        (singularToSmoothSingular_bijective_of_goodCover 2 hgc)).apply_symm_apply _
    change singularToSmoothSingular 1 M 2
        (smoothProjective_deRhamIso (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) 2 uK) = _
    rw [hL, map_smul]
    exact smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := 1) eId
  have htr_eq : smoothManifoldIntegral 1 M ι.inducedKahlerForm =
      (Real.pi : ℂ) *
        ((smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)
          (projHyperplaneClass.{u} 1) : ℚ) : ℂ) := by
    have h1 := congrArg
      (smoothProjective_canonicalTraceTopC (d := 1) (toSpecC := projSpaceToSpecC.{u} 1)) hK_iso
    rw [map_smul, smul_eq_mul, ← smoothProjective_canonicalTraceTop_cast (d := 1)
      (toSpecC := projSpaceToSpecC.{u} 1)] at h1
    rw [← h1]
    dsimp only [smoothProjective_canonicalTraceTopC]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    have hcomp := LinearMap.congr_fun (cinfDeRhamTraceTop_comp_deRhamToCInfDeRham 1 M)
      (deRhamClass ι.inducedKahlerForm ι.inducedKahlerForm_closed)
    simp only [LinearMap.comp_apply, deRhamTraceTop_deRhamClass] at hcomp
    exact hcomp.symm
  have hbij : Function.Bijective ι.toHolomorphicMap.toFun := by
    have heq : ι.toHolomorphicMap.toFun = id := funext fun x ↦ ComplexPoints.map_id _ x
    rw [heq]; exact Function.bijective_id
  have hint_eq : smoothManifoldIntegral 1 M ι.inducedKahlerForm = (Real.pi : ℂ) := by
    have hpull := @smoothManifoldIntegral_pullback_eq_of_holomorphicBijection 1
      M M inferInstance (smoothProjectiveChartedSpace 1 (projSpaceToSpecC.{u} 1))
      (smoothProjectiveIsManifold 1 (projSpaceToSpecC.{u} 1)) inferInstance inferInstance
      inferInstance (instChartedSpaceProjSpaceComplexPoints.{u} 1)
      (instIsManifoldProjSpaceComplexPoints.{u} 1) inferInstance inferInstance
      ι.toHolomorphicMap hbij (fubiniStudyGlobalForm.{u} 1)
    exact hpull.trans smoothManifoldIntegral_fubiniStudy_projSpaceOne.{u}
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_one]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_left_cancel₀ hpi_ne (htr_eq.symm.trans (hint_eq.trans (mul_one _).symm))

end RationalTraceAndFundamentalClass

-- === BÖLÜM 5: Tam Rasyonel Poincaré İkiliği & Evrensel Betti Simetrisi ===

section RationalPoincareDuality

/-- Helper: if `α` is a `C^∞` harmonic `k`-form (`k ≤ 2n`) on a compact Hausdorff Kähler manifold
`(M, g)`, then `⋆(conj α)` is closed! -/
private lemma cinfExtDeriv_hodgeStar_conj_of_harmonic {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfExtDeriv n M (2 * n - k) (cinfHodgeStar g k (cinfConjForm n M k α)) = 0 := by
  cases k with
  | zero =>
    exact cinfDifferentialForm_eq_zero_of_gt (by omega : 2 * n < 2 * n - 0 + 1) _
  | succ k' =>
    have hdstar0 : cinfDStar g k' α = 0 := ((cinfHarmonicDeRham_succ_iff g α).mp hα).2
    let γ : CInfDifferentialForm n M (2 * n - (k' + 1)) :=
      cinfHodgeStar g (k' + 1) (cinfConjForm n M (k' + 1) α)
    have hconj_dstar : cinfConjForm n M k' (cinfDStar g k' α) = 0 := by rw [hdstar0, map_zero]
    have h1 : CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')
        (cinfHodgeStar g (2 * n - (k' + 1) + 1)
          (cinfExtDeriv n M (2 * n - (k' + 1)) γ)) = 0 := by
      dsimp only [cinfDStar] at hconj_dstar
      simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_neg, neg_eq_zero] at hconj_dstar
      rw [cinfConjForm_castDeg, ← cinfHodgeStar_conj, ← cinfExtDeriv_conjForm,
        ← cinfHodgeStar_conj] at hconj_dstar
      exact hconj_dstar
    have h2 : cinfHodgeStar g (2 * n - (k' + 1) + 1)
        (cinfExtDeriv n M (2 * n - (k' + 1)) γ) = 0 :=
      (CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')).injective
        (by rw [map_zero]; exact h1)
    have hinv := cinfHodgeStar_hodgeStar (by omega : 2 * n - (k' + 1) + 1 ≤ 2 * n) g
      (cinfExtDeriv n M (2 * n - (k' + 1)) γ)
    rw [h2, map_zero] at hinv
    have hsign : ((-1 : ℂ) ^ (2 * n - (k' + 1) + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast0 : CInfDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (2 * n - (k' + 1) + 1)) = 2 * n - (k' + 1) + 1)
        (0 : CInfDifferentialForm n M (2 * n - (2 * n - (2 * n - (k' + 1) + 1)))) = 0 :=
      map_zero _
    rw [hcast0] at hinv
    exact smul_eq_zero.mp hinv.symm |>.resolve_left hsign

/-- **FULL NON-DEGENERACY OF THE `C^∞` DE RHAM POINCARÉ PAIRING**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` and EVERY `k ≤ 2n`, the Poincaré pairing
`deRhamPoincarePairing n M hk : H^k_{dR,C^∞}(M, ℂ) →ₗ[ℂ] (H^{2n-k}_{dR,C^∞}(M, ℂ) →ₗ[ℂ] ℂ)`
is **INJECTIVE**! -/
theorem cinfDeRhamPoincarePairing_nondegenerate {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    Function.Injective (deRhamPoincarePairing n M hk) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨α, rfl⟩ := (cinfHarmonicToCInfDeRham_bijective g k).2 x
  let β : CInfDifferentialForm n M (2 * n - k) := cinfHodgeStar g k (cinfConjForm n M k α.val)
  have hβ_closed : cinfExtDeriv n M (2 * n - k) β = 0 :=
    cinfExtDeriv_hodgeStar_conj_of_harmonic hk g α.prop
  have hpair0 := LinearMap.congr_fun hx (cinfDeRhamClass β hβ_closed)
  rw [LinearMap.zero_apply] at hpair0
  change deRhamPoincarePairing n M hk
    (cinfDeRhamClass α.val (cinfHarmonicDeRham_closed g α.prop))
    (cinfDeRhamClass β hβ_closed) = 0 at hpair0
  rw [deRhamPoincarePairing_cinfDeRhamClass hk, ← cinfFormL2Inner_of_le hk g α.val α.val] at hpair0
  have hα0 : α.val = 0 := (cinfFormL2Inner_self_eq_zero_iff g α.val).mp hpair0
  have hαsub : α = 0 := Subtype.ext hα0
  rw [hαsub, map_zero]

/-- **CANONICAL RATIONAL POINCARÉ PAIRING ON EVERY SMOOTH PROJECTIVE VARIETY**:
`(α, β) ↦ traceTop(α ⌣ β) : H^k_{sing}(X(ℂ), ℚ) →ₗ[ℚ] H^{2d - k}_{sing}(X(ℂ), ℚ) →ₗ[ℚ] ℚ`
for EVERY `k ≤ 2 * d`! -/
def smoothProjective_rationalPoincarePairing
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k) →ₗ[ℚ] ℚ where
  toFun α :=
    ((smoothProjective_canonicalTraceTop (d := d) (toSpecC := toSpecC)).comp
      (cohomCast (Nat.add_sub_of_le hk))).comp
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecC)) k (2 * d - k) α)
  map_add' α₁ α₂ := by
    apply LinearMap.ext; intro β
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' r α := by
    apply LinearMap.ext; intro β
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- **Exact Complexification Compatibility (`rationalPoincarePairing = deRhamPoincarePairing`)**:
via 23B's `smoothProjective_deRhamIso_wedge_eq_cup` and `smoothProjective_canonicalTraceTop_cast`!
-/
theorem smoothProjective_rationalPoincarePairing_cast
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ((smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC) hk α β : ℚ) : ℂ) =
      deRhamPoincarePairing d (ComplexPoints toSpecC) hk
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k).symm
          (complexificationMap _ α))
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)).symm
          (complexificationMap _ β)) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let M := ComplexPoints toSpecC
  let x := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k).symm
    (complexificationMap _ α)
  let y := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)).symm
    (complexificationMap _ β)
  have hx : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k x =
      complexificationMap _ α :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k).apply_symm_apply _
  have hy : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k) y =
      complexificationMap _ β :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)).apply_symm_apply _
  have hcast_iso : ∀ {a b : ℕ} (hab : a = b) (z : CInfDeRhamCohomology d M a),
      smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) b (cinfDeRhamCastDeg hab z) =
        LinearMap.baseChange ℂ (cohomCast hab)
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a z) := by
    rintro a _ rfl z
    change smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) a z =
      LinearMap.baseChange ℂ LinearMap.id _
    rw [LinearMap.baseChange_id]; rfl
  have htop : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d)
      (cinfDeRhamCastDeg (Nat.add_sub_of_le hk) (cinfDeRhamWedge d M k (2 * d - k) x y)) =
      complexificationMap _ (cohomCast (Nat.add_sub_of_le hk)
        (rationalSingularCupProduct (TopCat.of M) k (2 * d - k) α β)) := by
    rw [hcast_iso (Nat.add_sub_of_le hk),
      smoothProjective_deRhamIso_wedge_eq_cup (d := d), hx, hy,
      complexSingularCupProduct_complexificationMap]
    rfl
  dsimp only [smoothProjective_rationalPoincarePairing, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply]
  rw [smoothProjective_canonicalTraceTop_cast (d := d) (toSpecC := toSpecC), ← htop]
  dsimp only [smoothProjective_canonicalTraceTopC, deRhamPoincarePairing]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

/-- Helper: `complexificationMap : V →ₗ[ℚ] Complexification V` is injective over `ℚ`. -/
private lemma complexificationMap_injective_rat {V : Type*} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (complexificationMap V) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let b := Module.Basis.ofVectorSpace ℚ V
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have hzero : ((b.baseChange ℂ).repr (complexificationMap V v)) i = 0 := by
    rw [hv, map_zero, Finsupp.zero_apply]
  have hbase : ((b.baseChange ℂ).repr (complexificationMap V v)) i = ((b.repr v i : ℚ) : ℂ) := by
    change ((b.baseChange ℂ).repr ((1 : ℂ) ⊗ₜ[ℚ] v)) i = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]; rfl
  rw [hbase] at hzero
  exact Rat.cast_injective (α := ℂ) (hzero.trans Rat.cast_zero.symm)

/-- **RATIONAL POINCARÉ PAIRING NON-DEGENERACY**:
For **EVERY** smooth projective variety `X / Spec ℂ` of dimension `d` and **EVERY** `k ≤ 2 * d`,
`smoothProjective_rationalPoincarePairing hk` is **INJECTIVE**! -/
theorem smoothProjective_rationalPoincarePairing_nondegenerate
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d) :
    Function.Injective
      (smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC) hk) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  rw [injective_iff_map_eq_zero]
  intro α hα
  let x := (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k).symm
    (complexificationMap _ α)
  have hx0 : deRhamPoincarePairing d (ComplexPoints toSpecC) hk x = 0 := by
    apply LinearMap.ext; intro y
    rw [LinearMap.zero_apply]
    let z := smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k) y
    have hy : y = (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)).symm z :=
      ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)).symm_apply_apply
        y).symm
    rw [hy]
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul c β =>
      have htm : c ⊗ₜ[ℚ] β = c • complexificationMap _ β := by
        change c ⊗ₜ[ℚ] β = c • ((1 : ℂ) ⊗ₜ[ℚ] β)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htm, map_smul, map_smul,
        ← smoothProjective_rationalPoincarePairing_cast (d := d) (toSpecC := toSpecC) hk α β,
        hα, LinearMap.zero_apply, Rat.cast_zero, smul_zero]
  have hx_eq0 : x = 0 :=
    cinfDeRhamPoincarePairing_nondegenerate hk
      (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
      (hx0.trans (map_zero _).symm)
  have hcx0 : complexificationMap _ α = 0 := by
    have := congrArg (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k) hx_eq0
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at this
  exact complexificationMap_injective_rat (hcx0.trans (map_zero _).symm)

/-- **UNIVERSAL BETTI SYMMETRY (`b_k(X) = b_{2d - k}(X)`)**:
For **EVERY** smooth projective variety `X / Spec ℂ` of dimension `d` and **EVERY** `k ≤ 2 * d`,
`dim_ℚ H^k_{sing}(X(ℂ), ℚ) = dim_ℚ H^{2d - k}_{sing}(X(ℂ), ℚ)`! -/
theorem smoothProjective_betti_symmetry
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d) :
    Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) =
      Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k)) := by
  have hle : ∀ {r : ℕ} (hr : r ≤ 2 * d),
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) r) ≤
        Module.finrank ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - r)) := by
    intro r hr
    have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC)
      (2 * d - r)
    have h1 := LinearMap.finrank_le_finrank_of_injective
      (smoothProjective_rationalPoincarePairing_nondegenerate (d := d) (toSpecC := toSpecC) hr)
    rwa [Subspace.dual_finrank_eq (K := ℚ)
      (V := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - r))] at h1
  have h2 := hle (Nat.sub_le (2 * d) k)
  rw [Nat.sub_sub_self hk] at h2
  exact le_antisymm (hle hk) h2

/-- **FULL RATIONAL POINCARÉ DUALITY (COHOMOLOGY DUAL FORM)**:
`H^k_{sing}(X(ℂ), ℚ) ≃ₗ[ℚ] (H^{2d - k}_{sing}(X(ℂ), ℚ))^*` for **EVERY** smooth projective variety
`X / Spec ℂ` and **EVERY** `k ≤ 2 * d`! -/
def smoothProjective_rationalPoincareDualityCohom
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k ≃ₗ[ℚ]
      Module.Dual ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k)) :=
  haveI := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  haveI := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC)
    (2 * d - k)
  let hinj :=
    smoothProjective_rationalPoincarePairing_nondegenerate (d := d) (toSpecC := toSpecC) hk
  have hfr : Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) =
      Module.finrank ℚ
        (Module.Dual ℚ
          (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k))) := by
    rw [Subspace.dual_finrank_eq (K := ℚ)
      (V := RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * d - k))]
    exact smoothProjective_betti_symmetry (d := d) (toSpecC := toSpecC) hk
  LinearEquiv.ofBijective
    (smoothProjective_rationalPoincarePairing (d := d) (toSpecC := toSpecC) hk)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- **FULL RATIONAL POINCARÉ DUALITY (COHOMOLOGY–HOMOLOGY FORM)**:
`H^k_{sing}(X(ℂ), ℚ) ≃ₗ[ℚ] H_{2d - k}(X(ℂ), ℚ)` for **EVERY** smooth projective variety
`X / Spec ℂ` of dimension `d` and **EVERY** `k ≤ 2 * d`! -/
def smoothProjective_rationalPoincareDuality
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {k : ℕ} (hk : k ≤ 2 * d) :
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k ≃ₗ[ℚ]
      (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) (2 * d - k) : Type u) :=
  haveI := smoothProjective_singularHomology_finite (d := d) (toSpecC := toSpecC) (2 * d - k)
  (smoothProjective_rationalPoincareDualityCohom (d := d) (toSpecC := toSpecC) hk).trans
    (Module.evalEquiv ℚ
      (singularHomologyObj (TopCat.of (ComplexPoints toSpecC)) (2 * d - k) : Type u)).symm

end RationalPoincareDuality

end HodgeConjecture.Cohomology

-- === BÖLÜM 6: SmoothProjectiveHodgePackage Nokta-Notasyonu Sarmalayıcıları ===

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- Canonical rational top-degree orientation trace
`X.canonicalTraceTop : H^{2d}_sing(X, ℚ) →ₗ[ℚ] ℚ` on EVERY `SmoothProjectiveHodgePackage`! -/
def canonicalTraceTop (X : SmoothProjectiveHodgePackage.{u}) :
    RationalSingularCohomology X.analyticSpace (2 * X.dim) →ₗ[ℚ] ℚ :=
  smoothProjective_canonicalTraceTop (d := X.dim) (toSpecC := X.toSpecC)

/-- Exact complexification compatibility of `X.canonicalTraceTop` with `X.canonicalTraceTopC`! -/
theorem canonicalTraceTop_cast (X : SmoothProjectiveHodgePackage.{u})
    (α : RationalSingularCohomology X.analyticSpace (2 * X.dim)) :
    ((X.canonicalTraceTop α : ℚ) : ℂ) = X.canonicalTraceTopC (complexificationMap _ α) :=
  smoothProjective_canonicalTraceTop_cast (d := X.dim) (toSpecC := X.toSpecC) α

/-- Universal non-vanishing `X.canonicalTraceTop ≠ 0` on EVERY `SmoothProjectiveHodgePackage`! -/
theorem canonicalTraceTop_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    X.canonicalTraceTop ≠ 0 := by
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact smoothProjective_canonicalTraceTop_ne_zero (d := X.dim) (toSpecC := X.toSpecC)

/-- Universal finite-dimensionality of `H_k(X(ℂ), ℚ)` on EVERY `SmoothProjectiveHodgePackage`! -/
theorem singularHomology_finite (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    Module.Finite ℚ (singularHomologyObj X.analyticSpace k : Type u) :=
  smoothProjective_singularHomology_finite (d := X.dim) (toSpecC := X.toSpecC) k

/-- Canonical rational fundamental class `[X(ℂ)] ∈ H_{2d}(X(ℂ), ℚ)` on EVERY
`SmoothProjectiveHodgePackage`! -/
def fundamentalClass (X : SmoothProjectiveHodgePackage.{u}) :
    (singularHomologyObj X.analyticSpace (2 * X.dim) : Type u) :=
  smoothProjective_fundamentalClass (d := X.dim) (toSpecC := X.toSpecC)

/-- Evaluation identity `α (X.fundamentalClass) = X.canonicalTraceTop α`! -/
theorem eval_fundamentalClass (X : SmoothProjectiveHodgePackage.{u})
    (α : RationalSingularCohomology X.analyticSpace (2 * X.dim)) :
    α X.fundamentalClass = X.canonicalTraceTop α :=
  eval_smoothProjective_fundamentalClass (d := X.dim) (toSpecC := X.toSpecC) α

/-- Universal non-vanishing `X.fundamentalClass ≠ 0` on EVERY `SmoothProjectiveHodgePackage`! -/
theorem fundamentalClass_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    X.fundamentalClass ≠ 0 := by
  have : Nonempty (ComplexPoints X.toSpecC) := X.nonempty_analyticSpace
  exact smoothProjective_fundamentalClass_ne_zero (d := X.dim) (toSpecC := X.toSpecC)

/-- Universal upper-degree rational cohomology vanishing `H^k_{sing}(X(ℂ), ℚ) = 0` (`k > 2d`)! -/
theorem rationalSingularCohomology_subsingleton_of_gt (X : SmoothProjectiveHodgePackage.{u})
    {k : ℕ} (hk : 2 * X.dim < k) :
    Subsingleton (RationalSingularCohomology X.analyticSpace k) :=
  smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := X.dim)
    (toSpecC := X.toSpecC) hk

/-- Canonical rational Poincaré pairing on EVERY `SmoothProjectiveHodgePackage` (`k ≤ 2d`)! -/
def rationalPoincarePairing (X : SmoothProjectiveHodgePackage.{u}) {k : ℕ} (hk : k ≤ 2 * X.dim) :
    RationalSingularCohomology X.analyticSpace k →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * X.dim - k) →ₗ[ℚ] ℚ :=
  smoothProjective_rationalPoincarePairing (d := X.dim) (toSpecC := X.toSpecC) hk

/-- Full rational Poincaré duality (cohomology-dual form) on EVERY
`SmoothProjectiveHodgePackage`! -/
def rationalPoincareDualityCohom (X : SmoothProjectiveHodgePackage.{u}) {k : ℕ}
    (hk : k ≤ 2 * X.dim) :
    RationalSingularCohomology X.analyticSpace k ≃ₗ[ℚ]
      Module.Dual ℚ (RationalSingularCohomology X.analyticSpace (2 * X.dim - k)) :=
  smoothProjective_rationalPoincareDualityCohom (d := X.dim) (toSpecC := X.toSpecC) hk

/-- Full rational Poincaré duality `H^k_{sing}(X(ℂ), ℚ) ≃ₗ[ℚ] H_{2d - k}(X(ℂ), ℚ)` on EVERY
`SmoothProjectiveHodgePackage`! -/
def rationalPoincareDuality (X : SmoothProjectiveHodgePackage.{u}) {k : ℕ} (hk : k ≤ 2 * X.dim) :
    RationalSingularCohomology X.analyticSpace k ≃ₗ[ℚ]
      (singularHomologyObj X.analyticSpace (2 * X.dim - k) : Type u) :=
  smoothProjective_rationalPoincareDuality (d := X.dim) (toSpecC := X.toSpecC) hk

/-- Universal Betti symmetry `b_k(X) = b_{2d - k}(X)` on EVERY `SmoothProjectiveHodgePackage`! -/
theorem betti_symmetry (X : SmoothProjectiveHodgePackage.{u}) {k : ℕ} (hk : k ≤ 2 * X.dim) :
    Module.finrank ℚ (RationalSingularCohomology X.analyticSpace k) =
      Module.finrank ℚ (RationalSingularCohomology X.analyticSpace (2 * X.dim - k)) :=
  smoothProjective_betti_symmetry (d := X.dim) (toSpecC := X.toSpecC) hk

/-- Canonical Lefschetz step preserves canonical Hodge classes (`hodgeClasses` form) on EVERY
`SmoothProjectiveHodgePackage`! -/
theorem canonicalLefschetzStep_mem_canonicalHodgeClasses (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) {α : RationalSingularCohomology X.analyticSpace (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim)
      (toSpecC := X.toSpecC) p).hodgeClasses) :
    X.projEmbedding.canonicalLefschetzStep p α ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := X.dim)
        (toSpecC := X.toSpecC) (p + 1)).hodgeClasses :=
  smoothProjective_canonicalLefschetzStep_mem_hodgeClasses (d := X.dim) X.projEmbedding p hα

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
