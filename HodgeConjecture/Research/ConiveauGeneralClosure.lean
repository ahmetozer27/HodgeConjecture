/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import HodgeConjecture.Cohomology.CorrespondenceCalculus
public import HodgeConjecture.Research.PhantomPrimitivityAndSecantPinch

/-!
# Faz 43B: Lefschetz-B'siz Genel Koniveau Kapatması (`ConiveauGeneralClosure`)

Bu modül, **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 axiom`,
`0 opaque`), doğrudan resmi sıfır-serbest-alanlı `ClayMillenniumHodgeConjecture` hedefi üzerinde
genel çözüm indirgemesindeki Lefschetz Standart Varsayımı `B` bağımlılığını kapatır:

1. **Genel Düzgün Koniveau Filtrasyonu `smoothConiveauSubspace c d p toSpecC` (`BÖLÜM 1`)**:
   - Keyfi `c, d, p : ℕ` için `N^c_sm H^{2p}(X^d, ℚ)` (boyut düşüşü `d - d_Y ≥ c` olan tüm
     pürüzsüz projektif `f : Y^{d_Y} ⟶ X^d` morfizmalarının Gysin itme gerimi) tanımlanır.
   - `smoothConiveauSubspace_antitone` (`c₁ ≤ c₂ → N^{c₂}_sm ≤ N^{c₁}_sm`) ve
     `smoothConiveauSubspace_one_middle_eq` (`N^1_sm H^{2m} = smoothConiveauOneMiddleSubspace`)
     kanıtlanır.
2. **Hodge Yarı-Basitliği ile Evrensel Koniveau Cebirsellik Motoru (`BÖLÜM 2`)**:
   - `hodgeClasses_mem_algebraic_of_mem_smoothConiveau`: `α ∈ Hdg^p(X^d) ∩ N^c_sm H^{2p}(X^d)` ise
     ve boyut düşüşü `≥ c` olan tüm `(Y^{d_Y}, q = p - (d - d_Y))` çiftlerinde Clay HC biliniyorsa
     `α ∈ canonicalAlgebraicClasses d toSpecC p` (hiçbir `[IrreducibleSpace]` varsayımı olmadan!).
   - **`satisfiesClayHodgeConjectureAt_of_hodge_le_coniveau_pred`**: HER `d` ve HER `1 ≤ p ≤ d`
     için `Hdg^p(X^d) ≤ N^{p-1}_sm H^{2p}(X^d)` **koşulsuz olarak** (Lefschetz `B` olmadan!)
     `SatisfiesClayHodgeConjectureAt d toSpecC p` verir.
   - **`satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne`**: HER boyut `d ≥ 2` (4-, 5-,
     6-katlılar, tek ve çift tüm boyutlar!) için `Hdg²(X^d) ≤ N¹_sm H⁴(X^d)` **doğrudan ve
     koşulsuz olarak** eşboyut-2 Clay Hodge Varsayımı'nı verir!
   - **`satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne`**: `[IrreducibleSpace]`
     varsayımı olmadan, HER pürüzsüz projektif 4-katlıda `Hdg²(X⁴) ≤ N¹_sm H⁴(X⁴)` tam
     `SatisfiesClayHodgeConjecture 4 toSpecC` verir.
3. **Lefschetz-B'siz Alt-Yarı Ana Kapatması & 5-Katlı Köprüsü (`BÖLÜM 3`)**:
   - Alt-yarı kapalıdır: `2p ≤ d` ve `d_Y < d` iken `q = p - (d - d_Y)` zorunlu olarak
     `2q < d_Y` ve `q < p` sağlar!
   - **`clayMillennium_of_lowerHalf_coniveauOne`**: Yalnızca alt-yarı (`d ≥ 4, 2 ≤ p ≤ d / 2`)
     için `Hdg^p(X^d) ≤ N¹_sm H^{2p}(X^d)` koşulu, **Lefschetz Standart Varsayımı `B` olmadan**
     doğrudan tam `ClayMillenniumHodgeConjecture.{u}` verir!
   - **`fivefold_clayHodge_of_fourfold_and_codimTwo_coniveauOne`**: Tüm 4-katlılarda
     `Hdg² ≤ N¹_sm` ve bir 5-katlıda `Hdg²(X⁵) ≤ N¹_sm H⁴(X⁵)` sağlanıyorsa o 5-katlıda tüm
     eşboyutlarda (`p = 0..5`) tam `SatisfiesClayHodgeConjecture 5` sağlanır.
   - **`clayMillennium_iff_lowerHalf_coniveauOne_of_hironaka`**: Hironaka çözünürlüğü altında
     tam `↔` denkliği kanıtlanır.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Statement HodgeConjecture.Cohomology HodgeConjecture.Cycles
open CategoryTheory AlgebraicGeometry
open scoped BigOperators TensorProduct

universe u

-- === BÖLÜM 1: Genel Düzgün Koniveau Filtrasyonu `N^c_sm H^{2p}(X^d, ℚ)` ===

/-- **Genel Düzgün Koniveau-`c` Altuzayı (`smoothConiveauSubspace c d p toSpecC`)**:
`N^c_sm H^{2p}(X^d, ℚ)`, boyut düşüşü en az `c` (`d_Y + c ≤ d`, `d - d_Y ≤ p`, `p ≤ d`) olan tüm
pürüzsüz projektif `f : Y^{d_Y} ⟶ X^d` morfizmalarının Gysin itmeleri `f_* γ` tarafından gerilen
`ℚ`-altuzayıdır. -/
def smoothConiveauSubspace {X : Scheme.{u}} (c d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
  Submodule.span ℚ
    (Set.ofPred fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecC = toSpecY)
        (_ : d_Y + c ≤ d) (_ : d - d_Y ≤ p) (_ : p ≤ d)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (p - (d - d_Y)))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
          (by omega : 2 * (p - (d - d_Y)) ≤ 2 * d_Y)
          (by omega : 2 * p ≤ 2 * d)
          (by omega : 2 * d_Y - 2 * (p - (d - d_Y)) = 2 * d - 2 * p) γ = β)

/-- Koniveau filtrasyonu ters-monotondur: `c₁ ≤ c₂ → N^{c₂}_sm ≤ N^{c₁}_sm`. -/
theorem smoothConiveauSubspace_antitone {X : Scheme.{u}} {c₁ c₂ d p : ℕ} (hc : c₁ ≤ c₂)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    smoothConiveauSubspace c₂ d p toSpecC ≤ smoothConiveauSubspace c₁ d p toSpecC := by
  refine Submodule.span_mono ?_
  rintro β ⟨Y, d_Y, toSpecY, _, _, f, hi, hdrop, hcod, hpd, γ, hγ⟩
  exact ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi, by omega, hcod, hpd, γ, hγ⟩

/-- Çift boyut `d = 2m`, orta eşboyut `p = m` ve `c = 1` durumunda `smoothConiveauSubspace 1 (2m) m`
tam olarak Faz 28'in `smoothConiveauOneMiddleSubspace m` altuzayına eşittir! -/
theorem smoothConiveauSubspace_one_middle_eq {X : Scheme.{u}} (m : ℕ)
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX] :
    smoothConiveauSubspace 1 (2 * m) m toSpecX = smoothConiveauOneMiddleSubspace m toSpecX := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro β ⟨Y, d_Y, toSpecY, _, _, f, hi, hdrop, hcod, _, γ, hγ⟩
    have hq : m - (2 * m - d_Y) = d_Y - m := by omega
    have hcast :
        ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a ≤ 2 * d_Y) (hb : 2 * b ≤ 2 * d_Y)
          (hda : 2 * d_Y - 2 * a = 2 * (2 * m) - 2 * m)
          (hdb : 2 * d_Y - 2 * b = 2 * (2 * m) - 2 * m)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a)),
          ∃ v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * b),
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi hb
              (by omega : 2 * m ≤ 2 * (2 * m)) hdb v =
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi ha
              (by omega : 2 * m ≤ 2 * (2 * m)) hda u := by
      rintro a _ rfl ha hb hda hdb u; exact ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := hcast hq (by omega) (by omega) (by omega) (by omega) γ
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi,
      by omega, by omega, v, hv.trans hγ⟩
  · refine Submodule.span_le.mpr ?_
    rintro β ⟨Y, d_Y, toSpecY, _, _, f, hi, hm_le, hdY_lt, γ, hγ⟩
    have hq : d_Y - m = m - (2 * m - d_Y) := by omega
    have hcast :
        ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a ≤ 2 * d_Y) (hb : 2 * b ≤ 2 * d_Y)
          (hda : 2 * d_Y - 2 * a = 2 * (2 * m) - 2 * m)
          (hdb : 2 * d_Y - 2 * b = 2 * (2 * m) - 2 * m)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a)),
          ∃ v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * b),
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi hb
              (by omega : 2 * m ≤ 2 * (2 * m)) hdb v =
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := 2 * m) f hi ha
              (by omega : 2 * m ≤ 2 * (2 * m)) hda u := by
      rintro a _ rfl ha hb hda hdb u; exact ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := hcast hq (by omega) (by omega) (by omega) (by omega) γ
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f, hi,
      by omega, by omega, by omega, v, hv.trans hγ⟩

-- === BÖLÜM 2: Hodge Yarı-Basitliği ile Evrensel Koniveau Cebirsellik Motoru ===

/-- Yardımcı: `smoothProjective_canonicalPureHodgeStructureEven` polarizasyonunu kurar. -/
private lemma exists_polarization_even {X : Scheme.{u}} {d p : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] :
    Nonempty (Polarization
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p)) := by
  obtain ⟨e⟩ := hproj.exists_closedImmersion
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p
  let P_raw := smoothProjective_canonicalPolarization (d := d) e (2 * p)
  refine ⟨{
    form := P_raw.form
    parity_symm := P_raw.parity_symm
    hodgeRiemann_ortho := fun r₁ r₂ hne u hu v hv ↦ P_raw.hodgeRiemann_ortho r₁ r₂ hne u hu v hv
    hodgeRiemann_pos := fun u hu ↦ by
      have hweil : V.weilOperator u =
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
            (2 * p)).weilOperator u := by
        classical
        let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
        let du := DirectSum.decompose V.hodgePiece u
        have hsum : u = ∑ r ∈ du.support, (du r : Complexification V.carrier) :=
          (DirectSum.sum_support_decompose V.hodgePiece u).symm
        have hL : V.weilOperator u =
            ∑ r ∈ du.support, V.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum V.weilOperator _ _
        have hR : H2.weilOperator u =
            ∑ r ∈ du.support, H2.weilOperator (du r : Complexification V.carrier) := by
          conv_lhs => rw [hsum]
          exact map_sum H2.weilOperator _ _
        rw [hL, hR]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [V.weilOperator_apply_of_mem (du r).prop,
          H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier)) (du r).prop]
        congr 2
      rw [hweil]
      exact P_raw.hodgeRiemann_pos u hu }⟩

/-- Yardımcı: İki `HodgeSubstructure` toplamı (`W₁ + W₂`) bir `HodgeSubstructure`dır. -/
private def hodgeSubstructureSup {k : ℤ} {V : PureHodgeStructure.{u} k}
    (W₁ W₂ : HodgeSubstructure V) : HodgeSubstructure V :=
  let i₁ : W₁.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₁.toSubmodule.subtype
  let i₂ : W₂.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₂.toSubmodule.subtype
  hodgeSubstructure_range_of_shift (k₁ := k) (k₂ := k)
    (V₁ := prodPureHodgeStructure W₁.toPureHodgeStructure W₂.toPureHodgeStructure)
    (V₂ := V) (i₁.coprod i₂) 0 (fun r z hz ↦ by
      change z ∈ _ ⊔ _ at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h1 : (i₁.coprod i₂).comp (LinearMap.inl ℚ _ _) = i₁ := by ext x; simp
      have h2 : (i₁.coprod i₂).comp (LinearMap.inr ℚ _ _) = i₂ := by ext x; simp
      rw [h1, h2, add_zero]
      exact Submodule.add_mem _ hu hv)

/-- Yardımcı: `⊥` bir `HodgeSubstructure`dır. -/
private def hodgeSubstructureBot {k : ℤ} (V : PureHodgeStructure.{u} k) :
    HodgeSubstructure V :=
  hodgeSubstructure_range_of_shift (k₁ := k) (k₂ := k) (V₁ := V) (V₂ := V) 0 0 (fun r _ _ ↦ by
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _)

/-- Yardımcı: Sonlu sayıda `HodgeSubstructure`ın toplamı yine bir `HodgeSubstructure`dır. -/
private lemma exists_hodgeSubstructure_finset_sum {k : ℤ} {V : PureHodgeStructure.{u} k}
    (s : Finset (HodgeSubstructure V)) :
    ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ s, W.toSubmodule := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨hodgeSubstructureBot V, ?_⟩
    change LinearMap.range (0 : V.carrier →ₗ[ℚ] V.carrier) =
      ∑ W ∈ (∅ : Finset (HodgeSubstructure V)), W.toSubmodule
    simp
  | @insert W₀ t hW₀ ih =>
    rcases ih with ⟨U', hU'⟩
    refine ⟨hodgeSubstructureSup W₀ U', ?_⟩
    rw [Finset.sum_insert hW₀, ← hU']
    change LinearMap.range (W₀.toSubmodule.subtype.coprod U'.toSubmodule.subtype) =
      W₀.toSubmodule + U'.toSubmodule
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype,
      Submodule.add_eq_sup]

/-- Yardımcı: Polarize bir çift ağırlıklı saf Hodge yapısında sonlu sayıda Hodge alt-yapısının
toplamında yatan her Hodge sınıfı, her alt-yapıdaki Hodge sınıflarının toplamı olarak ayrışır. -/
private lemma hodgeClass_mem_sum_hodgeSubstructures {p : ℤ} {V : PureHodgeStructure.{u} (2 * p)}
    [Module.Finite ℚ V.carrier] (P_V : Polarization V) (s : Finset (HodgeSubstructure V))
    (x : V.carrier) (hx_hdg : x ∈ V.hodgeClasses) (hx_mem : x ∈ ∑ W ∈ s, W.toSubmodule) :
    ∃ g : HodgeSubstructure V → V.carrier,
      (∀ W ∈ s, g W ∈ W.toSubmodule ∧ g W ∈ V.hodgeClasses) ∧ ∑ W ∈ s, g W = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty] at hx_mem
    have hx0 : x = 0 := by simpa using hx_mem
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hx0]⟩
  | @insert W₀ t hW₀ ih_s =>
    rw [Finset.sum_insert hW₀] at hx_mem
    obtain ⟨U_t, hU_t⟩ := exists_hodgeSubstructure_finset_sum t
    let Vprod := prodPureHodgeStructure W₀.toPureHodgeStructure U_t.toPureHodgeStructure
    let Pprod : Polarization Vprod :=
      (P_V.restrictSubstructure W₀).prod (P_V.restrictSubstructure U_t)
    let i₁ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₀.toSubmodule.subtype
    let i₂ : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := U_t.toSubmodule.subtype
    let addMap : Vprod.carrier →ₗ[ℚ] V.carrier := i₁.coprod i₂
    have hadd_shift : ∀ (r : ℤ) (z : Complexification Vprod.carrier),
        z ∈ Vprod.hodgePiece r →
          LinearMap.baseChange ℂ addMap z ∈ V.hodgePiece (r + (p - p)) := by
      intro r z hz
      change z ∈ _ ⊔ _ at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h1 : addMap.comp (LinearMap.inl ℚ _ _) = i₁ := by
        ext y; change i₁ y + i₂ 0 = i₁ y; simp
      have h2 : addMap.comp (LinearMap.inr ℚ _ _) = i₂ := by
        ext y; change i₁ 0 + i₂ y = i₂ y; simp
      rw [h1, h2, sub_self, add_zero]
      exact Submodule.add_mem _ hu hv
    have hx_range : x ∈ LinearMap.range addMap := by
      rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
      rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    obtain ⟨⟨a, b⟩, hab_hdg, hab_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (p₁ := p) (p₂ := p) (V₁ := Vprod) (V₂ := V)
        Pprod addMap hadd_shift hx_hdg hx_range
    have ha_hdg : a.val ∈ V.hodgeClasses := by
      have hfst : LinearMap.baseChange ℂ
          (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier U_t.toPureHodgeStructure.carrier)
          (complexificationMap Vprod.carrier (a, b)) =
          complexificationMap W₀.toPureHodgeStructure.carrier a := by
        change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] (a, b)) = (1 : ℂ) ⊗ₜ[ℚ] a
        rw [LinearMap.baseChange_tmul]; rfl
      have hmem_a : complexificationMap W₀.toPureHodgeStructure.carrier a ∈
          W₀.toPureHodgeStructure.hodgePiece p := by
        rw [← hfst]
        have hmem : complexificationMap Vprod.carrier (a, b) ∈ Vprod.hodgePiece p := hab_hdg
        change _ ∈ _ ⊔ _ at hmem
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩
        rw [← hEq, map_add]
        have h1 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inl ℚ _ _) u) = u := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inl ℚ _ _) = LinearMap.id := by
            ext _; rfl
          rw [hc, LinearMap.baseChange_id, LinearMap.id_apply]
        have h2 : LinearMap.baseChange ℂ
            (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier U_t.toPureHodgeStructure.carrier)
            (LinearMap.baseChange ℂ (LinearMap.inr ℚ _ _) v) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
              U_t.toPureHodgeStructure.carrier).comp (LinearMap.inr ℚ _ _) = 0 := by
            ext _; rfl
          rw [hc]; simp
        rw [h1, h2, add_zero]; exact hu
      let a' : W₀.toSubmodule := a
      have hsub_a : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
          (complexificationMap W₀.toPureHodgeStructure.carrier a) =
          complexificationMap V.carrier a.val := by
        change LinearMap.baseChange ℂ W₀.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] a') =
          (1 : ℂ) ⊗ₜ[ℚ] a'.val
        exact LinearMap.baseChange_tmul (R := ℚ) (A := ℂ) W₀.toSubmodule.subtype 1 a'
      change complexificationMap V.carrier a.val ∈ V.hodgePiece p
      rw [← hsub_a]; exact hmem_a
    have hb_hdg : b.val ∈ V.hodgeClasses := by
      have hba : b.val = x - a.val := eq_sub_of_add_eq' hab_eq
      rw [hba]; exact V.hodgeClasses.sub_mem hx_hdg ha_hdg
    have hb_mem : b.val ∈ ∑ W ∈ t, W.toSubmodule := by rw [← hU_t]; exact b.prop
    obtain ⟨g_t, hg_t_mem, hg_t_sum⟩ := ih_s b.val hb_hdg hb_mem
    refine ⟨fun W ↦ if W = W₀ then a.val else g_t W, fun W hW ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hW with rfl | hWt
      · simp [a.prop, ha_hdg]
      · have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne, hg_t_mem W hWt]
    · rw [Finset.sum_insert hW₀]; simp only [↓reduceIte]
      have hsum_t : ∑ W ∈ t, (if W = W₀ then a.val else g_t W) = ∑ W ∈ t, g_t W := by
        refine Finset.sum_congr rfl fun W hWt ↦ ?_
        have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne]
      rw [hsum_t, hg_t_sum]; exact hab_eq

/-- **EVRENSEL KONİVEAU CEBİRSELLİK MOTORU (`hodgeClasses_mem_algebraic_of_mem_smoothConiveau`)**:
`[IrreducibleSpace]` ve Lefschetz `B` olmadan: `α ∈ Hdg^p(X^d) ∩ N^c_sm H^{2p}(X^d)` ise ve boyut
düşüşü `≥ c` olan tüm kaynak çiftlerinde `(Y^{d_Y}, q = p - (d - d_Y))` Clay Hodge Varsayımı
sağlanıyorsa, `α ∈ canonicalAlgebraicClasses d toSpecC p`! -/
theorem hodgeClasses_mem_algebraic_of_mem_smoothConiveau {X : Scheme.{u}} {c d p : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (hLower : ∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY],
      d_Y + c ≤ d → d - d_Y ≤ p → p ≤ d →
      SatisfiesClayHodgeConjectureAt d_Y toSpecY (p - (d - d_Y)))
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα_hdg : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hα_con : α ∈ smoothConiveauSubspace c d p toSpecC) :
    α ∈ canonicalAlgebraicClasses d toSpecC p := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p
  obtain ⟨P_V⟩ := exists_polarization_even (d := d) (p := p) toSpecC
  have : Module.Finite ℚ V.carrier :=
    smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) (2 * p)
  rw [smoothConiveauSubspace, Finsupp.mem_span_iff_linearCombination] at hα_con
  rcases hα_con with ⟨coeff, hα_eq⟩
  have hgen_sub : ∀ β : Set.ofPred (fun β ↦
      ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Y toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecC = toSpecY)
        (_ : d_Y + c ≤ d) (_ : d - d_Y ≤ p) (_ : p ≤ d)
        (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
          (2 * (p - (d - d_Y)))),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
          (by omega : 2 * (p - (d - d_Y)) ≤ 2 * d_Y)
          (by omega : 2 * p ≤ 2 * d)
          (by omega : 2 * d_Y - 2 * (p - (d - d_Y)) = 2 * d - 2 * p) γ = β),
      ∃ W : HodgeSubstructure V, β.val ∈ W.toSubmodule ∧
        ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
          x ∈ canonicalAlgebraicClasses d toSpecC p := by
    rintro ⟨β, Y, d_Y, toSpecY, _, _, f, hi, hdrop, hcod, hpd, γ, hγ⟩
    let q := p - (d - d_Y)
    let VY := smoothProjective_canonicalPureHodgeStructureEven (d := d_Y) (toSpecC := toSpecY) q
    have : Module.Finite ℚ VY.carrier :=
      smoothProjective_rationalSingularCohomology_finite (d := d_Y) (toSpecC := toSpecY) (2 * q)
    obtain ⟨P_Y⟩ := exists_polarization_even (d := d_Y) (p := q) toSpecY
    let gMap : VY.carrier →ₗ[ℚ] V.carrier :=
      smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d) (by omega)
    have hg_shift : ∀ (r : ℤ) (y : Complexification VY.carrier),
        y ∈ VY.hodgePiece r →
          LinearMap.baseChange ℂ gMap y ∈ V.hodgePiece (r + ((p : ℤ) - (q : ℤ))) := by
      intro r y hy
      have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y) (d₂ := d) f hi
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d) (by omega) r y hy
      have hshift_eq : r + ((d : ℤ) - (d_Y : ℤ)) = r + ((p : ℤ) - (q : ℤ)) := by omega
      rwa [hshift_eq] at h1
    let W : HodgeSubstructure V :=
      hodgeSubstructure_range_of_shift gMap ((p : ℤ) - (q : ℤ)) hg_shift
    refine ⟨W, ⟨γ, hγ⟩, fun x hxW hxHdg ↦ ?_⟩
    obtain ⟨η, hη_hdg, hη_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (V₁ := VY) (V₂ := V) P_Y gMap hg_shift hxHdg hxW
    have hη_alg : η ∈ canonicalAlgebraicClasses d_Y toSpecY q := by
      have hEq := (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq d_Y toSpecY q).mp
        (hLower Y d_Y toSpecY hdrop hcod hpd)
      exact hEq ▸ hη_hdg
    have hpush_alg := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
      (d_Y := d_Y) (d_X := d) (q := q) f hi (by omega) (by omega) hη_alg
    have haux : ∀ {a : ℕ} (ha : a = p) (h1 : 2 * a ≤ 2 * d)
        (h2 : 2 * d_Y - 2 * q = 2 * d - 2 * a),
        smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
            (by omega : 2 * q ≤ 2 * d_Y) h1 h2 η ∈
          canonicalAlgebraicClasses d toSpecC a →
        gMap η ∈ canonicalAlgebraicClasses d toSpecC p := by
      rintro _ rfl h1 h2 h; exact h
    rw [← hη_eq]
    exact haux (by omega : q + (d - d_Y) = p) _ _ hpush_alg
  choose W_of hW_mem hW_alg using hgen_sub
  let s : Finset (HodgeSubstructure V) := coeff.support.image W_of
  have hα_sum : α ∈ ∑ W ∈ s, W.toSubmodule := by
    rw [← hα_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun b hb ↦ ?_
    have hmem_s : W_of b ∈ s := Finset.mem_image_of_mem W_of hb
    have hle : (W_of b).toSubmodule ≤ ∑ W ∈ s, W.toSubmodule := by
      rw [← Finset.add_sum_erase _ _ hmem_s, Submodule.add_eq_sup]
      exact le_sup_left
    exact hle (Submodule.smul_mem _ _ (hW_mem b))
  obtain ⟨g, hg_mem, hg_sum⟩ := hodgeClass_mem_sum_hodgeSubstructures P_V s α hα_hdg hα_sum
  rw [← hg_sum]
  refine Submodule.sum_mem _ fun W hW ↦ ?_
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hW
  exact hW_alg b (g (W_of b)) (hg_mem (W_of b) hW).1 (hg_mem (W_of b) hW).2

/-- **LEFSCHETZ-B'SİZ `N^{p-1}` CEBİRSELLİK TEOREMİ
(`satisfiesClayHodgeConjectureAt_of_hodge_le_coniveau_pred`)**:
HER boyut `d`, HER `1 ≤ p ≤ d` ve HER pürüzsüz projektif `X^d` için (`[IrreducibleSpace]` ve
Lefschetz `B` olmadan!):
`Hdg^p(X^d) ≤ N^{p-1}_sm H^{2p}(X^d, ℚ) → SatisfiesClayHodgeConjectureAt d toSpecC p`! -/
theorem satisfiesClayHodgeConjectureAt_of_hodge_le_coniveau_pred {X : Scheme.{u}} {d p : ℕ}
    (hp : 1 ≤ p) (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses ≤ smoothConiveauSubspace (p - 1) d p toSpecC) :
    SatisfiesClayHodgeConjectureAt d toSpecC p := by
  rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  apply le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p)
  intro α hα
  refine hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := p - 1) toSpecC ?_ hα (hCon hα)
  intro Y d_Y toSpecY _ _ hdrop hcod hpd
  have hq : p - (d - d_Y) = 0 ∨ p - (d - d_Y) = 1 := by omega
  rcases hq with hq0 | hq1
  · rw [hq0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
  · rw [hq1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY

/-- **TÜM BOYUTLARDA (`d ≥ 2`) EŞBOYUT-2 (`p = 2`) LEFSCHETZ-B'SİZ KONİVEAU-1 TEOREMİ
(`satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne`)**:
4-katlı, 5-katlı, 6-katlı, tek veya çift **HER** pürüzsüz projektif `X^d` için
`Hdg²(X^d) ≤ N¹_sm H⁴(X^d, ℚ)` koşulu (Lefschetz `B` ve `[IrreducibleSpace]` olmadan!)
doğrudan `SatisfiesClayHodgeConjectureAt d toSpecC 2` verir! -/
theorem satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne {X : Scheme.{u}} {d : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) 2).hodgeClasses ≤ smoothConiveauSubspace 1 d 2 toSpecC) :
    SatisfiesClayHodgeConjectureAt d toSpecC 2 :=
  satisfiesClayHodgeConjectureAt_of_hodge_le_coniveau_pred (d := d) (p := 2) (by omega)
    toSpecC hCon

/-- **`[IrreducibleSpace]` ŞARTSIZ 4-KATLI KONİVEAU-1 TAM CLAY HODGE TEOREMİ
(`satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne`)**:
İndirgenebilir veya indirgenemez **HER** pürüzsüz projektif 4-katlıda `Hdg²(X⁴) ≤ N¹_sm H⁴(X⁴)`
koşulu tüm eşboyutlarda (`p = 0..4` ve `p > 4`) tam `SatisfiesClayHodgeConjecture 4 toSpecC`
verir! -/
theorem satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (hCon : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecC) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecC) :
    SatisfiesClayHodgeConjecture 4 toSpecC := by
  intro p
  by_cases hp0 : p = 0
  · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecC
  · by_cases hp1 : p = 1
    · subst hp1; exact clay_lefschetz_one_one_unconditional 4 toSpecC
    · by_cases hp2 : p = 2
      · subst hp2
        exact satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne toSpecC hCon
      · by_cases hp3 : p = 3
        · subst hp3
          exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecC (by omega)
        · by_cases hp4 : p = 4
          · subst hp4; exact satisfiesClayHodgeConjectureAt_dim 4 toSpecC
          · exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecC (by omega)

-- === BÖLÜM 3: Lefschetz-B'siz Alt-Yarı Ana Kapatması & 5-Katlı Köprüsü ===

/-- **Alt-Yarı Düzgün Koniveau-1 İlkesi (`LowerHalfSmoothConiveauOne`)**:
Yalnızca alt-yarıdaki (`d ≥ 4`, `2 ≤ p ≤ d / 2`) eşboyutlarda her rasyonel Hodge sınıfı
`N¹_sm H^{2p}(X^d, ℚ)` içinde yatar. -/
def LowerHalfSmoothConiveauOne : Prop :=
  ∀ (d p : ℕ), 4 ≤ d → 2 ≤ p → 2 * p ≤ d →
    ∀ (X : Scheme.{u}) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses ≤ smoothConiveauSubspace 1 d p toSpecC

/-- **LEFSCHETZ-B'SİZ GENEL ÇÖZÜM KAPATMASI (`clayMillennium_of_lowerHalf_coniveauOne`)**:
Alt-yarı (`2p ≤ d`) düzgün koniveau-1 ilkesi `LowerHalfSmoothConiveauOne`, **Lefschetz Standart
Varsayımı `B` olmadan** doğrudan tam `ClayMillenniumHodgeConjecture.{u}` verir!
(İspat: `2p ≤ d` ve `d_Y < d` iken `q = p - (d - d_Y)` zorunlu olarak `2q < d_Y` ve `q < p`
sağlar; `p` üzerinde güçlü tümevarım `p = 0, 1`'de kapanır ve `EvenDimMiddleHodgeConjecture`
üzerinden Faz 27B ana denkliğiyle tüm `(d, p)`'yi çözer.) -/
theorem clayMillennium_of_lowerHalf_coniveauOne
    (hLow : LowerHalfSmoothConiveauOne.{u}) :
    ClayMillenniumHodgeConjecture.{u} := by
  have hLowerHalf : ∀ (p d : ℕ), 2 * p ≤ d →
      ∀ (X : Scheme.{u}) (toSpecC : X ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
        SatisfiesClayHodgeConjectureAt d toSpecC p := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro d hle X toSpecC _ _
      by_cases hp0 : p = 0
      · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC
      · by_cases hp1 : p = 1
        · subst hp1; exact clay_lefschetz_one_one_unconditional d toSpecC
        · have hp2 : 2 ≤ p := by omega
          have hd4 : 4 ≤ d := by omega
          rw [satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
          apply le_antisymm (canonicalAlgebraicClasses_le_hodgeClasses d toSpecC p)
          intro α hα
          refine hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := 1) toSpecC ?_ hα
            (hLow d p hd4 hp2 hle X toSpecC hα)
          intro Y d_Y toSpecY _ _ hdrop hcod hpd
          exact ih (p - (d - d_Y)) (by omega) d_Y (by omega) Y toSpecY
  rw [clayMillennium_iff_evenDim_middleCodim]
  intro m _ X toSpecX _ _
  exact hLowerHalf m (2 * m) le_rfl X toSpecX

/-- **5-KATLI TAM CLAY HODGE KÖPRÜSÜ (`fivefold_clayHodge_of_fourfold_and_codimTwo_coniveauOne`)**:
Lefschetz `B` olmadan: tüm 4-katlılarda `Hdg² ≤ N¹_sm` sağlanıyorsa VE bir 5-katlı `X⁵`'te
`Hdg²(X⁵) ≤ N¹_sm H⁴(X⁵)` sağlanıyorsa, `X⁵` üzerinde **tüm eşboyutlarda (`p = 0..5`)** tam
`SatisfiesClayHodgeConjecture 5 toSpecC` koşulsuz sağlanır! -/
theorem fivefold_clayHodge_of_fourfold_and_codimTwo_coniveauOne
    (hFour : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecW) 2).hodgeClasses ≤ smoothConiveauSubspace 1 4 2 toSpecW)
    {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (hFive2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 5)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ smoothConiveauSubspace 1 5 2 toSpecX) :
    SatisfiesClayHodgeConjecture 5 toSpecX := by
  have hFourHC : ∀ (W : Scheme.{u}) (toSpecW : W ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW],
      SatisfiesClayHodgeConjectureAt 4 toSpecW 2 := fun W toSpecW _ _ ↦
    satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne toSpecW (hFour W toSpecW)
  intro p
  by_cases hp0 : p = 0
  · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional 5 toSpecX
  · by_cases hp1 : p = 1
    · subst hp1; exact clay_lefschetz_one_one_unconditional 5 toSpecX
    · by_cases hp2 : p = 2
      · subst hp2
        exact satisfiesClayHodgeConjectureAt_two_of_hodge_le_coniveauOne toSpecX hFive2
      · by_cases hp3 : p = 3
        · subst hp3
          exact surfaceClasses_allDims_of_fourfold_hodge hFourHC 5 toSpecX (by omega)
        · by_cases hp4 : p = 4
          · subst hp4
            exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 5 toSpecX (by omega)
          · by_cases hp5 : p = 5
            · subst hp5; exact satisfiesClayHodgeConjectureAt_dim 5 toSpecX
            · exact satisfiesClayHodgeConjectureAt_of_gt_dim 5 toSpecX (by omega)

/-- **HİRONAKA ALTINDA TAM `↔` DENKLİĞİ (`clayMillennium_iff_lowerHalf_coniveauOne_of_hironaka`)**:
Her eşboyut-`p` indirgenemez altvaryete için pürüzsüz çözünürlük mevcutsa,
`ClayMillenniumHodgeConjecture` tam olarak `LowerHalfSmoothConiveauOne` ile denktir
(Lefschetz `B` olmadan!). -/
theorem clayMillennium_iff_lowerHalf_coniveauOne_of_hironaka
    (hRes : ∀ (X : Scheme.{u}) (d p : ℕ) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
      (_ : 2 ≤ p) (_ : p ≤ d) (η : X) (hη : Order.coheight η = (p : ℕ∞)),
      ∃ (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension (d - p) toSpecY) (_ : IsProjectiveOverSpecC toSpecY)
        (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY),
        smoothProjective_gysinPushforward (d₁ := d - p) (d₂ := d) f hi
          (Nat.zero_le _) (by omega : 2 * p ≤ 2 * d) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
          irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecX) η hη) :
    ClayMillenniumHodgeConjecture.{u} ↔ LowerHalfSmoothConiveauOne.{u} := by
  classical
  constructor
  · intro hClay d p hd4 hp2 hle X toSpecX _ _ α hα
    obtain ⟨z, rfl⟩ := hClay X d toSpecX p α hα
    dsimp only [smoothProjective_canonicalCycleClassMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [finsum_def]
    split_ifs with hfin
    · refine Submodule.sum_mem _ fun η _ ↦ ?_
      by_cases hη : Order.coheight η = (p : ℕ∞)
      · simp only [hη, ↓reduceDIte]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨Y, toSpecY, _, _, f, hi, hpush⟩ := hRes X d p toSpecX hp2 (by omega) η hη
        have hq : p - (d - (d - p)) = 0 := by omega
        have hcast :
            ∀ {a : ℕ} (ha : a = 0) (ha_le : 2 * a ≤ 2 * (d - p))
              (hda : 2 * (d - p) - 2 * a = 2 * d - 2 * p),
              ∃ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * a),
                smoothProjective_gysinPushforward (d₁ := d - p) (d₂ := d) f hi ha_le
                  (by omega : 2 * p ≤ 2 * d) hda γ =
                irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecX) η hη := by
          rintro _ rfl ha_le hda
          exact ⟨rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)), hpush⟩
        obtain ⟨γ, hγ⟩ := hcast hq (by omega) (by omega)
        change irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecX) η hη ∈
          smoothConiveauSubspace 1 d p toSpecX
        exact Submodule.subset_span ⟨Y, d - p, toSpecY, inferInstance, inferInstance, f, hi,
          by omega, by omega, by omega, γ, hγ⟩
      · simp only [hη, ↓reduceDIte]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · exact clayMillennium_of_lowerHalf_coniveauOne

end HodgeConjecture.Research
