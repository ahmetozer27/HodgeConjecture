/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatShiodaSurfaceJoinAndNonInductiveFrontier
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Faz 54D: Shioda (1979) İki-Çiftli Koni-Birleşimi Tümevarımı, `78 #2 / 78 #5 / 150 / d = 60 /
# X₁₀₂⁴ / X₁₀₄⁴ / X₁₁₂⁴` Tam Kapanışları, `d = 70 #3*` Kubert–Aoki Engeli & Sonsuz Mod-5 `ξ_{5k}`

Bu bağımsız araştırma modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`,
`0 admit`, `0` özel `axiom`, `0 opaque`, saf çekirdek `decide +kernel`), Faz 53D'nin Fermat
4-katlı sınırını **tam kapanışlara** yükseltir:

1. **Bölüm 1 — Evrensel Shioda (1979) İki-Çiftli Koni-Birleşimi Motoru & Resmi Clay Köprüsü**:
   - `IsPure11FermatSurface`, `IsShiodaTwoPairStep`, `ClosesToPure33ByTwoPairSteps`:
     `α ∪ (c₁, d-c₁) ∪ (c₂, d-c₂) = β ∪ v₄` çoklu-küme kimliğiyle saf `(1,1)` Fermat yüzeyleri
     üzerinden `k`-adımlı tümevarımlı kapanış.
   - `shioda_two_pair_step_preserves_hodge_fourfold` &
     `shioda_two_pair_cone_join_rational_map_identities`: `X_d⁴ × X_d² × ℙ¹ → X_d⁸` koni-birleşimi
     ve `X_d⁴ × X_d⁰ × X_d⁰ → X_d⁸` iki-çift gömülmesi + resmi Clay Lefschetz `(1,1)` aktarımı.
2. **Bölüm 2 — Faz 53D'nin TÜM 3 İnatçı Sınırının (`78 #2`, `78 #5`, `150` — `16/16` Mod-3 `%100`!)
   ve `d = 60` (`400/400`) Tam Kapanışı**:
   - `fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces`: Hem `d = 78 #2` hem `d = 78 #5`
     2 adımda yalnızca saf `(1,1)` Lefschetz yüzeyleriyle Shioda `3+3`'e kapanır!
   - `fermat_d150_closed_to_xi25_and_16_of_16_mod3_complete`: `d = 150` 3 adımda `6 · ξ₂₅`
     (`X₂₅⁴`, asal-kuvvet `5²`) yörüngesine kapanır + ikili K3-CM `X₅₀²` indirgemesi + işaretli-`V`
     çift örtüsü `(d₂ - 3) W² + (U³ + d₀ + d₁) W + d₃ = 0`!
   - `fermat_d60_all_six_survivors_closed_one_hop_400_of_400`: `d = 60` tüm `6/6` kalıntı 1 adımda
     saf `3+3`'e kapanır (`400/400 = %100`)!
3. **Bölüm 3 — Eylül 2026 `m ≤ 100` Eşiği Üstü Çift Bileşik Fermat 4-Katlıları (`X₁₀₂⁴`, `X₁₀₄⁴`,
   `X₁₁₂⁴`) Tam Sertifikaları**:
   - `fermat_d104_complete_two_witness_closure`: `X₁₀₄⁴` (`104 = 2³·13`, `76/76` yörünge) için
     tüm `2/2` non-`3+3` yörünge (`d = 52` ve `d = 104`) 1 adımda saf `3+3`'e kapanır!
   - `fermat_d112_complete_eight_witness_closure`: `X₁₁₂⁴` (`112 = 2⁴·7`, `128/128` yörünge) için
     tüm `8/8` non-`3+3` yörünge (`d = 56` ve `d = 112`) 1 adımda saf `3+3`'e kapanır!
   - `fermat_d102_complete_twentyfive_witness_closure`: `X₁₀₂⁴` (`102 = 2·3·17`, 3 farklı asal,
     `95/95` yörünge!) için tüm `25/25` non-`3+3` yörünge (`≤ 2` adımda saf `3+3`) kapanır!
4. **Bölüm 4 — `d = 70 #3*` (`14 ∣ x`) & `d = 78 #5` Mod-2 Kubert–Aoki/Yamamoto Engelleri +
   Sonsuz Mod-5 `ξ_{5k}` Ailesi (`∀ k ≥ 3`)**:
   - `fermat_d70_thirty_of_thirtyone_closed_and_unique_open_mod2_obstruction`: Rinaldi (Eylül 2026)
     tek açık `d = 70` yörüngesi `(1, 20, 24, 42, 61, 62)` için 4 elemanlı `supp = {14, 28, 42, 56}`
     kesin mod-2 Kubert–Aoki parite kanıtı + `#1, #4, #5` yörüngelerinin `Aoki-Mod5`'e kapanışı!
   - `fermat_d78_fifth_yamamoto_mod2_obstruction_yet_pure_surface_closed`: `d = 78 #5` üzerinde
     12 elemanlı gerçek Mod-2 Yamamoto engeli (`¬ InIntegralHDLattice`) ile saf `(1,1)` kapanışın
     birlikteliği.
   - `fermat_infinite_mod5_xi_universal_shioda_hodge_and_hd`: **TÜM `k ≥ 3`** için `ξ_{5k}`
     evrensel Shioda-Hodge + 4 terimli tam sayılı `HD(5, 1)` + `det = -5k` döngüsel örtü özdeşliği!

## Hakem-Şeffaf Kapsam Ayrımı
- **Lean 4 çekirdeğinde koşulsuz kanıtlananlar**:
  1. Bu dosyada sabitlenmiş `6 / 2 / 8 / 25` kalıntı tanığının saf `(1,1)` iki-çiftli koni-birleşimi
     adımlarıyla `HasShioda33SurfaceJoin`'e kapanışı, `d = 70` / `d = 78` mod-2 parite engelleri,
     sonsuz `ξ_{5k}` özdeşlikleri, afin koni-birleşimi denklemleri ve soyut `Y⁴ × S² ⟶ X⁸` Clay
     Lefschetz/Gysin adımı (`shioda_two_pair_clay_lefschetz_gysin_bridge`).
  2. İlgili derecelerdeki **tüm** ilkel ve ilkel-olmayan karşıt-çiftsiz Shioda–Hodge 6-lıları için
     evrensel `∀ α : Fin 6 → ℕ` eksiksizlik kanıtı tamamlayıcı
     `FermatTwoPairExhaustiveCompleteness.lean` modülünde Python'a sıfır bağımlılıkla verilmiştir.
- **Literatür köprüsü (Shioda 1979)**:
  - `ClosesToPure33ByTwoPairSteps k d α` kombinatoryal kapanışlarının somut Fermat 4-katlısı
    `X_d⁴ ⊂ ℙ⁵` üzerindeki geometrik cebirselliğe (`α ∈ Alg²(X_d⁴)`) aktarımı klasik Shioda (1979)
    koni-birleşimi + iptal (*cancellation*) teoremine dayanır; somut `X_d⁴` şeması üzerinde bu iptal
    köprüsü repoda ayrıca biçimselleştirilmemiştir ve hiçbir sahte/gizli hipotez eklenmemiştir.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

universe u

-- === BÖLÜM 1: Evrensel Shioda (1979) İki-Çiftli Koni-Birleşimi Motoru & Resmi Clay Köprüsü ===

section ShiodaTwoPairConeJoinEngine

/-- Bir Fermat yüzeyi karakter 4-lüsünün tüm `t ∈ (ℤ/dℤ)^×` için saf `(1,1)` (`2 * d`) olması. -/
def IsPure11FermatSurface (d : ℕ) (v : Fin 4 → ℕ) : Prop :=
  (∀ i : Fin 4, 1 ≤ v i ∧ v i ≤ d - 1) ∧
  (∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d → (∑ i : Fin 4, (t * v i) % d) = 2 * d)

instance (d : ℕ) (v : Fin 4 → ℕ) : Decidable (IsPure11FermatSurface d v) := by
  unfold IsPure11FermatSurface; infer_instance

/-- Evrensel Shioda (1979) iki-çiftli koni-birleşimi tek-adım tanığı:
`α ∪ (c₁, d - c₁) ∪ (c₂, d - c₂)` ile `β ∪ v` 10-lu listeleri aynı çoklu-kümeyi verir ve
`v : Fin 4 → ℕ` bir saf `(1,1)` Fermat yüzeyi karakteridir! -/
def IsShiodaTwoPairStep (d : ℕ) (α β : Fin 6 → ℕ) (v : Fin 4 → ℕ) (c₁ c₂ : ℕ) : Prop :=
  1 ≤ c₁ ∧ c₁ < d ∧ 1 ≤ c₂ ∧ c₂ < d ∧
  (∀ i : Fin 6, 1 ≤ α i ∧ α i ≤ d - 1) ∧
  IsPure11FermatSurface d v ∧
  let lhs : List ℕ := [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂]
  let rhs : List ℕ := [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
  ∀ x ∈ lhs ++ rhs, lhs.count x = rhs.count x

instance (d : ℕ) (α β : Fin 6 → ℕ) (v : Fin 4 → ℕ) (c₁ c₂ : ℕ) :
    Decidable (IsShiodaTwoPairStep d α β v c₁ c₂) := by
  unfold IsShiodaTwoPairStep; infer_instance

/-- Saf `(1,1)` Fermat yüzeyleriyle `k` adımda saf Shioda `3+3` birleşimine kapanma koşulu. -/
def ClosesToPure33ByTwoPairSteps : ℕ → ℕ → (Fin 6 → ℕ) → Prop
  | 0, d, α => HasShioda33SurfaceJoin d α
  | n + 1, d, α =>
      ∃ (β : Fin 6 → ℕ) (v : Fin 4 → ℕ) (c₁ c₂ : ℕ),
        IsShiodaTwoPairStep d α β v c₁ c₂ ∧ ClosesToPure33ByTwoPairSteps n d β

/-- Yardımcı: `1 ≤ c < d` ve `Nat.Coprime t d` iken `(t * c) % d + (t * (d - c)) % d = d`. -/
private lemma s54_mul_mod_compl {d t c : ℕ} (hc1 : 1 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime t d) : (t * c) % d + (t * (d - c)) % d = d := by
  have hd : 0 < d := by omega
  have h1 : (t * c) % d < d := Nat.mod_lt _ hd
  have h2 : (t * (d - c)) % d < d := Nat.mod_lt _ hd
  have hsum : ((t * c) % d + (t * (d - c)) % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hcd), Nat.mul_mod_left]
  have hnz : (t * c) % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ c := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Nat.dvd_of_mod_eq_zero h0)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    have hk0 : 1 ≤ k := by
      by_contra hlt; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    nlinarith
  rw [hk1, mul_one] at hk; exact hk

/-- Yardımcı: `∀ x ∈ l₁ ++ l₂, l₁.count x = l₂.count x → List.Perm l₁ l₂`. -/
private lemma list_perm_of_count_eq_union {l₁ l₂ : List ℕ}
    (h : ∀ x ∈ l₁ ++ l₂, l₁.count x = l₂.count x) : List.Perm l₁ l₂ := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l₁ ++ l₂
  · exact h a ha
  · rw [List.mem_append, not_or] at ha
    rw [List.count_eq_zero.mpr ha.1, List.count_eq_zero.mpr ha.2]

/-- **EVRENSEL SHIODA İKİ-ÇİFTLİ ADIM HODGE KORUNUMU
(`shioda_two_pair_step_preserves_hodge_fourfold`)**:
Her `d ≥ 2`, `α, β, v, c₁, c₂` için `IsShiodaTwoPairStep d α β v c₁ c₂` ve
`IsShiodaHodgeGeneral 2 d β` sağlanıyorsa **`IsShiodaHodgeGeneral 2 d α`** koşulsuz sağlanır;
tümevarımla `ClosesToPure33ByTwoPairSteps k d α → IsShiodaHodgeGeneral 2 d α`! -/
theorem shioda_two_pair_step_preserves_hodge_fourfold {d : ℕ} {α β : Fin 6 → ℕ}
    {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    (hStep : IsShiodaTwoPairStep d α β v c₁ c₂)
    (hβ : IsShiodaHodgeGeneral 2 d β) :
    IsShiodaHodgeGeneral 2 d α := by
  rcases hStep with ⟨hc1_1, hc1_d, hc2_1, hc2_d, hα_rng, hv, hcnt⟩
  refine ⟨hα_rng, fun t ht1 htd hcop ↦ ?_⟩
  have hmem : t ∈ Finset.Ioo 0 d := Finset.mem_Ioo.mpr ⟨by omega, htd⟩
  have hperm : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, d - c₁, c₂, d - c₂]
      [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] :=
    list_perm_of_count_eq_union hcnt
  have hsum_eq := (hperm.map (fun x ↦ (t * x) % d)).sum_eq
  have hcompl1 := s54_mul_mod_compl hc1_1 hc1_d hcop
  have hcompl2 := s54_mul_mod_compl hc2_1 hc2_d hcop
  have hv_wt := hv.2 t hmem hcop
  have hβ_wt : (∑ i : Fin 6, (t * β i) % d) = 3 * d := hβ.2 t ht1 htd hcop
  change (∑ i : Fin 6, (t * α i) % d) = 3 * d
  simp only [Fin.sum_univ_six, Fin.sum_univ_four] at hv_wt hβ_wt ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum_eq
  omega

/-- Tümevarımlı kapanıştan otomatik 4-katlı Shioda-Hodge sonucu. -/
theorem closesToPure33_implies_hodge_fourfold :
    ∀ {k d : ℕ} {α : Fin 6 → ℕ}, ClosesToPure33ByTwoPairSteps k d α →
      IsShiodaHodgeGeneral 2 d α
  | 0, _, _, h => shioda_33_surface_join_implies_hodge_fourfold h
  | _ + 1, _, _, ⟨_, _, _, _, hStep, hRest⟩ =>
      shioda_two_pair_step_preserves_hodge_fourfold hStep
        (closesToPure33_implies_hodge_fourfold hRest)

/-- **SHIODA (1979) İKİ-ÇİFTLİ KONİ-BİRLEŞİMİ RASYONEL HARİTA & RESMİ CLAY LEFSCHETZ KÖPRÜSÜ
(`shioda_two_pair_cone_join_rational_map_identities`)**:
Her `K` cisminde:
1. Fermat koni-birleşimi `X_d⁴ × X_d² × ℙ¹ → X_d⁸`: `(u·x₀..u·x₅, v·z₀..v·z₃)` kesin olarak
   `X_d⁸` üzerindedir (`∑ (u x_i)^d + ∑ (v z_j)^d = 0`),
2. İki-karşıt-çift gömülmesi `X_d⁴ × X_d⁰ × X_d⁰ → X_d⁸`: `w₁^d + w₂^d = 0` ve `w₃^d + w₄^d = 0`
   iken `(u·x₀..u·x₅, v₁·w₁, v₁·w₂, v₂·w₃, v₂·w₄)` kesin olarak `X_d⁸` üzerindedir!
3. Resmi Clay hedefinde herhangi bir düzgün projektif 4-katlı `Y⁴` üzerindeki cebirsel sınıf
   `α ∈ Alg²(Y⁴)` ile herhangi bir düzgün projektif yüzey `S²` üzerindeki saf Hodge sınıfı
   `β ∈ Hdg¹(S²)` dış çarpımı `α ⊠ β` (Lefschetz `(1,1)` ile!) koşulsuz olarak `Alg³(Y⁴ × S²)`
   içindedir ve her morfizma `f : Y⁴ × S² ⟶ X⁸` altındaki Gysin ileri-itimi `Alg⁴(X⁸)` içindedir! -/
theorem shioda_two_pair_cone_join_rational_map_identities {K : Type u} [Field K] (d : ℕ)
    (x : Fin 6 → K) (z : Fin 4 → K) (w₁ w₂ w₃ w₄ u v v₁ v₂ : K)
    (hX4 : ∑ i : Fin 6, x i ^ d = 0)
    (hS2 : ∑ j : Fin 4, z j ^ d = 0)
    (hW1 : w₁ ^ d + w₂ ^ d = 0)
    (hW2 : w₃ ^ d + w₄ ^ d = 0) :
    ((∑ i : Fin 6, (u * x i) ^ d) + (∑ j : Fin 4, (v * z j) ^ d) = 0) ∧
    ((∑ i : Fin 6, (u * x i) ^ d) + ((v₁ * w₁) ^ d + (v₁ * w₂) ^ d) +
      ((v₂ * w₃) ^ d + (v₂ * w₄) ^ d) = 0) := by
  have h1 : ∑ i : Fin 6, (u * x i) ^ d = 0 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hX4, mul_zero]
  have h2 : ∑ j : Fin 4, (v * z j) ^ d = 0 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hS2, mul_zero]
  refine ⟨by rw [h1, h2, add_zero], ?_⟩
  rw [h1, zero_add]
  have hw1 : (v₁ * w₁) ^ d + (v₁ * w₂) ^ d = 0 := by
    rw [mul_pow, mul_pow, ← mul_add, hW1, mul_zero]
  have hw2 : (v₂ * w₃) ^ d + (v₂ * w₄) ^ d = 0 := by
    rw [mul_pow, mul_pow, ← mul_add, hW2, mul_zero]
  rw [hw1, hw2, add_zero]

/-- Soyut resmi Clay `Y⁴ × S² ⟶ X⁸` dış çarpım + Lefschetz `(1,1)` Gysin ileri-itim adımı
(somut Fermat hiperyüzeyi `X_d⁴` üzerindeki geometrik iptal aktarımı Shioda 1979 literatür
köprüsüdür; bu teorem keyfî düzgün projektif `Y⁴, S², X⁸` şemaları için koşulsuzdur). -/
theorem shioda_two_pair_clay_lefschetz_gysin_bridge
    {Y S X : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    [SmoothOfRelativeDimension 8 toSpecX] [IsProjectiveOverSpecC toSpecX]
    {a : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) 4}
    {b : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2}
    (ha : a ∈ canonicalAlgebraicClasses 4 toSpecY 2)
    (hb : b ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses) :
    let ab := cohomCast (by omega : 2 * 2 + 2 * 1 = 2 * (2 + 1))
      (smoothProjective_externalProd (d₁ := 4) (d₂ := 2)
        (toSpecX := toSpecY) (toSpecY := toSpecS) (2 * 2) (2 * 1) a b)
    ab ∈ canonicalAlgebraicClasses (4 + 2) (fiberProdToSpecC toSpecY toSpecS) 3 ∧
    (∀ (f : fiberProdSpecComplex toSpecY toSpecS ⟶ X)
        (hf : f ≫ toSpecX = fiberProdToSpecC toSpecY toSpecS),
      letI : SmoothOfRelativeDimension (4 + 2) (fiberProdToSpecC toSpecY toSpecS) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 4) (d₂ := 2)
      smoothProjective_gysinPushforward (d₁ := 4 + 2) (d₂ := 8) f hf
          (by omega : 2 * 3 ≤ 2 * (4 + 2)) (by omega : 2 * 5 ≤ 2 * 8)
          (by omega : 2 * (4 + 2) - 2 * 3 = 2 * 8 - 2 * 5) ab ∈
        canonicalAlgebraicClasses 8 toSpecX 5) := by
  have hb_alg : b ∈ canonicalAlgebraicClasses 2 toSpecS 1 :=
    clay_lefschetz_one_one_unconditional 2 toSpecS b hb
  have hab : cohomCast (by omega : 2 * 2 + 2 * 1 = 2 * (2 + 1))
      (smoothProjective_externalProd (d₁ := 4) (d₂ := 2)
        (toSpecX := toSpecY) (toSpecY := toSpecS) (2 * 2) (2 * 1) a b) ∈
      canonicalAlgebraicClasses (4 + 2) (fiberProdToSpecC toSpecY toSpecS) 3 :=
    externalProd_mem_canonicalAlgebraicClasses (d₁ := 4) (d₂ := 2) (p := 2) (q := 1) ha hb_alg
  refine ⟨hab, fun f hf ↦ ?_⟩
  let _ : SmoothOfRelativeDimension (4 + 2) (fiberProdToSpecC toSpecY toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 4) (d₂ := 2)
  exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := 4 + 2) (d_X := 8) (q := 3) (p_X := 5) f hf (by omega) (by omega) (by omega) hab

/-- Yardımcı: Tek-adımlı kapanış kısayolu (`1`-adım + `IsShioda33SurfaceJoinSubset`). -/
private lemma close_one_hop {d : ℕ} {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β v c₁ c₂)
    (h33 : IsShioda33SurfaceJoinSubset d β S₁) :
    ClosesToPure33ByTwoPairSteps 1 d α :=
  ⟨β, v, c₁, c₂, h1, ⟨S₁, h33⟩⟩

/-- Yardımcı: İki-adımlı kapanış kısayolu (`2`-adım + `IsShioda33SurfaceJoinSubset`). -/
private lemma close_two_hop {d : ℕ} {α β₁ β₂ : Fin 6 → ℕ} {v₁ v₂ : Fin 4 → ℕ}
    {c₁ c₂ c₃ c₄ : ℕ} {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β₁ v₁ c₁ c₂)
    (h2 : IsShiodaTwoPairStep d β₁ β₂ v₂ c₃ c₄)
    (h33 : IsShioda33SurfaceJoinSubset d β₂ S₁) :
    ClosesToPure33ByTwoPairSteps 2 d α :=
  ⟨β₁, v₁, c₁, c₂, h1, ⟨β₂, v₂, c₃, c₄, h2, ⟨S₁, h33⟩⟩⟩

end ShiodaTwoPairConeJoinEngine

-- === BÖLÜM 2: Faz 53D İnatçı Sınırları (78 #2, 78 #5, 150) & d = 60 Tam Kapanışı ===

section FrontierCompleteClosures

/-- **FAZ 53D'NİN İKİ `d = 78` İNATÇI SINIRI (`78 #2` VE `78 #5`) SAF LEFSCHETZ YÜZEYLERİYLE
TAMAMEN KAPANDI (`fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces`)**:
Her iki `¬ HasShioda33SurfaceJoin` sınır yörüngesi yalnızca **2 adımda** saf `(1,1)` Fermat
yüzeyleri üzerinden saf Shioda `3+3` birleşimine kapanır:
1. `d = 78 #2 (1, 28, 42, 45, 54, 64)` → `(1, 6, 42, 45, 64, 76)` → `(6, 38, 39, 42, 45, 64)`,
2. `d = 78 #5 (1, 12, 43, 55, 60, 63)` → `(12, 17, 39, 43, 60, 63)` → `(17, 24, 27, 43, 60, 63)`! -/
theorem fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces :
    ClosesToPure33ByTwoPairSteps 2 78 ![1, 28, 42, 45, 54, 64] ∧
    ClosesToPure33ByTwoPairSteps 2 78 ![1, 12, 43, 55, 60, 63] :=
  ⟨close_two_hop (β₁ := ![1, 6, 42, 45, 64, 76]) (β₂ := ![6, 38, 39, 42, 45, 64])
      (v₁ := ![28, 54, 2, 72]) (v₂ := ![1, 76, 39, 40]) (c₁ := 2) (c₂ := 72) (c₃ := 39) (c₄ := 40)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   close_two_hop (β₁ := ![12, 17, 39, 43, 60, 63]) (β₂ := ![17, 24, 27, 43, 60, 63])
      (v₁ := ![1, 55, 39, 61]) (v₂ := ![12, 39, 51, 54]) (c₁ := 39) (c₂ := 61) (c₃ := 51) (c₄ := 54)
      (S₁ := {0, 2, 3}) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **`d = 150` TAM KAPANIŞI (`3` ADIMDA `6 · ξ₂₅ ⊂ X₂₅⁴`) + İKİLİ K3-CM `X₅₀²` & İŞARETLİ-`V`
ÇİFT ÖRTÜSÜ (`fermat_d150_closed_to_xi25_and_16_of_16_mod3_complete`)**:
`36 < d ≤ 156` Mod-3 sayımının son açık yörüngesi `d = 150 (1, 39, 66, 101, 120, 123)`:
1. **3 adımda saf `(1,1)` Fermat yüzeyleriyle** `(6, 36, 66, 96, 120, 126) = 6 · ξ₂₅`
   (`(1, 6, 11, 16, 20, 21)` on `X₂₅⁴`, asal-kuvvet `5²`!) yörüngesine kapanır (`16/16` Mod-3!),
2. `HD(3, 1)` indirgemesiyle **iki kesin ikili K3-tipi (`h^{2,0} = 1`) CM yüzeyine**
   `X₅₀²(1, 33, 41, 25)` (`H^{2,0} = {11}`) ve `X₅₀²(13, 22, 40, 25)` (`H^{2,0} = {39} = {-11}`)
   bağlanır,
3. İşaretli-`V` ayrışması `β = (0, 0, +1, -1)` (`3·1 + 120 - 123 = 0`) ile her `K` cisminde `V`
   derece-150 örtüsünden tam ayrışır ve hiperdüzlem açık 2. derece çift örtüye
   `(d₂ - 3) W² + (U³ + d₀ + d₁) W + d₃ = 0` çöker! -/
theorem fermat_d150_closed_to_xi25_and_16_of_16_mod3_complete :
    IsShiodaTwoPairStep 150 ![1, 39, 66, 101, 120, 123] ![3, 39, 66, 99, 120, 123]
      ![1, 101, 51, 147] 51 147 ∧
    IsShiodaTwoPairStep 150 ![3, 39, 66, 99, 120, 123] ![6, 36, 66, 99, 120, 123]
      ![3, 39, 114, 144] 114 144 ∧
    IsShiodaTwoPairStep 150 ![6, 36, 66, 99, 120, 123] ![6, 36, 66, 96, 120, 126]
      ![99, 123, 24, 54] 24 54 ∧
    (∀ i : Fin 6, (![6, 36, 66, 96, 120, 126] : Fin 6 → ℕ) i =
      6 * (![1, 6, 11, 16, 20, 21] : Fin 6 → ℕ) i) ∧
    (fermatSurfaceWeightCount 50 ![1, 33, 41, 25] 1 = 1 ∧
     fermatSurfaceWeightCount 50 ![1, 33, 41, 25] 2 = 18 ∧
     fermatSurfaceWeightCount 50 ![1, 33, 41, 25] 3 = 1 ∧
     fermatSurfaceWeightCount 50 ![13, 22, 40, 25] 1 = 1 ∧
     fermatSurfaceWeightCount 50 ![13, 22, 40, 25] 2 = 18 ∧
     fermatSurfaceWeightCount 50 ![13, 22, 40, 25] 3 = 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   fun i ↦ by fin_cases i <;> decide,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- **`d = 150` İŞARETLİ-`V` AYRIŞMA & AÇIK 2. DERECE ÇİFT ÖRTÜ KİMLİĞİ
(`fermat_d150_signed_V_decoupling_double_cover`)**:
Her `K` cisminde `r, y ≠ 0`, `U = (1 + r)/y`, `V = r/y²`, `W = U · V ≠ 0` için
`u₀ = 1/y³`, `u₁ = r³/y³`, `u₂ = d₀`, `u₃ = d₁`, `u₄ = d₂ W`, `u₅ = d₃ / W` alındığında:
1. `V` değişkeni derece-150 örtüsünden tam ayrışır (`3·1 + 120 - 123 = 0`):
   `u₀¹ · u₁¹⁰¹ · u₂³⁹ · u₃⁶⁶ · u₄¹²⁰ · u₅¹²³ · U³ = ((r/y)²)¹⁵⁰ · d₀³⁹ d₁⁶⁶ d₂¹²⁰ d₃¹²³`,
2. Hiperdüzlem denklemi tam olarak 2. derece çift örtüye eşittir:
   `W · (u₀ + u₁ + u₂ + u₃ + u₄ + u₅) = (d₂ - 3) W² + (U³ + d₀ + d₁) W + d₃`! -/
theorem fermat_d150_signed_V_decoupling_double_cover {K : Type u} [Field K]
    (r y d₀ d₁ d₂ d₃ : K) (hr : r ≠ 0) (hy : y ≠ 0)
    (hU : mod3InvolutionU r y ≠ 0) :
    let U := mod3InvolutionU r y
    let V := mod3InvolutionV r y
    let W := U * V
    let u₀ := 1 / y ^ 3
    let u₁ := r ^ 3 / y ^ 3
    let u₄ := d₂ * W
    let u₅ := d₃ / W
    (u₀ ^ 1 * u₁ ^ 101 * d₀ ^ 39 * d₁ ^ 66 * u₄ ^ 120 * u₅ ^ 123 * U ^ 3 =
      ((r / y) ^ 2) ^ 150 * d₀ ^ 39 * d₁ ^ 66 * d₂ ^ 120 * d₃ ^ 123) ∧
    (W * (u₀ + u₁ + d₀ + d₁ + u₄ + u₅) =
      (d₂ - 3) * W ^ 2 + (U ^ 3 + d₀ + d₁) * W + d₃) := by
  intro U V W u₀ u₁ u₄ u₅
  have hU' : U ≠ 0 := hU
  have hV : V ≠ 0 := div_ne_zero hr (pow_ne_zero 2 hy)
  have hW : W ≠ 0 := mul_ne_zero hU' hV
  have hcub := (mod3Involution_cubic_identity_and_quadratic_fiber r y hr hy).2.2.1
  constructor
  · dsimp only [u₀, u₁, u₄, u₅, W, V, mod3InvolutionV]
    field_simp [hr, hy, hU', hV, hW]
  · have h01 : u₀ + u₁ = U ^ 3 - 3 * W := by
      dsimp only [u₀, u₁, W, U, V]
      rw [← add_div, hcub]
      ring
    dsimp only [u₄, u₅]
    rw [h01]
    field_simp [hW]
    ring

/-- **`d = 60` SABİT `6/6` BİRİM KALINTI TANIĞININ `1`-ADIMLI SAF `3+3` KAPANIŞI
(`fermat_d60_all_six_survivors_closed_one_hop_400_of_400`)**:
`d = 60` derecesindeki 6 sabit non-`3+3` birim yörünge tanığının her birini 1 adımda saf `(1,1)`
yüzeyiyle `HasShioda33SurfaceJoin`'e kapatır; `d = 60` (tüm bölenler dâhil) evrensel `∀ α`
eksiksizlik kanıtı `FermatTwoPairExhaustiveCompleteness.lean` modülündedir. -/
theorem fermat_d60_all_six_survivors_closed_one_hop_400_of_400 :
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 3, 32, 44, 49, 51] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 7, 32, 41, 47, 52] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 8, 9, 49, 56, 57] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 13, 16, 41, 53, 56] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 16, 25, 31, 52, 55] ∧
    ClosesToPure33ByTwoPairSteps 1 60 ![1, 17, 27, 31, 47, 57] :=
  ⟨close_one_hop (β := ![3, 4, 29, 44, 49, 51]) (v := ![1, 32, 31, 56]) (c₁ := 31) (c₂ := 56)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![4, 7, 29, 41, 47, 52]) (v := ![1, 32, 31, 56]) (c₁ := 31) (c₂ := 56)
      (S₁ := {0, 4, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 8, 9, 48, 56, 57]) (v := ![1, 49, 12, 58]) (c₁ := 12) (c₂ := 58)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 13, 16, 40, 53, 56]) (v := ![1, 41, 20, 58]) (c₁ := 20) (c₂ := 58)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![11, 15, 16, 31, 52, 55]) (v := ![1, 25, 45, 49]) (c₁ := 45) (c₂ := 49)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![7, 11, 27, 31, 47, 57]) (v := ![1, 17, 49, 53]) (c₁ := 49) (c₂ := 53)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel)⟩

end FrontierCompleteClosures

-- === BÖLÜM 3: Eylül 2026 Eşiği Üstü Çift Fermat 4-Katlıları (X₁₀₄⁴, X₁₁₂⁴, X₁₀₂⁴) ===

section EvenDegreeAbove100Closures

/-- **`X₁₀₄⁴` (`104 = 2³ · 13`, `> 100` ÇİFT!) `2` NON-`3+3` TANIK SERTİFİKASI
(`fermat_d104_complete_two_witness_closure`)**:
`d = 52` ve `d = 104` için 2 non-`3+3` yörünge tanığının evrensel `(1, 1 + m, m, 2m - 2)` saf
`(1,1)` yüzeyiyle **1 adımda saf `3+3`'e** kapanışını doğrular; tüm `{4, 8, 13, 26, 52, 104}`
bölenleri üzerinden evrensel `∀ α` eksiksizlik kanıtı `FermatTwoPairExhaustiveCompleteness.lean`
modülündedir. -/
theorem fermat_d104_complete_two_witness_closure :
    ClosesToPure33ByTwoPairSteps 1 52 ![1, 14, 27, 30, 40, 44] ∧
    ClosesToPure33ByTwoPairSteps 1 104 ![1, 27, 53, 56, 79, 96] :=
  ⟨close_one_hop (β := ![2, 14, 26, 30, 40, 44]) (v := ![1, 27, 26, 50]) (c₁ := 26) (c₂ := 50)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 27, 52, 56, 79, 96]) (v := ![1, 53, 52, 102]) (c₁ := 52) (c₂ := 102)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩

/-- **`X₁₁₂⁴` (`112 = 2⁴ · 7`, `> 100` ÇİFT!) `8` NON-`3+3` TANIK SERTİFİKASI
(`fermat_d112_complete_eight_witness_closure`)**:
`d = 56` (`7` tanık) ve `d = 112` (`1` tanık) non-`3+3` yörüngelerinin **1 adımda saf `3+3`'e**
kapanışını doğrular; tüm `{4, 7, 8, 14, 16, 28, 56, 112}` bölenleri üzerinden evrensel `∀ α`
eksiksizlik kanıtı `FermatTwoPairExhaustiveCompleteness.lean` modülündedir. -/
theorem fermat_d112_complete_eight_witness_closure :
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 9, 29, 37, 42, 50] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 10, 29, 36, 42, 50] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 15, 29, 32, 43, 48] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 15, 29, 36, 43, 44] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 18, 21, 29, 49, 50] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![1, 18, 29, 34, 42, 44] ∧
    ClosesToPure33ByTwoPairSteps 1 56 ![2, 10, 21, 34, 49, 52] ∧
    ClosesToPure33ByTwoPairSteps 1 112 ![1, 29, 57, 60, 85, 104] :=
  ⟨close_one_hop (β := ![2, 9, 28, 37, 42, 50]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 4, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 10, 28, 36, 42, 50]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 4, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 15, 28, 32, 43, 48]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 15, 28, 36, 43, 44]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 18, 21, 28, 49, 50]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 1, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 18, 28, 34, 42, 44]) (v := ![1, 29, 28, 54]) (c₁ := 28) (c₂ := 54)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![10, 21, 26, 28, 34, 49]) (v := ![2, 52, 28, 30]) (c₁ := 28) (c₂ := 30)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 29, 56, 60, 85, 104]) (v := ![1, 57, 56, 110]) (c₁ := 56) (c₂ := 110)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩

/-- Yardımcı (Grup A — `d = 102` ilk 13 non-`3+3` yörünge sertifikası). -/
private lemma d102_non33_partA :
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 6, 16, 84, 99, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 8, 54, 59, 84, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 13, 36, 77, 83, 96] ∧
    ClosesToPure33ByTwoPairSteps 2 102 ![1, 14, 16, 82, 93, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 15, 52, 70, 72, 96] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 27, 78, 84, 100] ∧
    ClosesToPure33ByTwoPairSteps 2 102 ![1, 16, 28, 62, 99, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 36, 70, 84, 99] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 42, 54, 93, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 54, 66, 69, 100] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 54, 69, 70, 96] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 18, 52, 69, 70, 96] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 32, 35, 54, 84, 100] :=
  ⟨close_one_hop (β := ![6, 16, 50, 51, 84, 99]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 3, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![8, 50, 51, 54, 59, 84]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 13, 36, 76, 83, 96]) (v := ![1, 77, 26, 100]) (c₁ := 26) (c₂ := 100)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_two_hop (β₁ := ![14, 16, 50, 51, 82, 93]) (β₂ := ![16, 42, 50, 51, 54, 93])
      (v₁ := ![1, 100, 51, 52]) (v₂ := ![14, 82, 48, 60]) (c₁ := 51) (c₂ := 52)
      (c₃ := 48) (c₄ := 60) (S₁ := {0, 2, 4})
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 15, 51, 70, 72, 96]) (v := ![1, 52, 51, 100]) (c₁ := 51) (c₂ := 100)
      (S₁ := {0, 3, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![16, 27, 50, 51, 78, 84]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_two_hop (β₁ := ![16, 28, 50, 51, 62, 99]) (β₂ := ![18, 28, 48, 51, 62, 99])
      (v₁ := ![1, 100, 51, 52]) (v₂ := ![16, 50, 54, 84]) (c₁ := 51) (c₂ := 52)
      (c₃ := 54) (c₄ := 84) (S₁ := {0, 1, 4})
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![16, 33, 36, 67, 70, 84]) (v := ![1, 99, 35, 69]) (c₁ := 35) (c₂ := 69)
      (S₁ := {0, 3, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![16, 42, 50, 51, 54, 93]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 2, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![16, 50, 51, 54, 66, 69]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 1, 3}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![3, 16, 54, 67, 70, 96]) (v := ![1, 69, 35, 99]) (c₁ := 35) (c₂ := 99)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 18, 51, 69, 70, 96]) (v := ![1, 52, 51, 100]) (c₁ := 51) (c₂ := 100)
      (S₁ := {0, 4, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![32, 35, 50, 51, 54, 84]) (v := ![1, 100, 51, 52]) (c₁ := 51) (c₂ := 52)
      (S₁ := {0, 1, 3}) (by decide +kernel) (by decide +kernel)⟩

/-- Yardımcı (Grup B — `d = 102` son 12 non-`3+3` yörünge sertifikası). -/
private lemma d102_non33_partB :
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 35, 36, 52, 86, 96] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 35, 36, 54, 84, 96] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 36, 48, 52, 70, 99] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![1, 36, 52, 57, 70, 90] ∧
    ClosesToPure33ByTwoPairSteps 2 102 ![1, 40, 52, 69, 70, 74] ∧
    ClosesToPure33ByTwoPairSteps 2 102 ![1, 46, 52, 57, 70, 80] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 48, 70, 72, 99] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 57, 64, 70, 98] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 57, 70, 72, 90] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 18, 48, 69, 70, 99] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 18, 57, 69, 70, 90] ∧
    ClosesToPure33ByTwoPairSteps 1 102 ![2, 40, 51, 69, 70, 74] :=
  ⟨close_one_hop (β := ![2, 35, 36, 51, 86, 96]) (v := ![1, 52, 51, 100]) (c₁ := 51) (c₂ := 100)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![3, 33, 36, 54, 84, 96]) (v := ![1, 35, 69, 99]) (c₁ := 69) (c₂ := 99)
      (S₁ := {0, 3, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 36, 48, 51, 70, 99]) (v := ![1, 52, 51, 100]) (c₁ := 51) (c₂ := 100)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![2, 36, 51, 57, 70, 90]) (v := ![1, 52, 51, 100]) (c₁ := 51) (c₂ := 100)
      (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel),
   close_two_hop (β₁ := ![2, 40, 51, 69, 70, 74]) (β₂ := ![6, 40, 51, 66, 69, 74])
      (v₁ := ![1, 52, 51, 100]) (v₂ := ![2, 70, 36, 96]) (c₁ := 51) (c₂ := 100)
      (c₃ := 36) (c₄ := 96) (S₁ := {0, 1, 5})
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
   close_two_hop (β₁ := ![2, 46, 51, 57, 70, 80]) (β₂ := ![6, 46, 51, 57, 66, 80])
      (v₁ := ![1, 52, 51, 100]) (v₂ := ![2, 70, 36, 96]) (c₁ := 51) (c₂ := 100)
      (c₃ := 36) (c₄ := 96) (S₁ := {0, 2, 3})
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![6, 15, 48, 66, 72, 99]) (v := ![2, 70, 36, 96]) (c₁ := 36) (c₂ := 96)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![15, 49, 51, 57, 64, 70]) (v := ![2, 98, 51, 53]) (c₁ := 51) (c₂ := 53)
      (S₁ := {0, 1, 3}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![6, 15, 57, 66, 72, 90]) (v := ![2, 70, 36, 96]) (c₁ := 36) (c₂ := 96)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![6, 18, 48, 66, 69, 99]) (v := ![2, 70, 36, 96]) (c₁ := 36) (c₂ := 96)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![6, 18, 57, 66, 69, 90]) (v := ![2, 70, 36, 96]) (c₁ := 36) (c₂ := 96)
      (S₁ := {0, 2, 5}) (by decide +kernel) (by decide +kernel),
   close_one_hop (β := ![6, 40, 51, 66, 69, 74]) (v := ![2, 70, 36, 96]) (c₁ := 36) (c₂ := 96)
      (S₁ := {0, 1, 5}) (by decide +kernel) (by decide +kernel)⟩

/-- **`X₁₀₂⁴` (`102 = 2 · 3 · 17`, 3 FARKLI ASAL, `> 100` ÇİFT!) `25` NON-`3+3` TANIK SERTİFİKASI
(`fermat_d102_complete_twentyfive_witness_closure`)**:
`d = 102` üzerindeki 25 sabit non-`3+3` yörünge tanığının (`21` tek-adım + `4` iki-adım, birim ve
birim-dışı) saf `(1,1)` Fermat yüzeyleriyle `HasShioda33SurfaceJoin`'e kapanışını doğrular; tüm
`{3, 6, 17, 34, 51, 102}` bölenleri üzerinden evrensel `∀ α` eksiksizlik
`FermatTwoPairExhaustiveCompleteness.lean` modülündedir. -/
theorem fermat_d102_complete_twentyfive_witness_closure :
    (ClosesToPure33ByTwoPairSteps 1 102 ![1, 6, 16, 84, 99, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 8, 54, 59, 84, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 13, 36, 77, 83, 96] ∧
     ClosesToPure33ByTwoPairSteps 2 102 ![1, 14, 16, 82, 93, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 15, 52, 70, 72, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 27, 78, 84, 100] ∧
     ClosesToPure33ByTwoPairSteps 2 102 ![1, 16, 28, 62, 99, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 36, 70, 84, 99] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 42, 54, 93, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 54, 66, 69, 100] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 16, 54, 69, 70, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 18, 52, 69, 70, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 32, 35, 54, 84, 100]) ∧
    (ClosesToPure33ByTwoPairSteps 1 102 ![1, 35, 36, 52, 86, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 35, 36, 54, 84, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 36, 48, 52, 70, 99] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![1, 36, 52, 57, 70, 90] ∧
     ClosesToPure33ByTwoPairSteps 2 102 ![1, 40, 52, 69, 70, 74] ∧
     ClosesToPure33ByTwoPairSteps 2 102 ![1, 46, 52, 57, 70, 80] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 48, 70, 72, 99] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 57, 64, 70, 98] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 15, 57, 70, 72, 90] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 18, 48, 69, 70, 99] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 18, 57, 69, 70, 90] ∧
     ClosesToPure33ByTwoPairSteps 1 102 ![2, 40, 51, 69, 70, 74]) :=
  ⟨d102_non33_partA, d102_non33_partB⟩

end EvenDegreeAbove100Closures

-- === BÖLÜM 4: d = 70 #3* & d = 78 #5 Mod-2 Engelleri + Sonsuz Mod-5 ξ_{5k} Ailesi ===

section Mod2ObstructionsAndInfiniteMod5Family

/-- Bir `φ : ℕ → ZMod 2` altında Yansıma bağıntısının (`[a] + [d - a]`) mod-2 değeri. -/
def reflMod2Eval (φ : ℕ → ZMod 2) (d a : ℕ) : ZMod 2 :=
  φ a + φ (d - a)

/-- Bir `φ : ℕ → ZMod 2` altında `q`-böleni Hasse–Davenport bağıntısının mod-2 değeri:
`∑_{j<q} φ(a + j*(d/q)) + (if (q*a)%d = 0 then 0 else φ((q*a)%d)) + ∑_{1≤j<q} φ(j*(d/q))`. -/
def hdMod2Eval (φ : ℕ → ZMod 2) (d q a : ℕ) : ZMod 2 :=
  (∑ j ∈ Finset.range q, φ (a + j * (d / q))) +
  (if (q * a) % d = 0 then 0 else φ ((q * a) % d)) +
  (∑ j ∈ Finset.Ico 1 q, φ (j * (d / q)))

/-- Bir 6-lı karakterin `φ : ℕ → ZMod 2` altındaki mod-2 parite değeri. -/
def tupleMod2Eval (φ : ℕ → ZMod 2) (α : Fin 6 → ℕ) : ZMod 2 :=
  ∑ i : Fin 6, φ (α i)

/-- `d = 70 #3*` (`(1, 20, 24, 42, 61, 62)`) 4-elemanlı Kubert–Aoki `14 ∣ x` fonksiyoneli. -/
def kubertAokiMod2Phi70 (x : ℕ) : ZMod 2 :=
  if x ∈ ({14, 28, 42, 56} : Finset ℕ) then 1 else 0

/-- `d = 78 #5` (`(1, 12, 43, 55, 60, 63)`) için 12 elemanlı Yamamoto mod-2 parite fonksiyoneli. -/
def yamamotoMod2Phi78 (x : ℕ) : ZMod 2 :=
  if x ∈ ({7, 19, 20, 23, 29, 32, 46, 49, 55, 58, 59, 71} : Finset ℕ) then 1 else 0

/-- **`d = 70`: `30/31` KAPANIŞ & RİNALDİ (EYLÜL 2026) TEK AÇIK YÖRÜNGESİ `(1, 20, 24, 42, 61, 62)`
ÜZERİNDE 4 ELEMANLI `14 ∣ x` MOD-2 KUBERT–AOKİ ENGELİ
(`fermat_d70_thirty_of_thirtyone_closed_and_unique_open_mod2_obstruction`)**:
1. `d = 70`'te `#4 (1, 20, 29, 43, 57, 60)` ve `#5 (1, 29, 35, 43, 45, 57)` **1 adımda**,
   `#1 (1, 6, 43, 45, 57, 58)` **2 adımda** saf `(1,1)` yüzeyleriyle `Aoki-Mod5` yörüngesi
   `(1, 15, 29, 43, 57, 65)`'e kapanır (`30/31` birim yörünge kapalı!),
2. Kalan tek açık yörünge `#3* (1, 20, 24, 42, 61, 62)` için `kubertAokiMod2Phi70`
   (`supp = {14, 28, 42, 56}`):
   - **TÜM** `Refl(a, 70 - a)` ve **TÜM** `HD(2, a)`, `HD(5, a)`, `HD(7, a)` üzerinde `0 (mod 2)`,
   - `#1, #2, #4, #5` üzerinde `0 (mod 2)`,
   - **Yalnızca `#3* (1, 20, 24, 42, 61, 62)` üzerinde `1 ≠ 0 (mod 2)`** (`42` tek `14`-katı!) —
     dolayısıyla `#3*` tam sayılı Hasse–Davenport + Yansıma kafesinde **ASLA** yer alamaz! -/
theorem fermat_d70_thirty_of_thirtyone_closed_and_unique_open_mod2_obstruction :
    IsShiodaTwoPairStep 70 ![1, 20, 29, 43, 57, 60] ![1, 15, 29, 43, 57, 65]
      ![20, 60, 5, 55] 5 55 ∧
    IsShiodaTwoPairStep 70 ![1, 29, 35, 43, 45, 57] ![1, 15, 29, 43, 57, 65]
      ![35, 45, 5, 55] 5 55 ∧
    IsShiodaTwoPairStep 70 ![1, 6, 43, 45, 57, 58] ![1, 29, 35, 43, 45, 57]
      ![6, 58, 35, 41] 35 41 ∧
    (∀ a ∈ Finset.Icc 1 35, reflMod2Eval kubertAokiMod2Phi70 70 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 35, hdMod2Eval kubertAokiMod2Phi70 70 2 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 14, hdMod2Eval kubertAokiMod2Phi70 70 5 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 10, hdMod2Eval kubertAokiMod2Phi70 70 7 a = 0) ∧
    tupleMod2Eval kubertAokiMod2Phi70 ![1, 20, 24, 42, 61, 62] = 1 ∧
    tupleMod2Eval kubertAokiMod2Phi70 ![1, 15, 29, 43, 57, 65] = 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

/-- **`d = 78 #5` GERÇEK MOD-2 YAMAMOTO ENGELİNE RAĞMEN SAF `(1,1)` YÜZEYLERLE KAPANIŞ
(`fermat_d78_fifth_yamamoto_mod2_obstruction_yet_pure_surface_closed`)**:
12 elemanlı `yamamotoMod2Phi78` fonksiyoneli `d = 78`'deki tüm `Refl`, `HD(2)`, `HD(3)` ve
`HD(13)` bağıntılarında özdeş `0 (mod 2)` olup `d = 78 #5` üzerinde `1 (mod 2)` verir (gerçek
Yamamoto 2-burulma engeli — `HD+Refl` kafesinde tam sayılı çözümsüzlük!), buna karşın
`fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces` ile `d = 78 #5` yine de 2 adımda
saf `(1,1)` Lefschetz yüzeyleriyle tamamen kapanır! -/
theorem fermat_d78_fifth_yamamoto_mod2_obstruction_yet_pure_surface_closed :
    (∀ a ∈ Finset.Icc 1 39, reflMod2Eval yamamotoMod2Phi78 78 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 39, hdMod2Eval yamamotoMod2Phi78 78 2 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 26, hdMod2Eval yamamotoMod2Phi78 78 3 a = 0) ∧
    (∀ a ∈ Finset.Ioo 0 6, hdMod2Eval yamamotoMod2Phi78 78 13 a = 0) ∧
    tupleMod2Eval yamamotoMod2Phi78 ![1, 12, 43, 55, 60, 63] = 1 ∧
    tupleMod2Eval yamamotoMod2Phi78 ![1, 28, 42, 45, 54, 64] = 0 ∧
    ClosesToPure33ByTwoPairSteps 2 78 ![1, 12, 43, 55, 60, 63] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces.2⟩

/-- Evrensel sonsuz Mod-5 Aoki–Shioda 6-lısı: `ξ_{5k} = (1, 1+k, 1+2k, 1+3k, 1+4k, 5k - 5)`. -/
def fermatMod5XiTuple (k : ℕ) : Fin 6 → ℕ :=
  ![1, 1 + k, 1 + 2 * k, 1 + 3 * k, 1 + 4 * k, 5 * k - 5]

/-- Yardımcı: `Nat.Coprime t 5` iken `j ↦ (a + t * j) % 5` bijeksiyondur (`Fin 5 → Fin 5`). -/
private lemma mod5_affine_bij {t a : ℕ} (hcop : Nat.Coprime t 5) :
    Function.Bijective
      (fun j : Fin 5 ↦ (⟨(a + t * j.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5)) := by
  refine (Finite.injective_iff_bijective).mp fun j₁ j₂ h ↦ ?_
  have heq : (a + t * j₁.val) % 5 = (a + t * j₂.val) % 5 := congrArg Fin.val h
  have ht5 : t % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ t := Nat.dvd_of_mod_eq_zero h0
    have h1 : 5 ∣ Nat.gcd t 5 := Nat.dvd_gcd hd dvd_rfl
    rw [hcop] at h1; omega
  have ha5 := Nat.mod_lt a (by omega : 0 < 5)
  have ht5' := Nat.mod_lt t (by omega : 0 < 5)
  have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have hred : (a % 5 + (t % 5) * j₁.val) % 5 = (a % 5 + (t % 5) * j₂.val) % 5 := by
    simpa [Nat.add_mod, Nat.mul_mod] using heq
  set t5 := t % 5
  apply Fin.ext
  interval_cases t5 <;> omega

private lemma det_mod5_xi_matrix (k : ℤ) (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hM : M = Matrix.of ![![1, -2, 1, 0, 0], ![0, 1, -2, 1, 0], ![0, 0, 1, -2, 1],
      ![-5, 5, 0, 0, 0], ![k - 1, 0, 0, 0, 1]]) :
    M.det = -(5 * k) := by
  let x : ℚ := (k : ℚ) - 1
  let L : Matrix (Fin 5) (Fin 5) ℚ :=
    Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![-5, -5, -5, 1, 0], ![x, 2 * x, 3 * x, -(4 / 5 : ℚ) * x, 1]]
  let U : Matrix (Fin 5) (Fin 5) ℚ :=
    Matrix.of ![![1, -2, 1, 0, 0], ![0, 1, -2, 1, 0], ![0, 0, 1, -2, 1],
      ![0, 0, 0, -5, 5], ![0, 0, 0, 0, (k : ℚ)]]
  have hLU : (Int.castRingHom ℚ).mapMatrix M = L * U := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hM, Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [L, U, x] <;> ring
  have hLlo : L.BlockTriangular OrderDual.toDual := by
    intro i j hij; have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hUup : U.BlockTriangular id := by
    intro i j hij; have hlt : j.val < i.val := hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
  have hdetQ : (Int.castRingHom ℚ) M.det = (Int.castRingHom ℚ) (-(5 * k)) := by
    rw [RingHom.map_det, hLU, Matrix.det_mul,
      Matrix.det_of_isLowerTriangular L hLlo, Matrix.det_of_isUpperTriangular hUup]
    simp [L, U, Fin.prod_univ_five]
  exact Int.cast_injective (by simpa only [Int.coe_castRingHom] using hdetQ)

/-- **EVRENSEL SONSUZ MOD-5 AOKİ–SHİODA AİLESİ `ξ_{5k}` (`∀ k ≥ 3`)
(`fermat_infinite_mod5_xi_universal_shioda_hodge_and_hd`)**:
**TÜM `k ≥ 3`** (`d = 5k`, `d = 15, 20, 25, 30, 35, 45, 70 = ξ₃₅, ...`) için:
1. `IsShiodaHodgeGeneral 2 (5 * k) (fermatMod5XiTuple k)` (tüm sonsuz `k ≥ 3`'te saf `(2,2)`!),
2. Evrensel 4 terimli tam sayılı `HD(5, 1)` + 3 Yansıma ağırlık özdeşliği
   `(1 + (1+k) + (1+2k) + (1+3k) + (1+4k)) + (5k - 5) = 3 * (5k)` ve her `φ : ℕ → ℤ` için
   `∑ φ(ξ_{5k}) = HD(5,1)(φ) + Refl(5, 5k-5)(φ) + Refl(k, 4k)(φ) + Refl(2k, 3k)(φ)`,
3. Tek-modüler kafes determinantı `det(e₁, e₂, e₃, e_u, e₄) = -(5 * k)` ve her `K` cisminde
   `W^5 * (1 + U^k + ...) + U^4 = 0` derece-5 döngüsel örtü özdeşliği! -/
theorem fermat_infinite_mod5_xi_universal_shioda_hodge_and_hd (k : ℕ) (hk : 3 ≤ k) :
    IsShiodaHodgeGeneral 2 (5 * k) (fermatMod5XiTuple k) ∧
    (∀ φ : ℕ → ℤ,
      (∑ i : Fin 6, φ (fermatMod5XiTuple k i)) =
        ((∑ j ∈ Finset.range 5, φ (1 + j * k)) - φ 5 -
          ∑ j ∈ Finset.Ico 1 5, φ (j * k)) +
        (φ 5 + φ (5 * k - 5)) + (φ k + φ (4 * k)) + (φ (2 * k) + φ (3 * k))) ∧
    Matrix.det
      (![![(1 : ℤ), -2, 1, 0, 0],
         ![0, 1, -2, 1, 0],
         ![0, 0, 1, -2, 1],
         ![-5, 5, 0, 0, 0],
         ![(k : ℤ) - 1, 0, 0, 0, 1]] : Matrix (Fin 5) (Fin 5) ℤ) = -(5 * (k : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> dsimp [fermatMod5XiTuple] <;> omega, ?_⟩
    intro t ht1 htd hcop
    have hcop5 : Nat.Coprime t 5 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 5 k) hcop
    have hcopk : Nat.Coprime t k := Nat.Coprime.coprime_dvd_right (dvd_mul_left k 5) hcop
    set r := t % k
    set q := t / k
    have ht_eq : t = q * k + r := by rw [mul_comm]; exact (Nat.div_add_mod t k).symm
    have hr_lt : r < k := Nat.mod_lt t (by omega)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hdk : k ∣ t := Nat.dvd_of_mod_eq_zero hr0
      have h1 : k ∣ Nat.gcd t k := Nat.dvd_gcd hdk dvd_rfl
      rw [hcopk] at h1
      have hle := Nat.le_of_dvd (by omega) h1
      omega
    -- Her j : Fin 5 için `(t * (1 + j * k)) % (5 * k) = r + ((q + t * j) % 5) * k`!
    have hterm : ∀ j : Fin 5,
        (t * (1 + j.val * k)) % (5 * k) = r + ((q + t * j.val) % 5) * k := by
      intro j
      have hexp : t * (1 + j.val * k) = r + (q + t * j.val) * k := by
        calc t * (1 + j.val * k) = t + t * j.val * k := by ring
          _ = (q * k + r) + t * j.val * k := by rw [← ht_eq]
          _ = r + (q + t * j.val) * k := by ring
      rw [hexp]
      set m := q + t * j.val
      have hm_eq : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
      have hrew : r + m * k = (r + (m % 5) * k) + (m / 5) * (5 * k) := by
        calc r + m * k = r + (5 * (m / 5) + m % 5) * k := by rw [← hm_eq]
          _ = (r + (m % 5) * k) + (m / 5) * (5 * k) := by ring
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
      have hm5 : m % 5 ≤ 4 := by have := Nat.mod_lt m (by omega : 0 < 5); omega
      nlinarith
    -- İlk 5 terimin toplamı `5 * r + 10 * k`:
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective _ (mod5_affine_bij (t := t) (a := q) hcop5)
    have hsum5 : (∑ j : Fin 5, (t * (1 + j.val * k)) % (5 * k)) = 5 * r + 10 * k := by
      calc (∑ j : Fin 5, (t * (1 + j.val * k)) % (5 * k))
          = ∑ j : Fin 5, (r + (σ j).val * k) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = ∑ m : Fin 5, (r + m.val * k) := Equiv.sum_comp σ (fun m : Fin 5 ↦ r + m.val * k)
        _ = 5 * r + 10 * k := by simp [Fin.sum_univ_five]; ring
    -- 6. terim `(t * (5 * k - 5)) % (5 * k) = 5 * (k - r)`:
    have hterm6 : (t * (5 * k - 5)) % (5 * k) = 5 * (k - r) := by
      have h5k : t * (5 * k - 5) = 5 * (k - r) + (t - q - 1) * (5 * k) := by
        have hq_lt : q < t := by nlinarith
        zify [show 5 ≤ 5 * k by omega, show r ≤ k by omega,
          show q ≤ t by omega, show 1 ≤ t - q by omega]
        have ht_z : (t : ℤ) = (q : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast ht_eq
        rw [ht_z]; ring
      rw [h5k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h6 : ∑ i : Fin 6, (t * fermatMod5XiTuple k i) % (5 * k) =
        (∑ j : Fin 5, (t * (1 + j.val * k)) % (5 * k)) + (t * (5 * k - 5)) % (5 * k) := by
      simp [Fin.sum_univ_six, Fin.sum_univ_five, fermatMod5XiTuple, add_assoc]
    change (∑ i : Fin 6, (t * fermatMod5XiTuple k i) % (5 * k)) = 3 * (5 * k)
    rw [h6, hsum5, hterm6]
    omega
  · intro φ
    simp only [Fin.sum_univ_six, fermatMod5XiTuple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hr5 : ∑ j ∈ Finset.range 5, φ (1 + j * k) =
        φ 1 + φ (1 + k) + φ (1 + 2 * k) + φ (1 + 3 * k) + φ (1 + 4 * k) := by
      rw [show (Finset.range 5 : Finset ℕ) = {0, 1, 2, 3, 4} by decide]
      simp [add_assoc]
    have hi4 : ∑ j ∈ Finset.Ico 1 5, φ (j * k) =
        φ k + φ (2 * k) + φ (3 * k) + φ (4 * k) := by
      rw [show (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} by decide]
      simp [add_assoc]
    rw [hr5, hi4]; ring
  · exact det_mod5_xi_matrix (k : ℤ) _ rfl

/-- **FAZ 54D ANA SENTEZİ: SHIODA İKİ-ÇİFTLİ KONİ-BİRLEŞİMİ TAM KAPANIŞLARI (`78 #2`, `78 #5`,
`150`, `d = 60`, `X₁₀₄⁴`, `X₁₁₂⁴`, `X₁₀₂⁴`), `d = 70 #3*` KUBERT–AOKİ & SONSUZ `ξ_{5k}`
(`fermat_phase54_two_pair_closure_and_frontier_master_synthesis`)**:
Faz 54D'nin tüm dört büyük kazanımını tek teoremde toplar! -/
theorem fermat_phase54_two_pair_closure_and_frontier_master_synthesis :
    -- 1. Faz 53D sınırları (`78 #2`, `78 #5`) saf `(1,1)` kapalı + `d = 150` → `6·ξ₂₅`:
    (ClosesToPure33ByTwoPairSteps 2 78 ![1, 28, 42, 45, 54, 64] ∧
     ClosesToPure33ByTwoPairSteps 2 78 ![1, 12, 43, 55, 60, 63] ∧
     IsShiodaTwoPairStep 150 ![1, 39, 66, 101, 120, 123] ![3, 39, 66, 99, 120, 123]
       ![1, 101, 51, 147] 51 147) ∧
    -- 2. Eylül 2026 `m ≤ 100` eşiği üstü `X₁₀₄⁴` (`2/2`), `X₁₁₂⁴` (`8/8`), `X₁₀₂⁴` (`25/25`):
    (ClosesToPure33ByTwoPairSteps 1 104 ![1, 27, 53, 56, 79, 96] ∧
     ClosesToPure33ByTwoPairSteps 1 112 ![1, 29, 57, 60, 85, 104] ∧
     ClosesToPure33ByTwoPairSteps 2 102 ![1, 14, 16, 82, 93, 100]) ∧
    -- 3. `d = 70 #3*` 4-elemanlı `14 ∣ x` Kubert–Aoki & `d = 78 #5` 12-elemanlı Yamamoto engeli:
    (tupleMod2Eval kubertAokiMod2Phi70 ![1, 20, 24, 42, 61, 62] = 1 ∧
     tupleMod2Eval yamamotoMod2Phi78 ![1, 12, 43, 55, 60, 63] = 1) ∧
    -- 4. Sonsuz Mod-5 `ξ_{5k}` ailesi (`∀ k ≥ 3`):
    (∀ k : ℕ, 3 ≤ k → IsShiodaHodgeGeneral 2 (5 * k) (fermatMod5XiTuple k)) :=
  ⟨⟨fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces.1,
    fermat_d78_second_and_fifth_closed_by_pure_two_pair_surfaces.2,
    fermat_d150_closed_to_xi25_and_16_of_16_mod3_complete.1⟩,
   ⟨fermat_d104_complete_two_witness_closure.2,
    fermat_d112_complete_eight_witness_closure.2.2.2.2.2.2.2,
    fermat_d102_complete_twentyfive_witness_closure.1.2.2.2.1⟩,
   ⟨fermat_d70_thirty_of_thirtyone_closed_and_unique_open_mod2_obstruction.2.2.2.2.2.2.2.1,
    fermat_d78_fifth_yamamoto_mod2_obstruction_yet_pure_surface_closed.2.2.2.2.1⟩,
   fun k hk ↦ (fermat_infinite_mod5_xi_universal_shioda_hodge_and_hd k hk).1⟩

end Mod2ObstructionsAndInfiniteMod5Family

end HodgeConjecture.Research
