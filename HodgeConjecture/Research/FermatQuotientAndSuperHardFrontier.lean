/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatAokiGapAndClosure
public import HodgeConjecture.Research.UniruledFourfoldClayHodge
public import HodgeConjecture.Research.CohomologicalDiagonalHodgeTheorem

/-!
# Faz 44A: Fermat 4-Katlıları (`d ≤ 84`) Ağırlıklı-Fano Kaçışı, Kübik-Koni İlişkisi ve
  Döngüsel Bölüm `H^{4,0}` Ultra-Sert Duvarı (`FermatQuotientAndSuperHardFrontier`)

Bu modül, **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 axiom`,
`0 opaque`), Fermat 4-katlıları `X_D^4 ⊂ ℙ^5` üzerinde `d ≤ 84` + tek bileşik `d ≤ 75`
aralığındaki `1.895` ilkel egzotik yörünge taramasının ortaya çıkardığı üç kesin yapısal katmanı
biçimselleştirir:

1. **Minimal Döngüsel Bölüm Hodge Profili ve Ağırlıklı-Fano İndeksi (`BÖLÜM 1`)**:
   - `weightedFanoIndexSum D α := ∑ i : Fin 6, Nat.gcd D (α i)` ve ağırlıklı Fano kaçış koşulu
     `HasWeightedFanoQuotient D α := D < weightedFanoIndexSum D α`.
   - `cyclicQuotientWeightCount D α w`: `Y_α = X_D^4 / ker(χ_α)` minimal döngüsel bölümünün
     ilkel `H^4(Y_α)` kohomolojisindeki ağırlık `w ∈ {1..5}` (`(5-w, w-1)` bidegree) boyutları;
     kesin Hodge simetrisi `cyclicQuotientWeightCount_symm` (`h^{4,0} = h^{0,4}`,
     `h^{3,1} = h^{1,3}`) ve `φ(D) ≤ h^{2,2}(Y_α)` (`cyclicQuotient_midWeight_ge_totient`).
   - Kübik-koni monom ilişkisi `HasCubicConeRelationMod D α` (`a_i + a_j + a_k ≡ 3·a_l mod D`).
2. **Aoki `d = 30` Ağırlıklı-Fano Kaçışı & `d = 42` Kübik-Koni Dikotomisi (`BÖLÜM 2`)**:
   - **`fermat_d30_aoki_weightedFano_escape`**: Aoki'nin ünlü `d = 30: (1, 7, 15, 20, 20, 27)`
     sınıfı, `d ≤ 84` içindeki `22` süper-sert yörünge arasında ağırlıklı-Fano kaçışına
     (`∑ gcd = 40 > 30`, ağırlıklı Fano indeksi `10`) sahip **tek** tanık olup, bölüm Hodge
     elması `(h^{4,0}, h^{3,1}, h^{2,2}, h^{1,3}, h^{0,4}) = (0, 1, 8, 1, 0)` verir.
   - **`fermat_d42_superHard_cubicCone_and_nonFano`**: Her iki `d = 42` süper-sert tanığı
     (`(1, 1, 15, 32, 38, 39)` ve `(2, 3, 16, 33, 36, 36)`) ağırlıklı-Fano değildir (`12 < 42`,
     `22 < 42`), `h^{4,0} = 0` taşır ve kübik-koni ilişkisine (`1+32+39 ≡ 3·38`,
     `2+16+33 ≡ 3·3 mod 42`) sahiptir.
3. **İlk Kanıtlanabilir `H^{4,0} ≠ 0` Ultra-Sert Duvar Tanıkları (`d = 60, 78`) ve Geometrik
   İkilik (`BÖLÜM 3`)**:
   - **`fermat_d60_ultraHard_topForm_wall_witness`**: `d = 60: (1, 1, 41, 42, 46, 49)` —
     süper-sert, ağırlıklı-Fano değil (`12 < 60`), kübik-koni yok, yarı-`3+3` yok ve `k = 3`
     katı `(3, 3, 3, 6, 18, 27)` (toplam `60`) ile **`h^{4,0}(Y_α) = 1 > 0`** verir!
   - **`fermat_d78_ultraHard_topForm_wall_witness`**: `d = 78: (1, 12, 43, 55, 60, 63)` —
     süper-sert, ağırlıklı-Fano değil (`18 < 78`), kübik-koni yok, yarı-`3+3` yok ve `k = 20`
     katı `(20, 6, 2, 8, 30, 12)` (toplam `78`) ile **`h^{4,0}(Y_α) = 1 > 0`** verir!
   - **`fourfold_quotient_topForm_wall_vs_uniruled_clay`**: Resmi Clay hedefinde
     `H^{4,0}(Y) ≠ ⊥` (köşegen ayrışımı imkânsız, Faz 27C) vs `B³ × ℙ¹` baskınlığı (koşulsuz
     tam 4-katlı Clay Hodge, Faz 43A) ikiliği.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles
open scoped BigOperators

universe u

-- === BÖLÜM 1: Döngüsel Bölüm Hodge Profili, Ağırlıklı-Fano İndeksi ve Kübik-Koni İlişkisi ===

section QuotientHodgeProfile

/-- Koordinat-kuvvet ağırlıklı Fano indeksi toplamı `∑_{i=0}^5 gcd(D, α_i)`.
`D < weightedFanoIndexSum D α` olduğunda `y_i = x_i^{gcd(D, α_i)}` bölümü ağırlıklı Fano
4-katlısı verir (`∑ w_i > D`). -/
def weightedFanoIndexSum (D : ℕ) (α : Fin 6 → ℕ) : ℕ :=
  ∑ i : Fin 6, Nat.gcd D (α i)

/-- Ağırlıklı Fano bölümü kaçış koşulu: `∑_{i=0}^5 gcd(D, α_i) > D`. -/
def HasWeightedFanoQuotient (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  D < weightedFanoIndexSum D α

/-- Kübik-koni monom ilişkisi: ayrık 4 koordinatta `a_i + a_j + a_k ≡ 3·a_l (mod D)`. -/
def HasCubicConeRelationMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ i j k l : Fin 6, i < j ∧ j < k ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
    (α i + α j + α k) % D = (3 * α l) % D

/-- Minimal döngüsel bölüm `Y_α = X_D^4 / ker(χ_α)` ilkel `H^4` kohomolojisinde ağırlık `w`
(`(5 - w, w - 1)` bidegree) taşıyan sıfırsız `k · α (mod D)` katlarının sayısı.
Özelde `w = 1` değeri `h^{4,0}(Y_α)`, `w = 2` değeri `h^{3,1}(Y_α)`, `w = 3` değeri
`h^{2,2}(Y_α)`'dır. -/
def cyclicQuotientWeightCount (D : ℕ) (α : Fin 6 → ℕ) (w : ℕ) : ℕ :=
  ((Finset.Ioo 0 D).filter fun k ↦
    (∀ i : Fin 6, (k * α i) % D ≠ 0) ∧
    (∑ i : Fin 6, (k * α i) % D) = w * D).card

/-- Minimal döngüsel bölüm `Y_α = X_D^4 / ker(χ_α)` üzerinde sıfırdan farklı holomorf 4-form
(`h^{4,0}(Y_α) > 0`) engeli. -/
def HasCyclicQuotientTopFormObstruction (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  0 < cyclicQuotientWeightCount D α 1

/-- Yardımcı modüler tersleme: `(k * a) % D ≠ 0` ve `k < D` ise
`((D - k) * a) % D = D - (k * a) % D`. -/
private lemma sub_mul_mod_eq_sub_mod {D k a : ℕ} (hk : k < D) (hrem : (k * a) % D ≠ 0) :
    ((D - k) * a) % D = D - (k * a) % D := by
  have hD0 : 0 < D := Nat.zero_lt_of_lt hk
  have hr_lt : (k * a) % D < D := Nat.mod_lt _ hD0
  have hr_pos : 0 < (k * a) % D := Nat.pos_of_ne_zero hrem
  have hsum : (D - k) * a + k * a = D * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have h1 : ((D - k) * a) % D + (k * a) % D = D := by
    have hlt1 : ((D - k) * a) % D < D := Nat.mod_lt _ hD0
    have hdiv : D ∣ ((D - k) * a) % D + (k * a) % D := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.mul_mod_right])
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq_le : q ≤ 1 := by
      by_contra h2
      have hge2 : 2 ≤ q := by omega
      have : 2 * D ≤ D * q := by nlinarith
      omega
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    exact hq
  omega

/-- **DÖNGÜSEL BÖLÜM HODGE SİMETRİSİ (`cyclicQuotientWeightCount_symm`)**:
Her `D ≥ 2`, her `α : Fin 6 → ℕ` ve her `w ≤ 6` için
`h^{5-w, w-1}(Y_α) = h^{w-1, 5-w}(Y_α)` (özelde `h^{4,0} = h^{0,4}` ve `h^{3,1} = h^{1,3}`). -/
theorem cyclicQuotientWeightCount_symm {D : ℕ} (α : Fin 6 → ℕ) {w : ℕ} (hw : w ≤ 6) :
    cyclicQuotientWeightCount D α w = cyclicQuotientWeightCount D α (6 - w) := by
  dsimp only [cyclicQuotientWeightCount]
  refine Finset.card_bij (fun k _ ↦ D - k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
    rcases hk with ⟨⟨hk0, hkD⟩, hnz, hsum⟩
    refine ⟨⟨by omega, by omega⟩, fun i ↦ ?_, ?_⟩
    · rw [sub_mul_mod_eq_sub_mod hkD (hnz i)]
      have hlt := Nat.mod_lt (k * α i) (by omega : 0 < D)
      omega
    · have hterm : ∀ i : Fin 6, ((D - k) * α i) % D = D - (k * α i) % D :=
        fun i ↦ sub_mul_mod_eq_sub_mod hkD (hnz i)
      simp_rw [hterm]
      have hle : ∀ i : Fin 6, (k * α i) % D ≤ D :=
        fun i ↦ Nat.le_of_lt (Nat.mod_lt _ (by omega : 0 < D))
      have hadd : (∑ i : Fin 6, (D - (k * α i) % D)) + (∑ i : Fin 6, (k * α i) % D) =
          ∑ _i : Fin 6, D := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      rw [hsum] at hadd
      have hsub_mul : (6 - w) * D + w * D = 6 * D := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hw]
      omega
  · intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    rcases hk with ⟨⟨hk0, hkD⟩, hnz, hsum⟩
    refine ⟨D - k, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, fun i ↦ ?_, ?_⟩
    · rw [sub_mul_mod_eq_sub_mod hkD (hnz i)]
      have hlt := Nat.mod_lt (k * α i) (by omega : 0 < D)
      omega
    · have hterm : ∀ i : Fin 6, ((D - k) * α i) % D = D - (k * α i) % D :=
        fun i ↦ sub_mul_mod_eq_sub_mod hkD (hnz i)
      simp_rw [hterm]
      have hle : ∀ i : Fin 6, (k * α i) % D ≤ D :=
        fun i ↦ Nat.le_of_lt (Nat.mod_lt _ (by omega : 0 < D))
      have hadd : (∑ i : Fin 6, (D - (k * α i) % D)) + (∑ i : Fin 6, (k * α i) % D) =
          ∑ _i : Fin 6, D := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      rw [hsum] at hadd
      have hsub_mul : (6 - w) * D + w * D = 6 * D := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hw]
      omega

/-- **ORTA HODGE ALT SINIRI (`cyclicQuotient_midWeight_ge_totient`)**:
Her Shioda 4-katlı Hodge karakteri `IsShiodaHodgeTuple D α` (`D ≥ 2`) için `D` ile aralarında
asal tüm `k` katları `(2, 2)` ağırlığında kaldığından `φ(D) ≤ h^{2,2}(Y_α)` sağlanır! -/
theorem cyclicQuotient_midWeight_ge_totient {D : ℕ} (hD : 2 ≤ D) {α : Fin 6 → ℕ}
    (hSh : IsShiodaHodgeTuple D α) :
    Nat.totient D ≤ cyclicQuotientWeightCount D α 3 := by
  dsimp only [cyclicQuotientWeightCount]
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  rcases hk with ⟨hkD, hcop⟩
  have hk0 : 0 < k := by
    by_contra h0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hcop
    simp only [Nat.coprime_zero_right] at hcop
    omega
  rw [Finset.mem_filter, Finset.mem_Ioo]
  have hcop' : Nat.Coprime k D := hcop.symm
  refine ⟨⟨hk0, hkD⟩, fun i h0 ↦ ?_, ?_⟩
  · have hdvd : D ∣ k * α i := Nat.dvd_of_mod_eq_zero h0
    have hdvd_a : D ∣ α i := hcop'.symm.dvd_of_dvd_mul_left hdvd
    have hlt := (hSh.1 i).2
    have hpos := (hSh.1 i).1
    have hge : D ≤ α i := Nat.le_of_dvd hpos hdvd_a
    omega
  · exact hSh.2 k hk0 hkD hcop'

/-- `HasCyclicQuotientTopFormObstruction D α` açık tanık karakterizasyonu. -/
theorem hasCyclicQuotientTopFormObstruction_iff_exists (D : ℕ) (α : Fin 6 → ℕ) :
    HasCyclicQuotientTopFormObstruction D α ↔
      ∃ k : ℕ, 0 < k ∧ k < D ∧ (∀ i : Fin 6, (k * α i) % D ≠ 0) ∧
        (∑ i : Fin 6, (k * α i) % D) = D := by
  dsimp only [HasCyclicQuotientTopFormObstruction, cyclicQuotientWeightCount]
  rw [Finset.card_pos]
  constructor
  · rintro ⟨k, hk⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    exact ⟨k, hk.1.1, hk.1.2, hk.2.1, by simpa using hk.2.2⟩
  · rintro ⟨k, hk0, hkD, hnz, hsum⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, hkD⟩, hnz, by simpa using hsum⟩⟩

end QuotientHodgeProfile

-- === BÖLÜM 2: Aoki `d = 30` Ağırlıklı-Fano Kaçışı & `d = 42` Kübik-Koni Dikotomisi ===

section AokiAndD42Dichotomy

/-- **AOKİ `d = 30` AĞIRLIKLI-FANO KAÇIŞ TEOREMİ (`fermat_d30_aoki_weightedFano_escape`)**:
Aoki'nin sporadik süper-sert sınıfı `d = 30: (1, 7, 15, 20, 20, 27)`:
1. Ağırlıklı Fano indeksi toplamı `∑ gcd(30, a_i) = 1 + 1 + 15 + 10 + 10 + 3 = 40 > 30`
   (`HasWeightedFanoQuotient 30`, ağırlıklı Fano indeksi `10`!),
2. Kübik-koni ilişkisi taşımaz (`¬ HasCubicConeRelationMod 30`),
3. Minimal döngüsel bölüm `Y_α = X_30^4 / ker(χ_α)` Hodge elması tam olarak
   `(h^{4,0}, h^{3,1}, h^{2,2}, h^{1,3}, h^{0,4}) = (0, 1, 8, 1, 0)` olup **`H^{4,0}` engeli
   sıfırdır** (`¬ HasCyclicQuotientTopFormObstruction 30`)! -/
theorem fermat_d30_aoki_weightedFano_escape :
    weightedFanoIndexSum 30 fermatD30AokiSuperHardTuple = 40 ∧
    HasWeightedFanoQuotient 30 fermatD30AokiSuperHardTuple ∧
    ¬ HasCubicConeRelationMod 30 fermatD30AokiSuperHardTuple ∧
    cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 1 = 0 ∧
    cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 2 = 1 ∧
    cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 3 = 8 ∧
    cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 4 = 1 ∧
    cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 5 = 0 ∧
    ¬ HasCyclicQuotientTopFormObstruction 30 fermatD30AokiSuperHardTuple := by
  have hwf : weightedFanoIndexSum 30 fermatD30AokiSuperHardTuple = 40 := by decide
  have hno_cub : ¬ HasCubicConeRelationMod 30 fermatD30AokiSuperHardTuple := by
    intro ⟨i, j, k, l, hij, hjk, hli, hlj, hlk, hEq⟩
    have hAll : ∀ a b c d : Fin 6, a < b → b < c → d ≠ a → d ≠ b → d ≠ c →
        (fermatD30AokiSuperHardTuple a + fermatD30AokiSuperHardTuple b +
          fermatD30AokiSuperHardTuple c) % 30 ≠
          (3 * fermatD30AokiSuperHardTuple d) % 30 := by decide
    exact hAll i j k l hij hjk hli hlj hlk hEq
  have h1 : cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 1 = 0 := by decide
  have h2 : cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 2 = 1 := by decide
  have h3 : cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 3 = 8 := by decide
  have h4 : cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 4 = 1 := by
    rw [← cyclicQuotientWeightCount_symm fermatD30AokiSuperHardTuple (w := 2) (by omega)]; exact h2
  have h5 : cyclicQuotientWeightCount 30 fermatD30AokiSuperHardTuple 5 = 0 := by
    rw [← cyclicQuotientWeightCount_symm fermatD30AokiSuperHardTuple (w := 1) (by omega)]; exact h1
  refine ⟨hwf, by dsimp [HasWeightedFanoQuotient]; omega, hno_cub, h1, h2, h3, h4, h5, ?_⟩
  dsimp [HasCyclicQuotientTopFormObstruction]; omega

/-- **`d = 42` İKİ SÜPER-SERT TANIĞIN AĞIRLIKLI-FANO BAŞARISIZLIĞI, KÜBİK-KONİ KAÇIŞI &
`h^{4,0} = 0` ELMA DİKOTOMİSİ (`fermat_d42_superHard_cubicCone_and_nonFano`)**:
1. `(1, 1, 15, 32, 38, 39)`: `∑ gcd = 12 < 42` (Non-Fano), kübik-koni `1 + 32 + 39 ≡ 3·38 (mod 42)`,
   bölüm Hodge elması `(0, 9, 20, 9, 0)` (`h^{4,0} = 0`).
2. `(2, 3, 16, 33, 36, 36)`: `∑ gcd = 22 < 42` (Non-Fano), kübik-koni `2 + 16 + 33 ≡ 3·3 (mod 42)`,
   bölüm Hodge elması `(0, 5, 26, 5, 0)` (`h^{4,0} = 0`). -/
theorem fermat_d42_superHard_cubicCone_and_nonFano :
    (weightedFanoIndexSum 42 fermatD42SuperHardBareTuple = 12 ∧
      ¬ HasWeightedFanoQuotient 42 fermatD42SuperHardBareTuple ∧
      HasCubicConeRelationMod 42 fermatD42SuperHardBareTuple ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 1 = 0 ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 2 = 9 ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 3 = 20) ∧
    (weightedFanoIndexSum 42 fermatD42SuperHardHalfJoinTuple = 22 ∧
      ¬ HasWeightedFanoQuotient 42 fermatD42SuperHardHalfJoinTuple ∧
      HasCubicConeRelationMod 42 fermatD42SuperHardHalfJoinTuple ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 1 = 0 ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 2 = 5 ∧
      cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 3 = 26) := by
  have hwf1 : weightedFanoIndexSum 42 fermatD42SuperHardBareTuple = 12 := by decide
  have hcub1 : HasCubicConeRelationMod 42 fermatD42SuperHardBareTuple :=
    ⟨0, 3, 5, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h1_1 : cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 1 = 0 := by decide
  have h1_2 : cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 2 = 9 := by decide
  have h1_3 : cyclicQuotientWeightCount 42 fermatD42SuperHardBareTuple 3 = 20 := by decide
  have hwf2 : weightedFanoIndexSum 42 fermatD42SuperHardHalfJoinTuple = 22 := by decide
  have hcub2 : HasCubicConeRelationMod 42 fermatD42SuperHardHalfJoinTuple :=
    ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h2_1 : cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 1 = 0 := by decide
  have h2_2 : cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 2 = 5 := by decide
  have h2_3 : cyclicQuotientWeightCount 42 fermatD42SuperHardHalfJoinTuple 3 = 26 := by decide
  refine ⟨⟨hwf1, by dsimp [HasWeightedFanoQuotient]; omega, hcub1, h1_1, h1_2, h1_3⟩,
    ⟨hwf2, by dsimp [HasWeightedFanoQuotient]; omega, hcub2, h2_1, h2_2, h2_3⟩⟩

end AokiAndD42Dichotomy

-- === BÖLÜM 3: İlk Kanıtlanabilir `H^{4,0} ≠ 0` Ultra-Sert Duvar Tanıkları (`d = 60, 78`) ===

section UltraHardTopFormWalls

/-- `d = 60` ilk ultra-sert `H^{4,0} ≠ 0` duvar tanığı: `(1, 1, 41, 42, 46, 49)`. -/
def fermatD60UltraHardTuple : Fin 6 → ℕ :=
  ![1, 1, 41, 42, 46, 49]

/-- `d = 78` ikinci ultra-sert `H^{4,0} ≠ 0` duvar tanığı: `(1, 12, 43, 55, 60, 63)`. -/
def fermatD78UltraHardTuple : Fin 6 → ℕ :=
  ![1, 12, 43, 55, 60, 63]

private lemma fermatD60UltraHard_isSuperHard :
    IsSuperHardFermatFourfoldGap 60 fermatD60UltraHardTuple := by
  have hSh : IsShiodaHodgeTuple 60 fermatD60UltraHardTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht60 hcop ↦ ?_⟩
    have hAll : ∀ q : Fin 60, 1 ≤ q.val → Nat.Coprime q.val 60 →
        (∑ i : Fin 6, (q.val * fermatD60UltraHardTuple i) % 60) = 180 := by decide
    exact hAll ⟨t, ht60⟩ ht1 hcop
  have hNoOpp : ¬ HasOppositePairMod 60 fermatD60UltraHardTuple := by
    intro ⟨i, j, hne, hEq⟩
    have hAll : ∀ a b : Fin 6, a ≠ b →
        (fermatD60UltraHardTuple a + fermatD60UltraHardTuple b) % 60 ≠ 0 := by decide
    exact hAll i j hne hEq
  have hNo33 : ¬ HasThreePlusThreeJoinMod 60 fermatD60UltraHardTuple := by
    intro ⟨i, j, k, hij, hjk, hEq⟩
    have hAll : ∀ a b c : Fin 6, a < b → b < c →
        (fermatD60UltraHardTuple a + fermatD60UltraHardTuple b +
          fermatD60UltraHardTuple c) % 60 ≠ 0 := by decide
    exact hAll i j k hij hjk hEq
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 60 fermatD60UltraHardTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD60UltraHardTuple i + fermatD60UltraHardTuple j) % 60 =
          (fermatD60UltraHardTuple k + fermatD60UltraHardTuple l) % 60) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD60UltraHardTuple i) % 60 =
          (fermatD60UltraHardTuple j + fermatD60UltraHardTuple k) % 60) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCoset : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 60 p fermatD60UltraHardTuple := by
    intro p hp ⟨hdiv, _, a, ha, hcov⟩
    have hle : p ≤ 60 := Nat.le_of_dvd (by omega) hdiv
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hAll : ∀ q : Fin 61, q.val.Prime → q.val ∣ 60 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 5 := by decide
      exact hAll ⟨p, by omega⟩ hp hdiv
    rcases hcases with rfl | rfl | rfl
    · have hno2 : ∀ a0 : Fin 60, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD60UltraHardTuple i % 60 = (a0.val + r.val * 30) % 60) := by decide
      exact hno2 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
    · have hno3 : ∀ a0 : Fin 60, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD60UltraHardTuple i % 60 = (a0.val + r.val * 20) % 60) := by decide
      exact hno3 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
    · have hno5 : ∀ a0 : Fin 60, ¬ (∀ r : Fin 5, ∃ i : Fin 6,
          fermatD60UltraHardTuple i % 60 = (a0.val + r.val * 12) % 60) := by decide
      exact hno5 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
  have hNoLift : ¬ HasDecompOrJoinLevelLiftMod 60 fermatD60UltraHardTuple := by
    rintro ⟨k, ⟨hk1, hk60, hdiv, _, hnz, hShL⟩, _⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨
        k = 12 ∨ k = 15 ∨ k = 20 ∨ k = 30 := by
      have hAll : ∀ q : Fin 60, 1 < q.val → q.val ∣ 60 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 ∨ q.val = 6 ∨ q.val = 10 ∨
            q.val = 12 ∨ q.val = 15 ∨ q.val = 20 ∨ q.val = 30 := by decide
      exact hAll ⟨k, hk60⟩ hk1 hdiv
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 5 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact hnz 3 (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact hnz 3 (by decide)
    · exact hnz 3 (by decide)
  exact ⟨⟨hSh, rfl, hNoOpp, hNo33⟩, hNoQuad, hNoCoset, hNoLift⟩

/-- **İLK KANITLANABİLİR `H^{4,0} ≠ 0` ULTRA-SERT DUVAR TANIĞI (`d = 60`)
(`fermat_d60_ultraHard_topForm_wall_witness`)**:
`d = 60: (1, 1, 41, 42, 46, 49)`:
1. `IsSuperHardFermatFourfoldGap 60` (tüm standart Aoki–Shioda yöntemlerinden kaçar),
2. Ağırlıklı-Fano değil (`∑ gcd = 12 < 60`), kübik-koni yok, yarı-`3+3` yok,
3. Minimal döngüsel bölüm `Y_α = X_{60}^4 / ker(χ_α)` Hodge elması `(1, 11, 30, 11, 1)` olup
   `k = 3` (`(3, 3, 3, 6, 18, 27)`, toplam `60`) ile **`h^{4,0}(Y_α) = 1 > 0`** verir! -/
theorem fermat_d60_ultraHard_topForm_wall_witness :
    IsSuperHardFermatFourfoldGap 60 fermatD60UltraHardTuple ∧
    weightedFanoIndexSum 60 fermatD60UltraHardTuple = 12 ∧
    ¬ HasWeightedFanoQuotient 60 fermatD60UltraHardTuple ∧
    ¬ HasCubicConeRelationMod 60 fermatD60UltraHardTuple ∧
    ¬ HasHalfThreePlusThreeMod 60 fermatD60UltraHardTuple ∧
    HasCyclicQuotientTopFormObstruction 60 fermatD60UltraHardTuple ∧
    cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 1 = 1 ∧
    cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 2 = 11 ∧
    cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 3 = 30 := by
  have hwf : weightedFanoIndexSum 60 fermatD60UltraHardTuple = 12 := by decide
  have hno_cub : ¬ HasCubicConeRelationMod 60 fermatD60UltraHardTuple := by
    intro ⟨i, j, k, l, hij, hjk, hli, hlj, hlk, hEq⟩
    have hAll : ∀ a b c d : Fin 6, a < b → b < c → d ≠ a → d ≠ b → d ≠ c →
        (fermatD60UltraHardTuple a + fermatD60UltraHardTuple b + fermatD60UltraHardTuple c) % 60 ≠
          (3 * fermatD60UltraHardTuple d) % 60 := by decide
    exact hAll i j k l hij hjk hli hlj hlk hEq
  have hno_h33 : ¬ HasHalfThreePlusThreeMod 60 fermatD60UltraHardTuple := by
    intro ⟨_, i, j, k, hij, hjk, hEq⟩
    have hAll : ∀ a b c : Fin 6, a < b → b < c →
        (fermatD60UltraHardTuple a + fermatD60UltraHardTuple b +
          fermatD60UltraHardTuple c) % 60 ≠ 30 := by decide
    exact hAll i j k hij hjk hEq
  have h1 : cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 1 = 1 := by decide
  have h2 : cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 2 = 11 := by decide
  have h3 : cyclicQuotientWeightCount 60 fermatD60UltraHardTuple 3 = 30 := by decide
  exact ⟨fermatD60UltraHard_isSuperHard, hwf, by dsimp [HasWeightedFanoQuotient]; omega,
    hno_cub, hno_h33, by dsimp [HasCyclicQuotientTopFormObstruction]; omega, h1, h2, h3⟩

private lemma fermatD78UltraHard_isSuperHard :
    IsSuperHardFermatFourfoldGap 78 fermatD78UltraHardTuple := by
  have hSh : IsShiodaHodgeTuple 78 fermatD78UltraHardTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht78 hcop ↦ ?_⟩
    have hAll : ∀ q : Fin 78, 1 ≤ q.val → Nat.Coprime q.val 78 →
        (∑ i : Fin 6, (q.val * fermatD78UltraHardTuple i) % 78) = 234 := by decide
    exact hAll ⟨t, ht78⟩ ht1 hcop
  have hNoOpp : ¬ HasOppositePairMod 78 fermatD78UltraHardTuple := by
    intro ⟨i, j, hne, hEq⟩
    have hAll : ∀ a b : Fin 6, a ≠ b →
        (fermatD78UltraHardTuple a + fermatD78UltraHardTuple b) % 78 ≠ 0 := by decide
    exact hAll i j hne hEq
  have hNo33 : ¬ HasThreePlusThreeJoinMod 78 fermatD78UltraHardTuple := by
    intro ⟨i, j, k, hij, hjk, hEq⟩
    have hAll : ∀ a b c : Fin 6, a < b → b < c →
        (fermatD78UltraHardTuple a + fermatD78UltraHardTuple b +
          fermatD78UltraHardTuple c) % 78 ≠ 0 := by decide
    exact hAll i j k hij hjk hEq
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 78 fermatD78UltraHardTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD78UltraHardTuple i + fermatD78UltraHardTuple j) % 78 =
          (fermatD78UltraHardTuple k + fermatD78UltraHardTuple l) % 78) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD78UltraHardTuple i) % 78 =
          (fermatD78UltraHardTuple j + fermatD78UltraHardTuple k) % 78) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCoset : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 78 p fermatD78UltraHardTuple := by
    intro p hp ⟨hdiv, _, a, ha, hcov⟩
    have hle : p ≤ 78 := Nat.le_of_dvd (by omega) hdiv
    have hcases : p = 2 ∨ p = 3 ∨ p = 13 := by
      have hAll : ∀ q : Fin 79, q.val.Prime → q.val ∣ 78 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 13 := by decide
      exact hAll ⟨p, by omega⟩ hp hdiv
    rcases hcases with rfl | rfl | rfl
    · have hno2 : ∀ a0 : Fin 78, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD78UltraHardTuple i % 78 = (a0.val + r.val * 39) % 78) := by decide
      exact hno2 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
    · have hno3 : ∀ a0 : Fin 78, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD78UltraHardTuple i % 78 = (a0.val + r.val * 26) % 78) := by decide
      exact hno3 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
    · have hno13 : ∀ a0 : Fin 78, ¬ (∀ r : Fin 13, ∃ i : Fin 6,
          fermatD78UltraHardTuple i % 78 = (a0.val + r.val * 6) % 78) := by decide
      exact hno13 ⟨a, ha⟩ fun r ↦ hcov r.val r.isLt
  have hNoLift : ¬ HasDecompOrJoinLevelLiftMod 78 fermatD78UltraHardTuple := by
    rintro ⟨k, ⟨hk1, hk78, hdiv, _, hnz, hShL⟩, _⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 13 ∨ k = 26 ∨ k = 39 := by
      have hAll : ∀ q : Fin 78, 1 < q.val → q.val ∣ 78 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 6 ∨ q.val = 13 ∨ q.val = 26 ∨ q.val = 39 := by decide
      exact hAll ⟨k, hk78⟩ hk1 hdiv
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 1 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hShL.2 3 (by decide) (by decide) (by decide)) (by decide)
    · exact hnz 1 (by decide)
    · exact hnz 1 (by decide)
    · exact hnz 1 (by decide)
  exact ⟨⟨hSh, rfl, hNoOpp, hNo33⟩, hNoQuad, hNoCoset, hNoLift⟩

/-- **İKİNCİ KANITLANABİLİR `H^{4,0} ≠ 0` ULTRA-SERT DUVAR TANIĞI (`d = 78`)
(`fermat_d78_ultraHard_topForm_wall_witness`)**:
`d = 78: (1, 12, 43, 55, 60, 63)` — süper-sert, ağırlıklı-Fano değil (`18 < 78`), kübik-koni yok,
yarı-`3+3` yok ve `k = 20` katı `(20, 6, 2, 8, 30, 12)` (toplam `78`) ile **`h^{4,0}(Y_α) = 1`**
(bölüm Hodge elması `(1, 11, 48, 11, 1)`)! -/
theorem fermat_d78_ultraHard_topForm_wall_witness :
    IsSuperHardFermatFourfoldGap 78 fermatD78UltraHardTuple ∧
    weightedFanoIndexSum 78 fermatD78UltraHardTuple = 18 ∧
    ¬ HasWeightedFanoQuotient 78 fermatD78UltraHardTuple ∧
    ¬ HasCubicConeRelationMod 78 fermatD78UltraHardTuple ∧
    ¬ HasHalfThreePlusThreeMod 78 fermatD78UltraHardTuple ∧
    HasCyclicQuotientTopFormObstruction 78 fermatD78UltraHardTuple ∧
    cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 1 = 1 ∧
    cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 2 = 11 ∧
    cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 3 = 48 := by
  have hwf : weightedFanoIndexSum 78 fermatD78UltraHardTuple = 18 := by decide
  have hno_cub : ¬ HasCubicConeRelationMod 78 fermatD78UltraHardTuple := by
    intro ⟨i, j, k, l, hij, hjk, hli, hlj, hlk, hEq⟩
    have hAll : ∀ a b c d : Fin 6, a < b → b < c → d ≠ a → d ≠ b → d ≠ c →
        (fermatD78UltraHardTuple a + fermatD78UltraHardTuple b + fermatD78UltraHardTuple c) % 78 ≠
          (3 * fermatD78UltraHardTuple d) % 78 := by decide
    exact hAll i j k l hij hjk hli hlj hlk hEq
  have hno_h33 : ¬ HasHalfThreePlusThreeMod 78 fermatD78UltraHardTuple := by
    intro ⟨_, i, j, k, hij, hjk, hEq⟩
    have hAll : ∀ a b c : Fin 6, a < b → b < c →
        (fermatD78UltraHardTuple a + fermatD78UltraHardTuple b +
          fermatD78UltraHardTuple c) % 78 ≠ 39 := by decide
    exact hAll i j k hij hjk hEq
  have h1 : cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 1 = 1 := by decide
  have h2 : cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 2 = 11 := by decide
  have h3 : cyclicQuotientWeightCount 78 fermatD78UltraHardTuple 3 = 48 := by decide
  exact ⟨fermatD78UltraHard_isSuperHard, hwf, by dsimp [HasWeightedFanoQuotient]; omega,
    hno_cub, hno_h33, by dsimp [HasCyclicQuotientTopFormObstruction]; omega, h1, h2, h3⟩

/-- **GEOMETRİK İKİLİK: `H^{4,0} ≠ ⊥` KÖŞEGEN DUVARI vs. TEK-YÖNLÜ TAM 4-KATLI CLAY HODGE
(`fourfold_quotient_topForm_wall_vs_uniruled_clay`)**:
Herhangi bir indirgenemez pürüzsüz projektif 4-katlı `Y⁴` için:
1. `H^{4,0}(Y) ≠ ⊥` ise `Y⁴` kohomolojik köşegen ayrışımına sahip OLAMAZ (Faz 27C);
2. Buna karşılık `Y⁴` herhangi bir `B³ × ℙ¹` çarpımınca baskınlanıyorsa (`h_*(1) = deg • 1`,
   `deg ≠ 0`), `Y⁴` resmi sıfır-serbest-alanlı tam `SatisfiesClayHodgeConjecture 4` sağlar
   (Faz 43A)! -/
theorem fourfold_quotient_topForm_wall_vs_uniruled_clay {Y : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 4 toSpecY]
    [IsProjectiveOverSpecC toSpecY] [IrreducibleSpace Y] :
    ((smoothProjective_canonicalPureHodgeStructure (d := 4) (toSpecC := toSpecY) 4).hodgePiece 4 ≠
        ⊥ →
      ¬ HasCohomologicalDiagonalDecomposition (d := 4) toSpecY) ∧
    (∀ (B : Scheme.{u}) (toSpecB : B ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension 3 toSpecB] [IsProjectiveOverSpecC toSpecB]
        (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} 1) ⟶ Y)
        (hh : h ≫ toSpecY = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
        (deg : ℚ), deg ≠ 0 →
        smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) h hh
            (Nat.zero_le _) (Nat.zero_le _) rfl
            (rationalSingularCupUnit
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))))) =
          deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)) →
        SatisfiesClayHodgeConjecture 4 toSpecY) := by
  refine ⟨fun hne ↦ not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 4)
    toSpecY hne, ?_⟩
  intro B toSpecB _ _ h hh deg hdeg hdom
  exact fourfold_clayHodge_of_dominated_by_prod_projLine h hh deg hdeg hdom

end UltraHardTopFormWalls

end HodgeConjecture.Research
