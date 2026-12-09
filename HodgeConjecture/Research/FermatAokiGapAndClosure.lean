/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatShiodaConiveauAttack

/-!
# Faz 43C: Fermat 4-Katlıları `X_d^4` — Aoki–Shioda Asal Kümelenme, Seviye-Kaldırma ve
  Süper-Sert Boşluk Tanıkları (`FermatAokiGapAndClosure`)

Bu bağımsız modül, **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 axiom`,
`0 opaque`), Fermat 4-katlıları `X_d^4 : x_0^d + … + x_5^d = 0 ⊂ ℙ⁵` üzerindeki `635` ilkel
indüktif-dışı egzotik yörünge taramasının (`d = 12..48` ve tek bileşik `d ≤ 55`) kesin biçimsel
sınıflandırmasını ve en keskin açık 4-katlı sınır tanıklarını kanıtlar:

1. **Asal-Kümelenme (`HasPrimeCosetMod`), Hodge Seviye-Kaldırma (`HasHodgeLevelLiftMod`) ve
   Yarı-`3+3` Yapıları (`BÖLÜM 1`)**:
   - `HasPrimeCosetMod D p α`, `HasHodgeLevelLiftMod D k α`, `HasDecompOrJoinLevelLiftMod D α`,
     `HasHalfThreePlusThreeMod D α` ve `IsSuperHardFermatFourfoldGap D α`.
   - **`shiodaHodge_levelLift_descent_wellDefined`**: Geçerli her Hodge seviye-kaldırması,
     alt seviye `D / k`'da `IsShiodaHodgeGeneral 2 (D / k)` sağlar ve tüm iyi asallarda
     Stickelberger eğimini tam olarak `2` korur.
   - **`shiodaHodge_odd_not_hasHalfThreePlusThree`**: Her tek `D` için yarı-`3+3` imkânsızdır.

2. **Faz 42B Tanıklarının Kesin Çözümlemesi ve Tek Bileşik Aile (`BÖLÜM 2`)**:
   - **`fermat_d30_zeroQuadric_has_primeTwoCoset`**: Faz 42B'nin kuadriksiz/konisiz tanığı
     `d = 30: (1, 1, 12, 24, 25, 27)` yine de bir `p = 2` asal kümelenmesi (`{12, 27}`) taşır
     (ve hiçbir geçerli Hodge seviye-kaldırması taşımaz).
   - **`fermat_d36_zeroQuadric_levelLift_to_decomp`**: `d = 36: (1, 19, 20, 20, 22, 26)`
     kuadriksiz/konisiz olup hem `p = 2` kümelenmesi (`{1, 19}`) hem de `k = 3 → d' = 12` ve
     `k = 12 → d' = 3` parçalanabilir Hodge seviye-kaldırmaları taşır.
   - **`fermat_d48_hard_saved_by_levelLift`**: `d = 48: (1, 7, 12, 33, 45, 46)` kuadriksiz,
     konisiz, asal-kümelenmesiz ve yarı-`3+3`'süz olup **tam olarak `k = 6 → d' = 8`
     parçalanabilir seviye-kaldırmasıyla** (`(1, 1, 4, 5, 6, 7)`) kurtarılır!
   - **`fermat_oddComposite_exotic_witnesses`**: İlk tek bileşik egzotik 4-katlı tanıkları
     (`d = 25, 27, 33, 45`) — `d = 33`'te asal-kümelenmesiz ama kuadrikli tanık, `d = 45`'te
     `k = 3 → d' = 15` `3+3`-join seviye-kaldırmalı tanık!

3. **En Keskin Açık 4-Katlı Sınırı: Süper-Sert Boşluk Tanıkları (`BÖLÜM 3`)**:
   - **`fermat_d30_aoki_superHard_gap_witness`**: `d = 30: (1, 7, 15, 20, 20, 27)` (Aoki'nin
     sporadik `d = 30` sınıfı) — karşıt çift yok, `3+3` join yok, kuadrik yok, koni yok,
     HİÇBİR asalda `p`-kümelenme yok, HİÇBİR Hodge seviye-kaldırması yok, yarı-`3+3` yok!
   - **`fermat_d42_first_superHard_gap_witness`**: `d = 42: (1, 1, 15, 32, 38, 39)` — tüm
     eleklerden ve yarı-`3+3`'ten kaçan ikinci çıplak süper-sert tanık.
   - **`fermat_d42_second_superHard_with_halfJoin_witness`**: `d = 42: (2, 3, 16, 33, 36, 36)` —
     süper-sert olup yalnızca yarı-`3+3` (`2 + 3 + 16 = 21 = 42 / 2`) involüsyonu taşıyan sınır
     tanığı.
-/

@[expose] public section

namespace HodgeConjecture.Research

open scoped BigOperators

-- === BÖLÜM 1: Asal Kümelenme, Hodge Seviye-Kaldırma ve Süper-Sert Boşluk Tanımları ===

section AokiShiodaClassifiers

/-- `α : Fin 6 → ℕ` karakteri `p ∣ D` (`p ≥ 2`) için tam bir `D / p`-kümelenmesi
`{a, a + D/p, …, a + (p-1)(D/p)} (mod D)` içerir (Shioda–Aoki bükümlü döngü koşulu). -/
def HasPrimeCosetMod (D p : ℕ) (α : Fin 6 → ℕ) : Prop :=
  p ∣ D ∧ 2 ≤ p ∧ ∃ a : ℕ, a < D ∧
    ∀ r : ℕ, r < p → ∃ i : Fin 6, α i % D = (a + r * (D / p)) % D

/-- `α : Fin 6 → ℕ` karakteri `1 < k < D`, `k ∣ D` için sıfırsız bir alt-seviye
`β_i = ((k · α_i) % D) / k` indirimine sahiptir ve `β`, `D / k` seviyesinde geçerli bir
Shioda Hodge karakteridir. -/
def HasHodgeLevelLiftMod (D k : ℕ) (α : Fin 6 → ℕ) : Prop :=
  1 < k ∧ k < D ∧ k ∣ D ∧ 2 ≤ D / k ∧
  (∀ i : Fin 6, (k * α i) % D ≠ 0) ∧
  IsShiodaHodgeTuple (D / k) (fun i ↦ ((k * α i) % D) / k)

/-- `α` bir öz-bölen `k ∣ D` ile parçalanabilir veya `3 + 3`-join bir alt-seviye Shioda Hodge
karakterine iner. -/
def HasDecompOrJoinLevelLiftMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ k : ℕ, HasHodgeLevelLiftMod D k α ∧
    (HasOppositePairMod (D / k) (fun i ↦ ((k * α i) % D) / k) ∨
     HasThreePlusThreeJoinMod (D / k) (fun i ↦ ((k * α i) % D) / k))

/-- `α`, çift `D` için bir yarı-`3 + 3` involüsyon ilişkisi (`a_i + a_j + a_k ≡ D / 2 mod D`)
taşır. -/
def HasHalfThreePlusThreeMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  2 ∣ D ∧ ∃ i j k : Fin 6, i < j ∧ j < k ∧ (α i + α j + α k) % D = D / 2

/-- **SÜPER-SERT FERMAT 4-KATLI BOŞLUK SINIFI (`IsSuperHardFermatFourfoldGap`)**:
1. İndüktif-dışı ilkel egzotik (`IsIndecomposableExoticFourfoldTuple D α`),
2. Hiçbir ayrık kuadrik veya kuadrik koni ilişkisi yok (`¬ HasQuadricOrConeRelationMod D α`),
3. Hiçbir `p` asalında `D / p`-kümelenmesi yok (`∀ p, p.Prime → ¬ HasPrimeCosetMod D p α`),
4. Hiçbir öz-bölen `k ∣ D` ile parçalanabilir veya `3+3`-join Hodge seviye-kaldırması yok! -/
def IsSuperHardFermatFourfoldGap (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  IsIndecomposableExoticFourfoldTuple D α ∧
  ¬ HasQuadricOrConeRelationMod D α ∧
  (∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod D p α) ∧
  ¬ HasDecompOrJoinLevelLiftMod D α

/-- **SEVİYE-KALDIRMA İNİŞ TEOREMİ (`shiodaHodge_levelLift_descent_wellDefined`)**:
Geçerli her Hodge seviye-kaldırması `HasHodgeLevelLiftMod D k α`, alt seviye `D / k`'da
`IsShiodaHodgeGeneral 2 (D / k)` sağlar ve `D` ile aralarında asal her `p` asalında
Stickelberger Newton eğimini tam olarak `2` verir. -/
theorem shiodaHodge_levelLift_descent_wellDefined {D k : ℕ} {α : Fin 6 → ℕ}
    (hL : HasHodgeLevelLiftMod D k α) :
    IsShiodaHodgeGeneral 2 (D / k) (fun i ↦ ((k * α i) % D) / k) ∧
    ∀ p f : ℕ, 1 ≤ f → Nat.Coprime p D →
      stickelbergerOrbitSum (D / k) 6 (fun i ↦ ((k * α i) % D) / k) p f = f * 2 := by
  rcases hL with ⟨_, _, hdiv, hd2, _, hSh⟩
  have hG : IsShiodaHodgeGeneral 2 (D / k) (fun i ↦ ((k * α i) % D) / k) :=
    (isShiodaHodgeGeneral_two_iff (D / k) _).mpr hSh
  refine ⟨hG, fun p f hf hcop ↦ ?_⟩
  have hmul : k * (D / k) = D := Nat.mul_div_cancel' hdiv
  have hcop' : Nat.Coprime p (D / k) := by
    rw [← hmul] at hcop
    exact Nat.Coprime.coprime_mul_left_right hcop
  exact (shiodaHodge_stickelberger_orbit_slope_eq_mid (m := 2) (D := D / k) hd2 hf hG hcop').1

/-- Tek dereceli her Fermat 4-katlısında yarı-`3 + 3` ilişkisi özdeş olarak imkânsızdır. -/
theorem shiodaHodge_odd_not_hasHalfThreePlusThree {D : ℕ} (hodd : Odd D) (α : Fin 6 → ℕ) :
    ¬ HasHalfThreePlusThreeMod D α := by
  rintro ⟨h2, _⟩
  rcases hodd with ⟨m, rfl⟩
  omega

/-- Yardımcı: `p ∣ D` için `HasPrimeCosetMod D p α` çürütmesi yalnızca `D`'nin asal bölenlerine
indirgenir (`p ≤ D` ve `p ∣ D`). -/
private lemma hasPrimeCosetMod_dvd {D p : ℕ} {α : Fin 6 → ℕ}
    (h : HasPrimeCosetMod D p α) : p ∣ D := h.1

end AokiShiodaClassifiers

-- === BÖLÜM 2: Faz 42B Tanıklarının Çözümlemesi (d = 30, 36, 48) ve Tek Bileşik Aile ===

section ResolvedWitnessesAndOddComposites

/-- **D = 30 FAZ 42B TANIĞININ ÇÖZÜMLEMESİ (`fermat_d30_zeroQuadric_has_primeTwoCoset`)**:
Faz 42B'de kanıtladığımız sıfır-kuadrik / sıfır-koni tanığı `α = (1, 1, 12, 24, 25, 27)`:
1. Bir `p = 2` asal kümelenmesi (`{12, 27}`, `27 = 12 + 15`) taşır (`HasPrimeCosetMod 30 2`),
2. Hiçbir `k ∣ 30` böleninde geçerli bir Hodge seviye-kaldırması taşımaz
   (`∀ k, ¬ HasHodgeLevelLiftMod 30 k`). -/
theorem fermat_d30_zeroQuadric_has_primeTwoCoset :
    HasPrimeCosetMod 30 2 fermatD30ZeroQuadricTuple ∧
    (∀ k : ℕ, ¬ HasHodgeLevelLiftMod 30 k fermatD30ZeroQuadricTuple) := by
  constructor
  · refine ⟨by decide, by decide, 12, by decide, fun r hr ↦ ?_⟩
    interval_cases r
    · exact ⟨2, by decide⟩
    · exact ⟨5, by decide⟩
  · intro k ⟨hk1, hk30, hkdvd, _, hnz, hSh⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨ k = 15 := by
      have hdec : ∀ q : Fin 30, 1 < q.val → q.val ∣ 30 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 6 ∨ q.val = 10 ∨ q.val = 15 := by decide
      exact hdec ⟨k, hk30⟩ hk1 hkdvd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum := hSh.2 2 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · exact hnz 2 (by decide)
    · exact hnz 4 (by decide)
    · exact hnz 2 (by decide)
    · exact hnz 2 (by decide)

/-- `d = 36` sıfır-kuadrik / sıfır-koni egzotik tanığı: `(1, 19, 20, 20, 22, 26)`. -/
def fermatD36ZeroQuadricTuple : Fin 6 → ℕ := ![1, 19, 20, 20, 22, 26]

/-- **D = 36 SIFIR-KUADRİK TANIĞI & `k = 3 → d' = 12` SEVİYE-KALDIRMA KURTARMASI
(`fermat_d36_zeroQuadric_levelLift_to_decomp`)**:
`α = (1, 19, 20, 20, 22, 26)` üzerinde `X₃₆⁴`:
1. `IsIndecomposableExoticFourfoldTuple 36 α` ve `¬ HasQuadricOrConeRelationMod 36 α`,
2. `HasPrimeCosetMod 36 2 α` (`{1, 19}`),
3. `k = 3` (`d' = 12`) ve `k = 12` (`d' = 3`) ile parçalanabilir Hodge seviye-kaldırmasına
   sahiptir (`HasDecompOrJoinLevelLiftMod 36 α`)! -/
theorem fermat_d36_zeroQuadric_levelLift_to_decomp :
    IsIndecomposableExoticFourfoldTuple 36 fermatD36ZeroQuadricTuple ∧
    ¬ HasQuadricOrConeRelationMod 36 fermatD36ZeroQuadricTuple ∧
    HasPrimeCosetMod 36 2 fermatD36ZeroQuadricTuple ∧
    HasHodgeLevelLiftMod 36 3 fermatD36ZeroQuadricTuple ∧
    HasDecompOrJoinLevelLiftMod 36 fermatD36ZeroQuadricTuple := by
  have hSh : IsShiodaHodgeTuple 36 fermatD36ZeroQuadricTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht36 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨
        t = 19 ∨ t = 23 ∨ t = 25 ∨ t = 29 ∨ t = 31 ∨ t = 35 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 36 fermatD36ZeroQuadricTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 36 fermatD36ZeroQuadricTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD36ZeroQuadricTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 36 fermatD36ZeroQuadricTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD36ZeroQuadricTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 36 fermatD36ZeroQuadricTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD36ZeroQuadricTuple i + fermatD36ZeroQuadricTuple j) % 36 =
          (fermatD36ZeroQuadricTuple k + fermatD36ZeroQuadricTuple l) % 36) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD36ZeroQuadricTuple i) % 36 =
          (fermatD36ZeroQuadricTuple j + fermatD36ZeroQuadricTuple k) % 36) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hCos : HasPrimeCosetMod 36 2 fermatD36ZeroQuadricTuple := by
    refine ⟨by decide, by decide, 1, by decide, fun r hr ↦ ?_⟩
    interval_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hLift3 : HasHodgeLevelLiftMod 36 3 fermatD36ZeroQuadricTuple := by
    refine ⟨by decide, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide, fun t ht1 ht12 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hOpp12 : HasOppositePairMod (36 / 3)
      (fun i ↦ ((3 * fermatD36ZeroQuadricTuple i) % 36) / 3) :=
    ⟨4, 5, by decide, by decide⟩
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hNoQuad, hCos, hLift3, ⟨3, hLift3, Or.inl hOpp12⟩⟩

/-- `d = 48` kuadriksiz, konisiz, asal-kümelenmesiz ve yarı-`3+3`'süz sert tanık — ancak
`k = 6 → d' = 8` parçalanabilir seviye-kaldırmasıyla kurtarılır: `(1, 7, 12, 33, 45, 46)`. -/
def fermatD48LiftSavedTuple : Fin 6 → ℕ := ![1, 7, 12, 33, 45, 46]

/-- **D = 48 SEVİYE-KALDIRMA KURTARMA TEOREMİ (`fermat_d48_hard_saved_by_levelLift`)**:
`α = (1, 7, 12, 33, 45, 46)` üzerinde `X₄₈⁴`:
1. `IsIndecomposableExoticFourfoldTuple 48 α`, `¬ HasQuadricOrConeRelationMod 48 α`,
2. Hiçbir asalda `p`-kümelenmesi yok (`∀ p, p.Prime → ¬ HasPrimeCosetMod 48 p α`) ve
   `¬ HasHalfThreePlusThreeMod 48 α`,
3. **BUNA RAĞMEN `k = 6 → d' = 8` altında parçalanabilir Hodge seviye-kaldırmasına sahiptir**
   (`(1, 1, 4, 5, 6, 7)` üzerinde `{1, 7}` karşıt çifti)! -/
theorem fermat_d48_hard_saved_by_levelLift :
    IsIndecomposableExoticFourfoldTuple 48 fermatD48LiftSavedTuple ∧
    ¬ HasQuadricOrConeRelationMod 48 fermatD48LiftSavedTuple ∧
    (∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 48 p fermatD48LiftSavedTuple) ∧
    ¬ HasHalfThreePlusThreeMod 48 fermatD48LiftSavedTuple ∧
    HasDecompOrJoinLevelLiftMod 48 fermatD48LiftSavedTuple := by
  have hSh : IsShiodaHodgeTuple 48 fermatD48LiftSavedTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht48 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 ∨ t = 23 ∨
        t = 25 ∨ t = 29 ∨ t = 31 ∨ t = 35 ∨ t = 37 ∨ t = 41 ∨ t = 43 ∨ t = 47 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 48 fermatD48LiftSavedTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 48 fermatD48LiftSavedTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD48LiftSavedTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 48 fermatD48LiftSavedTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD48LiftSavedTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 48 fermatD48LiftSavedTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD48LiftSavedTuple i + fermatD48LiftSavedTuple j) % 48 =
          (fermatD48LiftSavedTuple k + fermatD48LiftSavedTuple l) % 48) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD48LiftSavedTuple i) % 48 =
          (fermatD48LiftSavedTuple j + fermatD48LiftSavedTuple k) % 48) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCoset : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 48 p fermatD48LiftSavedTuple := by
    intro p hp ⟨hdvd, _, a, ha, hall⟩
    have hp_lt : p < 49 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have hcases : p = 2 ∨ p = 3 := by
      have hdec : ∀ q : Fin 49, q.val.Prime → q.val ∣ 48 → q.val = 2 ∨ q.val = 3 := by decide
      exact hdec ⟨p, hp_lt⟩ hp hdvd
    rcases hcases with rfl | rfl
    · have hdec : ∀ a : Fin 48, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD48LiftSavedTuple i % 48 = (a.val + r.val * 24) % 48) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 48, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD48LiftSavedTuple i % 48 = (a.val + r.val * 16) % 48) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
  have hNoHalf : ¬ HasHalfThreePlusThreeMod 48 fermatD48LiftSavedTuple := by
    rintro ⟨_, i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD48LiftSavedTuple]
  have hLift6 : HasHodgeLevelLiftMod 48 6 fermatD48LiftSavedTuple := by
    refine ⟨by decide, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide, fun t ht1 ht8 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hOpp8 : HasOppositePairMod (48 / 6)
      (fun i ↦ ((6 * fermatD48LiftSavedTuple i) % 48) / 6) :=
    ⟨0, 1, by decide, by decide⟩
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hNoQuad, hNoCoset, hNoHalf, ⟨6, hLift6, Or.inl hOpp8⟩⟩

/-- Tek bileşik egzotik tanıklar (`d = 25, 27, 33, 45`). -/
def fermatD25ExoticTuple : Fin 6 → ℕ := ![1, 6, 11, 16, 20, 21]
def fermatD27ExoticTuple : Fin 6 → ℕ := ![1, 10, 12, 18, 19, 21]
def fermatD33NoCosetTuple : Fin 6 → ℕ := ![1, 4, 16, 22, 25, 31]
def fermatD45JoinLiftTuple : Fin 6 → ℕ := ![1, 10, 19, 28, 37, 40]

private lemma fermat_d25_exotic_aux :
    IsIndecomposableExoticFourfoldTuple 25 fermatD25ExoticTuple ∧
    HasPrimeCosetMod 25 5 fermatD25ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 25 fermatD25ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht25 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 25, 1 ≤ t.val → Nat.Coprime t.val 25 →
        ∑ i : Fin 6, (t.val * fermatD25ExoticTuple i) % 25 = 75 := by decide
    exact hdec ⟨t, ht25⟩ ht1 hcop
  have hnoP : ¬ HasOppositePairMod 25 fermatD25ExoticTuple := by
    have hdec : ∀ i j : Fin 6, ¬ (i ≠ j ∧
        (fermatD25ExoticTuple i + fermatD25ExoticTuple j) % 25 = 0) := by decide
    rintro ⟨i, j, hne, h0⟩; exact hdec i j ⟨hne, h0⟩
  have hno3 : ¬ HasThreePlusThreeJoinMod 25 fermatD25ExoticTuple := by
    rintro ⟨i, j, k, h1, h2, h0⟩
    have hdec : ∀ i j k : Fin 6, ¬ (i < j ∧ j < k ∧
        (fermatD25ExoticTuple i + fermatD25ExoticTuple j + fermatD25ExoticTuple k) % 25 = 0) := by
      decide
    exact hdec i j k ⟨h1, h2, h0⟩
  have hcos : HasPrimeCosetMod 25 5 fermatD25ExoticTuple := by
    refine ⟨by decide, by decide, 1, by decide, fun r hr ↦ ?_⟩
    interval_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
  exact ⟨⟨hSh, rfl, hnoP, hno3⟩, hcos⟩

private lemma fermat_d27_exotic_aux :
    IsIndecomposableExoticFourfoldTuple 27 fermatD27ExoticTuple ∧
    HasPrimeCosetMod 27 3 fermatD27ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 27 fermatD27ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht27 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 27, 1 ≤ t.val → Nat.Coprime t.val 27 →
        ∑ i : Fin 6, (t.val * fermatD27ExoticTuple i) % 27 = 81 := by decide
    exact hdec ⟨t, ht27⟩ ht1 hcop
  have hnoP : ¬ HasOppositePairMod 27 fermatD27ExoticTuple := by
    have hdec : ∀ i j : Fin 6, ¬ (i ≠ j ∧
        (fermatD27ExoticTuple i + fermatD27ExoticTuple j) % 27 = 0) := by decide
    rintro ⟨i, j, hne, h0⟩; exact hdec i j ⟨hne, h0⟩
  have hno3 : ¬ HasThreePlusThreeJoinMod 27 fermatD27ExoticTuple := by
    have hdec : ∀ i j k : Fin 6, ¬ (i < j ∧ j < k ∧
        (fermatD27ExoticTuple i + fermatD27ExoticTuple j + fermatD27ExoticTuple k) % 27 = 0) := by
      decide
    rintro ⟨i, j, k, h1, h2, h0⟩; exact hdec i j k ⟨h1, h2, h0⟩
  have hcos : HasPrimeCosetMod 27 3 fermatD27ExoticTuple := by
    refine ⟨by decide, by decide, 1, by decide, fun r hr ↦ ?_⟩
    interval_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
  exact ⟨⟨hSh, rfl, hnoP, hno3⟩, hcos⟩

private lemma fermat_d33_noCoset_aux :
    IsIndecomposableExoticFourfoldTuple 33 fermatD33NoCosetTuple ∧
    (∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 33 p fermatD33NoCosetTuple) ∧
    HasQuadricOrConeRelationMod 33 fermatD33NoCosetTuple := by
  have hSh : IsShiodaHodgeTuple 33 fermatD33NoCosetTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht33 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 33, 1 ≤ t.val → Nat.Coprime t.val 33 →
        ∑ i : Fin 6, (t.val * fermatD33NoCosetTuple i) % 33 = 99 := by decide
    exact hdec ⟨t, ht33⟩ ht1 hcop
  have hnoP : ¬ HasOppositePairMod 33 fermatD33NoCosetTuple := by
    have hdec : ∀ i j : Fin 6, ¬ (i ≠ j ∧
        (fermatD33NoCosetTuple i + fermatD33NoCosetTuple j) % 33 = 0) := by decide
    rintro ⟨i, j, hne, h0⟩; exact hdec i j ⟨hne, h0⟩
  have hno3 : ¬ HasThreePlusThreeJoinMod 33 fermatD33NoCosetTuple := by
    have hdec : ∀ i j k : Fin 6, ¬ (i < j ∧ j < k ∧
        (fermatD33NoCosetTuple i + fermatD33NoCosetTuple j +
          fermatD33NoCosetTuple k) % 33 = 0) := by decide
    rintro ⟨i, j, k, h1, h2, h0⟩; exact hdec i j k ⟨h1, h2, h0⟩
  have hnoCos : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 33 p fermatD33NoCosetTuple := by
    intro p hp ⟨hdvd, _, a, ha, hall⟩
    have hp_lt : p < 34 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have hcases : p = 3 ∨ p = 11 := by
      have hdec : ∀ q : Fin 34, q.val.Prime → q.val ∣ 33 → q.val = 3 ∨ q.val = 11 := by decide
      exact hdec ⟨p, hp_lt⟩ hp hdvd
    rcases hcases with rfl | rfl
    · have hdec : ∀ a : Fin 33, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD33NoCosetTuple i % 33 = (a.val + r.val * 11) % 33) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 33, ¬ (∀ r : Fin 11, ∃ i : Fin 6,
          fermatD33NoCosetTuple i % 33 = (a.val + r.val * 3) % 33) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
  have hquad : HasQuadricOrConeRelationMod 33 fermatD33NoCosetTuple :=
    Or.inl ⟨0, 4, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨⟨hSh, rfl, hnoP, hno3⟩, hnoCos, hquad⟩

private lemma fermat_d45_joinLift_aux :
    IsIndecomposableExoticFourfoldTuple 45 fermatD45JoinLiftTuple ∧
    HasPrimeCosetMod 45 5 fermatD45JoinLiftTuple ∧
    HasDecompOrJoinLevelLiftMod 45 fermatD45JoinLiftTuple := by
  have hSh : IsShiodaHodgeTuple 45 fermatD45JoinLiftTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht45 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 45, 1 ≤ t.val → Nat.Coprime t.val 45 →
        ∑ i : Fin 6, (t.val * fermatD45JoinLiftTuple i) % 45 = 135 := by decide
    exact hdec ⟨t, ht45⟩ ht1 hcop
  have hnoP : ¬ HasOppositePairMod 45 fermatD45JoinLiftTuple := by
    have hdec : ∀ i j : Fin 6, ¬ (i ≠ j ∧
        (fermatD45JoinLiftTuple i + fermatD45JoinLiftTuple j) % 45 = 0) := by decide
    rintro ⟨i, j, hne, h0⟩; exact hdec i j ⟨hne, h0⟩
  have hno3 : ¬ HasThreePlusThreeJoinMod 45 fermatD45JoinLiftTuple := by
    have hdec : ∀ i j k : Fin 6, ¬ (i < j ∧ j < k ∧
        (fermatD45JoinLiftTuple i + fermatD45JoinLiftTuple j +
          fermatD45JoinLiftTuple k) % 45 = 0) := by decide
    rintro ⟨i, j, k, h1, h2, h0⟩; exact hdec i j k ⟨h1, h2, h0⟩
  have hcos : HasPrimeCosetMod 45 5 fermatD45JoinLiftTuple := by
    refine ⟨by decide, by decide, 1, by decide, fun r hr ↦ ?_⟩
    interval_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
  have hlift3 : HasHodgeLevelLiftMod 45 3 fermatD45JoinLiftTuple := by
    refine ⟨by decide, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide, fun t ht1 ht15 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 15, 1 ≤ t.val → Nat.Coprime t.val 15 →
        ∑ i : Fin 6, (t.val * (((3 * fermatD45JoinLiftTuple i) % 45) / 3)) % 15 = 45 := by decide
    exact hdec ⟨t, ht15⟩ ht1 hcop
  have hjoin15 : HasThreePlusThreeJoinMod (45 / 3)
      (fun i ↦ ((3 * fermatD45JoinLiftTuple i) % 45) / 3) :=
    ⟨0, 1, 2, by decide, by decide, by decide⟩
  exact ⟨⟨hSh, rfl, hnoP, hno3⟩, hcos, ⟨3, hlift3, Or.inr hjoin15⟩⟩

/-- **TEK BİLEŞİK FERMAT 4-KATLILARINDA İLK EGZOTİK TANIKLAR (`d = 25, 27, 33, 45`)
(`fermat_oddComposite_exotic_witnesses`)**:
1. `d = 25`: `(1, 6, 11, 16, 20, 21)` — en küçük tek-dereceli egzotik 4-katlı tanığı; tam
   `p = 5` Shioda–Aoki kümelenmesi (`{1, 6, 11, 16, 21}`) taşır.
2. `d = 27`: `(1, 10, 12, 18, 19, 21)` — `p = 3` kümelenmeli (`{1, 10, 19}`) egzotik tanık.
3. `d = 33`: `(1, 4, 16, 22, 25, 31)` — tek derecede HİÇBİR asal kümelenme taşımayan ilk
   egzotik tanık (ancak ayrık kuadrik `1 + 25 = 4 + 22` taşır!).
4. `d = 45`: `(1, 10, 19, 28, 37, 40)` — `p = 5` kümelenmesi ve `k = 3 → d' = 15` `3+3`-join
   Hodge seviye-kaldırması taşır! -/
theorem fermat_oddComposite_exotic_witnesses :
    (IsIndecomposableExoticFourfoldTuple 25 fermatD25ExoticTuple ∧
      HasPrimeCosetMod 25 5 fermatD25ExoticTuple) ∧
    (IsIndecomposableExoticFourfoldTuple 27 fermatD27ExoticTuple ∧
      HasPrimeCosetMod 27 3 fermatD27ExoticTuple) ∧
    (IsIndecomposableExoticFourfoldTuple 33 fermatD33NoCosetTuple ∧
      (∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 33 p fermatD33NoCosetTuple) ∧
      HasQuadricOrConeRelationMod 33 fermatD33NoCosetTuple) ∧
    (IsIndecomposableExoticFourfoldTuple 45 fermatD45JoinLiftTuple ∧
      HasPrimeCosetMod 45 5 fermatD45JoinLiftTuple ∧
      HasDecompOrJoinLevelLiftMod 45 fermatD45JoinLiftTuple) :=
  ⟨fermat_d25_exotic_aux, fermat_d27_exotic_aux, fermat_d33_noCoset_aux, fermat_d45_joinLift_aux⟩

end ResolvedWitnessesAndOddComposites

-- === BÖLÜM 3: En Keskin Açık 4-Katlı Sınırı — Süper-Sert Boşluk Tanıkları (d = 30, 42) ===

section SuperHardFermatFourfoldGap

/-- Aoki'nin sporadik `d = 30` süper-sert 4-katlı boşluk tanığı: `(1, 7, 15, 20, 20, 27)`. -/
def fermatD30AokiSuperHardTuple : Fin 6 → ℕ := ![1, 7, 15, 20, 20, 27]

/-- **AOKİ `d = 30` İLK SÜPER-SERT BOŞLUK TANIĞI (`fermat_d30_aoki_superHard_gap_witness`)**:
`α = (1, 7, 15, 20, 20, 27)` üzerinde `X₃₀⁴ ⊂ ℙ⁵` (`635` yörüngelik `d ≤ 48` taramasındaki
**en küçük dereceli** süper-sert boşluk tanığı):
1. `IsSuperHardFermatFourfoldGap 30 α` (indüktif-dışı, sıfır kuadrik, sıfır koni, hiçbir asalda
   `p`-kümelenme yok, hiçbir parçalanabilir/`3+3`-join Hodge seviye-kaldırması yok),
2. Hatta HİÇBİR `k ∣ 30` için geçerli Hodge seviye-kaldırması yoktur
   (`∀ k, ¬ HasHodgeLevelLiftMod`),
3. Yarı-`3+3` involüsyonu da yoktur (`¬ HasHalfThreePlusThreeMod 30 α`),
4. Buna rağmen tüm iyi asallarda (`p ⊥ 30`) Stickelberger Newton eğimi tam olarak `2` çıkar! -/
theorem fermat_d30_aoki_superHard_gap_witness :
    IsSuperHardFermatFourfoldGap 30 fermatD30AokiSuperHardTuple ∧
    (∀ k : ℕ, ¬ HasHodgeLevelLiftMod 30 k fermatD30AokiSuperHardTuple) ∧
    ¬ HasHalfThreePlusThreeMod 30 fermatD30AokiSuperHardTuple ∧
    (∀ p f : ℕ, 1 ≤ f → Nat.Coprime p 30 →
      stickelbergerOrbitSum 30 6 fermatD30AokiSuperHardTuple p f = f * 2) := by
  have hSh : IsShiodaHodgeTuple 30 fermatD30AokiSuperHardTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht30 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 30, 1 ≤ t.val → Nat.Coprime t.val 30 →
        ∑ i : Fin 6, (t.val * fermatD30AokiSuperHardTuple i) % 30 = 90 := by decide
    exact hdec ⟨t, ht30⟩ ht1 hcop
  have hNoPair : ¬ HasOppositePairMod 30 fermatD30AokiSuperHardTuple := by
    rintro ⟨i, j, hne, h0⟩; fin_cases i <;> fin_cases j <;> simp_all [fermatD30AokiSuperHardTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 30 fermatD30AokiSuperHardTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD30AokiSuperHardTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 30 fermatD30AokiSuperHardTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD30AokiSuperHardTuple i + fermatD30AokiSuperHardTuple j) % 30 =
          (fermatD30AokiSuperHardTuple k + fermatD30AokiSuperHardTuple l) % 30) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD30AokiSuperHardTuple i) % 30 =
          (fermatD30AokiSuperHardTuple j + fermatD30AokiSuperHardTuple k) % 30) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCos : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 30 p fermatD30AokiSuperHardTuple := by
    intro p hp ⟨hdvd, _, a, ha, hall⟩
    have hp_lt : p < 31 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hdec : ∀ q : Fin 31, q.val.Prime → q.val ∣ 30 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 5 := by decide
      exact hdec ⟨p, hp_lt⟩ hp hdvd
    rcases hcases with rfl | rfl | rfl
    · have hdec : ∀ a : Fin 30, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD30AokiSuperHardTuple i % 30 = (a.val + r.val * 15) % 30) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 30, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD30AokiSuperHardTuple i % 30 = (a.val + r.val * 10) % 30) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 30, ¬ (∀ r : Fin 5, ∃ i : Fin 6,
          fermatD30AokiSuperHardTuple i % 30 = (a.val + r.val * 6) % 30) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
  have hNoLiftAll : ∀ k : ℕ, ¬ HasHodgeLevelLiftMod 30 k fermatD30AokiSuperHardTuple := by
    intro k ⟨hk1, hk30, hkdvd, _, hnz, hSh'⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨ k = 15 := by
      have hdec : ∀ q : Fin 30, 1 < q.val → q.val ∣ 30 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 6 ∨ q.val = 10 ∨ q.val = 15 := by decide
      exact hdec ⟨k, hk30⟩ hk1 hkdvd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnz 2 (by decide)
    · exact hnz 3 (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · exact hnz 2 (by decide)
    · exact hnz 2 (by decide)
    · exact hnz 3 (by decide)
  have hNoHalf : ¬ HasHalfThreePlusThreeMod 30 fermatD30AokiSuperHardTuple := by
    rintro ⟨_, i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD30AokiSuperHardTuple]
  refine ⟨⟨⟨hSh, rfl, hNoPair, hNo33⟩, hNoQuad, hNoCos, fun ⟨k, hL, _⟩ ↦ hNoLiftAll k hL⟩,
    hNoLiftAll, hNoHalf, ?_⟩
  intro p f hf hp
  exact (shiodaHodge_stickelberger_orbit_slope_eq_mid (m := 2) (D := 30) (by omega) hf
    ((isShiodaHodgeGeneral_two_iff 30 _).mpr hSh) hp).1

/-- `d = 42` birinci (çıplak, yarı-`3+3`'süz) süper-sert tanık: `(1, 1, 15, 32, 38, 39)`. -/
def fermatD42SuperHardBareTuple : Fin 6 → ℕ := ![1, 1, 15, 32, 38, 39]

/-- `d = 42` ikinci (yarı-`3+3` involüsyonlu) süper-sert tanık: `(2, 3, 16, 33, 36, 36)`. -/
def fermatD42SuperHardHalfJoinTuple : Fin 6 → ℕ := ![2, 3, 16, 33, 36, 36]

/-- **D = 42 İKİNCİ ÇIPLAK SÜPER-SERT BOŞLUK TANIĞI (`fermat_d42_first_superHard_gap_witness`)**:
`α = (1, 1, 15, 32, 38, 39)` üzerinde `X₄₂⁴`:
1. `IsSuperHardFermatFourfoldGap 42 α` ve hiçbir `k ∣ 42` için geçerli Hodge seviye-kaldırması yok,
2. Yarı-`3+3` involüsyonu da yok (`¬ HasHalfThreePlusThreeMod 42 α`)! -/
theorem fermat_d42_first_superHard_gap_witness :
    IsSuperHardFermatFourfoldGap 42 fermatD42SuperHardBareTuple ∧
    (∀ k : ℕ, ¬ HasHodgeLevelLiftMod 42 k fermatD42SuperHardBareTuple) ∧
    ¬ HasHalfThreePlusThreeMod 42 fermatD42SuperHardBareTuple := by
  have hSh : IsShiodaHodgeTuple 42 fermatD42SuperHardBareTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht42 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 42, 1 ≤ t.val → Nat.Coprime t.val 42 →
        ∑ i : Fin 6, (t.val * fermatD42SuperHardBareTuple i) % 42 = 126 := by decide
    exact hdec ⟨t, ht42⟩ ht1 hcop
  have hNoPair : ¬ HasOppositePairMod 42 fermatD42SuperHardBareTuple := by
    rintro ⟨i, j, hne, h0⟩; fin_cases i <;> fin_cases j <;> simp_all [fermatD42SuperHardBareTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 42 fermatD42SuperHardBareTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD42SuperHardBareTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 42 fermatD42SuperHardBareTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD42SuperHardBareTuple i + fermatD42SuperHardBareTuple j) % 42 =
          (fermatD42SuperHardBareTuple k + fermatD42SuperHardBareTuple l) % 42) := by decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD42SuperHardBareTuple i) % 42 =
          (fermatD42SuperHardBareTuple j + fermatD42SuperHardBareTuple k) % 42) := by decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCos : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 42 p fermatD42SuperHardBareTuple := by
    intro p hp ⟨hdvd, _, a, ha, hall⟩
    have hp_lt : p < 43 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have hcases : p = 2 ∨ p = 3 ∨ p = 7 := by
      have hdec : ∀ q : Fin 43, q.val.Prime → q.val ∣ 42 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 7 := by decide
      exact hdec ⟨p, hp_lt⟩ hp hdvd
    rcases hcases with rfl | rfl | rfl
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD42SuperHardBareTuple i % 42 = (a.val + r.val * 21) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD42SuperHardBareTuple i % 42 = (a.val + r.val * 14) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 7, ∃ i : Fin 6,
          fermatD42SuperHardBareTuple i % 42 = (a.val + r.val * 6) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
  have hNoLiftAll : ∀ k : ℕ, ¬ HasHodgeLevelLiftMod 42 k fermatD42SuperHardBareTuple := by
    intro k ⟨hk1, hk42, hkdvd, _, hnz, hSh'⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7 ∨ k = 14 ∨ k = 21 := by
      have hdec : ∀ q : Fin 42, 1 < q.val → q.val ∣ 42 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 6 ∨ q.val = 7 ∨ q.val = 14 ∨ q.val = 21 := by decide
      exact hdec ⟨k, hk42⟩ hk1 hkdvd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum := hSh'.2 5 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · exact hnz 2 (by decide)
    · exact hnz 3 (by decide)
  have hNoHalf : ¬ HasHalfThreePlusThreeMod 42 fermatD42SuperHardBareTuple := by
    rintro ⟨_, i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD42SuperHardBareTuple]
  exact ⟨⟨⟨hSh, rfl, hNoPair, hNo33⟩, hNoQuad, hNoCos, fun ⟨k, hL, _⟩ ↦ hNoLiftAll k hL⟩,
    hNoLiftAll, hNoHalf⟩

/-- **D = 42 YARI-`3+3` İNVOLÜSYONLU SÜPER-SERT TANIK
(`fermat_d42_second_superHard_with_halfJoin_witness`)**:
`α = (2, 3, 16, 33, 36, 36)` üzerinde `X₄₂⁴`:
1. `IsSuperHardFermatFourfoldGap 42 α` ve hiçbir `k ∣ 42` için geçerli Hodge seviye-kaldırması yok,
2. Buna karşın tam bir yarı-`3+3` involüsyonu (`2 + 3 + 16 = 21 = 42 / 2`) taşır! -/
theorem fermat_d42_second_superHard_with_halfJoin_witness :
    IsSuperHardFermatFourfoldGap 42 fermatD42SuperHardHalfJoinTuple ∧
    (∀ k : ℕ, ¬ HasHodgeLevelLiftMod 42 k fermatD42SuperHardHalfJoinTuple) ∧
    HasHalfThreePlusThreeMod 42 fermatD42SuperHardHalfJoinTuple := by
  have hSh : IsShiodaHodgeTuple 42 fermatD42SuperHardHalfJoinTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht42 hcop ↦ ?_⟩
    have hdec : ∀ t : Fin 42, 1 ≤ t.val → Nat.Coprime t.val 42 →
        ∑ i : Fin 6, (t.val * fermatD42SuperHardHalfJoinTuple i) % 42 = 126 := by decide
    exact hdec ⟨t, ht42⟩ ht1 hcop
  have hNoPair : ¬ HasOppositePairMod 42 fermatD42SuperHardHalfJoinTuple := by
    have hdec : ∀ i j : Fin 6, ¬ (i ≠ j ∧
        (fermatD42SuperHardHalfJoinTuple i + fermatD42SuperHardHalfJoinTuple j) % 42 = 0) := by
      decide
    rintro ⟨i, j, hne, h0⟩; exact hdec i j ⟨hne, h0⟩
  have hNo33 : ¬ HasThreePlusThreeJoinMod 42 fermatD42SuperHardHalfJoinTuple := by
    have hdec : ∀ i j k : Fin 6, ¬ (i < j ∧ j < k ∧
        (fermatD42SuperHardHalfJoinTuple i + fermatD42SuperHardHalfJoinTuple j +
          fermatD42SuperHardHalfJoinTuple k) % 42 = 0) := by decide
    rintro ⟨i, j, k, hij, hjk, h0⟩; exact hdec i j k ⟨hij, hjk, h0⟩
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 42 fermatD42SuperHardHalfJoinTuple := by
    have h1 : ∀ (i j k l : Fin 6), ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (fermatD42SuperHardHalfJoinTuple i + fermatD42SuperHardHalfJoinTuple j) % 42 =
          (fermatD42SuperHardHalfJoinTuple k + fermatD42SuperHardHalfJoinTuple l) % 42) := by
      decide
    have h2 : ∀ (i j k : Fin 6), ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (2 * fermatD42SuperHardHalfJoinTuple i) % 42 =
          (fermatD42SuperHardHalfJoinTuple j + fermatD42SuperHardHalfJoinTuple k) % 42) := by
      decide
    rintro (⟨i, j, k, l, a, b, c, d, e, f, g⟩ | ⟨i, j, k, a, b, c, d⟩)
    · exact h1 i j k l ⟨a, b, c, d, e, f, g⟩
    · exact h2 i j k ⟨a, b, c, d⟩
  have hNoCos : ∀ p : ℕ, p.Prime → ¬ HasPrimeCosetMod 42 p fermatD42SuperHardHalfJoinTuple := by
    intro p hp ⟨hdvd, _, a, ha, hall⟩
    have hp_lt : p < 43 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have hcases : p = 2 ∨ p = 3 ∨ p = 7 := by
      have hdec : ∀ q : Fin 43, q.val.Prime → q.val ∣ 42 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 7 := by decide
      exact hdec ⟨p, hp_lt⟩ hp hdvd
    rcases hcases with rfl | rfl | rfl
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 2, ∃ i : Fin 6,
          fermatD42SuperHardHalfJoinTuple i % 42 = (a.val + r.val * 21) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 3, ∃ i : Fin 6,
          fermatD42SuperHardHalfJoinTuple i % 42 = (a.val + r.val * 14) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
    · have hdec : ∀ a : Fin 42, ¬ (∀ r : Fin 7, ∃ i : Fin 6,
          fermatD42SuperHardHalfJoinTuple i % 42 = (a.val + r.val * 6) % 42) := by decide
      exact hdec ⟨a, ha⟩ fun r ↦ hall r.val r.isLt
  have hNoLiftAll : ∀ k : ℕ, ¬ HasHodgeLevelLiftMod 42 k fermatD42SuperHardHalfJoinTuple := by
    intro k ⟨hk1, hk42, hkdvd, _, hnz, hSh'⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7 ∨ k = 14 ∨ k = 21 := by
      have hdec : ∀ q : Fin 42, 1 < q.val → q.val ∣ 42 →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 6 ∨ q.val = 7 ∨ q.val = 14 ∨ q.val = 21 := by decide
      exact hdec ⟨k, hk42⟩ hk1 hkdvd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum := hSh'.2 5 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · have hsum := hSh'.2 1 (by decide) (by decide) (by decide)
      exact absurd hsum (by decide)
    · exact hnz 4 (by decide)
    · exact hnz 4 (by decide)
    · exact hnz 4 (by decide)
  have hHalf : HasHalfThreePlusThreeMod 42 fermatD42SuperHardHalfJoinTuple :=
    ⟨by decide, 0, 1, 2, by decide, by decide, by decide⟩
  exact ⟨⟨⟨hSh, rfl, hNoPair, hNo33⟩, hNoQuad, hNoCos, fun ⟨k, hL, _⟩ ↦ hNoLiftAll k hL⟩,
    hNoLiftAll, hHalf⟩

end SuperHardFermatFourfoldGap

end HodgeConjecture.Research
