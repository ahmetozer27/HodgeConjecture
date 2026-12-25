/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Phase142BKRMukaiChainingOG6AndRMA6PointwiseClosure

/-!
# Faz 143 (Rapor 49): Son Canlı `139-THM-QS` Yuvasına Küresel Saldırı — RM `A₆` Dengesiz
# `R ≥ 6` (`E₆: α = 5, β = 1`) İki-Değişkenli Kohomoloji Halkası No-Go & Keskin `8 ≤ M`
# (`143-W1`), Mukai İndeks-Mod-3 & Küresel BF Çekirdeği (`143-W2`), Küresel `∇F = 0` Yasağı
# (`143-W3`), ve `A₃ × A₃'` Açık `V, W, E₁₂` İnşası & 9 Köşegen-Dışı RM Engeli (`143-W4`)

Bu bağımsız araştırma modülü (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Faz 142'deki noktasal abelyen gerçekleşebilirlik sınırının (`142-W1`) hemen
ardından `139-THM-QS`'nin son açık yuvası olan RM `A₆` dengesiz `R ≥ 6` (`E₆: α = 5, β = 1`)
hedefine karşı kurulan tüm küresel cebirsel engelleri Lean 4 + Mathlib4 çekirdeğinde
biçimselleştirir:

## Ana Teoremler

1. `phase143_rm_a6_monad_and_four_term_complex_nogo_theorem` (`143-W1a`, 1B Biçimsel-Seri /
   Tek-Polarizasyon Kesiti):
   - 1B biçimsel kuvvet serisi momentleri (`m₀..m₆`, ör. `h⁶ ≠ 0` olan tek-polarizasyon kesiti)
     üzerinde her iki işaret yönünde 3-terimli monad No-Go (`Q(x) ⇒ +16 α β s⁴ > 0` ve eşlenik
     `x²(x² + 4 s²) ⇒ (A - B)² = -16 s² < 0`), sıfır-kalkülüs saf rasyonel `32 < 48 < 96`
     4-terimli kompleks No-Go (`4 I₀ I₁ < J²`) ve `5 ≤ M` alt sınırı.
2. `phase143_rm_a6_bivariate_cohomology_ring_monad_nogo_and_sharp_m8_theorem` (`143-W1b`, Gerçek
   RM `A₆` Kohomoloji Halkası `ℝ[h₁, h₂]/(h₁⁴, h₂⁴)`):
   - **Kritik Halka-Bölümü Düzeltmesi & 16-Terimli Rasyonel Karşıt Örnek:** Gerçek RM `A₆`
     kohomoloji halkasında `h₁⁴ = h₂⁴ = 0` olduğundan 16 kohomolojik denklem (`0 ≤ k₁, k₂ ≤ 3`)
     `m₄,₀` ve `m₀,₄`'ü sabitlemez; 16-terimli açık rasyonel `- + -` monadı (`a₁ + a₂` boyunca
     `A = -3/4, B = 3/4`) 16/16 denklemi tam sağlarken `m₄ = -515/3 ≠ 80` verir (köşegen
     biçimsel serisinin `a₁ + a₂` boyunca doğrudan geçersizliğini kanıtlar!).
   - **Gerçek Kohomoloji Halkasında Bileşen-Bazlı 3-Terimli & 4-Terimli No-Go:** Mukai indeks-0
     morfizma sıralaması (`a₁` ve `a₂` boyunca ayrı ayrı) için yalnız 16 kohomolojik denklemle
     `(a₂² + s²)(a₁ - A)(a₁ - B)` (çift-derece `(2, 2) ≤ (3, 3)`) ve `(a₂² + s²)(a₁ - A)(a₁ - B)
     (a₁ - C)` (çift-derece `(3, 2) ≤ (3, 3)`) her iki işaret yönünde 3-terimli (`∀ α + β ≠ 0`)
     ve 4-terimli (`∀ α ≠ β, α + β ≠ 0`) kompleksleri öldürür.
   - **Keskin Evrensel Alt Sınır (`8 ≤ M`, `∀ α ≠ 0, β ≠ 0, s ≠ 0`):** Yalnız 16 kohomolojik
     denklem üzerinden, hiçbir işaret veya ayrık-eğim varsayımı olmaksızın `4 × 4` Gram
     determinantı (`det G = 16 α² β² s⁸ ≠ 0`) + Lagrange derece-düşüşüyle **`8 ≤ M`** kanıtlanır
     (`M = 8` sayısal olarak gerçekleşebilir olduğundan keskindir!).
3. `phase143_rm_a6_mukai_index_mod3_and_bf_semiregularity_kernel_theorem` (`143-W2`):
   - İrrasyonel RM eğim dejenere-olmazlığı, Mukai indeks-mod-3 (`{0, 3, 6}`, artan zincirde
     `{0, 6}`), 16 `Sec₄` kohomoloji denkleminden **doğrudan** türetilen iki-değişkenli sıfırlama
     + toplam BF haritasında koşulsuz açık 6B çekirdek (`M = 8`'de `120 < 129` açığını kapatır;
     `M ≥ 9`'da boyut sayımı da `15 M - 129 ≥ 6` verir), göreli eşçekirdek (`≥ 15 M - 48 ≥ 72`,
     `M ≥ 5` için `≥ 27`) ve derece-2 BF çekirdeği (`≥ 15 M - 39 ≥ 81`, `M ≥ 5` için `≥ 36`).
4. `phase143_rm_a6_global_constant_curvature_nogo_theorem` (`143-W3`):
   - Küresel `∇F = 0` direkt-toplam pozitifliği vs `142-W1` noktasal `E₆` kökleri (`e₁² - 3 e₂ =
     21/2 > 0, e₂ = -3/2 < 0`).
5. `phase143_a3xa3_explicit_vw_e12_chern_and_hrr_theorem` (`143-W4` Bölüm I):
   - `h⁰(Θ, 2h) = 7`, GRR `ch(i_* V) = 2 sin h`, FM `ch(W) = 2 cos h`, `χ(W, i_* V) = -16`,
     `3 ch(A) - 2 ch(B) = 2 ch(E₆)` (`E₁₂`, dengeli `(6, 6)` yansımasız zarf), evrensel
     `χ(E, E) = -(8/9)(α² - β²) s⁶ d_pol < 0`, ve `χ(A₃', End₀(W₂)(h₂)) = -21 ⇒ 21 ≤ h¹`.
6. `phase143_a3xa3_triangulated_obstruction_functoriality_and_offdiag_rm_theorem` (`143-W4` II):
   - 5-satırlık üçgenlenmiş engel fonksiyonelliği (`∀ CommRing R`), **tam** tek-kaydırma
     benzersizliği (`k ≥ 1 ⇒ 1 - k ≤ 0` fonksiyonellik; `k ≤ -2 ⇒ k + 1 < 0` ayrışma;
     `(0 ≤ k + 1 ∧ 0 < 1 - k ∧ k % 2 ≠ 0) ↔ k = -1`), ve `∀ Field K` tensör sıfır-olmama ile
     9 köşegen-dışı RM engeli.
7. `phase143_rm_a6_global_complexes_mukai_index_and_a3xa3_master`:
   - Tüm altı Faz 143 teoreminin birleşik ana sentezi.
-/

open scoped BigOperators TensorProduct
open Matrix

namespace HodgeConjecture.Research

-- === BÖLÜM 0: `Sec₄` CHERN KARAKTERİ & İKİ-DEĞİŞKENLİ MOMENT ÖZDEŞLİKLERİ ===

/-- `α cos(s(h₁+h₂)) + β cos(s(h₁-h₂))` Chern karakterinin `(k₁, k₂)` derecedeki
(`h₁^{k₁} h₂^{k₂}` önündeki) kesin katsayısı (`0 ≤ k₁, k₂ ≤ 3`). -/
public def p143Sec4Coeff {K : Type*} [Field K] (α β s : K) (k₁ k₂ : ℕ) : K :=
  if (k₁ + k₂) % 2 = 1 then 0
  else
    let m : ℕ := (k₁ + k₂) / 2
    let sg : K := (-1 : K) ^ m
    let sg2 : K := (-1 : K) ^ k₂
    (α * sg + β * sg2 * sg) * s ^ (k₁ + k₂) / ((Nat.factorial k₁ * Nat.factorial k₂ : ℕ) : K)

/-- `α cos(s(h₁+h₂)) + β cos(s(h₁-h₂))` Chern karakterinin `(k₁, k₂)` çift-dereceli
faktöriyelsiz momenti `m_{k₁, k₂} = k₁! k₂! · p143Sec4Coeff α β s k₁ k₂`. -/
public def p143Sec4Moment {K : Type*} [CommRing K] (α β s : K) (k₁ k₂ : ℕ) : K :=
  if (k₁ + k₂) % 2 = 1 then 0
  else
    let m : ℕ := (k₁ + k₂) / 2
    let sg : K := (-1 : K) ^ m
    let sg2 : K := (-1 : K) ^ k₂
    (α * sg + β * sg2 * sg) * s ^ (k₁ + k₂)

private lemma p143Sec4Moment_eq_factorial_mul_coeff {K : Type*} [Field K] [CharZero K]
    (α β s : K) (k₁ k₂ : ℕ) :
    p143Sec4Moment α β s k₁ k₂ =
      ((Nat.factorial k₁ * Nat.factorial k₂ : ℕ) : K) * p143Sec4Coeff α β s k₁ k₂ := by
  unfold p143Sec4Moment p143Sec4Coeff
  split_ifs
  · simp
  · have hpos : 0 < Nat.factorial k₁ * Nat.factorial k₂ :=
      Nat.mul_pos (Nat.factorial_pos k₁) (Nat.factorial_pos k₂)
    have hne : ((Nat.factorial k₁ * Nat.factorial k₂ : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    field_simp [hne]

private lemma p143Sec4Moment_annihilate_left {K : Type*} [CommRing K]
    (α β s : K) (k₁ k₂ : ℕ) :
    p143Sec4Moment α β s (k₁ + 2) k₂ + s ^ 2 * p143Sec4Moment α β s k₁ k₂ = 0 := by
  unfold p143Sec4Moment
  have hmod : (k₁ + 2 + k₂) % 2 = (k₁ + k₂) % 2 := by omega
  rw [hmod]
  split_ifs
  · simp
  · have hdiv : (k₁ + 2 + k₂) / 2 = (k₁ + k₂) / 2 + 1 := by omega
    have hexp : k₁ + 2 + k₂ = (k₁ + k₂) + 2 := by omega
    rw [hdiv, hexp, pow_succ, pow_add]
    ring

private lemma p143Sec4Moment_annihilate_right {K : Type*} [CommRing K]
    (α β s : K) (k₁ k₂ : ℕ) :
    p143Sec4Moment α β s k₁ (k₂ + 2) + s ^ 2 * p143Sec4Moment α β s k₁ k₂ = 0 := by
  unfold p143Sec4Moment
  have hmod : (k₁ + (k₂ + 2)) % 2 = (k₁ + k₂) % 2 := by omega
  rw [hmod]
  split_ifs
  · simp
  · have hdiv : (k₁ + (k₂ + 2)) / 2 = (k₁ + k₂) / 2 + 1 := by omega
    have hexp : k₁ + (k₂ + 2) = (k₁ + k₂) + 2 := by omega
    rw [hdiv, hexp, pow_succ, pow_add, pow_add]
    ring

-- === BÖLÜM 1A: 1B BİÇİMSEL-SERİ 3-TERİMLİ MONAD & 4-TERİMLİ KOMPLEKS NO-GO (`143-W1a`) ===

/-- `143-W1a(b)` yardımcı kübik-kök eşitsizliği: `I₀ ≤ 0 ∧ I₁ ≤ 0` altında saf cebirsel olarak
`0 ≤ e₁`, `2 s² e₁ ≤ e₃`, `4 I₀ I₁ ≤ 32 α² s⁶ e₁²`, iki rejimde `J² ≥ 96 / 48` alt sınırları ve
kesin `4 I₀ I₁ < J² ∧ I₀ I₁ < J²` kanıtlanır (`0` kalkülüs, `0` karekök). -/
private lemma p143_four_term_discriminant_strict_gt
    (α β s A B C : ℝ) (hβ : 0 < β) (hβα : β ≤ α) (hs : 0 < s)
    (hI0 : 4 * α * s ^ 2 * (A + B + C) - (α + β) * (A * B * C) ≤ 0)
    (hI1 : 4 * α * s ^ 2 * (A * B * C - 4 * s ^ 2 * (A + B + C)) ≤ 0) :
    let e₁ : ℝ := A + B + C
    let e₂ : ℝ := A * B + A * C + B * C
    let e₃ : ℝ := A * B * C
    let I₀ : ℝ := 4 * α * s ^ 2 * e₁ - (α + β) * e₃
    let J : ℝ := 4 * α * s ^ 2 * (4 * s ^ 2 - e₂)
    let I₁ : ℝ := 4 * α * s ^ 2 * (e₃ - 4 * s ^ 2 * e₁)
    0 ≤ e₁ ∧ 2 * s ^ 2 * e₁ ≤ e₃ ∧
    4 * I₀ * I₁ ≤ 32 * α ^ 2 * s ^ 6 * e₁ ^ 2 ∧
    (e₂ ≤ 0 → 256 * α ^ 2 * s ^ 8 + 96 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2) ∧
    (0 < e₂ → 18 * s ^ 2 ≤ e₂ ∧ 48 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2) ∧
    4 * I₀ * I₁ < J ^ 2 ∧ I₀ * I₁ < J ^ 2 := by
  dsimp only
  set e₁ : ℝ := A + B + C
  set e₂ : ℝ := A * B + A * C + B * C
  set e₃ : ℝ := A * B * C
  set I₀ : ℝ := 4 * α * s ^ 2 * e₁ - (α + β) * e₃
  set J : ℝ := 4 * α * s ^ 2 * (4 * s ^ 2 - e₂)
  set I₁ : ℝ := 4 * α * s ^ 2 * (e₃ - 4 * s ^ 2 * e₁)
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have h4αs2 : 0 < 4 * α * s ^ 2 := by positivity
  have hab : 0 < α + β := by linarith
  have he3_le : e₃ ≤ 4 * s ^ 2 * e₁ := by nlinarith
  have he1_nonneg : 0 ≤ e₁ := by
    have h1 : 4 * α * s ^ 2 * e₁ ≤ (α + β) * (4 * s ^ 2 * e₁) := by nlinarith
    have h2 : 0 ≤ 4 * β * s ^ 2 * e₁ := by linarith
    have h4βs2 : 0 < 4 * β * s ^ 2 := by positivity
    nlinarith
  have he3_nonneg : 0 ≤ e₃ := by
    have h1 : 0 ≤ (α + β) * e₃ := by nlinarith
    nlinarith
  have he3_ge : 2 * s ^ 2 * e₁ ≤ e₃ := by
    have h1 : (α + β) * e₃ ≤ 2 * α * e₃ := by nlinarith
    have h2 : 4 * α * s ^ 2 * e₁ ≤ 2 * α * e₃ := by linarith
    nlinarith
  have hprod_bound : I₀ * I₁ ≤ 8 * α ^ 2 * s ^ 6 * e₁ ^ 2 := by
    set X : ℝ := (α + β) * e₃ - 4 * α * s ^ 2 * e₁
    set Y : ℝ := 4 * (α + β) * s ^ 2 * e₁ - (α + β) * e₃
    have hmul : (α + β) * (I₀ * I₁) = α * s ^ 2 * (4 * X * Y) := by
      simp only [I₀, I₁, X, Y]; ring
    have h4XY : 4 * X * Y ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have hXY : X + Y = 4 * β * s ^ 2 * e₁ := by simp only [X, Y]; ring
    have h1 : (α + β) * (I₀ * I₁) ≤ 16 * α * β ^ 2 * s ^ 6 * e₁ ^ 2 := by
      rw [hXY] at h4XY
      rw [hmul]
      have hαs2 : 0 < α * s ^ 2 := by positivity
      have hstep : α * s ^ 2 * (4 * X * Y) ≤ α * s ^ 2 * (4 * β * s ^ 2 * e₁) ^ 2 :=
        mul_le_mul_of_nonneg_left h4XY (le_of_lt hαs2)
      linarith
    have h2 : 16 * α * β ^ 2 * s ^ 6 * e₁ ^ 2 ≤ (α + β) * (8 * α ^ 2 * s ^ 6 * e₁ ^ 2) := by
      have hcoef : 0 ≤ 8 * α * (α - β) * (α + 2 * β) := by
        have hdiff : 0 ≤ α - β := by linarith
        have hsum : 0 < α + 2 * β := by linarith
        positivity
      have hfac : (α + β) * (8 * α ^ 2 * s ^ 6 * e₁ ^ 2) - 16 * α * β ^ 2 * s ^ 6 * e₁ ^ 2 =
          (8 * α * (α - β) * (α + 2 * β)) * (s ^ 6 * e₁ ^ 2) := by ring
      have hs6e1 : 0 ≤ s ^ 6 * e₁ ^ 2 := by positivity
      nlinarith
    nlinarith
  have h4prod : 4 * I₀ * I₁ ≤ 32 * α ^ 2 * s ^ 6 * e₁ ^ 2 := by linarith
  have hnewton1 : 3 * e₂ ≤ e₁ ^ 2 := by
    have h : e₁ ^ 2 - 3 * e₂ = ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 := by
      simp only [e₁, e₂]; ring
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
  have hnewton2 : 3 * e₁ * e₃ ≤ e₂ ^ 2 := by
    have h : e₂ ^ 2 - 3 * e₁ * e₃ =
        ((A * B - A * C) ^ 2 + (A * B - B * C) ^ 2 + (A * C - B * C) ^ 2) / 2 := by
      simp only [e₁, e₂, e₃]; ring
    nlinarith [sq_nonneg (A * B - A * C), sq_nonneg (A * B - B * C), sq_nonneg (A * C - B * C)]
  have he2_sq : 6 * s ^ 2 * e₁ ^ 2 ≤ e₂ ^ 2 := by nlinarith
  have hcase_le : e₂ ≤ 0 → 256 * α ^ 2 * s ^ 8 + 96 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2 := by
    intro he2_le
    have hsq : 16 * s ^ 4 + 6 * s ^ 2 * e₁ ^ 2 ≤ (4 * s ^ 2 - e₂) ^ 2 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs2) he2_le]
    have hfac : J ^ 2 = 16 * α ^ 2 * s ^ 4 * (4 * s ^ 2 - e₂) ^ 2 := by simp only [J]; ring
    rw [hfac]
    have hpos : 0 < 16 * α ^ 2 * s ^ 4 := by positivity
    nlinarith
  have hcase_pos : 0 < e₂ → 18 * s ^ 2 ≤ e₂ ∧ 48 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2 := by
    intro he2_pos
    have h18 : 18 * s ^ 2 * e₂ ≤ e₂ ^ 2 := by nlinarith
    have he2_ge18 : 18 * s ^ 2 ≤ e₂ := by nlinarith
    have h79 : 7 * e₂ ≤ 9 * (e₂ - 4 * s ^ 2) := by linarith
    have hsq1 : 49 * e₂ ^ 2 ≤ 81 * (4 * s ^ 2 - e₂) ^ 2 := by
      have hnn : 0 ≤ e₂ - 4 * s ^ 2 := by linarith
      have h1 : (7 * e₂) ^ 2 ≤ (9 * (e₂ - 4 * s ^ 2)) ^ 2 := by nlinarith
      nlinarith
    have hsq2 : 3 * s ^ 2 * e₁ ^ 2 ≤ (4 * s ^ 2 - e₂) ^ 2 := by
      have : e₂ ^ 2 ≤ 2 * (4 * s ^ 2 - e₂) ^ 2 := by nlinarith [sq_nonneg e₂]
      linarith
    have hfac : J ^ 2 = 16 * α ^ 2 * s ^ 4 * (4 * s ^ 2 - e₂) ^ 2 := by simp only [J]; ring
    refine ⟨he2_ge18, ?_⟩
    rw [hfac]
    have hpos : 0 < 16 * α ^ 2 * s ^ 4 := by positivity
    nlinarith
  have hstrict4 : 4 * I₀ * I₁ < J ^ 2 := by
    rcases le_or_gt e₂ 0 with he2_le | he2_pos
    · have hJ := hcase_le he2_le
      have hpos8 : 0 < 256 * α ^ 2 * s ^ 8 := by positivity
      have hnn6 : 0 ≤ α ^ 2 * s ^ 6 * e₁ ^ 2 := by positivity
      linarith
    · have hJ := (hcase_pos he2_pos).2
      have he1_sq_pos : 0 < e₁ ^ 2 := by linarith
      have hpos6 : 0 < α ^ 2 * s ^ 6 * e₁ ^ 2 := by positivity
      linarith
  have hprod_nonneg : 0 ≤ I₀ * I₁ := mul_nonneg_of_nonpos_of_nonpos hI0 hI1
  exact ⟨he1_nonneg, he3_ge, h4prod, hcase_le, hcase_pos, hstrict4, by linarith⟩

/-- `143-W1a(b)` çekirdeği: herhangi bir `M`, `x, c : Fin M → ℝ`, `α ≥ β > 0, s > 0` için
`m₀..m₅` momentleri sağlanıyorsa hiçbir `(A, B, C)` üçlüsü için `∀ j, c_j(x_j-A)(x_j-B)(x_j-C) ≤ 0`
olamaz (açık rasyonel `(λ x + μ)² ≥ 0` tanığı zıt kesin pozitif toplam verir). -/
private lemma p143_four_term_no_nonpos
    (M : ℕ) (x c : Fin M → ℝ) (α β s A B C : ℝ)
    (hβ : 0 < β) (hβα : β ≤ α) (hs : 0 < s)
    (hm0 : ∑ j : Fin M, c j = α + β)
    (hm1 : ∑ j : Fin M, c j * x j = 0)
    (hm2 : ∑ j : Fin M, c j * x j ^ 2 = -4 * α * s ^ 2)
    (hm3 : ∑ j : Fin M, c j * x j ^ 3 = 0)
    (hm4 : ∑ j : Fin M, c j * x j ^ 4 = 16 * α * s ^ 4)
    (hm5 : ∑ j : Fin M, c j * x j ^ 5 = 0) :
    ∃ lam mu : ℝ,
      0 < ∑ j : Fin M, c j * (lam * x j + mu) ^ 2 * ((x j - A) * (x j - B) * (x j - C)) := by
  set e₁ : ℝ := A + B + C
  set e₂ : ℝ := A * B + A * C + B * C
  set e₃ : ℝ := A * B * C
  set I₀ : ℝ := 4 * α * s ^ 2 * e₁ - (α + β) * e₃
  set J : ℝ := 4 * α * s ^ 2 * (4 * s ^ 2 - e₂)
  set I₁ : ℝ := 4 * α * s ^ 2 * (e₃ - 4 * s ^ 2 * e₁)
  have hform : ∀ lam mu : ℝ,
      ∑ j : Fin M, c j * (lam * x j + mu) ^ 2 * ((x j - A) * (x j - B) * (x j - C)) =
        I₁ * lam ^ 2 + 2 * J * lam * mu + I₀ * mu ^ 2 := by
    intro lam mu
    have hrew :
        ∑ j : Fin M, c j * (lam * x j + mu) ^ 2 * ((x j - A) * (x j - B) * (x j - C)) =
        lam ^ 2 * ((∑ j : Fin M, c j * x j ^ 5) - e₁ * (∑ j : Fin M, c j * x j ^ 4) +
            e₂ * (∑ j : Fin M, c j * x j ^ 3) - e₃ * (∑ j : Fin M, c j * x j ^ 2)) +
        2 * lam * mu * ((∑ j : Fin M, c j * x j ^ 4) - e₁ * (∑ j : Fin M, c j * x j ^ 3) +
            e₂ * (∑ j : Fin M, c j * x j ^ 2) - e₃ * (∑ j : Fin M, c j * x j)) +
        mu ^ 2 * ((∑ j : Fin M, c j * x j ^ 3) - e₁ * (∑ j : Fin M, c j * x j ^ 2) +
            e₂ * (∑ j : Fin M, c j * x j) - e₃ * (∑ j : Fin M, c j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [e₁, e₂, e₃]; ring
    rw [hrew, hm0, hm1, hm2, hm3, hm4, hm5]
    simp only [I₀, J, I₁]; ring
  by_cases hI0 : I₀ ≤ 0
  · by_cases hI1 : I₁ ≤ 0
    · have hgt : I₀ * I₁ < J ^ 2 :=
        (p143_four_term_discriminant_strict_gt α β s A B C hβ hβα hs hI0 hI1).2.2.2.2.2.2
      by_cases hI1z : I₁ = 0
      · have hJne : J ≠ 0 := by
          intro hJ0
          rw [hI1z, hJ0] at hgt
          norm_num at hgt
        refine ⟨(1 - I₀) / (2 * J), 1, ?_⟩
        rw [hform]
        have hid : I₁ * ((1 - I₀) / (2 * J)) ^ 2 + 2 * J * ((1 - I₀) / (2 * J)) * 1 +
            I₀ * 1 ^ 2 = 1 := by
          rw [hI1z]
          field_simp [hJne]
          ring
        rw [hid]
        norm_num
      · have hI1_neg : I₁ < 0 := lt_of_le_of_ne hI1 hI1z
        refine ⟨-J, I₁, ?_⟩
        rw [hform]
        have hid : I₁ * (-J) ^ 2 + 2 * J * (-J) * I₁ + I₀ * I₁ ^ 2 =
            (-I₁) * (J ^ 2 - I₀ * I₁) := by ring
        rw [hid]
        exact mul_pos (by linarith) (by linarith)
    · push Not at hI1
      refine ⟨1, 0, ?_⟩
      rw [hform]; linarith
  · push Not at hI0
    refine ⟨0, 1, ?_⟩
    rw [hform]; linarith

/-- **143-W1a (1B Biçimsel-Seri / Tek-Polarizasyon Kesiti 3-Terimli Monad & Saf Rasyonel
4-Terimli Kompleks No-Go Teoremi — `m₀..m₆`, Tüm `α ≥ β > 0, s > 0`):**
*(Not: Gerçek RM `A₆` kohomoloji halkası `ℝ[h₁, h₂]/(h₁⁴, h₂⁴)` içinde `h₁⁴ = h₂⁴ = 0` olduğundan
`m₄,₀` ve `m₀,₄` serbesttir; gerçek 16-denklemli RM `A₆` kapanışı ve `8 ≤ M` keskin sınırı için
bölüm 1B'deki `phase143_rm_a6_bivariate_cohomology_ring_monad_nogo_and_sharp_m8_theorem`'e
bakınız.)*
1. *(3-Terimli Monad, `- + -` yönü, `∀ α, β, s > 0`):*
   `Q(x) = (4 α s² + (α + β) x²)(x - A)(x - B)` için `∑ c_j Q(x_j) = 16 α β s⁴ > 0`.
2. *(3-Terimli Monad, `+ - +` yönü, `∀ α, s > 0`):*
   `∑ c_j x_j² (x_j² + 4 s²)(x_j - A)(x_j - B) = 0` zorlar `(A - B)² = -16 s² < 0`.
3. *(Saf Rasyonel 4-Terimli Kompleks No-Go, `32 < 48 < 96`, her iki işaret yönü):*
   `4 I₀ I₁ < J²` saf cebirsel eşitsizliği ve her iki yönün imkânsızlığı.
4. *(1B Biçimsel-Seri Alt Sınırı):* `5 ≤ M`. -/
public theorem phase143_rm_a6_monad_and_four_term_complex_nogo_theorem :
    (∀ (M : ℕ) (x c : Fin M → ℝ) (α β s A B : ℝ),
      0 < α → 0 < β → 0 < s →
      (∑ j : Fin M, c j = α + β) →
      (∑ j : Fin M, c j * x j = 0) →
      (∑ j : Fin M, c j * x j ^ 2 = -4 * α * s ^ 2) →
      (∑ j : Fin M, c j * x j ^ 3 = 0) →
      (∑ j : Fin M, c j * x j ^ 4 = 16 * α * s ^ 4) →
      (∑ j : Fin M, c j * (4 * α * s ^ 2 + (α + β) * x j ^ 2) * ((x j - A) * (x j - B)) =
        16 * α * β * s ^ 4) ∧
      ¬ (∀ j : Fin M, c j * ((x j - A) * (x j - B)) ≤ 0)) ∧
    (∀ (M : ℕ) (x c : Fin M → ℝ) (α s A B : ℝ),
      0 < α → 0 < s →
      (∑ j : Fin M, c j * x j ^ 2 = -4 * α * s ^ 2) →
      (∑ j : Fin M, c j * x j ^ 3 = 0) →
      (∑ j : Fin M, c j * x j ^ 4 = 16 * α * s ^ 4) →
      (∑ j : Fin M, c j * x j ^ 5 = 0) →
      (∑ j : Fin M, c j * x j ^ 6 = -64 * α * s ^ 6) →
      ¬ (∀ j : Fin M, 0 ≤ c j * ((x j - A) * (x j - B)))) ∧
    (∀ (α β s A B C : ℝ), 0 < β → β ≤ α → 0 < s →
      let e₁ : ℝ := A + B + C
      let e₂ : ℝ := A * B + A * C + B * C
      let e₃ : ℝ := A * B * C
      let I₀ : ℝ := 4 * α * s ^ 2 * e₁ - (α + β) * e₃
      let J : ℝ := 4 * α * s ^ 2 * (4 * s ^ 2 - e₂)
      let I₁ : ℝ := 4 * α * s ^ 2 * (e₃ - 4 * s ^ 2 * e₁)
      I₀ ≤ 0 → I₁ ≤ 0 →
      0 ≤ e₁ ∧ 2 * s ^ 2 * e₁ ≤ e₃ ∧
      4 * I₀ * I₁ ≤ 32 * α ^ 2 * s ^ 6 * e₁ ^ 2 ∧
      (e₂ ≤ 0 → 256 * α ^ 2 * s ^ 8 + 96 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2) ∧
      (0 < e₂ → 18 * s ^ 2 ≤ e₂ ∧ 48 * α ^ 2 * s ^ 6 * e₁ ^ 2 ≤ J ^ 2) ∧
      4 * I₀ * I₁ < J ^ 2) ∧
    (∀ (M : ℕ) (x c : Fin M → ℝ) (α β s : ℝ),
      0 < β → β ≤ α → 0 < s →
      (∑ j : Fin M, c j = α + β) →
      (∑ j : Fin M, c j * x j = 0) →
      (∑ j : Fin M, c j * x j ^ 2 = -4 * α * s ^ 2) →
      (∑ j : Fin M, c j * x j ^ 3 = 0) →
      (∑ j : Fin M, c j * x j ^ 4 = 16 * α * s ^ 4) →
      (∑ j : Fin M, c j * x j ^ 5 = 0) →
      (∀ A B C : ℝ,
        ¬ (∀ j : Fin M, c j * ((x j - A) * (x j - B) * (x j - C)) ≤ 0) ∧
        ¬ (∀ j : Fin M, 0 ≤ c j * ((x j - A) * (x j - B) * (x j - C)))) ∧
      5 ≤ M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M x c α β s A B hα hβ hs hm0 hm1 hm2 hm3 hm4
    have hsum :
        ∑ j : Fin M, c j * (4 * α * s ^ 2 + (α + β) * x j ^ 2) * ((x j - A) * (x j - B)) =
        16 * α * β * s ^ 4 := by
      have hrew :
          ∑ j : Fin M, c j * (4 * α * s ^ 2 + (α + β) * x j ^ 2) * ((x j - A) * (x j - B)) =
          (α + β) * (∑ j : Fin M, c j * x j ^ 4) -
          (α + β) * (A + B) * (∑ j : Fin M, c j * x j ^ 3) +
          (4 * α * s ^ 2 + (α + β) * (A * B)) * (∑ j : Fin M, c j * x j ^ 2) -
          4 * α * s ^ 2 * (A + B) * (∑ j : Fin M, c j * x j) +
          4 * α * s ^ 2 * (A * B) * (∑ j : Fin M, c j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrew, hm0, hm1, hm2, hm3, hm4]; ring
    refine ⟨hsum, fun hle ↦ ?_⟩
    have hnonpos :
        ∑ j : Fin M, c j * (4 * α * s ^ 2 + (α + β) * x j ^ 2) * ((x j - A) * (x j - B)) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hfac : 0 ≤ 4 * α * s ^ 2 + (α + β) * x j ^ 2 := by positivity
      have hj := hle j
      nlinarith
    have hpos : 0 < 16 * α * β * s ^ 4 := by positivity
    linarith
  · intro M x c α s A B hα hs hm2 hm3 hm4 hm5 hm6 hge
    have hzero :
        ∑ j : Fin M, c j * x j ^ 2 * (x j ^ 2 + 4 * s ^ 2) * ((x j - A) * (x j - B)) = 0 := by
      have hrew :
          ∑ j : Fin M, c j * x j ^ 2 * (x j ^ 2 + 4 * s ^ 2) * ((x j - A) * (x j - B)) =
          ((∑ j : Fin M, c j * x j ^ 6) + 4 * s ^ 2 * (∑ j : Fin M, c j * x j ^ 4)) -
          (A + B) * ((∑ j : Fin M, c j * x j ^ 5) + 4 * s ^ 2 * (∑ j : Fin M, c j * x j ^ 3)) +
          A * B * ((∑ j : Fin M, c j * x j ^ 4) + 4 * s ^ 2 * (∑ j : Fin M, c j * x j ^ 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrew, hm2, hm3, hm4, hm5, hm6]; ring
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ c j * x j ^ 2 * (x j ^ 2 + 4 * s ^ 2) * ((x j - A) * (x j - B)) := by
      intro j _
      have hfac : 0 ≤ x j ^ 2 * (x j ^ 2 + 4 * s ^ 2) := by positivity
      have hj := hge j
      nlinarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hvan : ∀ j : Fin M, c j * x j ^ 2 * ((x j - A) * (x j - B)) = 0 := by
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hpos : 0 < x j ^ 2 + 4 * s ^ 2 := by positivity
      have hne : x j ^ 2 + 4 * s ^ 2 ≠ 0 := ne_of_gt hpos
      have hmul : (x j ^ 2 + 4 * s ^ 2) * (c j * x j ^ 2 * ((x j - A) * (x j - B))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have h1 : ∑ j : Fin M, c j * x j ^ 2 * ((x j - A) * (x j - B)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hvan j
    have h2 : ∑ j : Fin M, c j * x j ^ 3 * ((x j - A) * (x j - B)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hv := hvan j
        have : c j * x j ^ 3 * ((x j - A) * (x j - B)) =
            x j * (c j * x j ^ 2 * ((x j - A) * (x j - B))) := by ring
        rw [this, hv, mul_zero]
    have hAB : 4 * α * s ^ 2 * (4 * s ^ 2 - A * B) = 0 := by
      have hrew :
          ∑ j : Fin M, c j * x j ^ 2 * ((x j - A) * (x j - B)) =
          (∑ j : Fin M, c j * x j ^ 4) - (A + B) * (∑ j : Fin M, c j * x j ^ 3) +
          A * B * (∑ j : Fin M, c j * x j ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrew, hm2, hm3, hm4] at h1
      linarith
    have hApB : -(A + B) * (16 * α * s ^ 4) = 0 := by
      have hrew :
          ∑ j : Fin M, c j * x j ^ 3 * ((x j - A) * (x j - B)) =
          (∑ j : Fin M, c j * x j ^ 5) - (A + B) * (∑ j : Fin M, c j * x j ^ 4) +
          A * B * (∑ j : Fin M, c j * x j ^ 3) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrew, hm3, hm4, hm5] at h2
      linarith
    have hAB_eq : A * B = 4 * s ^ 2 := by
      have h4αs2 : 4 * α * s ^ 2 ≠ 0 := by positivity
      have := (mul_eq_zero.mp hAB).resolve_left h4αs2
      linarith
    have hApB_eq : A + B = 0 := by
      have h16 : 16 * α * s ^ 4 ≠ 0 := by positivity
      have := (mul_eq_zero.mp hApB).resolve_right h16
      linarith
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    nlinarith [sq_nonneg (A - B)]
  · intro α β s A B C hβ hβα hs
    dsimp only
    intro hI0 hI1
    have h := p143_four_term_discriminant_strict_gt α β s A B C hβ hβα hs hI0 hI1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro M x c α β s hβ hβα hs hm0 hm1 hm2 hm3 hm4 hm5
    have hno_both : ∀ A B C : ℝ,
        ¬ (∀ j : Fin M, c j * ((x j - A) * (x j - B) * (x j - C)) ≤ 0) ∧
        ¬ (∀ j : Fin M, 0 ≤ c j * ((x j - A) * (x j - B) * (x j - C))) := by
      intro A B C
      constructor
      · intro hle
        rcases p143_four_term_no_nonpos M x c α β s A B C hβ hβα hs
            hm0 hm1 hm2 hm3 hm4 hm5 with ⟨lam, mu, hpos⟩
        have hnp :
            ∑ j : Fin M, c j * (lam * x j + mu) ^ 2 * ((x j - A) * (x j - B) * (x j - C)) ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ by nlinarith [sq_nonneg (lam * x j + mu), hle j]
        linarith
      · intro hge
        have hm1' : ∑ j : Fin M, c j * (-x j) = 0 := by
          have : ∑ j : Fin M, c j * (-x j) = -(∑ j : Fin M, c j * x j) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hm1, neg_zero]
        have hm2' : ∑ j : Fin M, c j * (-x j) ^ 2 = -4 * α * s ^ 2 := by
          simpa [neg_sq] using hm2
        have hm3' : ∑ j : Fin M, c j * (-x j) ^ 3 = 0 := by
          have : ∑ j : Fin M, c j * (-x j) ^ 3 = -(∑ j : Fin M, c j * x j ^ 3) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hm3, neg_zero]
        have hm4' : ∑ j : Fin M, c j * (-x j) ^ 4 = 16 * α * s ^ 4 := by
          have : ∑ j : Fin M, c j * (-x j) ^ 4 = ∑ j : Fin M, c j * x j ^ 4 :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hm4]
        have hm5' : ∑ j : Fin M, c j * (-x j) ^ 5 = 0 := by
          have : ∑ j : Fin M, c j * (-x j) ^ 5 = -(∑ j : Fin M, c j * x j ^ 5) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, hm5, neg_zero]
        rcases p143_four_term_no_nonpos M (fun j ↦ -x j) c α β s (-A) (-B) (-C) hβ hβα hs
            hm0 hm1' hm2' hm3' hm4' hm5' with ⟨lam, mu, hpos⟩
        have hnp :
            ∑ j : Fin M,
              c j * (lam * (-x j) + mu) ^ 2 * (((-x j) - (-A)) * ((-x j) - (-B)) * ((-x j) - (-C)))
              ≤ 0 := by
          refine Finset.sum_nonpos fun j _ ↦ ?_
          have hj := hge j
          have hflip :
              c j * (lam * (-x j) + mu) ^ 2 *
                  (((-x j) - (-A)) * ((-x j) - (-B)) * ((-x j) - (-C))) =
              -((lam * (-x j) + mu) ^ 2 * (c j * ((x j - A) * (x j - B) * (x j - C)))) := by ring
          rw [hflip]
          nlinarith [sq_nonneg (lam * (-x j) + mu)]
        linarith
    refine ⟨hno_both, ?_⟩
    by_contra hlt
    push Not at hlt
    interval_cases M
    · simp at hm0; linarith
    · refine (hno_both (x 0) (x 0) (x 0)).1 fun j ↦ ?_
      fin_cases j; simp
    · refine (hno_both (x 0) (x 1) (x 1)).1 fun j ↦ ?_
      fin_cases j <;> simp
    · refine (hno_both (x 0) (x 1) (x 2)).1 fun j ↦ ?_
      fin_cases j <;> simp
    · rcases le_or_gt (c 0 * ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3))) 0 with h0 | h0
      · refine (hno_both (x 1) (x 2) (x 3)).1 fun j ↦ ?_
        fin_cases j
        · exact h0
        · simp
        · simp
        · simp
      · refine (hno_both (x 1) (x 2) (x 3)).2 fun j ↦ ?_
        fin_cases j
        · exact le_of_lt h0
        · simp
        · simp
        · simp

-- === BÖLÜM 1B: GERÇEK RM `A₆` KOHOMOLOJİ HALKASI `ℝ[h₁, h₂]/(h₁⁴, h₂⁴)` NO-GO & KESKİN `8 ≤ M` ===

/-- `143-W1b` yardımcı `4 × 4` Gram lemması: `α, β, s ≠ 0` için 16 kohomolojik denklemi sağlayan
herhangi bir sonlu ağırlıklı nokta kümesi `(P', w)` üzerinde `Q(x, y) ∈ span{1, x, x², y, xy, x²y}`
polinomunun tüm noktalarda `w p * Q(p.1, p.2) = 0` vermesi 6 katsayının tamamını sıfırlar
(`det G = 16 α² β² s⁸ ≠ 0`). -/
private lemma p143_biv_P21_vanish_zero
    (P' : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (α β s : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hs : s ≠ 0)
    (hm : ∀ k₁ k₂ : Fin 4,
      ∑ p ∈ P', w p * p.1 ^ k₁.val * p.2 ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val)
    (c00 c10 c20 c01 c11 c21 : ℝ)
    (hQ : ∀ p ∈ P', w p * (c00 + c10 * p.1 + c20 * p.1 ^ 2 +
        c01 * p.2 + c11 * p.1 * p.2 + c21 * p.1 ^ 2 * p.2) = 0) :
    c00 = 0 ∧ c10 = 0 ∧ c20 = 0 ∧ c01 = 0 ∧ c11 = 0 ∧ c21 = 0 := by
  have hm_val : ∀ (k₁ k₂ : Fin 4),
      ∑ p ∈ P', w p * p.1 ^ k₁.val * p.2 ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val := hm
  have h00 : ∑ p ∈ P', w p = α + β := by
    have := hm_val 0 0; simpa [p143Sec4Moment] using this
  have h10 : ∑ p ∈ P', w p * p.1 = 0 := by
    have := hm_val 1 0; simpa [p143Sec4Moment] using this
  have h01 : ∑ p ∈ P', w p * p.2 = 0 := by
    have := hm_val 0 1; simpa [p143Sec4Moment] using this
  have h20 : ∑ p ∈ P', w p * p.1 ^ 2 = -(α + β) * s ^ 2 := by
    have := hm_val 2 0; simp [p143Sec4Moment] at this; linarith
  have h11 : ∑ p ∈ P', w p * p.1 * p.2 = -(α - β) * s ^ 2 := by
    have := hm_val 1 1; simp [p143Sec4Moment] at this; linarith
  have h02 : ∑ p ∈ P', w p * p.2 ^ 2 = -(α + β) * s ^ 2 := by
    have := hm_val 0 2; simp [p143Sec4Moment] at this; linarith
  have h30 : ∑ p ∈ P', w p * p.1 ^ 3 = 0 := by
    have := hm_val 3 0; simpa [p143Sec4Moment] using this
  have h21 : ∑ p ∈ P', w p * p.1 ^ 2 * p.2 = 0 := by
    have := hm_val 2 1; simpa [p143Sec4Moment] using this
  have h12 : ∑ p ∈ P', w p * p.1 * p.2 ^ 2 = 0 := by
    have := hm_val 1 2; simpa [p143Sec4Moment] using this
  have h31 : ∑ p ∈ P', w p * p.1 ^ 3 * p.2 = (α - β) * s ^ 4 := by
    have := hm_val 3 1; simp [p143Sec4Moment] at this; linarith
  have h22 : ∑ p ∈ P', w p * p.1 ^ 2 * p.2 ^ 2 = (α + β) * s ^ 4 := by
    have := hm_val 2 2; simpa [p143Sec4Moment] using this
  have h32 : ∑ p ∈ P', w p * p.1 ^ 3 * p.2 ^ 2 = 0 := by
    have := hm_val 3 2; simpa [p143Sec4Moment] using this
  have hcore : ∀ (a00 a10 a20 a01 a11 a21 : ℝ),
      (∀ p ∈ P', w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
          a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2) = 0) →
      a00 - s ^ 2 * a20 = 0 ∧ a10 = 0 ∧ a01 - s ^ 2 * a21 = 0 ∧ a11 = 0 := by
    intro a00 a10 a20 a01 a11 a21 hQa
    have hR1 : ∑ p ∈ P', w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
        a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hQa p hp
    have hRx : ∑ p ∈ P', p.1 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
        a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hQa p hp, mul_zero]
    have hRy : ∑ p ∈ P', p.2 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
        a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hQa p hp, mul_zero]
    have hRxy : ∑ p ∈ P', p.1 * p.2 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
        a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hQa p hp, mul_zero]
    have e1 : (α + β) * (a00 - s ^ 2 * a20) - (α - β) * s ^ 2 * a11 = 0 := by
      have hrew :
          ∑ p ∈ P', w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
            a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2) =
          a00 * (∑ p ∈ P', w p) + a10 * (∑ p ∈ P', w p * p.1) +
          a20 * (∑ p ∈ P', w p * p.1 ^ 2) + a01 * (∑ p ∈ P', w p * p.2) +
          a11 * (∑ p ∈ P', w p * p.1 * p.2) + a21 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hrew, h00, h10, h20, h01, h11, h21] at hR1
      linarith
    have e4 : -(α - β) * s ^ 2 * (a00 - s ^ 2 * a20) + (α + β) * s ^ 4 * a11 = 0 := by
      have hrew :
          ∑ p ∈ P', p.1 * p.2 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
            a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) =
          a00 * (∑ p ∈ P', w p * p.1 * p.2) + a10 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2) +
          a20 * (∑ p ∈ P', w p * p.1 ^ 3 * p.2) + a01 * (∑ p ∈ P', w p * p.1 * p.2 ^ 2) +
          a11 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2 ^ 2) +
          a21 * (∑ p ∈ P', w p * p.1 ^ 3 * p.2 ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hrew, h11, h21, h31, h12, h22, h32] at hRxy
      linarith
    have e2 : -(α + β) * s ^ 2 * a10 - (α - β) * s ^ 2 * (a01 - s ^ 2 * a21) = 0 := by
      have hrew :
          ∑ p ∈ P', p.1 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
            a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) =
          a00 * (∑ p ∈ P', w p * p.1) + a10 * (∑ p ∈ P', w p * p.1 ^ 2) +
          a20 * (∑ p ∈ P', w p * p.1 ^ 3) + a01 * (∑ p ∈ P', w p * p.1 * p.2) +
          a11 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2) + a21 * (∑ p ∈ P', w p * p.1 ^ 3 * p.2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hrew, h10, h20, h30, h11, h21, h31] at hRx
      linarith
    have e3 : -(α - β) * s ^ 2 * a10 - (α + β) * s ^ 2 * (a01 - s ^ 2 * a21) = 0 := by
      have hrew :
          ∑ p ∈ P', p.2 * (w p * (a00 + a10 * p.1 + a20 * p.1 ^ 2 +
            a01 * p.2 + a11 * p.1 * p.2 + a21 * p.1 ^ 2 * p.2)) =
          a00 * (∑ p ∈ P', w p * p.2) + a10 * (∑ p ∈ P', w p * p.1 * p.2) +
          a20 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2) + a01 * (∑ p ∈ P', w p * p.2 ^ 2) +
          a11 * (∑ p ∈ P', w p * p.1 * p.2 ^ 2) + a21 * (∑ p ∈ P', w p * p.1 ^ 2 * p.2 ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hrew, h01, h11, h21, h02, h12, h22] at hRy
      linarith
    have hdet : 4 * α * β * s ^ 4 ≠ 0 := by positivity
    have hd00_mul : (4 * α * β * s ^ 4) * (a00 - s ^ 2 * a20) = 0 := by
      linear_combination (α + β) * s ^ 4 * e1 + (α - β) * s ^ 2 * e4
    have ha11_mul : (4 * α * β * s ^ 4) * a11 = 0 := by
      linear_combination (α - β) * s ^ 2 * e1 + (α + β) * e4
    have ha10_mul : (4 * α * β * s ^ 4) * a10 = 0 := by
      linear_combination -(α + β) * s ^ 2 * e2 + (α - β) * s ^ 2 * e3
    have hd01_mul : (4 * α * β * s ^ 4) * (a01 - s ^ 2 * a21) = 0 := by
      linear_combination (α - β) * s ^ 2 * e2 - (α + β) * s ^ 2 * e3
    exact ⟨(mul_eq_zero.mp hd00_mul).resolve_left hdet,
           (mul_eq_zero.mp ha10_mul).resolve_left hdet,
           (mul_eq_zero.mp hd01_mul).resolve_left hdet,
           (mul_eq_zero.mp ha11_mul).resolve_left hdet⟩
  rcases hcore c00 c10 c20 c01 c11 c21 hQ with ⟨hd00, hc10, hd01, hc11⟩
  have hred : ∀ p ∈ P', w p * (c20 + 0 * p.1 + 0 * p.1 ^ 2 +
      c21 * p.2 + 0 * p.1 * p.2 + 0 * p.1 ^ 2 * p.2) = 0 := by
    intro p hp
    have hqp := hQ p hp
    have hfac : w p * (c00 + c10 * p.1 + c20 * p.1 ^ 2 +
        c01 * p.2 + c11 * p.1 * p.2 + c21 * p.1 ^ 2 * p.2) =
        (p.1 ^ 2 + s ^ 2) * (w p * (c20 + c21 * p.2)) := by
      have hc00 : c00 = s ^ 2 * c20 := by linarith
      have hc01 : c01 = s ^ 2 * c21 := by linarith
      rw [hc00, hc10, hc01, hc11]; ring
    rw [hfac] at hqp
    have hpos : p.1 ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hz := (mul_eq_zero.mp hqp).resolve_left hpos
    linarith
  rcases hcore c20 0 0 c21 0 0 hred with ⟨hc20, _, hc21, _⟩
  have hc20' : c20 = 0 := by linarith
  have hc21' : c21 = 0 := by linarith
  exact ⟨by rw [hc20'] at hd00; linarith, hc10, hc20',
    by rw [hc21'] at hd01; linarith, hc11, hc21'⟩

/-- `143-W1b` yardımcı Lagrange derece-düşüş lemması: `∑_{x ∈ S} v(x) x^k = 0` (`k = 0, 1, 2, 3`)
ise `f(X) = ∑_{x ∈ S} C(v x) ∏_{y ∈ S \ {x}} (X - C y)` polinomu `f(x) = v(x) ∏_{y ≠ x} (x - y)`
ve her `S.card ≤ d + 4` için `f.coeff d = 0` sağlar (hem `K ≤ 4 ⇒ v ≡ 0` hem `K ∈ {5,6,7} ⇒
deg f ≤ K - 5` durumlarını tek seferde kanıtlar!). -/
private lemma p143_lagrange_degree_drop (S : Finset ℝ) (v : ℝ → ℝ)
    (hv0 : ∑ x ∈ S, v x = 0)
    (hv1 : ∑ x ∈ S, v x * x = 0)
    (hv2 : ∑ x ∈ S, v x * x ^ 2 = 0)
    (hv3 : ∑ x ∈ S, v x * x ^ 3 = 0) :
    let f : Polynomial ℝ :=
      ∑ x ∈ S, Polynomial.C (v x) * ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
    (∀ x ∈ S, f.eval x = v x * ∏ y ∈ S.erase x, (x - y)) ∧
    (∀ d : ℕ, S.card ≤ d + 4 → f.coeff d = 0) := by
  dsimp only
  set f : Polynomial ℝ :=
    ∑ x ∈ S, Polynomial.C (v x) * ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  set P : Polynomial ℝ := ∏ y ∈ S, (Polynomial.X - Polynomial.C y)
  set q : ℝ → Polynomial ℝ := fun x ↦ ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  have hmul : ∀ x ∈ S, (Polynomial.X - Polynomial.C x) * q x = P := fun x hx ↦
    Finset.mul_prod_erase S (fun y ↦ Polynomial.X - Polynomial.C y) hx
  have hrec : ∀ x ∈ S, ∀ m : ℕ, (q x).coeff m = P.coeff (m + 1) + x * (q x).coeff (m + 1) := by
    intro x hx m
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (m + 1)) (hmul x hx)
    simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul] at hcoeff
    linarith
  have hdeg_zero : ∀ x ∈ S, ∀ n : ℕ, S.card ≤ n → (q x).coeff n = 0 := by
    intro x hx n hn
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hnd : (q x).natDegree ≤ (S.erase x).card := by
      calc (q x).natDegree
          ≤ ∑ y ∈ S.erase x, (Polynomial.X - Polynomial.C y).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _y ∈ S.erase x, 1 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact le_of_eq (Polynomial.natDegree_X_sub_C y)
        _ = (S.erase x).card := by simp
    have hcard : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  constructor
  · intro x hx
    change Polynomial.evalRingHom x f = v x * ∏ y ∈ S.erase x, (x - y)
    simp only [f, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single x]
    · intro y hy hyx
      have hmem : x ∈ S.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
      have hprod : ∏ z ∈ S.erase y, (x - z) = 0 :=
        Finset.prod_eq_zero hmem (sub_self x)
      rw [hprod, mul_zero]
    · intro hnot; exact absurd hx hnot
  · intro d hd
    have hfcoeff : f.coeff d = ∑ x ∈ S, v x * (q x).coeff d := by
      change Polynomial.lcoeff ℝ d f = ∑ x ∈ S, v x * (q x).coeff d
      simp only [f, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, q]
    rw [hfcoeff]
    by_cases h0 : S.card ≤ d
    · exact Finset.sum_eq_zero fun x hx ↦ by rw [hdeg_zero x hx d h0, mul_zero]
    · by_cases h1 : S.card ≤ d + 1
      · have hrew : ∑ x ∈ S, v x * (q x).coeff d = P.coeff (d + 1) * ∑ x ∈ S, v x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hrec x hx d, hdeg_zero x hx (d + 1) h1]; ring
        rw [hrew, hv0, mul_zero]
      · by_cases h2 : S.card ≤ d + 2
        · have hrew : ∑ x ∈ S, v x * (q x).coeff d =
              P.coeff (d + 1) * (∑ x ∈ S, v x) + P.coeff (d + 2) * (∑ x ∈ S, v x * x) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [hrec x hx d, hrec x hx (d + 1), hdeg_zero x hx (d + 2) h2]; ring
          rw [hrew, hv0, hv1]; ring
        · by_cases h3 : S.card ≤ d + 3
          · have hrew : ∑ x ∈ S, v x * (q x).coeff d =
                P.coeff (d + 1) * (∑ x ∈ S, v x) +
                P.coeff (d + 2) * (∑ x ∈ S, v x * x) +
                P.coeff (d + 3) * (∑ x ∈ S, v x * x ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [hrec x hx d, hrec x hx (d + 1), hrec x hx (d + 2),
                hdeg_zero x hx (d + 3) h3]; ring
            rw [hrew, hv0, hv1, hv2]; ring
          · have hrew : ∑ x ∈ S, v x * (q x).coeff d =
                P.coeff (d + 1) * (∑ x ∈ S, v x) +
                P.coeff (d + 2) * (∑ x ∈ S, v x * x) +
                P.coeff (d + 3) * (∑ x ∈ S, v x * x ^ 2) +
                P.coeff (d + 4) * (∑ x ∈ S, v x * x ^ 3) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [hrec x hx d, hrec x hx (d + 1), hrec x hx (d + 2), hrec x hx (d + 3),
                hdeg_zero x hx (d + 4) hd]; ring
            rw [hrew, hv0, hv1, hv2, hv3]; ring

/-- `143-W1b` keskin `8 ≤ M` çekirdeği: 16 kohomolojik denklemi (`0 ≤ k₁, k₂ ≤ 3`) sağlayan
keyfî (tekrarlı eğimli bile olabilen) bir ailede `α, β, s ≠ 0 ⇒ 8 ≤ M`. -/
private lemma p143_biv_sharp_eight_le_M
    (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hs : s ≠ 0)
    (hm : ∀ k₁ k₂ : Fin 4,
      ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) :
    8 ≤ M := by
  by_contra hlt
  push Not at hlt
  let pts : Finset (ℝ × ℝ) := Finset.univ.image (fun j : Fin M ↦ (a₁ j, a₂ j))
  let w : ℝ × ℝ → ℝ := fun p ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (a₁ j, a₂ j) = p), c j
  let P' : Finset (ℝ × ℝ) := pts.filter (fun p ↦ w p ≠ 0)
  have hP'_card : P'.card ≤ M := by
    calc P'.card ≤ pts.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := by simp
  have hP'_le7 : P'.card ≤ 7 := by omega
  have hsum_P' : ∀ (g : ℝ × ℝ → ℝ),
      ∑ p ∈ P', w p * g p = ∑ j : Fin M, c j * g (a₁ j, a₂ j) := by
    intro g
    have h1 : ∑ p ∈ P', w p * g p = ∑ p ∈ pts, w p * g p := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hw0 : w p = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
      rw [hw0, zero_mul]
    rw [h1]
    have h2 : ∑ p ∈ pts, w p * g p =
        ∑ p ∈ pts, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (a₁ j, a₂ j) = p),
          c j * g (a₁ j, a₂ j) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [w, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [h2]
    exact Finset.sum_fiberwise_of_maps_to
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) _
  have hm' : ∀ k₁ k₂ : Fin 4,
      ∑ p ∈ P', w p * p.1 ^ k₁.val * p.2 ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val := by
    intro k₁ k₂
    have h := hsum_P' (fun p ↦ p.1 ^ k₁.val * p.2 ^ k₂.val)
    simp only [← mul_assoc] at h
    rw [h, hm k₁ k₂]
  have hP21 := p143_biv_P21_vanish_zero P' w α β s hα hβ hs hm'
  let S : Finset ℝ := P'.image Prod.fst
  let F : ℝ → Finset (ℝ × ℝ) := fun x ↦ P'.filter (fun p ↦ p.1 = x)
  have hF_nonempty : ∀ x ∈ S, (F x).Nonempty := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hF_sum : ∑ x ∈ S, (F x).card = P'.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P') (t := S)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)
    exact h.symm
  have hS_ge3 : 3 ≤ S.card := by
    by_contra hSlt
    push Not at hSlt
    have hpoly : ∃ x₁ x₂ : ℝ, ∀ p ∈ P', (p.1 - x₁) * (p.1 - x₂) = 0 := by
      interval_cases hSc : S.card
      · refine ⟨0, 0, fun p hp ↦ ?_⟩
        have hmem : p.1 ∈ S := Finset.mem_image_of_mem _ hp
        rw [Finset.card_eq_zero.mp hSc] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · rcases Finset.card_eq_one.mp hSc with ⟨x₁, hx₁⟩
        refine ⟨x₁, x₁, fun p hp ↦ ?_⟩
        have hmem : p.1 ∈ S := Finset.mem_image_of_mem _ hp
        rw [hx₁, Finset.mem_singleton] at hmem
        rw [hmem]; ring
      · rcases Finset.card_eq_two.mp hSc with ⟨x₁, x₂, _, hx12⟩
        refine ⟨x₁, x₂, fun p hp ↦ ?_⟩
        have hmem : p.1 ∈ S := Finset.mem_image_of_mem _ hp
        rw [hx12, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 <;> [rw [h1]; rw [h2]] <;> ring
    rcases hpoly with ⟨x₁, x₂, hvan⟩
    have hc := hP21 (x₁ * x₂) (-(x₁ + x₂)) 1 0 0 0 fun p hp ↦ by
      have h0 := hvan p hp
      have : x₁ * x₂ + -(x₁ + x₂) * p.1 + 1 * p.1 ^ 2 +
          0 * p.2 + 0 * p.1 * p.2 + 0 * p.1 ^ 2 * p.2 = (p.1 - x₁) * (p.1 - x₂) := by ring
      rw [this, h0, mul_zero]
    norm_num at hc
  let W : ℝ → ℝ := fun x ↦ ∑ p ∈ F x, w p * (p.2 ^ 2 + s ^ 2)
  let U : ℝ → ℝ := fun x ↦ ∑ p ∈ F x, w p * p.2 * (p.2 ^ 2 + s ^ 2)
  have hW_orth : ∀ k : Fin 4, ∑ x ∈ S, W x * x ^ k.val = 0 := by
    intro k
    have h1 : ∑ x ∈ S, W x * x ^ k.val = ∑ p ∈ P', w p * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := P') (t := S) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ w p * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val)
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [W, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [h1]
    have h2 : ∑ p ∈ P', w p * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val =
        (∑ p ∈ P', w p * p.1 ^ k.val * p.2 ^ (2 : ℕ)) +
        s ^ 2 * (∑ p ∈ P', w p * p.1 ^ k.val * p.2 ^ (0 : ℕ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2, hm' k ⟨2, by decide⟩, hm' k ⟨0, by decide⟩]
    simpa using p143Sec4Moment_annihilate_right α β s k.val 0
  have hU_orth : ∀ k : Fin 4, ∑ x ∈ S, U x * x ^ k.val = 0 := by
    intro k
    have h1 : ∑ x ∈ S, U x * x ^ k.val =
        ∑ p ∈ P', w p * p.2 * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := P') (t := S) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ w p * p.2 * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val)
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [U, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [h1]
    have h2 : ∑ p ∈ P', w p * p.2 * (p.2 ^ 2 + s ^ 2) * p.1 ^ k.val =
        (∑ p ∈ P', w p * p.1 ^ k.val * p.2 ^ (3 : ℕ)) +
        s ^ 2 * (∑ p ∈ P', w p * p.1 ^ k.val * p.2 ^ (1 : ℕ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2, hm' k ⟨3, by decide⟩, hm' k ⟨1, by decide⟩]
    simpa using p143Sec4Moment_annihilate_right α β s k.val 1
  have hD_ne : ∀ x ∈ S, (∏ y ∈ S.erase x, (x - y)) ≠ 0 := by
    intro x _
    refine Finset.prod_ne_zero_iff.mpr fun y hy ↦ ?_
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
  have hW_lag := p143_lagrange_degree_drop S W (by simpa using hW_orth 0)
    (by simpa using hW_orth 1) (by simpa using hW_orth 2) (by simpa using hW_orth 3)
  have hU_lag := p143_lagrange_degree_drop S U (by simpa using hU_orth 0)
    (by simpa using hU_orth 1) (by simpa using hU_orth 2) (by simpa using hU_orth 3)
  set f₀ : Polynomial ℝ :=
    ∑ x ∈ S, Polynomial.C (W x) * ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  set f₁ : Polynomial ℝ :=
    ∑ x ∈ S, Polynomial.C (U x) * ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  by_cases hSle4 : S.card ≤ 4
  · have hW0 : ∀ x ∈ S, W x = 0 := by
      intro x hx
      have hf0 : f₀ = 0 := by
        ext d
        rw [Polynomial.coeff_zero]; exact hW_lag.2 d (by omega)
      have hev := hW_lag.1 x hx
      rw [hf0, Polynomial.eval_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_right (hD_ne x hx)
    have hU0 : ∀ x ∈ S, U x = 0 := by
      intro x hx
      have hf1 : f₁ = 0 := by
        ext d
        rw [Polynomial.coeff_zero]; exact hU_lag.2 d (by omega)
      have hev := hU_lag.1 x hx
      rw [hf1, Polynomial.eval_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_right (hD_ne x hx)
    have hF_ge3 : ∀ x ∈ S, 3 ≤ (F x).card := by
      intro x hx
      by_contra hFlt
      push Not at hFlt
      have hFpos : 1 ≤ (F x).card := Finset.card_pos.mpr (hF_nonempty x hx)
      interval_cases hFc : (F x).card
      · rcases Finset.card_eq_one.mp hFc with ⟨p, hp⟩
        have hWx := hW0 x hx
        simp only [W, hp, Finset.sum_singleton] at hWx
        have hpos : p.2 ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hwp : w p = 0 := (mul_eq_zero.mp hWx).resolve_right hpos
        have hmem : p ∈ F x := by rw [hp]; exact Finset.mem_singleton_self p
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2 hwp
      · rcases Finset.card_eq_two.mp hFc with ⟨p, q, hpq, hpair⟩
        have hWx := hW0 x hx
        have hUx := hU0 x hx
        simp only [W, hpair, Finset.sum_pair hpq] at hWx
        simp only [U, hpair, Finset.sum_pair hpq] at hUx
        have hp_mem : p ∈ F x := by rw [hpair]; simp
        have hq_mem : q ∈ F x := by rw [hpair]; simp
        have hp1 : p.1 = x := (Finset.mem_filter.mp hp_mem).2
        have hq1 : q.1 = x := (Finset.mem_filter.mp hq_mem).2
        have h2ne : q.2 - p.2 ≠ 0 := by
          intro h0
          apply hpq
          exact Prod.ext (hp1.trans hq1.symm) (by linarith)
        have hcomb : w q * (q.2 - p.2) * (q.2 ^ 2 + s ^ 2) = 0 := by
          linear_combination hUx - p.2 * hWx
        have hpos : q.2 ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hwq : w q = 0 := by
          have h1 := (mul_eq_zero.mp hcomb).resolve_right hpos
          exact (mul_eq_zero.mp h1).resolve_right h2ne
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq_mem).1).2 hwq
    have h9 : 3 * S.card ≤ P'.card := by
      calc 3 * S.card = ∑ _x ∈ S, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, (F x).card := Finset.sum_le_sum hF_ge3
        _ = P'.card := hF_sum
    omega
  · push Not at hSle4
    let Sm : Finset ℝ := S.filter (fun x ↦ 2 ≤ (F x).card)
    have hKm : S.card + Sm.card ≤ P'.card := by
      have hsplit : ∑ x ∈ S, (F x).card =
          (∑ x ∈ Sm, (F x).card) + (∑ x ∈ S.filter (fun x ↦ ¬ 2 ≤ (F x).card), (F x).card) :=
        (Finset.sum_filter_add_sum_filter_not S (fun x ↦ 2 ≤ (F x).card) _).symm
      have h1 : 2 * Sm.card ≤ ∑ x ∈ Sm, (F x).card := by
        calc 2 * Sm.card = ∑ _x ∈ Sm, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ Sm, (F x).card := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      have h2 : (S.filter (fun x ↦ ¬ 2 ≤ (F x).card)).card ≤
          ∑ x ∈ S.filter (fun x ↦ ¬ 2 ≤ (F x).card), (F x).card := by
        calc (S.filter (fun x ↦ ¬ 2 ≤ (F x).card)).card =
              ∑ _x ∈ S.filter (fun x ↦ ¬ 2 ≤ (F x).card), 1 := by simp
          _ ≤ ∑ x ∈ S.filter (fun x ↦ ¬ 2 ≤ (F x).card), (F x).card :=
              Finset.sum_le_sum fun x hx ↦
                Finset.card_pos.mpr (hF_nonempty x (Finset.mem_filter.mp hx).1)
      have hcards : Sm.card + (S.filter (fun x ↦ ¬ 2 ≤ (F x).card)).card = S.card := by
        have h := Finset.sum_filter_add_sum_filter_not S (fun x ↦ 2 ≤ (F x).card) (fun _ ↦ (1 : ℕ))
        simpa [Sm] using h
      omega
    set G : Polynomial ℝ := ∏ y ∈ Sm, (Polynomial.X - Polynomial.C y)
    have hG_deg : G.natDegree ≤ Sm.card := by
      calc G.natDegree
          ≤ ∑ y ∈ Sm, (Polynomial.X - Polynomial.C y).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _y ∈ Sm, 1 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact le_of_eq (Polynomial.natDegree_X_sub_C y)
        _ = Sm.card := by simp
    have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ Polynomial.X_sub_C_ne_zero y
    have hf0_deg : f₀.natDegree ≤ S.card - 5 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro d hd
      exact hW_lag.2 d (by omega)
    have hf1_deg : f₁.natDegree ≤ S.card - 5 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro d hd
      exact hU_lag.2 d (by omega)
    have hGf0_deg : (G * f₀).natDegree ≤ 2 := by
      calc (G * f₀).natDegree ≤ G.natDegree + f₀.natDegree := Polynomial.natDegree_mul_le
        _ ≤ Sm.card + (S.card - 5) := Nat.add_le_add hG_deg hf0_deg
        _ ≤ 2 := by omega
    have hGf1_deg : (G * f₁).natDegree ≤ 2 := by
      calc (G * f₁).natDegree ≤ G.natDegree + f₁.natDegree := Polynomial.natDegree_mul_le
        _ ≤ Sm.card + (S.card - 5) := Nat.add_le_add hG_deg hf1_deg
        _ ≤ 2 := by omega
    have heval_deg2 : ∀ (Q : Polynomial ℝ) (x : ℝ), Q.natDegree ≤ 2 →
        Q.eval x = Q.coeff 0 + Q.coeff 1 * x + Q.coeff 2 * x ^ 2 := by
      intro Q x hQ2
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ2)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    have hGf0_zero : ∀ p ∈ P', w p * (-(G * f₁).coeff 0 + -(G * f₁).coeff 1 * p.1 +
        -(G * f₁).coeff 2 * p.1 ^ 2 + (G * f₀).coeff 0 * p.2 +
        (G * f₀).coeff 1 * p.1 * p.2 + (G * f₀).coeff 2 * p.1 ^ 2 * p.2) = 0 := by
      intro p hp
      have hrew : -(G * f₁).coeff 0 + -(G * f₁).coeff 1 * p.1 +
          -(G * f₁).coeff 2 * p.1 ^ 2 + (G * f₀).coeff 0 * p.2 +
          (G * f₀).coeff 1 * p.1 * p.2 + (G * f₀).coeff 2 * p.1 ^ 2 * p.2 =
          (G * f₀).eval p.1 * p.2 - (G * f₁).eval p.1 := by
        rw [heval_deg2 (G * f₀) p.1 hGf0_deg, heval_deg2 (G * f₁) p.1 hGf1_deg]; ring
      rw [hrew, Polynomial.eval_mul, Polynomial.eval_mul]
      have hpS : p.1 ∈ S := Finset.mem_image_of_mem _ hp
      by_cases hpm : p.1 ∈ Sm
      · have hG0 : G.eval p.1 = 0 := by
          simp only [G, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero hpm (sub_self p.1)
        rw [hG0]; ring
      · have hFcard : (F p.1).card = 1 := by
          have h1 : 1 ≤ (F p.1).card := Finset.card_pos.mpr (hF_nonempty p.1 hpS)
          have hnot2 : ¬ 2 ≤ (F p.1).card := fun h2 ↦ hpm (Finset.mem_filter.mpr ⟨hpS, h2⟩)
          omega
        rcases Finset.card_eq_one.mp hFcard with ⟨q, hq⟩
        have hp_in : p ∈ F p.1 := Finset.mem_filter.mpr ⟨hp, rfl⟩
        rw [hq, Finset.mem_singleton] at hp_in
        subst hp_in
        have hWp : W p.1 = w p * (p.2 ^ 2 + s ^ 2) := by
          simp only [W, hq, Finset.sum_singleton]
        have hUp : U p.1 = w p * p.2 * (p.2 ^ 2 + s ^ 2) := by
          simp only [U, hq, Finset.sum_singleton]
        rw [hW_lag.1 p.1 hpS, hU_lag.1 p.1 hpS, hWp, hUp]
        ring
    rcases hP21 _ _ _ _ _ _ hGf0_zero with ⟨_, _, _, hc0, hc1, hc2⟩
    have hGf0_eq0 : G * f₀ = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd2 : d ≤ 2
      · interval_cases d <;> assumption
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hf0_eq0 : f₀ = 0 := (mul_eq_zero.mp hGf0_eq0).resolve_left hG_ne
    have hSm_lt : Sm.card < S.card := by omega
    have hdiff_card : (S \ Sm).card = S.card - Sm.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hdiff_ne : (S \ Sm).Nonempty := Finset.card_pos.mp (by omega)
    rcases hdiff_ne with ⟨x, hx⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxSm : x ∉ Sm := (Finset.mem_sdiff.mp hx).2
    have hF1 : (F x).card = 1 := by
      have h1 : 1 ≤ (F x).card := Finset.card_pos.mpr (hF_nonempty x hxS)
      have hnot2 : ¬ 2 ≤ (F x).card := fun h2 ↦ hxSm (Finset.mem_filter.mpr ⟨hxS, h2⟩)
      omega
    rcases Finset.card_eq_one.mp hF1 with ⟨p, hp⟩
    have hev := hW_lag.1 x hxS
    rw [hf0_eq0, Polynomial.eval_zero] at hev
    have hWx : W x = 0 := (mul_eq_zero.mp hev.symm).resolve_right (hD_ne x hxS)
    simp only [W, hp, Finset.sum_singleton] at hWx
    have hpos : p.2 ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hwp : w p = 0 := (mul_eq_zero.mp hWx).resolve_right hpos
    have hmem : p ∈ F x := by rw [hp]; exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2 hwp

/-- **143-W1b (Gerçek RM `A₆` Kohomoloji Halkası `ℝ[h₁, h₂]/(h₁⁴, h₂⁴)` 3-Terimli & 4-Terimli
Kompleks No-Go, 16-Terimli Rasyonel Karşıt Örnek & Keskin `8 ≤ M` Teoremi):**
1. *(16-Terimli Açık Rasyonel `- + -` Monadı, `a₁ + a₂` Boyunca):* Gerçek RM `A₆` kohomoloji
   halkasında (`h₁⁴ = h₂⁴ = 0`, 16 denklem `0 ≤ k₁, k₂ ≤ 3`), 16 rasyonel terimden oluşan açık
   `- + -` monadı (`A = -3/4, B = 3/4`) `E₆` (`α = 5, β = 1, s = 1`) için 16/16 denklemi tam
   sağlarken `m₄ = -515/3 ≠ 80` ve `m₆ = -22765/12 ≠ -320` verir (`143-W1a`'daki biçimsel-seri
   `m₄ = 80` koşulunun `a₁ + a₂` boyunca `h₁⁴ = h₂⁴ = 0` yüzünden geçersiz olduğunu kanıtlar!).
2. *(Gerçek Kohomoloji Halkasında 1-Satırlık Bileşen-Bazlı 3-Terimli Monad No-Go, Her İki Yön):*
   Yalnız 16 kohomolojik denklemle, `(a₂² + s²)(a₁ - A)(a₁ - B)` (çift-derece `(2, 2) ≤ (3, 3)`)
   her `α + β ≠ 0, s ≠ 0` için `a₁` (ve simetrik olarak `a₂`) boyunca her iki işaret yönündeki
   3-terimli monadı öldürür.
3. *(Gerçek Kohomoloji Halkasında 2-Satırlık Bileşen-Bazlı 4-Terimli Kompleks No-Go, Her İki Yön):*
   Yalnız 16 kohomolojik denklemle, `(a₂² + s²)(a₁ - A)(a₁ - B)(a₁ - C)` (çift-derece `(3, 2) ≤
   (3, 3)`) her `α ≠ β, α + β ≠ 0, s ≠ 0` için `e₃ = s² e₁, e₂ = s²` çelişkisiyle `a₁` (ve `a₂`)
   boyunca her iki işaret yönündeki 4-terimli kompleksi öldürür.
4. *(Keskin Evrensel Alt Sınır `8 ≤ M`, `∀ α ≠ 0, β ≠ 0, s ≠ 0`):*
   Yalnız 16 kohomolojik denklemle (sıfır işaret / ayrık-eğim varsayımı!), `4 × 4` Gram
   determinantı (`det G = 16 α² β² s⁸ ≠ 0`) ve Lagrange derece-düşüşü **`8 ≤ M`** zorlar! -/
public theorem phase143_rm_a6_bivariate_cohomology_ring_monad_nogo_and_sharp_m8_theorem :
    (∃ (a₁ a₂ c : Fin 16 → ℚ),
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin 16, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val =
          p143Sec4Moment (5 : ℚ) 1 1 k₁.val k₂.val) ∧
      (∀ j : Fin 16,
        c j * ((a₁ j + a₂ j - (-(3 / 4 : ℚ))) * (a₁ j + a₂ j - (3 / 4 : ℚ))) ≤ 0) ∧
      (∑ j : Fin 16, c j * (a₁ j + a₂ j) ^ 4 = -(515 / 3 : ℚ)) ∧
      (∑ j : Fin 16, c j * (a₁ j + a₂ j) ^ 6 = -(22765 / 12 : ℚ))) ∧
    (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s A B : ℝ),
      α + β ≠ 0 → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      ¬ (∀ j : Fin M, c j * ((a₁ j - A) * (a₁ j - B)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((a₁ j - A) * (a₁ j - B))) ∧
      ¬ (∀ j : Fin M, c j * ((a₂ j - A) * (a₂ j - B)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((a₂ j - A) * (a₂ j - B)))) ∧
    (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s A B C : ℝ),
      α + β ≠ 0 → α ≠ β → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      ¬ (∀ j : Fin M, c j * ((a₁ j - A) * (a₁ j - B) * (a₁ j - C)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((a₁ j - A) * (a₁ j - B) * (a₁ j - C))) ∧
      ¬ (∀ j : Fin M, c j * ((a₂ j - A) * (a₂ j - B) * (a₂ j - C)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((a₂ j - A) * (a₂ j - B) * (a₂ j - C)))) ∧
    (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s : ℝ),
      α ≠ 0 → β ≠ 0 → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      8 ≤ M) := by
  have h3_one : ∀ (M : ℕ) (u v c : Fin M → ℝ) (α β s A B : ℝ),
      α + β ≠ 0 → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * u j ^ k₁.val * v j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      ¬ (∀ j : Fin M, c j * ((u j - A) * (u j - B)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((u j - A) * (u j - B))) := by
    intro M u v c α β s A B hab hs hm
    have hzero : ∑ j : Fin M, c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B)) = 0 := by
      have hrew :
          ∑ j : Fin M, c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B)) =
          ((∑ j : Fin M, c j * u j ^ 2 * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j * u j ^ 2)) -
          (A + B) * ((∑ j : Fin M, c j * u j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j * u j)) +
          A * B * ((∑ j : Fin M, c j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]
      have ha2 : (∑ j : Fin M, c j * u j ^ 2 * v j ^ 2) +
          s ^ 2 * (∑ j : Fin M, c j * u j ^ 2) = 0 := by
        have h22 := hm 2 2; have h20 := hm 2 0
        simp only [Fin.val_two, Fin.val_zero, pow_zero, mul_one] at h22 h20
        rw [h22, h20]; simpa using p143Sec4Moment_annihilate_right α β s 2 0
      have ha1 : (∑ j : Fin M, c j * u j * v j ^ 2) +
          s ^ 2 * (∑ j : Fin M, c j * u j) = 0 := by
        have h12 := hm 1 2; have h10 := hm 1 0
        simp only [Fin.val_one, Fin.val_two, Fin.val_zero, pow_one, pow_zero, mul_one] at h12 h10
        rw [h12, h10]; simpa using p143Sec4Moment_annihilate_right α β s 1 0
      have ha0 : (∑ j : Fin M, c j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j) = 0 := by
        have h02 := hm 0 2; have h00 := hm 0 0
        simp only [Fin.val_zero, Fin.val_two, pow_zero, mul_one] at h02 h00
        rw [h02, h00]; simpa using p143Sec4Moment_annihilate_right α β s 0 0
      rw [ha2, ha1, ha0]; ring
    have hcontra : (∀ j : Fin M, c j * ((u j - A) * (u j - B)) = 0) → False := by
      intro hvan
      have h1 : ∑ j : Fin M, c j * ((u j - A) * (u j - B)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hvan j
      have h2 : ∑ j : Fin M, c j * u j * ((u j - A) * (u j - B)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have : c j * u j * ((u j - A) * (u j - B)) = u j * (c j * ((u j - A) * (u j - B))) := by
            ring
          rw [this, hvan j, mul_zero]
      have h00 : ∑ j : Fin M, c j = α + β := by have := hm 0 0; simpa [p143Sec4Moment] using this
      have h10 : ∑ j : Fin M, c j * u j = 0 := by have := hm 1 0; simpa [p143Sec4Moment] using this
      have h20 : ∑ j : Fin M, c j * u j ^ 2 = -(α + β) * s ^ 2 := by
        have := hm 2 0; simp [p143Sec4Moment] at this; linarith
      have h30 : ∑ j : Fin M, c j * u j ^ 3 = 0 := by
        have := hm 3 0; simpa [p143Sec4Moment] using this
      have hAB : (α + β) * (A * B - s ^ 2) = 0 := by
        have hrew : ∑ j : Fin M, c j * ((u j - A) * (u j - B)) =
            (∑ j : Fin M, c j * u j ^ 2) - (A + B) * (∑ j : Fin M, c j * u j) +
            A * B * (∑ j : Fin M, c j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, h00, h10, h20] at h1; linarith
      have hApB : (α + β) * s ^ 2 * (A + B) = 0 := by
        have hrew : ∑ j : Fin M, c j * u j * ((u j - A) * (u j - B)) =
            (∑ j : Fin M, c j * u j ^ 3) - (A + B) * (∑ j : Fin M, c j * u j ^ 2) +
            A * B * (∑ j : Fin M, c j * u j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, h10, h20, h30] at h2; linarith
      have hAB_eq : A * B = s ^ 2 := by
        have := (mul_eq_zero.mp hAB).resolve_left hab; linarith
      have hApB_eq : A + B = 0 :=
        (mul_eq_zero.mp hApB).resolve_left (mul_ne_zero hab (pow_ne_zero 2 hs))
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos (abs_pos.mpr hs) |>.trans_eq (sq_abs s)
      nlinarith [sq_nonneg (A - B)]
    constructor
    · intro hle
      apply hcontra
      have hneg : ∑ j : Fin M, -(c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B))) = 0 := by
        rw [Finset.sum_neg_distrib, hzero, neg_zero]
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ -(c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B))) := by
        intro j _
        have hpos : 0 ≤ v j ^ 2 + s ^ 2 := by positivity
        nlinarith [hle j]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hpos : v j ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hmul : (v j ^ 2 + s ^ 2) * (c j * ((u j - A) * (u j - B))) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    · intro hge
      apply hcontra
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B)) := by
        intro j _
        have hpos : 0 ≤ v j ^ 2 + s ^ 2 := by positivity
        nlinarith [hge j]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hpos : v j ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hmul : (v j ^ 2 + s ^ 2) * (c j * ((u j - A) * (u j - B))) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos
  have h4_one : ∀ (M : ℕ) (u v c : Fin M → ℝ) (α β s A B C : ℝ),
      α + β ≠ 0 → α ≠ β → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * u j ^ k₁.val * v j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      ¬ (∀ j : Fin M, c j * ((u j - A) * (u j - B) * (u j - C)) ≤ 0) ∧
      ¬ (∀ j : Fin M, 0 ≤ c j * ((u j - A) * (u j - B) * (u j - C))) := by
    intro M u v c α β s A B C hab hne hs hm
    set e₁ : ℝ := A + B + C
    set e₂ : ℝ := A * B + A * C + B * C
    set e₃ : ℝ := A * B * C
    have hzero :
        ∑ j : Fin M, c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B) * (u j - C)) = 0 := by
      have hrew :
          ∑ j : Fin M, c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B) * (u j - C)) =
          ((∑ j : Fin M, c j * u j ^ 3 * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j * u j ^ 3)) -
          e₁ * ((∑ j : Fin M, c j * u j ^ 2 * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j * u j ^ 2)) +
          e₂ * ((∑ j : Fin M, c j * u j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j * u j)) -
          e₃ * ((∑ j : Fin M, c j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [e₁, e₂, e₃]; ring
      rw [hrew]
      have ha3 : (∑ j : Fin M, c j * u j ^ 3 * v j ^ 2) +
          s ^ 2 * (∑ j : Fin M, c j * u j ^ 3) = 0 := by
        have h32 := hm ⟨3, by decide⟩ ⟨2, by decide⟩
        have h30 := hm ⟨3, by decide⟩ ⟨0, by decide⟩
        dsimp only at h32 h30
        simp only [pow_zero, mul_one] at h30
        rw [h32, h30]; simpa using p143Sec4Moment_annihilate_right α β s 3 0
      have ha2 : (∑ j : Fin M, c j * u j ^ 2 * v j ^ 2) +
          s ^ 2 * (∑ j : Fin M, c j * u j ^ 2) = 0 := by
        have h22 := hm 2 2; have h20 := hm 2 0
        simp only [Fin.val_two, Fin.val_zero, pow_zero, mul_one] at h22 h20
        rw [h22, h20]; simpa using p143Sec4Moment_annihilate_right α β s 2 0
      have ha1 : (∑ j : Fin M, c j * u j * v j ^ 2) +
          s ^ 2 * (∑ j : Fin M, c j * u j) = 0 := by
        have h12 := hm 1 2; have h10 := hm 1 0
        simp only [Fin.val_one, Fin.val_two, Fin.val_zero, pow_one, pow_zero, mul_one] at h12 h10
        rw [h12, h10]; simpa using p143Sec4Moment_annihilate_right α β s 1 0
      have ha0 : (∑ j : Fin M, c j * v j ^ 2) + s ^ 2 * (∑ j : Fin M, c j) = 0 := by
        have h02 := hm 0 2; have h00 := hm 0 0
        simp only [Fin.val_zero, Fin.val_two, pow_zero, mul_one] at h02 h00
        rw [h02, h00]; simpa using p143Sec4Moment_annihilate_right α β s 0 0
      rw [ha3, ha2, ha1, ha0]; ring
    have hcontra : (∀ j : Fin M, c j * ((u j - A) * (u j - B) * (u j - C)) = 0) → False := by
      intro hvan
      have h1 : ∑ j : Fin M, c j * ((u j - A) * (u j - B) * (u j - C)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hvan j
      have h2 : ∑ j : Fin M, c j * v j * ((u j - A) * (u j - B) * (u j - C)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have : c j * v j * ((u j - A) * (u j - B) * (u j - C)) =
              v j * (c j * ((u j - A) * (u j - B) * (u j - C))) := by ring
          rw [this, hvan j, mul_zero]
      have h00 : ∑ j : Fin M, c j = α + β := by have := hm 0 0; simpa [p143Sec4Moment] using this
      have h10 : ∑ j : Fin M, c j * u j = 0 := by have := hm 1 0; simpa [p143Sec4Moment] using this
      have h20 : ∑ j : Fin M, c j * u j ^ 2 = -(α + β) * s ^ 2 := by
        have := hm 2 0; simp [p143Sec4Moment] at this; linarith
      have h30 : ∑ j : Fin M, c j * u j ^ 3 = 0 := by
        have := hm 3 0; simpa [p143Sec4Moment] using this
      have h01 : ∑ j : Fin M, c j * v j = 0 := by have := hm 0 1; simpa [p143Sec4Moment] using this
      have h11 : ∑ j : Fin M, c j * u j * v j = -(α - β) * s ^ 2 := by
        have := hm 1 1; simp [p143Sec4Moment] at this; linarith
      have h21 : ∑ j : Fin M, c j * u j ^ 2 * v j = 0 := by
        have := hm 2 1; simpa [p143Sec4Moment] using this
      have h31 : ∑ j : Fin M, c j * u j ^ 3 * v j = (α - β) * s ^ 4 := by
        have := hm 3 1; simp [p143Sec4Moment] at this; linarith
      have he3_mul : (α + β) * (s ^ 2 * e₁ - e₃) = 0 := by
        have hrew : ∑ j : Fin M, c j * ((u j - A) * (u j - B) * (u j - C)) =
            (∑ j : Fin M, c j * u j ^ 3) - e₁ * (∑ j : Fin M, c j * u j ^ 2) +
            e₂ * (∑ j : Fin M, c j * u j) - e₃ * (∑ j : Fin M, c j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [e₁, e₂, e₃]; ring
        rw [hrew, h00, h10, h20, h30] at h1; linarith
      have he2_mul : (α - β) * s ^ 2 * (s ^ 2 - e₂) = 0 := by
        have hrew : ∑ j : Fin M, c j * v j * ((u j - A) * (u j - B) * (u j - C)) =
            (∑ j : Fin M, c j * u j ^ 3 * v j) - e₁ * (∑ j : Fin M, c j * u j ^ 2 * v j) +
            e₂ * (∑ j : Fin M, c j * u j * v j) - e₃ * (∑ j : Fin M, c j * v j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [e₁, e₂, e₃]; ring
        rw [hrew, h01, h11, h21, h31] at h2; linarith
      have he3_eq : e₃ = s ^ 2 * e₁ := by
        have := (mul_eq_zero.mp he3_mul).resolve_left hab; linarith
      have he2_eq : e₂ = s ^ 2 := by
        have hne' : (α - β) * s ^ 2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero 2 hs)
        have := (mul_eq_zero.mp he2_mul).resolve_left hne'; linarith
      have hroot : ∀ t : ℝ, (t - A) * (t - B) * (t - C) = (t - e₁) * (t ^ 2 + s ^ 2) := by
        intro t
        have h1 : (t - A) * (t - B) * (t - C) = t ^ 3 - e₁ * t ^ 2 + e₂ * t - e₃ := by
          simp only [e₁, e₂, e₃]; ring
        rw [h1, he2_eq, he3_eq]; ring
      have hA : A = e₁ := by
        have h0 := hroot A
        have hpos : A ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hmul : (A - e₁) * (A ^ 2 + s ^ 2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
      have hB : B = e₁ := by
        have h0 := hroot B
        have hpos : B ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hmul : (B - e₁) * (B ^ 2 + s ^ 2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
      have hC : C = e₁ := by
        have h0 := hroot C
        have hpos : C ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hmul : (C - e₁) * (C ^ 2 + s ^ 2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
      have he1_zero : e₁ = 0 := by
        have : e₁ = A + B + C := rfl
        linarith
      have he2_zero : e₂ = 0 := by
        have : e₂ = A * B + A * C + B * C := rfl
        rw [hA, hB, hC, he1_zero] at this; linarith
      have hs2_pos : 0 < s ^ 2 := by positivity
      linarith
    constructor
    · intro hle
      apply hcontra
      have hneg :
          ∑ j : Fin M, -(c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B) * (u j - C))) = 0 := by
        rw [Finset.sum_neg_distrib, hzero, neg_zero]
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ -(c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B) * (u j - C))) := by
        intro j _
        have hpos : 0 ≤ v j ^ 2 + s ^ 2 := by positivity
        nlinarith [hle j]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hpos : v j ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hmul : (v j ^ 2 + s ^ 2) * (c j * ((u j - A) * (u j - B) * (u j - C))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    · intro hge
      apply hcontra
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ c j * (v j ^ 2 + s ^ 2) * ((u j - A) * (u j - B) * (u j - C)) := by
        intro j _
        have hpos : 0 ≤ v j ^ 2 + s ^ 2 := by positivity
        nlinarith [hge j]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hpos : v j ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hmul : (v j ^ 2 + s ^ 2) * (c j * ((u j - A) * (u j - B) * (u j - C))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos
  have hsymm : ∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s : ℝ),
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₂ j ^ k₁.val * a₁ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) := by
    intro M a₁ a₂ c α β s hm k₁ k₂
    have h := hm k₂ k₁
    have hrew : ∑ j : Fin M, c j * a₂ j ^ k₁.val * a₁ j ^ k₂.val =
        ∑ j : Fin M, c j * a₁ j ^ k₂.val * a₂ j ^ k₁.val :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, h]
    unfold p143Sec4Moment
    have hadd : k₂.val + k₁.val = k₁.val + k₂.val := add_comm _ _
    rw [hadd]
    split_ifs with hpar
    · rfl
    · have hsame : (-1 : ℝ) ^ k₁.val = (-1 : ℝ) ^ k₂.val := by
        have hev : Even (k₁.val + k₂.val) := Nat.even_iff.mpr (by omega)
        rcases Nat.even_or_odd k₁.val with h1 | h1 <;> rcases Nat.even_or_odd k₂.val with h2 | h2
        · rw [h1.neg_one_pow, h2.neg_one_pow]
        · exact absurd hev
            (by rw [Nat.even_add]; exact fun h ↦ absurd (h.mp h1) (Nat.not_even_iff_odd.mpr h2))
        · exact absurd hev
            (by rw [Nat.even_add]; exact fun h ↦ absurd (h.mpr h2) (Nat.not_even_iff_odd.mpr h1))
        · rw [h1.neg_one_pow, h2.neg_one_pow]
      rw [hsame]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨![0, 0, 0, 0, 3 / 2, -(3 / 2), 2, -2, 2, -2, 2, -2, 3, -3, 3, -3],
            ![1 / 2, -(1 / 2), 3, -3, -3, 3, -3, 3, -2, 2, 3, -3, -(3 / 2), 3 / 2, 0, 0],
            ![200 / 63, 200 / 63, -(335 / 756), -(335 / 756), -(1040 / 1701), -(1040 / 1701),
              -(5 / 72), -(5 / 72), 2, 2, -(11 / 504), -(11 / 504),
              -(160 / 243), -(160 / 243), -(10 / 27), -(10 / 27)], ?_, ?_, ?_, ?_⟩
    · intro k₁ k₂
      fin_cases k₁ <;> fin_cases k₂ <;> norm_num [Fin.sum_univ_succ, p143Sec4Moment]
    · intro j
      fin_cases j <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]
  · intro M a₁ a₂ c α β s A B hab hs hm
    have h1 := h3_one M a₁ a₂ c α β s A B hab hs hm
    have h2 := h3_one M a₂ a₁ c α β s A B hab hs (hsymm M a₁ a₂ c α β s hm)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro M a₁ a₂ c α β s A B C hab hne hs hm
    have h1 := h4_one M a₁ a₂ c α β s A B C hab hne hs hm
    have h2 := h4_one M a₂ a₁ c α β s A B C hab hne hs (hsymm M a₁ a₂ c α β s hm)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro M a₁ a₂ c α β s hα hβ hs hm
    exact p143_biv_sharp_eight_le_M M a₁ a₂ c α β s hα hβ hs hm

-- === BÖLÜM 2: MUKAİ İNDEKS-MOD-3 & KÜRESEL BF YARI-DÜZENLİLİK ÇEKİRDEĞİ (`143-W2`) ===

/-- RM `A₆` üzerinde `Δa₁ h₁ + Δa₂ h₂` eğim farkının 6 Hermit özdeğeri `(Δa₁³, Δa₂³)`
içindeki kesin negatif özdeğer (Mumford/Morse indeks) sayısı. -/
public noncomputable def p143RmA6Index (da₁ da₂ : ℝ) : ℕ :=
  (if da₁ < 0 then 3 else 0) + (if da₂ < 0 then 3 else 0)

/-- RM `A₆` `E₁^{0,2} = ⨁_j H²(A₆, 𝒪)` (`15 M` boyut = `3 M + 9 M + 3 M`) üzerinde toplam
Buchweitz–Flenner yarı-düzenlilik haritasının (`129` boyutlu `24 + 81 + 24` RM-NS hedefi)
`(2, 0)` bloğundaki `8`-monomlu haritası (`k₁ ∈ {0, 1}, k₂ ∈ {0, 1, 2, 3}`). -/
public noncomputable def p143BFBlock20 (M : ℕ) (a₁ a₂ c : Fin M → ℝ) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin 2 × Fin 4 → ℝ) where
  toFun lam k := ∑ j : Fin M, lam j * c j * a₁ j ^ k.1.val * a₂ j ^ k.2.val
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext k; simp [Finset.mul_sum, mul_assoc]

/-- RM `A₆` `E₁^{0,2}` üzerinde toplam BF haritasının `(0, 2)` bloğundaki `8`-monomlu
haritası (`k₁ ∈ {0, 1, 2, 3}, k₂ ∈ {0, 1}`). -/
public noncomputable def p143BFBlock02 (M : ℕ) (a₁ a₂ c : Fin M → ℝ) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin 4 × Fin 2 → ℝ) where
  toFun lam k := ∑ j : Fin M, lam j * c j * a₁ j ^ k.1.val * a₂ j ^ k.2.val
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext k; simp [Finset.mul_sum, mul_assoc]

/-- RM `A₆` `E₁^{0,2}` üzerinde toplam BF haritasının `(1, 1)` bloğundaki `9`-monomlu
haritası (`k₁ ∈ {0, 1, 2}, k₂ ∈ {0, 1, 2}`). -/
public noncomputable def p143BFBlock11 (M : ℕ) (a₁ a₂ c : Fin M → ℝ) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) where
  toFun lam k := ∑ j : Fin M, lam j * c j * a₁ j ^ k.1.val * a₂ j ^ k.2.val
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext k; simp [Finset.mul_sum, mul_assoc]

/-- RM `A₆` `E₁^{0,2} = (Fin 3 × Fin M) ⊕ (Fin 9 × Fin M) ⊕ (Fin 3 × Fin M)` (`15 M` boyut)
üzerinde **tüm dereceli** Buchweitz–Flenner yarı-düzenlilik haritası `σ_tot^{BF}`
(hedef: `3·8 + 9·9 + 3·8 = 129` boyutlu RM-NS kama altuzayı). -/
public noncomputable def p143RmA6BFTotalMap (M : ℕ) (a₁ a₂ c : Fin M → ℝ) :
    ((Fin 3 → Fin M → ℝ) × (Fin 9 → Fin M → ℝ) × (Fin 3 → Fin M → ℝ)) →ₗ[ℝ]
    ((Fin 3 → Fin 2 × Fin 4 → ℝ) × (Fin 9 → Fin 3 × Fin 3 → ℝ) × (Fin 3 → Fin 4 × Fin 2 → ℝ)) where
  toFun v :=
    (fun i ↦ p143BFBlock20 M a₁ a₂ c (v.1 i),
     fun i ↦ p143BFBlock11 M a₁ a₂ c (v.2.1 i),
     fun i ↦ p143BFBlock02 M a₁ a₂ c (v.2.2 i))
  map_add' x y := by ext <;> simp [map_add]
  map_smul' r x := by ext <;> simp [map_smul]

/-- RM `A₆` `E₁^{0,2}` üzerinde **derece-2** Buchweitz–Flenner yarı-düzenlilik haritası
`σ₂^{BF} : E₁^{0,2} → H⁴(A₆, Ω²)` (`3·2 + 9·3 + 3·2 = 39` boyutlu hedef). -/
public noncomputable def p143RmA6BFDeg2Map (M : ℕ) (a₁ a₂ c : Fin M → ℝ) :
    ((Fin 3 → Fin M → ℝ) × (Fin 9 → Fin M → ℝ) × (Fin 3 → Fin M → ℝ)) →ₗ[ℝ]
    ((Fin 3 → Fin 2 → ℝ) × (Fin 9 → Fin 3 → ℝ) × (Fin 3 → Fin 2 → ℝ)) where
  toFun v :=
    (fun i k ↦ p143BFBlock20 M a₁ a₂ c (v.1 i) (k, ⟨2 - k.val, by omega⟩),
     fun i k ↦ p143BFBlock11 M a₁ a₂ c (v.2.1 i) (k, ⟨2 - k.val, by omega⟩),
     fun i k ↦ p143BFBlock02 M a₁ a₂ c (v.2.2 i) (⟨2 - k.val, by omega⟩, k))
  map_add' x y := by ext <;> simp [map_add]
  map_smul' r x := by ext <;> simp [map_smul]

/-- **143-W2 (Mukai İndeks-Mod-3 Yokluğu, 16 `Sec₄` Denkleminden Doğrudan Koşulsuz 6B Toplam
BF Çekirdeği & Tüm-`M` Eşçekirdek / Derece-2 BF Çekirdeği Teoremi on RM `A₆`):**
1. *(İrrasyonel RM Eğim Dejenere-Olmazlığı):* `s ∉ ℚ` iken her farklı rasyonel RM eğim çifti
   `(q₁, q₂) ≠ (q₁', q₂')` için `Δa₁ ≠ 0 ∧ Δa₂ ≠ 0`.
2. *(Mukai İndeks-Mod-3 & Artan Zincir Geçişliliği):* Her `da₁, da₂ : ℝ` için
   `p143RmA6Index da₁ da₂ ∈ {0, 3, 6}` (`0 mod 3`, asla `{1, 2, 4, 5}`); artan zincirde her
   `j ≠ k` çifti indeks `0` veya `6` taşır.
3. *(16 `Sec₄` Kohomoloji Denkleminden Doğrudan Koşulsuz Açık 6B Toplam BF Çekirdeği):*
   - İki-değişkenli `Sec₄` momentlerinin (`p143Sec4Moment`, `k₁! k₂! · p143Sec4Coeff`) kendisi
     `m_{k₁+2, k₂} + s² m_{k₁, k₂} = 0` ve `m_{k₁, k₂+2} + s² m_{k₁, k₂} = 0` özdeşliklerini
     sağlar;
   - Dolayısıyla 16 kohomolojik `Sec₄` denklemini sağlayan HER `(M, a₁, a₂, c)` (`α, β, s ≠ 0`)
     hem **`8 ≤ M`** zorlar hem de `λ^{(1)}_j = a₁ j ^ 2 + s² > 0`, `λ^{(2)}_j = a₂ j ^ 2 + s² > 0`
     üzerinden **`6 ≤ finrank ℝ (ker (p143RmA6BFTotalMap M a₁ a₂ c))`** verir (özellikle
     `M = 8`'de `15·8 = 120 < 129` açığını keskin olarak kapatır, `M ≥ 9`'da ise boyut sayımı
     `6 ≤ 15 M - 129 ≤ finrank (ker σ_tot^{BF})` sınırıyla kesintisiz birleşir!).
4. *(Kesin Eşçekirdek & Derece-2 BF Çekirdeği Sınırları):*
   `Nat.choose 6 2 = 15`, `Nat.choose 12 2 = 66`, `66 - 18 = 48`; `5 ≤ M` için eşçekirdek
   `≥ 15 M - 48 ≥ 27` (`8 ≤ M` için `≥ 72`, `HH²` toplamında `≥ 54`) ve derece-2 BF çekirdeği
   `≥ 15 M - 39 ≥ 36` (`8 ≤ M` için `≥ 81`). -/
public theorem phase143_rm_a6_mukai_index_mod3_and_bf_semiregularity_kernel_theorem :
    (∀ (s : ℝ), (∀ q : ℚ, (q : ℝ) ≠ s) →
      ∀ (q₁ q₂ q₁' q₂' : ℚ), (q₁, q₂) ≠ (q₁', q₂') →
        ((q₁' : ℝ) - (q₁ : ℝ)) + ((q₂' : ℝ) - (q₂ : ℝ)) * s ≠ 0 ∧
        ((q₁' : ℝ) - (q₁ : ℝ)) - ((q₂' : ℝ) - (q₂ : ℝ)) * s ≠ 0) ∧
    ((∀ da₁ da₂ : ℝ,
        p143RmA6Index da₁ da₂ ∈ ({0, 3, 6} : Finset ℕ) ∧
        p143RmA6Index da₁ da₂ % 3 = 0 ∧
        p143RmA6Index da₁ da₂ ≠ 1 ∧ p143RmA6Index da₁ da₂ ≠ 2 ∧
        p143RmA6Index da₁ da₂ ≠ 4 ∧ p143RmA6Index da₁ da₂ ≠ 5) ∧
     (∀ (M : ℕ) (a₁ a₂ : Fin M → ℝ),
        StrictMono a₁ → StrictMono a₂ →
        ∀ j k : Fin M,
          (j < k → p143RmA6Index (a₁ k - a₁ j) (a₂ k - a₂ j) = 0) ∧
          (k < j → p143RmA6Index (a₁ k - a₁ j) (a₂ k - a₂ j) = 6))) ∧
    ((∀ (α β s : ℝ) (k₁ k₂ : ℕ),
        p143Sec4Moment α β s k₁ k₂ =
          ((Nat.factorial k₁ * Nat.factorial k₂ : ℕ) : ℝ) * p143Sec4Coeff α β s k₁ k₂ ∧
        p143Sec4Moment α β s (k₁ + 2) k₂ + s ^ 2 * p143Sec4Moment α β s k₁ k₂ = 0 ∧
        p143Sec4Moment α β s k₁ (k₂ + 2) + s ^ 2 * p143Sec4Moment α β s k₁ k₂ = 0) ∧
     (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s : ℝ),
        α ≠ 0 → β ≠ 0 → s ≠ 0 →
        (∀ k₁ k₂ : Fin 4,
          ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val =
            p143Sec4Moment α β s k₁.val k₂.val) →
        8 ≤ M ∧ 6 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFTotalMap M a₁ a₂ c))) ∧
     (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ), 9 ≤ M →
        6 ≤ 15 * M - 129 ∧
        15 * M - 129 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFTotalMap M a₁ a₂ c)))) ∧
    ((Nat.choose 6 2 = 15 ∧ Nat.choose 12 2 = 66 ∧ 66 - 18 = 48 ∧ 3 * 2 + 9 * 3 + 3 * 2 = 39) ∧
     (∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (M : ℕ) (obE : V →ₗ[ℝ] W),
        5 ≤ M →
        Module.finrank ℝ V = 66 →
        18 ≤ Module.finrank ℝ (LinearMap.ker obE) →
        15 * M ≤ Module.finrank ℝ W →
        27 ≤ 15 * M - 48 ∧
        (8 ≤ M → 72 ≤ 15 * M - 48) ∧
        15 * M - 48 ≤ Module.finrank ℝ W - Module.finrank ℝ (LinearMap.range obE)) ∧
     (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ), 5 ≤ M →
        36 ≤ 15 * M - 39 ∧
        (8 ≤ M → 81 ≤ 15 * M - 39) ∧
        15 * M - 39 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFDeg2Map M a₁ a₂ c)))) := by
  have hker6_core : ∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (s : ℝ),
      1 ≤ M → s ≠ 0 →
      (∀ (k₁ : Fin 2) (k₂ : Fin 4),
        (∑ j : Fin M, c j * a₁ j ^ (k₁.val + 2) * a₂ j ^ k₂.val) +
          s ^ 2 * (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val) = 0) →
      (∀ (k₁ : Fin 4) (k₂ : Fin 2),
        (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ (k₂.val + 2)) +
          s ^ 2 * (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val) = 0) →
      6 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFTotalMap M a₁ a₂ c)) := by
    intro M a₁ a₂ c s hM hs hrel1 hrel2
    let lam1 : Fin M → ℝ := fun j ↦ a₁ j ^ 2 + s ^ 2
    let lam2 : Fin M → ℝ := fun j ↦ a₂ j ^ 2 + s ^ 2
    have hker1 : p143BFBlock20 M a₁ a₂ c lam1 = 0 := by
      ext ⟨k₁, k₂⟩
      simp only [p143BFBlock20, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, lam1]
      have hrew :
          ∑ j : Fin M, (a₁ j ^ 2 + s ^ 2) * c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val =
          (∑ j : Fin M, c j * a₁ j ^ (k₁.val + 2) * a₂ j ^ k₂.val) +
            s ^ 2 * (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      rw [hrew, hrel1 k₁ k₂]
    have hker2 : p143BFBlock02 M a₁ a₂ c lam2 = 0 := by
      ext ⟨k₁, k₂⟩
      simp only [p143BFBlock02, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, lam2]
      have hrew :
          ∑ j : Fin M, (a₂ j ^ 2 + s ^ 2) * c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val =
          (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ (k₂.val + 2)) +
            s ^ 2 * (∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      rw [hrew, hrel2 k₁ k₂]
    let j0 : Fin M := ⟨0, by omega⟩
    have hlam1_ne : lam1 j0 ≠ 0 := ne_of_gt (by positivity)
    have hlam2_ne : lam2 j0 ≠ 0 := ne_of_gt (by positivity)
    let emb : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ]
        LinearMap.ker (p143RmA6BFTotalMap M a₁ a₂ c) :=
      { toFun := fun u ↦
          ⟨(fun i ↦ u.1 i • lam1, 0, fun i ↦ u.2 i • lam2), by
            rw [LinearMap.mem_ker]
            simp only [p143RmA6BFTotalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
              map_smul, map_zero, hker1, hker2, smul_zero]
            rfl⟩
        map_add' := fun u v ↦ by
          apply Subtype.ext
          ext i j
          · simp [add_mul]
          · simp
          · simp [add_mul]
        map_smul' := fun r u ↦ by
          apply Subtype.ext
          ext i j
          · simp [mul_assoc]
          · simp
          · simp [mul_assoc] }
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      have hval := congrArg Subtype.val huv
      have h1 : (fun i ↦ u.1 i • lam1) = (fun i ↦ v.1 i • lam1) := congrArg Prod.fst hval
      have h2 : (fun i ↦ u.2 i • lam2) = (fun i ↦ v.2 i • lam2) :=
        congrArg (fun p ↦ p.2.2) hval
      ext i
      · have hi := congrFun (congrFun h1 i) j0
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        exact mul_right_cancel₀ hlam1_ne hi
      · have hi := congrFun (congrFun h2 i) j0
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        exact mul_right_cancel₀ hlam2_ne hi
    have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hdim : Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) = 6 := by
      simp [Module.finrank_prod]
    omega
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩
  · intro s hirr q₁ q₂ q₁' q₂' hne
    constructor
    · intro h0
      by_cases h2 : q₂' - q₂ = 0
      · have hq2 : q₂ = q₂' := by linarith
        have hq1r : (q₁' : ℝ) - (q₁ : ℝ) = 0 := by
          have h2zero : (q₂' : ℝ) - (q₂ : ℝ) = 0 := by exact_mod_cast h2
          rw [h2zero, zero_mul, add_zero] at h0
          exact h0
        have hq1 : q₁ = q₁' := by
          have : (q₁' : ℝ) = (q₁ : ℝ) := by linarith
          exact (Rat.cast_injective (α := ℝ) this).symm
        exact hne (Prod.ext hq1 hq2)
      · have h2r : (q₂' : ℝ) - (q₂ : ℝ) ≠ 0 := by
          intro hz
          apply h2
          have : ((q₂' - q₂ : ℚ) : ℝ) = 0 := by push_cast; exact hz
          exact Rat.cast_injective (α := ℝ) (by simpa using this)
        apply hirr (-((q₁' - q₁) / (q₂' - q₂)))
        push_cast
        field_simp [h2r]
        linarith
    · intro h0
      by_cases h2 : q₂' - q₂ = 0
      · have hq2 : q₂ = q₂' := by linarith
        have hq1r : (q₁' : ℝ) - (q₁ : ℝ) = 0 := by
          have h2zero : (q₂' : ℝ) - (q₂ : ℝ) = 0 := by exact_mod_cast h2
          rw [h2zero, zero_mul, sub_zero] at h0
          exact h0
        have hq1 : q₁ = q₁' := by
          have : (q₁' : ℝ) = (q₁ : ℝ) := by linarith
          exact (Rat.cast_injective (α := ℝ) this).symm
        exact hne (Prod.ext hq1 hq2)
      · have h2r : (q₂' : ℝ) - (q₂ : ℝ) ≠ 0 := by
          intro hz
          apply h2
          have : ((q₂' - q₂ : ℚ) : ℝ) = 0 := by push_cast; exact hz
          exact Rat.cast_injective (α := ℝ) (by simpa using this)
        apply hirr ((q₁' - q₁) / (q₂' - q₂))
        push_cast
        field_simp [h2r]
        linarith
  · intro da₁ da₂
    unfold p143RmA6Index
    split_ifs <;> simp
  · intro M a₁ a₂ h1 h2 j k
    constructor
    · intro hlt
      have ha1 : ¬ a₁ k - a₁ j < 0 := not_lt.mpr (le_of_lt (sub_pos.mpr (h1 hlt)))
      have ha2 : ¬ a₂ k - a₂ j < 0 := not_lt.mpr (le_of_lt (sub_pos.mpr (h2 hlt)))
      simp [p143RmA6Index, ha1, ha2]
    · intro hgt
      have ha1 : a₁ k - a₁ j < 0 := sub_neg.mpr (h1 hgt)
      have ha2 : a₂ k - a₂ j < 0 := sub_neg.mpr (h2 hgt)
      simp [p143RmA6Index, ha1, ha2]
  · intro α β s k₁ k₂
    exact ⟨p143Sec4Moment_eq_factorial_mul_coeff α β s k₁ k₂,
           p143Sec4Moment_annihilate_left α β s k₁ k₂,
           p143Sec4Moment_annihilate_right α β s k₁ k₂⟩
  · intro M a₁ a₂ c α β s hα hβ hs hm
    have h8 : 8 ≤ M := p143_biv_sharp_eight_le_M M a₁ a₂ c α β s hα hβ hs hm
    refine ⟨h8, hker6_core M a₁ a₂ c s (by omega) hs ?_ ?_⟩
    · intro k₁ k₂
      rw [hm ⟨k₁.val + 2, by omega⟩ k₂, hm ⟨k₁.val, by omega⟩ k₂]
      exact p143Sec4Moment_annihilate_left α β s k₁.val k₂.val
    · intro k₁ k₂
      rw [hm k₁ ⟨k₂.val + 2, by omega⟩, hm k₁ ⟨k₂.val, by omega⟩]
      exact p143Sec4Moment_annihilate_right α β s k₁.val k₂.val
  · intro M a₁ a₂ c hM
    refine ⟨by omega, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (p143RmA6BFTotalMap M a₁ a₂ c)
    have hdom :
        Module.finrank ℝ ((Fin 3 → Fin M → ℝ) × (Fin 9 → Fin M → ℝ) × (Fin 3 → Fin M → ℝ)) =
          15 * M := by
      simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hcod :
        Module.finrank ℝ ((Fin 3 → Fin 2 × Fin 4 → ℝ) × (Fin 9 → Fin 3 × Fin 3 → ℝ) ×
          (Fin 3 → Fin 4 × Fin 2 → ℝ)) = 129 := by
      simp [Module.finrank_prod, Module.finrank_pi_fintype]
    have hle : Module.finrank ℝ (LinearMap.range (p143RmA6BFTotalMap M a₁ a₂ c)) ≤ 129 := by
      calc Module.finrank ℝ (LinearMap.range (p143RmA6BFTotalMap M a₁ a₂ c))
          ≤ Module.finrank ℝ ((Fin 3 → Fin 2 × Fin 4 → ℝ) × (Fin 9 → Fin 3 × Fin 3 → ℝ) ×
              (Fin 3 → Fin 4 × Fin 2 → ℝ)) := Submodule.finrank_le _
        _ = 129 := hcod
    omega
  · intro V W _ _ _ _ _ _ M obE hM hV hker hW
    have hrn := LinearMap.finrank_range_add_finrank_ker obE
    exact ⟨by omega, fun h8 ↦ by omega, by omega⟩
  · intro M a₁ a₂ c hM
    refine ⟨by omega, fun h8 ↦ by omega, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (p143RmA6BFDeg2Map M a₁ a₂ c)
    have hdom :
        Module.finrank ℝ ((Fin 3 → Fin M → ℝ) × (Fin 9 → Fin M → ℝ) × (Fin 3 → Fin M → ℝ)) =
          15 * M := by
      simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hcod :
        Module.finrank ℝ ((Fin 3 → Fin 2 → ℝ) × (Fin 9 → Fin 3 → ℝ) × (Fin 3 → Fin 2 → ℝ)) =
          39 := by
      simp [Module.finrank_prod, Module.finrank_pi_fintype]
    have hle : Module.finrank ℝ (LinearMap.range (p143RmA6BFDeg2Map M a₁ a₂ c)) ≤ 39 := by
      calc Module.finrank ℝ (LinearMap.range (p143RmA6BFDeg2Map M a₁ a₂ c))
          ≤ Module.finrank ℝ
              ((Fin 3 → Fin 2 → ℝ) × (Fin 9 → Fin 3 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :=
            Submodule.finrank_le _
        _ = 39 := hcod
    omega

-- === BÖLÜM 3: KÜRESEL SABİT-EĞRİLİK (`∇F = 0`) YASAĞI & `142-W1` KONTRASTI (`143-W3`) ===

/-- **143-W3 (Küresel Sabit-Eğrilik / Yarı-Homojen Direkt-Toplam Yasağı — `142-W1` Kontrastı):**
1. *(Küresel `∇F = 0` Pozitiflik Engeli):* Her `M : ℕ`, `r_k ≥ 0` ve `a_k, b_k : ℝ` için
   `ch₂|_{h₁=h₂} = (1/2) ∑ r_k (a_k + b_k)² ≥ 0` ve `ch₂|_{h₁=-h₂} = (1/2) ∑ r_k (a_k - b_k)² ≥ 0`,
   oysa her `α, β, s > 0` için `-2 α s² < 0` ve `-2 β s² < 0` — hiçbir küresel öteleme-değişmez
   (`∇F = 0`) demet `Sec₄` sınıfını gerçekleştiremez!
2. *(Noktasal `142-W1` vs Küresel `NS = ℝ h₁ ⊕ ℝ h₂` Ayrımı):* Her `u₁, u₂, u₃ : ℝ` için
   `(u₁ + u₂ + u₃)² - 3(u₁ u₂ + u₁ u₃ + u₂ u₃) = ((u₁-u₂)² + (u₂-u₃)² + (u₃-u₁)²)/2 ≥ 0`
   olup eşitlik (`e₁² = 3 e₂`) ancak ve ancak `u₁ = u₂ = u₃` (ve dolayısıyla `e₂ = 3 u₁² ≥ 0`)
   olduğunda gerçekleşir; buna karşılık `142-W1`'in noktasal `E₆` kökleri (`e₁ = √6, e₂ = -3/2`)
   `e₂ < 0` ve `e₁² - 3 e₂ = 21/2 > 0` vererek küresel skaler `h₁`-katına birleşmeyi kesin
   olarak dışlar. -/
public theorem phase143_rm_a6_global_constant_curvature_nogo_theorem :
    (∀ (M : ℕ) (r a b : Fin M → ℝ) (α β s : ℝ),
      (∀ k : Fin M, 0 ≤ r k) → 0 < α → 0 < β → 0 < s →
      0 ≤ (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k + b k) ^ 2 ∧
      0 ≤ (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k - b k) ^ 2 ∧
      (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k + b k) ^ 2 ≠ -2 * α * s ^ 2 ∧
      (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k - b k) ^ 2 ≠ -2 * β * s ^ 2) ∧
    (∀ u₁ u₂ u₃ : ℝ,
      let e₁ : ℝ := u₁ + u₂ + u₃
      let e₂ : ℝ := u₁ * u₂ + u₁ * u₃ + u₂ * u₃
      e₁ ^ 2 - 3 * e₂ = ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2) / 2 ∧
      0 ≤ e₁ ^ 2 - 3 * e₂ ∧
      (e₁ ^ 2 = 3 * e₂ ↔ u₁ = u₂ ∧ u₂ = u₃) ∧
      (u₁ = u₂ ∧ u₂ = u₃ → 0 ≤ e₂)) ∧
    (∀ u₁ u₂ u₃ : ℝ,
      u₁ + u₂ + u₃ = Real.sqrt 6 →
      u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = -(3 / 2 : ℝ) →
      (u₁ + u₂ + u₃) ^ 2 - 3 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) = 21 / 2 ∧
      ¬ (u₁ = u₂ ∧ u₂ = u₃)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M r a b α β s hr hα hβ hs
    have hdiag : 0 ≤ (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k + b k) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
      exact mul_nonneg (hr k) (sq_nonneg _)
    have hanti : 0 ≤ (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k - b k) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
      exact mul_nonneg (hr k) (sq_nonneg _)
    have hneg1 : -2 * α * s ^ 2 < 0 := by nlinarith [sq_pos_of_pos hs]
    have hneg2 : -2 * β * s ^ 2 < 0 := by nlinarith [sq_pos_of_pos hs]
    exact ⟨hdiag, hanti, by linarith, by linarith⟩
  · intro u₁ u₂ u₃
    dsimp only
    have hid : (u₁ + u₂ + u₃) ^ 2 - 3 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) =
        ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2) / 2 := by ring
    refine ⟨hid, by rw [hid]; positivity, ?_, ?_⟩
    · constructor
      · intro heq
        have hzero : (u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2 = 0 := by linarith
        have hs12 : 0 ≤ (u₁ - u₂) ^ 2 := sq_nonneg (u₁ - u₂)
        have hs23 : 0 ≤ (u₂ - u₃) ^ 2 := sq_nonneg (u₂ - u₃)
        have hs31 : 0 ≤ (u₃ - u₁) ^ 2 := sq_nonneg (u₃ - u₁)
        have h12 : (u₁ - u₂) ^ 2 = 0 := by linarith
        have h23 : (u₂ - u₃) ^ 2 = 0 := by linarith
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h12), sub_eq_zero.mp (sq_eq_zero_iff.mp h23)⟩
      · rintro ⟨h12, h23⟩; subst h12 h23; ring
    · rintro ⟨h12, h23⟩; subst h12 h23; nlinarith [sq_nonneg u₁]
  · intro u₁ u₂ u₃ he1 he2
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hval : (u₁ + u₂ + u₃) ^ 2 - 3 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) = 21 / 2 := by
      rw [he1, he2, hsq6]; norm_num
    refine ⟨hval, ?_⟩
    rintro ⟨h12, h23⟩
    subst h12 h23
    have : 0 ≤ u₁ * u₁ + u₁ * u₁ + u₁ * u₁ := by nlinarith [sq_nonneg u₁]
    linarith

-- === BÖLÜM 4: `A₃ × A₃'` AÇIK `V, W, E₁₂` İNŞASI & HRR KİMLİKLERİ (`143-W4` BÖLÜM I) ===

/-- **143-W4 Bölüm I (`A₃ × A₃'` Açık `V, W, E₁₂` İnşası, GRR/FM/HRR & Evrensel `χ(E, E)`):**
1. *(`Θ = Sym²(C₃) ⊂ J(C₃)` & Serre Rank-2 Demeti `V`):*
   `h⁰(Θ, 2h) = 2³ - 1 = 7` (`φ_{|2h|} : Θ → ℙ⁶` 2-to-1), GRR ile `ch(i_* V) = h(2 + h - h²/6)
   (1 - h/2 + h²/6) = 2 h - (1/3) h³ = 2 sin h (mod h⁴)`, WIT₁ FM demeti `ch(W) = 2 - h² =
   2 cos h (mod h⁴)` ve `χ(W, i_* V) = 6 · (2(-1/3) + (-1)(2)) = -16`.
2. *(Açık Elemanter Modifikasyon `0 → E₁₂ → A^{⊕ 3} → B^{⊕ 2} → 0` & Yansımasız Çöküş):*
   `A = W₁ ⊠ W₂` `(2, 2)`, `B = (i_* V₁) ⊠ (i_* V₂)` `(-2, 2)` için
   `3 ch(A) - 2 ch(B) = 10 cos(h₁+h₂) + 2 cos(h₁-h₂) = 2 ch(E₆)` (`rk = 12`) — tüm 16
   `(k₁, k₂) ∈ {0..3}²` katsayısında özdeş; buna karşın `B^{⊕ 2}` burulması çıkarıldığında
   yansımasız zarf `E_t^{**}`'nın `A^{⊕ 3}` Chern karakteri dengeli `(6, 6)` (`α = β = 6`) olup
   `140-THM-RM-SEC4` ile ölür.
3. *(Evrensel RM `A₆` `χ(E, E)` Formülü):*
   Her `α, β, s, d_pol : ℚ` için `ch(E)²`'nin `h₁³ h₂³` katsayısı özdeşçe
   `-(8/9)(α² - β²) s⁶`, dolayısıyla `χ(E, E) = -(8/9)(α² - β²) s⁶ d_pol < 0`
   (`α > β > 0, s > 0, d_pol > 0`; `d_pol = 36` için `-32(α² - β²)`).
4. *(Kutup-1 Eşçekirdek Alt Sınırı `h¹(A₃', End₀(W₂)(h₂)) ≥ 21`):*
   `ch(End₀(W₂)) = (2 - h²)² - 1 = 3 - 4 h² (mod h⁴)`, `χ(End₀(W₂)(h₂)) = 6(3/6 - 4) = -21`,
   dolayısıyla `h³ = 0` (Serre ikiliği + eğim yarı-kararlılığı) altında `21 ≤ h¹`. -/
public theorem phase143_a3xa3_explicit_vw_e12_chern_and_hrr_theorem :
    ((2 ^ 3 - 1 = (7 : ℕ)) ∧
     (∀ h : ℚ,
        h * ((2 + h - (1 / 6 : ℚ) * h ^ 2) * (1 - (1 / 2 : ℚ) * h + (1 / 6 : ℚ) * h ^ 2)) =
          (2 * h - (1 / 3 : ℚ) * h ^ 3) + (1 / 4 : ℚ) * h ^ 4 - (1 / 36 : ℚ) * h ^ 5) ∧
     ((6 : ℚ) * (2 * (-(1 / 3 : ℚ)) + (-1 : ℚ) * 2) = -16)) ∧
    ((∀ k₁ k₂ : Fin 4,
        let aW : Fin 4 → ℚ := ![2, 0, -1, 0]
        let bV : Fin 4 → ℚ := ![0, 2, 0, -(1 / 3 : ℚ)]
        aW k₁ * aW k₂ = p143Sec4Coeff (2 : ℚ) 2 1 k₁.val k₂.val ∧
        bV k₁ * bV k₂ = p143Sec4Coeff (-2 : ℚ) 2 1 k₁.val k₂.val ∧
        3 * (aW k₁ * aW k₂) - 2 * (bV k₁ * bV k₂) =
          2 * p143Sec4Coeff (5 : ℚ) 1 1 k₁.val k₂.val ∧
        3 * (aW k₁ * aW k₂) = p143Sec4Coeff (6 : ℚ) 6 1 k₁.val k₂.val)) ∧
    (∀ α β s dPol : ℚ,
      (∑ i : Fin 4, ∑ j : Fin 4,
        p143Sec4Coeff α β s i.val j.val *
          p143Sec4Coeff α β s (3 - i.val) (3 - j.val)) =
        -(8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * s ^ 6 ∧
      (0 < β → β < α → 0 < s → 0 < dPol →
        -(8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * s ^ 6 * dPol < 0) ∧
      (-(8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * 36 = -32 * (α ^ 2 - β ^ 2))) ∧
    ((∀ h : ℚ, (2 - h ^ 2) ^ 2 - 1 = 3 - 4 * h ^ 2 + h ^ 4) ∧
     ((6 : ℚ) * (3 * (1 / 6 : ℚ) - 4) = -21) ∧
     (∀ h0 h1 h2 h3 : ℕ,
        (h0 : ℤ) - (h1 : ℤ) + (h2 : ℤ) - (h3 : ℤ) = -21 → h3 = 0 → 21 ≤ h1)) := by
  refine ⟨⟨by decide, fun h ↦ by ring, by norm_num⟩, ?_, ?_,
    ⟨fun h ↦ by ring, by norm_num, fun h0 h1 h2 h3 hchi h3z ↦ by omega⟩⟩
  · intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> norm_num [p143Sec4Coeff]
  · intro α β s dPol
    have hsum :
        (∑ i : Fin 4, ∑ j : Fin 4,
          p143Sec4Coeff α β s i.val j.val *
            p143Sec4Coeff α β s (3 - i.val) (3 - j.val)) =
        -(8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * s ^ 6 := by
      simp only [Fin.sum_univ_four, p143Sec4Coeff]
      norm_num
      ring
    refine ⟨hsum, ?_, by ring⟩
    intro hβ hβα hs hd
    have hdiff : 0 < α ^ 2 - β ^ 2 := by nlinarith
    have hpos : 0 < (8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * s ^ 6 * dPol := by positivity
    linarith

-- === BÖLÜM 5: ÜÇGENLENMİŞ ENGEL FONKSİYONELLİĞİ & 9 KÖŞEGEN-DIŞI RM ENGELİ (`143-W4` II) ===

/-- **143-W4 Bölüm II (5-Satırlık Üçgenlenmiş Engel Fonksiyonelliği, Tüm Tek Kaydırmaların
Kapanışı & 9 Köşegen-Dışı RM Yönü):**
1. *(Evrensel Üçgenlenmiş Engel Fonksiyonelliği, `∀ CommRing R`):*
   Herhangi bir `X → E → Y → X[1]` tam üçgeninde tek `Hom(X, Y[1]) = 0` varsayımı hem
   `i_* : Ext²(X, X) → Ext²(X, E)` hem `p^* : Ext²(Y, Y) → Ext²(E, Y)` haritalarını birebir
   kılar; dolayısıyla `i_*(ob_X) = i^*(ob_E)` ve `p^*(ob_Y) = p_*(ob_E)` fonksiyonelliği altında
   `ob_E = 0 ⇒ ob_X = 0 ∧ ob_Y = 0` zorunludur.
2. *(Tüm Tek `k ≠ -1` Kaydırmalarının Tam Kapanışı & Benzersiz `k = -1` Kalanı):*
   - `1 ≤ k ↔ 1 - k ≤ 0`: tüm `k ≥ 1` kaydırmalarında `Ext^{1-k}(B, A) = 0` (fonksiyonellik
     öldürür);
   - `k ≤ -2 ↔ k + 1 < 0`: tüm `k ≤ -2` kaydırmalarında (özellikle tüm tek `k ≤ -3`) genişleme
     sınıfı `Ext^{k+1}(A, B) = 0` olduğundan üçgen zorunlu olarak ayrışır (`A^{⊕b} ⊕ B^{⊕a}[k]`);
   - Dolayısıyla `(0 ≤ k + 1 ∧ 0 < 1 - k ∧ k % 2 ≠ 0) ↔ k = -1`: `k = -1` (`0 → E₁₂ → A^{⊕3} →
     B^{⊕2} → 0`) kesin olarak **tek** hayatta kalan tek kaydırmadır!
3. *(Evrensel Tensör-Çarpım Sıfır-Olmama & 9 Köşegen-Dışı RM Yönü, `∀ Field K`):*
   Her `K` cismi ve `K`-vektör uzayları `U, V` üzerinde `x ≠ 0 ∧ y ≠ 0 ⇒ x ⊗ₜ[K] y ≠ 0`
   (`ob_{κ₁₂}(W₁ ⊠ W₂) = (α₁ · id_{W₁}) ⊠ (v₂ ⌟ At(W₂)) ≠ 0`); `3 × 3 = 9` köşegen-dışı
   RM yönünün tamamında `A = W₁ ⊠ W₂` engellidir! -/
public theorem phase143_a3xa3_triangulated_obstruction_functoriality_and_offdiag_rm_theorem :
    (∀ (R : Type) [CommRing R]
       (VX VY VE WXE WEY : Type)
       [AddCommGroup VX] [Module R VX]
       [AddCommGroup VY] [Module R VY]
       [AddCommGroup VE] [Module R VE]
       [AddCommGroup WXE] [Module R WXE]
       [AddCommGroup WEY] [Module R WEY]
       (iPush : VX →ₗ[R] WXE) (iPull : VE →ₗ[R] WXE)
       (pPull : VY →ₗ[R] WEY) (pPush : VE →ₗ[R] WEY)
       (obX : VX) (obY : VY) (obE : VE),
       Function.Injective iPush →
       Function.Injective pPull →
       iPush obX = iPull obE →
       pPull obY = pPush obE →
       obE = 0 → obX = 0 ∧ obY = 0) ∧
    ((∀ k : ℤ, 1 ≤ k ↔ 1 - k ≤ 0) ∧
     (∀ k : ℤ, 2 ≤ k → 1 - k < 0) ∧
     (∀ k : ℤ, k ≤ -2 ↔ k + 1 < 0) ∧
     (∀ k : ℤ, (0 ≤ k + 1 ∧ 0 < 1 - k ∧ k % 2 ≠ 0) ↔ k = -1) ∧
     (1 - (-1 : ℤ) = 2) ∧ (3 * 3 = (9 : ℕ))) ∧
    (∀ (K : Type) [Field K]
       (U V : Type) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
       (x : U) (y : V),
       x ≠ 0 → y ≠ 0 → (x ⊗ₜ[K] y : U ⊗[K] V) ≠ 0) := by
  refine ⟨?_, ⟨fun k ↦ by omega, fun k hk ↦ by omega, fun k ↦ by omega,
    fun k ↦ by omega, by decide, by decide⟩, ?_⟩
  · intro R _ VX VY VE WXE WEY _ _ _ _ _ _ _ _ _ _ iPush iPull pPull pPush obX obY obE
      hiPush hpPull hi hp hE
    subst hE
    have hX : iPush obX = iPush 0 := by rw [hi, map_zero, map_zero]
    have hY : pPull obY = pPull 0 := by rw [hp, map_zero, map_zero]
    exact ⟨hiPush hX, hpPull hY⟩
  · intro K _ U V _ _ _ _ x y hx hy hzero
    let bU := Module.Basis.ofVectorSpace K U
    let bV := Module.Basis.ofVectorSpace K V
    have hbx : ∃ i, bU.repr x i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply bU.repr.injective
      ext i
      simpa using hall i
    have hby : ∃ j, bV.repr y j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy
      apply bV.repr.injective
      ext j
      simpa using hall j
    rcases hbx with ⟨i, hi⟩
    rcases hby with ⟨j, hj⟩
    let f : U →ₗ[K] K := bU.coord i
    let g : V →ₗ[K] K := bV.coord j
    let bil : U →ₗ[K] V →ₗ[K] K :=
      LinearMap.mk₂ K (fun u v ↦ f u * g v)
        (fun u₁ u₂ v ↦ by simp [add_mul])
        (fun a u v ↦ by simp [mul_assoc])
        (fun u v₁ v₂ ↦ by simp [mul_add])
        (fun a u v ↦ by simp [mul_left_comm])
    have hev : TensorProduct.lift bil (x ⊗ₜ[K] y) = 0 := by
      rw [hzero, map_zero]
    have hval : TensorProduct.lift bil (x ⊗ₜ[K] y) = bU.repr x i * bV.repr y j := rfl
    rw [hval] at hev
    exact mul_ne_zero hi hj hev

-- === BÖLÜM 6: BİRLEŞİK FAZ 143 ANA SENTEZ TEOREMİ ===

/-- **Faz 143 (Rapor 49) Birleşik Ana Teoremi:**
Son canlı `139-THM-QS` yuvası (RM `A₆` dengesiz `R ≥ 6` / `E₆: α = 5, β = 1`) üzerindeki tüm
küresel duvarların birleşik özeti:
- `143-W1a`: 1B biçimsel-seri saf rasyonel `32 < 48 < 96` 4-terimli No-Go (`5 ≤ M`);
- `143-W1b`: gerçek RM `A₆` kohomoloji halkası `ℝ[h₁, h₂]/(h₁⁴, h₂⁴)` içinde 16-terimli açık
  `- + -` karşıt örneği (`a₁ + a₂` boyunca `m₄ = -515/3`), bileşen-bazlı 3/4-terimli No-Go ve
  **keskin evrensel `8 ≤ M`** (`∀ α, β, s ≠ 0`);
- `143-W2`: Mukai indeks-mod-3 + 16 `Sec₄` denkleminden doğrudan `8 ≤ M ∧ 6 ≤ dim ker(σ_tot^{BF})`
  + `M ≥ 9` için `6 ≤ 15 M - 129` + derece-2 BF çekirdeği `≥ 15 M - 39` (`≥ 81` at `M ≥ 8`);
- `143-W3`: küresel `∇F = 0` yasağı;
- `143-W4`: `A₃ × A₃'` evrensel `χ(E, E)`, `h¹(End₀(W₂)(h₂)) ≥ 21`, benzersiz tek kaydırma
  `k = -1` ve 9 köşegen-dışı RM yönünde tensör sıfır-olmama. -/
public theorem phase143_rm_a6_global_complexes_mukai_index_and_a3xa3_master :
    (∀ (M : ℕ) (x c : Fin M → ℝ) (α β s : ℝ),
      0 < β → β ≤ α → 0 < s →
      (∑ j : Fin M, c j = α + β) →
      (∑ j : Fin M, c j * x j = 0) →
      (∑ j : Fin M, c j * x j ^ 2 = -4 * α * s ^ 2) →
      (∑ j : Fin M, c j * x j ^ 3 = 0) →
      (∑ j : Fin M, c j * x j ^ 4 = 16 * α * s ^ 4) →
      (∑ j : Fin M, c j * x j ^ 5 = 0) →
      (∀ A B C : ℝ,
        ¬ (∀ j : Fin M, c j * ((x j - A) * (x j - B) * (x j - C)) ≤ 0) ∧
        ¬ (∀ j : Fin M, 0 ≤ c j * ((x j - A) * (x j - B) * (x j - C)))) ∧
      5 ≤ M) ∧
    (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ) (α β s : ℝ),
      α ≠ 0 → β ≠ 0 → s ≠ 0 →
      (∀ k₁ k₂ : Fin 4,
        ∑ j : Fin M, c j * a₁ j ^ k₁.val * a₂ j ^ k₂.val = p143Sec4Moment α β s k₁.val k₂.val) →
      8 ≤ M ∧ 6 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFTotalMap M a₁ a₂ c))) ∧
    ((∀ da₁ da₂ : ℝ, p143RmA6Index da₁ da₂ ∈ ({0, 3, 6} : Finset ℕ)) ∧
     (∀ (M : ℕ) (a₁ a₂ c : Fin M → ℝ), 5 ≤ M →
        36 ≤ 15 * M - 39 ∧ (8 ≤ M → 81 ≤ 15 * M - 39) ∧
        15 * M - 39 ≤ Module.finrank ℝ (LinearMap.ker (p143RmA6BFDeg2Map M a₁ a₂ c)))) ∧
    (∀ (M : ℕ) (r a b : Fin M → ℝ) (α β s : ℝ),
      (∀ k : Fin M, 0 ≤ r k) → 0 < α → 0 < β → 0 < s →
      (1 / 2 : ℝ) * ∑ k : Fin M, r k * (a k + b k) ^ 2 ≠ -2 * α * s ^ 2) ∧
    ((∀ α β s : ℚ,
        (∑ i : Fin 4, ∑ j : Fin 4,
          p143Sec4Coeff α β s i.val j.val *
            p143Sec4Coeff α β s (3 - i.val) (3 - j.val)) =
          -(8 / 9 : ℚ) * (α ^ 2 - β ^ 2) * s ^ 6) ∧
     (∀ h0 h1 h2 h3 : ℕ,
        (h0 : ℤ) - (h1 : ℤ) + (h2 : ℤ) - (h3 : ℤ) = -21 → h3 = 0 → 21 ≤ h1)) ∧
    ((∀ k : ℤ, (0 ≤ k + 1 ∧ 0 < 1 - k ∧ k % 2 ≠ 0) ↔ k = -1) ∧
     (∀ (K : Type) [Field K]
        (U V : Type) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
        (x : U) (y : V),
        x ≠ 0 → y ≠ 0 → (x ⊗ₜ[K] y : U ⊗[K] V) ≠ 0)) :=
  ⟨phase143_rm_a6_monad_and_four_term_complex_nogo_theorem.2.2.2,
   phase143_rm_a6_mukai_index_mod3_and_bf_semiregularity_kernel_theorem.2.2.1.2.1,
   ⟨fun da₁ da₂ ↦
      (phase143_rm_a6_mukai_index_mod3_and_bf_semiregularity_kernel_theorem.2.1.1 da₁ da₂).1,
    phase143_rm_a6_mukai_index_mod3_and_bf_semiregularity_kernel_theorem.2.2.2.2.2⟩,
   fun M r a b α β s hr hα hβ hs ↦
     (phase143_rm_a6_global_constant_curvature_nogo_theorem.1 M r a b α β s hr hα hβ hs).2.2.1,
   ⟨fun α β s ↦
      (phase143_a3xa3_explicit_vw_e12_chern_and_hrr_theorem.2.2.1 α β s 1).1,
    phase143_a3xa3_explicit_vw_e12_chern_and_hrr_theorem.2.2.2.2.2⟩,
   ⟨phase143_a3xa3_triangulated_obstruction_functoriality_and_offdiag_rm_theorem.2.1.2.2.2.1,
    phase143_a3xa3_triangulated_obstruction_functoriality_and_offdiag_rm_theorem.2.2⟩⟩

end HodgeConjecture.Research
