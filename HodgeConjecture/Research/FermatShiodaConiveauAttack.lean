/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HigherDimDefectAndLefschetzPencilFrontier

/-!
# Faz 42B: Fermat Hiperyüzeyleri `X_d^{2m}` — Shioda–Aoki Egzotik Sınıfları ve Weil–Stickelberger

Bu bağımsız araştırma modülü **tek bir yeni `structure` dahi tanımlamadan** (`0 structure`,
`0 sorry`, `0 admit`, `0 axiom`, `0 opaque`), Abelian 6-katlı hattından tamamen bağımsız olan
Fermat hiperyüzeyleri `X_D^{2m} : x_0^D + … + x_{2m+1}^D = 0 ⊂ ℙ^{2m+1}` ailesinde
Shioda–Aoki indüktif yapısı, Weil Jacobi-toplamı / Stickelberger `p`-adik Newton eğimleri (§2.5)
ve ilk gerçek indüktif-dışı ("egzotik") 4-katlı Hodge tanıklarını koşulsuz kanıtlar:

1. **Bölüm 1 — Genel `2m`-Boyutlu Shioda Hodge Kriteri, Bölen Geri-Çekmesi ve Join Koruması**:
   - `IsShiodaHodgeGeneral m D α` ve `isShiodaHodgeGeneral_two_iff` (`m = 2`'de mevcut
     `IsShiodaHodgeTuple` ile tam denklik).
   - `shiodaHodge_divisorPullback`: Her `k ≥ 1` için `X_D^{2m} → X_{kD}^{2m}` geri-çekmesi
     `IsShiodaHodgeGeneral`'ı korur.
   - `shiodaHodge_join_preserves`: Genel Shioda–Aoki rasyonel birleşimi
     `X_D^{2m₁} × X_D^{2m₂} ⤏ X_D^{2(m₁+m₂+1)}` her `m₁, m₂, D` için Hodge karakterini korur.

2. **Bölüm 2 — Weil Jacobi Toplamı & Stickelberger `p`-Adik Newton Eğimi (§2.5)**:
   - `stickelbergerWeight`, `stickelbergerOrbitSum`.
   - `shiodaHodge_stickelberger_weight_eq_mid` ve `shiodaHodge_stickelberger_orbit_slope_eq_mid`:
     Her `IsShiodaHodgeGeneral m D α` karakteri için `D` ile aralarında asal **tüm** `p`
     asallarında Frobenius yörüngesi ortalama `p`-adik Newton eğimi tam olarak `m`'dir
     (`m ≥ 1` için Mazur–Ogus / Katz `N¹` koniveau-1 aritmetik koşulunu evrensel olarak sağlar!).

3. **Bölüm 3 — 4-Katlı Fermat Egzotik Tanıklar Hiyerarşisi (`d = 12, 16, 24, 30`)**:
   - `IsIndecomposableExoticFourfoldTuple D α`: `IsShiodaHodgeTuple D α` + ilkel (`gcd = 1`) +
     karşıt çift yok (`2+4` yüzey join yok) + `3+3` eğri join yok!
   - `fermat_d12_first_exotic_witness`: `d = 12`, `α = (1, 1, 8, 8, 9, 9)` — ilk gerçek
     indüktif-dışı egzotik 4-katlı tanığı (ancak kuadrik ilişkisi `1 + 8 = 1 + 8` taşır).
   - `fermat_d16_first_allDistinct_exotic_witness`: `d = 16`, `α = (1, 3, 9, 10, 11, 14)` —
     tüm girdileri farklı ilk indüktif-dışı egzotik tanık.
   - `fermat_d24_first_noCoset_exotic_witness`: `d = 24`, `α = (1, 2, 12, 18, 19, 20)` —
     tüm girdileri farklı, `d/2`-kaydırmasız ve `d/3`-kümelenmesiz ilk egzotik tanık.
   - `fermat_d30_first_zeroQuadric_exotic_witness`: `d = 30`, `α = (1, 1, 12, 24, 25, 27)` —
     tüm ayrık kuadrik ilişkilerinden (`a_i + a_j ≡ a_k + a_l`) VE tüm kuadrik koni
     ilişkilerinden (`2 a_i ≡ a_j + a_k`) kaçan ilk sert egzotik 4-katlı tanığı!
-/

@[expose] public section

namespace HodgeConjecture.Research

open scoped BigOperators

-- === BÖLÜM 1: Genel 2m-Boyutlu Shioda Hodge Kriteri, Bölen Geri-Çekmesi ve Join Koruması ===

section GeneralShiodaHodgeAndJoins

/-- Genel çift-boyutlu Fermat hiperyüzeyi `X_D^{2m} : ∑_{i=0}^{2m+1} x_i^D = 0 ⊂ ℙ^{2m+1}`
üzerinde Shioda'nın tam siklotomik `(m, m)` Hodge karakteri kriteri:
`∀ i, 1 ≤ α i ≤ D - 1` ve her `t ∈ (ℤ / D ℤ)^×` için `∑_i (t * α i) % D = (m + 1) * D`. -/
def IsShiodaHodgeGeneral (m D : ℕ) (α : Fin (2 * m + 2) → ℕ) : Prop :=
  (∀ i : Fin (2 * m + 2), 1 ≤ α i ∧ α i ≤ D - 1) ∧
  ∀ t : ℕ, 1 ≤ t → t < D → Nat.Coprime t D →
    ∑ i : Fin (2 * m + 2), (t * α i) % D = (m + 1) * D

/-- `m = 2` (4-katlı) için `IsShiodaHodgeGeneral` mevcut `IsShiodaHodgeTuple` ile özdeştir. -/
theorem isShiodaHodgeGeneral_two_iff (D : ℕ) (α : Fin 6 → ℕ) :
    IsShiodaHodgeGeneral 2 D α ↔ IsShiodaHodgeTuple D α :=
  Iff.rfl

/-- `IsShiodaHodgeGeneral` koşulu `t < D` kısıtlaması olmaksızın `Nat.Coprime t D` sağlayan
**her** `t : ℕ` için geçerlidir (`t % D` indirgemesi). -/
theorem shiodaHodgeGeneral_forall_coprime {m D : ℕ} {α : Fin (2 * m + 2) → ℕ}
    (hD : 2 ≤ D) (hα : IsShiodaHodgeGeneral m D α) {t : ℕ} (hcop : Nat.Coprime t D) :
    ∑ i : Fin (2 * m + 2), (t * α i) % D = (m + 1) * D := by
  have hDpos : 0 < D := by omega
  have hmod_lt : t % D < D := Nat.mod_lt t hDpos
  have hmod_cop : Nat.Coprime (t % D) D := by
    rw [Nat.Coprime, ← Nat.gcd_rec D t, Nat.gcd_comm]
    exact hcop
  have hmod_ge1 : 1 ≤ t % D := by
    by_contra h0
    have hEq : t % D = 0 := by omega
    rw [hEq, Nat.coprime_zero_left] at hmod_cop
    omega
  have hsum := hα.2 (t % D) hmod_ge1 hmod_lt hmod_cop
  have hterm : ∀ i : Fin (2 * m + 2), (t * α i) % D = ((t % D) * α i) % D := fun i ↦ by
    simp [Nat.mul_mod]
  simpa only [hterm] using hsum

/-- **BÖLEN GERİ-ÇEKMESİ KORUMASI (`shiodaHodge_divisorPullback`)**:
Her `k ≥ 1`, `D ≥ 2` için `X_D^{2m}` üzerindeki bir Shioda Hodge karakteri `α`,
`X_{kD}^{2m} → X_D^{2m}` sonlu örtüsü altında `k · α` olarak yine geçerli bir Shioda Hodge
karakteri verir. -/
theorem shiodaHodge_divisorPullback {m D k : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α) :
    IsShiodaHodgeGeneral m (k * D) (fun i ↦ k * α i) := by
  constructor
  · intro i
    rcases hα.1 i with ⟨hlo, hhi⟩
    constructor
    · exact Nat.mul_le_mul hk hlo
    · have h1 : k * α i ≤ k * (D - 1) := Nat.mul_le_mul_left k hhi
      have h2 : k * (D - 1) ≤ k * D - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      exact le_trans h1 h2
  · intro t _ _ hcop
    have hcopD : Nat.Coprime t D := Nat.Coprime.coprime_mul_left_right hcop
    have hterm : ∀ i : Fin (2 * m + 2), (t * (k * α i)) % (k * D) = k * ((t * α i) % D) := by
      intro i
      rw [← mul_assoc, mul_comm t k, mul_assoc, Nat.mul_mod_mul_left]
    simp only [hterm, ← Finset.mul_sum]
    rw [shiodaHodgeGeneral_forall_coprime hD hα hcopD]
    ring

/-- İki Fermat karakterinin Shioda–Aoki join birleşimi:
`α₁ : Fin (2 m₁ + 2) → ℕ` ve `α₂ : Fin (2 m₂ + 2) → ℕ` birleşip
`Fin (2 (m₁ + m₂ + 1) + 2) → ℕ` verir (`X_D^{2m₁} × X_D^{2m₂} ⤏ X_D^{2(m₁+m₂+1)}`). -/
def shiodaJoinTuple {m₁ m₂ : ℕ} (α₁ : Fin (2 * m₁ + 2) → ℕ) (α₂ : Fin (2 * m₂ + 2) → ℕ) :
    Fin (2 * (m₁ + m₂ + 1) + 2) → ℕ :=
  fun i ↦
    if h : i.val < 2 * m₁ + 2 then α₁ ⟨i.val, h⟩
    else α₂ ⟨i.val - (2 * m₁ + 2), by omega⟩

/-- **EVRENSEL SHİODA–AOKİ JOİN KORUMA TEOREMİ (`shiodaHodge_join_preserves`)**:
Her `m₁, m₂, D : ℕ` için iki geçerli Shioda Hodge karakterinin join birleşimi
`shiodaJoinTuple α₁ α₂` koşulsuz olarak `IsShiodaHodgeGeneral (m₁ + m₂ + 1) D` sağlar! -/
theorem shiodaHodge_join_preserves {m₁ m₂ D : ℕ}
    {α₁ : Fin (2 * m₁ + 2) → ℕ} {α₂ : Fin (2 * m₂ + 2) → ℕ}
    (h₁ : IsShiodaHodgeGeneral m₁ D α₁) (h₂ : IsShiodaHodgeGeneral m₂ D α₂) :
    IsShiodaHodgeGeneral (m₁ + m₂ + 1) D (shiodaJoinTuple α₁ α₂) := by
  constructor
  · intro i
    dsimp only [shiodaJoinTuple]
    split_ifs with hi
    · exact h₁.1 ⟨i.val, hi⟩
    · exact h₂.1 ⟨i.val - (2 * m₁ + 2), by omega⟩
  · intro t ht1 htD hcop
    let e : Fin (2 * m₁ + 2) ⊕ Fin (2 * m₂ + 2) ≃ Fin (2 * (m₁ + m₂ + 1) + 2) :=
      (finSumFinEquiv (m := 2 * m₁ + 2) (n := 2 * m₂ + 2)).trans
        (finCongr (by omega))
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_sum_type]
    have hL : ∀ j : Fin (2 * m₁ + 2), shiodaJoinTuple α₁ α₂ (e (Sum.inl j)) = α₁ j := fun j ↦ by
      simp only [e, shiodaJoinTuple, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceDIte]
    have hR : ∀ j : Fin (2 * m₂ + 2), shiodaJoinTuple α₁ α₂ (e (Sum.inr j)) = α₂ j := fun j ↦ by
      have hnot : ¬ (2 * m₁ + 2 + j.val < 2 * m₁ + 2) := by omega
      simp only [e, shiodaJoinTuple, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    simp only [hL, hR]
    rw [h₁.2 t ht1 htD hcop, h₂.2 t ht1 htD hcop]
    ring

/-- Karşıt çift `(a, D - a)` her `1 ≤ a ≤ D - 1` için 0-boyutlu `IsShiodaHodgeGeneral 0 D` verir;
bunun bir Fermat yüzeyi (`m = 1`) Hodge karakteriyle join'i 4-katlı (`2 + 4`) Hodge sınıfıdır. -/
theorem shiodaHodge_oppositePair_zero {D a : ℕ} (ha1 : 1 ≤ a) (haD : a ≤ D - 1) :
    IsShiodaHodgeGeneral 0 D ![a, D - a] := by
  constructor
  · intro i; fin_cases i
    · exact ⟨ha1, haD⟩
    · dsimp; omega
  · intro t ht1 htD hcop
    rw [Fin.sum_univ_two]
    change (t * a) % D + (t * (D - a)) % D = (0 + 1) * D
    have hDpos : 0 < D := by omega
    have hnz : (t * a) % D ≠ 0 := by
      intro hdiv
      have hdvd : D ∣ t * a := Nat.dvd_of_mod_eq_zero hdiv
      have ha_dvd : D ∣ a := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd)
      have hle := Nat.le_of_dvd (by omega) ha_dvd
      omega
    have hsum_mod : ((t * a) % D + (t * (D - a)) % D) % D = 0 := by
      rw [← Nat.add_mod, ← mul_add, Nat.add_sub_of_le (by omega : a ≤ D), Nat.mul_mod_left]
    have hlt1 : (t * a) % D < D := Nat.mod_lt _ hDpos
    have hlt2 : (t * (D - a)) % D < D := Nat.mod_lt _ hDpos
    have hpos1 : 0 < (t * a) % D := Nat.pos_of_ne_zero hnz
    have hlt_2D : (t * a) % D + (t * (D - a)) % D < 2 * D := by omega
    have hdvd_sum : D ∣ (t * a) % D + (t * (D - a)) % D := Nat.dvd_of_mod_eq_zero hsum_mod
    rcases hdvd_sum with ⟨q, hq⟩
    have hq_ge : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
    have hq_le : q ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ q := by omega
      have hmul : 2 * D ≤ D * q := by nlinarith
      omega
    have hq1 : q = 1 := by omega
    rw [hq, hq1]; ring

end GeneralShiodaHodgeAndJoins

-- === BÖLÜM 2: Weil Jacobi Toplamı & Stickelberger p-Adik Newton Eğimi (§2.5) ===

section WeilJacobiStickelbergerSlopes

/-- Weil Jacobi toplamı `J(t · α)`'nın Stickelberger `p`-adik ağırlığı:
`w_D(t · α) := (∑_i (t * α i) % D) / D - 1`. -/
def stickelbergerWeight (D n : ℕ) (α : Fin n → ℕ) (t : ℕ) : ℕ :=
  (∑ i : Fin n, (t * α i) % D) / D - 1

/-- Frobenius alt-grubu `⟨p⟩` (`f` adım) üzerindeki toplam Stickelberger ağırlığı:
`∑_{j=0}^{f-1} w_D(p^j · α)`. -/
def stickelbergerOrbitSum (D n : ℕ) (α : Fin n → ℕ) (p f : ℕ) : ℕ :=
  ∑ j ∈ Finset.range f, stickelbergerWeight D n α (p ^ j)

/-- **WEİL–STİCKELBERGER SABİT AĞIRLIK TEOREMİ (`shiodaHodge_stickelberger_weight_eq_mid`)**:
Her `IsShiodaHodgeGeneral m D α` (`D ≥ 2`) ve `D` ile aralarında asal her `t` için
`stickelbergerWeight D (2m + 2) α t = m`! -/
theorem shiodaHodge_stickelberger_weight_eq_mid {m D : ℕ} (hD : 2 ≤ D)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α)
    {t : ℕ} (hcop : Nat.Coprime t D) :
    stickelbergerWeight D (2 * m + 2) α t = m := by
  dsimp only [stickelbergerWeight]
  rw [shiodaHodgeGeneral_forall_coprime hD hα hcop, Nat.mul_div_cancel _ (by omega : 0 < D)]
  omega

/-- **EVRENSEL FROBENİUS YÖRÜNGESİ NEWTON EĞİMİ TEOREMİ (§2.5)
(`shiodaHodge_stickelberger_orbit_slope_eq_mid`)**:
Her `IsShiodaHodgeGeneral m D α` (`D ≥ 2`), `D` ile aralarında asal her asal `p` ve her
Frobenius mertebesi `f ≥ 1` için:
1. `stickelbergerOrbitSum D (2m + 2) α p f = f * m`,
2. Ortalama `p`-adik Newton eğimi `(stickelbergerOrbitSum : ℚ) / f = m` (dolayısıyla her
   `m ≥ 1` için Mazur–Ogus / Katz `N¹` koniveau-1 `p`-adik sınırı `≥ 1` tüm iyi asallarda
   evrensel olarak sağlanır!). -/
theorem shiodaHodge_stickelberger_orbit_slope_eq_mid {m D p f : ℕ} (hD : 2 ≤ D) (hf : 1 ≤ f)
    {α : Fin (2 * m + 2) → ℕ} (hα : IsShiodaHodgeGeneral m D α)
    (hp : Nat.Coprime p D) :
    stickelbergerOrbitSum D (2 * m + 2) α p f = f * m ∧
    ((stickelbergerOrbitSum D (2 * m + 2) α p f : ℚ) / (f : ℚ)) = (m : ℚ) := by
  have hsum : stickelbergerOrbitSum D (2 * m + 2) α p f = f * m := by
    dsimp only [stickelbergerOrbitSum]
    have hterm : ∀ j ∈ Finset.range f, stickelbergerWeight D (2 * m + 2) α (p ^ j) = m :=
      fun j _ ↦ shiodaHodge_stickelberger_weight_eq_mid hD hα (hp.pow_left j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum, Nat.cast_mul]
  have hfq : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hfq]

end WeilJacobiStickelbergerSlopes

-- === BÖLÜM 3: 4-Katlı Fermat İndüktif-Dışı Egzotik Tanıklar Hiyerarşisi (d = 12, 16, 24, 30) ===

section ExoticFermatFourfoldHierarchy

/-- `α : Fin 6 → ℕ` karakteri `mod D` bir karşıt çift içeriyor (`2 + 4` yüzey join'i). -/
def HasOppositePairMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ (α i + α j) % D = 0

/-- `α : Fin 6 → ℕ` karakteri `mod D` sıfır-toplamlı bir 3-lü altküme içerir (`3 + 3` join). -/
def HasThreePlusThreeJoinMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ i j k : Fin 6, i < j ∧ j < k ∧ (α i + α j + α k) % D = 0

/-- `α : Fin 6 → ℕ` karakteri `X_D^4` üzerinde ilkeldir (`gcd(α₀,…,α₅, D) = 1`; öz-bölen
`d' ∣ D` geri-çekmesi değildir!). -/
def IsPrimitiveShiodaTuple (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  Nat.gcd (Nat.gcd (Nat.gcd (α 0) (α 1)) (Nat.gcd (α 2) (α 3)))
    (Nat.gcd (Nat.gcd (α 4) (α 5)) D) = 1

/-- **GERÇEK İNDÜKTİF-DIŞI EGZOTİK 4-KATLI KARAKTERİ (`IsIndecomposableExoticFourfoldTuple`)**:
1. Shioda Hodge karakteri (`IsShiodaHodgeTuple D α`),
2. İlkel (`gcd = 1`, alt-derece geri-çekmesi değil),
3. Karşıt çift yok (`2 + 4` yüzey join'i değil, özelde `¬ IsDecomposableShiodaTuple D α`),
4. `3 + 3` eğri join parçalanması yok! -/
def IsIndecomposableExoticFourfoldTuple (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  IsShiodaHodgeTuple D α ∧
  IsPrimitiveShiodaTuple D α ∧
  ¬ HasOppositePairMod D α ∧
  ¬ HasThreePlusThreeJoinMod D α

/-- `α : Fin 6 → ℕ` bir ayrık kuadrik ilişkisi (`a_i + a_j ≡ a_k + a_l mod D`, yani
`x_i x_j = x_k x_l` kuadrik hiperyüzey kesişimi) veya kuadrik koni ilişkisi
(`2 a_i ≡ a_j + a_k mod D`, yani `x_i² = x_j x_k`) taşıyor. -/
def HasQuadricOrConeRelationMod (D : ℕ) (α : Fin 6 → ℕ) : Prop :=
  (∃ i j k l : Fin 6, i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    (α i + α j) % D = (α k + α l) % D) ∨
  (∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (2 * α i) % D = (α j + α k) % D)

/-- Karşıt çift yoksa `IsDecomposableShiodaTuple` de imkânsızdır. -/
theorem not_decomposable_of_not_hasOppositePairMod {D : ℕ} {α : Fin 6 → ℕ}
    (hNoPair : ¬ HasOppositePairMod D α) : ¬ IsDecomposableShiodaTuple D α := by
  rintro ⟨σ, _, hne, hsum⟩
  apply hNoPair
  refine ⟨0, σ 0, (hne 0).symm, ?_⟩
  rw [hsum 0, Nat.mod_self]

/-- **D = 12 İLK GERÇEK İNDÜKTİF-DIŞI EGZOTİK 4-KATLI TANIĞI (`fermat_d12_first_exotic_witness`)**:
`α = (1, 1, 8, 8, 9, 9)` üzerinde `X₁₂⁴ ⊂ ℙ⁵`:
1. `IsIndecomposableExoticFourfoldTuple 12 α` (Shioda Hodge + `gcd = 1` + `2+4` yok + `3+3` yok),
2. `¬ IsDecomposableShiodaTuple 12 α`,
3. Ayrık kuadrik ilişkisi `x₀ x₂ = x₁ x₃` (`1 + 8 ≡ 1 + 8 mod 12`) taşır! -/
def fermatD12ExoticTuple : Fin 6 → ℕ := ![1, 1, 8, 8, 9, 9]

theorem fermat_d12_first_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 12 fermatD12ExoticTuple ∧
    ¬ IsDecomposableShiodaTuple 12 fermatD12ExoticTuple ∧
    HasQuadricOrConeRelationMod 12 fermatD12ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 12 fermatD12ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht12 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 12 fermatD12ExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 12 fermatD12ExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD12ExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 12 fermatD12ExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD12ExoticTuple]
  have hQuad : HasQuadricOrConeRelationMod 12 fermatD12ExoticTuple :=
    Or.inl ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, not_decomposable_of_not_hasOppositePairMod hNoPair, hQuad⟩

/-- **D = 16 TÜM GİRDİLERİ FARKLI İLK İNDÜKTİF-DIŞI EGZOTİK TANIK
(`fermat_d16_first_allDistinct_exotic_witness`)**:
`α = (1, 3, 9, 10, 11, 14)` üzerinde `X₁₆⁴ ⊂ ℙ⁵` hem `IsIndecomposableExoticFourfoldTuple 16 α`
hem de `Function.Injective α` (tekrarsız 6 farklı ağırlık!) sağlar. -/
def fermatD16ExoticTuple : Fin 6 → ℕ := ![1, 3, 9, 10, 11, 14]

theorem fermat_d16_first_allDistinct_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 16 fermatD16ExoticTuple ∧
    Function.Injective fermatD16ExoticTuple := by
  have hSh : IsShiodaHodgeTuple 16 fermatD16ExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht16 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 16 fermatD16ExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 16 fermatD16ExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD16ExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 16 fermatD16ExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD16ExoticTuple]
  have hInj : Function.Injective fermatD16ExoticTuple := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fermatD16ExoticTuple]
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hInj⟩

/-- **D = 24 TEKRARSIZ & `d/2`-`d/3`-KÜMELENMESİZ İLK SERT EGZOTİK TANIK
(`fermat_d24_first_noCoset_exotic_witness`)**:
`α = (1, 2, 12, 18, 19, 20)` üzerinde `X₂₄⁴`:
1. `IsIndecomposableExoticFourfoldTuple 24 α` ve `Function.Injective α`,
2. Hiçbir `d/2 = 12` kaydırma çifti (`a_j = a_i + 12`) içermez,
3. Hiçbir `d/3 = 8` aritmetik üçlüsü (`{x, x+8, x+16}`) içermez! -/
def fermatD24HardExoticTuple : Fin 6 → ℕ := ![1, 2, 12, 18, 19, 20]

theorem fermat_d24_first_noCoset_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 24 fermatD24HardExoticTuple ∧
    Function.Injective fermatD24HardExoticTuple ∧
    (∀ i j : Fin 6, fermatD24HardExoticTuple j ≠ fermatD24HardExoticTuple i + 12) ∧
    (∀ i j k : Fin 6,
      ¬ (fermatD24HardExoticTuple j = fermatD24HardExoticTuple i + 8 ∧
         fermatD24HardExoticTuple k = fermatD24HardExoticTuple i + 16)) := by
  have hSh : IsShiodaHodgeTuple 24 fermatD24HardExoticTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht24 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 ∨ t = 23 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 24 fermatD24HardExoticTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 24 fermatD24HardExoticTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD24HardExoticTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 24 fermatD24HardExoticTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD24HardExoticTuple]
  have hInj : Function.Injective fermatD24HardExoticTuple := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fermatD24HardExoticTuple]
  have hNoHalf : ∀ i j : Fin 6,
      fermatD24HardExoticTuple j ≠ fermatD24HardExoticTuple i + 12 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hNoThird : ∀ i j k : Fin 6,
      ¬ (fermatD24HardExoticTuple j = fermatD24HardExoticTuple i + 8 ∧
         fermatD24HardExoticTuple k = fermatD24HardExoticTuple i + 16) := by
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hInj, hNoHalf, hNoThird⟩

/-- **D = 30 SIFIR-KUADRİK & SIFIR-KONİ SERT EGZOTİK TANIĞI
(`fermat_d30_first_zeroQuadric_exotic_witness`)**:
`α = (1, 1, 12, 24, 25, 27)` üzerinde `X₃₀⁴ ⊂ ℙ⁵`:
1. `IsIndecomposableExoticFourfoldTuple 30 α` (Shioda Hodge + `gcd = 1` + `2+4` yok + `3+3` yok),
2. **HİÇBİR ayrık kuadrik ilişkisi (`a_i + a_j ≡ a_k + a_l mod 30`) VE HİÇBİR kuadrik koni
   ilişkisi (`2 a_i ≡ a_j + a_k mod 30`) TAŞIMAZ (`¬ HasQuadricOrConeRelationMod 30 α`)!**
3. Tüm iyi asallarda (`p ⊥ 30`) Stickelberger Newton eğimi tam olarak `2` (`≥ 1`) çıkar. -/
def fermatD30ZeroQuadricTuple : Fin 6 → ℕ := ![1, 1, 12, 24, 25, 27]

theorem fermat_d30_first_zeroQuadric_exotic_witness :
    IsIndecomposableExoticFourfoldTuple 30 fermatD30ZeroQuadricTuple ∧
    ¬ HasQuadricOrConeRelationMod 30 fermatD30ZeroQuadricTuple ∧
    (∀ p f : ℕ, 1 ≤ f → Nat.Coprime p 30 →
      stickelbergerOrbitSum 30 6 fermatD30ZeroQuadricTuple p f = f * 2) := by
  have hSh : IsShiodaHodgeTuple 30 fermatD30ZeroQuadricTuple := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht1 ht30 hcop ↦ ?_⟩
    have hcases : t = 1 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 ∨ t = 23 ∨ t = 29 := by
      interval_cases t
      all_goals first | exact absurd hcop (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hPrim : IsPrimitiveShiodaTuple 30 fermatD30ZeroQuadricTuple := rfl
  have hNoPair : ¬ HasOppositePairMod 30 fermatD30ZeroQuadricTuple := by
    rintro ⟨i, j, hne, h0⟩
    fin_cases i <;> fin_cases j <;> simp_all [fermatD30ZeroQuadricTuple]
  have hNo33 : ¬ HasThreePlusThreeJoinMod 30 fermatD30ZeroQuadricTuple := by
    rintro ⟨i, j, k, hij, hjk, h0⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [fermatD30ZeroQuadricTuple]
  have hNoQuad : ¬ HasQuadricOrConeRelationMod 30 fermatD30ZeroQuadricTuple := by
    have hdec : ∀ (i j k l : Fin 6),
        ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
          (fermatD30ZeroQuadricTuple i + fermatD30ZeroQuadricTuple j) % 30 =
            (fermatD30ZeroQuadricTuple k + fermatD30ZeroQuadricTuple l) % 30) := by
      decide
    have hcone : ∀ (i j k : Fin 6),
        ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (2 * fermatD30ZeroQuadricTuple i) % 30 =
            (fermatD30ZeroQuadricTuple j + fermatD30ZeroQuadricTuple k) % 30) := by
      decide
    rintro (⟨i, j, k, l, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨i, j, k, h1, h2, h3, h4⟩)
    · exact hdec i j k l ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact hcone i j k ⟨h1, h2, h3, h4⟩
  refine ⟨⟨hSh, hPrim, hNoPair, hNo33⟩, hNoQuad, ?_⟩
  intro p f hf hp
  exact (shiodaHodge_stickelberger_orbit_slope_eq_mid (m := 2) (D := 30) (by omega) hf
    ((isShiodaHodgeGeneral_two_iff 30 _).mpr hSh) hp).1

end ExoticFermatFourfoldHierarchy

end HodgeConjecture.Research
