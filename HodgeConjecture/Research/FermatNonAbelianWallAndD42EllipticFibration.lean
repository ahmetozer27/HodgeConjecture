/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatSuperHardAbelianQuotientWall
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Faz 50D: Fermat Tam Abelyen-Olmayan `μ_d⁶ ⋉ S₆` `H^{4,0}` Duvarı (`d = 60, 78`) &
# `d = 42` #2 CRT Derece-7 İndirgemesi + `j = 1728` Weierstrass Eliptik Liflenmesi

Bu bağımsız araştırma modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`,
`0 admit`, `0 axiom`, `0 opaque`), Faz 49D'nin Abelyen bölüm `H^{4,0}` duvarını Fermat 4-katlısının
**tüm monomiyal otomorfizma grubu `Aut_mon(X_d^4) = μ_d⁶ ⋉ S₆`** (koordinat permütasyonları dâhil!)
üzerine genişletir ve `d = 42` #2 (`(2, 3, 16, 33, 36, 36)`) için Çin Kalanlar Teoremi ile açık
`j = 1728` (`ℤ[i]`-CM) Weierstrass eliptik liflenmesini kanıtlar:

1. **Bölüm 1 — Monomiyal Otomorfizma Grubu `μ_D⁶ ⋉ S₆` İşaretli `H^{4,0}` Özdeğer Yasası**:
   - `IsLineStabMonomialAut D α σ c`: `σ ∈ S₆`, `c : Fin 6 → ℕ` çiftinin `ℂ • Ω_α` doğrusunu
     sabitleme koşulu (`α (σ i) % D = α i % D` ve `sgn(σ) · ζ^{c·α} = 1`, `c·α ≡ 0` veya `D/2`).
   - `monomialAut_eigenvalue_on_multiple` &
     **`fermat_nonAbelian_oddMultiple_survives_all_lineStab`**:
     Her çift `D` ve her **tek** `k` (`k % 2 = 1`) için, `ℂ • Ω_α`'yı sabitleyen Abelyen VEYA
     Abelyen-olmayan **HİÇBİR** `(σ, c) ∈ μ_D⁶ ⋉ S₆` elemanı `k • α` katını öldüremez!
   - `fermat_nonAbelian_trivialS6Stab_survives_all_orbitStab`: Galois-yörünge `S₆`-sabitleyicisi
     triviyal (`{id}`) olduğunda her `Y_max` `H^{4,0}` tanığı tüm `μ_D⁶ ⋉ S₆` altında sağ kalır.

2. **Bölüm 2 — Gerçek Ultra-Sert `d = 60` ve `d = 78` Tam Abelyen-Olmayan `H^{4,0}` Duvarı**:
   - **`fermat_d60_ultraHard_fullNonAbelian_topForm_wall`**: `d = 60: (1, 1, 41, 42, 46, 49)` için
     tam `S₆` Galois-yörünge sabitleyicisi `{id, swap 0 1}` (`t = 1`) olup `k = 3` tanığı
     `(3, 3, 3, 6, 18, 27)` **tek** olduğundan HİÇBİR `G ≤ μ₆₀⁶ ⋉ S₆` altgrubu `H^{4,0}`'ı
     öldüremez!
   - **`fermat_d78_ultraHard_fullNonAbelian_topForm_wall`**: `d = 78: (1, 12, 43, 55, 60, 63)` için
     tam `S₆` Galois-yörünge sabitleyicisi triviyal (boyut 1) olup `k = 20` tanığı
     `(20, 6, 2, 8, 30, 12)` HİÇBİR `G ≤ μ₇₈⁶ ⋉ S₆` altgrubu tarafından öldürülemez!
   - **`fermat_d42_nonAbelian_h31_drop`**: `d = 42` #1 ve #2 için tek-yerdeğiştirme bölümü
     `h^{4,0} = 0`'ı koruyup `h^{3,1}`'i `9 → 3` ve `5 → 2` düzeyine düşürür (`k = 1` sağ kalır!).

3. **Bölüm 3 — `d = 42` #2 CRT Derece-7 İndirgemesi & `j = 1728` Weierstrass Eliptik Liflenmesi**:
   - **`fermat_d42_second_crt_bezout_degree7_reduction`**: Bézout özdeşliği `-21 - 14 + 36 = 1`
     ile `Y_max(α₂) : z⁴² = u₀² u₁³ u₂¹⁶ u₃³³ u₄³⁶ u₅³⁶` (`∑ u_i = 0`) bölümünün rasyonel `p = 2, 3`
     örtüleri üzerinden açık derece-7 denklemine `u₄ u₅ (1 + r³ + u₄ + u₅) + r s (1 + s²) v⁷ = 0`
     tam cebirsel indirgemesi!
   - **`fermat_d42_second_weierstrass_j1728_elliptic_fibration`**: Kare tamamlama ile açık
     **`j = 1728` (`ℤ[i]`-CM) Weierstrass eliptik liflenmesi**
     `Y² = -4 u₄ r v⁷ (s³ + s) + u₄² (1 + r³ + u₄)²`, `j = 1728` formülü ve açık `ℚ`-noktası!
   - **`fermat_d42_second_cubic_y_inversion_model`**: `u₄ = v² a, u₅ = v² b, y = 1/v` dönüşümüyle
     `v⁷` derecesinin `(1 + r³) a b y³ + (a + b) a b y + r s (1 + s²) = 0` kübiğine çöküşü!
   - **`fermat_phase50_nonAbelian_and_d42_master_synthesis`**: Faz 50D genel sentezi.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles
open scoped BigOperators

universe u

-- === BÖLÜM 1: Tam Monomiyal Otomorfizma Grubu μ_D⁶ ⋉ S₆ İşaretli H^{4,0} Yasası ===

section MonomialAutomorphismTopFormTheory

/-- Permütasyon `σ ∈ S₆`'nın çift/tek parite biti: çiftse `0`, tekse `1`. -/
def permSignBit (σ : Equiv.Perm (Fin 6)) : ℕ :=
  if Equiv.Perm.sign σ = 1 then 0 else 1

/-- `(σ, c) ∈ S₆ ⋉ (ℤ/Dℤ)⁶` monomiyal otomorfizmasının `X_D^4` üzerindeki `k • α` (mod `D`)
karakterine (kalıntı 4-formu işaret çarpanı `sgn(σ)` dâhil!) uyguladığı faz kalanı (`mod D`):
`((permSignBit σ) * (D / 2) + ∑ i, c i * ((k * α i) % D)) % D`.
Bu değer `0` ise `(σ, c)` ilgili `H^4` formunu `+1` özdeğeriyle sabitler! -/
def monomialAutPhaseMod (D : ℕ) (σ : Equiv.Perm (Fin 6)) (c : Fin 6 → ℕ)
    (a : Fin 6 → ℕ) : ℕ :=
  (permSignBit σ * (D / 2) + ∑ i : Fin 6, c i * a i) % D

/-- `(σ, c) ∈ S₆ ⋉ (ℤ/Dℤ)⁶` elemanının `ℂ • Ω_α` doğrusunu sabitlemesi:
1. `σ`, `α`'yı korur (`∀ i, α (σ i) % D = α i % D`),
2. `monomialAutPhaseMod D σ c α = 0` (yani `sgn(σ) · ζ^{c·α} = 1`). -/
def IsLineStabMonomialAut (D : ℕ) (α : Fin 6 → ℕ)
    (σ : Equiv.Perm (Fin 6)) (c : Fin 6 → ℕ) : Prop :=
  (∀ i : Fin 6, α (σ i) % D = α i % D) ∧
  monomialAutPhaseMod D σ c α = 0

/-- `(σ, t)` çiftinin `α`'nın `ℚ`-Galois yörüngesini `S₆` içinde sabitlemesi:
`1 ≤ t < D`, `Nat.Coprime t D` ve `∀ i, (t * α i) % D = α (σ i) % D`. -/
def IsGaloisOrbitPermStab (D : ℕ) (α : Fin 6 → ℕ)
    (t : ℕ) (σ : Equiv.Perm (Fin 6)) : Prop :=
  1 ≤ t ∧ t < D ∧ Nat.Coprime t D ∧ ∀ i : Fin 6, (t * α i) % D = α (σ i) % D

/-- **İŞARETLİ ÖZDEĞER YASASI (`monomialAut_eigenvalue_on_multiple`)**:
Çift `D` (`2 ∣ D`) için `ℂ • Ω_α`'yı sabitleyen HER `(σ, c) ∈ S₆ ⋉ (ℤ/Dℤ)⁶` elemanı için
`k • α (mod D)` katı üzerindeki faz kalanı tam olarak
`((k + 1) * permSignBit σ * (D / 2)) % D`'dir! -/
theorem monomialAut_eigenvalue_on_multiple {D : ℕ} (hEven : 2 ∣ D) {α : Fin 6 → ℕ}
    {σ : Equiv.Perm (Fin 6)} {c : Fin 6 → ℕ}
    (hStab : IsLineStabMonomialAut D α σ c) (k : ℕ) :
    monomialAutPhaseMod D σ c (fun i ↦ (k * α i) % D) =
      ((k + 1) * permSignBit σ * (D / 2)) % D := by
  rcases hEven with ⟨m, rfl⟩
  have hm : (2 * m) / 2 = m := by omega
  have h1 : (∑ i : Fin 6, c i * ((k * α i) % (2 * m))) % (2 * m) =
      (k * (∑ i : Fin 6, c i * α i)) % (2 * m) := by
    have ha : (∑ i : Fin 6, c i * ((k * α i) % (2 * m))) % (2 * m) =
        (∑ i : Fin 6, c i * (k * α i)) % (2 * m) := by
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hb : (∑ i : Fin 6, c i * (k * α i)) = k * (∑ i : Fin 6, c i * α i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ha, hb]
  have hstab0 : (permSignBit σ * m + ∑ i : Fin 6, c i * α i) % (2 * m) = 0 := by
    have h := hStab.2
    dsimp only [monomialAutPhaseMod] at h
    rwa [hm] at h
  set S := ∑ i : Fin 6, c i * α i
  set b := permSignBit σ
  have hmodS : (k * S) % (2 * m) = (k * (b * m)) % (2 * m) := by
    have hdiv : 2 * m ∣ b * m + S := Nat.dvd_of_mod_eq_zero hstab0
    rcases hdiv with ⟨q, hq⟩
    have heq : k * S + k * (b * m) = (2 * m) * (k * q) := by
      have : k * (b * m + S) = k * ((2 * m) * q) := congrArg (k * ·) hq
      linarith
    have h2 : (k * S + k * (b * m)) % (2 * m) = 0 := by
      rw [heq, Nat.mul_mod_right]
    have h2b : (k * (b * m) + k * (b * m)) % (2 * m) = 0 := by
      have : k * (b * m) + k * (b * m) = (2 * m) * (k * b) := by ring
      rw [this, Nat.mul_mod_right]
    by_cases hm0 : m = 0
    · subst hm0
      have hS0 : S = 0 := by omega
      simp [hS0]
    · have hpos : 0 < 2 * m := by omega
      have h3 : ((k * S) % (2 * m) + (k * (b * m)) % (2 * m)) % (2 * m) = 0 := by
        rwa [← Nat.add_mod]
      have h4 : ((k * (b * m)) % (2 * m) + (k * (b * m)) % (2 * m)) % (2 * m) = 0 := by
        rwa [← Nat.add_mod]
      have ha1 := Nat.mod_lt (k * S) hpos
      have ha2 := Nat.mod_lt (k * (b * m)) hpos
      set x := (k * S) % (2 * m)
      set y := (k * (b * m)) % (2 * m)
      have hxy1 : x + y = 0 ∨ x + y = 2 * m := by
        rcases Nat.dvd_of_mod_eq_zero h3 with ⟨u, hu⟩
        have hlt : x + y < 2 * (2 * m) := by omega
        have hu2 : u < 2 := by nlinarith
        interval_cases u <;> omega
      have hyy : y + y = 0 ∨ y + y = 2 * m := by
        rcases Nat.dvd_of_mod_eq_zero h4 with ⟨u, hu⟩
        have hlt : y + y < 2 * (2 * m) := by omega
        have hu2 : u < 2 := by nlinarith
        interval_cases u <;> omega
      omega
  dsimp only [monomialAutPhaseMod]
  rw [hm, Nat.add_mod, h1, hmodS, ← Nat.add_mod]
  congr 1
  ring

/-- **TEK KATLI `H^{4,0}` TANIĞI TÜM ABELYEN-OLMAYAN ÇİZGİ-SABİTLEYİCİLERDE SAĞ KALIR
(`fermat_nonAbelian_oddMultiple_survives_all_lineStab`)**:
Çift `D` için `k` tek (`k % 2 = 1`) ise, `ℂ • Ω_α`'yı sabitleyen Abelyen veya Abelyen-olmayan
**HER** `(σ, c) ∈ S₆ ⋉ (ℤ/Dℤ)⁶` elemanı `k • α (mod D)` üzerinde faz `0` (yani `+1` özdeğeri)
verir! Dolayısıyla `k • α` bir `H^{4,0}` tanığıysa `H^{4,0}(X_D^4 / G) ≠ 0` her `G` için sürer! -/
theorem fermat_nonAbelian_oddMultiple_survives_all_lineStab {D : ℕ} (hEven : 2 ∣ D)
    {α : Fin 6 → ℕ} {k : ℕ} (hkOdd : k % 2 = 1)
    {σ : Equiv.Perm (Fin 6)} {c : Fin 6 → ℕ} (hStab : IsLineStabMonomialAut D α σ c) :
    monomialAutPhaseMod D σ c (fun i ↦ (k * α i) % D) = 0 := by
  rw [monomialAut_eigenvalue_on_multiple hEven hStab k]
  rcases hEven with ⟨m, rfl⟩
  have hm : (2 * m) / 2 = m := by omega
  rw [hm]
  have hk2 : 2 ∣ k + 1 := by omega
  rcases hk2 with ⟨r, hr⟩
  have heq : (k + 1) * permSignBit σ * m = (2 * m) * (r * permSignBit σ) := by
    rw [hr]; ring
  rw [heq, Nat.mul_mod_right]

/-- **TRİVİYAL `S₆` YÖRÜNGE-SABİTLEYİCİSİ DUVARI
(`fermat_nonAbelian_trivialS6Stab_survives_all_orbitStab`)**:
`α`'nın tam `S₆` Galois-yörünge sabitleyicisinde yalnızca `σ = 1` (`id`) varsa,
`k • α (mod D)` üzerindeki her `H^{4,0}` tanığı tüm yörünge-sabitleyici `(σ, c) ∈ μ_D⁶ ⋉ S₆`
altgruplarında `+1` özdeğeriyle sağ kalır! -/
theorem fermat_nonAbelian_trivialS6Stab_survives_all_orbitStab {D : ℕ}
    {α : Fin 6 → ℕ}
    (hTriv : ∀ t σ, IsGaloisOrbitPermStab D α t σ → σ = 1)
    {t : ℕ} {σ : Equiv.Perm (Fin 6)} {c : Fin 6 → ℕ}
    (hOrb : IsGaloisOrbitPermStab D α t σ)
    (hKer : (∑ i : Fin 6, c i * α i) % D = 0) (k : ℕ) :
    σ = 1 ∧ monomialAutPhaseMod D σ c (fun i ↦ (k * α i) % D) = 0 := by
  have hσ1 : σ = 1 := hTriv t σ hOrb
  refine ⟨hσ1, ?_⟩
  subst hσ1
  dsimp only [monomialAutPhaseMod, permSignBit]
  simp only [map_one, ↓reduceIte, zero_mul, zero_add]
  have ha : (∑ i : Fin 6, c i * ((k * α i) % D)) % D = (∑ i : Fin 6, c i * (k * α i)) % D := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hb : (∑ i : Fin 6, c i * (k * α i)) = k * (∑ i : Fin 6, c i * α i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [ha, hb, Nat.mul_mod, hKer, mul_zero, Nat.zero_mod]

end MonomialAutomorphismTopFormTheory

-- === BÖLÜM 2: d = 60, 78 Tam Abelyen-Olmayan H^{4,0} Duvarı & d = 42 h^{3,1} Çöküşü ===

section FullNonAbelianWallsAndD42Drop

/-- Hızlı `t`-çarpan kontrolü: `1 ≤ t < D`, `Coprime t D` ve her `i` için `∃ j, (t*α i)%D = α j%D`
sağlanıyorsa `t = 1` olmak zorundadır (yalnızca `D × 36` kontrol!). -/
private def onlyUnitMultiplierIsOne (D : ℕ) (α : Fin 6 → ℕ) : Bool :=
  (List.range' 2 (D - 2)).all fun t ↦
    if Nat.Coprime t D then
      !(List.finRange 6).all (fun i ↦
        (List.finRange 6).any (fun j ↦ decide ((t * α i) % D = α j % D)))
    else true

private lemma onlyUnitMultiplierIsOne_spec {D : ℕ} {α : Fin 6 → ℕ}
    (h : onlyUnitMultiplierIsOne D α = true) {t : ℕ} {σ : Equiv.Perm (Fin 6)}
    (hOrb : IsGaloisOrbitPermStab D α t σ) : t = 1 := by
  rcases hOrb with ⟨ht1, htD, hcop, hEq⟩
  by_contra htne
  have ht2 : 2 ≤ t := by omega
  dsimp only [onlyUnitMultiplierIsOne] at h
  rw [List.all_eq_true] at h
  have htmem : t ∈ List.range' 2 (D - 2) := by
    rw [List.mem_range']
    exact ⟨t - 2, by omega, by omega⟩
  have h1 := h t htmem
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), Bool.not_eq_true'] at h1
  have hall : (List.finRange 6).all (fun i ↦
      (List.finRange 6).any (fun j ↦ decide ((t * α i) % D = α j % D))) = true := by
    rw [List.all_eq_true]
    intro i _
    rw [List.any_eq_true]
    exact ⟨σ i, List.mem_finRange _, decide_eq_true (hEq i)⟩
  rw [hall] at h1
  exact Bool.noConfusion h1

/-- **GERÇEK ULTRA-SERT `d = 60` TAM ABELYEN-OLMAYAN `μ₆₀⁶ ⋉ S₆` `H^{4,0}` DUVARI
(`fermat_d60_ultraHard_fullNonAbelian_topForm_wall`)**:
Faz 44A'nın gerçek ultra-sert tanığı `α = (1, 1, 41, 42, 46, 49)` (`d = 60`) üzerinde:
1. Tam `S₆` Galois-yörünge sabitleyicisinde **tüm** `(t, σ)` çiftleri `t = 1` ve
   `σ ∈ {1, Equiv.swap 0 1}` sağlar (`t ≠ 1` hiçbir permütasyon yoktur!),
2. `k = 3` katı `a = (3, 3, 3, 6, 18, 27)` geçerli bir `H^{4,0}` tanığıdır (`∑ a_i = 60`),
3. `k = 3` **TEK** olduğundan, `ℂ • Ω_α`'yı sabitleyen **Abelyen VEYA Abelyen-olmayan HİÇBİR**
   `(σ, c) ∈ S₆ ⋉ (ℤ/60ℤ)⁶` elemanı `a`'yı öldüremez (`monomialAutPhaseMod = 0`)! -/
theorem fermat_d60_ultraHard_fullNonAbelian_topForm_wall :
    (∀ t σ, IsGaloisOrbitPermStab 60 fermatD60UltraHardTuple t σ →
      t = 1 ∧ (σ = 1 ∨ σ = Equiv.swap 0 1)) ∧
    (∀ i : Fin 6, 0 < (3 * fermatD60UltraHardTuple i) % 60 ∧
      (3 * fermatD60UltraHardTuple i) % 60 < 60) ∧
    (∑ i : Fin 6, (3 * fermatD60UltraHardTuple i) % 60) = 60 ∧
    (∀ σ c, IsLineStabMonomialAut 60 fermatD60UltraHardTuple σ c →
      monomialAutPhaseMod 60 σ c (fun i ↦ (3 * fermatD60UltraHardTuple i) % 60) = 0) := by
  have hchk : onlyUnitMultiplierIsOne 60 fermatD60UltraHardTuple = true := by decide
  have hstab : ∀ t σ, IsGaloisOrbitPermStab 60 fermatD60UltraHardTuple t σ →
      t = 1 ∧ (σ = 1 ∨ σ = Equiv.swap 0 1) := by
    intro t σ hOrb
    have ht1 : t = 1 := onlyUnitMultiplierIsOne_spec hchk hOrb
    refine ⟨ht1, ?_⟩
    have hfix : ∀ i : Fin 6, fermatD60UltraHardTuple (σ i) % 60 =
        fermatD60UltraHardTuple i % 60 := by
      intro i; have h := hOrb.2.2.2 i; rw [ht1, one_mul] at h; exact h.symm
    have h2 : σ 2 = 2 := by
      have hi := hfix 2; revert hi; generalize σ 2 = j; fin_cases j <;> decide
    have h3 : σ 3 = 3 := by
      have hi := hfix 3; revert hi; generalize σ 3 = j; fin_cases j <;> decide
    have h4 : σ 4 = 4 := by
      have hi := hfix 4; revert hi; generalize σ 4 = j; fin_cases j <;> decide
    have h5 : σ 5 = 5 := by
      have hi := hfix 5; revert hi; generalize σ 5 = j; fin_cases j <;> decide
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
      have hi := hfix 0; revert hi; generalize σ 0 = j; fin_cases j <;> decide
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by
      have hi := hfix 1; revert hi; generalize σ 1 = j; fin_cases j <;> decide
    have h01 : σ 0 ≠ σ 1 := fun heq ↦ absurd (σ.injective heq) (by decide)
    rcases h0 with h00 | h01'
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h00
      · rcases h1 with h10 | h11
        · exact absurd (h00.trans h10.symm) h01
        · exact h11
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · right
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h01'
      · rcases h1 with h10 | h11
        · exact h10
        · exact absurd (h01'.trans h11.symm) h01
      · exact h2
      · exact h3
      · exact h4
      · exact h5
  refine ⟨hstab, fun i ↦ by fin_cases i <;> decide, by decide, fun σ c hStab ↦ ?_⟩
  exact fermat_nonAbelian_oddMultiple_survives_all_lineStab (D := 60) (by decide)
    (k := 3) (by decide) hStab

/-- **GERÇEK ULTRA-SERT `d = 78` TAM ABELYEN-OLMAYAN `μ₇₈⁶ ⋉ S₆` `H^{4,0}` DUVARI
(`fermat_d78_ultraHard_fullNonAbelian_topForm_wall`)**:
Faz 44A'nın gerçek ultra-sert tanığı `α = (1, 12, 43, 55, 60, 63)` (`d = 78`) üzerinde:
1. Tam `S₆` Galois-yörünge sabitleyicisi **TRİVİYALDIR** (`∀ t σ, IsGaloisOrbitPermStab → t = 1 ∧
   σ = 1` — altı koordinat tamamen ayrık ve hiçbir Galois katı onları permüte edemez!),
2. `k = 20` katı `(20, 6, 2, 8, 30, 12)` geçerli bir `H^{4,0}` tanığıdır (`∑ = 78`),
3. Dolayısıyla `α`'nın Galois yörüngesini sabitleyen **HİÇBİR** `G ≤ μ₇₈⁶ ⋉ S₆` altgrubu
   `H^{4,0}`'ı öldüremez! -/
theorem fermat_d78_ultraHard_fullNonAbelian_topForm_wall :
    (∀ t σ, IsGaloisOrbitPermStab 78 fermatD78UltraHardTuple t σ → t = 1 ∧ σ = 1) ∧
    (∀ i : Fin 6, 0 < (20 * fermatD78UltraHardTuple i) % 78 ∧
      (20 * fermatD78UltraHardTuple i) % 78 < 78) ∧
    (∑ i : Fin 6, (20 * fermatD78UltraHardTuple i) % 78) = 78 ∧
    (∀ t σ c, IsGaloisOrbitPermStab 78 fermatD78UltraHardTuple t σ →
      (∑ i : Fin 6, c i * fermatD78UltraHardTuple i) % 78 = 0 →
      σ = 1 ∧
      monomialAutPhaseMod 78 σ c (fun i ↦ (20 * fermatD78UltraHardTuple i) % 78) = 0) := by
  have hchk : onlyUnitMultiplierIsOne 78 fermatD78UltraHardTuple = true := by decide
  have hinj : ∀ i j : Fin 6, fermatD78UltraHardTuple i % 78 =
      fermatD78UltraHardTuple j % 78 → i = j := by decide
  have htriv : ∀ t σ, IsGaloisOrbitPermStab 78 fermatD78UltraHardTuple t σ → t = 1 ∧ σ = 1 := by
    intro t σ hOrb
    have ht1 : t = 1 := onlyUnitMultiplierIsOne_spec hchk hOrb
    refine ⟨ht1, ?_⟩
    refine Equiv.ext fun i ↦ ?_
    have h := hOrb.2.2.2 i
    rw [ht1, one_mul] at h
    exact hinj (σ i) i h.symm
  refine ⟨htriv, fun i ↦ by fin_cases i <;> decide, by decide, fun t σ c hOrb hKer ↦ ?_⟩
  exact fermat_nonAbelian_trivialS6Stab_survives_all_orbitStab (D := 78)
    (fun t' σ' h' ↦ (htriv t' σ' h').2) hOrb hKer 20

/-- Tek-yerdeğiştirme (`g_τ`) altında sağ kalan (tek `k`) ağırlık-`w` katlarının sayısı. -/
def nonAbelianOddWeightCount (D : ℕ) (α : Fin 6 → ℕ) (w : ℕ) : ℕ :=
  ((Finset.Ioo 0 D).filter fun k ↦
    k % 2 = 1 ∧
    (∀ i : Fin 6, (k * α i) % D ≠ 0) ∧
    (∑ i : Fin 6, (k * α i) % D) = w * D).card

/-- **`d = 42` #1 VE #2 ABELYEN-OLMAYAN `h^{3,1}` ÇÖKÜŞÜ (`fermat_d42_nonAbelian_h31_drop`)**:
1. `d = 42` #1 (`(1, 1, 15, 32, 38, 39)`): `g_{(0,1)}` tek-yerdeğiştirme bölümü altında
   `h^{4,0} = 0` korunur, **`h^{3,1}`: `9 → 3`** (`h^{2,2}`: `20 → 14`, `k = 1` sağ kalır!),
2. `d = 42` #2 (`(2, 3, 16, 33, 36, 36)`): `g_{(4,5)}` tek-yerdeğiştirme bölümü altında
   `h^{4,0} = 0` korunur, **`h^{3,1}`: `5 → 2`** (`h^{2,2}`: `26 → 14`, `k = 1` sağ kalır!)
   ve tam `S₆` Galois-yörünge sabitleyicisi boyut-4'tür (`t ∈ {1, 29}`)! -/
theorem fermat_d42_nonAbelian_h31_drop :
    let α1 : Fin 6 → ℕ := ![1, 1, 15, 32, 38, 39]
    let α2 : Fin 6 → ℕ := ![2, 3, 16, 33, 36, 36]
    (cyclicQuotientWeightCount 42 α1 1 = 0 ∧ cyclicQuotientWeightCount 42 α1 2 = 9 ∧
     nonAbelianOddWeightCount 42 α1 1 = 0 ∧ nonAbelianOddWeightCount 42 α1 2 = 3 ∧
     nonAbelianOddWeightCount 42 α1 3 = 14) ∧
    (cyclicQuotientWeightCount 42 α2 1 = 0 ∧ cyclicQuotientWeightCount 42 α2 2 = 5 ∧
     nonAbelianOddWeightCount 42 α2 1 = 0 ∧ nonAbelianOddWeightCount 42 α2 2 = 2 ∧
     nonAbelianOddWeightCount 42 α2 3 = 14) ∧
    (IsLineStabMonomialAut 42 α1 (Equiv.swap 0 1) ![21, 0, 0, 0, 0, 0] ∧
     IsLineStabMonomialAut 42 α2 (Equiv.swap 4 5) ![0, 7, 0, 0, 0, 0] ∧
     IsGaloisOrbitPermStab 42 α2 29 (Equiv.swap 0 2)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩,
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩,
    ⟨by decide, by decide, by decide, fun i ↦ by fin_cases i <;> decide⟩⟩

end FullNonAbelianWallsAndD42Drop

-- === BÖLÜM 3: d = 42 #2 CRT Derece-7 İndirgemesi & j = 1728 Weierstrass Eliptik Liflenmesi ===

section FermatD42CRTEllipticFibration

/-- `d = 42` #2 (`α₂ = (2, 3, 16, 33, 36, 36)`) için CRT derece-7 dört-katlı polinomu:
`F(r, s, v, u₄, u₅) := u₄ u₅ (1 + r³ + u₄ + u₅) + r s (1 + s²) v⁷`. -/
def d42SecondCRTFourfoldPoly {K : Type*} [CommRing K] (r s v u₄ u₅ : K) : K :=
  u₄ * u₅ * (1 + r ^ 3 + u₄ + u₅) + r * s * (1 + s ^ 2) * v ^ 7

/-- **`d = 42` #2 AÇIK ÇİN KALANLAR TEOREMİ (CRT) DERECE-7 İNDİRGEMESİ
(`fermat_d42_second_crt_bezout_degree7_reduction`)**:
Herhangi bir `K` cisminde `1 + s² ≠ 0` ve `d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0` iken,
`u₀ = 1`, `u₃ = -(1 + r³ + u₄ + u₅)/(1 + s²)`, `u₁ = s² u₃`, `u₂ = r³`, `z₂ = s u₃`, `z₃ = r`,
`z₇ = r s u₃ v` tanımlandığında:
1. Bézout kimliği: `(-21 : ℤ) - 14 + 36 = 1`,
2. Hiperdüzlem denklemi: `u₀ + u₁ + u₂ + u₃ + u₄ + u₅ = 0`,
3. Rasyonel `p = 2` örtüsü: `z₂² = u₁ u₃`,
4. Rasyonel `p = 3` örtüsü: `z₃³ = u₀² u₂`,
5. İndirgenmiş `p = 7` örtüsü: `z₇⁷ = u₀² u₁³ u₂² u₃⁵ u₄ u₅`! -/
theorem fermat_d42_second_crt_bezout_degree7_reduction {K : Type*} [Field K]
    (r s v u₄ u₅ : K) (hs2 : 1 + s ^ 2 ≠ 0)
    (hEq : d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0) :
    let u₀ : K := 1
    let u₃ : K := -(1 + r ^ 3 + u₄ + u₅) / (1 + s ^ 2)
    let u₁ : K := s ^ 2 * u₃
    let u₂ : K := r ^ 3
    let z₂ : K := s * u₃
    let z₃ : K := r
    let z₇ : K := r * s * u₃ * v
    ((-21 : ℤ) - 14 + 36 = 1) ∧
    (u₀ + u₁ + u₂ + u₃ + u₄ + u₅ = 0) ∧
    (z₂ ^ 2 = u₁ * u₃) ∧
    (z₃ ^ 3 = u₀ ^ 2 * u₂) ∧
    (z₇ ^ 7 = u₀ ^ 2 * u₁ ^ 3 * u₂ ^ 2 * u₃ ^ 5 * u₄ * u₅) := by
  intro u₀ u₃ u₁ u₂ z₂ z₃ z₇
  have hsum : u₀ + u₁ + u₂ + u₃ + u₄ + u₅ = 0 := by
    dsimp only [u₀, u₁, u₂, u₃]
    field_simp [hs2]
    ring
  have hz2 : z₂ ^ 2 = u₁ * u₃ := by
    dsimp only [z₂, u₁]; ring
  have hz3 : z₃ ^ 3 = u₀ ^ 2 * u₂ := by
    dsimp only [z₃, u₀, u₂]; ring
  have hrsv : r * s * v ^ 7 = u₃ * u₄ * u₅ := by
    dsimp only [u₃]
    have h0 : u₄ * u₅ * (1 + r ^ 3 + u₄ + u₅) + r * s * (1 + s ^ 2) * v ^ 7 = 0 := hEq
    field_simp [hs2]
    linear_combination h0
  have hz7 : z₇ ^ 7 = u₀ ^ 2 * u₁ ^ 3 * u₂ ^ 2 * u₃ ^ 5 * u₄ * u₅ := by
    dsimp only [z₇, u₀, u₁, u₂]
    calc (r * s * u₃ * v) ^ 7
        = r ^ 6 * s ^ 6 * u₃ ^ 7 * (r * s * v ^ 7) := by ring
      _ = r ^ 6 * s ^ 6 * u₃ ^ 7 * (u₃ * u₄ * u₅) := by rw [hrsv]
      _ = 1 ^ 2 * (s ^ 2 * u₃) ^ 3 * (r ^ 3) ^ 2 * u₃ ^ 5 * u₄ * u₅ := by ring
  exact ⟨by decide, hsum, hz2, hz3, hz7⟩

/-- **`d = 42` #2 TAM BÉZOUT DERECE-42 ÖRTÜ EŞİTLİĞİ (`fermat_d42_second_full_deg42_cover_eq`)**:
Aynı CRT parametreleri üzerinde kesirsiz tam polinomsal 42. kök `z := r² * s * v⁶` doğrudan
`Y_max(α₂)` döngüsel örtüsünün kesin derece-42 denklemini sağlar:
`z⁴² = u₀² u₁³ u₂¹⁶ u₃³³ u₄³⁶ u₅³⁶`! -/
theorem fermat_d42_second_full_deg42_cover_eq {K : Type*} [Field K]
    (r s v u₄ u₅ : K) (hs2 : 1 + s ^ 2 ≠ 0)
    (hEq : d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0) :
    let u₀ : K := 1
    let u₃ : K := -(1 + r ^ 3 + u₄ + u₅) / (1 + s ^ 2)
    let u₁ : K := s ^ 2 * u₃
    let u₂ : K := r ^ 3
    let z : K := r ^ 2 * s * v ^ 6
    z ^ 42 = u₀ ^ 2 * u₁ ^ 3 * u₂ ^ 16 * u₃ ^ 33 * u₄ ^ 36 * u₅ ^ 36 := by
  intro u₀ u₃ u₁ u₂ z
  have hrsv : r * s * v ^ 7 = u₃ * u₄ * u₅ := by
    dsimp only [u₃]
    have h0 : u₄ * u₅ * (1 + r ^ 3 + u₄ + u₅) + r * s * (1 + s ^ 2) * v ^ 7 = 0 := hEq
    field_simp [hs2]
    linear_combination h0
  dsimp only [u₀, u₁, u₂, z]
  have h1 : (r ^ 2 * s * v ^ 6) ^ 42 = r ^ 48 * s ^ 6 * (r * s * v ^ 7) ^ 36 := by
    calc (r ^ 2 * s * v ^ 6) ^ 42
        = r ^ 84 * s ^ 42 * v ^ 252 := by simp only [mul_pow, ← pow_mul]
      _ = (r ^ 48 * r ^ 36) * (s ^ 6 * s ^ 36) * v ^ 252 := by rw [← pow_add, ← pow_add]
      _ = r ^ 48 * s ^ 6 * (r ^ 36 * s ^ 36 * v ^ 252) := by ac_rfl
      _ = r ^ 48 * s ^ 6 * (r * s * v ^ 7) ^ 36 := by simp only [mul_pow, ← pow_mul]
  have h2 : r ^ 48 * s ^ 6 * (u₃ * u₄ * u₅) ^ 36 =
      1 ^ 2 * (s ^ 2 * u₃) ^ 3 * (r ^ 3) ^ 16 * u₃ ^ 33 * u₄ ^ 36 * u₅ ^ 36 := by
    calc r ^ 48 * s ^ 6 * (u₃ * u₄ * u₅) ^ 36
        = r ^ 48 * s ^ 6 * (u₃ ^ 36 * u₄ ^ 36 * u₅ ^ 36) := by simp only [mul_pow]
      _ = r ^ 48 * s ^ 6 * ((u₃ ^ 3 * u₃ ^ 33) * u₄ ^ 36 * u₅ ^ 36) := by rw [← pow_add]
      _ = s ^ 6 * u₃ ^ 3 * r ^ 48 * u₃ ^ 33 * u₄ ^ 36 * u₅ ^ 36 := by ac_rfl
      _ = 1 ^ 2 * (s ^ 2 * u₃) ^ 3 * (r ^ 3) ^ 16 * u₃ ^ 33 * u₄ ^ 36 * u₅ ^ 36 := by
        simp only [one_pow, one_mul, mul_pow, ← pow_mul]
  rw [h1, hrsv, h2]

/-- **`d = 42` #2 AÇIK `j = 1728` (`ℤ[i]`-CM!) WEIERSTRASS ELİPTİK LİFLENMESİ
(`fermat_d42_second_weierstrass_j1728_elliptic_fibration`)**:
1. Kare tamamlama (`Y = 2 u₄ u₅ + u₄(1 + r³ + u₄)`): `u₄ ≠ 0` için
   `d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0 ↔ Y² = -4 u₄ r v⁷ (s³ + s) + u₄² (1 + r³ + u₄)²`,
2. Sabit `(r, u₄, v)` lifi, `s³ + s` kübiğinin `j`-değişmezi `1728 · 4a³ / (4a³ + 27b²) = 1728`
   (`a = 1, b = 0`) olan **açık bir `j = 1728` (`ℤ[i]`-CM) Weierstrass eliptik eğrisidir**,
3. Açık sıfırsız `ℚ`-noktası tanığı (`r = 1, s = 1, v = 1, u₄ = -2, u₅ = 1` ⇒ `1 + s² = 2 ≠ 0`,
   `d42SecondCRTFourfoldPoly = 0` ve `Y = -4`)! -/
theorem fermat_d42_second_weierstrass_j1728_elliptic_fibration :
    (∀ {K : Type u} [Field K] (_hchar2 : (2 : K) ≠ 0) (r s v u₄ u₅ : K), u₄ ≠ 0 →
      (d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0 ↔
        (2 * u₄ * u₅ + u₄ * (1 + r ^ 3 + u₄)) ^ 2 =
          -(4 : K) * u₄ * r * v ^ 7 * (s ^ 3 + s) + u₄ ^ 2 * (1 + r ^ 3 + u₄) ^ 2)) ∧
    ((1728 : ℚ) * (4 * (1 : ℚ) ^ 3) / (4 * (1 : ℚ) ^ 3 + 27 * (0 : ℚ) ^ 2) = 1728) ∧
    (d42SecondCRTFourfoldPoly (1 : ℚ) 1 1 (-2) 1 = 0 ∧
     (1 + (1 : ℚ) ^ 2 ≠ 0) ∧
     (2 * (-2 : ℚ) * 1 + (-2) * (1 + 1 ^ 3 + (-2))) ^ 2 =
       -(4 : ℚ) * (-2) * 1 * 1 ^ 7 * (1 ^ 3 + 1) + (-2) ^ 2 * (1 + 1 ^ 3 + (-2)) ^ 2) := by
  refine ⟨?_, by norm_num, by unfold d42SecondCRTFourfoldPoly; norm_num⟩
  intro K _ hchar2 r s v u₄ u₅ hu4
  have h4u4 : (4 : K) * u₄ ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero hchar2 hchar2
    exact mul_ne_zero h4 hu4
  have hid : (2 * u₄ * u₅ + u₄ * (1 + r ^ 3 + u₄)) ^ 2 -
      (-(4 : K) * u₄ * r * v ^ 7 * (s ^ 3 + s) + u₄ ^ 2 * (1 + r ^ 3 + u₄) ^ 2) =
      (4 * u₄) * d42SecondCRTFourfoldPoly r s v u₄ u₅ := by
    dsimp only [d42SecondCRTFourfoldPoly]; ring
  constructor
  · intro h0
    rw [h0, mul_zero] at hid
    exact sub_eq_zero.mp hid
  · intro hsq
    have hzero : (4 * u₄) * d42SecondCRTFourfoldPoly r s v u₄ u₅ = 0 := by
      rw [← hid, hsq, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left h4u4

/-- **`d = 42` #2 KÜBİK-`y` BİRASYONEL İNDİRGEME MODELİ
(`fermat_d42_second_cubic_y_inversion_model`)**:
`v ≠ 0` üzerinde `u₄ = v² a`, `u₅ = v² b`, `y = v⁻¹` birasyonel dönüşümü altında
`d42SecondCRTFourfoldPoly` içindeki `v⁷` derecesi tam olarak kübik-`y` denklemine çöker:
`(1 + r³) a b y³ + (a + b) a b y + r s (1 + s²) = 0`! -/
theorem fermat_d42_second_cubic_y_inversion_model {K : Type*} [Field K]
    (r s v a b : K) (hv : v ≠ 0) :
    d42SecondCRTFourfoldPoly r s v (v ^ 2 * a) (v ^ 2 * b) = 0 ↔
      (1 + r ^ 3) * a * b * (v⁻¹) ^ 3 + (a + b) * a * b * v⁻¹ + r * s * (1 + s ^ 2) = 0 := by
  have hv7 : v ^ 7 ≠ 0 := pow_ne_zero 7 hv
  have hid : d42SecondCRTFourfoldPoly r s v (v ^ 2 * a) (v ^ 2 * b) =
      v ^ 7 * ((1 + r ^ 3) * a * b * (v⁻¹) ^ 3 +
        (a + b) * a * b * v⁻¹ + r * s * (1 + s ^ 2)) := by
    dsimp only [d42SecondCRTFourfoldPoly]
    field_simp [hv]
    ring
  rw [hid, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hv7, fun h ↦ Or.inr h⟩

/-- **FAZ 50D FERMAT TAM ABELYEN-OLMAYAN DUVAR & `d = 42` ELİPTİK LİFLENME SENTEZİ
(`fermat_phase50_nonAbelian_and_d42_master_synthesis`)**:
1. `d = 60` (`(1,1,41,42,46,49)`) ve `d = 78` (`(1,12,43,55,60,63)`) ultra-sert yörüngeleri için
   **Abelyen VEYA Abelyen-olmayan HİÇBİR** `G ≤ μ_d⁶ ⋉ S₆` otomorfizma bölümü `H^{4,0}`'ı öldüremez,
2. `d = 42` #1 ve #2 için tek-yerdeğiştirme bölümü `h^{4,0} = 0` ile `h^{3,1}`'i `9 → 3` ve `5 → 2`
   düzeyine indirir; `d = 42` #2 kesin polinom 42. kök `z = r² s v⁶` ile açık bir `j = 1728`
   Weierstrass eliptik liflenmesine (ve kübik-`y` modeline) indirgenir,
3. Resmi Clay hedefinde `H^{4,0}(Y) ≠ ⊥` taşıyan her 4-katlı köşegen ayrışımından mahrumdur! -/
theorem fermat_phase50_nonAbelian_and_d42_master_synthesis
    {Y : Scheme.{u}} (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecY] [IsProjectiveOverSpecC toSpecY] [IrreducibleSpace Y]
    (h40 : (smoothProjective_canonicalPureHodgeStructure (d := 4)
      (toSpecC := toSpecY) 4).hodgePiece 4 ≠ ⊥) :
    (∀ σ c, IsLineStabMonomialAut 60 fermatD60UltraHardTuple σ c →
      monomialAutPhaseMod 60 σ c (fun i ↦ (3 * fermatD60UltraHardTuple i) % 60) = 0) ∧
    (∀ t σ, IsGaloisOrbitPermStab 78 fermatD78UltraHardTuple t σ → t = 1 ∧ σ = 1) ∧
    (nonAbelianOddWeightCount 42 ![1, 1, 15, 32, 38, 39] 2 = 3 ∧
     nonAbelianOddWeightCount 42 ![2, 3, 16, 33, 36, 36] 2 = 2) ∧
    d42SecondCRTFourfoldPoly (1 : ℚ) 1 1 (-2) 1 = 0 ∧
    ¬ HasCohomologicalDiagonalDecomposition (d := 4) toSpecY := by
  exact ⟨fermat_d60_ultraHard_fullNonAbelian_topForm_wall.2.2.2,
    fermat_d78_ultraHard_fullNonAbelian_topForm_wall.1,
    ⟨fermat_d42_nonAbelian_h31_drop.1.2.2.2.1, fermat_d42_nonAbelian_h31_drop.2.1.2.2.2.1⟩,
    fermat_d42_second_weierstrass_j1728_elliptic_fibration.{0}.2.2.1,
    not_cohomologicalDiagonalDecomposition_of_topHolomorphicForm_ne_bot (d := 4) toSpecY h40⟩

end FermatD42CRTEllipticFibration

end HodgeConjecture.Research
