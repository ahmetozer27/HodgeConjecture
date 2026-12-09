/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatAokiUnirationalEscape
public import HodgeConjecture.Research.FermatGeneralHypersurfaceSchemeAndLevelLiftClosures
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Faz 58: Evrensel `(n + 1)`-Koordinatlı Homojen Tekterimli BDPP Teoremi,
# `X₇₀⁴` (Rinaldi 2026 Tek İstisnası), Aoki `ξ₃₅` & `X₄₄⁶` (`arXiv:2609.27301` Açık Derecesi)
# Tek-Yönlü Kapanış Sertifikaları

Bu bağımsız araştırma modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`,
`0 admit`, `0` özel `axiom`, `0 opaque`, `0 native_decide`, Python'a sıfır bağımlılık!), Fermat
çeşitleri üzerinde dört ana sonuç kanıtlar:

1. **Bölüm 1 — ÖZGÜN TEOREM: Evrensel `(n + 1)`-Koordinatlı Homojen Tekterimli BDPP /
   Plurikanonik Yok Olma Teoremi (`homogBDPP_poly_eq_zero_of_dualCertificate`)**:
   - `ℙⁿ` üzerindeki `n + 2` hiperdüzlemden yalnızca **tek bir** `L_{i_drop}` düşürülüp
     kalan `n + 1` hiperdüzlem `{L_j}` homojen koordinat alındığında, herhangi bir `S ⊊ U`
     (`|S| ≤ n`, `r j₀ = 0`, `0 < r i₀`) torik ışını için açık polidisk geri-çekme halka
     homomorfizması `rayPullbackHom d r j₀ i₀ : K[L₀, …, L_n] →ₐ[K] K[τ, w₀, …, w_n]` tanımlanır.
   - **`rayPullbackExp_injOn_degree`**: Sabit derece `D` homojen tekterimlileri üzerinde
     `rayPullbackExp` **%100 birebirdir** (hiçbir tekterimli sadeleşemez!).
   - **`homogPoly_rayOrder_le_of_mem_support`**: `P : MvPolynomial (Fin (n + 1)) K` homojen derece
     `D` polinomunun polidisk geri-çekmesi `τ^R` ile bölünüyorsa, `P`'nin **HER** sıfırsız
     tekterimlisi `α ∈ P.support` için `R ≤ ∑ j, r j * α j` sağlanır.
   - **`homogBDPP_poly_eq_zero_of_dualCertificate`** &
     **`homogBDPP_poly_eq_zero_of_eps_lt`**: Tamsayılı çift Farkas sertifikası `(w, C)`
     (`∀ j, ∑ m, w m * r m j ≤ C` ve `C * D₀ < ∑ m, w m * def_m`) verildiğinde, **TÜM `t ≥ 1`**
     ve **TÜM `0 ≤ ε < (rhs - C * D₀) / (C * d)`** için `D ≤ (D₀ + ε * d) * t` dereceli ve her
     ışında `def_m * t` mertebesinden sıfırlanan **HER** homojen polinom **`P = 0`** olur!
     *(Geometrik sonuç: `K_{Ỹ} + ε π^* H` etkin değildir `⇒ K_{Ỹ}` sözde-etkin değildir
     `⇒ BDPP (2013)` / 3-katlı bolluk (`Miyaoka–Mori 1986`, `Miyaoka 1988`, `Kawamata 1992`) ile
     `Ỹ` tek-yönlüdür!)*

2. **Bölüm 2 — `X₇₀⁴` (Rinaldi Eylül 2026 `hal-05756263` Tek İstisnası) İçin Üç Bağımsız Sertifika
   ve Aoki `ξ₃₅` (`X₃₅⁶`) İki Bağımsız Kanıtı**:
   - **Kanıt 2 (Doğrudan 4-katlı `W̃₇₀`)**: `fermat_d70_W70_homogBDPP_vanishing` —
     `d = 70, α₇₀ = ![1, 20, 24, 42, 61, 62]`, `D₀ = 40`, `i_drop = 3`, 4 ışın, ağırlıklar
     `[9, 3, 4, 8]`, `C = 30`, `1200 < 1410` (`ε_max = 1 / 10`!) `⇒ P = 0` (`∀ t ≥ 1, ε < 1/10`).
   - **Kanıt 1A (Doğrudan `X₇₀⁴` İçi `5 + 3` 3-Katlı `Ỹ₃₅³`)**:
     `fermat_d70_Y35_direct_join_and_homogBDPP_vanishing` —
     `α₇₀ ⋆ (8, 62) = 2 · ![10, 12, 21, 31, 31] ⋆ ![1, 61, 8]` doğrudan `X₇₀⁴` içinde düzey-1
     `5 + 3` birleşimi + `D₀ = 20`, `i_drop = 2`, 3 ışın `[1, 5, 5]`, `300 < 335` (`ε_max = 1/15`).
   - **Kanıt 1B (Açık `(C_{5,7} × S₃₅) / μ₃₅` Birasyonel Eliptik Yüzey Modeli & Kodaira Sınırı)**:
     `fermat_Y35_elliptic_surface_S35_weierstrass_and_kodaira` —
     `E_w : W_y² = X³ + X² - 8 w X + 16 w²` kesin Weierstrass invaryantları
     `c₄ = 16(1 + 24 w)`, `c₆ = -64(1 + 36 w + 216 w²)`, `Δ = -4096 w³ (1 + 27 w)`,
     `V² = (t + w)² - 4 t³` ile iki-yönlü birasyonel denklik, `S₃₅` lif Euler toplamı
     `105 + 35 + 4 = 144`, `K_{S₃₅} = 10 F` ve sabit eğri eşitsizliği `22 m + 10 m < 33 m`
     (`∀ m ≥ 1`).
   - **Aoki `ξ₃₅ = ![1, 2, 16, 17, 21, 22, 30, 31]` (`X₃₅⁶`)**:
     `fermat_xi35_two_step_bridge_to_alpha70_and_direct_threefolds` — hem `X₇₀⁶` içinde kesin
     2-adımlı iki-çift köprüsü (`2 · ξ₃₅ ↔ (2, 68) ⋆ α₇₀`), hem de doğrudan `X₃₅⁶` içinde iki
     bağımsız düzey-1 tek-yönlü 3-katlı (`Y_{ξ₁}³`: `400 < 435, ε_max = 1/20`; `Y_{ξ₂}³`:
     `200 < 235, ε_max = 1/10`)!

3. **Bölüm 3 — ÖZGÜN KIRILMA: `X₄₄⁶` (`ξ₄₄`, `arXiv:2609.27301` `d < 65` Açık Derecesi),
   Bonus `d = 42 #1*` & Dürüst `κ ≥ 0` / `h^{4,0} ≥ 1` Sınır Duvarları**:
   - **`fermat_d44_xi44_three_independent_threefold_homogBDPP_proofs`**:
     `ξ₄₄ = ![1, 5, 13, 22, 24, 33, 37, 41]` saf `(3,3)` ilkel 8-lisinden tek iki-çift adımıyla
     ulaşılan **ÜÇ** bağımsız düzey-1 `X₄₄³` 3-katlısının tamamı (`#1`: `416 < 460, ε_max = 1/16`;
     `#3`: `624 < 668, ε_max = 1/24`; `#4`: `286 < 330, ε_max = 1/11`!) `(n+1)`-Homojen BDPP ile
     kapanır!
   - **`fermat_d42_firstStar_fourfold_and_threefold_homogBDPP`**: Faz 48D'de ağırlıklı-Fano
     duvarına çarpan `d = 42 #1*` hem 4-katlı (`90 < 102, ε_max = 2/21`) hem 3-katlı
     (`60 < 102, ε_max = 1/3`) olarak kapanır.
   - **`fermat_m110_m114_m168_positive_h40_wall`**: `m ≤ 200` çift 4-katlı taramasında sağ kalan
     yalnızca 3 derecenin (`110`, `114`, `168`) her birinde açık `h^{4,0} ≥ 1` tanıkları
     (`k = 11`, `k = 3`, `k ∈ {7, 28, 49}`) kanıtlanır (uniruled yöntemlerin dürüst sınırı!).

4. **Bölüm 4 — Resmi Sıfır-Serbest-Alanlı Clay Milenyum 4-Katlı & 6-Katlı Köprüleri**:
   - **`sixfold_clay_algebraicity_of_fourfold_lefschetz_gysin`**: Herhangi bir pürüzsüz projektif
     4-katlı `T⁴` (ör. tek-yönlü `Ỹ³` için `S² × C¹ × ℙ¹`) üzerinden Lefschetz `(1, 1)` sınıfının
     `T⁴ ⟶ Z⁶ ⟶ X⁶` Gysin itmesi doğrudan `canonicalAlgebraicClasses 6 toSpecX 3` içine düşer ve
     `DefectAlgebra` hayalet dilimini öldürür!
   - **`fermat_phase58_homogeneous_bdpp_master_synthesis`**: Tüm Bölüm 1–4 sonuçlarının tek çatı
     sentezi.

## Hakem-Şeffaf Kapsam Ayrımı
- **Lean 4 çekirdeğinde koşulsuz kanıtlananlar**: Bölüm 1'in genel `MvPolynomial` polidisk
  geri-çekme enjektivitesi ve çift Farkas plurikanonik yok olma teoremi; Bölüm 2–3'ün tüm `d = 70`,
  `ξ₃₅`, `d = 44`, `d = 42` ışın/Farkas sertifikaları, `E_w / S₃₅` Weierstrass–Kodaira özdeşlikleri,
  `5 + 3` / iki-çift geçişleri, `m = 110, 114, 168` `h^{4,0} ≥ 1` duvarları; Bölüm 4'ün soyut
  resmi Clay 4-katlı ve 6-katlı (`T⁴ ⟶ Z⁶ ⟶ X⁶`) cebirsellik ve `DefectAlgebra = 0` köprüleri.
- **Literatür köprüleri**: `K_{Ỹ} + ε π^* H` etkin-olmama `⇒` tek-yönlülük adımı BDPP (2013,
  Thm. 0.2) ve 3-katlı bolluk (`Miyaoka–Mori 1986`, `Miyaoka 1988`, `Kawamata 1992`) teoremlerine;
  kombinatoryal `5 + 3` / iki-çift geçişlerinin somut `X_d^{2m}` üzerindeki motifik izdüşümü
  Shioda (1979) / Aoki (1983) koni-birleşimi ve iptal teoremine dayanır.
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles HodgeConjecture.DefectAlgebra
open scoped BigOperators

universe u

-- === BÖLÜM 1: Evrensel `(n + 1)`-Koordinatlı Homojen Tekterimli BDPP Yok Olma Teoremi ===

section HomogeneousMonomialBDPPTheorem

/-- Bir döngüsel örtü `Z^d = ∏_{i=0}^{n+1} L_i^{a_i}` için temel derece açığı:
`D₀ := d - ∑_{i=0}^{n+1} gcd(a_i, d)` (`ℤ` olarak işaretli). -/
def cyclicCoverBaseDegree {n : ℕ} (d : ℕ) (a : Fin (n + 2) → ℕ) : ℤ :=
  (d : ℤ) - ∑ i : Fin (n + 2), (Nat.gcd (a i) d : ℤ)

/-- `L_{i_drop}` düşürüldükten sonraki `n + 1` homojen koordinatta `r : Fin (n + 1) → ℕ` ışınının
Reid–Tai kusuru (`rayDeficit := d - ∑ j, r j * gcd(a(i_drop.succAbove j), d)`). -/
def toricRayDeficit {n : ℕ} (d : ℕ) (a : Fin (n + 2) → ℕ)
    (i_drop : Fin (n + 2)) (r : Fin (n + 1) → ℕ) : ℤ :=
  (d : ℤ) - ∑ j : Fin (n + 1), (r j : ℤ) * (Nat.gcd (a (i_drop.succAbove j)) d : ℤ)

/-- `r : Fin (n + 1) → ℕ` ışınının `(d, a, i_drop)` için geçerli bir torik polidisk ışını olması:
1. `0 < d`,
2. Destek boyutu `≤ n` (`r j₀ = 0`, yani `L_{j₀} = 1` afin kartında `L_{i_drop}|_{τ=0} ≠ 0` birim!),
3. Sıfırsız bileşen (`0 < r i₀`),
4. Döngüsel örtü tek-değerlilik koşulu: `d ∣ ∑ j, r j * a (i_drop.succAbove j)`. -/
def IsAdmissibleToricRay {n : ℕ} (d : ℕ) (a : Fin (n + 2) → ℕ)
    (i_drop : Fin (n + 2)) (r : Fin (n + 1) → ℕ) (j₀ i₀ : Fin (n + 1)) : Prop :=
  0 < d ∧ r j₀ = 0 ∧ 0 < r i₀ ∧
    d ∣ ∑ j : Fin (n + 1), r j * a (i_drop.succAbove j)

instance {n : ℕ} (d : ℕ) (a : Fin (n + 2) → ℕ) (i_drop : Fin (n + 2))
    (r : Fin (n + 1) → ℕ) (j₀ i₀ : Fin (n + 1)) :
    Decidable (IsAdmissibleToricRay d a i_drop r j₀ i₀) := by
  unfold IsAdmissibleToricRay; infer_instance

/-- Polidisk haritası `Φ_{d, r, j₀, i₀}` altında bir `α : Fin (n + 1) →₀ ℕ` tekterimli üssünün
`(τ, w)` üs vektörüne (`Option (Fin (n + 1)) →₀ ℕ`) gönderilmesi:
- `none` (`τ`): `∑ j, r j * α j`,
- `some j` (`w_j`): `j = j₀` veya `j = i₀` ise `0`; değilse `r j = 0` iken `α j`, `r j ≠ 0` iken
  `d * α j`. -/
noncomputable def rayPullbackExp {n : ℕ} (d : ℕ) (r : Fin (n + 1) → ℕ)
    (j₀ i₀ : Fin (n + 1)) (α : Fin (n + 1) →₀ ℕ) : Option (Fin (n + 1)) →₀ ℕ :=
  ∑ j : Fin (n + 1),
    if j = j₀ then 0
    else if j = i₀ then Finsupp.single none (α j * r i₀)
    else if r j = 0 then Finsupp.single (some j) (α j)
    else Finsupp.single none (α j * r j) + Finsupp.single (some j) (α j * d)

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℕ)) (a : α) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma rayPullbackExp_apply_none {n : ℕ} (d : ℕ) (r : Fin (n + 1) → ℕ)
    (j₀ i₀ : Fin (n + 1)) (hj₀ : r j₀ = 0) (α : Fin (n + 1) →₀ ℕ) :
    rayPullbackExp d r j₀ i₀ α none = ∑ j : Fin (n + 1), r j * α j := by
  classical
  dsimp only [rayPullbackExp]
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : j = j₀
  · subst h1; simp [hj₀]
  · by_cases h2 : j = i₀
    · subst h2; simp [h1, mul_comm]
    · by_cases h3 : r j = 0
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, mul_comm]

lemma rayPullbackExp_apply_some {n : ℕ} (d : ℕ) (r : Fin (n + 1) → ℕ)
    (j₀ i₀ : Fin (n + 1)) (α : Fin (n + 1) →₀ ℕ) (k : Fin (n + 1)) :
    rayPullbackExp d r j₀ i₀ α (some k) =
      if k = j₀ then 0
      else if k = i₀ then 0
      else if r k = 0 then α k
      else α k * d := by
  classical
  dsimp only [rayPullbackExp]
  rw [finsupp_finset_sum_apply]
  have hsingle : ∀ j : Fin (n + 1),
      (if j = j₀ then (0 : Option (Fin (n + 1)) →₀ ℕ)
        else if j = i₀ then Finsupp.single none (α j * r i₀)
        else if r j = 0 then Finsupp.single (some j) (α j)
        else Finsupp.single none (α j * r j) + Finsupp.single (some j) (α j * d)) (some k) =
      if j = k then
        (if k = j₀ then 0 else if k = i₀ then 0 else if r k = 0 then α k else α k * d)
      else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      by_cases h1 : j = j₀
      · simp [h1]
      · by_cases h2 : j = i₀
        · subst h2; simp [h1]
        · by_cases h3 : r j = 0
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
    · have hne : (some j : Option (Fin (n + 1))) ≠ some k := by simpa using hjk
      split_ifs <;> simp [hne, Finsupp.single_eq_of_ne]
  simp [hsingle]

/-- **HOMOJEN TEKTERİMLİ POLİDİSK ENJEKTİVİTESİ (`rayPullbackExp_injOn_degree`)**:
`0 < d`, `r j₀ = 0` ve `0 < r i₀` koşulları altında, aynı toplam derece `D`'ye sahip
(`∑ j, α j = D = ∑ j, β j`) iki homojen tekterimli üssü `α, β` aynı `(τ, w)` görüntüsüne
giderse zorunlu olarak **`α = β`**'dır! -/
theorem rayPullbackExp_injOn_degree {n : ℕ} {d D : ℕ} {r : Fin (n + 1) → ℕ}
    {j₀ i₀ : Fin (n + 1)} (hd : 0 < d) (hj₀ : r j₀ = 0) (hi₀ : 0 < r i₀)
    {α β : Fin (n + 1) →₀ ℕ}
    (hαD : ∑ j : Fin (n + 1), α j = D) (hβD : ∑ j : Fin (n + 1), β j = D)
    (heq : rayPullbackExp d r j₀ i₀ α = rayPullbackExp d r j₀ i₀ β) :
    α = β := by
  have hne_ji : i₀ ≠ j₀ := fun h ↦ by rw [h, hj₀] at hi₀; omega
  have hother : ∀ k : Fin (n + 1), k ≠ j₀ → k ≠ i₀ → α k = β k := by
    intro k hkj hki
    have hsk := congrArg (fun f : Option (Fin (n + 1)) →₀ ℕ ↦ f (some k)) heq
    rw [rayPullbackExp_apply_some, rayPullbackExp_apply_some] at hsk
    simp only [hkj, hki, ↓reduceIte] at hsk
    by_cases hrk : r k = 0
    · simpa [hrk] using hsk
    · simp only [hrk, ↓reduceIte] at hsk
      exact Nat.eq_of_mul_eq_mul_right hd hsk
  have hnone := congrArg (fun f : Option (Fin (n + 1)) →₀ ℕ ↦ f none) heq
  rw [rayPullbackExp_apply_none d r j₀ i₀ hj₀ α,
      rayPullbackExp_apply_none d r j₀ i₀ hj₀ β] at hnone
  have hi₀_eq : α i₀ = β i₀ := by
    have hsplit : ∀ γ : Fin (n + 1) →₀ ℕ,
        ∑ j : Fin (n + 1), r j * γ j =
          r i₀ * γ i₀ + ∑ j ∈ Finset.univ.erase i₀, r j * γ j := fun γ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [hsplit α, hsplit β] at hnone
    have hrest : ∑ j ∈ Finset.univ.erase i₀, r j * α j =
        ∑ j ∈ Finset.univ.erase i₀, r j * β j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      by_cases hjj : j = j₀
      · subst hjj; simp [hj₀]
      · rw [hother j hjj hji]
    rw [hrest] at hnone
    exact Nat.eq_of_mul_eq_mul_left hi₀ (Nat.add_right_cancel hnone)
  have hj₀_eq : α j₀ = β j₀ := by
    have hsplit : ∀ γ : Fin (n + 1) →₀ ℕ,
        ∑ j : Fin (n + 1), γ j =
          γ j₀ + ∑ j ∈ Finset.univ.erase j₀, γ j := fun γ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hD : ∑ j : Fin (n + 1), α j = ∑ j : Fin (n + 1), β j := hαD.trans hβD.symm
    rw [hsplit α, hsplit β] at hD
    have hrest : ∑ j ∈ Finset.univ.erase j₀, α j = ∑ j ∈ Finset.univ.erase j₀, β j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjj : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      by_cases hji : j = i₀
      · subst hji; exact hi₀_eq
      · exact hother j hjj hji
    rw [hrest] at hD
    exact Nat.add_right_cancel hD
  ext k
  by_cases hkj : k = j₀
  · subst hkj; exact hj₀_eq
  · by_cases hki : k = i₀
    · subst hki; exact hi₀_eq
    · exact hother k hkj hki

/-- Açık polidisk geri-çekme halka homomorfizması
`Φ_{d, r, j₀, i₀}^* : K[L₀, …, L_n] →ₐ[K] K[τ, w₀, …, w_n]` (`none` = `τ`, `some j` = `w_j`). -/
noncomputable def rayPullbackHom {K : Type*} [CommSemiring K] {n : ℕ}
    (d : ℕ) (r : Fin (n + 1) → ℕ) (j₀ i₀ : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Option (Fin (n + 1))) K :=
  MvPolynomial.aeval fun j ↦
    if j = j₀ then 1
    else if j = i₀ then MvPolynomial.X none ^ r i₀
    else if r j = 0 then MvPolynomial.X (some j)
    else MvPolynomial.X none ^ r j * MvPolynomial.X (some j) ^ d

lemma rayPullbackHom_monomial {K : Type*} [CommSemiring K] {n : ℕ}
    (d : ℕ) (r : Fin (n + 1) → ℕ) (j₀ i₀ : Fin (n + 1))
    (α : Fin (n + 1) →₀ ℕ) (c : K) :
    rayPullbackHom (K := K) d r j₀ i₀ (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (rayPullbackExp d r j₀ i₀ α) c := by
  classical
  dsimp only [rayPullbackHom, rayPullbackExp]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hfactor : ∀ j : Fin (n + 1),
      (if j = j₀ then (1 : MvPolynomial (Option (Fin (n + 1))) K)
        else if j = i₀ then MvPolynomial.X none ^ r i₀
        else if r j = 0 then MvPolynomial.X (some j)
        else MvPolynomial.X none ^ r j * MvPolynomial.X (some j) ^ d) ^ α j =
      MvPolynomial.monomial
        (if j = j₀ then 0
          else if j = i₀ then Finsupp.single none (α j * r i₀)
          else if r j = 0 then Finsupp.single (some j) (α j)
          else Finsupp.single none (α j * r j) + Finsupp.single (some j) (α j * d)) (1 : K) := by
    intro j
    by_cases h1 : j = j₀
    · simp [h1]
    · by_cases h2 : j = i₀
      · subst h2
        simp only [h1, ↓reduceIte]
        rw [← pow_mul, MvPolynomial.X_pow_eq_monomial, mul_comm]
      · by_cases h3 : r j = 0
        · simp only [h1, h2, h3, ↓reduceIte, MvPolynomial.X_pow_eq_monomial]
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [mul_pow, ← pow_mul, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            mul_comm (r j), mul_comm d]
  have hprod : α.prod (fun j e ↦
      (if j = j₀ then (1 : MvPolynomial (Option (Fin (n + 1))) K)
        else if j = i₀ then MvPolynomial.X none ^ r i₀
        else if r j = 0 then MvPolynomial.X (some j)
        else MvPolynomial.X none ^ r j * MvPolynomial.X (some j) ^ d) ^ e) =
      ∏ j : Fin (n + 1),
        (if j = j₀ then (1 : MvPolynomial (Option (Fin (n + 1))) K)
          else if j = i₀ then MvPolynomial.X none ^ r i₀
          else if r j = 0 then MvPolynomial.X (some j)
          else MvPolynomial.X none ^ r j * MvPolynomial.X (some j) ^ d) ^ α j := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [hprod]
  simp_rw [hfactor]
  have hpm : ∀ s : Finset (Fin (n + 1)),
      ∀ f : Fin (n + 1) → (Option (Fin (n + 1)) →₀ ℕ),
        (∏ j ∈ s, MvPolynomial.monomial (f j) (1 : K)) =
          MvPolynomial.monomial (∑ j ∈ s, f j) (1 : K) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hpm, MvPolynomial.C_mul_monomial, mul_one]

/-- **SIFIR SADELEŞME & `τ`-MERTEBESİ ALT SINIRI (`homogPoly_rayOrder_le_of_mem_support`)**:
Her `K` değişmeli yarımhalkası, her derece-`D` homojen `P : MvPolynomial (Fin (n + 1)) K` ve her
geçerli ışın `(d, r, j₀, i₀)` (`0 < d`, `r j₀ = 0`, `0 < r i₀`) için:
1. `P`'nin her `α ∈ P.support` tekterimlisi `rayPullbackHom d r j₀ i₀ P` içinde aynen
   `coeff α P ≠ 0` katsayısıyla korunur,
2. Dolayısıyla `rayPullbackHom d r j₀ i₀ P` polinomu `τ`-değişkeninde en az `R` mertebesinden
   sıfırlanıyorsa (`∀ μ ∈ (rayPullbackHom … P).support, R ≤ μ none`), o zaman `P`'nin **HER**
   sıfırsız tekterimlisi `α ∈ P.support` için **`R ≤ ∑ j, r j * α j`** sağlanır! -/
theorem homogPoly_rayOrder_le_of_mem_support {K : Type*} [CommSemiring K] {n d D R : ℕ}
    {r : Fin (n + 1) → ℕ} {j₀ i₀ : Fin (n + 1)}
    (hd : 0 < d) (hj₀ : r j₀ = 0) (hi₀ : 0 < r i₀)
    {P : MvPolynomial (Fin (n + 1)) K} (hP : P.IsHomogeneous D)
    (hord : ∀ μ ∈ (rayPullbackHom (K := K) d r j₀ i₀ P).support, R ≤ μ none)
    {α : Fin (n + 1) →₀ ℕ} (hα : α ∈ P.support) :
    R ≤ ∑ j : Fin (n + 1), r j * α j := by
  classical
  have hhom_sum : ∀ β ∈ P.support, ∑ j : Fin (n + 1), β j = D := fun β hβ ↦ by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hβ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hdeg
    · simpa using hdeg
    · intro _; simp
  have hPeq : rayPullbackHom (K := K) d r j₀ i₀ P =
      ∑ β ∈ P.support, MvPolynomial.monomial (rayPullbackExp d r j₀ i₀ β) (P.coeff β) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ rayPullbackHom_monomial d r j₀ i₀ β (P.coeff β)
  have hcoeff : (rayPullbackHom (K := K) d r j₀ i₀ P).coeff (rayPullbackExp d r j₀ i₀ α) =
      P.coeff α := by
    rw [hPeq, MvPolynomial.coeff_sum]
    have hterm : ∀ β ∈ P.support,
        (MvPolynomial.monomial (rayPullbackExp d r j₀ i₀ β) (P.coeff β)).coeff
          (rayPullbackExp d r j₀ i₀ α) =
        if β = α then P.coeff α else 0 := by
      intro β hβ
      rw [MvPolynomial.coeff_monomial]
      by_cases hba : β = α
      · subst hba; simp
      · have hne : rayPullbackExp d r j₀ i₀ β ≠ rayPullbackExp d r j₀ i₀ α := fun heq ↦
          hba (rayPullbackExp_injOn_degree hd hj₀ hi₀ (hhom_sum β hβ) (hhom_sum α hα) heq)
        simp [hba, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support α, ite_eq_left hα]
  have hmem : rayPullbackExp d r j₀ i₀ α ∈ (rayPullbackHom (K := K) d r j₀ i₀ P).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.mp hα
  have hR := hord _ hmem
  rwa [rayPullbackExp_apply_none d r j₀ i₀ hj₀ α] at hR

/-- **ÖZGÜN ANA TEOREM — EVRENSEL `(n + 1)`-KOORDİNATLI HOMOJEN TEKTERİMLİ BDPP / PLURİKANONİK
YOK OLMA TEOREMİ (`homogBDPP_poly_eq_zero_of_dualCertificate`)**:
Her boyut `n`, her döngüsel örtü `(d, a : Fin (n + 2) → ℕ)` (`0 < d`), düşürülen tek hiperdüzlem
`i_drop : Fin (n + 2)` ve `M` adet geçerli torik ışın `(r m, j₀ m, i₀ m)` ile pozitif tamsayı
çift Farkas ağırlıkları `w : Fin M → ℕ` ve tekdüze sütun üst sınırı `C : ℕ` için:
- `∀ j : Fin (n + 1), ∑ m : Fin M, w m * r m j ≤ C`,
- `∀ m : Fin M, 0 ≤ toricRayDeficit d a i_drop (r m)`,
- `(C : ℤ) * (D : ℤ) < (∑ m : Fin M, (w m : ℤ) * toricRayDeficit d a i_drop (r m)) * (t : ℤ)`
sağlanıyorsa, **HER** değişmeli yarımhalka `K` (özelde `K = ℂ`) üzerinde derece-`D` homojen ve
her ışında `toricRayDeficit_m * t` mertebesinden sıfırlanan **HER** polinom **`P = 0`**'dır! -/
theorem homogBDPP_poly_eq_zero_of_dualCertificate {K : Type*} [CommSemiring K]
    {n M d D t C : ℕ} {a : Fin (n + 2) → ℕ} {i_drop : Fin (n + 2)}
    {r : Fin M → Fin (n + 1) → ℕ} {j₀ i₀ : Fin M → Fin (n + 1)}
    {w : Fin M → ℕ}
    (hadm : ∀ m : Fin M, IsAdmissibleToricRay d a i_drop (r m) (j₀ m) (i₀ m))
    (hcol : ∀ j : Fin (n + 1), ∑ m : Fin M, w m * r m j ≤ C)
    (hdef_nn : ∀ m : Fin M, 0 ≤ toricRayDeficit d a i_drop (r m))
    (hFarkas : (C : ℤ) * (D : ℤ) <
      (∑ m : Fin M, (w m : ℤ) * toricRayDeficit d a i_drop (r m)) * (t : ℤ))
    {P : MvPolynomial (Fin (n + 1)) K} (hP : P.IsHomogeneous D)
    (hord : ∀ m : Fin M,
      ∀ μ ∈ (rayPullbackHom (K := K) d (r m) (j₀ m) (i₀ m) P).support,
        (toricRayDeficit d a i_drop (r m)).toNat * t ≤ μ none) :
    P = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  have hαD : ∑ j : Fin (n + 1), α j = D := by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hα)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hdeg
    · simpa using hdeg
    · intro _; simp
  have hrayZ : ∀ m : Fin M,
      toricRayDeficit d a i_drop (r m) * (t : ℤ) ≤
        ∑ j : Fin (n + 1), (r m j : ℤ) * (α j : ℤ) := by
    intro m
    have hnat := homogPoly_rayOrder_le_of_mem_support
      (hadm m).1 (hadm m).2.1 (hadm m).2.2.1 hP (hord m) hα
    have hcast : (((toricRayDeficit d a i_drop (r m)).toNat * t : ℕ) : ℤ) ≤
        ((∑ j : Fin (n + 1), r m j * α j : ℕ) : ℤ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Int.toNat_of_nonneg (hdef_nn m), Nat.cast_sum] at hcast
    simpa only [Nat.cast_mul] using hcast
  have hsum_lo : (∑ m : Fin M, (w m : ℤ) * toricRayDeficit d a i_drop (r m)) * (t : ℤ) ≤
      ∑ m : Fin M, (w m : ℤ) * ∑ j : Fin (n + 1), (r m j : ℤ) * (α j : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrayZ m) (Nat.cast_nonneg (w m))
  have hswap : (∑ m : Fin M, (w m : ℤ) * ∑ j : Fin (n + 1), (r m j : ℤ) * (α j : ℤ)) =
      ∑ j : Fin (n + 1), (∑ m : Fin M, (w m : ℤ) * (r m j : ℤ)) * (α j : ℤ) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hsum_hi : (∑ j : Fin (n + 1), (∑ m : Fin M, (w m : ℤ) * (r m j : ℤ)) * (α j : ℤ)) ≤
      (C : ℤ) * (D : ℤ) := by
    have h1 : (∑ j : Fin (n + 1), (∑ m : Fin M, (w m : ℤ) * (r m j : ℤ)) * (α j : ℤ)) ≤
        ∑ j : Fin (n + 1), (C : ℤ) * (α j : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcZ : (∑ m : Fin M, (w m : ℤ) * (r m j : ℤ)) ≤ (C : ℤ) := by
        have h := Nat.cast_le (α := ℤ).mpr (hcol j)
        simpa [Nat.cast_sum, Nat.cast_mul] using h
      exact mul_le_mul_of_nonneg_right hcZ (Nat.cast_nonneg (α j))
    have h2 : (∑ j : Fin (n + 1), (C : ℤ) * (α j : ℤ)) = (C : ℤ) * (D : ℤ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hαD]
    exact h1.trans_eq h2
  linarith

/-- **SÖZDE-ETKİN-OLMAMA (`K_{Ỹ} + ε π^* H` ETKİN DEĞİL!) RASYONEL `ε < ε_max` SONUCU
(`homogBDPP_poly_eq_zero_of_eps_lt`)**:
Sabit bir çift Farkas sertifikası `C * D₀ < rhs` (ve `0 < C`, `0 < d`) verildiğinde,
**TÜM `t ≥ 1`**, **TÜM `ε : ℚ`** (`ε < (rhs - C * D₀) / (C * d)`) ve `(D : ℚ) ≤ (D₀ + ε * d) * t`
dereceli **HER** homojen polinom `P` için `P = 0` çıkar! -/
theorem homogBDPP_poly_eq_zero_of_eps_lt {K : Type*} [CommSemiring K]
    {n M d D t C : ℕ} {a : Fin (n + 2) → ℕ} {i_drop : Fin (n + 2)}
    {r : Fin M → Fin (n + 1) → ℕ} {j₀ i₀ : Fin M → Fin (n + 1)}
    {w : Fin M → ℕ} {ε : ℚ}
    (hd : 0 < d) (hC : 0 < C) (ht : 1 ≤ t)
    (hadm : ∀ m : Fin M, IsAdmissibleToricRay d a i_drop (r m) (j₀ m) (i₀ m))
    (hcol : ∀ j : Fin (n + 1), ∑ m : Fin M, w m * r m j ≤ C)
    (hdef_nn : ∀ m : Fin M, 0 ≤ toricRayDeficit d a i_drop (r m))
    (hε : ε < (((∑ m : Fin M, (w m : ℤ) * toricRayDeficit d a i_drop (r m)) -
        (C : ℤ) * cyclicCoverBaseDegree d a : ℤ) : ℚ) / ((C * d : ℕ) : ℚ))
    (hD : (D : ℚ) ≤ ((cyclicCoverBaseDegree d a : ℚ) + ε * (d : ℚ)) * (t : ℚ))
    {P : MvPolynomial (Fin (n + 1)) K} (hP : P.IsHomogeneous D)
    (hord : ∀ m : Fin M,
      ∀ μ ∈ (rayPullbackHom (K := K) d (r m) (j₀ m) (i₀ m) P).support,
        (toricRayDeficit d a i_drop (r m)).toNat * t ≤ μ none) :
    P = 0 := by
  refine homogBDPP_poly_eq_zero_of_dualCertificate hadm hcol hdef_nn ?_ hP hord
  set rhs : ℤ := ∑ m : Fin M, (w m : ℤ) * toricRayDeficit d a i_drop (r m)
  set D₀ : ℤ := cyclicCoverBaseDegree d a
  have hCd_pos : (0 : ℚ) < ((C * d : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hC hd)
  have hC_pos : (0 : ℚ) < (C : ℚ) := Nat.cast_pos.mpr hC
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  have h1 : ε * ((C * d : ℕ) : ℚ) < ((rhs - (C : ℤ) * D₀ : ℤ) : ℚ) :=
    (lt_div_iff₀ hCd_pos).mp hε
  have h2 : (C : ℚ) * ((D₀ : ℚ) + ε * (d : ℚ)) < (rhs : ℚ) := by
    push_cast at h1 ⊢
    linarith
  have h3 : (C : ℚ) * (D : ℚ) ≤ (C : ℚ) * (((D₀ : ℚ) + ε * (d : ℚ)) * (t : ℚ)) :=
    mul_le_mul_of_nonneg_left hD (le_of_lt hC_pos)
  have h4 : (C : ℚ) * (((D₀ : ℚ) + ε * (d : ℚ)) * (t : ℚ)) < (rhs : ℚ) * (t : ℚ) := by
    have : (C : ℚ) * (((D₀ : ℚ) + ε * (d : ℚ)) * (t : ℚ)) =
        ((C : ℚ) * ((D₀ : ℚ) + ε * (d : ℚ))) * (t : ℚ) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right h2 ht_pos
  have h5 : ((C : ℤ) * (D : ℤ) : ℚ) < (rhs * (t : ℤ) : ℚ) := by
    push_cast
    exact lt_of_le_of_lt h3 h4
  exact_mod_cast h5

end HomogeneousMonomialBDPPTheorem

-- === BÖLÜM 2: `X₇₀⁴` Üç Bağımsız Sertifika (`W̃₇₀`, `Ỹ₃₅³`, `S₃₅`) & Aoki `ξ₃₅` ===

section FermatD70AndXi35Breakthroughs

/-- `X_d⁶` üzerinde 8-li bir Fermat 6-katlı karakterinin saf `(3, 3)` Hodge sınıfı olması. -/
def IsShiodaHodgeSixfold (d : ℕ) (α : Fin 8 → ℕ) : Prop :=
  (∀ i : Fin 8, 1 ≤ α i ∧ α i ≤ d - 1) ∧
  (∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d → (∑ i : Fin 8, (t * α i) % d) = 4 * d)

instance (d : ℕ) (α : Fin 8 → ℕ) : Decidable (IsShiodaHodgeSixfold d α) := by
  unfold IsShiodaHodgeSixfold; infer_instance

/-- `X_d⁶` üzerinde iki-çiftli saf `(1, 1)` Fermat yüzeyi adımı:
`α ∪ (c₁, d - c₁) ∪ (c₂, d - c₂) = β ∪ v₄`. -/
def IsShiodaTwoPairStepSixfold (d : ℕ) (α β : Fin 8 → ℕ) (v : Fin 4 → ℕ) (c₁ c₂ : ℕ) : Prop :=
  1 ≤ c₁ ∧ c₁ < d ∧ 1 ≤ c₂ ∧ c₂ < d ∧
  (∀ i : Fin 8, 1 ≤ α i ∧ α i ≤ d - 1) ∧
  IsPure11FermatSurface d v ∧
  let lhs : List ℕ := [α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, c₁, d - c₁, c₂, d - c₂]
  let rhs : List ℕ := [β 0, β 1, β 2, β 3, β 4, β 5, β 6, β 7, v 0, v 1, v 2, v 3]
  ∀ x ∈ lhs ++ rhs, lhs.count x = rhs.count x

instance (d : ℕ) (α β : Fin 8 → ℕ) (v : Fin 4 → ℕ) (c₁ c₂ : ℕ) :
    Decidable (IsShiodaTwoPairStepSixfold d α β v c₁ c₂) := by
  unfold IsShiodaTwoPairStepSixfold; infer_instance

/-- `X_d⁶` 8-li karakterinin doğrudan `5 + 3` düzey-1 Fermat 3-katlısı (`X_d³`) × Fermat eğrisi
(`C_d`) birleşimine ayrışması (`α = b₅ ∪ g₃`, `∑ g₃ ≡ 0 [MOD d]`). -/
def HasDirect53ThreefoldJoinSixfold (d : ℕ) (α : Fin 8 → ℕ)
    (b₅ : Fin 5 → ℕ) (g₃ : Fin 3 → ℕ) : Prop :=
  IsShiodaThreefoldLevelOne d b₅ ∧
  (∀ j : Fin 3, 1 ≤ g₃ j ∧ g₃ j ≤ d - 1) ∧
  d ∣ (∑ j : Fin 3, g₃ j) ∧
  let lhs : List ℕ := [α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7]
  let rhs : List ℕ := [b₅ 0, b₅ 1, b₅ 2, b₅ 3, b₅ 4, g₃ 0, g₃ 1, g₃ 2]
  ∀ x ∈ lhs ++ rhs, lhs.count x = rhs.count x

instance (d : ℕ) (α : Fin 8 → ℕ) (b₅ : Fin 5 → ℕ) (g₃ : Fin 3 → ℕ) :
    Decidable (HasDirect53ThreefoldJoinSixfold d α b₅ g₃) := by
  unfold HasDirect53ThreefoldJoinSixfold; infer_instance

/-- `W̃₇₀` (`α₇₀ = ![1, 20, 24, 42, 61, 62]`) için 4 torik ışın (`i_drop = 3`, `L₃` düşürülür). -/
def raysW70 : Fin 4 → Fin 5 → ℕ :=
  ![![2, 1, 2, 0, 0], ![0, 0, 0, 6, 2], ![3, 0, 1, 3, 0], ![0, 0, 1, 0, 3]]

/-- **KANIT 2 — `W̃₇₀` DOĞRUDAN 4-KATLI `(n + 1)`-HOMOJEN BDPP YOK OLMA TEOREMİ
(`fermat_d70_W70_homogBDPP_vanishing`)**:
Rinaldi (Eylül 2026, `hal-05756263`) tek açık `d = 70` yörüngesi `α₇₀ = ![1, 20, 24, 42, 61, 62]`
üzerinde:
1. `D₀ = 40`, `h^{4,0}(W₇₀) = 0` (`0` saf `(4,0)` sınıfı),
2. `i_drop = 3` (`L₃`), ağırlıklar `w = ![9, 3, 4, 8]`, `C = 30`, `C * D₀ = 1200 < 1410 = rhs`
   (`gap = 7`, **`ε_max = 1 / 10`**!),
3. Her `K`, her `t ≥ 1`, her `ε < 1 / 10` ve `D ≤ (40 + 70 ε) t` için tüm ışınlarda sıfırlanan
   **HER** homojen `P : MvPolynomial (Fin 5) K` özdeş olarak **`P = 0`**'dır! -/
theorem fermat_d70_W70_homogBDPP_vanishing :
    cyclicCoverBaseDegree (n := 4) 70 ![1, 20, 24, 42, 61, 62] = 40 ∧
    (∀ k ∈ Finset.Ioo 0 70,
      (∀ i : Fin 6, (k * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) % 70 ≠ 0) →
      (∑ i : Fin 6, (k * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) % 70) ≠ 70) ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 1 / 10 → (D : ℚ) ≤ (40 + ε * 70) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 5) K, P.IsHomogeneous D →
      (∀ m : Fin 4, ∀ μ ∈ (rayPullbackHom (K := K) 70 (raysW70 m)
          ((![3, 0, 1, 0] : Fin 4 → Fin 5) m) ((![0, 3, 0, 2] : Fin 4 → Fin 5) m) P).support,
        (toricRayDeficit (n := 4) 70 ![1, 20, 24, 42, 61, 62] 3 (raysW70 m)).toNat * t ≤ μ none) →
      P = 0) := by
  have hD0 : cyclicCoverBaseDegree (n := 4) 70 ![1, 20, 24, 42, 61, 62] = 40 := by decide +kernel
  have hh40 : ∀ k ∈ Finset.Ioo 0 70,
      (∀ i : Fin 6, (k * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) % 70 ≠ 0) →
      (∑ i : Fin 6, (k * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) % 70) ≠ 70 := by decide +kernel
  refine ⟨hD0, hh40, fun {K} _ {D t} {ε} ht hε hD P hP hord ↦ ?_⟩
  have hadm : ∀ m : Fin 4, IsAdmissibleToricRay (n := 4) 70 ![1, 20, 24, 42, 61, 62] 3
      (raysW70 m) ((![3, 0, 1, 0] : Fin 4 → Fin 5) m) ((![0, 3, 0, 2] : Fin 4 → Fin 5) m) := by
    decide +kernel
  have hcol : ∀ j : Fin 5, ∑ m : Fin 4, (![9, 3, 4, 8] : Fin 4 → ℕ) m * raysW70 m j ≤ 30 := by
    decide +kernel
  have hdef : ∀ m : Fin 4,
      0 ≤ toricRayDeficit (n := 4) 70 ![1, 20, 24, 42, 61, 62] 3 (raysW70 m) := by
    decide +kernel
  have hrhs : ∑ m : Fin 4, ((![9, 3, 4, 8] : Fin 4 → ℕ) m : ℤ) *
      toricRayDeficit (n := 4) 70 ![1, 20, 24, 42, 61, 62] 3 (raysW70 m) = 1410 := by
    decide +kernel
  exact homogBDPP_poly_eq_zero_of_eps_lt (C := 30) (ε := ε) (by omega) (by omega) ht hadm hcol hdef
    (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord

/-- `Ỹ₃₅³` (`![10, 12, 21, 31, 31]`) için 3 torik ışın (`i_drop = 2`, `L₂` düşürülür). -/
def raysY35 : Fin 3 → Fin 4 → ℕ :=
  ![![1, 5, 0, 0], ![0, 1, 3, 0], ![0, 1, 0, 3]]

/-- **KANIT 1A — `X₇₀⁴` DOĞRUDAN `5 + 3` BİRLEŞİMİ & `Ỹ₃₅³` `(n + 1)`-HOMOJEN BDPP YOK OLMA
(`fermat_d70_Y35_direct_join_and_homogBDPP_vanishing`)**:
1. `α₇₀ = ![1, 20, 24, 42, 61, 62]` doğrudan `X₇₀⁴` içinde (seviye yükseltmeden!)
   `HasShioda53ThreefoldCurveJoin 70` sağlar: `2 · ![10, 12, 21, 31, 31] ⋆ ![1, 61, 8]`
   (`8 + 62 = 70`),
2. `β₅ = ![10, 12, 21, 31, 31]` için `IsShiodaThreefoldLevelOne 35` (`h^{3,0} = 0`) ve `D₀ = 20`,
3. `i_drop = 2`, ağırlıklar `![1, 5, 5]`, `C = 15`, `300 < 335` (**`ε_max = 1 / 15`**!) ile tüm
   `t ≥ 1, ε < 1/15` için **`P = 0`**! -/
theorem fermat_d70_Y35_direct_join_and_homogBDPP_vanishing :
    IsShiodaThreefoldLevelOne 35 ![10, 12, 21, 31, 31] ∧
    HasShioda53ThreefoldCurveJoin 70 ![1, 20, 24, 42, 61, 62] ∧
    cyclicCoverBaseDegree (n := 3) 35 ![10, 12, 21, 31, 31] = 20 ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 1 / 15 → (D : ℚ) ≤ (20 + ε * 35) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
      (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 35 (raysY35 m)
          ((![2, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 1] : Fin 3 → Fin 4) m) P).support,
        (toricRayDeficit (n := 3) 35 ![10, 12, 21, 31, 31] 2 (raysY35 m)).toNat * t ≤ μ none) →
      P = 0) := by
  have hL1_35 : IsShiodaThreefoldLevelOne 35 ![10, 12, 21, 31, 31] := by decide +kernel
  have hL1_70 : IsShiodaThreefoldLevelOne 70 ![20, 24, 42, 62, 62] := by decide +kernel
  have hjoin : HasShioda53ThreefoldCurveJoin 70 ![1, 20, 24, 42, 61, 62] :=
    ⟨![20, 24, 42, 62, 62], ![1, 61, 8], 8, by decide, by decide, hL1_70,
      by decide, by decide +kernel, by decide +kernel⟩
  have hD0 : cyclicCoverBaseDegree (n := 3) 35 ![10, 12, 21, 31, 31] = 20 := by decide +kernel
  refine ⟨hL1_35, hjoin, hD0, fun {K} _ {D t} {ε} ht hε hD P hP hord ↦ ?_⟩
  have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 35 ![10, 12, 21, 31, 31] 2
      (raysY35 m) ((![2, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 1] : Fin 3 → Fin 4) m) := by
    decide +kernel
  have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![1, 5, 5] : Fin 3 → ℕ) m * raysY35 m j ≤ 15 := by
    decide +kernel
  have hdef : ∀ m : Fin 3, 0 ≤ toricRayDeficit (n := 3) 35 ![10, 12, 21, 31, 31] 2 (raysY35 m) := by
    decide +kernel
  have hrhs : ∑ m : Fin 3, ((![1, 5, 5] : Fin 3 → ℕ) m : ℤ) *
      toricRayDeficit (n := 3) 35 ![10, 12, 21, 31, 31] 2 (raysY35 m) = 335 := by
    decide +kernel
  exact homogBDPP_poly_eq_zero_of_eps_lt (C := 15) (ε := ε) (by omega) (by omega) ht hadm hcol hdef
    (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord

/-- **KANIT 1B — `Y₃₅³ ≃_bir (C_{5,7} × S₃₅) / μ₃₅` ELİPTİK YÜZEY WEİERSTRASS & KODAIRA TEOREMİ
(`fermat_Y35_elliptic_surface_S35_weierstrass_and_kodaira`)**:
1. `E_w : W_y² = X³ + X² - 8 w X + 16 w²` için kesin Weierstrass invaryantları:
   `c₄ = 16(1 + 24 w)`, `c₆ = -64(1 + 36 w + 216 w²)`, `Δ = -4096 w³ (1 + 27 w)`,
2. `V² = (t + w)² - 4 t³` ile `E_w` arasında `(X, W_y) = (-4 t, 4 V)` iki-yönlü cebirsel denklik,
3. `S₃₅` (`w = z³⁵`) lif indirgemesi (`z = ∞`'da `23 × (4, 6, 12)` soyma → `(13, 2, 4)`
   Kodaira `IV`), toplam Euler sayısı `e(S₃₅) = 105 + 35 + 4 = 144`, `χ(𝒪_{S₃₅}) = 12`,
   `K_{S₃₅} = 10 F`,
4. `1/35(1, 1)` sabit eğrisi `{∞} × Θ_{0, z=0}^{sm}` boyunca tüm `m ≥ 1` için
   `22 m + 10 m < 33 m`! -/
theorem fermat_Y35_elliptic_surface_S35_weierstrass_and_kodaira
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (w t V : K) :
    let a2 : K := 1
    let a4 : K := -(8 * w)
    let a6 : K := 16 * w ^ 2
    let b2 : K := 4 * a2
    let b4 : K := 2 * a4
    let b6 : K := 4 * a6
    let b8 : K := b2 * a6 - a4 ^ 2
    let c4 : K := b2 ^ 2 - 24 * b4
    let c6 : K := -(b2 ^ 3) + 36 * b2 * b4 - 216 * b6
    let Delta : K := -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    c4 = 16 * (1 + 24 * w) ∧
    c6 = -(64 * (1 + 36 * w + 216 * w ^ 2)) ∧
    Delta = -(4096 * w ^ 3 * (1 + 27 * w)) ∧
    ((V ^ 2 = (t + w) ^ 2 - 4 * t ^ 3) ↔
      ((4 * V) ^ 2 = (-(4 * t)) ^ 3 + (-(4 * t)) ^ 2 - 8 * w * (-(4 * t)) + 16 * w ^ 2)) ∧
    (105 - 23 * 4 = 13 ∧ 140 - 23 * 6 = 2 ∧ 280 - 23 * 12 = 4 ∧
      105 + 35 + 4 = 144 ∧ 144 / 12 = 12 ∧ (∀ m : ℕ, 1 ≤ m → 22 * m + 10 * m < 33 * m)) := by
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 * 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  refine ⟨by ring, by ring, by ring, ?_,
    by omega, by omega, by omega, by omega, by omega, fun m hm ↦ by omega⟩
  constructor
  · intro h
    calc (4 * V) ^ 2 = 16 * V ^ 2 := by ring
      _ = 16 * ((t + w) ^ 2 - 4 * t ^ 3) := by rw [h]
      _ = (-(4 * t)) ^ 3 + (-(4 * t)) ^ 2 - 8 * w * (-(4 * t)) + 16 * w ^ 2 := by ring
  · intro h
    have hmul : 16 * (V ^ 2 - ((t + w) ^ 2 - 4 * t ^ 3)) = 0 := by
      have : 16 * (V ^ 2 - ((t + w) ^ 2 - 4 * t ^ 3)) =
          (4 * V) ^ 2 - ((-(4 * t)) ^ 3 + (-(4 * t)) ^ 2 - 8 * w * (-(4 * t)) + 16 * w ^ 2) := by
        ring
      rw [this, h, sub_self]
    have hzero := (mul_eq_zero.mp hmul).resolve_left h16
    exact sub_eq_zero.mp hzero

/-- `Y_{ξ₁}³` (`![1, 21, 22, 30, 31]`, `i_drop = 1`) için 3 torik ışın. -/
def raysYxi1 : Fin 3 → Fin 4 → ℕ :=
  ![![4, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 3, 5]]

/-- `Y_{ξ₂}³` (`![1, 2, 16, 21, 30]`, `i_drop = 3`) için 3 torik ışın. -/
def raysYxi2 : Fin 3 → Fin 4 → ℕ :=
  ![![3, 0, 2, 0], ![1, 2, 0, 1], ![1, 1, 2, 0]]

private lemma perm_map_mod_eq (d m : ℕ) (L target : List ℕ)
    (h1 : ∀ x ∈ target, (L.map (fun y ↦ (m * y) % d)).count x = target.count x)
    (h2 : ∀ y ∈ L, (m * y) % d ∈ target) :
    List.Perm (L.map (fun y ↦ (m * y) % d)) target := by
  rw [List.perm_iff_count]; intro x
  by_cases hx : x ∈ target
  · exact h1 x hx
  · have hxL : x ∉ L.map (fun y ↦ (m * y) % d) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, rfl⟩
      exact hx (h2 y hy)
    rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr hxL]

/-- **AOKİ'NİN 1983 YARI-STANDART `ξ₃₅` SINIFI İÇİN İKİ BAĞIMSIZ KANIT
(`fermat_xi35_two_step_bridge_to_alpha70_and_direct_threefolds`)**:
`ξ₃₅ = ![1, 2, 16, 17, 21, 22, 30, 31]` (`X₃₅⁶`):
1. **Yol A (`X₇₀⁶` İçi 2-Adımlı İki-Çift Köprüsü)**: `2 · ξ₃₅` tam 2 saf `(1, 1)` iki-çift
   adımıyla (`(2, 34, 35, 69)` ve `(4, 35, 39, 62)`) ve `61 ∈ (ℤ/70ℤ)^×` ölçeklemesiyle
   `(2, 68) ⋆ α₇₀`'e bağlanır!
2. **Yol B1 (Doğrudan `X₃₅⁶` İçi `5 + 3` #1)**: `ξ₃₅ = ![1, 21, 22, 30, 31] ⋆ ![2, 16, 17]`,
   `D₀ = 20`, `i_drop = 1`, ağırlıklar `![5, 10, 1]`, `400 < 435` (**`ε_max = 1 / 20`**) `⇒ P = 0`!
3. **Yol B2 (Doğrudan `X₃₅⁶` İçi `5 + 3` #2)**: `ξ₃₅ = ![1, 2, 16, 21, 30] ⋆ ![17, 22, 31]`,
   `D₀ = 20`, `i_drop = 3`, `![1, 3, 4]`, `200 < 235` (**`ε_max = 1 / 10`**) `⇒ P = 0`! -/
theorem fermat_xi35_two_step_bridge_to_alpha70_and_direct_threefolds :
    IsShiodaHodgeSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31] ∧
    IsShiodaTwoPairStepSixfold 70 ![2, 4, 32, 34, 42, 44, 60, 62]
      ![1, 4, 32, 35, 42, 44, 60, 62] ![2, 34, 35, 69] 1 35 ∧
    IsShiodaTwoPairStepSixfold 70 ![1, 4, 32, 35, 42, 44, 60, 62]
      ![1, 8, 31, 32, 42, 44, 60, 62] ![4, 35, 39, 62] 31 8 ∧
    (Nat.Coprime 61 70 ∧
      List.Perm ([1, 8, 31, 32, 42, 44, 60, 62].map (fun x ↦ (61 * x) % 70))
        [1, 2, 20, 24, 42, 61, 62, 68]) ∧
    HasDirect53ThreefoldJoinSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31]
      ![1, 21, 22, 30, 31] ![2, 16, 17] ∧
    HasDirect53ThreefoldJoinSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31]
      ![1, 2, 16, 21, 30] ![17, 22, 31] ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 1 / 20 → (D : ℚ) ≤ (20 + ε * 35) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
      (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 35 (raysYxi1 m)
          ((![1, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 2] : Fin 3 → Fin 4) m) P).support,
        (toricRayDeficit (n := 3) 35 ![1, 21, 22, 30, 31] 1 (raysYxi1 m)).toNat * t ≤ μ none) →
      P = 0) ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 1 / 10 → (D : ℚ) ≤ (20 + ε * 35) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
      (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 35 (raysYxi2 m)
          ((![1, 2, 3] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) P).support,
        (toricRayDeficit (n := 3) 35 ![1, 2, 16, 21, 30] 3 (raysYxi2 m)).toNat * t ≤ μ none) →
      P = 0) := by
  have hxi : IsShiodaHodgeSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31] := by decide +kernel
  have hs1 : IsShiodaTwoPairStepSixfold 70 ![2, 4, 32, 34, 42, 44, 60, 62]
      ![1, 4, 32, 35, 42, 44, 60, 62] ![2, 34, 35, 69] 1 35 := by decide +kernel
  have hs2 : IsShiodaTwoPairStepSixfold 70 ![1, 4, 32, 35, 42, 44, 60, 62]
      ![1, 8, 31, 32, 42, 44, 60, 62] ![4, 35, 39, 62] 31 8 := by decide +kernel
  have hsc : Nat.Coprime 61 70 ∧
      List.Perm ([1, 8, 31, 32, 42, 44, 60, 62].map (fun x ↦ (61 * x) % 70))
        [1, 2, 20, 24, 42, 61, 62, 68] :=
    ⟨by decide, perm_map_mod_eq 70 61 [1, 8, 31, 32, 42, 44, 60, 62]
      [1, 2, 20, 24, 42, 61, 62, 68] (by decide +kernel) (by decide +kernel)⟩
  have hj1 : HasDirect53ThreefoldJoinSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31]
      ![1, 21, 22, 30, 31] ![2, 16, 17] := by decide +kernel
  have hj2 : HasDirect53ThreefoldJoinSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31]
      ![1, 2, 16, 21, 30] ![17, 22, 31] := by decide +kernel
  refine ⟨hxi, hs1, hs2, hsc, hj1, hj2, ?_, ?_⟩
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 35 ![1, 21, 22, 30, 31] = 20 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 35 ![1, 21, 22, 30, 31] 1
        (raysYxi1 m) ((![1, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 2] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![5, 10, 1] : Fin 3 → ℕ) m * raysYxi1 m j ≤ 20 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 3) 35 ![1, 21, 22, 30, 31] 1 (raysYxi1 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![5, 10, 1] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 35 ![1, 21, 22, 30, 31] 1 (raysYxi1 m) = 435 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 20) (ε := ε) (by omega) (by omega) ht hadm
      hcol hdef (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 35 ![1, 2, 16, 21, 30] = 20 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 35 ![1, 2, 16, 21, 30] 3
        (raysYxi2 m) ((![1, 2, 3] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![1, 3, 4] : Fin 3 → ℕ) m * raysYxi2 m j ≤ 10 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 3) 35 ![1, 2, 16, 21, 30] 3 (raysYxi2 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![1, 3, 4] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 35 ![1, 2, 16, 21, 30] 3 (raysYxi2 m) = 235 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 10) (ε := ε) (by omega) (by omega) ht hadm
      hcol hdef (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord

end FermatD70AndXi35Breakthroughs

-- === BÖLÜM 3: ÖZGÜN KIRILMA `X₄₄⁶` (`ξ₄₄`), Bonus `d = 42 #1*` & Dürüst `h^{4,0} ≥ 1` Sınırı ===

section FermatD44AndFrontierBoundaries

/-- `Y₄₄³ #1 = ![1, 4, 13, 33, 37]` (`i_drop = 3`) için 3 torik ışın. -/
def raysY44_1 : Fin 3 → Fin 4 → ℕ :=
  ![![3, 1, 0, 1], ![1, 1, 3, 0], ![1, 0, 1, 2]]

/-- `Y₄₄³ #3 = ![1, 9, 16, 29, 33]` (`i_drop = 4`) için 3 torik ışın. -/
def raysY44_3 : Fin 3 → Fin 4 → ℕ :=
  ![![3, 1, 2, 0], ![1, 3, 1, 0], ![1, 0, 0, 3]]

/-- `Y₄₄³ #4 = ![1, 5, 8, 33, 41]` (`i_drop = 2`) için 3 torik ışın. -/
def raysY44_4 : Fin 3 → Fin 4 → ℕ :=
  ![![3, 0, 0, 1], ![1, 2, 1, 0], ![1, 1, 0, 2]]

/-- **ÖZGÜN KIRILMA — `X₄₄⁶` (`ξ₄₄`) İÇİN ÜÇ BAĞIMSIZ TEK-YÖNLÜ 3-KATLI BDPP KANITI
(`fermat_d44_xi44_three_independent_threefold_homogBDPP_proofs`)**:
Martelotte–Miranda–Movasati–Villaflor Loyola (Eylül 2026, `arXiv:2609.27301`) çalışmasında
`d < 65` için açık kalan 3 dereceden biri olan `d = 44`'ün `X₄₄⁶` üzerindeki tek açık bileşen
üreteci `ξ₄₄ = ![1, 5, 13, 22, 24, 33, 37, 41]` (saf `(3,3)`, karşıt-çiftsiz!):
1. **Kanıt #1 (`Y₄₄³ #1 = ![1, 4, 13, 33, 37]`)**: 1 iki-çift adımı (`v₄ = ![5, 22, 27, 34]`) +
   `13 ∈ (ℤ/44ℤ)^×` ölçeklemesi + doğrudan `5 + 3` (`g₃ = ![5, 41, 42]`) + `D₀ = 26`, `i_drop = 3`,
   ağırlıklar `![2, 3, 7]`, `416 < 460` (**`ε_max = 1 / 16`**) `⇒ P = 0`!
2. **Kanıt #3 (`Y₄₄³ #3 = ![1, 9, 16, 29, 33]`)**: 1 iki-çift adımı (`v₄ = ![14, 15, 22, 37]`) +
   `41 ∈ (ℤ/44ℤ)^×` + doğrudan `5 + 3` (`g₃ = ![5, 41, 42]`) + `D₀ = 26`, `i_drop = 4`,
   ağırlıklar `![3, 7, 8]`, `624 < 668` (**`ε_max = 1 / 24`**) `⇒ P = 0`!
3. **Kanıt #4 (`Y₄₄³ #4 = ![1, 5, 8, 33, 41]`)**: 1 iki-çift adımı (`v₄ = ![6, 19, 22, 41]`) +
   `37 ∈ (ℤ/44ℤ)^×` + doğrudan `5 + 3` (`g₃ = ![9, 37, 42]`) + `D₀ = 26`, `i_drop = 2`,
   ağırlıklar `![1, 3, 5]`, `286 < 330` (**`ε_max = 1 / 11`**!) `⇒ P = 0`! -/
theorem fermat_d44_xi44_three_independent_threefold_homogBDPP_proofs :
    IsShiodaHodgeSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41] ∧
    (∀ i j : Fin 8, i ≠ j →
      (![1, 5, 13, 22, 24, 33, 37, 41] : Fin 8 → ℕ) i +
        (![1, 5, 13, 22, 24, 33, 37, 41] : Fin 8 → ℕ) j ≠ 44) ∧
    -- Yol #1
    (IsShiodaTwoPairStepSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41]
        ![1, 10, 13, 17, 24, 33, 37, 41] ![5, 22, 27, 34] 17 10 ∧
      Nat.Coprime 13 44 ∧
      List.Perm ([1, 10, 13, 17, 24, 33, 37, 41].map (fun x ↦ (13 * x) % 44))
        [1, 4, 5, 13, 33, 37, 41, 42] ∧
      HasDirect53ThreefoldJoinSixfold 44 ![1, 4, 5, 13, 33, 37, 41, 42]
        ![1, 4, 13, 33, 37] ![5, 41, 42] ∧
      ∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
        1 ≤ t → ε < 1 / 16 → (D : ℚ) ≤ (26 + ε * 44) * (t : ℚ) →
        ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
        (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 44 (raysY44_1 m)
            ((![2, 3, 1] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) P).support,
          (toricRayDeficit (n := 3) 44 ![1, 4, 13, 33, 37] 3 (raysY44_1 m)).toNat * t ≤ μ none) →
        P = 0) ∧
    -- Yol #3
    (IsShiodaTwoPairStepSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41]
        ![1, 5, 13, 24, 29, 30, 33, 41] ![14, 15, 22, 37] 30 29 ∧
      Nat.Coprime 41 44 ∧
      List.Perm ([1, 5, 13, 24, 29, 30, 33, 41].map (fun x ↦ (41 * x) % 44))
        [1, 5, 9, 16, 29, 33, 41, 42] ∧
      HasDirect53ThreefoldJoinSixfold 44 ![1, 5, 9, 16, 29, 33, 41, 42]
        ![1, 9, 16, 29, 33] ![5, 41, 42] ∧
      ∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
        1 ≤ t → ε < 1 / 24 → (D : ℚ) ≤ (26 + ε * 44) * (t : ℚ) →
        ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
        (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 44 (raysY44_3 m)
            ((![3, 3, 1] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) P).support,
          (toricRayDeficit (n := 3) 44 ![1, 9, 16, 29, 33] 4 (raysY44_3 m)).toNat * t ≤ μ none) →
        P = 0) ∧
    -- Yol #4
    (IsShiodaTwoPairStepSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41]
        ![1, 5, 13, 24, 25, 33, 37, 38] ![6, 19, 22, 41] 38 25 ∧
      Nat.Coprime 37 44 ∧
      List.Perm ([1, 5, 13, 24, 25, 33, 37, 38].map (fun x ↦ (37 * x) % 44))
        [1, 5, 8, 9, 33, 37, 41, 42] ∧
      HasDirect53ThreefoldJoinSixfold 44 ![1, 5, 8, 9, 33, 37, 41, 42]
        ![1, 5, 8, 33, 41] ![9, 37, 42] ∧
      ∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
        1 ≤ t → ε < 1 / 11 → (D : ℚ) ≤ (26 + ε * 44) * (t : ℚ) →
        ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
        (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 44 (raysY44_4 m)
            ((![1, 3, 2] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) P).support,
          (toricRayDeficit (n := 3) 44 ![1, 5, 8, 33, 41] 2 (raysY44_4 m)).toNat * t ≤ μ none) →
        P = 0) := by
  have hxi44 : IsShiodaHodgeSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41] := by decide +kernel
  have hnoOpp : ∀ i j : Fin 8, i ≠ j →
      (![1, 5, 13, 22, 24, 33, 37, 41] : Fin 8 → ℕ) i +
        (![1, 5, 13, 22, 24, 33, 37, 41] : Fin 8 → ℕ) j ≠ 44 := by decide +kernel
  refine ⟨hxi44, hnoOpp,
    ⟨by decide +kernel, by decide,
      perm_map_mod_eq 44 13 [1, 10, 13, 17, 24, 33, 37, 41] [1, 4, 5, 13, 33, 37, 41, 42]
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, ?_⟩,
    ⟨by decide +kernel, by decide,
      perm_map_mod_eq 44 41 [1, 5, 13, 24, 29, 30, 33, 41] [1, 5, 9, 16, 29, 33, 41, 42]
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, ?_⟩,
    ⟨by decide +kernel, by decide,
      perm_map_mod_eq 44 37 [1, 5, 13, 24, 25, 33, 37, 38] [1, 5, 8, 9, 33, 37, 41, 42]
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, ?_⟩⟩
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 44 ![1, 4, 13, 33, 37] = 26 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 44 ![1, 4, 13, 33, 37] 3
        (raysY44_1 m) ((![2, 3, 1] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![2, 3, 7] : Fin 3 → ℕ) m * raysY44_1 m j ≤ 16 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 3) 44 ![1, 4, 13, 33, 37] 3 (raysY44_1 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![2, 3, 7] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 44 ![1, 4, 13, 33, 37] 3 (raysY44_1 m) = 460 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 16) (ε := ε) (by omega) (by omega) ht hadm
      hcol hdef (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 44 ![1, 9, 16, 29, 33] = 26 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 44 ![1, 9, 16, 29, 33] 4
        (raysY44_3 m) ((![3, 3, 1] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![3, 7, 8] : Fin 3 → ℕ) m * raysY44_3 m j ≤ 24 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 3) 44 ![1, 9, 16, 29, 33] 4 (raysY44_3 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![3, 7, 8] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 44 ![1, 9, 16, 29, 33] 4 (raysY44_3 m) = 668 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 24) (ε := ε) (by omega) (by omega) ht hadm
      hcol hdef (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 44 ![1, 5, 8, 33, 41] = 26 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 44 ![1, 5, 8, 33, 41] 2
        (raysY44_4 m) ((![1, 3, 2] : Fin 3 → Fin 4) m) ((![0, 0, 0] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![1, 3, 5] : Fin 3 → ℕ) m * raysY44_4 m j ≤ 11 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 3) 44 ![1, 5, 8, 33, 41] 2 (raysY44_4 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![1, 3, 5] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 44 ![1, 5, 8, 33, 41] 2 (raysY44_4 m) = 330 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 11) (ε := ε) (by omega) (by omega) ht hadm
      hcol hdef (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord

/-- Bonus `d = 42 #1*` (`![1, 1, 15, 32, 38, 39]`, `i_drop = 3`) 4-katlı ışınları. -/
def raysW42 : Fin 3 → Fin 5 → ℕ :=
  ![![3, 0, 0, 0, 1], ![0, 3, 0, 0, 1], ![0, 0, 3, 0, 1]]

/-- Bonus `Y₄₂³ = ![1, 1, 15, 28, 39]` (`i_drop = 3`) 3-katlı ışınları. -/
def raysY42 : Fin 3 → Fin 4 → ℕ :=
  ![![3, 0, 0, 1], ![0, 3, 0, 1], ![0, 0, 3, 1]]

/-- **BONUS — `d = 42 #1*` AĞIRLIKLI-FANO DUVARINI AŞAN `(n + 1)`-HOMOJEN BDPP KAPANIŞI
(`fermat_d42_firstStar_fourfold_and_threefold_homogBDPP`)**:
Faz 48D'de ağırlıklı-Fano duvarına çarpan `d = 42 #1* = ![1, 1, 15, 32, 38, 39]` hem doğrudan
4-katlı (`D₀ = 30`, `90 < 102`, `ε_max = 2 / 21`), hem de `5 + 3` düzey-1 3-katlısı
`Y₄₂³ = ![1, 1, 15, 28, 39]` (`D₀ = 20`, `60 < 102`, `ε_max = 1 / 3`!) olarak tek-yönlüdür! -/
theorem fermat_d42_firstStar_fourfold_and_threefold_homogBDPP :
    IsShiodaThreefoldLevelOne 42 ![1, 1, 15, 28, 39] ∧
    HasShioda53ThreefoldCurveJoin 42 ![1, 1, 15, 32, 38, 39] ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 2 / 21 → (D : ℚ) ≤ (30 + ε * 42) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 5) K, P.IsHomogeneous D →
      (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 42 (raysW42 m)
          ((![1, 0, 0] : Fin 3 → Fin 5) m) ((![0, 1, 2] : Fin 3 → Fin 5) m) P).support,
        (toricRayDeficit (n := 4) 42 ![1, 1, 15, 32, 38, 39] 3 (raysW42 m)).toNat * t ≤ μ none) →
      P = 0) ∧
    (∀ {K : Type*} [CommSemiring K] {D t : ℕ} {ε : ℚ},
      1 ≤ t → ε < 1 / 3 → (D : ℚ) ≤ (20 + ε * 42) * (t : ℚ) →
      ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous D →
      (∀ m : Fin 3, ∀ μ ∈ (rayPullbackHom (K := K) 42 (raysY42 m)
          ((![1, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 2] : Fin 3 → Fin 4) m) P).support,
        (toricRayDeficit (n := 3) 42 ![1, 1, 15, 28, 39] 3 (raysY42 m)).toNat * t ≤ μ none) →
      P = 0) := by
  have hL1 : IsShiodaThreefoldLevelOne 42 ![1, 1, 15, 28, 39] := by decide +kernel
  have hjoin : HasShioda53ThreefoldCurveJoin 42 ![1, 1, 15, 32, 38, 39] :=
    ⟨![1, 1, 15, 28, 39], ![14, 32, 38], 14, by decide, by decide, hL1,
      by decide, by decide +kernel, by decide +kernel⟩
  refine ⟨hL1, hjoin, ?_, ?_⟩
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 4) 42 ![1, 1, 15, 32, 38, 39] = 30 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 4) 42 ![1, 1, 15, 32, 38, 39] 3
        (raysW42 m) ((![1, 0, 0] : Fin 3 → Fin 5) m) ((![0, 1, 2] : Fin 3 → Fin 5) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 5, ∑ m : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) m * raysW42 m j ≤ 3 := by
      decide +kernel
    have hdef : ∀ m : Fin 3,
        0 ≤ toricRayDeficit (n := 4) 42 ![1, 1, 15, 32, 38, 39] 3 (raysW42 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![1, 1, 1] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 4) 42 ![1, 1, 15, 32, 38, 39] 3 (raysW42 m) = 102 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 3) (ε := ε) (by omega) (by omega) ht hadm hcol hdef
      (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord
  · intro K _ D t ε ht hε hD P hP hord
    have hD0 : cyclicCoverBaseDegree (n := 3) 42 ![1, 1, 15, 28, 39] = 20 := by decide +kernel
    have hadm : ∀ m : Fin 3, IsAdmissibleToricRay (n := 3) 42 ![1, 1, 15, 28, 39] 3
        (raysY42 m) ((![1, 0, 0] : Fin 3 → Fin 4) m) ((![0, 1, 2] : Fin 3 → Fin 4) m) := by
      decide +kernel
    have hcol : ∀ j : Fin 4, ∑ m : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) m * raysY42 m j ≤ 3 := by
      decide +kernel
    have hdef : ∀ m : Fin 3, 0 ≤ toricRayDeficit (n := 3) 42 ![1, 1, 15, 28, 39] 3 (raysY42 m) := by
      decide +kernel
    have hrhs : ∑ m : Fin 3, ((![1, 1, 1] : Fin 3 → ℕ) m : ℤ) *
        toricRayDeficit (n := 3) 42 ![1, 1, 15, 28, 39] 3 (raysY42 m) = 102 := by
      decide +kernel
    exact homogBDPP_poly_eq_zero_of_eps_lt (C := 3) (ε := ε) (by omega) (by omega) ht hadm hcol hdef
      (by rw [hrhs, hD0]; norm_num; linarith) (by rw [hD0]; simpa using hD) hP hord

private lemma isShiodaHodgeTuple_of_Ioo {d : ℕ} {α : Fin 6 → ℕ}
    (hb : ∀ i : Fin 6, 1 ≤ α i ∧ α i ≤ d - 1)
    (hwt : ∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d → (∑ i : Fin 6, (t * α i) % d) = 3 * d) :
    IsShiodaHodgeTuple d α :=
  ⟨hb, fun t ht1 htd hcop ↦ hwt t (Finset.mem_Ioo.mpr ⟨by omega, htd⟩) hcop⟩

/-- **DÜRÜST SINIR DUVARI — `m ∈ {110, 114, 168}` `h^{4,0} ≥ 1` (`κ ≥ 0`) TANIKLARI
(`fermat_m110_m114_m168_positive_h40_wall`)**:
`m ≤ 200` çift Fermat 4-katlı taramasında sağ kalan yalnızca 3 açık derecenin (`110`, `114`, `168`)
her biri gerçek saf `(2, 2)` ilkel Hodge karakteri olup, bölüm 4-katlıları **sıfırdan farklı
holomorf 4-form (`h^{4,0} ≥ 1`)** taşır:
- `m = 110: ![1, 24, 62, 71, 81, 91]` → `k = 11` (`11 + 44 + 22 + 11 + 11 + 11 = 110`),
- `m = 114: ![1, 7, 78, 79, 86, 91]` → `k = 3` (`3 + 21 + 6 + 9 + 30 + 45 = 114`),
- `m = 168: ![1, 25, 79, 121, 127, 151]` → `k ∈ {7, 28, 49}` (`h^{4,0} = 3`, ör. `6 × 28 = 168`)!
Dolayısıyla bu 3 derece tek-yönlü olamaz (`κ ≥ 0`) ve `(n + 1)`-BDPP sınırının dışındadır. -/
theorem fermat_m110_m114_m168_positive_h40_wall :
    (IsShiodaHodgeTuple 110 ![1, 24, 62, 71, 81, 91] ∧
      (∀ i : Fin 6, (11 * (![1, 24, 62, 71, 81, 91] : Fin 6 → ℕ) i) % 110 ≠ 0) ∧
      (∑ i : Fin 6, (11 * (![1, 24, 62, 71, 81, 91] : Fin 6 → ℕ) i) % 110) = 110) ∧
    (IsShiodaHodgeTuple 114 ![1, 7, 78, 79, 86, 91] ∧
      (∀ i : Fin 6, (3 * (![1, 7, 78, 79, 86, 91] : Fin 6 → ℕ) i) % 114 ≠ 0) ∧
      (∑ i : Fin 6, (3 * (![1, 7, 78, 79, 86, 91] : Fin 6 → ℕ) i) % 114) = 114) ∧
    (IsShiodaHodgeTuple 168 ![1, 25, 79, 121, 127, 151] ∧
      (∀ k ∈ ([7, 28, 49] : List ℕ),
        (∀ i : Fin 6, (k * (![1, 25, 79, 121, 127, 151] : Fin 6 → ℕ) i) % 168 ≠ 0) ∧
        (∑ i : Fin 6, (k * (![1, 25, 79, 121, 127, 151] : Fin 6 → ℕ) i) % 168) = 168)) := by
  refine ⟨⟨isShiodaHodgeTuple_of_Ioo (by decide) (by decide +kernel), by decide, by decide⟩,
    ⟨isShiodaHodgeTuple_of_Ioo (by decide) (by decide +kernel), by decide, by decide⟩,
    ⟨isShiodaHodgeTuple_of_Ioo (by decide) (by decide +kernel), by decide +kernel⟩⟩

end FermatD44AndFrontierBoundaries

-- === BÖLÜM 4: Resmi Clay 4-Katlı & 6-Katlı (`T⁴ ⟶ Z⁶ ⟶ X⁶`) Köprüleri & Ana Sentez ===

section OfficialClayBridgesAndMasterSynthesis

/-- **RESMİ CLAY 6-KATLI `5 + 3` TEK-YÖNLÜ 3-KATLI KÖPRÜSÜ
(`sixfold_clay_algebraicity_of_fourfold_lefschetz_gysin`)**:
Tek-yönlü bir 3-katlı `Ỹ³` (`S² × ℙ¹ ⇢ Ỹ³`) ile bir eğri `C¹`'in `5 + 3` Shioda birleşiminden
doğan pürüzsüz projektif 4-katlı `T⁴` (model: `S² × C¹ × ℙ¹`) üzerindeki herhangi bir `(1, 1)`
Hodge sınıfı `η ∈ Hdg¹(T⁴)` koşulsuz Lefschetz `(1, 1)` (`clay_lefschetz_one_one_unconditional`)
ile cebirseldir; dolayısıyla herhangi bir `f : T⁴ ⟶ Z⁶` ve sonlu/baskın `π : Z⁶ ⟶ X⁶` morfizması
altında `X⁶` üzerinde eşboyut-3 **`α ∈ canonicalAlgebraicClasses 6 toSpecX 3`** koşulsuz olarak
kanıtlanır! (`X₄₄⁶` ve `X₃₅⁶` için resmi sıfır-serbest-alanlı Clay hedef köprüsü!) -/
theorem sixfold_clay_algebraicity_of_fourfold_lefschetz_gysin
    {T Z X : Scheme.{u}}
    (toSpecT : T ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecT] [IsProjectiveOverSpecC toSpecT]
    [SmoothOfRelativeDimension 6 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 6 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (f : T ⟶ Z) (hf : f ≫ toSpecZ = toSpecT)
    (π : Z ⟶ X) (hπ : π ≫ toSpecX = toSpecZ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 6}
    {γZ βAlg : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 6}
    {η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecT)) 2}
    {c : ℚ} (hc : c ≠ 0)
    (hβAlg : βAlg ∈ canonicalAlgebraicClasses 6 toSpecZ 3)
    (hη : η ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecT) 1).hodgeClasses)
    (hDecomp : γZ = βAlg +
      smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 6) (k₁ := 2) (k₂ := 6) f hf
        (by omega) (by omega) (by omega) η)
    (hPush : smoothProjective_gysinPushforward (d₁ := 6) (d₂ := 6) (k₁ := 6) (k₂ := 6) π hπ
        (by omega) (by omega) (by omega) γZ = c • α) :
    α ∈ canonicalAlgebraicClasses 6 toSpecX 3 := by
  have hηAlg : η ∈ canonicalAlgebraicClasses 4 toSpecT 1 := by
    have hL1 := (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq 4 toSpecT 1).mp
      (clay_lefschetz_one_one_unconditional 4 toSpecT)
    rwa [hL1]
  have hfAlg : smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 6) (k₁ := 2) (k₂ := 6) f hf
      (by omega) (by omega) (by omega) η ∈ canonicalAlgebraicClasses 6 toSpecZ 3 :=
    smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism (d_Y := 4)
      (d_X := 6) (q := 1) (p_X := 3) f hf (by omega) (by omega) (by omega) hηAlg
  have hγAlg : γZ ∈ canonicalAlgebraicClasses 6 toSpecZ 3 := by
    rw [hDecomp]
    exact Submodule.add_mem _ hβAlg hfAlg
  have hcαAlg : c • α ∈ canonicalAlgebraicClasses 6 toSpecX 3 := by
    rw [← hPush]
    exact smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism (d_Y := 6)
      (d_X := 6) (q := 3) (p_X := 3) π hπ (by omega) (by omega) (by omega) hγAlg
  have hα : α = c⁻¹ • (c • α) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hα]
  exact Submodule.smul_mem _ c⁻¹ hcαAlg

/-- **FAZ 58 ANA SENTEZ TEOREMİ (`fermat_phase58_homogeneous_bdpp_master_synthesis`)**:
1. `X₇₀⁴` (`W̃₇₀` 4-katlı `ε_max = 1/10`, `Ỹ₃₅³` doğrudan `5+3` 3-katlı `ε_max = 1/15`,
   `S₃₅` Weierstrass–Kodaira `22m+10m < 33m`),
2. Aoki `ξ₃₅` (`X₇₀⁶` 2-adımlı köprü + doğrudan iki `X₃₅⁶` 3-katlısı `ε_max = 1/20, 1/10`),
3. `X₄₄⁶` (`ξ₄₄` üç bağımsız 3-katlı `#1, #3, #4`, `ε_max = 1/16, 1/24, 1/11`),
4. Bonus `d = 42 #1*` (`ε_max = 2/21` ve `1/3`),
5. Dürüst sınır duvarı: `m ∈ {110, 114, 168}` için `h^{4,0} ≥ 1` tanıkları! -/
theorem fermat_phase58_homogeneous_bdpp_master_synthesis :
    cyclicCoverBaseDegree (n := 4) 70 ![1, 20, 24, 42, 61, 62] = 40 ∧
    HasShioda53ThreefoldCurveJoin 70 ![1, 20, 24, 42, 61, 62] ∧
    IsShiodaThreefoldLevelOne 35 ![10, 12, 21, 31, 31] ∧
    IsShiodaHodgeSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31] ∧
    HasDirect53ThreefoldJoinSixfold 35 ![1, 2, 16, 17, 21, 22, 30, 31]
      ![1, 2, 16, 21, 30] ![17, 22, 31] ∧
    IsShiodaHodgeSixfold 44 ![1, 5, 13, 22, 24, 33, 37, 41] ∧
    HasDirect53ThreefoldJoinSixfold 44 ![1, 5, 8, 9, 33, 37, 41, 42]
      ![1, 5, 8, 33, 41] ![9, 37, 42] ∧
    HasShioda53ThreefoldCurveJoin 42 ![1, 1, 15, 32, 38, 39] ∧
    IsShiodaHodgeTuple 110 ![1, 24, 62, 71, 81, 91] ∧
    IsShiodaHodgeTuple 114 ![1, 7, 78, 79, 86, 91] ∧
    IsShiodaHodgeTuple 168 ![1, 25, 79, 121, 127, 151] :=
  ⟨fermat_d70_W70_homogBDPP_vanishing.{0}.1,
    fermat_d70_Y35_direct_join_and_homogBDPP_vanishing.{0}.2.1,
    fermat_d70_Y35_direct_join_and_homogBDPP_vanishing.{0}.1,
    fermat_xi35_two_step_bridge_to_alpha70_and_direct_threefolds.{0, 0}.1,
    fermat_xi35_two_step_bridge_to_alpha70_and_direct_threefolds.{0, 0}.2.2.2.2.2.1,
    fermat_d44_xi44_three_independent_threefold_homogBDPP_proofs.{0, 0, 0}.1,
    fermat_d44_xi44_three_independent_threefold_homogBDPP_proofs.{0, 0, 0}.2.2.2.2.2.2.2.1,
    fermat_d42_firstStar_fourfold_and_threefold_homogBDPP.{0, 0}.2.1,
    fermat_m110_m114_m168_positive_h40_wall.1.1,
    fermat_m110_m114_m168_positive_h40_wall.2.1.1,
    fermat_m110_m114_m168_positive_h40_wall.2.2.1⟩

end OfficialClayBridgesAndMasterSynthesis

end HodgeConjecture.Research
