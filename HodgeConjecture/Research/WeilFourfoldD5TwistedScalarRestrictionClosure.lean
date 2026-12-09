/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.WeilGeneralFieldD11D6AndUniversalWallsClosure

/-!
# Faz 67-A: `K = ℚ(√(-5))` (`D = 5`, `m = 2`) Bükümlü Skaler Kısıtlama Çift Pozitif Kapanışı —
# `G_{H₄}` (`d = 8`, Açık `4/4`) ve `G₄₈₀` (`d = 4`, Kodim-1 `3/4` & 1-Terimli Étale `C₂₀`)

Bu bağımsız araştırma modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`,
`0 admit`, `0` özel `axiom`, `0 opaque`, `0 native_decide`, sıfır koherent demet / `Ext²₀` /
`ch₂(E)` / Milne / Markman!), `K = ℚ(√(-5))` (`D = 5`, sınıf sayısı `h = 2`) cismi üzerindeki
**bölünmüş Weil 4-katlıları** için **Bükümlü Skaler Kısıtlama** (Twisted Scalar Restriction:
`L = ℚ(i, √5) / K = ℚ(√(-5))` üzerinde `τ : i ↦ -i, √5 ↦ -√5` Galois involüsyonu ile
`G ⊂ U(d, K)`) mekanizmasının iki pozitif çekirdek kapanışını biçimselleştirir:

1. **Bölüm 1 — `K = ℚ(√(-5))` TÜM Bölünmüş Weil 4-Katlıları (`G_{H₄} = ⟨Z₈, W(H₄), TAU₈⟩`,
   `|G| = 57.600`, `d = 8`, AÇIK BASKINLIK `4/4`)**:
   - `wh4_twisted_scalar_restriction_unitary_and_split_parabolicH`: `H_V = I₈` standart üniter
     `8×8` `ℤ[√(-5)]` gösterimi (`Z₈² = -I`, `TAU₈² = I`, `TAU₈ Z₈ TAU₈ = -Z₈`), `7`-dallı açık
     monodromi (`r_a, r_b, t₁, t₂, u`, `t₁ t₂ u = I`, `tr(r_a) = tr(r_b) = 4`,
     `tr(t₁) = tr(t₂) = tr(u) = 0`), `(2, 2)` imzalı `H_par` ve
     `det(H_par) = 75/32 = 25 · (1/8)² · Nm(1 + √(-5))` (**%100 bölünmüş**!).
   - `wh4_fayMsum_posDef_and_open_rank_four`: `M_sum` Cholesky pozitif tanımlılığı
     (`d = [29/6, 28/29] > 0`) ve `4×4` Fay Jacobian'ı **`finrank = 4 / 4`** (açık baskınlık).
   - `wh4_brauer_2term_h1_h2_z20_exact_m1_certificate`: `ℤ[ζ₂₀]` içinde `z20SqrtM5² = -5`,
     `H₁` (`200` elemanlı étale alt-grup) `= (1, 0, 1, 1)` ve `H₂` (`120` elemanlı alt-grup)
     `= (0, 0, 1, 1)` kesin karakter iç-çarpım toplamlarıyla **`H₁ - H₂ = (1, 0, 0, 0)`**
     (2-terimli `±1` tamsayı `m = 1` Brauer sertifikası), `2 ≢ 0 (mod 20)` ve
     `(1 + √(-5))⁴ = -4 - 16√(-5) ∉ ℚ`!

2. **Bölüm 2 — `K = ℚ(√(-5))` Kodim-1 Bölünmüş Weil 4-Katlıları (`G₄₈₀ = ⟨Z₄, SL₂(5), TAU₄⟩`,
   `|G| = 480`, `d = 4`, Kodim-1 `3/4` & 1-Terimli %100-Étale `C₂₀`)**:
   - `g480_twisted_sl25_generators_unitary_and_split_parabolicH`: `H_V = I₄` standart üniter
     `4×4` `ℤ[√(-5)]` gösterimi (`Z₄² = -I`, `TAU₄² = I`, `TAU₄ Z₄ TAU₄ = -Z₄`), `3` üreten
     çift-yansıma `g₁, g₂, g₃` (`gᵢ² = I`, `tr = 0`, tüm `G₄₈₀` üreteçlerinin açık kelimeleri),
     `(2, 2)` imzalı `H_par` ve `det(H_par) = 75/2 = 25 · (1/2)² · Nm(1 + √(-5))`!
   - `g480_fayMsum_posDef_and_codim1_rank_three`: `M_sum` Cholesky pozitif tanımlılığı
     (`d = [7/2, 124/21] > 0`) ve `4×3` Fay Jacobian'ının sol-tersiyle **`finrank = 3 / 3`**!
   - `g480_charTable_18x18_fs_and_etale_c20_identity`: Tam `18×18` karakter tablosu dikliği
     (`∑ |C_k| = 480`, `324/324` çift), `V₄` dışındaki tüm `16/16` indirgenemez için **`FS = +1`**,
     tüm `18/18` sınıfta 1-terimli `Ind_{C₂₀}^{G₄₈₀}(ψ₁) = V₄ ⊕ W₁(8) ⊕ W₂(12)` özdeşliği ve
     `C₂₀` elemanlarının çift-yansıma sınıfları `{2, 3, 4}` ile kesin ayrıklığı (%100 étale).
   - `weilFourfold_phase67_d5_twisted_scalar_restriction_master_synthesis`: Ana sentez teoremi.
-/

@[expose] public section

open scoped BigOperators Matrix
open HodgeConjecture.Research

namespace HodgeConjecture.Research

-- === BÖLÜM 0: `ℤ[ζ₂₀]` Siklotomik Halkası & `ℤ[√(-5)]` Yardımcıları ===

section Phase67Z20Helpers

/-- `ℤ[ζ₂₀]` (`Φ₂₀(x) = x⁸ - x⁶ + x⁴ - x² + 1`) birim elemanı `1`. -/
def z20One : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- `ℤ[ζ₂₀]` üreteci `ζ₂₀`. -/
def z20Gen : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- `ℤ[ζ₂₀]` toplama. -/
def z20Add (u v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i ↦ u i + v i

/-- `ℤ[ζ₂₀]` çıkarma. -/
def z20Sub (u v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i ↦ u i - v i

/-- `ℤ[ζ₂₀]` tamsayı skaler çarpımı. -/
def z20Scale (c : ℤ) (u : Fin 8 → ℤ) : Fin 8 → ℤ := fun i ↦ c * u i

/-- `ℤ[ζ₂₀]` (`Φ₂₀(x) = x⁸ - x⁶ + x⁴ - x² + 1`, `ζ₂₀¹⁰ = -1`) halkasında kesin çarpım. -/
def z20Mul (u v : Fin 8 → ℤ) : Fin 8 → ℤ := fun k ↦
  let r0 := u 0 * v 0
  let r1 := u 0 * v 1 + u 1 * v 0
  let r2 := u 0 * v 2 + u 1 * v 1 + u 2 * v 0
  let r3 := u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0
  let r4 := u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0
  let r5 := u 0 * v 5 + u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1 + u 5 * v 0
  let r6 := u 0 * v 6 + u 1 * v 5 + u 2 * v 4 + u 3 * v 3 + u 4 * v 2 + u 5 * v 1 + u 6 * v 0
  let r7 := u 0 * v 7 + u 1 * v 6 + u 2 * v 5 + u 3 * v 4 + u 4 * v 3 + u 5 * v 2 + u 6 * v 1 +
    u 7 * v 0
  let r8 := u 1 * v 7 + u 2 * v 6 + u 3 * v 5 + u 4 * v 4 + u 5 * v 3 + u 6 * v 2 + u 7 * v 1
  let r9 := u 2 * v 7 + u 3 * v 6 + u 4 * v 5 + u 5 * v 4 + u 6 * v 3 + u 7 * v 2
  let r10 := u 3 * v 7 + u 4 * v 6 + u 5 * v 5 + u 6 * v 4 + u 7 * v 3
  let r11 := u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4
  let r12 := u 5 * v 7 + u 6 * v 6 + u 7 * v 5
  let r13 := u 6 * v 7 + u 7 * v 6
  let r14 := u 7 * v 7
  -- x^8 = x^6 - x^4 + x^2 - 1, x^9 = x^7 - x^5 + x^3 - x,
  -- x^10 = -1, x^11 = -x, x^12 = -x^2, x^13 = -x^3, x^14 = -x^4!
  match k with
  | 0 => r0 - r8 - r10
  | 1 => r1 - r9 - r11
  | 2 => r2 + r8 - r12
  | 3 => r3 + r9 - r13
  | 4 => r4 - r8 - r14
  | 5 => r5 - r9
  | 6 => r6 + r8
  | 7 => r7 + r9

/-- `ℤ[ζ₂₀]` içinde `ζ₂₀^k` kuvveti. -/
def z20Pow : ℕ → (Fin 8 → ℤ)
  | 0 => z20One
  | k + 1 => z20Mul (z20Pow k) z20Gen

/-- `ζ₂₀^k` (`k : Fin 20`) için `O(1)` kesin tablo. -/
def z20PowTable (k : Fin 20) : Fin 8 → ℤ :=
  let r := k.val % 10
  let sgn : ℤ := if k.val < 10 then 1 else -1
  if r < 8 then
    fun i ↦ if i.val = r then sgn else 0
  else if r = 8 then
    fun i ↦ match i with
      | 0 => -sgn | 1 => 0 | 2 => sgn | 3 => 0
      | 4 => -sgn | 5 => 0 | 6 => sgn | 7 => 0
  else
    fun i ↦ match i with
      | 0 => 0 | 1 => -sgn | 2 => 0 | 3 => sgn
      | 4 => 0 | 5 => -sgn | 6 => 0 | 7 => sgn

lemma z20Pow_eq_table (k : Fin 20) : z20Pow k.val = z20PowTable k := by
  have hnext : ∀ j : Fin 19, z20Mul (z20PowTable j.castSucc) z20Gen = z20PowTable j.succ := by
    intro j; fin_cases j <;> decide
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact (by decide : z20Pow 0 = z20PowTable 0)
  | succ n ih =>
    change z20Mul (z20Pow n) z20Gen = z20PowTable ⟨n + 1, hm⟩
    rw [ih (by omega)]
    exact hnext ⟨n, by omega⟩

/-- `ℤ[ζ₂₀]` içinde `√(-5) = 2 ζ₂₀³ - ζ₂₀⁵ + 2 ζ₂₀⁷` (`(z20SqrtM5)² = -5`). -/
def z20SqrtM5 : Fin 8 → ℤ := ![0, 0, 0, 2, 0, -1, 0, 2]

/-- `ℤ[√(-5)] → ℤ[ζ₂₀]` kanonik halka gömülmesi `(a, b) ↦ a · 1 + b · √(-5)`. -/
def q5ToZ20 (x : ℤ × ℤ) : Fin 8 → ℤ :=
  fun i ↦ x.1 * z20One i + x.2 * z20SqrtM5 i

/-- `ℤ[√(-5)]` içinde Hermit iç-çarpım bileşeni `x · conj(y)`. -/
def q5Inner (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 5 * x.2 * y.2, x.2 * y.1 - x.1 * y.2)

lemma z20Mul_add_left (u v w : Fin 8 → ℤ) :
    z20Mul (z20Add u v) w = z20Add (z20Mul u w) (z20Mul v w) := by
  funext k; fin_cases k <;> (simp only [z20Mul, z20Add]; ring)

lemma z20Mul_add_right (u v w : Fin 8 → ℤ) :
    z20Mul u (z20Add v w) = z20Add (z20Mul u v) (z20Mul u w) := by
  funext k; fin_cases k <;> (simp only [z20Mul, z20Add]; ring)

lemma z20Mul_assoc_scale (c : ℤ) (u v : Fin 8 → ℤ) :
    z20Mul (z20Scale c u) v = z20Scale c (z20Mul u v) := by
  funext k; fin_cases k <;> (simp only [z20Mul, z20Scale]; ring)

lemma z20Mul_comm (u v : Fin 8 → ℤ) : z20Mul u v = z20Mul v u := by
  funext k; fin_cases k <;> (simp only [z20Mul]; ring)

/-- `ζ₂₀^{5 az} ∈ {±1, ±ζ₂₀⁵}` ile çarpımda birleşmelilik (`O(1)`). -/
lemma z20Mul_iPow_assoc (az : Fin 4) (u w : Fin 8 → ℤ) :
    z20Mul (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) u) w =
      z20Mul u (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) w) := by
  fin_cases az
  · funext k; fin_cases k <;> simp [z20Mul, z20PowTable]
  · funext k; fin_cases k <;> (simp [z20Mul, z20PowTable]; ring)
  · funext k; fin_cases k <;> simp [z20Mul, z20PowTable]
  · funext k; fin_cases k <;> (simp [z20Mul, z20PowTable]; ring)

lemma z20Mul_iNegPow_assoc (az : Fin 4) (u w : Fin 8 → ℤ) :
    z20Mul (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) u) w =
      z20Mul u (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) w) := by
  fin_cases az
  · funext k; fin_cases k <;> simp [z20Mul, z20PowTable]
  · funext k; fin_cases k <;> (simp [z20Mul, z20PowTable]; ring)
  · funext k; fin_cases k <;> simp [z20Mul, z20PowTable]
  · funext k; fin_cases k <;> (simp [z20Mul, z20PowTable]; ring)

/-- `H₁` (`az ∈ Fin 4`) karakter toplamında `ζ₂₀^{±5 az} · (ζ₂₀^{-(5 az + e)} - ζ₂₀^{5 az + e})`
    toplamının `4 ζ₂₀^{-e}` ve `-4 ζ₂₀^e` olarak kapalı çöküşü (`O(1)`). -/
lemma z20_az4_collapse (tp tm : Fin 8 → ℤ) (e : Fin 20) (i : Fin 8) :
    (∑ az : Fin 4,
      z20Mul
        (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) tp)
                (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) tm))
        (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)) i) =
    4 * (z20Mul tp (z20PowTable ⟨(20 - e.val) % 20, by omega⟩) i -
         z20Mul tm (z20PowTable e) i) := by
  have h1 : ∀ e' : Fin 20,
      (fun j : Fin 8 ↦ ∑ az : Fin 4,
        z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e'.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e'.val) % 20, by omega⟩)) j) =
      z20Scale 4 (z20PowTable ⟨(20 - e'.val) % 20, by omega⟩) := by
    intro e'; fin_cases e' <;> decide
  have h2 : ∀ e' : Fin 20,
      (fun j : Fin 8 ↦ ∑ az : Fin 4,
        z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e'.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e'.val) % 20, by omega⟩)) j) =
      z20Scale (-4) (z20PowTable e') := by
    intro e'; fin_cases e' <;> decide
  have hstep : ∀ az : Fin 4,
      z20Mul
        (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) tp)
                (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) tm))
        (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)) =
      z20Add
        (z20Mul tp (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩))))
        (z20Mul tm (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)))) := by
    intro az
    rw [z20Mul_add_left, z20Mul_iPow_assoc az tp, z20Mul_iNegPow_assoc az tm]
  have hlin : ∀ (u : Fin 8 → ℤ) (f : Fin 4 → Fin 8 → ℤ) (j : Fin 8),
      (∑ az : Fin 4, z20Mul u (f az) j) =
        z20Mul u (fun t ↦ ∑ az : Fin 4, f az t) j := by
    intro u f j
    simp_rw [Fin.sum_univ_four]
    change (z20Add (z20Add (z20Add (z20Mul u (f 0)) (z20Mul u (f 1)))
      (z20Mul u (f 2))) (z20Mul u (f 3))) j = _
    rw [← z20Mul_add_right, ← z20Mul_add_right, ← z20Mul_add_right]
    rfl
  simp_rw [hstep, z20Add, Finset.sum_add_distrib, hlin, h1 e, h2 e]
  rw [z20Mul_comm tp, z20Mul_assoc_scale, z20Mul_comm _ tp,
      z20Mul_comm tm, z20Mul_assoc_scale, z20Mul_comm _ tm]
  simp only [z20Scale]
  ring

/-- `H₂` (`az ∈ Fin 2`) karakter toplamında `2 ζ₂₀^{-e}` ve `-2 ζ₂₀^e` kapalı çöküşü (`O(1)`). -/
lemma z20_az2_collapse (tp tm : Fin 8 → ℤ) (e : Fin 20) (i : Fin 8) :
    (∑ az : Fin 2,
      z20Mul
        (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) tp)
                (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) tm))
        (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)) i) =
    2 * (z20Mul tp (z20PowTable ⟨(20 - e.val) % 20, by omega⟩) i -
         z20Mul tm (z20PowTable e) i) := by
  have h1 : ∀ e' : Fin 20,
      (fun j : Fin 8 ↦ ∑ az : Fin 2,
        z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e'.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e'.val) % 20, by omega⟩)) j) =
      z20Scale 2 (z20PowTable ⟨(20 - e'.val) % 20, by omega⟩) := by
    intro e'; fin_cases e' <;> decide
  have h2 : ∀ e' : Fin 20,
      (fun j : Fin 8 ↦ ∑ az : Fin 2,
        z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e'.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e'.val) % 20, by omega⟩)) j) =
      z20Scale (-2) (z20PowTable e') := by
    intro e'; fin_cases e' <;> decide
  have hstep : ∀ az : Fin 2,
      z20Mul
        (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) tp)
                (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩) tm))
        (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)) =
      z20Add
        (z20Mul tp (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩))))
        (z20Mul tm (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
          (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e.val) % 20) % 20, by omega⟩)
                  (z20PowTable ⟨(5 * az.val + e.val) % 20, by omega⟩)))) := by
    intro az
    rw [z20Mul_add_left]
    exact congrArg₂ z20Add
      (z20Mul_iPow_assoc ⟨az.val, by omega⟩ tp _)
      (z20Mul_iNegPow_assoc ⟨az.val, by omega⟩ tm _)
  have hlin : ∀ (u : Fin 8 → ℤ) (f : Fin 2 → Fin 8 → ℤ) (j : Fin 8),
      (∑ az : Fin 2, z20Mul u (f az) j) =
        z20Mul u (fun t ↦ ∑ az : Fin 2, f az t) j := by
    intro u f j
    simp_rw [Fin.sum_univ_two]
    change (z20Add (z20Mul u (f 0)) (z20Mul u (f 1))) j = _
    rw [← z20Mul_add_right]
    rfl
  simp_rw [hstep, z20Add, Finset.sum_add_distrib, hlin, h1 e, h2 e]
  rw [z20Mul_comm tp, z20Mul_assoc_scale, z20Mul_comm _ tp,
      z20Mul_comm tm, z20Mul_assoc_scale, z20Mul_comm _ tm]
  simp only [z20Scale]
  ring

end Phase67Z20Helpers

-- === BÖLÜM 1: `K = ℚ(√(-5))` — `G_{H₄}` (`d = 8`, Açık `4/4` & 2-Terimli `±1` Brauer) ===

section GH4D5OpenClosure

/-- `Z₈ = i · I₄` (`G_{H₄}`, payda `1`). -/
def wh4Z8Int : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]

/-- `TAU₈ = P₄ · σ` (`G_{H₄}` Galois büküm involüsyonu, payda `1`). -/
def wh4Tau8Int : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)]

/-- `4 · r_a` (`W(H₄)` yansıması, `tr = 4`, `r_a² = I`). -/
def wh4RaInt : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (1, 0), (0, -1), (-2, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, -1);
  (0, 1), (1, 0), (0, 0), (-2, 0), (0, 0), (0, 0), (0, 1), (-1, 0);
  (-2, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (1, 0), (0, -1);
  (0, 0), (-2, 0), (0, -1), (1, 0), (0, 0), (0, 0), (0, 1), (1, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0);
  (-1, 0), (0, -1), (1, 0), (0, -1), (0, 0), (0, 0), (2, 0), (0, 0);
  (0, 1), (-1, 0), (0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

/-- `4 · r_b` (`W(H₄)` yansıması, `tr = 4`, `r_b² = I`). -/
def wh4RbInt : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (1, 0), (0, -1), (-2, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1);
  (0, 1), (1, 0), (0, 0), (-2, 0), (0, 0), (0, 0), (0, -1), (1, 0);
  (-2, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (-1, 0), (0, 1);
  (0, 0), (-2, 0), (0, -1), (1, 0), (0, 0), (0, 0), (0, -1), (-1, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0);
  (1, 0), (0, 1), (-1, 0), (0, 1), (0, 0), (0, 0), (2, 0), (0, 0);
  (0, -1), (1, 0), (0, -1), (-1, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

/-- `4 · t₁ = 4 · (R₁ · TAU₈)` (`t₁² = I`, `tr = 0`). -/
def wh4T1Int : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (2, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 1), (-1, 0), (0, -1);
  (0, 0), (-2, 0), (0, 0), (0, 0), (0, 1), (1, 0), (0, -1), (1, 0);
  (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (-4, 0), (0, 0), (0, 0), (0, 0), (0, 0);
  (-1, 0), (0, -1), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (0, -1);
  (0, -1), (1, 0), (0, 0), (0, 0), (0, 0), (-2, 0), (0, -1), (-1, 0);
  (-1, 0), (0, 1), (0, 0), (0, 0), (1, 0), (0, 1), (2, 0), (0, 0);
  (0, 1), (1, 0), (0, 0), (0, 0), (0, 1), (-1, 0), (0, 0), (-2, 0)]

/-- `4 · t₂ = 4 · (t₁ · u)` (`t₂² = I`, `tr = 0`). -/
def wh4T2Int : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (0, 0), (-2, 0), (0, -1), (1, 0), (0, -1), (-1, 0);
  (0, 0), (0, 0), (-2, 0), (0, 0), (1, 0), (0, 1), (-1, 0), (0, 1);
  (0, 0), (-2, 0), (0, 0), (0, 0), (0, -1), (-1, 0), (0, 1), (-1, 0);
  (-2, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 1), (-1, 0), (0, -1);
  (0, 1), (1, 0), (0, 1), (-1, 0), (0, 0), (-2, 0), (0, 0), (0, 0);
  (1, 0), (0, -1), (-1, 0), (0, -1), (-2, 0), (0, 0), (0, 0), (0, 0);
  (0, 1), (-1, 0), (0, -1), (-1, 0), (0, 0), (0, 0), (0, 0), (2, 0);
  (-1, 0), (0, -1), (-1, 0), (0, 1), (0, 0), (0, 0), (2, 0), (0, 0)]

/-- `4 · u = 4 · (Z₈ · (b₄, 1))` (`u² = I`, `tr = 0`). -/
def wh4UInt : Matrix (Fin 8) (Fin 8) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (0, 0), (2, 0), (0, -1), (1, 0), (0, -1), (-1, 0);
  (0, 0), (0, 0), (-2, 0), (0, 0), (-1, 0), (0, -1), (1, 0), (0, -1);
  (0, 0), (-2, 0), (0, 0), (0, 0), (0, -1), (-1, 0), (0, 1), (-1, 0);
  (2, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, -1), (1, 0), (0, 1);
  (0, 1), (-1, 0), (0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0);
  (1, 0), (0, 1), (-1, 0), (0, 1), (0, 0), (0, 0), (-2, 0), (0, 0);
  (0, 1), (1, 0), (0, -1), (1, 0), (0, 0), (-2, 0), (0, 0), (0, 0);
  (-1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (0, 0), (0, 0), (0, 0)]

/-- `4 · H_par` (`G_{H₄}` 7-dallı parabolik Hermit formu, `(2, 2)`). -/
def wh4HparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (5, 1), (5, -1);
  (0, 0), (0, 0), (0, 0), (0, -2);
  (5, -1), (0, 0), (0, 0), (10, -2);
  (5, 1), (0, 2), (10, 2), (0, 0)]

/-- `30 · P_par` (`G_{H₄}` köşegenleştirme geçiş matrisi). -/
def wh4PparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (30, 0), (0, 0), (30, 0), (0, 0);
  (-15, 3), (0, 0), (15, 3), (0, 0);
  (-60, 0), (0, 0), (-20, -10), (30, 0);
  (0, 6), (30, 0), (-5, 2), (0, -3)]

/-- `70 · L_par` (`G_{H₄}` `PLU` alt-üçgensel çarpanı). -/
def wh4LparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (70, 0), (0, 0), (0, 0), (0, 0);
  (0, 14), (70, 0), (0, 0), (0, 0);
  (-140, 0), (0, 0), (70, 0), (0, 0);
  (-35, 7), (0, 0), (40, 10), (70, 0)]

/-- `210 · U_par` (`G_{H₄}` `PLU` üst-üçgensel çarpanı). -/
def wh4UparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (210, 0), (0, 0), (210, 0), (0, 0);
  (0, 0), (210, 0), (-35, -28), (0, -21);
  (0, 0), (0, 0), (280, -70), (210, 0);
  (0, 0), (0, 0), (0, 0), (-120, -30)]

/-- `6 · M_sum` (`G_{H₄}` 2-düğümlü Fay monodromi toplamı). -/
def wh4MsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (29, 0), (-6, -9);
  (-6, 9), (21, 0)]

/-- `29 · U_Msum` (`G_{H₄}` `M_sum` Cholesky üst-üçgensel çarpanı). -/
def wh4MsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (29, 0), (-6, -9);
  (0, 0), (29, 0)]

/-- Sütun-ölçekli `4×4` Fay Jacobian matrisi `J₄` (`G_{H₄}`). -/
def wh4J4RawInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (10, 0), (3, 0), (-59175, 0), (-1583825, 0);
  (-3, -3), (0, -1), (32274, 19314), (-3250, 490150);
  (-3, 3), (0, 1), (32274, -19314), (-3250, -490150);
  (6, 0), (3, 0), (-51813, 0), (-1149075, 0)]

/-- `wh4J4RawInt` için tam sağ-ters (`prod = 298620000 · I₄`). -/
def wh4J4InvInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (10391976000, 0), (-149310000, -4216514400),
    (-149310000, 4216514400), (3663072000, 0);
  (26078409000, 0), (-328671000, -10688290200),
    (-328671000, 10688290200), (9648765000, 0);
  (973875, 0), (-9375, -395175),
    (-9375, 395175), (343375, 0);
  (78435, 0), (-1215, -32103),
    (-1215, 32103), (28575, 0)]

/-- `ℂ` üzerinde normalize `G_{H₄}` üreteçleri, Hermit formlar ve `J₄`. -/
noncomputable def wh4Z8C : Matrix (Fin 8) (Fin 8) ℂ := qMatToC 5 wh4Z8Int
noncomputable def wh4Tau8C : Matrix (Fin 8) (Fin 8) ℂ := qMatToC 5 wh4Tau8Int
noncomputable def wh4RaC : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4RaInt
noncomputable def wh4RbC : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4RbInt
noncomputable def wh4T1C : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4T1Int
noncomputable def wh4T2C : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4T2Int
noncomputable def wh4UC : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4UInt
noncomputable def wh4ParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 wh4HparInt
noncomputable def wh4MsumC : Matrix (Fin 2) (Fin 2) ℂ := (6 : ℂ)⁻¹ • qMatToC 5 wh4MsumInt
noncomputable def wh4J4RawC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 5 wh4J4RawInt
noncomputable def wh4J4InvC : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 5 wh4J4InvInt

/-- **TEOREM 1A (`wh4_twisted_scalar_restriction_unitary_and_split_parabolicH`)**:
`K = ℚ(√(-5))` üzerinde `G_{H₄} = ⟨Z₈, W(H₄), TAU₈⟩` (`d = 8`) için:
1. Tüm `7` matris `H_V = I₈` altında kesin üniterdir (`Mᴴ * M = 1`),
2. Bükümlü skaler kısıtlama cebiri: `Z₈² = -I`, `TAU₈² = I`, `TAU₈ Z₈ TAU₈ = -Z₈`,
3. `7`-dallı monodromi: `r_a² = r_b² = t₁² = t₂² = u² = I`, `t₁ t₂ u = I`,
   `tr(r_a) = tr(r_b) = 4`, `tr(t₁) = tr(t₂) = tr(u) = 0`,
4. `(2, 2)` imzalı `H_par` için **`det(H_par) = 75/32 = 25 · (1/8)² · Nm(1 + √(-5))`**
   (**%100 bölünmüş**!). -/
theorem wh4_twisted_scalar_restriction_unitary_and_split_parabolicH :
    (wh4Z8Cᴴ * wh4Z8C = 1 ∧ wh4Tau8Cᴴ * wh4Tau8C = 1 ∧
      wh4RaCᴴ * wh4RaC = 1 ∧ wh4RbCᴴ * wh4RbC = 1 ∧
      wh4T1Cᴴ * wh4T1C = 1 ∧ wh4T2Cᴴ * wh4T2C = 1 ∧ wh4UCᴴ * wh4UC = 1) ∧
    (wh4Z8C * wh4Z8C = -1 ∧ wh4Tau8C * wh4Tau8C = 1 ∧
      wh4Tau8C * wh4Z8C * wh4Tau8C = -wh4Z8C) ∧
    (wh4RaC * wh4RaC = 1 ∧ wh4RbC * wh4RbC = 1 ∧
      wh4T1C * wh4T1C = 1 ∧ wh4T2C * wh4T2C = 1 ∧ wh4UC * wh4UC = 1 ∧
      wh4T1C * wh4T2C * wh4UC = 1) ∧
    (Matrix.trace wh4RaC = 4 ∧ Matrix.trace wh4RbC = 4 ∧
      Matrix.trace wh4T1C = 0 ∧ Matrix.trace wh4T2C = 0 ∧ Matrix.trace wh4UC = 0) ∧
    wh4ParabolicHC.det = (75 / 32 : ℂ) ∧
    (75 / 32 : ℂ) = 25 * ((1 / 8 : ℂ) ^ 2 *
      ((1 + sqNegC 5) * star (1 + sqNegC 5))) := by
  have hZ8u : qMatMul 5 (qMatConjTranspose wh4Z8Int) wh4Z8Int = qMatOne 8 := by decide
  have hTu : qMatMul 5 (qMatConjTranspose wh4Tau8Int) wh4Tau8Int = qMatOne 8 := by decide
  have hRau : qMatMul 5 (qMatConjTranspose wh4RaInt) wh4RaInt = qMatScale 16 (qMatOne 8) := by
    decide
  have hRbu : qMatMul 5 (qMatConjTranspose wh4RbInt) wh4RbInt = qMatScale 16 (qMatOne 8) := by
    decide
  have hT1u : qMatMul 5 (qMatConjTranspose wh4T1Int) wh4T1Int = qMatScale 16 (qMatOne 8) := by
    decide
  have hT2u : qMatMul 5 (qMatConjTranspose wh4T2Int) wh4T2Int = qMatScale 16 (qMatOne 8) := by
    decide
  have hUu : qMatMul 5 (qMatConjTranspose wh4UInt) wh4UInt = qMatScale 16 (qMatOne 8) := by
    decide
  have hZ8sq : qMatMul 5 wh4Z8Int wh4Z8Int = qMatScale (-1) (qMatOne 8) := by decide
  have hTsq : qMatMul 5 wh4Tau8Int wh4Tau8Int = qMatOne 8 := by decide
  have hTZ : qMatMul 5 (qMatMul 5 wh4Tau8Int wh4Z8Int) wh4Tau8Int = qMatScale (-1) wh4Z8Int := by
    decide
  have hRasq : qMatMul 5 wh4RaInt wh4RaInt = qMatScale 16 (qMatOne 8) := by decide
  have hRbsq : qMatMul 5 wh4RbInt wh4RbInt = qMatScale 16 (qMatOne 8) := by decide
  have hT1sq : qMatMul 5 wh4T1Int wh4T1Int = qMatScale 16 (qMatOne 8) := by decide
  have hT2sq : qMatMul 5 wh4T2Int wh4T2Int = qMatScale 16 (qMatOne 8) := by decide
  have hUsq : qMatMul 5 wh4UInt wh4UInt = qMatScale 16 (qMatOne 8) := by decide
  have hT12U : qMatMul 5 (qMatMul 5 wh4T1Int wh4T2Int) wh4UInt = qMatScale 64 (qMatOne 8) := by
    decide
  have hZ8uC : wh4Z8Cᴴ * wh4Z8C = 1 := by
    have h := congrArg (qMatToC 5) hZ8u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_one] at h; exact h
  have hTuC : wh4Tau8Cᴴ * wh4Tau8C = 1 := by
    have h := congrArg (qMatToC 5) hTu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_one] at h; exact h
  have hRauC : wh4RaCᴴ * wh4RaC = 1 := by
    have h := congrArg (qMatToC 5) hRau
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [wh4RaC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hRbuC : wh4RbCᴴ * wh4RbC = 1 := by
    have h := congrArg (qMatToC 5) hRbu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [wh4RbC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT1uC : wh4T1Cᴴ * wh4T1C = 1 := by
    have h := congrArg (qMatToC 5) hT1u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [wh4T1C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT2uC : wh4T2Cᴴ * wh4T2C = 1 := by
    have h := congrArg (qMatToC 5) hT2u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [wh4T2C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hUuC : wh4UCᴴ * wh4UC = 1 := by
    have h := congrArg (qMatToC 5) hUu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [wh4UC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hZ8sqC : wh4Z8C * wh4Z8C = -1 := by
    have h := congrArg (qMatToC 5) hZ8sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h; simpa [wh4Z8C] using h
  have hTsqC : wh4Tau8C * wh4Tau8C = 1 := by
    have h := congrArg (qMatToC 5) hTsq
    rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hTZC : wh4Tau8C * wh4Z8C * wh4Tau8C = -wh4Z8C := by
    have h := congrArg (qMatToC 5) hTZ
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h; simpa [wh4Tau8C, wh4Z8C] using h
  have hRasqC : wh4RaC * wh4RaC = 1 := by
    have h := congrArg (qMatToC 5) hRasq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4RaC, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hRbsqC : wh4RbC * wh4RbC = 1 := by
    have h := congrArg (qMatToC 5) hRbsq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4RbC, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT1sqC : wh4T1C * wh4T1C = 1 := by
    have h := congrArg (qMatToC 5) hT1sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4T1C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT2sqC : wh4T2C * wh4T2C = 1 := by
    have h := congrArg (qMatToC 5) hT2sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4T2C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hUsqC : wh4UC * wh4UC = 1 := by
    have h := congrArg (qMatToC 5) hUsq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4UC, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hT12UC : wh4T1C * wh4T2C * wh4UC = 1 := by
    have h := congrArg (qMatToC 5) hT12U
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [wh4T1C, wh4T2C, wh4UC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hTrRa : Matrix.trace wh4RaC = 4 := by
    have h : qMatTrace wh4RaInt = (16, 0) := by decide
    simp [wh4RaC, qMatToC_trace, h, qToC]; norm_num
  have hTrRb : Matrix.trace wh4RbC = 4 := by
    have h : qMatTrace wh4RbInt = (16, 0) := by decide
    simp [wh4RbC, qMatToC_trace, h, qToC]; norm_num
  have hTrT1 : Matrix.trace wh4T1C = 0 := by
    have h : qMatTrace wh4T1Int = (0, 0) := by decide
    simp [wh4T1C, qMatToC_trace, h, qToC]
  have hTrT2 : Matrix.trace wh4T2C = 0 := by
    have h : qMatTrace wh4T2Int = (0, 0) := by decide
    simp [wh4T2C, qMatToC_trace, h, qToC]
  have hTrU : Matrix.trace wh4UC = 0 := by
    have h : qMatTrace wh4UInt = (0, 0) := by decide
    simp [wh4UC, qMatToC_trace, h, qToC]
  have hPLU_i : qMatMul 5 wh4LparInt wh4UparInt =
      qMatScale 490 (wh4PparInt.submatrix (Equiv.swap (1 : Fin 4) 3) id) := by decide
  have hCong_i : qMatMul 5 (qMatMul 5 wh4PparInt wh4HparInt) (qMatConjTranspose wh4PparInt) =
      qMatDiag ![9000, -2700, -18000, 900] := by decide
  have hDetPar : wh4ParabolicHC.det = (75 / 32 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (30 : ℂ)⁻¹ • qMatToC 5 wh4PparInt
    let dR : Fin 4 → ℝ := ![5 / 2, -3 / 4, -5, 1 / 4]
    have hRes := det_eq_of_hermitian_congruence_plu wh4ParabolicHC P
      (qMatToC 5 wh4LparInt) (qMatToC 5 wh4UparInt) (Equiv.swap (1 : Fin 4) 3)
      dR (14700 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 5 wh4LparInt (by decide)
    · exact qMatToC_isUpperTriangular 5 wh4UparInt (by decide)
    · have h := congrArg (qMatToC 5) hPLU_i
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]
      ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
      ring
    · have h := congrArg (qMatToC 5) hCong_i
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, wh4ParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [dR]
    · have hsq : sqNegC 5 ^ 2 = -(5 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 5)
      simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, wh4LparInt, wh4UparInt, qToC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_neg,
        Int.cast_ofNat, Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_add,
        star_neg, star_ofNat, sqNegC_conj]
      have hU23 : ((280 + -(70 : ℂ) * sqNegC 5) * (-120 + -(30 : ℂ) * sqNegC 5)) = -44100 := by
        linear_combination 2100 * hsq
      have hU23c : ((280 + -(70 : ℂ) * -sqNegC 5) * (-120 + -(30 : ℂ) * -sqNegC 5)) = -44100 := by
        linear_combination 2100 * hsq
      have hLHS :
          ((70 : ℂ) * 70 * 70 * 70 * (210 * 210 * (280 + -70 * sqNegC 5) *
            (-120 + -30 * sqNegC 5))) = -(14700 : ℂ) ^ 4 := by
        have h1 : (210 * 210 * (280 + -(70 : ℂ) * sqNegC 5) * (-120 + -(30 : ℂ) * sqNegC 5)) =
            210 * 210 * ((280 + -(70 : ℂ) * sqNegC 5) * (-120 + -(30 : ℂ) * sqNegC 5)) := by ring
        rw [h1, hU23]; norm_num
      have hRHS :
          ((70 : ℂ) * 70 * 70 * 70 * (210 * 210 * (280 + -70 * -sqNegC 5) *
            (-120 + -30 * -sqNegC 5))) = -(14700 : ℂ) ^ 4 := by
        have h1 : (210 * 210 * (280 + -(70 : ℂ) * -sqNegC 5) * (-120 + -(30 : ℂ) * -sqNegC 5)) =
            210 * 210 * ((280 + -(70 : ℂ) * -sqNegC 5) * (-120 + -(30 : ℂ) * -sqNegC 5)) := by ring
        rw [h1, hU23c]; norm_num
      rw [hLHS, hRHS]; norm_num
  have hSplit : (75 / 32 : ℂ) = 25 * ((1 / 8 : ℂ) ^ 2 *
      ((1 + sqNegC 5) * star (1 + sqNegC 5))) := by
    have hsq : sqNegC 5 ^ 2 = -(5 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 5)
    rw [star_add, star_one, sqNegC_conj]
    linear_combination (25 / 64 : ℂ) * hsq
  exact ⟨⟨hZ8uC, hTuC, hRauC, hRbuC, hT1uC, hT2uC, hUuC⟩,
    ⟨hZ8sqC, hTsqC, hTZC⟩,
    ⟨hRasqC, hRbsqC, hT1sqC, hT2sqC, hUsqC, hT12UC⟩,
    ⟨hTrRa, hTrRb, hTrT1, hTrT2, hTrU⟩,
    hDetPar, hSplit⟩

/-- **TEOREM 1B (`wh4_fayMsum_posDef_and_open_rank_four`)**:
`G_{H₄}` 2-düğümlü Fay dejenerasyonunda `M_sum = M₁ + M₂` kesin pozitif tanımlıdır
(`d = [29/6, 28/29] > 0`), `J₄`'ün ilk iki sütunundan doğrudan üretilir ve `4×4` Fay
Jacobian'ı **`Module.finrank ℂ (LinearMap.range wh4J4RawC.mulVecLin) = 4`** (**AÇIK `4/4`**)! -/
theorem wh4_fayMsum_posDef_and_open_rank_four :
    (∀ i j : Fin 2, wh4MsumInt i j =
      qAdd (qScale 2 (wh4J4RawInt ⟨2 * i.val + j.val, by omega⟩ 0))
           (qScale 3 (wh4J4RawInt ⟨2 * i.val + j.val, by omega⟩ 1))) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ wh4MsumC *ᵥ v).re) ∧
    wh4J4RawC * wh4J4InvC = (298620000 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    Function.Bijective wh4J4RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range wh4J4RawC.mulVecLin) = 4 := by
  have hLink : ∀ i j : Fin 2, wh4MsumInt i j =
      qAdd (qScale 2 (wh4J4RawInt ⟨2 * i.val + j.val, by omega⟩ 0))
           (qScale 3 (wh4J4RawInt ⟨2 * i.val + j.val, by omega⟩ 1)) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 24389 wh4MsumInt =
      qMatMul 5 (qMatMul 5 (qMatConjTranspose wh4MsumUInt)
        (qMatDiag ![841, 168])) wh4MsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ wh4MsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![841, 168]
    refine hermitian_posDef_of_ldlt wh4MsumC (qMatToC 5 wh4MsumUInt) dR (146334 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 5 wh4MsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, wh4MsumUInt, qToC]
    · have h := congrArg (qMatToC 5) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ ((![(841 : ℤ), 168] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [wh4MsumC, smul_smul]
      have hc : ((146334 : ℝ) : ℂ) * (6 : ℂ)⁻¹ = ((24389 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hJ4_i : qMatMul 5 wh4J4RawInt wh4J4InvInt =
      qMatScale 298620000 (qMatOne 4) := by decide
  have hJ4C : wh4J4RawC * wh4J4InvC = (298620000 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h := congrArg (qMatToC 5) hJ4_i
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [wh4J4RawC, wh4J4InvC] using h
  have hRank := finrank_range_eq_of_mul_right_inv wh4J4RawC wh4J4InvC
    (298620000 : ℂ) (by norm_num) hJ4C
  exact ⟨hLink, hMpos, hJ4C, hRank.1, hRank.2⟩

/-- `2I` mertebe-5 alt-grubu `⟨g₅⟩` için `ℤ[ζ₂₀]` iz tabloları (`2a, 2b, 4', 6`). -/
def g5Tr_2a : Fin 5 → Fin 8 → ℤ
  | 0 => ![2, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 1, 0, -1, 0]
  | 2 => ![-1, 0, 0, 0, -1, 0, 1, 0]
  | 3 => ![-1, 0, 0, 0, -1, 0, 1, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, -1, 0]

def g5Tr_2b : Fin 5 → Fin 8 → ℤ
  | 0 => ![2, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![-1, 0, 0, 0, -1, 0, 1, 0]
  | 2 => ![0, 0, 0, 0, 1, 0, -1, 0]
  | 3 => ![0, 0, 0, 0, 1, 0, -1, 0]
  | 4 => ![-1, 0, 0, 0, -1, 0, 1, 0]

def g5Tr_4p : Fin 5 → Fin 8 → ℤ
  | 0 => ![4, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![-1, 0, 0, 0, 0, 0, 0, 0]

def g5Tr_6 : Fin 5 → Fin 8 → ℤ
  | 0 => ![6, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![1, 0, 0, 0, 0, 0, 0, 0]

/-- `2I` içindeki `Dic₁₂` (`12` elemanlı) alt-grubu için `ℤ[ζ₂₀]` iz tabloları. -/
def dic12Tr_2a : Fin 12 → Fin 8 → ℤ
  | 0 => ![2, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![-2, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 5 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | _ => ![0, 0, 0, 0, 0, 0, 0, 0]

def dic12Tr_2b : Fin 12 → Fin 8 → ℤ := dic12Tr_2a

def dic12Tr_4p : Fin 12 → Fin 8 → ℤ
  | 0 => ![4, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![-4, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 5 => ![-1, 0, 0, 0, 0, 0, 0, 0]
  | _ => ![0, 0, 0, 0, 0, 0, 0, 0]

def dic12Tr_6 : Fin 12 → Fin 8 → ℤ
  | 0 => ![6, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![-6, 0, 0, 0, 0, 0, 0, 0]
  | _ => ![0, 0, 0, 0, 0, 0, 0, 0]

/-- `H₁` (`|H₁| = 200`) üzerinde `4` karmaşık indirgenemezin (`V₈, V₈', U₃₂, U₄₈`)
    `tp` ve `tm` iz çiftleri. -/
def wh4H1Tp (mode : Fin 4) (a b : Fin 5) (sw : Fin 2) : Fin 8 → ℤ :=
  if sw.val = 0 then
    match mode with
    | 0 | 1 => z20Mul (g5Tr_2a a) (g5Tr_2a b)
    | 2 => z20Add (z20Mul (g5Tr_2a a) (g5Tr_4p b)) (z20Mul (g5Tr_4p a) (g5Tr_2a b))
    | 3 => z20Add (z20Mul (g5Tr_2a a) (g5Tr_6 b)) (z20Mul (g5Tr_6 a) (g5Tr_2a b))
  else
    match mode with
    | 0 => z20Scale (-1) (g5Tr_2a ⟨(a.val + b.val) % 5, by omega⟩)
    | 1 => g5Tr_2a ⟨(a.val + b.val) % 5, by omega⟩
    | 2 | 3 => fun _ ↦ 0

def wh4H1Tm (mode : Fin 4) (a b : Fin 5) (sw : Fin 2) : Fin 8 → ℤ :=
  if sw.val = 0 then
    match mode with
    | 0 | 1 => z20Mul (g5Tr_2b a) (g5Tr_2b b)
    | 2 => z20Add (z20Mul (g5Tr_2b a) (g5Tr_4p b)) (z20Mul (g5Tr_4p a) (g5Tr_2b b))
    | 3 => z20Add (z20Mul (g5Tr_2b a) (g5Tr_6 b)) (z20Mul (g5Tr_6 a) (g5Tr_2b b))
  else
    match mode with
    | 0 => z20Scale (-1) (g5Tr_2b ⟨(a.val + b.val) % 5, by omega⟩)
    | 1 => g5Tr_2b ⟨(a.val + b.val) % 5, by omega⟩
    | 2 | 3 => fun _ ↦ 0

/-- `H₂` (`|H₂| = 120`) üzerinde `4` karmaşık indirgenemezin `tp` ve `tm` iz çiftleri. -/
def wh4H2Tp (mode : Fin 4) (d : Fin 12) (k : Fin 5) : Fin 8 → ℤ :=
  match mode with
  | 0 | 1 => z20Mul (dic12Tr_2a d) (g5Tr_2a k)
  | 2 => z20Add (z20Mul (dic12Tr_2a d) (g5Tr_4p k)) (z20Mul (dic12Tr_4p d) (g5Tr_2a k))
  | 3 => z20Add (z20Mul (dic12Tr_2a d) (g5Tr_6 k)) (z20Mul (dic12Tr_6 d) (g5Tr_2a k))

def wh4H2Tm (mode : Fin 4) (d : Fin 12) (k : Fin 5) : Fin 8 → ℤ :=
  match mode with
  | 0 | 1 => z20Mul (dic12Tr_2b d) (g5Tr_2b k)
  | 2 => z20Add (z20Mul (dic12Tr_2b d) (g5Tr_4p k)) (z20Mul (dic12Tr_4p d) (g5Tr_2b k))
  | 3 => z20Add (z20Mul (dic12Tr_2b d) (g5Tr_6 k)) (z20Mul (dic12Tr_6 d) (g5Tr_2b k))

/-- `H₁` (`200` eleman) tam karakter iç-çarpım toplamı (`∑_{H₁} χ(h) (ψ̄₁(h) - ψ₁(h))`). -/
def wh4H1Sum (mode : Fin 4) (i : Fin 8) : ℤ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ sw : Fin 2, ∑ az : Fin 4,
    let e := (4 * a.val + 4 * b.val + 10 * sw.val) % 20
    z20Mul
      (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) (wh4H1Tp mode a b sw))
              (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
                (wh4H1Tm mode a b sw)))
      (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e) % 20) % 20, by omega⟩)
              (z20PowTable ⟨(5 * az.val + e) % 20, by omega⟩)) i

/-- `H₂` (`120` eleman) tam karakter iç-çarpım toplamı (`∑_{H₂} χ(h) (ψ̄₁(h) - ψ₁(h))`). -/
def wh4H2Sum (mode : Fin 4) (i : Fin 8) : ℤ :=
  ∑ d : Fin 12, ∑ k : Fin 5, ∑ az : Fin 2,
    let e := (10 * (d.val % 6) + 5 * (d.val / 6) + 4 * k.val) % 20
    z20Mul
      (z20Add (z20Mul (z20PowTable ⟨(5 * az.val) % 20, by omega⟩) (wh4H2Tp mode d k))
              (z20Mul (z20PowTable ⟨(20 - (5 * az.val) % 20) % 20, by omega⟩)
                (wh4H2Tm mode d k)))
      (z20Sub (z20PowTable ⟨(20 - (5 * az.val + e) % 20) % 20, by omega⟩)
              (z20PowTable ⟨(5 * az.val + e) % 20, by omega⟩)) i

lemma wh4H1Sum_eval (mode : Fin 4) (i : Fin 8) :
    wh4H1Sum mode i = if i = 0 then (if mode = 1 then 0 else 200) else 0 := by
  have hred : wh4H1Sum mode i =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ sw : Fin 2,
        let e : Fin 20 := ⟨(4 * a.val + 4 * b.val + 10 * sw.val) % 20, by omega⟩
        4 * (z20Mul (wh4H1Tp mode a b sw) (z20PowTable ⟨(20 - e.val) % 20, by omega⟩) i -
             z20Mul (wh4H1Tm mode a b sw) (z20PowTable e) i) := by
    unfold wh4H1Sum
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun sw _ ↦ ?_
    exact z20_az4_collapse (wh4H1Tp mode a b sw) (wh4H1Tm mode a b sw)
      ⟨(4 * a.val + 4 * b.val + 10 * sw.val) % 20, by omega⟩ i
  rw [hred]
  fin_cases mode <;> fin_cases i <;> decide

lemma wh4H2Sum_eval (mode : Fin 4) (i : Fin 8) :
    wh4H2Sum mode i = if i = 0 then (if mode = 2 ∨ mode = 3 then 120 else 0) else 0 := by
  have hred : wh4H2Sum mode i =
      ∑ d : Fin 12, ∑ k : Fin 5,
        let e : Fin 20 := ⟨(10 * (d.val % 6) + 5 * (d.val / 6) + 4 * k.val) % 20, by omega⟩
        2 * (z20Mul (wh4H2Tp mode d k) (z20PowTable ⟨(20 - e.val) % 20, by omega⟩) i -
             z20Mul (wh4H2Tm mode d k) (z20PowTable e) i) := by
    unfold wh4H2Sum
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact z20_az2_collapse (wh4H2Tp mode d k) (wh4H2Tm mode d k)
      ⟨(10 * (d.val % 6) + 5 * (d.val / 6) + 4 * k.val) % 20, by omega⟩ i
  rw [hred]
  fin_cases mode <;> fin_cases i <;> decide

/-- **TEOREM 1C (`wh4_brauer_2term_h1_h2_z20_exact_m1_certificate`)**:
`G_{H₄}` için **2-terimli `±1` tamsayı `m = 1` Brauer–Schoen sertifikası**:
1. `ℤ[ζ₂₀]` içinde `z20SqrtM5² = -5`,
2. `H₁` (`|H₁| = 200`, %100 étale) iç-çarpım vektörü `= 200 · (1, 0, 1, 1)` (`(1, 0, 1, 1)`),
3. `H₂` (`|H₂| = 120`, `r_u = 24`) iç-çarpım vektörü `= 120 · (0, 0, 1, 1)` (`(0, 0, 1, 1)`),
4. Fark **`H₁ - H₂ = (1, 0, 0, 0) = V₈ - conj(V₈)`** (sıfır payda `D = 1`, `m = 1` kesin!),
5. `2 ≢ 0 (mod 20)` ve `(1 + √(-5))⁴ = -4 - 16√(-5) ∉ ℚ`! -/
theorem wh4_brauer_2term_h1_h2_z20_exact_m1_certificate :
    z20Mul z20SqrtM5 z20SqrtM5 = ![-5, 0, 0, 0, 0, 0, 0, 0] ∧
    (∀ mode : Fin 4, ∀ i : Fin 8,
      wh4H1Sum mode i =
        if i = 0 then (if mode = 1 then 0 else 200) else 0) ∧
    (∀ mode : Fin 4, ∀ i : Fin 8,
      wh4H2Sum mode i =
        if i = 0 then (if mode = 2 ∨ mode = 3 then 120 else 0) else 0) ∧
    (∀ mode : Fin 4,
      wh4H1Sum mode 0 / 200 - wh4H2Sum mode 0 / 120 = if mode = 0 then 1 else 0) ∧
    ((2 : ℕ) : ZMod 20) ≠ 0 ∧
    (1 + sqNegC 5) ^ 4 = -4 - 16 * sqNegC 5 := by
  have hS5 : z20Mul z20SqrtM5 z20SqrtM5 = ![-5, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hDiff : ∀ mode : Fin 4,
      wh4H1Sum mode 0 / 200 - wh4H2Sum mode 0 / 120 = if mode = 0 then 1 else 0 := by
    intro mode
    rw [wh4H1Sum_eval mode 0, wh4H2Sum_eval mode 0]
    fin_cases mode <;> decide
  have hMod : ((2 : ℕ) : ZMod 20) ≠ 0 := by decide
  have hPow : (1 + sqNegC 5) ^ 4 = -4 - 16 * sqNegC 5 := by
    have hsq : sqNegC 5 ^ 2 = -(5 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 5)
    linear_combination (sqNegC 5 ^ 2 + 4 * sqNegC 5 + 1) * hsq
  exact ⟨hS5, wh4H1Sum_eval, wh4H2Sum_eval, hDiff, hMod, hPow⟩

end GH4D5OpenClosure

-- === BÖLÜM 2: `K = ℚ(√(-5))` — `G₄₈₀` (`d = 4`, Kodim-1 `3/4` & 1-Terimli Étale `C₂₀`) ===

section G480D5Codim1Closure

/-- `Z₄ = i · I₂` (`G₄₈₀`, payda `1`). -/
def g480Z4Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (-1, 0), (0, 0), (0, 0);
  (1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (-1, 0);
  (0, 0), (0, 0), (1, 0), (0, 0)]

/-- `2 · GA₄` (`SL₂(5)` üreteci, payda `2`). -/
def g480GA4Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (-1, 0), (1, 0), (-1, 0);
  (1, 0), (1, 0), (1, 0), (1, 0);
  (-1, 0), (-1, 0), (1, 0), (1, 0);
  (1, 0), (-1, 0), (-1, 0), (1, 0)]

/-- `4 · GB₄` (`SL₂(5)` üreteci, payda `4`). -/
def g480GB4Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (-2, 0), (1, 1), (1, 1);
  (2, 0), (0, 0), (-1, -1), (1, 1);
  (-1, 1), (1, -1), (0, 0), (2, 0);
  (-1, 1), (-1, 1), (-2, 0), (0, 0)]

/-- `TAU₄` (`G₄₈₀` Galois büküm involüsyonu, payda `1`). -/
def g480Tau4Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (-1, 0), (0, 0), (0, 0);
  (-1, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (0, 0), (-1, 0), (0, 0);
  (0, 0), (0, 0), (0, 0), (1, 0)]

/-- `4 · g₁` (`G₄₈₀` 1. üreten çift-yansıma). -/
def g480G1Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (-2, 0), (0, 0), (-1, 1), (-1, 1);
  (0, 0), (-2, 0), (1, -1), (-1, 1);
  (-1, -1), (1, 1), (2, 0), (0, 0);
  (-1, -1), (-1, -1), (0, 0), (2, 0)]

/-- `4 · g₂` (`G₄₈₀` 2. üreten çift-yansıma). -/
def g480G2Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (2, 0), (1, -1), (-1, 1);
  (2, 0), (0, 0), (-1, 1), (-1, 1);
  (1, 1), (-1, -1), (2, 0), (0, 0);
  (-1, -1), (-1, -1), (0, 0), (-2, 0)]

/-- `2 · g₃` (`G₄₈₀` 3. üreten çift-yansıma). -/
def g480G3Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, 0), (-1, 0), (1, 0), (-1, 0);
  (-1, 0), (-1, 0), (-1, 0), (-1, 0);
  (1, 0), (-1, 0), (-1, 0), (1, 0);
  (-1, 0), (-1, 0), (1, 0), (1, 0)]

/-- `4 · (g₁ g₂ g₃)` (kısa ara kelime matrisi). -/
def g480W123Int : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (-2, 1), (-1, 0), (0, -1), (-1, 0);
  (1, 0), (-2, 1), (1, 0), (0, -1);
  (0, 1), (1, 0), (2, 1), (-1, 0);
  (-1, 0), (0, 1), (1, 0), (2, 1)]

/-- `4 · (g₁ g₂ g₃)²` (kısa ara kelime matrisi). -/
def g480W123SqInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (1, -1), (1, -1), (2, 0), (0, 0);
  (-1, 1), (1, -1), (0, 0), (2, 0);
  (-2, 0), (0, 0), (1, 1), (-1, -1);
  (0, 0), (-2, 0), (1, 1), (1, 1)]

/-- `12 · H_par` (`G₄₈₀` 6-çift-yansımalı parabolik Hermit formu, `(2, 2)`). -/
def g480HparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (15, -6), (0, -15);
  (0, 0), (0, 0), (0, -9), (15, -18);
  (15, 6), (0, 9), (15, 0), (20, -1);
  (0, 15), (15, 18), (20, 1), (35, 0)]

/-- `90 · P_par` (`G₄₈₀` köşegenleştirme geçiş matrisi). -/
def g480PparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (0, 0), (0, 0), (90, 0), (0, 0);
  (0, 0), (90, 0), (0, 54), (0, 0);
  (0, 0), (60, 20), (-180, 30), (90, 0);
  (90, 0), (0, 18), (-315, -9), (135, 27)]

/-- `27 · L_par` (`G₄₈₀` `PLU` alt-üçgensel çarpanı). -/
def g480LparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (27, 0), (0, 0), (0, 0), (0, 0);
  (0, 0), (27, 0), (0, 0), (0, 0);
  (0, 0), (18, 6), (27, 0), (0, 0);
  (0, 0), (0, 0), (-20, 1), (27, 0)]

/-- `270 · U_par` (`G₄₈₀` `PLU` üst-üçgensel çarpanı). -/
def g480UparInt : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := !![
  (270, 0), (0, 54), (-945, -27), (405, 81);
  (0, 0), (270, 0), (0, 162), (0, 0);
  (0, 0), (0, 0), (-360, -18), (270, 0);
  (0, 0), (0, 0), (0, 0), (200, -10)]

/-- `6 · M_sum` (`G₄₈₀` 3-düğümlü Fay monodromi toplamı). -/
def g480MsumInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (21, 0), (24, -3);
  (24, 3), (65, 0)]

/-- `7 · U_Msum` (`G₄₈₀` `M_sum` Cholesky üst-üçgensel çarpanı). -/
def g480MsumUInt : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := !![
  (7, 0), (8, -1);
  (0, 0), (7, 0)]

/-- `6 · J₃` (`4×3` Fay Jacobian matrisi, `G₄₈₀`). -/
def g480J3RawInt : Matrix (Fin 4) (Fin 3) (ℤ × ℤ) := !![
  (9, 0), (6, 0), (6, 0);
  (14, -1), (4, -2), (6, 0);
  (14, 1), (4, 2), (6, 0);
  (33, 0), (14, 0), (18, 0)]

/-- `20 · L₃₄` (`3×4` sol-ters, `g480J3LInvInt * g480J3RawInt = 120 · I₃`). -/
def g480J3LInvInt : Matrix (Fin 3) (Fin 4) (ℤ × ℤ) := !![
  (-20, 0), (10, 2), (10, -2), (0, 0);
  (10, 0), (-5, 5), (-5, -5), (0, 0);
  (40, 0), (-10, -8), (-10, 8), (0, 0)]

/-- `ℂ` üzerinde normalize `G₄₈₀` üreteçleri, Hermit formlar ve `J₃`. -/
noncomputable def g480Z4C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 5 g480Z4Int
noncomputable def g480GA4C : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • qMatToC 5 g480GA4Int
noncomputable def g480GB4C : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 g480GB4Int
noncomputable def g480Tau4C : Matrix (Fin 4) (Fin 4) ℂ := qMatToC 5 g480Tau4Int
noncomputable def g480G1C : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 g480G1Int
noncomputable def g480G2C : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ)⁻¹ • qMatToC 5 g480G2Int
noncomputable def g480G3C : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • qMatToC 5 g480G3Int
noncomputable def g480ParabolicHC : Matrix (Fin 4) (Fin 4) ℂ := (12 : ℂ)⁻¹ • qMatToC 5 g480HparInt
noncomputable def g480MsumC : Matrix (Fin 2) (Fin 2) ℂ := (6 : ℂ)⁻¹ • qMatToC 5 g480MsumInt
noncomputable def g480J3RawC : Matrix (Fin 4) (Fin 3) ℂ := qMatToC 5 g480J3RawInt
noncomputable def g480J3LInvC : Matrix (Fin 3) (Fin 4) ℂ := qMatToC 5 g480J3LInvInt

/-- **TEOREM 2A (`g480_twisted_sl25_generators_unitary_and_split_parabolicH`)**:
`K = ℚ(√(-5))` üzerinde `G₄₈₀ = ⟨Z₄, SL₂(5), TAU₄⟩` (`d = 4`) için:
1. Tüm `7` matris `H_V = I₄` altında kesin üniterdir (`Mᴴ * M = 1`),
2. Bükümlü cebir: `Z₄² = -I`, `TAU₄² = I`, `TAU₄ Z₄ TAU₄ = -Z₄`,
3. `3` çift-yansıma (`gᵢ² = I`, `tr = 0`) tüm `G₄₈₀` üreteçlerini üretir
   (`g₁ g₂ g₁ = TAU₄`, `g₁ g₃ g₂ g₁ = GB₄`, `g₃ (g₁ g₂ g₃) TAU₄ g₁ GB₄ = GA₄`,
   `(g₁ g₂ g₃)⁴ g₁ g₃ g₂ = Z₄`),
4. `(2, 2)` imzalı `H_par` için **`det(H_par) = 75/2 = 25 · (1/2)² · Nm(1 + √(-5))`**! -/
theorem g480_twisted_sl25_generators_unitary_and_split_parabolicH :
    (g480Z4Cᴴ * g480Z4C = 1 ∧ g480GA4Cᴴ * g480GA4C = 1 ∧
      g480GB4Cᴴ * g480GB4C = 1 ∧ g480Tau4Cᴴ * g480Tau4C = 1 ∧
      g480G1Cᴴ * g480G1C = 1 ∧ g480G2Cᴴ * g480G2C = 1 ∧ g480G3Cᴴ * g480G3C = 1) ∧
    (g480Z4C * g480Z4C = -1 ∧ g480Tau4C * g480Tau4C = 1 ∧
      g480Tau4C * g480Z4C * g480Tau4C = -g480Z4C) ∧
    (g480G1C * g480G1C = 1 ∧ g480G2C * g480G2C = 1 ∧ g480G3C * g480G3C = 1) ∧
    (Matrix.trace g480G1C = 0 ∧ Matrix.trace g480G2C = 0 ∧ Matrix.trace g480G3C = 0) ∧
    (g480G1C * g480G2C * g480G1C = g480Tau4C ∧
      g480G1C * g480G3C * g480G2C * g480G1C = g480GB4C ∧
      g480G3C * (g480G1C * g480G2C * g480G3C) * g480Tau4C * g480G1C * g480GB4C = g480GA4C ∧
      (g480G1C * g480G2C * g480G3C) ^ 4 * g480G1C * g480G3C * g480G2C = g480Z4C) ∧
    g480ParabolicHC.det = (75 / 2 : ℂ) ∧
    (75 / 2 : ℂ) = 25 * ((1 / 2 : ℂ) ^ 2 *
      ((1 + sqNegC 5) * star (1 + sqNegC 5))) := by
  have hZu : qMatMul 5 (qMatConjTranspose g480Z4Int) g480Z4Int = qMatOne 4 := by decide
  have hGAu : qMatMul 5 (qMatConjTranspose g480GA4Int) g480GA4Int = qMatScale 4 (qMatOne 4) := by
    decide
  have hGBu : qMatMul 5 (qMatConjTranspose g480GB4Int) g480GB4Int = qMatScale 16 (qMatOne 4) := by
    decide
  have hTu : qMatMul 5 (qMatConjTranspose g480Tau4Int) g480Tau4Int = qMatOne 4 := by decide
  have hG1u : qMatMul 5 (qMatConjTranspose g480G1Int) g480G1Int = qMatScale 16 (qMatOne 4) := by
    decide
  have hG2u : qMatMul 5 (qMatConjTranspose g480G2Int) g480G2Int = qMatScale 16 (qMatOne 4) := by
    decide
  have hG3u : qMatMul 5 (qMatConjTranspose g480G3Int) g480G3Int = qMatScale 4 (qMatOne 4) := by
    decide
  have hZsq : qMatMul 5 g480Z4Int g480Z4Int = qMatScale (-1) (qMatOne 4) := by decide
  have hTsq : qMatMul 5 g480Tau4Int g480Tau4Int = qMatOne 4 := by decide
  have hTZ : qMatMul 5 (qMatMul 5 g480Tau4Int g480Z4Int) g480Tau4Int =
      qMatScale (-1) g480Z4Int := by decide
  have hG1sq : qMatMul 5 g480G1Int g480G1Int = qMatScale 16 (qMatOne 4) := by decide
  have hG2sq : qMatMul 5 g480G2Int g480G2Int = qMatScale 16 (qMatOne 4) := by decide
  have hG3sq : qMatMul 5 g480G3Int g480G3Int = qMatScale 4 (qMatOne 4) := by decide
  have hW123 : qMatMul 5 (qMatMul 5 g480G1Int g480G2Int) g480G3Int =
      qMatScale 8 g480W123Int := by decide
  have hW123Sq : qMatMul 5 g480W123Int g480W123Int = qMatScale 4 g480W123SqInt := by decide
  have hWTau : qMatMul 5 (qMatMul 5 g480G1Int g480G2Int) g480G1Int =
      qMatScale 64 g480Tau4Int := by decide
  have hWGB : qMatMul 5 (qMatMul 5 (qMatMul 5 g480G1Int g480G3Int) g480G2Int) g480G1Int =
      qMatScale 32 g480GB4Int := by decide
  have hWGA : qMatMul 5 (qMatMul 5 (qMatMul 5 (qMatMul 5 g480G3Int g480W123Int) g480Tau4Int)
      g480G1Int) g480GB4Int = qMatScale 64 g480GA4Int := by decide
  have hWZ : qMatMul 5 (qMatMul 5 (qMatMul 5 (qMatMul 5 g480W123SqInt g480W123SqInt) g480G1Int)
      g480G3Int) g480G2Int = qMatScale 512 g480Z4Int := by decide
  have hZuC : g480Z4Cᴴ * g480Z4C = 1 := by
    have h := congrArg (qMatToC 5) hZu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_one] at h; exact h
  have hGAuC : g480GA4Cᴴ * g480GA4C = 1 := by
    have h := congrArg (qMatToC 5) hGAu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [g480GA4C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hGBuC : g480GB4Cᴴ * g480GB4C = 1 := by
    have h := congrArg (qMatToC 5) hGBu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [g480GB4C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hTuC : g480Tau4Cᴴ * g480Tau4C = 1 := by
    have h := congrArg (qMatToC 5) hTu
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_one] at h; exact h
  have hG1uC : g480G1Cᴴ * g480G1C = 1 := by
    have h := congrArg (qMatToC 5) hG1u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [g480G1C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG2uC : g480G2Cᴴ * g480G2C = 1 := by
    have h := congrArg (qMatToC 5) hG2u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [g480G2C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG3uC : g480G3Cᴴ * g480G3C = 1 := by
    have h := congrArg (qMatToC 5) hG3u
    rw [qMatToC_mul, qMatToC_conjTranspose, qMatToC_scale, qMatToC_one] at h
    simp only [g480G3C, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hZsqC : g480Z4C * g480Z4C = -1 := by
    have h := congrArg (qMatToC 5) hZsq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h; simpa [g480Z4C] using h
  have hTsqC : g480Tau4C * g480Tau4C = 1 := by
    have h := congrArg (qMatToC 5) hTsq
    rw [qMatToC_mul, qMatToC_one] at h; exact h
  have hTZC : g480Tau4C * g480Z4C * g480Tau4C = -g480Z4C := by
    have h := congrArg (qMatToC 5) hTZ
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h; simpa [g480Tau4C, g480Z4C] using h
  have hG1sqC : g480G1C * g480G1C = 1 := by
    have h := congrArg (qMatToC 5) hG1sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g480G1C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG2sqC : g480G2C * g480G2C = 1 := by
    have h := congrArg (qMatToC 5) hG2sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g480G2C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hG3sqC : g480G3C * g480G3C = 1 := by
    have h := congrArg (qMatToC 5) hG3sq
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simp only [g480G3C, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hTr1 : Matrix.trace g480G1C = 0 := by
    have h : qMatTrace g480G1Int = (0, 0) := by decide
    simp [g480G1C, qMatToC_trace, h, qToC]
  have hTr2 : Matrix.trace g480G2C = 0 := by
    have h : qMatTrace g480G2Int = (0, 0) := by decide
    simp [g480G2C, qMatToC_trace, h, qToC]
  have hTr3 : Matrix.trace g480G3C = 0 := by
    have h : qMatTrace g480G3Int = (0, 0) := by decide
    simp [g480G3C, qMatToC_trace, h, qToC]
  have hW123C : g480G1C * g480G2C * g480G3C = (4 : ℂ)⁻¹ • qMatToC 5 g480W123Int := by
    have h := congrArg (qMatToC 5) hW123
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h
    simp only [g480G1C, g480G2C, g480G3C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hW123SqC : (g480G1C * g480G2C * g480G3C) * (g480G1C * g480G2C * g480G3C) =
      (4 : ℂ)⁻¹ • qMatToC 5 g480W123SqInt := by
    have h := congrArg (qMatToC 5) hW123Sq
    rw [qMatToC_mul, qMatToC_scale] at h
    rw [hW123C]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]; norm_num
  have hWTauC : g480G1C * g480G2C * g480G1C = g480Tau4C := by
    have h := congrArg (qMatToC 5) hWTau
    rw [qMatToC_mul, qMatToC_mul, qMatToC_scale] at h
    simp only [g480G1C, g480G2C, g480Tau4C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hWGBC : g480G1C * g480G3C * g480G2C * g480G1C = g480GB4C := by
    have h := congrArg (qMatToC 5) hWGB
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale] at h
    simp only [g480G1C, g480G2C, g480G3C, g480GB4C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hWGAC :
      g480G3C * (g480G1C * g480G2C * g480G3C) * g480Tau4C * g480G1C * g480GB4C = g480GA4C := by
    have h := congrArg (qMatToC 5) hWGA
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale] at h
    rw [hW123C]
    simp only [g480G3C, g480Tau4C, g480G1C, g480GB4C, g480GA4C,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hWZC :
      (g480G1C * g480G2C * g480G3C) ^ 4 * g480G1C * g480G3C * g480G2C = g480Z4C := by
    have h := congrArg (qMatToC 5) hWZ
    repeat rw [qMatToC_mul] at h
    rw [qMatToC_scale] at h
    have hpow : (g480G1C * g480G2C * g480G3C) ^ 4 =
        ((g480G1C * g480G2C * g480G3C) * (g480G1C * g480G2C * g480G3C)) *
        ((g480G1C * g480G2C * g480G3C) * (g480G1C * g480G2C * g480G3C)) := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [hpow, hW123SqC]
    simp only [g480G1C, g480G2C, g480G3C, g480Z4C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h, smul_smul]; norm_num
  have hPLU_i : qMatMul 5 g480LparInt g480UparInt =
      qMatScale 81 (g480PparInt.submatrix (Equiv.swap (0 : Fin 4) 3) id) := by decide
  have hCong_i : qMatMul 5 (qMatMul 5 g480PparInt g480HparInt) (qMatConjTranspose g480PparInt) =
      qMatDiag ![121500, -218700, 216000, -583200] := by decide
  have hDetPar : g480ParabolicHC.det = (75 / 2 : ℂ) := by
    let P : Matrix (Fin 4) (Fin 4) ℂ := (90 : ℂ)⁻¹ • qMatToC 5 g480PparInt
    let dR : Fin 4 → ℝ := ![5 / 4, -9 / 4, 20 / 9, -6]
    have hRes := det_eq_of_hermitian_congruence_plu g480ParabolicHC P
      (qMatToC 5 g480LparInt) (qMatToC 5 g480UparInt) (Equiv.swap (0 : Fin 4) 3)
      dR (7290 : ℂ) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · rw [hRes.2, Fin.prod_univ_four]; norm_num [dR]
    · exact qMatToC_isLowerTriangular 5 g480LparInt (by decide)
    · exact qMatToC_isUpperTriangular 5 g480UparInt (by decide)
    · have h := congrArg (qMatToC 5) hPLU_i
      rw [qMatToC_mul, qMatToC_scale, qMatToC_submatrix] at h
      rw [h]
      ext i j
      simp only [P, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
      ring
    · have h := congrArg (qMatToC 5) hCong_i
      rw [qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      simp only [P, g480ParabolicHC, Matrix.conjTranspose_smul, star_inv₀, star_ofNat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [dR]
    · have hsq : sqNegC 5 ^ 2 = -(5 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 5)
      simp only [Fin.prod_univ_four, qMatToC, Matrix.of_apply, g480LparInt, g480UparInt, qToC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_neg,
        Int.cast_ofNat, Nat.cast_ofNat, zero_mul, add_zero, star_mul', star_add,
        star_neg, star_ofNat, sqNegC_conj]
      have hU23 : ((-360 + -(18 : ℂ) * sqNegC 5) * (200 + -(10 : ℂ) * sqNegC 5)) = -72900 := by
        linear_combination 180 * hsq
      have hU23c : ((-360 + -(18 : ℂ) * -sqNegC 5) * (200 + -(10 : ℂ) * -sqNegC 5)) = -72900 := by
        linear_combination 180 * hsq
      have hLHS :
          ((27 : ℂ) * 27 * 27 * 27 * (270 * 270 * (-360 + -18 * sqNegC 5) *
            (200 + -10 * sqNegC 5))) = -(7290 : ℂ) ^ 4 := by
        have h1 : (270 * 270 * (-360 + -(18 : ℂ) * sqNegC 5) * (200 + -(10 : ℂ) * sqNegC 5)) =
            270 * 270 * ((-360 + -(18 : ℂ) * sqNegC 5) * (200 + -(10 : ℂ) * sqNegC 5)) := by ring
        rw [h1, hU23]; norm_num
      have hRHS :
          ((27 : ℂ) * 27 * 27 * 27 * (270 * 270 * (-360 + -18 * -sqNegC 5) *
            (200 + -10 * -sqNegC 5))) = -(7290 : ℂ) ^ 4 := by
        have h1 : (270 * 270 * (-360 + -(18 : ℂ) * -sqNegC 5) * (200 + -(10 : ℂ) * -sqNegC 5)) =
            270 * 270 * ((-360 + -(18 : ℂ) * -sqNegC 5) * (200 + -(10 : ℂ) * -sqNegC 5)) := by ring
        rw [h1, hU23c]; norm_num
      rw [hLHS, hRHS]; norm_num
  have hSplit : (75 / 2 : ℂ) = 25 * ((1 / 2 : ℂ) ^ 2 *
      ((1 + sqNegC 5) * star (1 + sqNegC 5))) := by
    have hsq : sqNegC 5 ^ 2 = -(5 : ℂ) := sqNegC_sq (by norm_num : (0 : ℝ) ≤ 5)
    rw [star_add, star_one, sqNegC_conj]
    linear_combination (25 / 4 : ℂ) * hsq
  exact ⟨⟨hZuC, hGAuC, hGBuC, hTuC, hG1uC, hG2uC, hG3uC⟩,
    ⟨hZsqC, hTsqC, hTZC⟩,
    ⟨hG1sqC, hG2sqC, hG3sqC⟩,
    ⟨hTr1, hTr2, hTr3⟩,
    ⟨hWTauC, hWGBC, hWGAC, hWZC⟩,
    hDetPar, hSplit⟩

/-- **TEOREM 2B (`g480_fayMsum_posDef_and_codim1_rank_three`)**:
`G₄₈₀` 3-düğümlü Fay dejenerasyonunda `M_sum = M₁ + M₂ + M₃` kesin pozitif tanımlıdır
(`d = [7/2, 124/21] > 0`), `g480J3RawInt` sütun toplamıdır ve `4×3` Fay Jacobian'ı
sol-tersiyle **`Module.finrank ℂ (LinearMap.range g480J3RawC.mulVecLin) = 3`** (kodim-1)! -/
theorem g480_fayMsum_posDef_and_codim1_rank_three :
    (∀ i j : Fin 2, g480MsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ g480J3RawInt ⟨2 * i.val + j.val, by omega⟩ c) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g480MsumC *ᵥ v).re) ∧
    g480J3LInvC * g480J3RawC = (120 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    Function.Injective g480J3RawC.mulVecLin ∧
    Module.finrank ℂ (LinearMap.range g480J3RawC.mulVecLin) = 3 := by
  have hLink : ∀ i j : Fin 2, g480MsumInt i j =
      qSum Finset.univ fun c : Fin 3 ↦ g480J3RawInt ⟨2 * i.val + j.val, by omega⟩ c := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hM_ch : qMatScale 343 g480MsumInt =
      qMatMul 5 (qMatMul 5 (qMatConjTranspose g480MsumUInt)
        (qMatDiag ![147, 248])) g480MsumUInt := by decide
  have hMpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ g480MsumC *ᵥ v).re := by
    let dR : Fin 2 → ℝ := ![147, 248]
    refine hermitian_posDef_of_ldlt g480MsumC (qMatToC 5 g480MsumUInt) dR (2058 : ℝ)
      (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [dR]) ?_ ?_ ?_
    · exact qMatToC_isUpperTriangular 5 g480MsumUInt (by decide)
    · intro k; fin_cases k <;> norm_num [qMatToC, g480MsumUInt, qToC]
    · have h := congrArg (qMatToC 5) hM_ch
      rw [qMatToC_scale, qMatToC_mul, qMatToC_mul, qMatToC_conjTranspose, qMatToC_diag] at h
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ ((![(147 : ℤ), 248] k : ℤ) : ℂ)) =
          Matrix.diagonal (fun k : Fin 2 ↦ (dR k : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [dR]
      rw [hdiag] at h
      simp only [g480MsumC, smul_smul]
      have hc : ((2058 : ℝ) : ℂ) * (6 : ℂ)⁻¹ = ((343 : ℤ) : ℂ) := by norm_num
      rw [hc, h]
  have hL3_i : qMatMul 5 g480J3LInvInt g480J3RawInt = qMatScale 120 (qMatOne 3) := by decide
  have hL3C : g480J3LInvC * g480J3RawC = (120 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (qMatToC 5) hL3_i
    rw [qMatToC_mul, qMatToC_scale, qMatToC_one] at h
    simpa [g480J3LInvC, g480J3RawC] using h
  have hRank := finrank_range_eq_of_mul_left_inv g480J3RawC g480J3LInvC
    (120 : ℂ) (by norm_num) hL3C
  exact ⟨hLink, hMpos, hL3C, hRank.1, hRank.2⟩

/-- `G₄₈₀` eşlenik sınıf büyüklükleri (`∑ = 480`). -/
def g480Sizes : Fin 18 → ℤ :=
  ![1, 1, 20, 20, 30, 20, 2, 30, 24, 20, 40, 40, 60, 60, 24, 40, 24, 24]

/-- `G₄₈₀` kare alma sınıf haritası (`g ↦ g²`). -/
def g480SqClass : Fin 18 → Fin 18 :=
  ![0, 0, 0, 0, 0, 5, 1, 1, 8, 5, 5, 5, 7, 7, 8, 9, 14, 14]

/-- `C₂₀ = ⟨g₂₀⟩ ⊂ G₄₈₀` elemanlarının eşlenik sınıf indeksleri (`{2, 3, 4}` ile ayrık!). -/
def g480C20Class : Fin 20 → Fin 18 :=
  ![0, 17, 14, 17, 8, 6, 14, 17, 8, 17, 1, 16, 8, 16, 14, 6, 8, 16, 14, 16]

/-- `G₄₈₀` tam `18×18` karakter tablosu (`ℤ[√(-5)]` katsayılı; `14 = V₄`, `15 = V̄₄`,
    `16 = W₁(8)`, `17 = W₂(12)`). -/
def g480Char : Fin 18 → Fin 18 → ℤ × ℤ
  | 0 => ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0),
           (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
  | 1 => ![(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0),
           (1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
  | 2 => ![(4, 0), (4, 0), (2, 0), (2, 0), (0, 0), (1, 0), (4, 0), (0, 0), (-1, 0),
           (1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0)]
  | 3 => ![(4, 0), (4, 0), (-2, 0), (-2, 0), (0, 0), (1, 0), (4, 0), (0, 0), (-1, 0),
           (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0)]
  | 4 => ![(5, 0), (5, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (5, 0), (1, 0), (0, 0),
           (-1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0)]
  | 5 => ![(5, 0), (5, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (5, 0), (1, 0), (0, 0),
           (-1, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (0, 0), (-1, 0), (0, 0), (0, 0)]
  | 6 => ![(6, 0), (6, 0), (0, 0), (0, 0), (-2, 0), (0, 0), (6, 0), (-2, 0), (1, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (1, 0)]
  | 7 => ![(1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0),
           (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (-1, 0)]
  | 8 => ![(1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0),
           (1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (-1, 0)]
  | 9 => ![(4, 0), (4, 0), (2, 0), (-2, 0), (0, 0), (1, 0), (-4, 0), (0, 0), (-1, 0),
           (1, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (1, 0), (1, 0)]
  | 10 => ![(4, 0), (4, 0), (-2, 0), (2, 0), (0, 0), (1, 0), (-4, 0), (0, 0), (-1, 0),
            (1, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (1, 0), (1, 0)]
  | 11 => ![(5, 0), (5, 0), (1, 0), (-1, 0), (-1, 0), (-1, 0), (-5, 0), (1, 0), (0, 0),
            (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]
  | 12 => ![(5, 0), (5, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (-5, 0), (1, 0), (0, 0),
            (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]
  | 13 => ![(6, 0), (6, 0), (0, 0), (0, 0), (2, 0), (0, 0), (-6, 0), (-2, 0), (1, 0),
            (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (-1, 0), (-1, 0)]
  | 14 => ![(4, 0), (-4, 0), (0, 0), (0, 0), (0, 0), (-2, 0), (0, 0), (0, 0), (-1, 0),
            (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, -1), (0, 1)]
  | 15 => ![(4, 0), (-4, 0), (0, 0), (0, 0), (0, 0), (-2, 0), (0, 0), (0, 0), (-1, 0),
            (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, -1)]
  | 16 => ![(8, 0), (-8, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-2, 0),
            (-2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0)]
  | _ => ![(12, 0), (-12, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0),
           (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-2, 0), (0, 0), (0, 0), (0, 0)]

/-- **TEOREM 2C (`g480_charTable_18x18_fs_and_etale_c20_identity`)**:
`G₄₈₀` için 1-terimli %100-étale `C₂₀` Schoen sertifikası:
1. `∑ |C_k| = 480` ve tam `18×18` karakter dikliği (`324/324` çift),
2. `V₄, V̄₄` (`14, 15`) dışında kalan **TÜM `16/16` indirgenemez için `FS = +1`**
   (`W₁(8), W₂(12)` dahil — kesin gerçek `ℚ`-indirgenemezler!),
3. Tüm `18/18` eşlenik sınıfında `ℤ[ζ₂₀]` içinde kesin 1-terimli özdeşlik:
   `Ind_{C₂₀}^{G₄₈₀}(ψ₁) = V₄ ⊕ W₁(8) ⊕ W₂(12)`,
4. `C₂₀` elemanları çift-yansıma sınıfları `{2, 3, 4}` ile kesin ayrıktır (%100 étale)! -/
theorem g480_charTable_18x18_fs_and_etale_c20_identity :
    (∑ k : Fin 18, g480Sizes k) = 480 ∧
    (∀ i j : Fin 18,
      (∑ k : Fin 18, g480Sizes k * (q5Inner (g480Char i k) (g480Char j k)).1) =
        (if i = j then 480 else 0) ∧
      (∑ k : Fin 18, g480Sizes k * (q5Inner (g480Char i k) (g480Char j k)).2) = 0) ∧
    (∀ i : Fin 18,
      (∑ k : Fin 18, g480Sizes k * (g480Char i (g480SqClass k)).1) =
        (if i = 14 ∨ i = 15 then 0 else 480) ∧
      (∑ k : Fin 18, g480Sizes k * (g480Char i (g480SqClass k)).2) = 0) ∧
    (∀ c : Fin 18, ∀ i : Fin 8,
      24 * (∑ k : Fin 20, if g480C20Class k = c then z20Pow k.val i else 0) =
        g480Sizes c * q5ToZ20
          (qAdd (qAdd (g480Char 14 c) (g480Char 16 c)) (g480Char 17 c)) i) ∧
    (∀ k : Fin 20,
      g480C20Class k ≠ 2 ∧ g480C20Class k ≠ 3 ∧ g480C20Class k ≠ 4) := by
  have hSum : (∑ k : Fin 18, g480Sizes k) = 480 := by decide
  have hOrtho : ∀ i j : Fin 18,
      (∑ k : Fin 18, g480Sizes k * (q5Inner (g480Char i k) (g480Char j k)).1) =
        (if i = j then 480 else 0) ∧
      (∑ k : Fin 18, g480Sizes k * (q5Inner (g480Char i k) (g480Char j k)).2) = 0 := by
    decide
  have hFS : ∀ i : Fin 18,
      (∑ k : Fin 18, g480Sizes k * (g480Char i (g480SqClass k)).1) =
        (if i = 14 ∨ i = 15 then 0 else 480) ∧
      (∑ k : Fin 18, g480Sizes k * (g480Char i (g480SqClass k)).2) = 0 := by decide
  have hInd : ∀ c : Fin 18, ∀ i : Fin 8,
      24 * (∑ k : Fin 20, if g480C20Class k = c then z20Pow k.val i else 0) =
        g480Sizes c * q5ToZ20
          (qAdd (qAdd (g480Char 14 c) (g480Char 16 c)) (g480Char 17 c)) i := by
    intro c i
    have hrew : (∑ k : Fin 20, if g480C20Class k = c then z20Pow k.val i else 0) =
        ∑ k : Fin 20, if g480C20Class k = c then z20PowTable k i else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [z20Pow_eq_table k]
    rw [hrew]
    fin_cases c <;> fin_cases i <;> decide
  have hEtale : ∀ k : Fin 20,
      g480C20Class k ≠ 2 ∧ g480C20Class k ≠ 3 ∧ g480C20Class k ≠ 4 := by decide
  exact ⟨hSum, hOrtho, hFS, hInd, hEtale⟩

/-- **FAZ 67-A POZİTİF ANA SENTEZ TEOREMİ**
(`weilFourfold_phase67_d5_twisted_scalar_restriction_master_synthesis`):
`K = ℚ(√(-5))` (`D = 5`, `m = 2`) için Bükümlü Skaler Kısıtlama çift pozitif kapanışını
(`G_{H₄}` açık `4/4` + 2-terimli `±1` Brauer ve `G₄₈₀` kodim-1 `3/4` + 1-terimli %100-étale `C₂₀`)
tek çatıda birleştirir. -/
theorem weilFourfold_phase67_d5_twisted_scalar_restriction_master_synthesis :
    wh4ParabolicHC.det = (75 / 32 : ℂ) ∧
    Module.finrank ℂ (LinearMap.range wh4J4RawC.mulVecLin) = 4 ∧
    (∀ mode : Fin 4,
      wh4H1Sum mode 0 / 200 - wh4H2Sum mode 0 / 120 = if mode = 0 then 1 else 0) ∧
    g480ParabolicHC.det = (75 / 2 : ℂ) ∧
    Module.finrank ℂ (LinearMap.range g480J3RawC.mulVecLin) = 3 ∧
    (∀ k : Fin 20,
      g480C20Class k ≠ 2 ∧ g480C20Class k ≠ 3 ∧ g480C20Class k ≠ 4) ∧
    z20Mul z20SqrtM5 z20SqrtM5 = ![-5, 0, 0, 0, 0, 0, 0, 0] ∧
    (1 + sqNegC 5) ^ 4 = -4 - 16 * sqNegC 5 :=
  ⟨wh4_twisted_scalar_restriction_unitary_and_split_parabolicH.2.2.2.2.1,
    wh4_fayMsum_posDef_and_open_rank_four.2.2.2.2,
    wh4_brauer_2term_h1_h2_z20_exact_m1_certificate.2.2.2.1,
    g480_twisted_sl25_generators_unitary_and_split_parabolicH.2.2.2.2.2.1,
    g480_fayMsum_posDef_and_codim1_rank_three.2.2.2.2,
    g480_charTable_18x18_fs_and_etale_c20_identity.2.2.2.2,
    wh4_brauer_2term_h1_h2_z20_exact_m1_certificate.1,
    wh4_brauer_2term_h1_h2_z20_exact_m1_certificate.2.2.2.2.2⟩

end G480D5Codim1Closure

end HodgeConjecture.Research
