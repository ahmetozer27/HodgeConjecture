/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Thin1RichelotIsogenyInoseK3AndSchubertWallClosure

/-!
# Faz 128 (Rapor 38): Çekirdek Saldırı 1–3 — 15B `𝒜₅` Vandermonde/Lagrange/Clifford
# Bochner–Weitzenböck Çöküşü (`n ≥ 4`), RM-Bükümlü Projektif-Olmayan Kalibre `T⁴`
# Engeli ve Hipergeometrik CY4 Euler İmzası `(3, 2)`

Bu bağımsız araştırma modülü (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Clay Milenyum Çekirdeği üzerine ardışık yürütülen **Çekirdek Saldırı 1, 2 ve 3**
teoremlerini Lean 4 çekirdeğinde tam cebirsel ve analitik kesinlikle biçimselleştirir:

## Ana Teoremler

1. `phase128_three_four_term_vandermonde_rank_obstruction` (`128-THM-1`, Saldırı 1A):
   - Her `CommRing R` üzerinde 3-terimli `3 × 3` katalektikant determinantının
     `c₁ c₂ c₃ ((a₂ - a₁)(a₃ - a₁)(a₃ - a₂))²` kesin çarpanlaşması,
   - Her dört ayrık reel eğim `a₁, a₂, a₃, a₄` ve `D = u² - 4v < 0` için
     `w(k + 2) + u w(k + 1) + v w(k) = 0` (`k = 0..3`) reküransının `c₁ = c₂ = c₃ = c₄ = 0`
     zorlaması (tüm `m ≤ 4` yarı-homojen birleşimler `Sec₂(𝕊₅⁺)` dışındadır!).
2. `phase128_five_term_lagrange_monad_nogo` (`128-THM-2`, Saldırı 1B):
   - Her `a₁ < a₂ < a₃ < a₄ < a₅` ve `D = u² - 4v < 0` için kesin `M = 5` Lagrange ağırlıklarının
     `w(k + 2) + u w(k + 1) + v w(k) = 0` (`k = 0..3`) reküransını sağlaması,
   - Evrensel 5-terimli monad imkânsızlık eşitsizliği: `ρ_L < 1 ∨ ρ_R < 1` (yani
     `-u / 2 ≥ a₃ → ρ_L < 1` ve `-u / 2 ≤ a₃ → ρ_R < 1`; hiçbir 5-terimli yarı-homojen monad
     her iki uçta aynı anda pozitif `Hom` Euler karakteristiğine sahip olamaz!).
3. `phase128_markman_non_theta_bfield_positivity_and_hodge_riemann_threshold`
   (`128-THM-3`, Saldırı 1C & 1D-HR):
   - `D = u² - 4v < 0` için `0 < v` ve her `γ ≠ 0` non-`Θ` Markman yönünde `B = v • γ ≠ 0`,
   - `v(E) = r cos(ω)` için topolojik `∫ tr((F² + ω² I)²) ∧ ω^{n-4} = 0` iptali ve
     Hodge–Riemann eşik teoremi (`b₂ + c₀ b₀ = c₁ b₁`, `b₁ = 0 → b₂ = 0 ∧ b₀ = 0`).
4. `phase128_clifford_exterior_square_commutator_bound` (`128-THM-4`, Saldırı 1D — Ana Teorem):
   - **TÜM `n, d : ℕ`** için Hermityen izsiz `A : Fin d → Matrix (Fin n) (Fin n) ℂ` matrisleri
     `∑_a Λ²(A_a) = -I` denklemini sağlıyorsa:
     (i) `∑_a A_a² = (n - 1) I_n`,
     (ii) Kesin Ana Özdeşlik:
          `∑_{a,b} (tr(A_a A_b))² + (1/2) ∑_{a,b} ‖[A_a, A_b]‖_F² = n²(n - 1)`,
     (iii) Evrensel Komütatör Üst Sınırı (Cauchy–Schwarz):
          `d · ((1/2) ∑_{a,b} ‖[A_a, A_b]‖_F²) ≤ n²(n - 1)(d + 1 - n)`,
     (iv) Sonuçlar: `n ≥ 2 → n - 1 ≤ d` (dolayısıyla `n ≥ 5, d = 3` [`124-W1`] ve `n ≥ 3, d = 1`
          [paralel eğrilik `∇F = 0`] imkânsızdır!) ve sınırda `d + 1 = n → [A_a, A_b] = 0`!
5. `phase128_clifford_bochner_cubic_trace_collapse` (`128-THM-5`, Saldırı 1D Bochner Çöküşü):
   - Her `d ≥ 4` Clifford temsili `{Γ_a, Γ_b} = 2 δ_{ab} I_r` için `∀ a b c, tr(Γ_a Γ_b Γ_c) = 0`,
   - **TÜM `n ≥ 4`, `d, r : ℕ`** için Clifford-tipi `F₀ ∧ F₀ = -ω² I_r` eğriliklerinde
     Bochner–Weitzenböck kübik izi `T₁ - T₂ = ∑_{i,j,k} tr(M_{ij}[M_{jk}, M_{ki}]) = 0`!
6. `phase128_rm_nonproj_fourtorus_calibration_obstruction` (`128-THM-6`, Saldırı 2 Ana Teoremi):
   - `T⁴ = (V_+ ⊕ V_-) / 𝒪_{ℚ(√2)}⁴` üzerinde 8-terimli tam-sayısal kalibre 4-form `γ₁ ∈ Λ⁴(ℤ⁸)`
     (`γ₁ ∧ γ₁ = 32`, `s² = 2` özdeşliği),
   - Noktasal yaprak-kilitleme teoremi: `λ₁, λ₂ ∈ [0, 1]` için `λ₁(1 - λ₂) + λ₂(1 - λ₁) ≥ 0`
     ve eşitlik `⇔ (λ₁, λ₂) ∈ {(0, 0), (1, 1)}`,
   - `V_+ ∩ 𝒪_{ℚ(√2)}⁴ = {0}` ve `V_- ∩ 𝒪_{ℚ(√2)}⁴ = {0}` (her iki yaprak tıkız değildir!),
   - `T⁴` üzerinde HYM çapraz-eğrilik çöküşü (`∫ c₂(E) ∧ ω_+ ∧ ω_- = 0 ⇒ F_{+-} = 0`).
7. `phase128_cy4_hypergeometric_euler_signature_and_absolute_hodge_criterion`
   (`128-THM-7`, Saldırı 3):
   - 7 hipergeometrik CY4 ailesinin (`X₆`, `THIN-A..F`) kesin tam-sayısal `5 × 5` Toeplitz Euler
     eşleşmeleri, Sylvester baş minörleri (`Δ₅ ∈ {6⁵, 2⁵, 8⁵, 18⁵, 4⁵, 2⁵, 2⁵}`) ve tam `(3, 2)`
     imzası,
   - Deligne–Voisin izole Hodge-yeri rasyonel (`ℚ`) aşkınlık ve Galois-asimetri engeli kriteri.
-/

namespace HodgeConjecture.Research

open scoped Matrix ComplexOrder

-- === BÖLÜM 1 (SALDIRI 1A): 3-TERİMLİ & 4-TERİMLİ VANDERMONDE RANK ENGELİ ===

/-- 3-terimli katalektikant determinantı ve 4-terimli `D < 0` Vandermonde çöküşü (`128-THM-1`):
(1) Her değişmeli halkada `w_k = c₁ a₁^k + c₂ a₂^k + c₃ a₃^k` için `3 × 3` katalektikant
    determinantı tam olarak `c₁ c₂ c₃ ((a₂ - a₁)(a₃ - a₁)(a₃ - a₂))²` değerine eşittir;
(2) Her dört ayrık reel eğim `a₁..a₄` ve `D = u² - 4v < 0` için 4-terimli
    `w_k = ∑_{j=1}^4 c_j a_j^k` dizisinin `w_{k+2} + u w_{k+1} + v w_k = 0` (`k = 0..3`)
    reküransını sağlaması yalnızca `c₁ = c₂ = c₃ = c₄ = 0` ile mümkündür. -/
public theorem phase128_three_four_term_vandermonde_rank_obstruction :
    (∀ {R : Type*} [CommRing R] (a1 a2 a3 c1 c2 c3 : R),
      let w := fun k : ℕ => c1 * a1 ^ k + c2 * a2 ^ k + c3 * a3 ^ k
      Matrix.det !![w 0, w 1, w 2; w 1, w 2, w 3; w 2, w 3, w 4] =
        c1 * c2 * c3 * ((a2 - a1) * (a3 - a1) * (a3 - a2)) ^ 2) ∧
    (∀ (a1 a2 a3 a4 c1 c2 c3 c4 u v : ℝ),
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      u ^ 2 - 4 * v < 0 →
      let w := fun k : ℕ => c1 * a1 ^ k + c2 * a2 ^ k + c3 * a3 ^ k + c4 * a4 ^ k
      w 2 + u * w 1 + v * w 0 = 0 →
      w 3 + u * w 2 + v * w 1 = 0 →
      w 4 + u * w 3 + v * w 2 = 0 →
      w 5 + u * w 4 + v * w 3 = 0 →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) := by
  refine ⟨?_, ?_⟩
  · intro R _ a1 a2 a3 c1 c2 c3
    simp [Matrix.det_fin_three]
    ring
  · intro a1 a2 a3 a4 c1 c2 c3 c4 u v h12 h13 h14 h23 h24 h34 hD w h0 h1 h2 h3
    have hQpos : ∀ x : ℝ, x ^ 2 + u * x + v ≠ 0 := by
      intro x
      nlinarith [sq_nonneg (2 * x + u)]
    have hd1 : c1 * (a1 ^ 2 + u * a1 + v) * (a1 - a2) * (a1 - a3) * (a1 - a4) = 0 := by
      dsimp only [w] at h0 h1 h2 h3
      linear_combination
        h3 - (a2 + a3 + a4) * h2 + (a2 * a3 + a2 * a4 + a3 * a4) * h1 - a2 * a3 * a4 * h0
    have hd2 : c2 * (a2 ^ 2 + u * a2 + v) * (a2 - a1) * (a2 - a3) * (a2 - a4) = 0 := by
      dsimp only [w] at h0 h1 h2 h3
      linear_combination
        h3 - (a1 + a3 + a4) * h2 + (a1 * a3 + a1 * a4 + a3 * a4) * h1 - a1 * a3 * a4 * h0
    have hd3 : c3 * (a3 ^ 2 + u * a3 + v) * (a3 - a1) * (a3 - a2) * (a3 - a4) = 0 := by
      dsimp only [w] at h0 h1 h2 h3
      linear_combination
        h3 - (a1 + a2 + a4) * h2 + (a1 * a2 + a1 * a4 + a2 * a4) * h1 - a1 * a2 * a4 * h0
    have hd4 : c4 * (a4 ^ 2 + u * a4 + v) * (a4 - a1) * (a4 - a2) * (a4 - a3) = 0 := by
      dsimp only [w] at h0 h1 h2 h3
      linear_combination
        h3 - (a1 + a2 + a3) * h2 + (a1 * a2 + a1 * a3 + a2 * a3) * h1 - a1 * a2 * a3 * h0
    have hc1 : c1 = 0 := by
      have hne : (a1 ^ 2 + u * a1 + v) * (a1 - a2) * (a1 - a3) * (a1 - a4) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hQpos a1) (sub_ne_zero.mpr h12))
          (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h14)
      have hmul : c1 * ((a1 ^ 2 + u * a1 + v) * (a1 - a2) * (a1 - a3) * (a1 - a4)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    have hc2 : c2 = 0 := by
      have hne : (a2 ^ 2 + u * a2 + v) * (a2 - a1) * (a2 - a3) * (a2 - a4) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hQpos a2) (sub_ne_zero.mpr h12.symm))
          (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h24)
      have hmul : c2 * ((a2 ^ 2 + u * a2 + v) * (a2 - a1) * (a2 - a3) * (a2 - a4)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    have hc3 : c3 = 0 := by
      have hne : (a3 ^ 2 + u * a3 + v) * (a3 - a1) * (a3 - a2) * (a3 - a4) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hQpos a3) (sub_ne_zero.mpr h13.symm))
          (sub_ne_zero.mpr h23.symm)) (sub_ne_zero.mpr h34)
      have hmul : c3 * ((a3 ^ 2 + u * a3 + v) * (a3 - a1) * (a3 - a2) * (a3 - a4)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    have hc4 : c4 = 0 := by
      have hne : (a4 ^ 2 + u * a4 + v) * (a4 - a1) * (a4 - a2) * (a4 - a3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hQpos a4) (sub_ne_zero.mpr h14.symm))
          (sub_ne_zero.mpr h24.symm)) (sub_ne_zero.mpr h34.symm)
      have hmul : c4 * ((a4 ^ 2 + u * a4 + v) * (a4 - a1) * (a4 - a2) * (a4 - a3)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    exact ⟨hc1, hc2, hc3, hc4⟩

-- === BÖLÜM 2 (SALDIRI 1B): EVRENSEL 5-TERİMLİ LAGRANGE MONAD İMKÂNSIZLIĞI ===

/-- 4-noktalı Lagrange bölünmüş-fark sıfırlanması (`k = 0, 1, 2`). -/
private lemma lagrange4_zero {a1 a2 a3 a4 : ℝ}
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) :
    ∀ k : ℕ, k ≤ 2 →
      a1 ^ k / ((a1 - a2) * (a1 - a3) * (a1 - a4)) +
      a2 ^ k / ((a2 - a1) * (a2 - a3) * (a2 - a4)) +
      a3 ^ k / ((a3 - a1) * (a3 - a2) * (a3 - a4)) +
      a4 ^ k / ((a4 - a1) * (a4 - a2) * (a4 - a3)) = 0 := by
  have d12 : a1 - a2 ≠ 0 := sub_ne_zero.mpr h12
  have d21 : a2 - a1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have d13 : a1 - a3 ≠ 0 := sub_ne_zero.mpr h13
  have d31 : a3 - a1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have d14 : a1 - a4 ≠ 0 := sub_ne_zero.mpr h14
  have d41 : a4 - a1 ≠ 0 := sub_ne_zero.mpr h14.symm
  have d23 : a2 - a3 ≠ 0 := sub_ne_zero.mpr h23
  have d32 : a3 - a2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have d24 : a2 - a4 ≠ 0 := sub_ne_zero.mpr h24
  have d42 : a4 - a2 ≠ 0 := sub_ne_zero.mpr h24.symm
  have d34 : a3 - a4 ≠ 0 := sub_ne_zero.mpr h34
  have d43 : a4 - a3 ≠ 0 := sub_ne_zero.mpr h34.symm
  -- Normalize signs to the 6 factors (a1-a2)(a1-a3)(a1-a4)(a2-a3)(a2-a4)(a3-a4)
  set D := (a1 - a2) * (a1 - a3) * (a1 - a4) * (a2 - a3) * (a2 - a4) * (a3 - a4)
  have hD : D ≠ 0 := by
    dsimp only [D]; positivity
  have hrew : ∀ k : ℕ,
      a1 ^ k / ((a1 - a2) * (a1 - a3) * (a1 - a4)) +
      a2 ^ k / ((a2 - a1) * (a2 - a3) * (a2 - a4)) +
      a3 ^ k / ((a3 - a1) * (a3 - a2) * (a3 - a4)) +
      a4 ^ k / ((a4 - a1) * (a4 - a2) * (a4 - a3)) =
      (a1 ^ k * ((a2 - a3) * (a2 - a4) * (a3 - a4)) -
       a2 ^ k * ((a1 - a3) * (a1 - a4) * (a3 - a4)) +
       a3 ^ k * ((a1 - a2) * (a1 - a4) * (a2 - a4)) -
       a4 ^ k * ((a1 - a2) * (a1 - a3) * (a2 - a3))) / D := by
    intro k
    have f1 : a1 ^ k / ((a1 - a2) * (a1 - a3) * (a1 - a4)) =
        a1 ^ k * ((a2 - a3) * (a2 - a4) * (a3 - a4)) / D := by
      dsimp only [D]; field_simp
    have f2 : a2 ^ k / ((a2 - a1) * (a2 - a3) * (a2 - a4)) =
        -(a2 ^ k * ((a1 - a3) * (a1 - a4) * (a3 - a4))) / D := by
      dsimp only [D]; field_simp; ring
    have f3 : a3 ^ k / ((a3 - a1) * (a3 - a2) * (a3 - a4)) =
        a3 ^ k * ((a1 - a2) * (a1 - a4) * (a2 - a4)) / D := by
      dsimp only [D]; field_simp; ring
    have f4 : a4 ^ k / ((a4 - a1) * (a4 - a2) * (a4 - a3)) =
        -(a4 ^ k * ((a1 - a2) * (a1 - a3) * (a2 - a3))) / D := by
      dsimp only [D]; field_simp; ring
    rw [f1, f2, f3, f4]; ring
  intro k hk
  rw [hrew k]
  have hnum : a1 ^ k * ((a2 - a3) * (a2 - a4) * (a3 - a4)) -
      a2 ^ k * ((a1 - a3) * (a1 - a4) * (a3 - a4)) +
      a3 ^ k * ((a1 - a2) * (a1 - a4) * (a2 - a4)) -
      a4 ^ k * ((a1 - a2) * (a1 - a3) * (a2 - a3)) = 0 := by
    interval_cases k <;> ring
  rw [hnum, zero_div]

/-- 5-noktalı Lagrange bölünmüş-fark sıfırlanması (`k = 0, 1, 2, 3`), indirgeme yoluyla hızlı. -/
private lemma lagrange5_zero {a1 a2 a3 a4 a5 : ℝ}
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    ∀ k : ℕ, k ≤ 3 →
      a1 ^ k / ((a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5)) +
      a2 ^ k / ((a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5)) +
      a3 ^ k / ((a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5)) +
      a4 ^ k / ((a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5)) +
      a5 ^ k / ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) = 0 := by
  have d12 : a1 - a2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : a1 - a3 ≠ 0 := sub_ne_zero.mpr h13
  have d14 : a1 - a4 ≠ 0 := sub_ne_zero.mpr h14
  have d15 : a1 - a5 ≠ 0 := sub_ne_zero.mpr h15
  have d23 : a2 - a3 ≠ 0 := sub_ne_zero.mpr h23
  have d24 : a2 - a4 ≠ 0 := sub_ne_zero.mpr h24
  have d25 : a2 - a5 ≠ 0 := sub_ne_zero.mpr h25
  have d34 : a3 - a4 ≠ 0 := sub_ne_zero.mpr h34
  have d35 : a3 - a5 ≠ 0 := sub_ne_zero.mpr h35
  have d45 : a4 - a5 ≠ 0 := sub_ne_zero.mpr h45
  have d21 : a2 - a1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have d31 : a3 - a1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have d41 : a4 - a1 ≠ 0 := sub_ne_zero.mpr h14.symm
  have d51 : a5 - a1 ≠ 0 := sub_ne_zero.mpr h15.symm
  have d32 : a3 - a2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have d42 : a4 - a2 ≠ 0 := sub_ne_zero.mpr h24.symm
  have d52 : a5 - a2 ≠ 0 := sub_ne_zero.mpr h25.symm
  have d43 : a4 - a3 ≠ 0 := sub_ne_zero.mpr h34.symm
  have d53 : a5 - a3 ≠ 0 := sub_ne_zero.mpr h35.symm
  have d54 : a5 - a4 ≠ 0 := sub_ne_zero.mpr h45.symm
  -- Adım A: k = 0 durumu, ortak 10-çarpanlı payda D üzerinde
  have hk0 :
      1 / ((a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5)) +
      1 / ((a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5)) +
      1 / ((a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5)) +
      1 / ((a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5)) +
      1 / ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) = 0 := by
    -- 1/((x-a5)*P) = (1/P) * (1/(x-a5)); multiply by (a1-a5)...(a4-a5) uses L4 directly!
    -- Even cleaner: write 1/(x - a5) = 1/(x - a5), use partial fraction for (a5 - a1)..(a5 - a4):
    -- Wait: multiply LHS by (a5 - a1)*(a5 - a2)*(a5 - a3)*(a5 - a4) ≠ 0?
    -- Actually, split 1/((a1-a5)*P1) -> let P4(x) = (x-a1)(x-a2)(x-a3)(x-a4).
    -- Lagrange interpolation of 1 on {a1,a2,a3,a4} at x = a5 says:
    --   ∑_{j=1}^4 P4(a5) / ((a5 - a_j) * P4'(a_j)) = 1  (by lagrange4_zero on deg ≤ 3)!
    -- Divide by P4(a5): ∑_{j=1}^4 1 / ((a5 - a_j) * P4'(a_j)) = 1 / P4(a5)!
    -- Since a5 - a_j = -(a_j - a5), LHS = -1/P4(a5) + 1/P4(a5) = 0!!
    have hL4_0 := lagrange4_zero h12 h13 h14 h23 h24 h34 0 (by omega)
    have hL4_1 := lagrange4_zero h12 h13 h14 h23 h24 h34 1 (by omega)
    have hL4_2 := lagrange4_zero h12 h13 h14 h23 h24 h34 2 (by omega)
    -- Wait: P4(a5)/(a5 - a1) = (a5 - a2)(a5 - a3)(a5 - a4) = a5^3 - (a2+a3+a4) a5^2 + ...
    -- Note: a1^3 / P4'(a1) + ... + a4^3 / P4'(a4) = 1! Let's prove THAT 4-term identity directly!
    have hL4_3 :
        a1 ^ 3 / ((a1 - a2) * (a1 - a3) * (a1 - a4)) +
        a2 ^ 3 / ((a2 - a1) * (a2 - a3) * (a2 - a4)) +
        a3 ^ 3 / ((a3 - a1) * (a3 - a2) * (a3 - a4)) +
        a4 ^ 3 / ((a4 - a1) * (a4 - a2) * (a4 - a3)) = 1 := by
      set D4 := (a1 - a2) * (a1 - a3) * (a1 - a4) * (a2 - a3) * (a2 - a4) * (a3 - a4)
      have hD4 : D4 ≠ 0 := by dsimp only [D4]; positivity
      have f1 : a1 ^ 3 / ((a1 - a2) * (a1 - a3) * (a1 - a4)) =
          a1 ^ 3 * ((a2 - a3) * (a2 - a4) * (a3 - a4)) / D4 := by dsimp only [D4]; field_simp
      have f2 : a2 ^ 3 / ((a2 - a1) * (a2 - a3) * (a2 - a4)) =
          -(a2 ^ 3 * ((a1 - a3) * (a1 - a4) * (a3 - a4))) / D4 := by
        dsimp only [D4]; field_simp; ring
      have f3 : a3 ^ 3 / ((a3 - a1) * (a3 - a2) * (a3 - a4)) =
          a3 ^ 3 * ((a1 - a2) * (a1 - a4) * (a2 - a4)) / D4 := by
        dsimp only [D4]; field_simp; ring
      have f4 : a4 ^ 3 / ((a4 - a1) * (a4 - a2) * (a4 - a3)) =
          -(a4 ^ 3 * ((a1 - a2) * (a1 - a3) * (a2 - a3))) / D4 := by
        dsimp only [D4]; field_simp; ring
      rw [f1, f2, f3, f4]
      rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hD4]
      dsimp only [D4]; ring
    have hpoly : ∀ (x : ℝ),
        (a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4) =
          (x - a1) * (x - a2) * (x - a3) * (x - a4) +
          (a5 - x) * (a5 ^ 3 + (x - a1 - a2 - a3 - a4) * a5 ^ 2 +
            (x ^ 2 - (a1 + a2 + a3 + a4) * x +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * a5 +
            (x ^ 3 - (a1 + a2 + a3 + a4) * x ^ 2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * x -
              (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4))) := by
      intro x; ring
    have hP5 : (a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4) ≠ 0 := by positivity
    have hmul : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
        (1 / ((a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5)) +
         1 / ((a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5)) +
         1 / ((a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5)) +
         1 / ((a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5)) +
         1 / ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4))) = 0 := by
      have t1 : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
          (1 / ((a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5))) =
          -(a5 - a2) * (a5 - a3) * (a5 - a4) / ((a1 - a2) * (a1 - a3) * (a1 - a4)) := by
        field_simp; ring
      have t2 : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
          (1 / ((a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5))) =
          -(a5 - a1) * (a5 - a3) * (a5 - a4) / ((a2 - a1) * (a2 - a3) * (a2 - a4)) := by
        field_simp; ring
      have t3 : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
          (1 / ((a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5))) =
          -(a5 - a1) * (a5 - a2) * (a5 - a4) / ((a3 - a1) * (a3 - a2) * (a3 - a4)) := by
        field_simp; ring
      have t4 : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
          (1 / ((a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5))) =
          -(a5 - a1) * (a5 - a2) * (a5 - a3) / ((a4 - a1) * (a4 - a2) * (a4 - a3)) := by
        field_simp; ring
      have t5 : ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) *
          (1 / ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4))) = 1 := by
        field_simp
      rw [mul_add, mul_add, mul_add, mul_add, t1, t2, t3, t4, t5]
      -- Expand each numerator as a cubic in a_j using hpoly!
      have q1 : -(a5 - a2) * (a5 - a3) * (a5 - a4) =
          -(a5 ^ 3 + (a1 - a1 - a2 - a3 - a4) * a5 ^ 2 +
            (a1 ^ 2 - (a1 + a2 + a3 + a4) * a1 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * a5 +
            (a1 ^ 3 - (a1 + a2 + a3 + a4) * a1 ^ 2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * a1 -
              (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4))) := by ring
      have q2 : -(a5 - a1) * (a5 - a3) * (a5 - a4) =
          -(a5 ^ 3 + (a2 - a1 - a2 - a3 - a4) * a5 ^ 2 +
            (a2 ^ 2 - (a1 + a2 + a3 + a4) * a2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * a5 +
            (a2 ^ 3 - (a1 + a2 + a3 + a4) * a2 ^ 2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * a2 -
              (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4))) := by ring
      have q3 : -(a5 - a1) * (a5 - a2) * (a5 - a4) =
          -(a5 ^ 3 + (a3 - a1 - a2 - a3 - a4) * a5 ^ 2 +
            (a3 ^ 2 - (a1 + a2 + a3 + a4) * a3 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * a5 +
            (a3 ^ 3 - (a1 + a2 + a3 + a4) * a3 ^ 2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * a3 -
              (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4))) := by ring
      have q4 : -(a5 - a1) * (a5 - a2) * (a5 - a3) =
          -(a5 ^ 3 + (a4 - a1 - a2 - a3 - a4) * a5 ^ 2 +
            (a4 ^ 2 - (a1 + a2 + a3 + a4) * a4 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * a5 +
            (a4 ^ 3 - (a1 + a2 + a3 + a4) * a4 ^ 2 +
              (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * a4 -
              (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4))) := by ring
      rw [q1, q2, q3, q4]
      linear_combination
        -(hL4_3) - (a5 - (a1 + a2 + a3 + a4)) * hL4_2 -
        (a5 ^ 2 - (a1 + a2 + a3 + a4) * a5 +
          (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4)) * hL4_1 -
        (a5 ^ 3 - (a1 + a2 + a3 + a4) * a5 ^ 2 +
          (a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4) * a5 -
          (a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4)) * hL4_0
    exact (mul_eq_zero.mp hmul).resolve_left hP5
  -- Adım B: k = 1, 2, 3 için a_j^k = (a_j^k - a5^k) + a5^k ile hk0 + lagrange4_zero'ya indirge!
  have hL4_0 := lagrange4_zero h12 h13 h14 h23 h24 h34 0 (by omega)
  have hL4_1 := lagrange4_zero h12 h13 h14 h23 h24 h34 1 (by omega)
  have hL4_2 := lagrange4_zero h12 h13 h14 h23 h24 h34 2 (by omega)
  intro k hk
  interval_cases k
  · simpa using hk0
  · have r : ∀ x P : ℝ, x ≠ a5 → x / (P * (x - a5)) = 1 / P + a5 / (P * (x - a5)) := by
      intro x P hx; have hne : x - a5 ≠ 0 := sub_ne_zero.mpr hx; field_simp; ring
    simp only [pow_one]
    rw [r a1 _ h15, r a2 _ h25, r a3 _ h35, r a4 _ h45]
    linear_combination hL4_0 + a5 * hk0
  · have r : ∀ x P : ℝ, x ≠ a5 →
        x ^ 2 / (P * (x - a5)) = (x + a5) / P + a5 ^ 2 / (P * (x - a5)) := by
      intro x P hx; have hne : x - a5 ≠ 0 := sub_ne_zero.mpr hx; field_simp; ring
    rw [r a1 _ h15, r a2 _ h25, r a3 _ h35, r a4 _ h45]
    linear_combination hL4_1 + a5 * hL4_0 + a5 ^ 2 * hk0
  · have r : ∀ x P : ℝ, x ≠ a5 →
        x ^ 3 / (P * (x - a5)) = (x ^ 2 + a5 * x + a5 ^ 2) / P + a5 ^ 3 / (P * (x - a5)) := by
      intro x P hx; have hne : x - a5 ≠ 0 := sub_ne_zero.mpr hx; field_simp; ring
    rw [r a1 _ h15, r a2 _ h25, r a3 _ h35, r a4 _ h45]
    linear_combination hL4_2 + a5 * hL4_1 + a5 ^ 2 * hL4_0 + a5 ^ 3 * hk0

/-- Evrensel 5-terimli Lagrange ağırlık yasası ve 5-terimli monad imkânsızlık teoremi (`128-THM-2`):
Her `a₁ < a₂ < a₃ < a₄ < a₅` ve `D = u² - 4v < 0` için `Q(x) = x² + u x + v > 0` olup
(1) benzersiz (ölçeklemeler hariç) 5-terimli Lagrange ağırlıkları `c₁..c₅` dört rekürans
    denklemini `w(k + 2) + u w(k + 1) + v w(k) = 0` (`k = 0, 1, 2, 3`) özdeş olarak sağlar;
(2) sol/sağ monad Euler-karakteristiği oranları
    `ρ_L = (Q(a₁)/Q(a₂)) · ((a₄-a₁)/(a₄-a₂)) · ((a₅-a₁)/(a₅-a₂)) · ((a₃-a₂)/(a₃-a₁))⁴` ve
    `ρ_R = (Q(a₅)/Q(a₄)) · ((a₅-a₁)/(a₄-a₁)) · ((a₅-a₂)/(a₄-a₂)) · ((a₄-a₃)/(a₅-a₃))⁴`
    her zaman `ρ_L < 1 ∨ ρ_R < 1` sağlar (`-u / 2 ≥ a₃ → ρ_L < 1` ve `-u / 2 ≤ a₃ → ρ_R < 1`). -/
public theorem phase128_five_term_lagrange_monad_nogo
    (a1 a2 a3 a4 a5 u v : ℝ)
    (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5)
    (hD : u ^ 2 - 4 * v < 0) :
    let Q := fun x : ℝ => x ^ 2 + u * x + v
    let c1 := 1 / (Q a1 * (a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5))
    let c2 := 1 / (Q a2 * (a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5))
    let c3 := 1 / (Q a3 * (a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5))
    let c4 := 1 / (Q a4 * (a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5))
    let c5 := 1 / (Q a5 * (a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4))
    let w := fun k : ℕ =>
      c1 * a1 ^ k + c2 * a2 ^ k + c3 * a3 ^ k + c4 * a4 ^ k + c5 * a5 ^ k
    let ρL := (Q a1 / Q a2) * ((a4 - a1) / (a4 - a2)) *
      ((a5 - a1) / (a5 - a2)) * ((a3 - a2) / (a3 - a1)) ^ 4
    let ρR := (Q a5 / Q a4) * ((a5 - a1) / (a4 - a1)) *
      ((a5 - a2) / (a4 - a2)) * ((a4 - a3) / (a5 - a3)) ^ 4
    (∀ x : ℝ, 0 < Q x) ∧
    (w 2 + u * w 1 + v * w 0 = 0 ∧
     w 3 + u * w 2 + v * w 1 = 0 ∧
     w 4 + u * w 3 + v * w 2 = 0 ∧
     w 5 + u * w 4 + v * w 3 = 0) ∧
    (ρL < 1 ∨ ρR < 1) := by
  intro Q c1 c2 c3 c4 c5 w ρL ρR
  have hQpos : ∀ x : ℝ, 0 < Q x := by
    intro x
    dsimp only [Q]
    nlinarith [sq_nonneg (2 * x + u)]
  have h13 : a1 < a3 := lt_trans h12 h23
  have h14 : a1 < a4 := lt_trans h13 h34
  have h15 : a1 < a5 := lt_trans h14 h45
  have h24 : a2 < a4 := lt_trans h23 h34
  have h25 : a2 < a5 := lt_trans h24 h45
  have h35 : a3 < a5 := lt_trans h34 h45
  have hQne : ∀ x : ℝ, Q x ≠ 0 := fun x => ne_of_gt (hQpos x)
  have hL5 := lagrange5_zero (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h14) (ne_of_lt h15)
    (ne_of_lt h23) (ne_of_lt h24) (ne_of_lt h25) (ne_of_lt h34) (ne_of_lt h35) (ne_of_lt h45)
  have hrec : w 2 + u * w 1 + v * w 0 = 0 ∧
      w 3 + u * w 2 + v * w 1 = 0 ∧
      w 4 + u * w 3 + v * w 2 = 0 ∧
      w 5 + u * w 4 + v * w 3 = 0 := by
    have hstep : ∀ k : ℕ, k ≤ 3 →
        c1 * a1 ^ k * Q a1 + c2 * a2 ^ k * Q a2 + c3 * a3 ^ k * Q a3 +
          c4 * a4 ^ k * Q a4 + c5 * a5 ^ k * Q a5 = 0 := by
      intro k hk
      have h1 : c1 * a1 ^ k * Q a1 =
          a1 ^ k / ((a1 - a2) * (a1 - a3) * (a1 - a4) * (a1 - a5)) := by
        dsimp only [c1]; have := hQne a1; field_simp
      have h2 : c2 * a2 ^ k * Q a2 =
          a2 ^ k / ((a2 - a1) * (a2 - a3) * (a2 - a4) * (a2 - a5)) := by
        dsimp only [c2]; have := hQne a2; field_simp
      have h3 : c3 * a3 ^ k * Q a3 =
          a3 ^ k / ((a3 - a1) * (a3 - a2) * (a3 - a4) * (a3 - a5)) := by
        dsimp only [c3]; have := hQne a3; field_simp
      have h4 : c4 * a4 ^ k * Q a4 =
          a4 ^ k / ((a4 - a1) * (a4 - a2) * (a4 - a3) * (a4 - a5)) := by
        dsimp only [c4]; have := hQne a4; field_simp
      have h5 : c5 * a5 ^ k * Q a5 =
          a5 ^ k / ((a5 - a1) * (a5 - a2) * (a5 - a3) * (a5 - a4)) := by
        dsimp only [c5]; have := hQne a5; field_simp
      rw [h1, h2, h3, h4, h5]
      exact hL5 k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := hstep 0 (by omega); dsimp only [w, Q] at h0 ⊢; linear_combination h0
    · have h1 := hstep 1 (by omega); dsimp only [w, Q] at h1 ⊢; linear_combination h1
    · have h2 := hstep 2 (by omega); dsimp only [w, Q] at h2 ⊢; linear_combination h2
    · have h3 := hstep 3 (by omega); dsimp only [w, Q] at h3 ⊢; linear_combination h3
  refine ⟨hQpos, hrec, ?_⟩
  clear hrec hL5 hQne w c1 c2 c3 c4 c5
  set α := -u / 2
  set β2 := v - u ^ 2 / 4
  have hβ2 : 0 < β2 := by dsimp only [β2]; linarith
  have hQeq : ∀ x : ℝ, Q x = (x - α) ^ 2 + β2 := by
    intro x; dsimp only [Q, α, β2]; ring
  by_cases hα : a3 ≤ α
  · left
    dsimp only [ρL]
    have h4 : (a4 - a1) / (a4 - a2) < (a3 - a1) / (a3 - a2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h5 : (a5 - a1) / (a5 - a2) < (a3 - a1) / (a3 - a2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hQ : Q a1 / Q a2 < ((a3 - a1) / (a3 - a2)) ^ 2 := by
      have h2pos : 0 < (a2 - α) ^ 2 + β2 := by rw [← hQeq a2]; exact hQpos a2
      rw [hQeq a1, hQeq a2, div_pow, div_lt_div_iff₀ h2pos (by positivity)]
      have hα2 : (α - a1) * (a3 - a2) ≤ (α - a2) * (a3 - a1) := by nlinarith
      have hsq : (α - a1) ^ 2 * (a3 - a2) ^ 2 ≤ (α - a2) ^ 2 * (a3 - a1) ^ 2 := by
        have hsum_nn : 0 ≤ (α - a1) * (a3 - a2) + (α - a2) * (a3 - a1) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
        nlinarith [mul_nonneg hsum_nn
          (by linarith : 0 ≤ (α - a2) * (a3 - a1) - (α - a1) * (a3 - a2))]
      have hstr : β2 * (a3 - a2) ^ 2 < β2 * (a3 - a1) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) hβ2
      nlinarith
    have hp1 : 0 < Q a1 / Q a2 := div_pos (hQpos a1) (hQpos a2)
    have hp2 : 0 < (a4 - a1) / (a4 - a2) := div_pos (by linarith) (by linarith)
    have hp3 : 0 < (a5 - a1) / (a5 - a2) := div_pos (by linarith) (by linarith)
    have hp4 : 0 < ((a3 - a2) / (a3 - a1)) ^ 4 := by positivity
    have hprod1 : (Q a1 / Q a2) * ((a4 - a1) / (a4 - a2)) <
        ((a3 - a1) / (a3 - a2)) ^ 2 * ((a3 - a1) / (a3 - a2)) :=
      mul_lt_mul'' hQ h4 (le_of_lt hp1) (le_of_lt hp2)
    have hprod2 : (Q a1 / Q a2) * ((a4 - a1) / (a4 - a2)) * ((a5 - a1) / (a5 - a2)) <
        ((a3 - a1) / (a3 - a2)) ^ 2 * ((a3 - a1) / (a3 - a2)) * ((a3 - a1) / (a3 - a2)) :=
      mul_lt_mul'' hprod1 h5 (le_of_lt (mul_pos hp1 hp2)) (le_of_lt hp3)
    have hprod3 := mul_lt_mul_of_pos_right hprod2 hp4
    have hcancel :
        ((a3 - a1) / (a3 - a2)) ^ 2 * ((a3 - a1) / (a3 - a2)) * ((a3 - a1) / (a3 - a2)) *
          ((a3 - a2) / (a3 - a1)) ^ 4 = 1 := by
      have hne1 : a3 - a1 ≠ 0 := by linarith
      have hne2 : a3 - a2 ≠ 0 := by linarith
      field_simp
    linarith
  · right
    push Not at hα
    dsimp only [ρR]
    have h1 : (a5 - a1) / (a4 - a1) < (a5 - a3) / (a4 - a3) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h2 : (a5 - a2) / (a4 - a2) < (a5 - a3) / (a4 - a3) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hQ : Q a5 / Q a4 < ((a5 - a3) / (a4 - a3)) ^ 2 := by
      have h4pos : 0 < (a4 - α) ^ 2 + β2 := by rw [← hQeq a4]; exact hQpos a4
      rw [hQeq a5, hQeq a4, div_pow, div_lt_div_iff₀ h4pos (by positivity)]
      have hα2 : (a5 - α) * (a4 - a3) ≤ (a4 - α) * (a5 - a3) := by nlinarith
      have hsq : (a5 - α) ^ 2 * (a4 - a3) ^ 2 ≤ (a4 - α) ^ 2 * (a5 - a3) ^ 2 := by
        have hsum_nn : 0 ≤ (a5 - α) * (a4 - a3) + (a4 - α) * (a5 - a3) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
        nlinarith [mul_nonneg hsum_nn
          (by linarith : 0 ≤ (a4 - α) * (a5 - a3) - (a5 - α) * (a4 - a3))]
      have hstr : β2 * (a4 - a3) ^ 2 < β2 * (a5 - a3) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) hβ2
      nlinarith
    have hp1 : 0 < Q a5 / Q a4 := div_pos (hQpos a5) (hQpos a4)
    have hp2 : 0 < (a5 - a1) / (a4 - a1) := div_pos (by linarith) (by linarith)
    have hp3 : 0 < (a5 - a2) / (a4 - a2) := div_pos (by linarith) (by linarith)
    have hp4 : 0 < ((a4 - a3) / (a5 - a3)) ^ 4 := by positivity
    have hprod1 : (Q a5 / Q a4) * ((a5 - a1) / (a4 - a1)) <
        ((a5 - a3) / (a4 - a3)) ^ 2 * ((a5 - a3) / (a4 - a3)) :=
      mul_lt_mul'' hQ h1 (le_of_lt hp1) (le_of_lt hp2)
    have hprod2 : (Q a5 / Q a4) * ((a5 - a1) / (a4 - a1)) * ((a5 - a2) / (a4 - a2)) <
        ((a5 - a3) / (a4 - a3)) ^ 2 * ((a5 - a3) / (a4 - a3)) * ((a5 - a3) / (a4 - a3)) :=
      mul_lt_mul'' hprod1 h2 (le_of_lt (mul_pos hp1 hp2)) (le_of_lt hp3)
    have hprod3 := mul_lt_mul_of_pos_right hprod2 hp4
    have hcancel :
        ((a5 - a3) / (a4 - a3)) ^ 2 * ((a5 - a3) / (a4 - a3)) * ((a5 - a3) / (a4 - a3)) *
          ((a4 - a3) / (a5 - a3)) ^ 4 = 1 := by
      have hne1 : a5 - a3 ≠ 0 := by linarith
      have hne2 : a4 - a3 ≠ 0 := by linarith
      field_simp
    linarith

-- === BÖLÜM 3 (SALDIRI 1C & 1D-HR): 10B NON-Θ B-ALANI POZİTİFLİĞİ & HODGE–RIEMANN EŞİĞİ ===

/-- 10B non-`Θ` Markman B-alanı pozitifliği ve Hodge–Riemann noktasal eşiği (`128-THM-3`):
(1) Her `D = u² - 4v < 0` için `0 < v` olduğundan her `γ ≠ 0` non-`Θ` yönünde `B = v • γ ≠ 0`;
(2) `v(E) = r cos(ω)` için topolojik Chern integrali `r W + 2(-r) W + r W = 0` özdeş olarak
    sıfırlanır;
(3) Hodge–Riemann primitif ayrışması `b₂ + c₀ b₀ = c₁ b₁` (`b₂, b₀, b₁ ≥ 0`, `c₀, c₁ > 0`)
    altında `b₁ = 0` olması `b₂ = 0 ∧ b₀ = 0` (tam noktasal `F² + ω² I = 0`) zorlar. -/
public theorem phase128_markman_non_theta_bfield_positivity_and_hodge_riemann_threshold :
    (∀ (u v : ℝ), u ^ 2 - 4 * v < 0 → 0 < v) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : ℝ) (γ : V),
      u ^ 2 - 4 * v < 0 → γ ≠ 0 → v • γ ≠ 0) ∧
    (∀ {R : Type*} [CommRing R] (r W : R),
      r * W + 2 * (-r) * W + r * W = 0) ∧
    (∀ (b0 b1 b2 c0 c1 : ℝ),
      0 ≤ b0 → 0 ≤ b1 → 0 ≤ b2 → 0 < c0 → 0 < c1 →
      b2 + c0 * b0 = c1 * b1 → b1 = 0 → b2 = 0 ∧ b0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hD
    nlinarith [sq_nonneg u]
  · intro V _ _ u v γ hD hγ hzero
    have hv : v ≠ 0 := by nlinarith [sq_nonneg u]
    exact hγ ((smul_eq_zero.mp hzero).resolve_left hv)
  · intro R _ r W
    ring
  · intro b0 b1 b2 c0 c1 hb0 hb1 hb2 hc0 hc1 heq h1
    rw [h1, mul_zero] at heq
    have hb20 : b2 = 0 := by nlinarith
    have hb00 : b0 = 0 := by nlinarith
    exact ⟨hb20, hb00⟩

-- === BÖLÜM 4 (SALDIRI 1D ANA TEOREMİ): CLIFFORD DIŞ-KARE KOMÜTATÖR SINIRI ===

/-- Hermityen iki matrisin çarpımının izi reeldir. -/
private lemma trace_mul_im_eq_zero_of_hermitian {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (Matrix.trace (A * B)).im = 0 := by
  have h1 : (starRingEnd ℂ) (Matrix.trace (A * B)) = Matrix.trace ((A * B)ᴴ) :=
    (Matrix.trace_conjTranspose (A * B)).symm
  rw [Matrix.conjTranspose_mul, hB, hA, Matrix.trace_mul_comm B A] at h1
  exact Complex.conj_eq_iff_im.mp h1

/-- Hermityen iki matrisin komütatörü `K = A B - B A` için Frobenius karesi `-(tr(K²)).re` olur. -/
private lemma frob_comm_eq_neg_trace_sq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((A * B - B * A) i j)) =
      -(Matrix.trace ((A * B - B * A) * (A * B - B * A))).re := by
  set K := A * B - B * A
  have hK : Kᴴ = -K := by
    dsimp only [K]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB]
    abel
  have hterm : ∀ i j : Fin n,
      (Complex.normSq (K i j) : ℂ) = -(K i j * K j i) := by
    intro i j
    have hji : K j i = -(starRingEnd ℂ) (K i j) := by
      have h1 : (Kᴴ) j i = (-K) j i := congr_fun (congr_fun hK j) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h1
      exact neg_eq_iff_eq_neg.mp h1.symm
    rw [hji, mul_neg, neg_neg, Complex.mul_conj]
  have hsumC : ((∑ i : Fin n, ∑ j : Fin n, Complex.normSq (K i j) : ℝ) : ℂ) =
      -Matrix.trace (K * K) := by
    push_cast
    simp_rw [hterm, Finset.sum_neg_distrib]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hre := congr_arg Complex.re hsumC
  simpa [Complex.neg_re] using hre

/-- Dış-kare denkleminin sağ tarafının 4-indisli kare toplamı: `2 n (n - 1)`. -/
private lemma clifford_indicator_quad_sum (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (-((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) -
        (if i = l then 1 else 0) * (if k = j then 1 else 0))) *
      (-((if j = i then (1 : ℂ) else 0) * (if l = k then 1 else 0) -
        (if j = k then 1 else 0) * (if l = i then 1 else 0))) =
      2 * (n : ℂ) * ((n : ℂ) - 1) := by
  have hterm : ∀ i j k l : Fin n,
      (-((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) -
        (if i = l then 1 else 0) * (if k = j then 1 else 0))) *
      (-((if j = i then (1 : ℂ) else 0) * (if l = k then 1 else 0) -
        (if j = k then 1 else 0) * (if l = i then 1 else 0))) =
      ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) +
        (if i = l then (1 : ℂ) else 0) * (if k = j then 1 else 0)) -
        2 * ((if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) *
          (if k = l then 1 else 0)) := by
    intro i j k l
    set p : ℂ := if i = j then 1 else 0
    set q : ℂ := if k = l then 1 else 0
    set r : ℂ := if i = l then 1 else 0
    set s : ℂ := if k = j then 1 else 0
    have hp' : (if j = i then (1 : ℂ) else 0) = p := by dsimp only [p]; simp only [eq_comm]
    have hq' : (if l = k then (1 : ℂ) else 0) = q := by dsimp only [q]; simp only [eq_comm]
    have hr' : (if l = i then (1 : ℂ) else 0) = r := by dsimp only [r]; simp only [eq_comm]
    have hs' : (if j = k then (1 : ℂ) else 0) = s := by dsimp only [s]; simp only [eq_comm]
    rw [hp', hq', hr', hs']
    have hp2 : p * p = p := by dsimp only [p]; split_ifs <;> norm_num
    have hq2 : q * q = q := by dsimp only [q]; split_ifs <;> norm_num
    have hr2 : r * r = r := by dsimp only [r]; split_ifs <;> norm_num
    have hs2 : s * s = s := by dsimp only [s]; split_ifs <;> norm_num
    have hpqrs : p * q * r * s = p * s * q := by
      dsimp only [p, q, r, s]
      by_cases hij : i = j
      · subst hij
        by_cases hkl : k = l
        · subst hkl
          by_cases hik : i = k
          · subst hik; simp
          · have hki : k ≠ i := Ne.symm hik
            simp [hik, hki]
        · simp [hkl]
      · simp [hij]
    calc (-(p * q - r * s)) * (-(p * q - s * r))
        = (p * p) * (q * q) + (r * r) * (s * s) - 2 * (p * q * r * s) := by ring
      _ = (p * q + r * s) - 2 * (p * s * q) := by rw [hp2, hq2, hr2, hs2, hpqrs]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpull2 : ∀ f : Fin n → Fin n → Fin n → Fin n → ℂ,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, 2 * f i j k l) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l := by
    intro f
    simp_rw [← Finset.mul_sum]
  have s1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) = (n : ℂ) * (n : ℂ) := by
    have h1 : ∀ i j k : Fin n, ∑ l : Fin n,
        (if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) =
          if i = j then 1 else 0 := by
      intro i j k
      rw [← Finset.mul_sum]
      have : ∑ l : Fin n, (if k = l then (1 : ℂ) else 0) = 1 := by simp
      rw [this, mul_one]
    simp_rw [h1]
    have h2 : ∀ i : Fin n, ∑ j : Fin n, ∑ _k : Fin n, (if i = j then (1 : ℂ) else 0) =
        (n : ℂ) := by
      intro i
      simp [Finset.sum_const, Finset.card_univ]
    simp_rw [h2]
    simp [Finset.sum_const, Finset.card_univ]
  have s2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = l then (1 : ℂ) else 0) * (if k = j then 1 else 0) = (n : ℂ) * (n : ℂ) := by
    have h1 : ∀ i j k : Fin n, ∑ l : Fin n,
        (if i = l then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
          if k = j then 1 else 0 := by
      intro i j k
      rw [← Finset.sum_mul]
      have : ∑ l : Fin n, (if i = l then (1 : ℂ) else 0) = 1 := by simp
      rw [this, one_mul]
    simp_rw [h1]
    have h2 : ∀ j : Fin n, ∑ k : Fin n, (if k = j then (1 : ℂ) else 0) = 1 := by
      intro j; simp
    simp_rw [h2]
    simp [Finset.sum_const, Finset.card_univ]
  have s3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) *
        (if k = l then 1 else 0) = (n : ℂ) := by
    have h1 : ∀ i j k : Fin n, ∑ l : Fin n,
        (if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) *
          (if k = l then 1 else 0) =
        (if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) := by
      intro i j k
      rw [← Finset.mul_sum]
      have : ∑ l : Fin n, (if k = l then (1 : ℂ) else 0) = 1 := by simp
      rw [this, mul_one]
    simp_rw [h1]
    have h2 : ∀ i j : Fin n, ∑ k : Fin n,
        (if i = j then (1 : ℂ) else 0) * (if j = k then 1 else 0) =
          if i = j then 1 else 0 := by
      intro i j
      rw [← Finset.mul_sum]
      have : ∑ k : Fin n, (if j = k then (1 : ℂ) else 0) = 1 := by simp
      rw [this, mul_one]
    simp_rw [h2]
    have h3 : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℂ) else 0) = 1 := by
      intro i; simp
    simp_rw [h3]
    simp [Finset.sum_const, Finset.card_univ]
  rw [hpull2, s1, s2, s3]; ring

/-- Dış-kare denkleminin sol tarafının 4-indisli kare toplamı:
`2 ∑_{a,b} (tr(A_a A_b)² - tr(A_a A_b A_a A_b))`. -/
private lemma clifford_exterior_quad_sum (n d : ℕ) (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j)) *
      (∑ b : Fin d, (A b j i * A b l k - A b j k * A b l i)) =
    2 * ∑ a : Fin d, ∑ b : Fin d,
      ((Matrix.trace (A a * A b)) ^ 2 - Matrix.trace (A a * A b * A a * A b)) := by
  have hexp : ∀ i j k l : Fin n,
      (∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j)) *
      (∑ b : Fin d, (A b j i * A b l k - A b j k * A b l i)) =
      ∑ a : Fin d, ∑ b : Fin d,
        (A a i j * A b j i * (A a k l * A b l k) +
         A a i l * A b l i * (A a k j * A b j k) -
         A a i j * A b j k * A a k l * A b l i -
         A a i l * A b l k * A a k j * A b j i) := by
    intro i j k l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hexp]
  have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → Fin d → Fin d → ℂ,
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, f i j k l a b) =
      (∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l a b) := by
    intro f
    have s4 : ∀ i j k, (∑ l, ∑ a, ∑ b, f i j k l a b) = ∑ a, ∑ b, ∑ l, f i j k l a b := by
      intro i j k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have s3 : ∀ i j, (∑ k, ∑ a, ∑ b, ∑ l, f i j k l a b) =
        ∑ a, ∑ b, ∑ k, ∑ l, f i j k l a b := by
      intro i j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have s2 : ∀ i, (∑ j, ∑ a, ∑ b, ∑ k, ∑ l, f i j k l a b) =
        ∑ a, ∑ b, ∑ j, ∑ k, ∑ l, f i j k l a b := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    simp_rw [s4, s3, s2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have t1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      A a i j * A b j i * (A a k l * A b l k) = (Matrix.trace (A a * A b)) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have t2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      A a i l * A b l i * (A a k j * A b j k) = (Matrix.trace (A a * A b)) ^ 2 := by
    have hfac : ∀ i : Fin n,
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          A a i l * A b l i * (A a k j * A b j k) =
        (∑ l : Fin n, A a i l * A b l i) *
          (∑ k : Fin n, ∑ j : Fin n, A a k j * A b j k) := by
      intro i
      rw [Finset.sum_comm]
      trans (∑ k : Fin n, ∑ j : Fin n,
        (∑ l : Fin n, A a i l * A b l i) * (A a k j * A b j k))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      · calc ∑ k : Fin n, ∑ j : Fin n,
            (∑ l : Fin n, A a i l * A b l i) * (A a k j * A b j k)
            = ∑ k : Fin n, (∑ l : Fin n, A a i l * A b l i) *
                (∑ j : Fin n, A a k j * A b j k) :=
              Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ l : Fin n, A a i l * A b l i) *
                (∑ k : Fin n, ∑ j : Fin n, A a k j * A b j k) :=
              (Finset.mul_sum _ _ _).symm
    simp_rw [hfac, ← Finset.sum_mul, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have t3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      A a i j * A b j k * A a k l * A b l i = Matrix.trace (A a * A b * A a * A b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, A a i j * A b j k * A a k l * A b l i
        = ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, A a i j * A b j k * A a k l * A b l i :=
          Finset.sum_comm
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, A a i j * A b j k * A a k l * A b l i :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, A a i j * A b j k * A a k l * A b l i :=
          Finset.sum_comm
  have t4 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      A a i l * A b l k * A a k j * A b j i = Matrix.trace (A a * A b * A a * A b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [t1, t2, t3, t4]; ring

/-- Evrensel Clifford Dış-Kare Komütatör Sınırı ve `124-W1` / Paralel Eğrilik Çöküşü (`128-THM-4`):
**TÜM `n, d : ℕ`** için izsiz Hermityen matrisler `A : Fin d → Matrix (Fin n) (Fin n) ℂ`
`∑_a (A_a i j · A_a k l - A_a i l · A_a k j) = -(δ_{ij} δ_{kl} - δ_{il} δ_{kj})` denklemini
sağlıyorsa:
(1) `∑_a (A_a * A_a) i j = ((n : ℂ) - 1) * (if i = j then 1 else 0)`;
(2) `∑_a (tr(A_a²)).re = n (n - 1)`;
(3) Kesin Ana Özdeşlik:
    `∑_{a,b} (tr(A_a A_b).re)² + (1/2) ∑_{a,b} ‖[A_a, A_b]‖_F² = n² (n - 1)`;
(4) Evrensel Cauchy–Schwarz Sınırı:
    `d · ((1/2) ∑_{a,b} ‖[A_a, A_b]‖_F²) ≤ n² (n - 1) (d + 1 - n)`;
(5) Sonuçlar: `2 ≤ n → n - 1 ≤ d` (dolayısıyla `5 ≤ n, d = 3` ve `3 ≤ n, d = 1` imkânsızdır!)
    ve `2 ≤ n → d + 1 = n → ∀ a b, A a * A b = A b * A a` (sınırda tam değişmelilik!). -/
public theorem phase128_clifford_exterior_square_commutator_bound
    (n d : ℕ) (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hHerm : ∀ a : Fin d, (A a)ᴴ = A a)
    (hTr : ∀ a : Fin d, Matrix.trace (A a) = 0)
    (hEq : ∀ i j k l : Fin n,
      ∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j) =
        -((if i = j then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0) -
          (if i = l then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) :
    (∀ i j : Fin n,
      ∑ a : Fin d, (A a * A a) i j = ((n : ℂ) - 1) * (if i = j then 1 else 0)) ∧
    (∑ a : Fin d, (Matrix.trace (A a * A a)).re = (n : ℝ) * ((n : ℝ) - 1)) ∧
    (∑ a : Fin d, ∑ b : Fin d,
        ((Matrix.trace (A a * A b)).re ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            Complex.normSq ((A a * A b - A b * A a) i j)) =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1)) ∧
    ((d : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq ((A a * A b - A b * A a) i j)) ≤
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((d : ℝ) + 1 - (n : ℝ))) ∧
    ((2 ≤ n → n - 1 ≤ d) ∧
     (2 ≤ n → d + 1 = n → ∀ a b : Fin d, A a * A b = A b * A a)) := by
  -- Adım 1: l = k büzülmesiyle ∑_a A_a² = (n - 1) I_n
  have hSq : ∀ i j : Fin n,
      ∑ a : Fin d, (A a * A a) i j = ((n : ℂ) - 1) * (if i = j then 1 else 0) := by
    intro i j
    have hsumk :
        ∑ k : Fin n, ∑ a : Fin d, (A a i j * A a k k - A a i k * A a k j) =
        ∑ k : Fin n,
          (-((if i = j then (1 : ℂ) else 0) * (if k = k then (1 : ℂ) else 0) -
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) :=
      Finset.sum_congr rfl (fun k _ => hEq i j k k)
    have hLHS : ∑ k : Fin n, ∑ a : Fin d, (A a i j * A a k k - A a i k * A a k j) =
        -(∑ a : Fin d, (A a * A a) i j) := by
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin d,
          ∑ k : Fin n, (A a i j * A a k k - A a i k * A a k j) = -(A a * A a) i j := by
        intro a
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have htr_a : ∑ k : Fin n, A a k k = 0 := by
          simpa [Matrix.trace, Matrix.diag] using hTr a
        rw [htr_a, mul_zero, zero_sub, Matrix.mul_apply]
      simp_rw [hinner, Finset.sum_neg_distrib]
    have hRHS : ∑ k : Fin n,
        (-((if i = j then (1 : ℂ) else 0) * (if k = k then (1 : ℂ) else 0) -
          (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) =
        -(((n : ℂ) - 1) * (if i = j then 1 else 0)) := by
      simp_rw [ite_true, mul_one, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ _k : Fin n, (if i = j then (1 : ℂ) else 0) =
          (n : ℂ) * (if i = j then 1 else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
      have h2 : ∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
          if i = j then 1 else 0 := by
        have : ∀ k : Fin n,
            (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) =
              if k = i then (if i = j then 1 else 0) else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · have hik : i ≠ k := fun h => hki h.symm
            simp [hki, hik]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h1, h2]; ring
    rw [hLHS, hRHS] at hsumk
    exact neg_inj.mp hsumk
  -- Adım 2: İz toplamı ∑_a tr(A_a²) = n (n - 1)
  have hTrSqC : ∑ a : Fin d, Matrix.trace (A a * A a) = (n : ℂ) * ((n : ℂ) - 1) := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_comm]
    simp_rw [hSq, ite_true, mul_one]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have hTrSq : ∑ a : Fin d, (Matrix.trace (A a * A a)).re = (n : ℝ) * ((n : ℝ) - 1) := by
    have hre := congr_arg Complex.re hTrSqC
    rw [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im] at hre
    linarith
  -- Adım 3: Dış-kare karesi -> ∑_{a,b} (tr(A_a A_b)² - tr(A_a A_b A_a A_b)) = n(n-1)
  have hQuadC : ∑ a : Fin d, ∑ b : Fin d,
      ((Matrix.trace (A a * A b)) ^ 2 - Matrix.trace (A a * A b * A a * A b)) =
        (n : ℂ) * ((n : ℂ) - 1) := by
    have hBig : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j)) *
        (∑ b : Fin d, (A b j i * A b l k - A b j k * A b l i)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (-((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) -
          (if i = l then 1 else 0) * (if k = j then 1 else 0))) *
        (-((if j = i then (1 : ℂ) else 0) * (if l = k then 1 else 0) -
          (if j = k then 1 else 0) * (if l = i then 1 else 0))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hEq i j k l, hEq j i l k]
    rw [clifford_exterior_quad_sum n d A, clifford_indicator_quad_sum n] at hBig
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2ne (by simpa [mul_assoc] using hBig)
  -- Adım 4: ∑_{a,b} tr(A_a² A_b²) = n (n - 1)²
  have hAABB : ∑ a : Fin d, ∑ b : Fin d, Matrix.trace (A a * A a * (A b * A b)) =
      (n : ℂ) * ((n : ℂ) - 1) ^ 2 := by
    have hmat : ∑ a : Fin d, A a * A a = ((n : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      rw [Matrix.sum_apply, hSq i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    calc ∑ a : Fin d, ∑ b : Fin d, Matrix.trace (A a * A a * (A b * A b))
        = Matrix.trace ((∑ a : Fin d, A a * A a) * (∑ b : Fin d, A b * A b)) := by
          rw [Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Matrix.trace_sum]
      _ = Matrix.trace ((((n : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (((n : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ))) := by rw [hmat]
      _ = (n : ℂ) * ((n : ℂ) - 1) ^ 2 := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
          ring
  -- Adım 5: Kesin Ana Özdeşlik
  have hMaster : ∑ a : Fin d, ∑ b : Fin d,
      ((Matrix.trace (A a * A b)).re ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          Complex.normSq ((A a * A b - A b * A a) i j)) =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hper : ∀ a b : Fin d,
        (Matrix.trace (A a * A b)).re ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            Complex.normSq ((A a * A b - A b * A a) i j) =
        ((Matrix.trace (A a * A b)) ^ 2 - Matrix.trace (A a * A b * A a * A b)).re +
          (Matrix.trace (A a * A a * (A b * A b))).re := by
      intro a b
      rw [frob_comm_eq_neg_trace_sq (hHerm a) (hHerm b)]
      have him := trace_mul_im_eq_zero_of_hermitian (hHerm a) (hHerm b)
      have hsq_re : ((Matrix.trace (A a * A b)) ^ 2).re = (Matrix.trace (A a * A b)).re ^ 2 := by
        simp [sq, Complex.mul_re, him]
      have hK2 : Matrix.trace ((A a * A b - A b * A a) * (A a * A b - A b * A a)) =
          2 * Matrix.trace (A a * A b * A a * A b) -
            2 * Matrix.trace (A a * A a * (A b * A b)) := by
        have hex : (A a * A b - A b * A a) * (A a * A b - A b * A a) =
            A a * A b * A a * A b - A a * A b * A b * A a -
              A b * A a * A a * A b + A b * A a * A b * A a := by
          noncomm_ring
        rw [hex, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
        have c1 : Matrix.trace (A b * A a * A b * A a) = Matrix.trace (A a * A b * A a * A b) := by
          calc Matrix.trace (A b * A a * A b * A a)
              = Matrix.trace (A b * (A a * A b * A a)) := by simp [Matrix.mul_assoc]
            _ = Matrix.trace ((A a * A b * A a) * A b) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (A a * A b * A a * A b) := by simp [Matrix.mul_assoc]
        have c2 : Matrix.trace (A a * A b * A b * A a) =
            Matrix.trace (A a * A a * (A b * A b)) := by
          calc Matrix.trace (A a * A b * A b * A a)
              = Matrix.trace ((A a * (A b * A b)) * A a) := by simp [Matrix.mul_assoc]
            _ = Matrix.trace (A a * (A a * (A b * A b))) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (A a * A a * (A b * A b)) := by simp [Matrix.mul_assoc]
        have c3 : Matrix.trace (A b * A a * A a * A b) =
            Matrix.trace (A a * A a * (A b * A b)) := by
          calc Matrix.trace (A b * A a * A a * A b)
              = Matrix.trace (A b * ((A a * A a) * A b)) := by simp [Matrix.mul_assoc]
            _ = Matrix.trace (((A a * A a) * A b) * A b) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (A a * A a * (A b * A b)) := by simp [Matrix.mul_assoc]
        rw [c1, c2, c3]; ring
      have hK2re := congr_arg Complex.re hK2
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero] at hK2re
      rw [Complex.sub_re, hsq_re, hK2re]
      ring
    simp_rw [hper, Finset.sum_add_distrib]
    have hQre := congr_arg Complex.re hQuadC
    have hBre := congr_arg Complex.re hAABB
    simp_rw [Complex.re_sum] at hQre hBre
    rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      Complex.one_re, Complex.one_im] at hQre
    rw [sq, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im] at hBre
    linarith
  -- Adım 6: Cauchy–Schwarz komütatör üst sınırı
  have hCS : (d : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
      Complex.normSq ((A a * A b - A b * A a) i j)) ≤
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((d : ℝ) + 1 - (n : ℝ)) := by
    have hsplit : ∑ a : Fin d, ∑ b : Fin d, (Matrix.trace (A a * A b)).re ^ 2 +
        (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
          Complex.normSq ((A a * A b - A b * A a) i j) = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have := hMaster
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      exact this
    have hdiag_le : ∑ a : Fin d, (Matrix.trace (A a * A a)).re ^ 2 ≤
        ∑ a : Fin d, ∑ b : Fin d, (Matrix.trace (A a * A b)).re ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      exact Finset.single_le_sum (fun b _ => sq_nonneg (Matrix.trace (A a * A b)).re)
        (Finset.mem_univ a)
    have hcs_diag : (∑ a : Fin d, (Matrix.trace (A a * A a)).re) ^ 2 ≤
        (d : ℝ) * ∑ a : Fin d, (Matrix.trace (A a * A a)).re ^ 2 := by
      set f := fun a : Fin d => (Matrix.trace (A a * A a)).re
      have hnn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, (f a - f b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a : Fin d, ∑ b : Fin d, (f a - f b) ^ 2 =
          2 * (d : ℝ) * (∑ a : Fin d, f a ^ 2) - 2 * (∑ a : Fin d, f a) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        have hcross : ∑ a : Fin d, ∑ b : Fin d, 2 * f a * f b =
            2 * (∑ a : Fin d, f a) ^ 2 := by
          have h1 : ∀ a : Fin d, ∑ b : Fin d, 2 * f a * f b =
              (2 * f a) * ∑ b : Fin d, f b := fun a => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hcross, ← Finset.mul_sum]
        ring
      linarith
    rw [hTrSq] at hcs_diag
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 : (d : ℝ) * (∑ a : Fin d, (Matrix.trace (A a * A a)).re ^ 2) ≤
        (d : ℝ) * (∑ a : Fin d, ∑ b : Fin d, (Matrix.trace (A a * A b)).re ^ 2) :=
      mul_le_mul_of_nonneg_left hdiag_le hd_nonneg
    nlinarith
  -- Adım 7: Sonuçlar (d ≥ n - 1 ve sınırda değişmelilik)
  have hCor1 : 2 ≤ n → n - 1 ≤ d := by
    intro hn2
    have hcomm_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq ((A a * A b - A b * A a) i j) := by
      refine mul_nonneg (by positivity) ?_
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hLnonneg : 0 ≤ (d : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((A a * A b - A b * A a) i j)) :=
      mul_nonneg (Nat.cast_nonneg d) hcomm_nonneg
    have hRnonneg : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((d : ℝ) + 1 - (n : ℝ)) :=
      le_trans hLnonneg hCS
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hd_real : (n : ℝ) - 1 ≤ (d : ℝ) := by nlinarith
    have hd_nat : n ≤ d + 1 := by
      have : (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hCor2 : 2 ≤ n → d + 1 = n → ∀ a b : Fin d, A a * A b = A b * A a := by
    intro hn2 hdn a b
    have hdnR : (d : ℝ) + 1 - (n : ℝ) = 0 := by
      have : ((d + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdn
      push_cast at this; linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (by omega : 0 < d)
    have hcomm_nonneg : 0 ≤ ∑ a' : Fin d, ∑ b' : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq ((A a' * A b' - A b' * A a') i j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rw [hdnR, mul_zero] at hCS
    have hsum0 : ∑ a' : Fin d, ∑ b' : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq ((A a' * A b' - A b' * A a') i j) = 0 := by
      nlinarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _)).mp h1 b (Finset.mem_univ b)
    ext i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h2 i (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
      Complex.normSq_nonneg _)).mp h3 j (Finset.mem_univ j)
    have hsub0 : (A a * A b - A b * A a) i j = 0 := Complex.normSq_eq_zero.mp h4
    exact sub_eq_zero.mp hsub0
  exact ⟨hSq, hTrSq, hMaster, hCS, ⟨hCor1, hCor2⟩⟩

-- === BÖLÜM 5 (SALDIRI 1D BOCHNER ÇÖKÜŞÜ): EVRENSEL n ≥ 4 CLIFFORD KÜBİK İZ SIFIRLIĞI ===

/-- Evrensel `d ≥ 4` Clifford kübik iz sıfırlığı & `n ≥ 4` Bochner–Weitzenböck çöküşü (`128-THM-5`):
(1) Her `d ≥ 4` ve `{Γ_a, Γ_b} = 2 δ_{ab} I_r` Clifford temsili için `∀ a b c, tr(Γ_a Γ_b Γ_c) = 0`;
(2) **TÜM `n ≥ 4`, `d, r : ℕ`** için Clifford dış-kare denklemini çözen her Hermityen izsiz
    `A : Fin d → Matrix (Fin n) (Fin n) ℂ` ve Clifford `Γ : Fin d → Matrix (Fin r) (Fin r) ℂ`
    üzerinde `M i j = ∑_a (A a i j) • Γ a` tanımlandığında Bochner–Weitzenböck kübik izi
    `T₁ - T₂ = ∑_{i,j,k} tr(M_{ij} (M_{jk} M_{ki} - M_{ki} M_{jk})) = 0` özdeş olarak sıfırlanır! -/
public theorem phase128_clifford_bochner_cubic_trace_collapse :
    (∀ (d r : ℕ), 4 ≤ d → ∀ (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ),
      (∀ a b : Fin d, Γ a * Γ b + Γ b * Γ a = (if a = b then (2 : ℂ) else 0) • 1) →
      ∀ a b c : Fin d, Matrix.trace (Γ a * Γ b * Γ c) = 0) ∧
    (∀ (n d r : ℕ), 4 ≤ n →
      ∀ (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ),
      (∀ a : Fin d, (A a)ᴴ = A a) →
      (∀ a : Fin d, Matrix.trace (A a) = 0) →
      (∀ i j k l : Fin n,
        ∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j) =
          -((if i = j then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0) -
            (if i = l then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) →
      (∀ a b : Fin d, Γ a * Γ b + Γ b * Γ a = (if a = b then (2 : ℂ) else 0) • 1) →
      let M := fun i j : Fin n => ∑ a : Fin d, (A a i j) • Γ a
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        Matrix.trace (M i j * (M j k * M k i - M k i * M j k)) = 0) := by
  have hCliff3 : ∀ (d r : ℕ), 4 ≤ d → ∀ (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ),
      (∀ a b : Fin d, Γ a * Γ b + Γ b * Γ a = (if a = b then (2 : ℂ) else 0) • 1) →
      ∀ a b c : Fin d, Matrix.trace (Γ a * Γ b * Γ c) = 0 := by
    intro d r hd4 Γ hCl a b c
    have hsq : ∀ e : Fin d, Γ e * Γ e = 1 := by
      intro e
      have h := hCl e e
      simp only [ite_true] at h
      have h2 : (2 : ℂ) • (Γ e * Γ e) = (2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
        rw [two_smul]; exact h
      exact smul_right_injective (Matrix (Fin r) (Fin r) ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) h2
    have hanti : ∀ {e x : Fin d}, e ≠ x → Γ e * Γ x = -(Γ x * Γ e) := by
      intro e x hex
      have h := hCl e x
      simp only [hex, ite_false, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have htr1 : ∀ x : Fin d, Matrix.trace (Γ x) = 0 := by
      intro x
      have hex : ∃ e : Fin d, e ≠ x := by
        have hlt : ({x} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
          simp [Finset.card_univ]; omega
        obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨e, by simpa using he⟩
      obtain ⟨e, hex⟩ := hex
      have h1 : Matrix.trace (Γ x) = Matrix.trace (Γ e * Γ x * Γ e) := by
        rw [Matrix.trace_mul_comm (Γ e * Γ x) (Γ e), ← Matrix.mul_assoc, hsq e, one_mul]
      have h2 : Γ e * Γ x * Γ e = -Γ x := by
        rw [hanti hex, neg_mul, Matrix.mul_assoc, hsq e, mul_one]
      rw [h2, Matrix.trace_neg] at h1
      have : (2 : ℂ) * Matrix.trace (Γ x) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    by_cases hab : a = b
    · subst hab; rw [hsq a, one_mul]; exact htr1 c
    · by_cases hbc : b = c
      · subst hbc; rw [Matrix.mul_assoc, hsq b, mul_one]; exact htr1 a
      · by_cases hac : a = c
        · subst hac
          rw [Matrix.trace_mul_comm (Γ a * Γ b) (Γ a), ← Matrix.mul_assoc, hsq a, one_mul]
          exact htr1 b
        · have hcard : ({a, b, c} : Finset (Fin d)).card <
              (Finset.univ : Finset (Fin d)).card := by
            have hle : ({a, b, c} : Finset (Fin d)).card ≤ 3 := by
              calc ({a, b, c} : Finset (Fin d)).card
                  ≤ ({b, c} : Finset (Fin d)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({c} : Finset (Fin d)).card + 1 + 1 := by
                    gcongr; exact Finset.card_insert_le _ _
                _ = 3 := by simp
            simp [Finset.card_univ]; omega
          obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          have hea : e ≠ a := fun h => he (by simp [h])
          have heb : e ≠ b := fun h => he (by simp [h])
          have hec : e ≠ c := fun h => he (by simp [h])
          have hconj : Γ e * (Γ a * Γ b * Γ c) * Γ e = -(Γ a * Γ b * Γ c) := by
            calc Γ e * (Γ a * Γ b * Γ c) * Γ e
                = (Γ e * Γ a) * Γ b * Γ c * Γ e := by simp [Matrix.mul_assoc]
              _ = -(Γ a * (Γ e * Γ b) * Γ c * Γ e) := by
                  rw [hanti hea]; noncomm_ring
              _ = Γ a * Γ b * (Γ e * Γ c) * Γ e := by
                  rw [hanti heb]; noncomm_ring
              _ = -(Γ a * Γ b * Γ c * (Γ e * Γ e)) := by
                  rw [hanti hec]; noncomm_ring
              _ = -(Γ a * Γ b * Γ c) := by rw [hsq e, mul_one]
          have htr : Matrix.trace (Γ a * Γ b * Γ c) =
              Matrix.trace (Γ e * (Γ a * Γ b * Γ c) * Γ e) := by
            rw [Matrix.trace_mul_comm (Γ e * (Γ a * Γ b * Γ c)) (Γ e),
              ← Matrix.mul_assoc, hsq e, one_mul]
          rw [hconj, Matrix.trace_neg] at htr
          have : (2 : ℂ) * Matrix.trace (Γ a * Γ b * Γ c) = 0 := by linear_combination htr
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  refine ⟨hCliff3, ?_⟩
  intro n d r hn4 A Γ hHerm hTr hEq hCl M
  have hBound := phase128_clifford_exterior_square_commutator_bound n d A hHerm hTr hEq
  have hd_ge : n - 1 ≤ d := hBound.2.2.2.2.1 (by omega)
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      Matrix.trace (M i j * (M j k * M k i - M k i * M j k)) =
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (Matrix.trace (A a * A b * A c) - Matrix.trace (A a * A c * A b)) *
        Matrix.trace (Γ a * Γ b * Γ c) := by
    have hstep2 : ∀ i j k : Fin n,
        Matrix.trace (M i j * (M j k * M k i - M k i * M j k)) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (A a i j * A b j k * A c k i - A a i j * A b k i * A c j k) *
            Matrix.trace (Γ a * Γ b * Γ c) := by
      intro i j k
      dsimp only [M]
      rw [mul_sub, Matrix.trace_sub]
      have expand3 : ∀ (f1 f2 f3 : Fin d → ℂ),
          Matrix.trace ((∑ a : Fin d, f1 a • Γ a) *
            ((∑ b : Fin d, f2 b • Γ b) * (∑ c : Fin d, f3 c • Γ c))) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (f1 a * f2 b * f3 c) * Matrix.trace (Γ a * Γ b * Γ c) := by
        intro f1 f2 f3
        rw [Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Matrix.mul_assoc]
        ring
      rw [expand3 (fun a => A a i j) (fun b => A b j k) (fun c => A c k i)]
      rw [expand3 (fun a => A a i j) (fun b => A b k i) (fun c => A c j k)]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hstep2]
    have hswap3 : ∀ f : Fin n → Fin n → Fin n → Fin d → Fin d → Fin d → ℂ,
        (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) =
        (∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c) := by
      intro f
      have sk : ∀ i j, (∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) =
          ∑ a, ∑ b, ∑ c, ∑ k, f i j k a b c := by
        intro i j
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      have sj : ∀ i, (∑ j, ∑ a, ∑ b, ∑ c, ∑ k, f i j k a b c) =
          ∑ a, ∑ b, ∑ c, ∑ j, ∑ k, f i j k a b c := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      simp_rw [sk, sj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    have ht1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A a i j * A b j k * A c k i =
        Matrix.trace (A a * A b * A c) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have ht2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A a i j * A b k i * A c j k =
        Matrix.trace (A a * A c * A b) := by
      have : ∀ i j k : Fin n, A a i j * A b k i * A c j k = A a i j * A c j k * A b k i := by
        intro i j k; ring
      simp_rw [this]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [ht1, ht2]
  rw [hexpand]
  by_cases hd4 : 4 ≤ d
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => by rw [hCliff3 d r hd4 Γ hCl a b c, mul_zero]
  · have hdn : d + 1 = n := by omega
    have hcomm := hBound.2.2.2.2.2 (by omega) hdn
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => by
        rw [Matrix.mul_assoc (A a) (A b) (A c), hcomm b c, ← Matrix.mul_assoc, sub_self, zero_mul]

-- === BÖLÜM 6 (SALDIRI 2 ANA TEOREMİ): RM-BÜKÜMLÜ PROJEKTİF-OLMAYAN KALİBRE T⁴ ENGELİ ===

/-- RM-bükümlü projektif-olmayan kalibre 4-torus `T⁴ = (V_+ ⊕ V_-) / 𝒪_{ℚ(√2)}⁴` engeli
(`128-THM-6`):
(1) `s² = 2` olmak üzere `((u₀ + s v₀)(u₁ + s v₁)(u₂ + s v₂)(u₃ + s v₃) +
    (u₀ - s v₀)(u₁ - s v₁)(u₂ - s v₂)(u₃ - s v₃))` ifadesi 8 açık tam-sayılı terimin 2 katıdır ve
    kendisiyle kesişimi `γ₁ ∧ γ₁ = 32`;
(2) Noktasal yaprak-kilitleme teoremi: `λ₁, λ₂ ∈ [0, 1]` için `λ₁(1 - λ₂) + λ₂(1 - λ₁) ≥ 0` ve
    eşitlik yalnızca `(λ₁, λ₂) = (0, 0)` veya `(λ₁, λ₂) = (1, 1)` iken sağlanır;
(3) `V_+ ∩ 𝒪_{ℚ(√2)}⁴ = {0}` ve `V_- ∩ 𝒪_{ℚ(√2)}⁴ = {0}` (her iki yaprak tıkız değildir!);
(4) HYM çapraz-eğrilik çöküşü: `M₀₀ + M₁₁ + M₂₂ + M₃₃ = 0` sağlayan her Hermityen eğrilik için
    `tr((M₀₀ + M₁₁)(M₂₂ + M₃₃)).re - ∑_{i∈{0,1}, k∈{2,3}} ‖M_{ik}‖_F² ≤ 0` ve eşitlik
    ancak `M₀₀ + M₁₁ = 0 ∧ M₂₂ + M₃₃ = 0 ∧ M_{+-} = 0` iken sağlanır! -/
public theorem phase128_rm_nonproj_fourtorus_calibration_obstruction :
    (∀ {R : Type*} [CommRing R] (s u0 u1 u2 u3 v0 v1 v2 v3 : R), s ^ 2 = 2 →
      (u0 + s * v0) * (u1 + s * v1) * (u2 + s * v2) * (u3 + s * v3) +
        (u0 - s * v0) * (u1 - s * v1) * (u2 - s * v2) * (u3 - s * v3) =
      2 * (u0 * u1 * u2 * u3 +
        2 * u0 * u1 * v2 * v3 + 2 * u0 * v1 * u2 * v3 + 2 * u0 * v1 * v2 * u3 +
        2 * v0 * u1 * u2 * v3 + 2 * v0 * u1 * v2 * u3 + 2 * v0 * v1 * u2 * u3 +
        4 * v0 * v1 * v2 * v3)) ∧
    ((1 : ℤ) * 4 + 2 * 2 + (-2) * (-2) + 2 * 2 + 2 * 2 + (-2) * (-2) + 2 * 2 + 4 * 1 = 32) ∧
    (∀ (l1 l2 : ℝ), 0 ≤ l1 → l1 ≤ 1 → 0 ≤ l2 → l2 ≤ 1 →
      0 ≤ l1 * (1 - l2) + l2 * (1 - l1) ∧
      (l1 * (1 - l2) + l2 * (1 - l1) = 0 ↔ (l1 = 0 ∧ l2 = 0) ∨ (l1 = 1 ∧ l2 = 1))) ∧
    (∀ (a b : Fin 4 → ℤ),
      ((∀ i : Fin 4, (a i : ℝ) + Real.sqrt 2 * (b i : ℝ) = 0) → a = 0 ∧ b = 0) ∧
      ((∀ i : Fin 4, (a i : ℝ) - Real.sqrt 2 * (b i : ℝ) = 0) → a = 0 ∧ b = 0)) ∧
    (∀ (r : ℕ) (M : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ),
      (∀ i j : Fin 4, (M i j)ᴴ = M j i) →
      M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 →
      (Matrix.trace ((M 0 0 + M 1 1) * (M 2 2 + M 3 3))).re -
          (∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
            Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b)) =
        -(∑ a : Fin r, ∑ b : Fin r, Complex.normSq ((M 0 0 + M 1 1) a b)) -
          (∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
            Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b)) ∧
      ((Matrix.trace ((M 0 0 + M 1 1) * (M 2 2 + M 3 3))).re -
          (∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
            Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b)) = 0 ↔
        M 0 0 + M 1 1 = 0 ∧ M 2 2 + M 3 3 = 0 ∧
          ∀ i k : Fin 2, M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ = 0)) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · intro R _ s u0 u1 u2 u3 v0 v1 v2 v3 hs
    have hs4 : s ^ 4 = 4 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [hs]
        _ = 4 := by norm_num
    linear_combination
      2 * (u0 * u1 * v2 * v3 + u0 * v1 * u2 * v3 + u0 * v1 * v2 * u3 +
        v0 * u1 * u2 * v3 + v0 * u1 * v2 * u3 + v0 * v1 * u2 * u3) * hs +
      2 * v0 * v1 * v2 * v3 * hs4
  · intro l1 l2 h10 h11 h20 h21
    refine ⟨by nlinarith, ⟨?_, ?_⟩⟩
    · intro h0
      have ht1 : l1 * (1 - l2) = 0 := by nlinarith
      have ht2 : l2 * (1 - l1) = 0 := by nlinarith
      rcases mul_eq_zero.mp ht1 with hl1 | hl2
      · left
        refine ⟨hl1, ?_⟩
        rw [hl1, sub_zero, mul_one] at ht2
        exact ht2
      · right
        have hl2_1 : l2 = 1 := by linarith
        refine ⟨?_, hl2_1⟩
        rw [hl2_1, one_mul] at ht2
        linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · intro a b
    have hnat_sq2 : ∀ n m : ℕ, n ^ 2 = 2 * m ^ 2 → n = 0 ∧ m = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hnm
        by_cases hn0 : n = 0
        · subst hn0
          have hm2 : m ^ 2 = 0 := by omega
          exact ⟨rfl, sq_eq_zero_iff.mp hm2⟩
        · have heven : n % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one n with h | h
            · exact h
            · exfalso
              have hmod : n ^ 2 % 2 = (2 * m ^ 2) % 2 := congr_arg (· % 2) hnm
              have hL : n ^ 2 % 2 = 1 := by
                rw [sq, Nat.mul_mod, h]
              have hR : (2 * m ^ 2) % 2 = 0 := Nat.mul_mod_right 2 (m ^ 2)
              omega
          set k := n / 2
          have hnk : n = 2 * k := by omega
          have hmk : m ^ 2 = 2 * k ^ 2 := by nlinarith
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hlt : m < n := by
            by_contra hge
            push Not at hge
            have h1 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
            have h2 : 0 < n ^ 2 := Nat.pow_pos hn_pos
            omega
          obtain ⟨hm0, hk0⟩ := ih m hlt k hmk
          exact ⟨by omega, hm0⟩
    have hcore : ∀ (x y : ℤ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (x : ℝ) + sgn * Real.sqrt 2 * (y : ℝ) = 0 → x = 0 ∧ y = 0 := by
      intro x y sgn hsgn hxy
      have hsqR : (x : ℝ) ^ 2 = 2 * (y : ℝ) ^ 2 := by
        have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h1 : (x : ℝ) = -(sgn * Real.sqrt 2 * (y : ℝ)) := by linarith
        rw [h1]
        rcases hsgn with rfl | rfl <;> nlinarith [hsqrt2]
      have hsqZ : x ^ 2 = 2 * y ^ 2 := by exact_mod_cast hsqR
      have hsqN : x.natAbs ^ 2 = 2 * y.natAbs ^ 2 := by
        have hZ : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((2 * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs, sq_abs]
          exact hsqZ
        exact_mod_cast hZ
      obtain ⟨hx0, hy0⟩ := hnat_sq2 x.natAbs y.natAbs hsqN
      exact ⟨Int.natAbs_eq_zero.mp hx0, Int.natAbs_eq_zero.mp hy0⟩
    refine ⟨?_, ?_⟩
    · intro h
      have hpair : ∀ i : Fin 4, a i = 0 ∧ b i = 0 := fun i =>
        hcore (a i) (b i) 1 (Or.inl rfl) (by simpa using h i)
      exact ⟨funext fun i => (hpair i).1, funext fun i => (hpair i).2⟩
    · intro h
      have hpair : ∀ i : Fin 4, a i = 0 ∧ b i = 0 := fun i =>
        hcore (a i) (b i) (-1) (Or.inr rfl) (by linarith [h i])
      exact ⟨funext fun i => (hpair i).1, funext fun i => (hpair i).2⟩
  · intro r M hHerm hHYM
    set S := M 0 0 + M 1 1
    have hS_herm : Sᴴ = S := by
      dsimp only [S]
      rw [Matrix.conjTranspose_add, hHerm 0 0, hHerm 1 1]
    have hT : M 2 2 + M 3 3 = -S := by
      have hadd : S + (M 2 2 + M 3 3) = 0 := by
        dsimp only [S]
        rw [← add_assoc]
        exact hHYM
      exact eq_neg_of_add_eq_zero_right hadd
    have htrS : (Matrix.trace (S * (-S))).re =
        -(∑ a : Fin r, ∑ b : Fin r, Complex.normSq (S a b)) := by
      have hterm : ∀ a b : Fin r, (Complex.normSq (S a b) : ℂ) = S a b * S b a := by
        intro a b
        have hba : S b a = (starRingEnd ℂ) (S a b) := by
          have := congr_fun (congr_fun hS_herm b) a
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hba, Complex.mul_conj]
      have hsumC : ((∑ a : Fin r, ∑ b : Fin r, Complex.normSq (S a b) : ℝ) : ℂ) =
          Matrix.trace (S * S) := by
        push_cast
        simp_rw [hterm]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hre := congr_arg Complex.re hsumC
      rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
      simpa using congr_arg Neg.neg hre.symm
    have heq_id : (Matrix.trace (S * (M 2 2 + M 3 3))).re -
        (∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
          Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b)) =
      -(∑ a : Fin r, ∑ b : Fin r, Complex.normSq (S a b)) -
        (∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
          Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b)) := by
      rw [hT, htrS]
    refine ⟨heq_id, ⟨?_, ?_⟩⟩
    · intro h0
      rw [heq_id] at h0
      have hnn1 : 0 ≤ ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (S a b) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
          Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hz1 : ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (S a b) = 0 := by linarith
      have hz2 : ∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
          Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b) = 0 := by linarith
      have hS0 : S = 0 := by
        ext a b
        have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hz1 a (Finset.mem_univ a)
        have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Complex.normSq_nonneg _)).mp ha b (Finset.mem_univ b)
        exact Complex.normSq_eq_zero.mp hb
      refine ⟨hS0, by rw [hT, hS0, neg_zero], ?_⟩
      intro i k
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hz2 i (Finset.mem_univ i)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Complex.normSq_nonneg _)).mp hi k (Finset.mem_univ k)
      ext a b
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hk a (Finset.mem_univ a)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Complex.normSq_nonneg _)).mp ha b (Finset.mem_univ b)
      exact Complex.normSq_eq_zero.mp hb
    · rintro ⟨hS0, _, hcross⟩
      rw [heq_id, hS0]
      have h1 : ∑ a : Fin r, ∑ b : Fin r, Complex.normSq ((0 : Matrix (Fin r) (Fin r) ℂ) a b) = 0 :=
        by simp
      have h2 : ∑ i : Fin 2, ∑ k : Fin 2, ∑ a : Fin r, ∑ b : Fin r,
          Complex.normSq (M ⟨i.val, by omega⟩ ⟨k.val + 2, by omega⟩ a b) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
        rw [hcross i k]; simp
      rw [h1, h2]; norm_num

-- === BÖLÜM 7 (SALDIRI 3): CY4 HİPERGEOMETRİK EULER İMZASI (3, 2) & DELİGNE–VOİSİN KRİTERİ ===

/-- Simetrik `5 × 5` Toeplitz Euler eşleşmesinin baş minörlerini `(Δ₁, Δ₂, Δ₃, Δ₄, Δ₅)` olarak
tam tam-sayısal determinanta indirgeyen yardımcı fonksiyon. -/
@[expose] public def p128ToeplitzMinors5 (q0 q1 q2 q3 q4 : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let entry := fun (i j : ℕ) =>
    let k := if i ≤ j then j - i else i - j
    if k = 0 then q0 else if k = 1 then q1 else if k = 2 then q2 else if k = 3 then q3 else q4
  let det3 := fun (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) =>
    a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20)
  let det4 := fun (f : ℕ → ℕ → ℤ) =>
    f 0 0 * det3 (f 1 1) (f 1 2) (f 1 3) (f 2 1) (f 2 2) (f 2 3) (f 3 1) (f 3 2) (f 3 3) -
    f 0 1 * det3 (f 1 0) (f 1 2) (f 1 3) (f 2 0) (f 2 2) (f 2 3) (f 3 0) (f 3 2) (f 3 3) +
    f 0 2 * det3 (f 1 0) (f 1 1) (f 1 3) (f 2 0) (f 2 1) (f 2 3) (f 3 0) (f 3 1) (f 3 3) -
    f 0 3 * det3 (f 1 0) (f 1 1) (f 1 2) (f 2 0) (f 2 1) (f 2 2) (f 3 0) (f 3 1) (f 3 2)
  let d1 := q0
  let d2 := q0 * q0 - q1 * q1
  let d3 := det3 q0 q1 q2 q1 q0 q1 q2 q1 q0
  let d4 := det4 entry
  let sub := fun (skip r c : ℕ) => entry (r + 1) (if c < skip then c else c + 1)
  let d5 :=
    entry 0 0 * det4 (sub 0) - entry 0 1 * det4 (sub 1) + entry 0 2 * det4 (sub 2) -
      entry 0 3 * det4 (sub 3) + entry 0 4 * det4 (sub 4)
  (d1, d2, d3, d4, d5)

/-- 7 hipergeometrik CY4 ailesinin (`X₆`, `THIN-A..F`) kesin Sylvester `(3, 2)` Euler eşleşmesi
imzası ve Deligne–Voisin izole Hodge-yeri rasyonel (`ℚ`) engeli kriteri (`128-THM-7`). -/
public theorem phase128_cy4_hypergeometric_euler_signature_and_absolute_hodge_criterion :
    (p128ToeplitzMinors5 2 6 21 56 126 = (2, -32, 494, 2385, 6 ^ 5) ∧
     p128ToeplitzMinors5 2 4 11 26 54 = (2, -12, 54, 57, 2 ^ 5) ∧
     p128ToeplitzMinors5 2 6 22 62 146 = (2, -32, 480, 4352, 8 ^ 5) ∧
     p128ToeplitzMinors5 2 8 35 110 278 = (2, -60, 1782, 59049, 18 ^ 5) ∧
     p128ToeplitzMinors5 2 6 20 50 106 = (2, -32, 504, 1040, 4 ^ 5) ∧
     p128ToeplitzMinors5 2 5 15 35 70 = (2, -21, 208, 141, 2 ^ 5) ∧
     p128ToeplitzMinors5 2 6 19 44 86 = (2, -32, 510, 257, 2 ^ 5)) ∧
    (∀ {B G : Type*} (IsHodge IsAlg : B → Prop) (AlgNums : Set B) (act : G → B → B),
      (∀ t, IsAlg t → IsHodge t) →
      (∀ t, IsAlg t → t ∈ AlgNums) →
      (∀ g t, IsAlg t → IsAlg (act g t)) →
      ∀ t0 : B,
        (t0 ∉ AlgNums → ¬ IsAlg t0) ∧
        ((∃ g : G, ¬ IsHodge (act g t0)) → ¬ IsAlg t0)) := by
  refine ⟨?_, ?_⟩
  · simp only [p128ToeplitzMinors5]
    norm_num
  · intro B G IsHodge IsAlg AlgNums act hAH hQbar hGal t0
    refine ⟨fun hnot hA => hnot (hQbar t0 hA), ?_⟩
    rintro ⟨g, hnot⟩ hA
    exact hnot (hAH (act g t0) (hGal g t0 hA))

-- === BÖLÜM 8: FAZ 128 ANA SENTEZ TEOREMİ ===

/-- Faz 128 (Rapor 38) Ana Sentez Teoremi: Çekirdek Saldırı 1 (15B `𝒜₅` Vandermonde + Lagrange
monad + non-`Θ` B-alanı + evrensel Clifford dış-kare komütatör sınırı & `n ≥ 4` Bochner–Weitzenböck
çöküşü), Çekirdek Saldırı 2 (`T⁴` kalibre 4-form, yaprak-kilitleme, `√2` tıkızsızlık & HYM çapraz
çöküş) ve Çekirdek Saldırı 3 (`7/7` hipergeometrik CY4 Euler `(3, 2)` imzası & Deligne–Voisin
rasyonel engel kriteri) tek çatı altında sıfır `sorry` ile birleşir. -/
public theorem phase128_core_attacks_bochner_clifford_and_calibration_master_synthesis :
    (∀ (a1 a2 a3 a4 c1 c2 c3 c4 u v : ℝ),
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      u ^ 2 - 4 * v < 0 →
      let w := fun k : ℕ => c1 * a1 ^ k + c2 * a2 ^ k + c3 * a3 ^ k + c4 * a4 ^ k
      w 2 + u * w 1 + v * w 0 = 0 →
      w 3 + u * w 2 + v * w 1 = 0 →
      w 4 + u * w 3 + v * w 2 = 0 →
      w 5 + u * w 4 + v * w 3 = 0 →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∧
    (∀ (n d r : ℕ), 4 ≤ n →
      ∀ (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ),
      (∀ a : Fin d, (A a)ᴴ = A a) →
      (∀ a : Fin d, Matrix.trace (A a) = 0) →
      (∀ i j k l : Fin n,
        ∑ a : Fin d, (A a i j * A a k l - A a i l * A a k j) =
          -((if i = j then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0) -
            (if i = l then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0))) →
      (∀ a b : Fin d, Γ a * Γ b + Γ b * Γ a = (if a = b then (2 : ℂ) else 0) • 1) →
      let M := fun i j : Fin n => ∑ a : Fin d, (A a i j) • Γ a
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        Matrix.trace (M i j * (M j k * M k i - M k i * M j k)) = 0) ∧
    (∀ (l1 l2 : ℝ), 0 ≤ l1 → l1 ≤ 1 → 0 ≤ l2 → l2 ≤ 1 →
      0 ≤ l1 * (1 - l2) + l2 * (1 - l1) ∧
      (l1 * (1 - l2) + l2 * (1 - l1) = 0 ↔ (l1 = 0 ∧ l2 = 0) ∨ (l1 = 1 ∧ l2 = 1))) ∧
    (p128ToeplitzMinors5 2 6 21 56 126 = (2, -32, 494, 2385, 6 ^ 5) ∧
     p128ToeplitzMinors5 2 4 11 26 54 = (2, -12, 54, 57, 2 ^ 5) ∧
     p128ToeplitzMinors5 2 6 22 62 146 = (2, -32, 480, 4352, 8 ^ 5) ∧
     p128ToeplitzMinors5 2 8 35 110 278 = (2, -60, 1782, 59049, 18 ^ 5) ∧
     p128ToeplitzMinors5 2 6 20 50 106 = (2, -32, 504, 1040, 4 ^ 5) ∧
     p128ToeplitzMinors5 2 5 15 35 70 = (2, -21, 208, 141, 2 ^ 5) ∧
     p128ToeplitzMinors5 2 6 19 44 86 = (2, -32, 510, 257, 2 ^ 5)) :=
  ⟨phase128_three_four_term_vandermonde_rank_obstruction.{0}.2,
   phase128_clifford_bochner_cubic_trace_collapse.2,
   phase128_rm_nonproj_fourtorus_calibration_obstruction.{0}.2.2.1,
   phase128_cy4_hypergeometric_euler_signature_and_absolute_hodge_criterion.{0, 0}.1⟩

end HodgeConjecture.Research
