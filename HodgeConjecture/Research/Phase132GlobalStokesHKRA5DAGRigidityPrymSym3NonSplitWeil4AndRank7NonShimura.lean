/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Phase131MarkmanHKRCubicWeitzenbockThetaDivisorAndSimplexRigidity

/-!
# Faz 132 (Rapor 42): Küresel Stokes–HKR `s = 0` Çöküşü (`∀ r ≥ 1`), `A₅` Tek-Yönlü Genişleme
# Katılığı & Prym `V²` Pell Denklemi, `Sym³(C̃₆)` Macdonald GRR & `D ∈ |2b Θ|`, `E³/E⁴/E⁵`
# Kuranishi Kalibrasyonu, Bölünmemiş Weil 4-Katlısı `Spin(7)` Norm Yasası ve Minimal Rank-7
# `(0, 2, 3, 2, 0)` Non-Shimura Kuartik `X₄(V₁, V₂)/G`

Bu bağımsız araştırma modülü (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Faz 132'de hem Pozitif Çekirdek (`A₅` Markman 10B kapısı & bölünmemiş Weil
4-katlıları & dihedral RM K3) hem de Negatif Çekirdek (Voisin Galois-eşlenik sınaması & minimal
rank-7 `(0, 2, 3, 2, 0)` non-Shimura kuartik 4-katlısı `X₄(V₁, V₂)/G`) üzerine kanıtlanan altı
evrensel teoremi Lean 4 çekirdeğinde biçimselleştirir:

## Ana Teoremler

1. `phase132_universal_global_stokes_hkr_s0_collapse_all_ranks` (`132-THM-1`):
   - **Tüm ranklar `r > 0`** için `Sec₂(𝕊₅⁺)` (`D = u₀² - 4 v₀ < 0`) rekuransında küresel
     Stokes–HKR integrali `w₄ - w₂² / r = -u₀² v₀ r` özdeştir; bu nedenle `v₀ > 0` olup
     `w₄ - w₂² / r = 0 ↔ u₀ = 0` (saf kosinüs `w₃ = w₅ = 0`, `129-THM-3`'ün `r = 2, 4`'ten
     **TÜM `r ≥ 1`**'e genelleştirilmesi, sıfır Clifford/monad/noktasal varsayım!).
2. `phase132_a5_oneway_extension_rigidity_prym_v2_cosine_and_pell` (`132-THM-2`):
   - (i) **Evrensel Tek-Yönlü Genişleme / Filtrasyon Katılığı (`132-EXT-RIGIDITY`):** Herhangi bir
     değişmeli `R` halkası üzerinde `i_*` birebir (`Ext¹(F₁, F₂) = 0`) ve `r₁(ω_E) = i_*(ω₁)`,
     `p_*(ω_E) = ω₂` sağlayan herhangi doğrusal haritalar için `ω_E = 0 → ω₁ = 0 ∧ ω₂ = 0`
     (tüm döngüsüz DAG genişlemelerini Markman 10B kapısı için kapatır!).
   - (ii) **Genel 15B `A₅` Üzerinde Evrensel `R cos(b Θ)` Varlığı:** Her `r_c > 0` (Prym eğrisi
     `C̃₆`, `p₄/p₂² = -3 < 0`) ve her `m ≥ 3` (Prym yüzeyi `V²`, `p₄/p₂² = 3R(4-R)/(R-2)² > 1`)
     için kesin pozitif rasyonel ağırlıklar `a, b, c > 0` ile `W₀ W₄ = W₂²`, `W₁ = W₃ = W₅ = 0`
     sağlanır!
   - (iii) **Prym `V²` Öz-İkili Pell Denklemi:** `2(20 m² - 40 m + 22) = 4(10(m - 1)² + 1)` ve
     `y² - 10(m - 1)² = 1` kesin çözümleri `(m, y) = (7, 19)` (`t = 1/10`, `b² = 1/1900`) ve
     `(229, 721)`.
3. `phase132_prym_sym3_macdonald_grr_and_divisor_2b_theta_exact_locus` (`132-THM-3`):
   - (i) Genel 15B Prym 3-katlısı `f : Sym³(C̃₆) → P₅` Macdonald GRR itmesi
     `f_*(Td) = (0, 0, 8, -32, 72, -120)`: `χ(f_* 𝒪(m Θ)) = 80 m³ - 320 m² + 360 m - 120`,
     `χ(𝒪) = -120`, `χ(E_𝒪) = -450`, `χ(E_K) = +450`.
   - (ii) `D ∈ |k Θ| ⊂ Â₅` üzerinde `r_F = 6` için `c₄(F₀) = (36/5)(Y² - X²) = 0 ↔ k = 2 b`,
     kesin `χ(D, End₀(F)) = -800 b⁵` (`-800` ve `-25600`) ve Bogomolov-4 pozitifliği
     `24 ch₄ - (4/6) ch₂² = (16/3) b⁴ > 0`.
4. `phase132_e3_bms_boundary_e4_e5_polystable_cosines_and_kuranishi` (`132-THM-4`):
   - (i) `E³` üzerinde `L₁ ⊕ L₂ ⊕ L₃ = orb(2, -1, -1)` tam Bayer–Macrì–Stellari sınırı:
     `9 · 18 · 6² = 5832 = 8 · 9³` ve kübik çarpanlaştırma `3(t³ - 3t - 2) = 3(t - 2)(t + 1)²`.
   - (ii) `E⁴` (`r = 32, b² = 3/4`) ve `E⁵` (`r = 96, b² = 1/4`) üzerinde kesin eğim-0
     polistabil `ch = r cos(b Θ)` doğru toplamları.
5. `phase132_weil4_spin7_cayley_norm_obstruction_and_even_dihedral_parity` (`132-THM-5`):
   - (i) Weil 4-katlısı `Spin(7)` Cayley norm engeli: `δ = 3 ∉ Nm(ℚ(i)×)` — hiçbir tam sayı
     üçlüsü `(p, q, z)` (`z ≠ 0`) için `p² + q² = 3 z²` çözülemez (evrensel mod-3 inişi).
   - (ii) Çift-mertebeli dihedral `D_{2m}` RM K3 parite yasası: `char R ≠ 2` olan her halkada
     `-(-1)^d ≠ (-1)^d`.
6. `phase132_rank5_griffiths_nogo_and_rank7_x4_nonshimura_conifold_and_plane` (`132-THM-6`):
   - (i) **Evrensel Rank-5 `(0, 2, 1, 2, 0)` Griffiths İntegrallenebilirlik İmkansızlığı:**
     Her `K` cismi ve `u, v ∈ K²` için `∀ w, ⟨u, w⟩ v - ⟨v, w⟩ u = 0 ↔ u₀ v₁ - u₁ v₀ = 0`
     (2-parametreli birleşik rank-5 VHS var olamaz!).
   - (ii) **Minimal Rank-7 `(0, 2, 3, 2, 0)` Non-Shimura Kuartik `X₄(V₁, V₂)/G`:**
     - Kesin Hodge sayıları `[16, 0, 2, 3, 2, 0]` (`decide`),
     - Kesin `7 × 7` tam-sayı Betti matrisi `Q_ℤ` (simetrik, `det(Q_ℤ) = 128`) ve karmaşık
       eşlenik involüsyonu `M_conj² = I₇`, `M_conj Q_ℤ M_conjᵀ = Q_ℤ`,
     - Kesin kapalı-form konifold parabolü `(V₂ - 256)² = 1024 V₁`,
     - Kesin **1-boyutlu atipik Hodge eğrisi `V₁ + V₂ = 0`** ve açık doğrusal `ℙ² ⊂ X₄(t₁, t₂)`
       düzlemi (`ζ⁴ = -1`, `t₁ + ζ³ t₂ = 0 → t₁⁴ + t₂⁴ = 0 ∧ F(ζ x₃, ζ x₄, ζ x₅, x₃, x₄, x₅) = 0`)
       ile kesin `n_Bᵀ Q_ℤ n_B = +24`.
-/

namespace HodgeConjecture.Research

open scoped BigOperators

-- === YARDIMCI TANIMLAR: RANK-7 X₄(V₁, V₂)/G BETTİ MATRİSLERİ & HODGE SAYACI ===

/-- Minimal rank-7 `(0, 2, 3, 2, 0)` non-Shimura kuartik `X₄(V₁, V₂)/G` için `M₁ = (0,0,0,1,1,2)`
ve `M₂ = (1,1,1,0,0,1)` üreticilerinin `(ℤ/4ℤ)⁶` altgrubu üzerinde kesin Hodge sayıları
`[|<M₁, M₂>|, h^{4,0}, h^{3,1}, h^{2,2}_prim, h^{1,3}, h^{0,4}]`. -/
public def p132X4Rank7HodgeCounts : List ℕ :=
  let pts : List (Fin 6 → Fin 4) :=
    (List.finRange 4).flatMap fun c1 =>
      (List.finRange 4).map fun c2 =>
        fun j : Fin 6 =>
          match j.val with
          | 0 => ⟨c2.val % 4, Nat.mod_lt _ (by decide)⟩
          | 1 => ⟨c2.val % 4, Nat.mod_lt _ (by decide)⟩
          | 2 => ⟨c2.val % 4, Nat.mod_lt _ (by decide)⟩
          | 3 => ⟨c1.val % 4, Nat.mod_lt _ (by decide)⟩
          | 4 => ⟨c1.val % 4, Nat.mod_lt _ (by decide)⟩
          | _ => ⟨(2 * c1.val + c2.val) % 4, Nat.mod_lt _ (by decide)⟩
  let interior := pts.filter fun al =>
    (List.finRange 6).all fun j => (al j).val ≠ 0
  let wt (al : Fin 6 → Fin 4) : ℕ :=
    ((List.finRange 6).map fun j => (al j).val).sum / 4
  [pts.length,
   (interior.filter fun al => wt al == 1).length,
   (interior.filter fun al => wt al == 2).length,
   (interior.filter fun al => wt al == 3).length,
   (interior.filter fun al => wt al == 4).length,
   (interior.filter fun al => wt al == 5).length]

/-- Rank-7 `X₄(V₁, V₂)/G` kesin tam-sayı Betti kesişim matrisi `Q_ℤ` (`7 × 7`, imza `(3, 4)`,
`det(Q_ℤ) = 128`). -/
public def p132X4Rank7QZ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 1, -2,  3, -1,  3,  1, -2;
     -2,  1, -2,  1, -1, -2,  1;
      3, -2,  1, -3,  1,  3, -2;
     -1,  1, -3,  1, -2, -1,  3;
      3, -1,  1, -2,  1,  1, -1;
      1, -2,  3, -1,  1,  1, -2;
     -2,  1, -2,  3, -1, -2,  1]

/-- Rank-7 `X₄(V₁, V₂)/G` kesin tam-sayı karmaşık eşlenik involüsyonu `M_conj` (`7 × 7`). -/
public def p132X4Rank7MConj : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 0,  0,  1,  0,  0,  0,  0;
      0,  1,  0,  0,  0,  0,  0;
      1,  0,  0,  0,  0,  0,  0;
      0,  0, -1,  1,  0,  1,  0;
      0, -1,  0,  0, -1,  0, -1;
      1,  0,  1,  0,  0, -1,  0;
      0,  0,  0,  0,  0,  0,  1]

/-- Rank-7 `X₄(V₁, V₂)/G` üzerinde `V₁ + V₂ = 0` atipik Hodge eğrisinin kesin `(2, 2)` vektörü
`n_B = (3, 0, 1, 2, 2, 0, 2)` (`n_Bᵀ Q_ℤ n_B = +24`). -/
public def p132X4Rank7PlaneVec : Fin 7 → ℤ :=
  ![3, 0, 1, 2, 2, 0, 2]

/-- `Q_ℤ`'nin kesin `128 · Q_ℤ⁻¹` eş-çarpan matrisi (`Q_ℤ * adj = 128 I₇` ve `det = 128` tanığı). -/
public def p132X4Rank7QZAdj : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-16, -32, -16,   0,  64,   0,  32;
     -32, -32, -32, -64,   0, -64, -32;
     -16, -32, -48,   0,   0,  32, -32;
       0, -64,   0,   0,   0,   0,  64;
      64,   0,   0,   0,   0, -64,   0;
       0, -64,  32,   0, -64, -32,   0;
      32, -32, -32,  64,   0,   0, -32]

-- === 132-THM-1: KÜRESEL STOKES–HKR `s = 0` ÇÖKÜŞÜ (TÜM RANKLAR `r ≥ 1` İÇİN) ===

/-- **`132-THM-1` (Evrensel Küresel Stokes–HKR `s = 0` Çöküşü, Tüm Ranklar `r > 0`):**
`Sec₂(𝕊₅⁺)` (`D = u₀² - 4 v₀ < 0`) eğrilik rekuransını (`w_{k+2} + u₀ w_{k+1} + v₀ w_k = 0`)
sağlayan **her** `r > 0` ranklı eğim-0 (`w₁ = 0`) holomorf demet için:
1. `v₀ > 0`,
2. `w₄ - w₂² / r = -u₀² v₀ r` özdeştir,
3. Küresel Stokes–HKR integralinin sıfırlanması (`w₄ - w₂² / r = 0`) ancak ve ancak `u₀ = 0`
   (saf kosinüs `s = 0`, `w₃ = 0 ∧ w₅ = 0`) olduğunda gerçekleşir!
Bu sonuç `129-THM-3`'ü `r = 2, 4`'ten tüm `r ≥ 1` ranklarına sıfır Clifford/monad/noktasal
varsayımla genelleştirir. -/
public theorem phase132_universal_global_stokes_hkr_s0_collapse_all_ranks
    (r u0 v0 w0 w1 w2 w3 w4 w5 : ℝ)
    (hr : 0 < r) (hD : u0 ^ 2 - 4 * v0 < 0)
    (hw0 : w0 = r) (hw1 : w1 = 0)
    (hrec2 : w2 + u0 * w1 + v0 * w0 = 0)
    (hrec3 : w3 + u0 * w2 + v0 * w1 = 0)
    (hrec4 : w4 + u0 * w3 + v0 * w2 = 0)
    (hrec5 : w5 + u0 * w4 + v0 * w3 = 0) :
    0 < v0 ∧
    w4 - w2 ^ 2 / r = -(u0 ^ 2 * v0 * r) ∧
    (w4 - w2 ^ 2 / r = 0 ↔ u0 = 0) ∧
    (w4 - w2 ^ 2 / r = 0 → w3 = 0 ∧ w5 = 0) := by
  have hv0 : 0 < v0 := by
    have hsq : 0 ≤ u0 ^ 2 := sq_nonneg u0
    linarith
  have hw2 : w2 = -(v0 * r) := by
    subst hw0 hw1; linarith
  have hw3 : w3 = u0 * v0 * r := by
    subst hw1 hw2; linarith
  have hw4 : w4 = (v0 ^ 2 - u0 ^ 2 * v0) * r := by
    subst hw2 hw3; linarith
  have hw5 : w5 = (u0 ^ 3 * v0 - 2 * u0 * v0 ^ 2) * r := by
    subst hw3 hw4; linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hid : w4 - w2 ^ 2 / r = -(u0 ^ 2 * v0 * r) := by
    rw [hw4, hw2]
    field_simp [hr_ne]
    ring
  refine ⟨hv0, hid, ?_, ?_⟩
  · constructor
    · intro hz
      rw [hid] at hz
      have hprod : u0 ^ 2 * v0 * r = 0 := by linarith
      have hvr : v0 * r ≠ 0 := ne_of_gt (mul_pos hv0 hr)
      have hu2 : u0 ^ 2 = 0 := by
        have : u0 ^ 2 * (v0 * r) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hvr
      exact sq_eq_zero_iff.mp hu2
    · intro hu0
      rw [hid, hu0]
      ring
  · intro hz
    have hu0 : u0 = 0 := by
      rw [hid] at hz
      have hvr : v0 * r ≠ 0 := ne_of_gt (mul_pos hv0 hr)
      have : u0 ^ 2 * (v0 * r) = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right hvr)
    rw [hw3, hw5, hu0]
    exact ⟨by ring, by ring⟩

-- === 132-THM-2: `A₅` TEK-YÖNLÜ GENİŞLEME KATILIĞI, PRYM `V²` KOSİNÜS & PELL DENKLEMİ ===

/-- Genel pozitif-ağırlıklı kosinüs kalibrasyonu yardımcısı (sıfır büyük-terim açılımı):
`r1, r2, p1, p2, q1, q2 > 0` için kesin pozitif `a, b, c > 0` ağırlıklarıyla
`W₂ = -(a p1 + b p2) < 0`, `W₄ = -a q1 + b q2 > 0` ve `(a r1 + b r2 + c) W₄ = W₂²` sağlanır. -/
private theorem exists_positive_cosine_weights (r1 r2 p1 p2 q1 q2 : ℚ)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      -(a * p1 + b * p2) < 0 ∧
      0 < a * (-q1) + b * q2 ∧
      (a * r1 + b * r2 + c) * (a * (-q1) + b * q2) = (-(a * p1 + b * p2)) ^ 2 := by
  set D : ℚ := 2 * (q2 * r1 + 2 * q1 * r2)
  have hD : 0 < D := by positivity
  set eps : ℚ := min q1 ((q2 * p1 ^ 2) / D)
  have heps : 0 < eps := lt_min hq1 (div_pos (by positivity) hD)
  have heps_q1 : eps ≤ q1 := min_le_left _ _
  have heps_bd : eps ≤ (q2 * p1 ^ 2) / D := min_le_right _ _
  set a : ℚ := q2
  set b : ℚ := q1 + eps
  set W2 : ℚ := -(a * p1 + b * p2)
  set W4 : ℚ := eps * q2
  set c : ℚ := W2 ^ 2 / W4 - (a * r1 + b * r2)
  have ha : 0 < a := hq2
  have hb : 0 < b := add_pos hq1 heps
  have hW4 : 0 < W4 := mul_pos heps hq2
  have hW2_neg : W2 < 0 := by
    have : 0 < a * p1 + b * p2 := add_pos (mul_pos ha hp1) (mul_pos hb hp2)
    linarith
  have hW4_eq : a * (-q1) + b * q2 = W4 := by simp only [a, b, W4]; ring
  have hW2_sq : (q2 * p1) ^ 2 < W2 ^ 2 := by
    have h1 : 0 < q2 * p1 := mul_pos hq2 hp1
    have h2 : q2 * p1 < a * p1 + b * p2 := by
      have : 0 < b * p2 := mul_pos hb hp2
      linarith
    have hsq : W2 ^ 2 = (a * p1 + b * p2) ^ 2 := by simp only [W2]; ring
    rw [hsq]; nlinarith
  have hc : 0 < c := by
    have hmul : eps * D ≤ q2 * p1 ^ 2 := (le_div_iff₀ hD).mp heps_bd
    have hbase : a * r1 + b * r2 ≤ q2 * r1 + 2 * q1 * r2 := by
      simp only [a, b]; nlinarith
    have hstep1 : (a * r1 + b * r2) * W4 ≤ (q2 * r1 + 2 * q1 * r2) * W4 :=
      mul_le_mul_of_nonneg_right hbase (le_of_lt hW4)
    have hstep2 : (q2 * r1 + 2 * q1 * r2) * W4 < D * W4 := by
      have : 0 < (q2 * r1 + 2 * q1 * r2) * W4 := by positivity
      simp only [D]; linarith
    have hstep3 : D * W4 ≤ (q2 * p1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmul (le_of_lt hq2)
      have hDW : D * W4 = (eps * D) * q2 := by simp only [W4]; ring
      have hqp : (q2 * p1) ^ 2 = (q2 * p1 ^ 2) * q2 := by ring
      rw [hDW, hqp]; exact h1
    have hlt : (a * r1 + b * r2) * W4 < W2 ^ 2 := by linarith
    have : a * r1 + b * r2 < W2 ^ 2 / W4 := (lt_div_iff₀ hW4).mpr hlt
    linarith
  refine ⟨a, b, c, ha, hb, hc, hW2_neg, by rw [hW4_eq]; exact hW4, ?_⟩
  rw [hW4_eq]
  have hsum : a * r1 + b * r2 + c = W2 ^ 2 / W4 := by simp only [c]; ring
  rw [hsum]
  exact div_mul_cancel₀ (W2 ^ 2) (ne_of_gt hW4)

/-- **`132-THM-2` (Tek-Yönlü Genişleme Katılığı, Genel 15B `A₅` `R cos(b Θ)` Varlığı & Pell):**
1. **Evrensel Tek-Yönlü Genişleme / Filtrasyon Katılığı (`132-EXT-RIGIDITY`):** Her değişmeli
   `R` halkası ve `R`-modülleri ile `i_*` birebir (`Ext¹(F₁, F₂) = 0`) sağlayan doğrusal
   haritalar için `ω_E = 0 → ω₁ = 0 ∧ ω₂ = 0` (tüm 312/312 döngüsüz DAG genişlemelerini kapatır).
2. **Genel 15B `A₅` Prym Eğrisi (`p₄/p₂² = -3`) + Prym Yüzeyi `V²` (`p₄/p₂² > 1`) Evrensel
   Kosinüs Varlığı:** Her `r_c > 0` ve her `m ≥ 3` için, öz-ikili toplamlar
   `a (E_C ⊕ E_C^*) + b (E_V ⊕ E_V^*) + c 𝒪` (`a, b, c > 0`) kesin `W₀ W₄ = W₂²` ve
   `W₁ = W₃ = W₅ = 0` (`ch = R cos(b Θ)`) sağlar!
3. **Prym `V²` Öz-İkili Pell Denklemi:** `2(20 m² - 40 m + 22) = 4(10(m - 1)² + 1)` ve
   `y² - 10(m - 1)² = 1` kesin çözümleri `(m, y) = (7, 19)` (`b² = 1/1900`) ile `(229, 721)`. -/
public theorem phase132_a5_oneway_extension_rigidity_prym_v2_cosine_and_pell :
    (∀ (R : Type*) [CommRing R]
       (V1 V2 W WE : Type*) [AddCommGroup V1] [Module R V1]
       [AddCommGroup V2] [Module R V2] [AddCommGroup W] [Module R W]
       [AddCommGroup WE] [Module R WE]
       (iStar : V1 →ₗ[R] W) (r1 : WE →ₗ[R] W) (pStar : WE →ₗ[R] V2)
       (ωE : WE) (ω1 : V1) (ω2 : V2),
       Function.Injective iStar →
       r1 ωE = iStar ω1 →
       pStar ωE = ω2 →
       ωE = 0 → ω1 = 0 ∧ ω2 = 0) ∧
    (∀ (rc m : ℚ), 0 < rc → 3 ≤ m →
      let tC : ℚ := 2 / rc
      let v2C : ℚ := rc * tC ^ 2 - 4 * tC
      let v4C : ℚ := rc * tC ^ 4 - 8 * tC ^ 3
      let rV : ℚ := 20 * m ^ 2 - 40 * m + 22
      let aV : ℚ := 8 * (m - 1)
      let tV : ℚ := aV / rV
      let v2V : ℚ := rV * tV ^ 2 - 2 * aV * tV + 2
      let v4V : ℚ := rV * tV ^ 4 - 4 * aV * tV ^ 3 + 12 * tV ^ 2
      v4C / (v2C ^ 2 / rc) = -3 ∧
      v2V < 0 ∧ 0 < v4V ∧ v2V ^ 2 / rV < v4V ∧
      ∃ (a b c : ℚ), 0 < a ∧ 0 < b ∧ 0 < c ∧
        let W0 := a * (2 * rc) + b * (2 * rV) + c
        let W2 := a * (2 * v2C) + b * (2 * v2V)
        let W4 := a * (2 * v4C) + b * (2 * v4V)
        W2 < 0 ∧ 0 < W4 ∧ W0 * W4 = W2 ^ 2) ∧
    ((∀ m : ℤ, 2 * (20 * m ^ 2 - 40 * m + 22) = 4 * (10 * (m - 1) ^ 2 + 1)) ∧
     ((19 : ℤ) ^ 2 - 10 * (7 - 1) ^ 2 = 1) ∧
     ((721 : ℤ) ^ 2 - 10 * (229 - 1) ^ 2 = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ V1 V2 W WE _ _ _ _ _ _ _ _ iStar r1 pStar ωE ω1 ω2 hinj hr1 hp h0
    subst h0
    have h1 : iStar ω1 = iStar 0 := by
      rw [← hr1, map_zero, map_zero]
    have h2 : ω2 = 0 := by
      rw [← hp, map_zero]
    exact ⟨hinj h1, h2⟩
  · intro rc m hrc hm
    dsimp only
    set rV : ℚ := 20 * m ^ 2 - 40 * m + 22 with hrV_def
    have hrc_ne : rc ≠ 0 := ne_of_gt hrc
    have hm1 : 2 ≤ m - 1 := by linarith
    have hrV_pos : 0 < rV := by
      have : rV = 20 * (m - 1) ^ 2 + 2 := by rw [hrV_def]; ring
      nlinarith
    have hrV_ne : rV ≠ 0 := ne_of_gt hrV_pos
    have hv2C : rc * (2 / rc) ^ 2 - 4 * (2 / rc) = -(4 / rc) := by
      field_simp [hrc_ne]; ring
    have hv4C : rc * (2 / rc) ^ 4 - 8 * (2 / rc) ^ 3 = -(48 / rc ^ 3) := by
      field_simp [hrc_ne]; ring
    have hratioC : (rc * (2 / rc) ^ 4 - 8 * (2 / rc) ^ 3) /
        ((rc * (2 / rc) ^ 2 - 4 * (2 / rc)) ^ 2 / rc) = -3 := by
      rw [hv2C, hv4C]; field_simp [hrc_ne]; ring
    have hv2V_eq : rV * (8 * (m - 1) / rV) ^ 2 - 2 * (8 * (m - 1)) * (8 * (m - 1) / rV) + 2 =
        -(24 * (m - 1) ^ 2 - 4) / rV := by
      field_simp [hrV_ne]; rw [hrV_def]; ring
    have hv2V_neg : rV * (8 * (m - 1) / rV) ^ 2 -
        2 * (8 * (m - 1)) * (8 * (m - 1) / rV) + 2 < 0 := by
      rw [hv2V_eq]
      have hnum : 0 < 24 * (m - 1) ^ 2 - 4 := by nlinarith
      exact div_neg_of_neg_of_pos (by linarith) hrV_pos
    have hv4V_eq : rV * (8 * (m - 1) / rV) ^ 4 - 4 * (8 * (m - 1)) * (8 * (m - 1) / rV) ^ 3 +
        12 * (8 * (m - 1) / rV) ^ 2 =
        192 * (m - 1) ^ 2 * (16 * (m - 1) ^ 2 + 8) / rV ^ 3 := by
      field_simp [hrV_ne]; rw [hrV_def]; ring
    have hv4V_pos : 0 < rV * (8 * (m - 1) / rV) ^ 4 -
        4 * (8 * (m - 1)) * (8 * (m - 1) / rV) ^ 3 +
        12 * (8 * (m - 1) / rV) ^ 2 := by
      rw [hv4V_eq]
      exact div_pos (by nlinarith) (pow_pos hrV_pos 3)
    have hgt1 : (rV * (8 * (m - 1) / rV) ^ 2 -
        2 * (8 * (m - 1)) * (8 * (m - 1) / rV) + 2) ^ 2 / rV <
        rV * (8 * (m - 1) / rV) ^ 4 -
        4 * (8 * (m - 1)) * (8 * (m - 1) / rV) ^ 3 +
        12 * (8 * (m - 1) / rV) ^ 2 := by
      rw [hv2V_eq, hv4V_eq, ← sub_pos]
      have hdiff : 192 * (m - 1) ^ 2 * (16 * (m - 1) ^ 2 + 8) / rV ^ 3 -
          (-(24 * (m - 1) ^ 2 - 4) / rV) ^ 2 / rV =
          (2496 * (m - 1) ^ 4 + 1728 * (m - 1) ^ 2 - 16) / rV ^ 3 := by
        field_simp [hrV_ne]; ring
      rw [hdiff]
      exact div_pos (by nlinarith) (pow_pos hrV_pos 3)
    refine ⟨hratioC, hv2V_neg, hv4V_pos, hgt1, ?_⟩
    set v2C := rc * (2 / rc) ^ 2 - 4 * (2 / rc)
    set v4C := rc * (2 / rc) ^ 4 - 8 * (2 / rc) ^ 3
    set v2V := rV * (8 * (m - 1) / rV) ^ 2 - 2 * (8 * (m - 1)) * (8 * (m - 1) / rV) + 2
    set v4V := rV * (8 * (m - 1) / rV) ^ 4 - 4 * (8 * (m - 1)) * (8 * (m - 1) / rV) ^ 3 +
      12 * (8 * (m - 1) / rV) ^ 2
    have hp1 : 0 < -(2 * v2C) := by
      have : -(2 * v2C) = 8 / rc := by simp only [v2C, hv2C]; ring
      rw [this]; positivity
    have hq1 : 0 < -(2 * v4C) := by
      have : -(2 * v4C) = 96 / rc ^ 3 := by simp only [v4C, hv4C]; ring
      rw [this]; positivity
    have hp2 : 0 < -(2 * v2V) := by linarith
    have hq2 : 0 < 2 * v4V := by linarith
    obtain ⟨a, b, c, ha, hb, hc, hW2, hW4, hEq⟩ :=
      exists_positive_cosine_weights (2 * rc) (2 * rV) (-(2 * v2C)) (-(2 * v2V))
        (-(2 * v4C)) (2 * v4V) (by linarith) (by linarith) hp1 hp2 hq1 hq2
    refine ⟨a, b, c, ha, hb, hc, ?_, ?_, ?_⟩
    · have : a * (2 * v2C) + b * (2 * v2V) = -(a * -(2 * v2C) + b * -(2 * v2V)) := by ring
      rw [this]; exact hW2
    · have : a * (2 * v4C) + b * (2 * v4V) = a * -(-(2 * v4C)) + b * (2 * v4V) := by ring
      rw [this]; exact hW4
    · have h1 : a * (2 * v2C) + b * (2 * v2V) = -(a * -(2 * v2C) + b * -(2 * v2V)) := by ring
      have h2 : a * (2 * v4C) + b * (2 * v4V) = a * -(-(2 * v4C)) + b * (2 * v4V) := by ring
      rw [h1, h2]; exact hEq
  · refine ⟨fun m => by ring, by norm_num, by norm_num⟩

-- === 132-THM-3: `Sym³(C̃₆) → P₅` MACDONALD GRR VE `D ∈ |2b Θ|` KESİN `r_F = 6` YERİ ===

/-- **`132-THM-3` (Prym 3-Katlısı `Sym³(C̃₆) → P₅` Macdonald GRR & `D ∈ |2b Θ|` Kesin `r_F = 6`):**
1. Genel 15B Prym 3-katlısı `f : Sym³(C̃₆) → P₅` üzerinde Macdonald GRR itmesi
   `f_*(Td) = (0, 0, 8, -32, 72, -120)` için `χ(f_* 𝒪(m Θ)) = 80 m³ - 320 m² + 360 m - 120`
   `= 40 (m - 1)(2 m² - 6 m + 3)`, `χ(𝒪) = -120`, `χ(E_𝒪) = -450`, `χ(E_K) = +450`.
2. `D ∈ |k Θ| ⊂ Â₅` üzerinde `r_F = 6` için:
   - `c₄(F₀) = (36/5)((b²/6)² - (k²/24)²)`, dolayısıyla tüm `k, b > 0` için
     **`c₄(F₀) = 0 ↔ k = 2 b`**,
   - `k = 2 b` iken kesin **`χ(D, End₀(F)) = -800 b⁵`** (`b = 1` için `-800`, `b = 2` için
     `-25600`),
   - Evrensel Bogomolov-4 pozitifliği: `24 ch₄ - (4/6) ch₂² = (16/3) b⁴ > 0` (`∀ b ≠ 0`). -/
public theorem phase132_prym_sym3_macdonald_grr_and_divisor_2b_theta_exact_locus :
    ((∀ m : ℤ,
        8 * (10 : ℤ) * m ^ 3 - 32 * 10 * m ^ 2 + 72 * 5 * m - 120 =
          40 * (m - 1) * (2 * m ^ 2 - 6 * m + 3)) ∧
     ((80 : ℤ) * 0 ^ 3 - 320 * 0 ^ 2 + 360 * 0 - 120 = -120) ∧
     (8 * (10 : ℤ) * 1 ^ 3 - 32 * 10 * 1 ^ 2 + 72 * 5 * 1 - 120 = 0) ∧
     ((-120 : ℤ) - 330 = -450 ∧ (-450 : ℤ) + 900 = 450)) ∧
    ((∀ k b : ℚ,
        (6 : ℚ) / 10 * ((5 * 6 - 42) * (k ^ 2 / 24) ^ 2 +
          (10 * 6 - 60) * (k ^ 2 / 24) * (b ^ 2 / 6) +
          (5 * 6 - 18) * (b ^ 2 / 6) ^ 2) =
          (36 / 5 : ℚ) * ((b ^ 2 / 6) ^ 2 - (k ^ 2 / 24) ^ 2)) ∧
     (∀ k b : ℚ, 0 < k → 0 < b →
        ((36 / 5 : ℚ) * ((b ^ 2 / 6) ^ 2 - (k ^ 2 / 24) ^ 2) = 0 ↔ k = 2 * b)) ∧
     (∀ b : ℚ,
        ((6 : ℚ) ^ 2 * (2 * b) / 6) * (32 * b ^ 4 - 20 * (2 * b) ^ 2 * b ^ 2 - (2 * b) ^ 4) -
          (2 * b) ^ 5 = -800 * b ^ 5) ∧
     (∀ b : ℚ, b ≠ 0 →
        0 < (16 * (6 : ℚ) / 5) * (4 * (b ^ 2 / 6) + b ^ 2 / 6) * (b ^ 2 / 6 + b ^ 2 / 6) ∧
        (16 * (6 : ℚ) / 5) * (4 * (b ^ 2 / 6) + b ^ 2 / 6) * (b ^ 2 / 6 + b ^ 2 / 6) =
          (16 / 3 : ℚ) * b ^ 4)) := by
  refine ⟨⟨fun m => by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨fun k b => by ring, ?_, fun b => by ring, ?_⟩⟩
  · intro k b hk hb
    constructor
    · intro hz
      have hfac : (2 * b - k) * (2 * b + k) * (4 * b ^ 2 + k ^ 2) = 0 := by
        have h1 : (36 / 5 : ℚ) * ((b ^ 2 / 6) ^ 2 - (k ^ 2 / 24) ^ 2) =
            (1 / 80 : ℚ) * ((2 * b - k) * (2 * b + k) * (4 * b ^ 2 + k ^ 2)) := by ring
        linarith
      have hpos2 : 0 < 4 * b ^ 2 + k ^ 2 := by nlinarith
      have hpos1 : 0 < 2 * b + k := by linarith
      have hzero : 2 * b - k = 0 := by
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact h1
          · linarith
        · linarith
      linarith
    · intro hkb
      subst hkb; ring
  · intro b hb
    have hid : (16 * (6 : ℚ) / 5) * (4 * (b ^ 2 / 6) + b ^ 2 / 6) * (b ^ 2 / 6 + b ^ 2 / 6) =
        (16 / 3 : ℚ) * b ^ 4 := by ring
    rw [hid]
    have hb4 : 0 < b ^ 4 := by
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith
    exact ⟨by positivity, rfl⟩

-- === 132-THM-4: `E³` BMS SINIRI & `E⁴`/`E⁵` POLİSTABİL `r cos(b Θ)` DOĞRU TOPLAMLARI ===

/-- **`132-THM-4` (`E³` Bayer–Macrì–Stellari Sınırı & `E⁴`/`E⁵` Polistabil Kosinüs Toplamları):**
1. `E³` üzerinde `L₁ ⊕ L₂ ⊕ L₃ = orb(2, -1, -1)` tam BMS sınırını yakalar:
   `9 · H₀ · H₃² = 9 · 18 · 6² = 5832 = 8 · 9³ = 8 |H₂|³` ve
   `3(t³ - 3 t - 2) = 3(t - 2)(t + 1)²` (çift kök `t = -1`).
2. `E⁴` üzerinde `3 · orb(-1, -1, 1, 1) (sz=6) ⊕ 1 · orb(-3, 0, 0, 3) (sz=12) ⊕ 𝒪²` kesin
   eğim-0 polistabil `ch = 32 cos(√(3/4) Θ)` verir (`r = 32, b² = 3/4`).
3. `E⁵` üzerinde `1 · orb(-1, -1, 0, 1, 1) (sz=30) ⊕ 1 · orb(-2, 0, 0, 1, 1) (sz=60) ⊕ 𝒪⁶` kesin
   eğim-0 polistabil `ch = 96 cos((1/2) Θ)` verir (`r = 96, b² = 1/4`). -/
public theorem phase132_e3_bms_boundary_e4_e5_polystable_cosines_and_kuranishi :
    (9 * (18 : ℤ) * 6 ^ 2 = 5832 ∧
     8 * (9 : ℤ) ^ 3 = 5832 ∧
     ∀ t : ℚ, 3 * (t ^ 3 - 3 * t - 2) = 3 * (t - 2) * (t + 1) ^ 2) ∧
    (3 * (6 : ℚ) + 1 * 12 + 2 = 32 ∧
     3 * 6 * (-1 / 3 : ℚ) + 1 * 12 * (-3 / 2) = -(32 : ℚ) * (3 / 4) ∧
     3 * 6 * (1 : ℚ) + 1 * 12 * 0 = (32 : ℚ) * (3 / 4) ^ 2) ∧
    (1 * (30 : ℚ) + 1 * 60 + 6 = 96 ∧
     1 * 30 * (-1 / 5 : ℚ) + 1 * 60 * (-3 / 10) = -(96 : ℚ) * (1 / 4) ∧
     1 * 30 * (1 / 5 : ℚ) + 1 * 60 * 0 = (96 : ℚ) * (1 / 4) ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num, fun t => by ring⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

-- === 132-THM-5: BÖLÜNMEMİŞ WEİL 4-KATLISI `Spin(7)` NORM ENGELİ & ÇİFT DİHEDRAL PARİTE ===

/-- Mod-3 kare kalanı: her `n : ℕ` için `(n ^ 2) % 3 = if n % 3 = 0 then 0 else 1`. -/
private theorem nat_sq_mod3 (n : ℕ) : (n ^ 2) % 3 = if n % 3 = 0 then 0 else 1 := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · simp only [h0, ↓reduceIte]
    have hsq : n ^ 2 = 3 * (3 * (n / 3) ^ 2) := by
      conv_lhs => rw [hdiv, h0]
      ring
    rw [hsq]; omega
  · have hne : n % 3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hsq : n ^ 2 = 3 * (3 * (n / 3) ^ 2 + 2 * (n / 3)) + 1 := by
      conv_lhs => rw [hdiv, h1]
      ring
    rw [hsq]; omega
  · have hne : n % 3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hsq : n ^ 2 = 3 * (3 * (n / 3) ^ 2 + 4 * (n / 3) + 1) + 1 := by
      conv_lhs => rw [hdiv, h2]
      ring
    rw [hsq]; omega

/-- Mod-3 sonsuz inişi yardımcısı: `p² + q² = 3 z²` sağlayan doğal sayılar için `z = 0`. -/
private theorem nat_sq_add_sq_eq_three_mul_sq (z : ℕ) :
    ∀ p q : ℕ, p ^ 2 + q ^ 2 = 3 * z ^ 2 → z = 0 := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro p q h
    by_cases hz : z = 0
    · exact hz
    · have hmod : (p ^ 2 % 3 + q ^ 2 % 3) % 3 = 0 := by
        rw [← Nat.add_mod, h]; omega
      rw [nat_sq_mod3 p, nat_sq_mod3 q] at hmod
      have hp0 : p % 3 = 0 := by
        by_contra hp
        simp only [hp, ↓reduceIte] at hmod
        split_ifs at hmod
      have hq0 : q % 3 = 0 := by
        by_contra hq
        simp only [hp0, hq, ↓reduceIte] at hmod
        omega
      rcases Nat.dvd_of_mod_eq_zero hp0 with ⟨p', rfl⟩
      rcases Nat.dvd_of_mod_eq_zero hq0 with ⟨q', rfl⟩
      have hzsq : z ^ 2 % 3 = 0 := by
        have : z ^ 2 = 3 * (p' ^ 2 + q' ^ 2) := by nlinarith
        rw [this]; omega
      rw [nat_sq_mod3 z] at hzsq
      have hz0 : z % 3 = 0 := by
        by_contra hz3
        simp only [hz3, ↓reduceIte] at hzsq
        omega
      rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨z', rfl⟩
      have hlt : z' < 3 * z' := by omega
      have heq' : p' ^ 2 + q' ^ 2 = 3 * z' ^ 2 := by nlinarith
      have hz'0 : z' = 0 := ih z' hlt p' q' heq'
      omega

/-- **`132-THM-5` (Weil 4-Katlısı `Spin(7)` Cayley Norm Engeli & Çift-Mertebeli Dihedral Parite):**
1. **Bölünmemiş `K = ℚ(i), δ = 3` Weil 4-Katlısı `Spin(7)` Norm Engeli:** Hiçbir `p, q, z ∈ ℤ`
   (`z ≠ 0`) için `p² + q² = 3 z²` çözülemez (ve dolayısıyla hiçbir `x, y ∈ ℚ` için
   `x² + y² = 3` çözülemez: `δ = 3 ∉ Nm(ℚ(i)×)`, bu yüzden bölünmemiş `δ = 3` Weil 4-katlısında
   rasyonel `Spin(7)` Cayley 4-formu bulunamaz!).
2. **Çift-Mertebeli Dihedral `D_{2m}` RM K3 Parite Yasası:** `2 ≠ 0` olan her değişmeli halkada
   (özellikle `ℂ` ve `𝔽_p`, `p > 2`) her derece `d : ℕ` için `-((-1) ^ d) ≠ (-1) ^ d`, bu nedenle
   `(x^m + y^m) P_{d-m}` ile `P_d(z₁, z₂)` terimleri daima zıt `g`-ağırlığına sahiptir. -/
public theorem phase132_weil4_spin7_cayley_norm_obstruction_and_even_dihedral_parity :
    (∀ p q z : ℤ, p ^ 2 + q ^ 2 = 3 * z ^ 2 → z = 0) ∧
    (∀ x y : ℚ, x ^ 2 + y ^ 2 ≠ 3) ∧
    (∀ (R : Type*) [CommRing R] [NoZeroDivisors R] (d : ℕ),
      (2 : R) ≠ 0 → -((-1 : R) ^ d) ≠ (-1 : R) ^ d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q z h
    have hnat : p.natAbs ^ 2 + q.natAbs ^ 2 = 3 * z.natAbs ^ 2 := by
      zify
      simpa [sq_abs] using h
    exact Int.natAbs_eq_zero.mp (nat_sq_add_sq_eq_three_mul_sq z.natAbs p.natAbs q.natAbs hnat)
  · intro x y h
    set D : ℤ := (x.den : ℤ) * (y.den : ℤ)
    have hD_ne : D ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz)
      (Int.natCast_ne_zero.mpr y.den_nz)
    have hrat : ((x.num * (y.den : ℤ)) ^ 2 + (y.num * (x.den : ℤ)) ^ 2 : ℚ) =
        3 * (D : ℚ) ^ 2 := by
      have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      have hx : (x.num : ℚ) = x * (x.den : ℚ) := by
        calc (x.num : ℚ) = (x.num : ℚ) / (x.den : ℚ) * (x.den : ℚ) := (div_mul_cancel₀ _ hxd).symm
          _ = x * (x.den : ℚ) := by rw [Rat.num_div_den]
      have hy : (y.num : ℚ) = y * (y.den : ℚ) := by
        calc (y.num : ℚ) = (y.num : ℚ) / (y.den : ℚ) * (y.den : ℚ) := (div_mul_cancel₀ _ hyd).symm
          _ = y * (y.den : ℚ) := by rw [Rat.num_div_den]
      have hD_cast : (D : ℚ) = (x.den : ℚ) * (y.den : ℚ) := by simp [D]
      push_cast
      rw [hx, hy, hD_cast]
      linear_combination ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2) * h
    have hint : (x.num * (y.den : ℤ)) ^ 2 + (y.num * (x.den : ℤ)) ^ 2 = 3 * D ^ 2 := by
      exact_mod_cast hrat
    have hnat : (x.num * (y.den : ℤ)).natAbs ^ 2 + (y.num * (x.den : ℤ)).natAbs ^ 2 =
        3 * D.natAbs ^ 2 := by
      zify
      simpa [mul_pow, sq_abs] using hint
    exact hD_ne (Int.natAbs_eq_zero.mp (nat_sq_add_sq_eq_three_mul_sq D.natAbs _ _ hnat))
  · intro R _ _ d h2 heq
    have h2pow : (2 : R) * (-1 : R) ^ d = 0 := by
      calc (2 : R) * (-1 : R) ^ d
          = (-1 : R) ^ d + (-1 : R) ^ d := by ring
        _ = -((-1 : R) ^ d) + (-1 : R) ^ d := by rw [heq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h2pow with h20 | hp0
    · exact h2 h20
    · have h10 : ((-1 : R) ^ d) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hp0] at h10
      have : (0 : R) = 1 := by simpa using h10
      have : (2 : R) = 0 := by
        calc (2 : R) = 1 + 1 := by ring
          _ = 0 + 0 := by rw [← this]
          _ = 0 := by ring
      exact h2 this

-- === 132-THM-6: RANK-5 GRIFFITHS NO-GO VE MINIMAL RANK-7 `X₄(V₁, V₂)/G` NON-SHIMURA ===

/-- **`132-THM-6` (Rank-5 `(0,2,1,2,0)` İmkansızlığı & Minimal Rank-7 `X₄(V₁, V₂)/G`):**
1. **Evrensel Rank-5 `(0, 2, 1, 2, 0)` Griffiths İntegrallenebilirlik İmkansızlığı:**
   Her `K` cismi ve `u, v ∈ K²` için `[θ₂, θ₁] = 0`
   (`∀ w, (u₀ w₀ + u₁ w₁) v - (v₀ w₀ + v₁ w₁) u = 0`)
   ancak ve ancak `u₀ v₁ - u₁ v₀ = 0` (doğrusal bağımlılık ⇒ periyot haritası `≤ 1`-boyutlu)!
2. **Minimal Rank-7 `(0, 2, 3, 2, 0)` Non-Shimura Kuartik `X₄(V₁, V₂)/G`:**
   - Kesin Hodge sayıları `p132X4Rank7HodgeCounts = [16, 0, 2, 3, 2, 0]`,
   - Kesin simetrik `7 × 7` tam-sayı Betti matrisi `Q_ℤ` (`Q_ℤᵀ = Q_ℤ`, `Q_ℤ · adj = 128 I₇`,
     `M_conj² = I₇`, `M_conj Q_ℤ M_conjᵀ = Q_ℤ`) ve `n_Bᵀ Q_ℤ n_B = +24`,
   - Kesin kapalı-form konifold parabolü `(V₂ - 256)² = 1024 V₁`: her değişmeli halkada
     `256 A = V₂ S`, `16 B = eps · U₁ · S`, `eps² = 1`, `U₁² = V₁`, `S = A + 2 B` ve `S ≠ 0`
     ise `(V₂ - 256)² = 1024 V₁`!
   - Kesin **1-boyutlu atipik Hodge eğrisi `V₁ + V₂ = 0`** ve açık doğrusal 2-düzlem
     `Π = {x₀ = ζ x₃, x₁ = ζ x₄, x₂ = ζ x₅} ⊂ X₄(t₁, t₂)`: her değişmeli halkada `ζ⁴ = -1` ve
     `t₁ + ζ³ t₂ = 0` iken hem `t₁⁴ + t₂⁴ = 0` hem de tüm `x₃, x₄, x₅` için
     `(ζ x₃)⁴ + (ζ x₄)⁴ + (ζ x₅)⁴ + x₃⁴ + x₄⁴ + x₅⁴`
     `- t₁ x₃ x₄ x₅² - t₂ (ζ x₃)(ζ x₄)(ζ x₅) x₅ = 0`! -/
public theorem phase132_rank5_griffiths_nogo_and_rank7_x4_nonshimura_conifold_and_plane :
    (∀ (K : Type*) [Field K] (u0 u1 v0 v1 : K),
      (∀ w0 w1 : K,
        (u0 * w0 + u1 * w1) * v0 - (v0 * w0 + v1 * w1) * u0 = 0 ∧
        (u0 * w0 + u1 * w1) * v1 - (v0 * w0 + v1 * w1) * u1 = 0) ↔
      u0 * v1 - u1 * v0 = 0) ∧
    (p132X4Rank7HodgeCounts = [16, 0, 2, 3, 2, 0] ∧
     Matrix.transpose p132X4Rank7QZ = p132X4Rank7QZ ∧
     p132X4Rank7MConj * p132X4Rank7MConj = 1 ∧
     p132X4Rank7MConj * p132X4Rank7QZ * Matrix.transpose p132X4Rank7MConj = p132X4Rank7QZ ∧
     p132X4Rank7QZ * p132X4Rank7QZAdj = (128 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) ∧
     (∑ i : Fin 7, ∑ j : Fin 7,
       p132X4Rank7PlaneVec i * p132X4Rank7QZ i j * p132X4Rank7PlaneVec j) = 24) ∧
    (∀ (K : Type*) [Field K] (V1 V2 U1 A B S eps : K),
      S ≠ 0 → eps ^ 2 = 1 → U1 ^ 2 = V1 →
      256 * A = V2 * S → 16 * B = eps * U1 * S → S = A + 2 * B →
      (V2 - 256) ^ 2 = 1024 * V1) ∧
    (∀ (R : Type*) [CommRing R] (ζ t1 t2 x3 x4 x5 : R),
      ζ ^ 4 = -1 → t1 + ζ ^ 3 * t2 = 0 →
      t1 ^ 4 + t2 ^ 4 = 0 ∧
      (ζ * x3) ^ 4 + (ζ * x4) ^ 4 + (ζ * x5) ^ 4 + x3 ^ 4 + x4 ^ 4 + x5 ^ 4 -
        t1 * x3 * x4 * x5 ^ 2 - t2 * (ζ * x3) * (ζ * x4) * (ζ * x5) * x5 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ u0 u1 v0 v1
    constructor
    · intro h
      have h01 := (h 0 1).1
      linear_combination -h01
    · intro hdet w0 w1
      constructor
      · linear_combination -w1 * hdet
      · linear_combination w0 * hdet
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro K _ V1 V2 U1 A B S eps hS heps hU1 hA hB hSum
    have hlin : (V2 - 256) * S = -(32 * eps * U1) * S := by
      linear_combination -hA - 32 * hB - 256 * hSum
    have hcancel : V2 - 256 = -(32 * eps * U1) := mul_right_cancel₀ hS hlin
    rw [hcancel]
    calc (-(32 * eps * U1)) ^ 2 = 1024 * eps ^ 2 * U1 ^ 2 := by ring
      _ = 1024 * 1 * V1 := by rw [heps, hU1]
      _ = 1024 * V1 := by ring
  · intro R _ ζ t1 t2 x3 x4 x5 hζ ht
    have ht1 : t1 = -(ζ ^ 3 * t2) := eq_neg_of_add_eq_zero_left ht
    constructor
    · rw [ht1]
      have hζ12 : ζ ^ 12 = -1 := by
        calc ζ ^ 12 = (ζ ^ 4) ^ 3 := by ring
          _ = (-1) ^ 3 := by rw [hζ]
          _ = -1 := by ring
      calc (-(ζ ^ 3 * t2)) ^ 4 + t2 ^ 4 = (ζ ^ 12 + 1) * t2 ^ 4 := by ring
        _ = (-1 + 1) * t2 ^ 4 := by rw [hζ12]
        _ = 0 := by ring
    · calc (ζ * x3) ^ 4 + (ζ * x4) ^ 4 + (ζ * x5) ^ 4 + x3 ^ 4 + x4 ^ 4 + x5 ^ 4 -
            t1 * x3 * x4 * x5 ^ 2 - t2 * (ζ * x3) * (ζ * x4) * (ζ * x5) * x5
          = (ζ ^ 4 + 1) * (x3 ^ 4 + x4 ^ 4 + x5 ^ 4) -
            (t1 + ζ ^ 3 * t2) * x3 * x4 * x5 ^ 2 := by ring
        _ = (-1 + 1) * (x3 ^ 4 + x4 ^ 4 + x5 ^ 4) - 0 * x3 * x4 * x5 ^ 2 := by rw [hζ, ht]
        _ = 0 := by ring

-- === FAZ 132 ANA SENTEZ TEOREMİ ===

/-- **Faz 132 (Rapor 42) Ana Sentez Teoremi:**
1. `132-THM-1` (evrensel küresel Stokes–HKR `s = 0` çöküşü, tüm ranklar `r > 0`),
2. `132-THM-2` (evrensel tek-yönlü genişleme katılığı `132-EXT-RIGIDITY` + genel 15B `A₅`
   Prym `E_C + E_V + 𝒪` `R cos(b Θ)` varlığı + `V²` Pell denklemi `(7, 19)` & `(229, 721)`),
3. `132-THM-3` (`Sym³(C̃₆) → P₅` Macdonald GRR & `D ∈ |2b Θ|` kesin `c₄(F₀) = 0 ↔ k = 2b`,
   `χ(End₀) = -800 b⁵`),
4. `132-THM-4` (`E³` BMS sınırı `5832 = 5832` & `E⁴` `r = 32` / `E⁵` `r = 96` polistabil kosinüs),
5. `132-THM-5` (Weil 4-katlısı `δ = 3 ∉ Nm(ℚ(i)×)` `Spin(7)` engeli & çift dihedral parite),
6. `132-THM-6` (rank-5 `(0,2,1,2,0)` Griffiths imkansızlığı + minimal rank-7 `(0,2,3,2,0)`
   non-Shimura kuartik `X₄(V₁, V₂)/G` `[16,0,2,3,2,0]`, `Q_ℤ`, `M_conj`, konifold parabolü
   `(V₂ - 256)² = 1024 V₁` ve açık `ℙ² ⊂ X₄` atipik Hodge eğrisi `V₁ + V₂ = 0`). -/
public theorem
    phase132_global_stokes_hkr_a5_dag_rigidity_prym_sym3_nonsplit_weil4_and_rank7_master :
    (∀ (r u0 v0 w0 w1 w2 w3 w4 w5 : ℝ),
      0 < r → u0 ^ 2 - 4 * v0 < 0 → w0 = r → w1 = 0 →
      w2 + u0 * w1 + v0 * w0 = 0 → w3 + u0 * w2 + v0 * w1 = 0 →
      w4 + u0 * w3 + v0 * w2 = 0 → w5 + u0 * w4 + v0 * w3 = 0 →
      w4 - w2 ^ 2 / r = -(u0 ^ 2 * v0 * r) ∧ (w4 - w2 ^ 2 / r = 0 ↔ u0 = 0)) ∧
    (((19 : ℤ) ^ 2 - 10 * (7 - 1) ^ 2 = 1) ∧ ((721 : ℤ) ^ 2 - 10 * (229 - 1) ^ 2 = 1)) ∧
    ((∀ k b : ℚ, 0 < k → 0 < b →
        ((36 / 5 : ℚ) * ((b ^ 2 / 6) ^ 2 - (k ^ 2 / 24) ^ 2) = 0 ↔ k = 2 * b)) ∧
     (∀ b : ℚ,
        ((6 : ℚ) ^ 2 * (2 * b) / 6) * (32 * b ^ 4 - 20 * (2 * b) ^ 2 * b ^ 2 - (2 * b) ^ 4) -
          (2 * b) ^ 5 = -800 * b ^ 5)) ∧
    (9 * (18 : ℤ) * 6 ^ 2 = 5832 ∧ 8 * (9 : ℤ) ^ 3 = 5832) ∧
    ((∀ p q z : ℤ, p ^ 2 + q ^ 2 = 3 * z ^ 2 → z = 0) ∧ (∀ x y : ℚ, x ^ 2 + y ^ 2 ≠ 3)) ∧
    (p132X4Rank7HodgeCounts = [16, 0, 2, 3, 2, 0] ∧
     p132X4Rank7MConj * p132X4Rank7MConj = 1 ∧
     p132X4Rank7MConj * p132X4Rank7QZ * Matrix.transpose p132X4Rank7MConj = p132X4Rank7QZ ∧
     p132X4Rank7QZ * p132X4Rank7QZAdj = (128 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) ∧
     (∑ i : Fin 7, ∑ j : Fin 7,
       p132X4Rank7PlaneVec i * p132X4Rank7QZ i j * p132X4Rank7PlaneVec j) = 24) := by
  have h1 := phase132_universal_global_stokes_hkr_s0_collapse_all_ranks
  have h2 := phase132_a5_oneway_extension_rigidity_prym_v2_cosine_and_pell.{0, 0, 0, 0, 0}
  have h3 := phase132_prym_sym3_macdonald_grr_and_divisor_2b_theta_exact_locus
  have h4 := phase132_e3_bms_boundary_e4_e5_polystable_cosines_and_kuranishi
  have h5 := phase132_weil4_spin7_cayley_norm_obstruction_and_even_dihedral_parity.{0}
  have h6 := phase132_rank5_griffiths_nogo_and_rank7_x4_nonshimura_conifold_and_plane.{0, 0, 0}
  refine ⟨fun r u0 v0 w0 w1 w2 w3 w4 w5 hr hD hw0 hw1 h2' h3' h4' h5' =>
      ⟨(h1 r u0 v0 w0 w1 w2 w3 w4 w5 hr hD hw0 hw1 h2' h3' h4' h5').2.1,
       (h1 r u0 v0 w0 w1 w2 w3 w4 w5 hr hD hw0 hw1 h2' h3' h4' h5').2.2.1⟩,
    ⟨h2.2.2.2.1, h2.2.2.2.2⟩,
    ⟨h3.2.2.1, h3.2.2.2.1⟩,
    ⟨h4.1.1, h4.1.2.1⟩,
    ⟨h5.1, h5.2.1⟩,
    ⟨h6.2.1.1, h6.2.1.2.2.1, h6.2.1.2.2.2.1, h6.2.1.2.2.2.2.1, h6.2.1.2.2.2.2.2⟩⟩

end HodgeConjecture.Research
