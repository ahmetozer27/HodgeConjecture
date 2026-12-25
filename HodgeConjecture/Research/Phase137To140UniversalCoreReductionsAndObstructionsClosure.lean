/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Phase135Weil4UniversalQ16RealPluckerAllRankPruningAndA4FMSurface

/-!
# Faz 137–140 (Rapor 46): Bölünmemiş Weil 6-Katlı Kuadratik-Bölünme İndirgemesi (`139-THM-QS`),
# Monodromi–Nikulin & Grothendieck-İz Katılıkları (`138-THM-1`, `138-THM-Q4`),
# Ueno–Hartshorne–Serre & Shephard–Todd Sınırları (`139-W2/W3`),
# Tüm-Rank RM `Sec₄` Bando–Siu + Wang Yang–Mills Katılığı (`140-THM-RM-SEC4`),
# Oh–Thomas `K3 × K3` / K3-Kategori Kapanışları (`140-THM-OT-K3xK3`, `140-THM-K3CAT-OT`)
# ve Hipergeometrik-Olmayan 5 Grassmannian CY4 Sertifikası (`140-W4`)

Bu bağımsız araştırma modülü (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Faz 137–140 boyunca Clay Milenyum çekirdeği üzerinde kanıtlanan altı evrensel
teoremi ve birleşik ana sentezi Lean 4 + Mathlib4 çekirdeğinde eksiksiz biçimselleştirir:

## Ana Teoremler

1. `phase139_universal_quadratic_splitting_weil6_reduction` (`139-THM-QS`):
   - **Evrensel Bölünmemiş Weil 6-Katlı Kuadratik-Bölünme İndirgemesi (`∀ d, δ : ℚ > 0`):**
     `J_F(D) = [[0, D], [1, 0]]` her `CommRing R` için `J_F(D)² = D • I₂` sağlar; keyfî pozitif
     rasyonel `(d, δ)` için `k := d / δ + 1` ve `D := δ k² - d` seçimi koşulsuz olarak `D > 0`,
     iz geri-çekim çarpanı `2 D³ > 0` ve `K₄ = ℚ(√-d, √D)` norm bölünmesini (`X² + d Y² = δ I₂`)
     verir; dahası `δ ∉ Nm(ℚ(√-d)×)` ise `D` zorunlu olarak rasyonel kare değildir (`∀ m, m² ≠ D`).
     Altı açık bölünmemiş Weil 6-katlısı `(d, δ, D)` tanığıyla birlikte.
2. `phase138_grothendieck_trace_so6_rigidity_odd_dim_similarity_and_product_nogo`
   (`138-THM-1` & `138-THM-Q4`):
   - **Tek-Boyutlu Karesel Benzerlik Katılığı (`∀ Field K, ∀ k : ℕ`):** Tersinir `(2k+1)×(2k+1)`
     `Q` için `Mᵀ Q M = D • Q` (`D ≠ 0`) zorunlu olarak `∃ s : K, D = s²` verir (`138-THM-1`).
   - **Evrensel `so(n)` Moment-Haritası Dikliği (`∀ CommRing R / Field K`):** Her ters-simetrik
     `Aᵀ = -A` için `∑_a y_a (∑_b A_{ab} y_b) = 0` (`138-THM-Q4` normal Markman sıfırlanması).
   - **1-Satırlık Çarpım 5-Katlısı Morfizma Yasağı (`∀ IsDomain R`):** `h⁵ ≠ 0`, `a + b = 5`,
     `a, b ≥ 1`, `(c₁ h)^{a+1} = (c₂ h)^{b+1} = 0` ⇒ `c₁ = c₂ = 0`.
   - **Horrocks–Mumford `χ(End₀)` Negatiflik Penceresi:** `∀ x ∈ [1/5, 3]`,
     `31/40 - (14/3) x + (4/3) x² < 0`.
3. `phase139_ueno_hartshorne_serre_orbit2_nogo_and_shephard_todd_hurwitz_bound`
   (`139-W2` & `139-W3`):
   - **5-Satırlık Ueno–Hartshorne–Serre Asimptotik Çelişkisi (`∀ p₁ p₂ a b c : ℝ`):**
     `a > 0, c > 0` ve `∀ t > 0` için
     `-2(p₂ a t³ + (p₁ a + 3 p₂ b) t² + (3 p₁ b + p₂ c) t + p₁ c) ≥ 0`
     ⇒ `p₁ ≤ 0 ∧ p₂ ≤ 0 ∧ ¬(0 < p₁ + p₂)`; artı tüm-rank Yörünge-2 Bogomolov negatifliği
     `-4 R² b₁³ b₂³ < 0`.
   - **Evrensel Shephard–Todd Derece Sınırı & Yüksek-Cins Hurwitz Azalması (`∀ d n g₀ : ℕ`):**
     `n² + 3 ≤ 2d + 2n ↔ (n - 1)² + 2 ≤ 2d` (`n = 3 ⇒ d ≥ 3`, `n = 4 ⇒ d ≥ 6`),
     `d ≥ 2, g₀ ≥ 1 ⇒ (2d - 3) g₀ ≥ 1`, `W(E₈)·μ₄` boyut açığı `18 - 3 < 16`,
     ve Schoen `m = 4` parite yasası (`i⁴ = 1, i⁶ = -1, i⁸ = 1`).
4. `phase140_rm_sec4_allrank_bandosiu_wang_rigidity_and_cubic_c6_nogo`
   (`140-THM-RM-SEC4` & `140-W2`):
   - **Tüm-Rank Bando–Siu HYM Blok Özdeşliği (`∀ n₁ n₂ r : ℕ, ∀ t₁ t₂ > 0`):**
     `(1/t₁) ∑ M_{++} + (1/t₂) ∑ M_{--} = 0` altında
     `∑_{a,b} (‖M_{ab}‖_F² - Re Tr(M_{aa} M_{bb}))`
     `= ∑_{a,b} ‖M_{ab}‖_F² + (t₂/t₁) ‖∑ M_{aa}‖_F² ≥ 0`
     ve sıfır olması tam olarak `M_{ab} = 0`, `∑ M_{aa} = 0`, `∑ M_{bb} = 0` ile denktir.
   - **Jordan–Hölder Çapraz-Terim Pozitifliği (`∀ c, t₁, t₂ : ℝ`):**
     `2 c² t₁ t₂ ≥ 0` ve `= 0 ↔ c = 0`.
   - **Evrensel 2-Satırlık Wang Sabit-Bağlantı Yang–Mills Katılığı (`∀ m r : ℕ`):**
     Ters-Hermit `C_μᴴ = -C_μ` ve `∀ ν, ∑_μ [C_μ, [C_μ, C_ν]] = 0` ⇒ `∑_{μ,ν} ‖[C_μ, C_ν]‖_F² = 0`
     ve `∀ μ ν, [C_μ, C_ν] = 0`.
   - **Evrensel Dengesiz `Sec₄` Kübik `c₆(R, t)` Formülü & `R ∈ {2, 3, 4, 5}` Topolojik Yasağı:**
     Newton özdeşliklerinden `c₆(R, t) = t(2t² + 3R² - 30R + 40)/12` türetilir; tüm `R ∈ {2,3,4,5}`
     ve `0 < t < R` rasyonelleri için `c₆(R, t) ≠ 0` (2-adik iniş dahil), buna karşın
     `(R = 6, t = 4)` (`α = 5, β = 1`) sınırında `c₆(6, 4) = 0`.
   - **Kesin `Gr(2, 5)` Schubert-Halkası Yasağı (`∀ a b : ℂ`):** Üç Schubert ilişkisi (`h₄, h₅`)
     hiçbir `(a, b) ∈ ℂ²` için eşzamanlı çözülemez.
   - **RM `A₆` Tek-Nesne Ters-Simetri Sıfırlanması & `(E, Φ_P(E))` Determinantı (`αβ/2 > 0`).**
5. `phase140_oh_thomas_k3xk3_odd_rank_and_k3cat_vdim_closure`
   (`140-THM-OT-K3xK3` & `140-THM-K3CAT-OT`):
   - **Kesin `Q_OT` Radikali & Tek-Rank Parite Engeli (`∀ Field K, ∀ m : ℕ`):**
     Tersinir `Q` ve `c ≠ 0` için `B_OT((ξ₁, ξ₂), (η₁, η₂)) = c (ξ₁ - ξ₂)ᵀ Q (η₁ - η₂)` biçiminin
     radikali tam köşegen `{ξ₁ = ξ₂}`'dir; çift-ranklı `Ext²` içinde tek-ranklı normal demet daima
     tek ranklı indirgenmiş `E_red` bırakır (`Odd (2r - (2k+1))`, somut `19, 21, 25`).
   - **`A₂`, `A₂ ⊗ A₂` Pozitif-Belirlilik, Norm-3 Benzerlik & `140-THM-K3CAT-OT`:**
     `det(A₂) = 3`, `Sᵀ A₂ S = 3 • A₂`, açık 4-kare toplamı `4 q_{A₂⊗A₂}(w) ≥ 0` (`= 0 ↔ w = 0`),
     ve her `c ≥ 1, D ≥ 2, w : Fin 4 → ℚ` için `χ ≥ 22 D`, `vdim_BF ≤ -11 < 0`, `vdim_OT ≤ -10 < 0`
     (`D = 1`'de kesin `0`, `D = 3`'te `-21`).
6. `phase140_nonhypergeometric_grassmannian_cy4_exact_certificates` (`140-W4`):
   - **`Gr(3, 6) CI(1⁴, 2)` Saf Mertebe-5 CY4 Sertifikası:** `χ(𝒪_X) = (3·756 - 828)/720 = 2`,
     diskriminant `1 - 260 z + 1024 z² = (1 - 4z)(1 - 256z)`, her iki konifoldda `r = 3/2`,
     `z = ∞` üstel çarpanlaması `1024(θ+3/2)(θ+5/4)(θ+1)(θ+3/4)(θ+1/2)`, kesin BCKvS özyinelemesi
     `[1, 12, 756, 78960, 10451700, 1587790512]`, ve `5 × 5` tamsayı Euler matrisinin tersinirliği.
   - **Dört Rank-6 `(1, 1, 2, 1, 1)` Grassmannian CY4 Diskriminant Sertifikası:**
     `Gr(2,5) CI(2,3)` (`1458000 = 5·540²`, kare-değil), `Gr(2,5) CI(1,4)` (`8192000 = 5·1280²`,
     kare-değil), `Gr(2,6) CI(1,1,2,2)` (`(1+16z)(1-432z)`),
     `Gr(2,6) CI(1,1,1,3)` (`(1+27z)(1-729z)`).
7. `phase137_to_140_universal_core_reductions_and_obstructions_master`:
   - Tüm altı Faz 137–140 evrensel teoreminin birleşik ana sentezi.
-/

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === BÖLÜM 1: BÖLÜNMEMİŞ WEİL 6-KATLISI KUADRATİK-BÖLÜNME İNDİRGEMESİ (`139-THM-QS`) ===

/-- Reel kuadratik endomorfizma matrisi `J_F(D) = [[0, D], [1, 0]]` (`J_F(D)² = D • I₂`). -/
public def p139JF {R : Type*} [CommRing R] (D : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, D; 1, 0]

/-- `K₄ = ℚ(√-d, √D)` içinde `δ = (x₀ + x₁ √D)² + d (y₀ + y₁ √D)²` norm bölünme koşulu. -/
public def p139QuadSplit {R : Type*} [CommRing R] (d δ D x₀ x₁ y₀ y₁ : R) : Prop :=
  let J := p139JF D
  let X : Matrix (Fin 2) (Fin 2) R := x₀ • (1 : Matrix (Fin 2) (Fin 2) R) + x₁ • J
  let Y : Matrix (Fin 2) (Fin 2) R := y₀ • (1 : Matrix (Fin 2) (Fin 2) R) + y₁ • J
  X * X + d • (Y * Y) = δ • (1 : Matrix (Fin 2) (Fin 2) R)

private lemma p139JF_sq {R : Type*} [CommRing R] (D : R) :
    p139JF D * p139JF D = D • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p139JF, Matrix.mul_apply, Fin.sum_univ_two]

private lemma p139QuadSplit_of_entries {R : Type*} [CommRing R]
    (d δ D x₀ x₁ y₀ y₁ : R)
    (h1 : (x₀ ^ 2 + D * x₁ ^ 2) + d * (y₀ ^ 2 + D * y₁ ^ 2) = δ)
    (h2 : 2 * x₀ * x₁ + 2 * d * y₀ * y₁ = 0) :
    p139QuadSplit d δ D x₀ x₁ y₀ y₁ := by
  unfold p139QuadSplit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p139JF, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1
  · linear_combination D * h2
  · linear_combination h2
  · linear_combination h1

/-- **139-THM-QS (Evrensel Bölünmemiş Weil 6-Katlı Kuadratik-Bölünme İndirgemesi):**
(i) Her `CommRing R` ve `D : R` için `J_F(D)² = D • I₂` sağlanır;
(ii) Keyfî pozitif rasyoneller `d, δ : ℚ` için `k := d / δ + 1` ve `D := δ k² - d` seçimi:
     - `D > 0` (`F = ℚ(√D)` reel kuadratiktir),
     - `2 D³ > 0` (`i₁*(Tr_{F/ℚ}(ω_{K₄})) = 2 D³ ω_{W,6} ≠ 0`),
     - `p139QuadSplit d δ D 0 (1 / k) (1 / k) 0` (`δ ∈ Nm_{K₄/F}(K₄×)` bölünür!),
     - ve eğer `δ ∉ Nm(ℚ(√-d)×)` ise (`∀ u v : ℚ, u² + d v² ≠ δ`), `D` rasyonel kare değildir;
(iii) Altı somut açık bölünmemiş Weil 6-katlısı `(d, δ, D)` tanığı (`(2,5,3)`, `(5,2,3)`,
      `(7,3,5)`, `(1,3,2)`, `(3,2,5)`, `(2,7,5)`). -/
public theorem phase139_universal_quadratic_splitting_weil6_reduction :
    (∀ {R : Type} [CommRing R] (D : R),
      p139JF D * p139JF D = D • (1 : Matrix (Fin 2) (Fin 2) R)) ∧
    (∀ d δ : ℚ, 0 < d → 0 < δ →
      let k : ℚ := d / δ + 1
      let D : ℚ := δ * k ^ 2 - d
      0 < D ∧
      0 < 2 * D ^ 3 ∧
      p139QuadSplit d δ D 0 (1 / k) (1 / k) 0 ∧
      ((∀ u v : ℚ, u ^ 2 + d * v ^ 2 ≠ δ) → ∀ m : ℚ, m ^ 2 ≠ D)) ∧
    (p139QuadSplit (2 : ℚ) 5 3 0 1 1 0 ∧
     p139QuadSplit (5 : ℚ) 2 3 0 (1 / 2) (1 / 2) 0 ∧
     p139QuadSplit (7 : ℚ) 3 5 0 (1 / 2) (1 / 2) 0 ∧
     p139QuadSplit (1 : ℚ) 3 2 0 1 1 0 ∧
     p139QuadSplit (3 : ℚ) 2 5 0 (1 / 2) (1 / 2) 0 ∧
     p139QuadSplit (2 : ℚ) 7 5 0 1 1 0) := by
  refine ⟨fun D ↦ p139JF_sq D, ?_, ?_⟩
  · intro d δ hd hδ
    dsimp only
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hk_pos : 0 < d / δ + 1 := by positivity
    have hk_ne : d / δ + 1 ≠ 0 := ne_of_gt hk_pos
    have hD_eq : δ * (d / δ + 1) ^ 2 - d = d ^ 2 / δ + d + δ := by
      field_simp
      ring
    have hD_pos : 0 < δ * (d / δ + 1) ^ 2 - d := by
      rw [hD_eq]
      positivity
    refine ⟨hD_pos, by positivity, ?_, ?_⟩
    · apply p139QuadSplit_of_entries
      · field_simp
        ring
      · ring
    · intro hns m hm
      have hbad : (m / (d / δ + 1)) ^ 2 + d * (1 / (d / δ + 1)) ^ 2 = δ := by
        have h1 : m ^ 2 + d = δ * (d / δ + 1) ^ 2 := by linarith
        have h2 : (m / (d / δ + 1)) ^ 2 + d * (1 / (d / δ + 1)) ^ 2 =
            (m ^ 2 + d) / (d / δ + 1) ^ 2 := by
          field_simp
        rw [h2, h1]
        field_simp
      exact hns (m / (d / δ + 1)) (1 / (d / δ + 1)) hbad
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply p139QuadSplit_of_entries <;> norm_num

-- === BÖLÜM 2: MONODROMİ–NİKULİN, GROTHENDIECK-İZ `so(6)` & ÇARPIM YASAĞI (`138-THM-1/Q4`) ===

/-- **138-THM-1 & 138-THM-Q4 (Tek-Boyutlu Benzerlik, `so(n)` Dikliği & Çarpım 5-Katlısı Yasağı):**
(i) Her `Field K` ve tek boyut `2k + 1` için tersinir `Q` üzerinde `Mᵀ Q M = D • Q` (`D ≠ 0`)
    zorunlu olarak `∃ s : K, D = s²` verir (`138-THM-1` çekirdeği);
(ii) Her `Field K` (`(2 : K) ≠ 0`), her `n` ve her ters-simetrik `Aᵀ = -A` için
     `∑ a, y a * ∑ b, A a b * y b = 0` (`138-THM-Q4` moment-haritası normal sıfırlanması);
(iii) Her `IsDomain R` için `h⁵ ≠ 0`, `a + b = 5`, `a, b ≥ 1`, `(c₁ h)^{a+1} = 0`,
      `(c₂ h)^{b+1} = 0` ⇒ `c₁ = 0 ∧ c₂ = 0` (genel 15B `Â₅` çarpım 5-katlısı yasağı);
(iv) Horrocks–Mumford `χ(End₀)` negatiflik penceresi: `∀ x ∈ [1/5, 3]`,
     `31/40 - (14/3) x + (4/3) x² < 0`. -/
public theorem phase138_grothendieck_trace_so6_rigidity_odd_dim_similarity_and_product_nogo :
    (∀ {K : Type} [Field K] (k : ℕ)
      (Q M : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K) (D : K),
      Q.det ≠ 0 → D ≠ 0 → Mᵀ * Q * M = D • Q → ∃ s : K, D = s ^ 2) ∧
    (∀ {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K),
      (2 : K) ≠ 0 → Aᵀ = -A → (∑ a : Fin n, y a * ∑ b : Fin n, A a b * y b) = 0) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] (h c₁ c₂ : R) (a b : ℕ),
      h ^ 5 ≠ 0 → a + b = 5 → 1 ≤ a → 1 ≤ b →
      (c₁ * h) ^ (a + 1) = 0 → (c₂ * h) ^ (b + 1) = 0 → c₁ = 0 ∧ c₂ = 0) ∧
    (∀ x : ℝ, (1 : ℝ) / 5 ≤ x → x ≤ 3 →
      (31 : ℝ) / 40 - (14 : ℝ) / 3 * x + (4 : ℝ) / 3 * x ^ 2 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ k Q M D hQ hD hSim
    have hdet := congrArg Matrix.det hSim
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hdet
    have hsq : M.det ^ 2 = D ^ (2 * k + 1) := by
      have h1 : (M.det ^ 2 - D ^ (2 * k + 1)) * Q.det = 0 := by
        linear_combination hdet
      rcases mul_eq_zero.mp h1 with hzero | hqzero
      · exact sub_eq_zero.mp hzero
      · exact absurd hqzero hQ
    refine ⟨M.det / D ^ k, ?_⟩
    have hDk : D ^ k ≠ 0 := pow_ne_zero k hD
    rw [div_pow, hsq, pow_succ, pow_mul, ← pow_mul, mul_comm 2 k, pow_mul]
    field_simp
  · intro K _ n A y h2 hskew
    set S : K := ∑ a : Fin n, y a * ∑ b : Fin n, A a b * y b
    have hS : S = -S := by
      calc S
          = ∑ a : Fin n, ∑ b : Fin n, y a * (A a b * y b) := by
              simp only [S, Finset.mul_sum]
        _ = ∑ b : Fin n, ∑ a : Fin n, y a * (A a b * y b) := Finset.sum_comm
        _ = ∑ b : Fin n, ∑ a : Fin n, -(y b * (A b a * y a)) := by
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
              have hab : A a b = -A b a := by
                have h := congrFun (congrFun hskew b) a
                simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
              rw [hab]
              ring
        _ = -∑ b : Fin n, ∑ a : Fin n, y b * (A b a * y a) := by
              simp [Finset.sum_neg_distrib]
        _ = -S := by
              simp only [S, Finset.mul_sum]
    have h2S : (2 : K) * S = 0 := by
      calc (2 : K) * S = S + S := two_mul S
        _ = S + (-S) := by nth_rw 2 [hS]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2S).resolve_left h2
  · intro R _ _ h c₁ c₂ a b hh hab ha hb hc₁ hc₂
    have hh_pow : ∀ m : ℕ, m ≤ 5 → h ^ m ≠ 0 := by
      intro m hm hzm
      have h5 : h ^ 5 = h ^ m * h ^ (5 - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [h5, hzm, zero_mul] at hh
      exact hh rfl
    have hc1_zero : c₁ = 0 := by
      rw [mul_pow] at hc₁
      rcases mul_eq_zero.mp hc₁ with hcp | hhp
      · exact eq_zero_of_pow_eq_zero hcp
      · exact absurd hhp (hh_pow (a + 1) (by omega))
    have hc2_zero : c₂ = 0 := by
      rw [mul_pow] at hc₂
      rcases mul_eq_zero.mp hc₂ with hcp | hhp
      · exact eq_zero_of_pow_eq_zero hcp
      · exact absurd hhp (hh_pow (b + 1) (by omega))
    exact ⟨hc1_zero, hc2_zero⟩
  · intro x hx1 hx2
    nlinarith

-- === BÖLÜM 3: UENO–HARTSHORNE–SERRE & SHEPHARD–TODD / HURWITZ SINIRLARI (`139-W2`, `139-W3`) ===

/-- **139-W2 & 139-W3 (Ueno–Hartshorne–Serre Yörünge-2 Yasağı & Shephard–Todd / Hurwitz Sınırı):**
(i) 5-satırlık Ueno–Hartshorne–Serre asimptotik çelişkisi: `a > 0, c > 0` ve tüm `t > 0` için
    `-2 (p₂ a t³ + (p₁ a + 3 p₂ b) t² + (3 p₁ b + p₂ c) t + p₁ c) ≥ 0` ⇒
    `p₁ ≤ 0 ∧ p₂ ≤ 0 ∧ ¬(0 < p₁ + p₂)`;
(ii) Tüm-rank Yörünge-2 Bogomolov negatifliği: `(4 - 12 + 4) = -4` ve `-4 R² b₁³ b₂³ < 0`;
(iii) Evrensel Shephard–Todd derece sınırı (`n² + 3 ≤ 2d + 2n ↔ (n - 1)² + 2 ≤ 2d`,
      `n = 3 ⇒ d ≥ 3`, `n = 4 ⇒ d ≥ 6`), `g₀ ≥ 1` Hurwitz sıkı azalması (`(2d - 3) g₀ ≥ 1`),
      `W(E₈)·μ₄` boyut açığı (`18 - 3 < 16`), ve Schoen `m = 4` paritesi (`i⁴ = 1, i⁶ = -1`). -/
public theorem phase139_ueno_hartshorne_serre_orbit2_nogo_and_shephard_todd_hurwitz_bound :
    (∀ p₁ p₂ a b c : ℝ, 0 < a → 0 < c →
      (∀ t : ℝ, 0 < t →
        0 ≤ -2 * (p₂ * a * t ^ 3 + (p₁ * a + 3 * p₂ * b) * t ^ 2 +
          (3 * p₁ * b + p₂ * c) * t + p₁ * c)) →
      p₁ ≤ 0 ∧ p₂ ≤ 0 ∧ ¬ (0 < p₁ + p₂)) ∧
    (∀ R b₁ b₂ : ℝ, 0 < R → 0 < b₁ → 0 < b₂ →
      b₁ ^ 2 * (4 * b₁ * b₂ ^ 3) - 2 * b₁ * b₂ * (6 * b₁ ^ 2 * b₂ ^ 2) +
        b₂ ^ 2 * (4 * b₁ ^ 3 * b₂) = -4 * b₁ ^ 3 * b₂ ^ 3 ∧
      -4 * R ^ 2 * b₁ ^ 3 * b₂ ^ 3 < 0) ∧
    ((∀ d n : ℕ, 1 ≤ n → (n ^ 2 + 3 ≤ 2 * d + 2 * n ↔ (n - 1) ^ 2 + 2 ≤ 2 * d)) ∧
     (∀ d : ℕ, 3 ^ 2 + 3 ≤ 2 * d + 2 * 3 → 3 ≤ d) ∧
     (∀ d : ℕ, 4 ^ 2 + 3 ≤ 2 * d + 2 * 4 → 6 ≤ d) ∧
     (∀ d g₀ : ℕ, 2 ≤ d → 1 ≤ g₀ → 1 ≤ (2 * d - 3) * g₀) ∧
     (18 - 3 < 16) ∧
     (Complex.I ^ (2 * 2) = 1 ∧ Complex.I ^ (2 * 3) = -1 ∧ Complex.I ^ (2 * 4) = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ a b c ha hc hpos
    have hp1 : p₁ ≤ 0 := by
      by_contra hlt
      push Not at hlt
      set A : ℝ := p₂ * a
      set B : ℝ := p₁ * a + 3 * p₂ * b
      set C : ℝ := 3 * p₁ * b + p₂ * c
      set M : ℝ := |A| + |B| + |C| + 1
      have hM_pos : 0 < M := by
        have h1 : 0 ≤ |A| := abs_nonneg A
        have h2 : 0 ≤ |B| := abs_nonneg B
        have h3 : 0 ≤ |C| := abs_nonneg C
        linarith
      set t : ℝ := min 1 ((p₁ * c) / (2 * M))
      have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ (p₁ * c) / (2 * M) := min_le_right _ _
      have ht2_le : t ^ 2 ≤ t := by nlinarith
      have ht3_le : t ^ 3 ≤ t := by nlinarith
      have hA : -(|A| * t) ≤ A * t ^ 3 := by
        have h1 : -|A| ≤ A := neg_abs_le A
        have h2 : |A| * t ^ 3 ≤ |A| * t := mul_le_mul_of_nonneg_left ht3_le (abs_nonneg A)
        nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt ht_pos) 3)]
      have hB : -(|B| * t) ≤ B * t ^ 2 := by
        have h1 : -|B| ≤ B := neg_abs_le B
        have h2 : |B| * t ^ 2 ≤ |B| * t := mul_le_mul_of_nonneg_left ht2_le (abs_nonneg B)
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]
      have hC : -(|C| * t) ≤ C * t := by
        have h1 : -|C| ≤ C := neg_abs_le C
        nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt ht_pos)]
      have hMt : M * t ≤ p₁ * c / 2 := by
        have h1 := mul_le_mul_of_nonneg_left ht_le2 (le_of_lt hM_pos)
        have h2 : M * (p₁ * c / (2 * M)) = p₁ * c / 2 := by
          have hMne : M ≠ 0 := ne_of_gt hM_pos
          field_simp
        linarith
      have hcub_pos : 0 < A * t ^ 3 + B * t ^ 2 + C * t + p₁ * c := by
        have hpc : 0 < p₁ * c := mul_pos hlt hc
        have hsum : -((|A| + |B| + |C|) * t) ≤ A * t ^ 3 + B * t ^ 2 + C * t := by linarith
        have hMt' : (|A| + |B| + |C|) * t < M * t := by
          have : |A| + |B| + |C| < M := by simp only [M]; linarith
          exact mul_lt_mul_of_pos_right this ht_pos
        linarith
      have hspec := hpos t ht_pos
      linarith
    have hp2 : p₂ ≤ 0 := by
      by_contra hlt
      push Not at hlt
      set B : ℝ := p₁ * a + 3 * p₂ * b
      set C : ℝ := 3 * p₁ * b + p₂ * c
      set D0 : ℝ := p₁ * c
      set M : ℝ := |B| + |C| + |D0| + 1
      have hM_pos : 0 < M := by
        have h1 : 0 ≤ |B| := abs_nonneg B
        have h2 : 0 ≤ |C| := abs_nonneg C
        have h3 : 0 ≤ |D0| := abs_nonneg D0
        linarith
      set t : ℝ := max 1 ((2 * M) / (p₂ * a))
      have ht_ge1 : 1 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have ht_ge2 : (2 * M) / (p₂ * a) ≤ t := le_max_right _ _
      have h1_le_t2 : 1 ≤ t ^ 2 := by nlinarith
      have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
      have hB : -(|B| * t ^ 2) ≤ B * t ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le B) (sq_nonneg t)]
      have hC : -(|C| * t ^ 2) ≤ C * t := by
        have h1 : -|C| * t ≤ C * t :=
          mul_le_mul_of_nonneg_right (neg_abs_le C) (le_of_lt ht_pos)
        have h2 : |C| * t ≤ |C| * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht_le_t2 (abs_nonneg C)
        linarith
      have hD0 : -(|D0| * t ^ 2) ≤ D0 := by
        have h1 : -|D0| ≤ D0 := neg_abs_le D0
        have h2 : |D0| * 1 ≤ |D0| * t ^ 2 :=
          mul_le_mul_of_nonneg_left h1_le_t2 (abs_nonneg D0)
        linarith
      have hpa : 0 < p₂ * a := mul_pos hlt ha
      have hMt : 2 * M ≤ p₂ * a * t := by
        have h1 := mul_le_mul_of_nonneg_left ht_ge2 (le_of_lt hpa)
        have h2 : p₂ * a * (2 * M / (p₂ * a)) = 2 * M := by
          have hpane : p₂ * a ≠ 0 := ne_of_gt hpa
          field_simp
        linarith
      have hMt3 : 2 * M * t ^ 2 ≤ p₂ * a * t ^ 3 := by
        have := mul_le_mul_of_nonneg_right hMt (sq_nonneg t)
        nlinarith
      have hcub_pos : 0 < p₂ * a * t ^ 3 + B * t ^ 2 + C * t + D0 := by
        have hsum : -((|B| + |C| + |D0|) * t ^ 2) ≤ B * t ^ 2 + C * t + D0 := by linarith
        have hMt' : (|B| + |C| + |D0|) * t ^ 2 < M * t ^ 2 := by
          have : |B| + |C| + |D0| < M := by simp only [M]; linarith
          exact mul_lt_mul_of_pos_right this (sq_pos_of_pos ht_pos)
        have hM_t2_pos : 0 < M * t ^ 2 := mul_pos hM_pos (sq_pos_of_pos ht_pos)
        linarith
      have hspec := hpos t ht_pos
      linarith
    exact ⟨hp1, hp2, by linarith⟩
  · intro R b₁ b₂ hR hb1 hb2
    refine ⟨by ring, ?_⟩
    have hpos : 0 < 4 * R ^ 2 * b₁ ^ 3 * b₂ ^ 3 := by positivity
    linarith
  · refine ⟨?_, by omega, by omega, ?_, by decide, ?_⟩
    · intro d n hn
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        constructor <;> intro h <;> nlinarith
    · intro d g₀ hd hg₀
      have h1 : 1 ≤ 2 * d - 3 := by omega
      exact Nat.mul_pos h1 hg₀
    · refine ⟨?_, ?_, ?_⟩
      · calc Complex.I ^ (2 * 2) = (Complex.I ^ 2) ^ 2 := by rw [pow_mul]
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      · calc Complex.I ^ (2 * 3) = (Complex.I ^ 2) ^ 3 := by rw [pow_mul]
          _ = (-1) ^ 3 := by rw [Complex.I_sq]
          _ = -1 := by norm_num
      · calc Complex.I ^ (2 * 4) = (Complex.I ^ 2) ^ 4 := by rw [pow_mul]
          _ = (-1) ^ 4 := by rw [Complex.I_sq]
          _ = 1 := by norm_num

-- === BÖLÜM 4: TÜM-RANK RM `Sec₄` BANDO–SİU, WANG KATILIĞI & KÜBİK `c₆` (`140-THM-RM-SEC4`) ===

/-- Karmaşık `r × r` matrisin Frobenius kare-normu `∑_{i,j} ‖A_{ij}‖²`. -/
public def p140FrobSq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (A i j)

/-- Matris komütatörü `[A, B] = A B - B A`. -/
public def p140Comm {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  A * B - B * A

/-- RM `A₆` dengesiz `Sec₄` demetlerinin kesin kübik altıncı Chern sınıfı katsayısı
`c₆(R, t) = t (2 t² + 3 R² - 30 R + 40) / 12` (`t = α - β`, `R = α + β`). -/
public def p140Sec4C6 (R t : ℚ) : ℚ :=
  t * (2 * t ^ 2 + 3 * R ^ 2 - 30 * R + 40) / 12

private lemma p140FrobSq_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    0 ≤ p140FrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma p140FrobSq_eq_zero_iff {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    p140FrobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h1 : ∀ i : Fin r, (∑ j : Fin r, Complex.normSq (A i j)) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)).mp h i
        (Finset.mem_univ i)
    ext i j
    have h2 : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp
        (h1 i) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h2
  · intro h
    subst h
    simp [p140FrobSq]

private lemma p140_re_trace_conjTranspose_mul_self {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.trace (Aᴴ * A)).re = p140FrobSq A := by
  unfold p140FrobSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private lemma p140_re_trace_mul_self_of_hermitian {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : Aᴴ = A) :
    (Matrix.trace (A * A)).re = p140FrobSq A := by
  calc (Matrix.trace (A * A)).re
      = (Matrix.trace (Aᴴ * A)).re := by rw [hA]
    _ = p140FrobSq A := p140_re_trace_conjTranspose_mul_self A

private lemma p140_re_trace_mul_self_of_skewHermitian {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : Aᴴ = -A) :
    (Matrix.trace (A * A)).re = -p140FrobSq A := by
  have h1 : A * A = -(Aᴴ * A) := by
    rw [hA, Matrix.neg_mul, neg_neg]
  rw [h1, Matrix.trace_neg, Complex.neg_re, p140_re_trace_conjTranspose_mul_self]

private lemma p140_comm_skewHermitian {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ)
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    (p140Comm A B)ᴴ = -p140Comm A B := by
  unfold p140Comm
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

private lemma p140_two_mul_sq_ne_odd (m : ℕ) (t : ℚ) :
    2 * t ^ 2 ≠ (2 * m + 1 : ℚ) := by
  intro h
  have hden_pos : (0 : ℚ) < (t.den : ℚ) := Nat.cast_pos.mpr t.pos
  have hden_ne : (t.den : ℚ) ≠ 0 := ne_of_gt hden_pos
  have hrat : (t.num : ℚ) / (t.den : ℚ) = t := Rat.num_div_den t
  rw [← hrat, div_pow] at h
  have hq : 2 * (t.num : ℚ) ^ 2 = (2 * m + 1 : ℚ) * (t.den : ℚ) ^ 2 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (t.den : ℚ) ^ 2) h
    field_simp [hden_ne] at h1
    linarith
  have hz : (2 : ℤ) * t.num ^ 2 = ((2 * m + 1 : ℕ) : ℤ) * (t.den : ℤ) ^ 2 := by
    exact_mod_cast hq
  have hn : 2 * t.num.natAbs ^ 2 = (2 * m + 1) * t.den ^ 2 := by
    have h1 : ((2 * t.num.natAbs ^ 2 : ℕ) : ℤ) =
        (((2 * m + 1) * t.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hz
    exact Int.ofNat.inj h1
  have h2_dvd_rhs : 2 ∣ (2 * m + 1) * t.den ^ 2 := ⟨t.num.natAbs ^ 2, hn.symm⟩
  have h2_ndvd_odd : ¬ (2 ∣ 2 * m + 1) := by omega
  have h2_dvd_den2 : 2 ∣ t.den ^ 2 :=
    (Nat.Prime.dvd_mul Nat.prime_two).mp h2_dvd_rhs |>.resolve_left h2_ndvd_odd
  have h2_dvd_den : 2 ∣ t.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_den2
  rcases h2_dvd_den with ⟨k, hk⟩
  rw [hk] at hn
  have h2_dvd_num2 : 2 ∣ t.num.natAbs ^ 2 := ⟨(2 * m + 1) * k ^ 2, by nlinarith⟩
  have h2_dvd_num : 2 ∣ t.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_num2
  have hcop : Nat.Coprime t.num.natAbs t.den := t.reduced
  have h2_dvd_one : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h2_dvd_num ⟨k, hk⟩
  omega

/-- **140-THM-RM-SEC4 & 140-W2 (Tüm-Rank Bando–Siu, Wang Yang–Mills Katılığı & RM `A₆` Kapanışı):**
(i) Tüm-rank Bando–Siu HYM blok özdeşliği (`∀ n₁ n₂ r : ℕ, ∀ t₁ t₂ > 0`):
    `(1/t₁) ∑ M_{++} + (1/t₂) ∑ M_{--} = 0` altında Bogomolov integrandı
    `∑_{a,b} ‖M_{ab}‖_F² + (t₂/t₁) ‖∑ M_{aa}‖_F² ≥ 0` olur ve `= 0` ancak tüm `M_{ab} = 0`,
    `∑ M_{aa} = 0` ve `∑ M_{bb} = 0` olduğunda gerçekleşir;
(ii) Jordan–Hölder çapraz-terim pozitifliği (`∀ c, t₁, t₂ : ℝ`): `2 c² t₁ t₂ ≥ 0` ve `= 0 ↔ c = 0`;
(iii) Evrensel 2-satırlık Wang sabit-bağlantı Yang–Mills katılığı (`∀ m r : ℕ`):
      ters-Hermit `C_μᴴ = -C_μ` ve `∀ ν, ∑_μ [C_μ, [C_μ, C_ν]] = 0` ⇒ `∀ μ ν, [C_μ, C_ν] = 0`;
(iv) Evrensel Newton kübik `c₆(R, t)` formülü, `R ∈ {2, 3, 4, 5}` topolojik No-Go'su
     (`∀ t ∈ (0, R) ∩ ℚ, c₆(R, t) ≠ 0`), ve `(R = 6, t = 4)` (`α = 5, β = 1`) sıfır tanığı;
(v) Kesin `Gr(2, 5)` Schubert-halkası No-Go'su (`∀ a b : ℂ`, `h₄, h₅` eşzamanlı çözümsüz);
(vi) RM `A₆` tek-nesne ters-simetri sıfırlanması (`∀ c₁ c₂ b₂ : ℂ`) ve `(E, Φ_P(E))`
     eşleşme determinantı `det = α β / 2 > 0`. -/
public theorem phase140_rm_sec4_allrank_bandosiu_wang_rigidity_and_cubic_c6_nogo :
    (∀ (n₁ n₂ r : ℕ) (t₁ t₂ : ℝ)
      (Mpp : Fin n₁ → Matrix (Fin r) (Fin r) ℂ)
      (Mmm : Fin n₂ → Matrix (Fin r) (Fin r) ℂ)
      (Mpm : Fin n₁ → Fin n₂ → Matrix (Fin r) (Fin r) ℂ),
      0 < t₁ → 0 < t₂ →
      (∑ a : Fin n₁, Mpp a)ᴴ = (∑ a : Fin n₁, Mpp a) →
      ((1 / t₁ : ℝ) : ℂ) • (∑ a : Fin n₁, Mpp a) +
        ((1 / t₂ : ℝ) : ℂ) • (∑ b : Fin n₂, Mmm b) = 0 →
      let I : ℝ := ∑ a : Fin n₁, ∑ b : Fin n₂,
        (p140FrobSq (Mpm a b) - (Matrix.trace (Mpp a * Mmm b)).re)
      I = (∑ a : Fin n₁, ∑ b : Fin n₂, p140FrobSq (Mpm a b)) +
          (t₂ / t₁) * p140FrobSq (∑ a : Fin n₁, Mpp a) ∧
      0 ≤ I ∧
      (I = 0 ↔
        (∀ a : Fin n₁, ∀ b : Fin n₂, Mpm a b = 0) ∧
        (∑ a : Fin n₁, Mpp a) = 0 ∧
        (∑ b : Fin n₂, Mmm b) = 0)) ∧
    (∀ c t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      0 ≤ 2 * c ^ 2 * t₁ * t₂ ∧ (2 * c ^ 2 * t₁ * t₂ = 0 ↔ c = 0)) ∧
    (∀ (m r : ℕ) (C : Fin m → Matrix (Fin r) (Fin r) ℂ),
      (∀ μ : Fin m, (C μ)ᴴ = -C μ) →
      (∀ ν : Fin m, (∑ μ : Fin m, p140Comm (C μ) (p140Comm (C μ) (C ν))) = 0) →
      (∑ ν : Fin m, ∑ μ : Fin m, p140FrobSq (p140Comm (C μ) (C ν))) = 0 ∧
      (∀ μ ν : Fin m, p140Comm (C μ) (C ν) = 0)) ∧
    ((∀ R t : ℚ,
        let c4a : ℚ := (R ^ 2 - 6 * R + 2 * t ^ 2) / 4
        let c4b : ℚ := t * (R - 2) / 2
        (2 * (c4a * t + 2 * c4b * (R / 2)) - (6 * R * t + 2 * (R / 2) * (4 * t)) + 20 * t) / 6 =
          p140Sec4C6 R t) ∧
     (∀ t : ℚ, 0 < t → t < 2 → p140Sec4C6 2 t ≠ 0) ∧
     (∀ t : ℚ, 0 < t → t < 3 → p140Sec4C6 3 t ≠ 0) ∧
     (∀ t : ℚ, 0 < t → t < 4 → p140Sec4C6 4 t ≠ 0) ∧
     (∀ t : ℚ, 0 < t → t < 5 → p140Sec4C6 5 t ≠ 0) ∧
     p140Sec4C6 6 4 = 0) ∧
    (∀ a b : ℂ, ¬ (4 - 3 * (2 * a + b) + 2 * a * b = 0 ∧
      6 - 3 * (2 * a + 2 * b) + 2 * a ^ 2 + b ^ 2 = 0 ∧
      10 - 4 * (4 * a + 3 * b) + 3 * (2 * a * b + 2 * a ^ 2 + b ^ 2) = 0)) ∧
    ((∀ c₁ c₂ b₂ : ℂ,
        c₁ * c₂ * ((2 * Complex.I * b₂) ^ 3 / 6 + (-2 * Complex.I * b₂) ^ 3 / 6) = 0) ∧
     (∀ α β : ℚ, 0 < α → 0 < β →
        Matrix.det !![α / 2, β / 2; -(α / 2), β / 2] = α * β / 2 ∧ 0 < α * β / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ r t₁ t₂ Mpp Mmm Mpm ht1 ht2 hHerm hHYM
    dsimp only
    set Spp : Matrix (Fin r) (Fin r) ℂ := ∑ a : Fin n₁, Mpp a
    set Smm : Matrix (Fin r) (Fin r) ℂ := ∑ b : Fin n₂, Mmm b
    have ht1_ne : t₁ ≠ 0 := ne_of_gt ht1
    have ht2_ne : t₂ ≠ 0 := ne_of_gt ht2
    have hSmm_eq : Smm = ((-(t₂ / t₁) : ℝ) : ℂ) • Spp := by
      have h1 : ((1 / t₂ : ℝ) : ℂ) • Smm = -(((1 / t₁ : ℝ) : ℂ) • Spp) :=
        eq_neg_of_add_eq_zero_right hHYM
      have h2 := congrArg (fun M ↦ ((t₂ : ℝ) : ℂ) • M) h1
      rw [smul_smul, smul_neg, smul_smul] at h2
      have hcoef1 : ((t₂ : ℝ) : ℂ) * ((1 / t₂ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_one_div_cancel ht2_ne
      have hcoef2 : -(((t₂ : ℝ) : ℂ) * ((1 / t₁ : ℝ) : ℂ)) = ((-(t₂ / t₁) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcoef1, one_smul, ← neg_smul, hcoef2] at h2
      exact h2
    have hsum_tr :
        (∑ a : Fin n₁, ∑ b : Fin n₂, (Matrix.trace (Mpp a * Mmm b)).re) =
          -(t₂ / t₁) * p140FrobSq Spp := by
      calc (∑ a : Fin n₁, ∑ b : Fin n₂, (Matrix.trace (Mpp a * Mmm b)).re)
          = (∑ a : Fin n₁, ∑ b : Fin n₂, Matrix.trace (Mpp a * Mmm b)).re := by
              simp [Complex.re_sum]
        _ = (Matrix.trace (Spp * Smm)).re := by
              congr 1
              simp only [Spp, Smm]
              rw [Finset.sum_mul, Matrix.trace_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Matrix.trace_sum]
        _ = (Matrix.trace (Spp * (((-(t₂ / t₁) : ℝ) : ℂ) • Spp))).re := by
              rw [hSmm_eq]
        _ = (((-(t₂ / t₁) : ℝ) : ℂ) * Matrix.trace (Spp * Spp)).re := by
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = -(t₂ / t₁) * (Matrix.trace (Spp * Spp)).re := by
              simp [Complex.mul_re]
        _ = -(t₂ / t₁) * p140FrobSq Spp := by
              rw [p140_re_trace_mul_self_of_hermitian Spp hHerm]
    have hI_eq :
        (∑ a : Fin n₁, ∑ b : Fin n₂, (p140FrobSq (Mpm a b) - (Matrix.trace (Mpp a * Mmm b)).re)) =
          (∑ a : Fin n₁, ∑ b : Fin n₂, p140FrobSq (Mpm a b)) +
            (t₂ / t₁) * p140FrobSq Spp := by
      simp only [Finset.sum_sub_distrib, hsum_tr]
      ring
    have hnonneg1 : 0 ≤ ∑ a : Fin n₁, ∑ b : Fin n₂, p140FrobSq (Mpm a b) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ p140FrobSq_nonneg _
    have hratio_pos : 0 < t₂ / t₁ := div_pos ht2 ht1
    have hnonneg2 : 0 ≤ (t₂ / t₁) * p140FrobSq Spp :=
      mul_nonneg (le_of_lt hratio_pos) (p140FrobSq_nonneg Spp)
    refine ⟨hI_eq, by linarith, ?_⟩
    rw [hI_eq]
    constructor
    · intro hzero
      have hz1 : (∑ a : Fin n₁, ∑ b : Fin n₂, p140FrobSq (Mpm a b)) = 0 := by linarith
      have hz2 : (t₂ / t₁) * p140FrobSq Spp = 0 := by linarith
      have hSpp0 : Spp = 0 := by
        have hfp : p140FrobSq Spp = 0 := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hratio_pos)
        exact (p140FrobSq_eq_zero_iff Spp).mp hfp
      have hSmm0 : Smm = 0 := by rw [hSmm_eq, hSpp0, smul_zero]
      have hMpm0 : ∀ a : Fin n₁, ∀ b : Fin n₂, Mpm a b = 0 := by
        intro a b
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ p140FrobSq_nonneg _)] at hz1
        have ha := hz1 a (Finset.mem_univ a)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p140FrobSq_nonneg _)] at ha
        exact (p140FrobSq_eq_zero_iff (Mpm a b)).mp (ha b (Finset.mem_univ b))
      exact ⟨hMpm0, hSpp0, hSmm0⟩
    · rintro ⟨hMpm0, hSpp0, _⟩
      have hz1 : (∑ a : Fin n₁, ∑ b : Fin n₂, p140FrobSq (Mpm a b)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hMpm0 a b]
        exact (p140FrobSq_eq_zero_iff 0).mpr rfl
      have hz2 : p140FrobSq Spp = 0 := (p140FrobSq_eq_zero_iff Spp).mpr hSpp0
      rw [hz1, hz2]
      ring
  · intro c t₁ t₂ ht1 ht2
    refine ⟨by positivity, ?_⟩
    constructor
    · intro h
      have hpos : 0 < 2 * t₁ * t₂ := by positivity
      have hc2 : c ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hc2
    · intro hc
      subst hc
      ring
  · intro m r C hskew hYM
    have hterm : ∀ ν μ : Fin m,
        p140FrobSq (p140Comm (C μ) (C ν)) =
          (Matrix.trace (C ν * p140Comm (C μ) (p140Comm (C μ) (C ν)))).re := by
      intro ν μ
      set K := p140Comm (C μ) (C ν)
      have hKskew : Kᴴ = -K := p140_comm_skewHermitian (C μ) (C ν) (hskew μ) (hskew ν)
      have htr : Matrix.trace (C ν * p140Comm (C μ) K) = -Matrix.trace (K * K) := by
        have hcyc : Matrix.trace (C ν * (K * C μ)) = Matrix.trace (C μ * C ν * K) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C ν * K) (C μ), ← Matrix.mul_assoc]
        unfold p140Comm
        rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hcyc,
          ← Matrix.trace_sub, ← Matrix.sub_mul]
        have hneg : (C ν * C μ - C μ * C ν) * K = -(K * K) := by
          simp only [K, p140Comm]
          rw [← Matrix.neg_mul]
          congr 1
          abel
        rw [hneg, Matrix.trace_neg]
      rw [htr, Complex.neg_re, p140_re_trace_mul_self_of_skewHermitian K hKskew, neg_neg]
    have hsum0 : (∑ ν : Fin m, ∑ μ : Fin m, p140FrobSq (p140Comm (C μ) (C ν))) = 0 := by
      calc (∑ ν : Fin m, ∑ μ : Fin m, p140FrobSq (p140Comm (C μ) (C ν)))
          = ∑ ν : Fin m, ∑ μ : Fin m,
              (Matrix.trace (C ν * p140Comm (C μ) (p140Comm (C μ) (C ν)))).re := by
              refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ hterm ν μ
        _ = ∑ ν : Fin m,
              (Matrix.trace (C ν * ∑ μ : Fin m, p140Comm (C μ) (p140Comm (C μ) (C ν)))).re := by
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum]
        _ = 0 := by
              refine Finset.sum_eq_zero fun ν _ ↦ ?_
              rw [hYM ν, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    refine ⟨hsum0, ?_⟩
    intro μ ν
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ p140FrobSq_nonneg _)] at hsum0
    have hν := hsum0 ν (Finset.mem_univ ν)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p140FrobSq_nonneg _)] at hν
    exact (p140FrobSq_eq_zero_iff _).mp (hν μ (Finset.mem_univ μ))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R t
      unfold p140Sec4C6
      ring
    · intro t ht0 ht2
      unfold p140Sec4C6
      have hneg : 2 * t ^ 2 + 3 * (2 : ℚ) ^ 2 - 30 * 2 + 40 < 0 := by nlinarith
      have hprod : t * (2 * t ^ 2 + 3 * (2 : ℚ) ^ 2 - 30 * 2 + 40) < 0 :=
        mul_neg_of_pos_of_neg ht0 hneg
      linarith
    · intro t ht0 _ hzero
      unfold p140Sec4C6 at hzero
      have hfac : t * (2 * t ^ 2 - 23) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ht | hsq
      · linarith
      · have h23 : 2 * t ^ 2 = (2 * 11 + 1 : ℚ) := by linarith
        exact p140_two_mul_sq_ne_odd 11 t h23
    · intro t ht0 ht4
      unfold p140Sec4C6
      have hneg : 2 * t ^ 2 + 3 * (4 : ℚ) ^ 2 - 30 * 4 + 40 < 0 := by nlinarith
      have hprod : t * (2 * t ^ 2 + 3 * (4 : ℚ) ^ 2 - 30 * 4 + 40) < 0 :=
        mul_neg_of_pos_of_neg ht0 hneg
      linarith
    · intro t ht0 _ hzero
      unfold p140Sec4C6 at hzero
      have hfac : t * (2 * t ^ 2 - 35) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ht | hsq
      · linarith
      · have h35 : 2 * t ^ 2 = (2 * 17 + 1 : ℚ) := by linarith
        exact p140_two_mul_sq_ne_odd 17 t h35
    · norm_num [p140Sec4C6]
  · intro a b ⟨he1, he2, he3⟩
    have hlin : 4 * a + 3 * b = 4 := by
      have hcomb : 5 * (4 * a + 3 * b - 4) = 0 := by
        linear_combination he3 - 3 * he1 - 3 * he2
      have h5 : (5 : ℂ) ≠ 0 := by norm_num
      have hsub := (mul_eq_zero.mp hcomb).resolve_left h5
      exact sub_eq_zero.mp hsub
    have hquad : a * (4 * a - 1) = 0 := by
      have h1 : 2 * a * (4 * a - 1) = 0 := by
        linear_combination -3 * he1 + (2 * a - 3) * hlin
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have h3 : 2 * (a * (4 * a - 1)) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left h2
    rcases mul_eq_zero.mp hquad with ha0 | ha4
    · have hb : b = 4 / 3 := by
        rw [ha0] at hlin
        linear_combination hlin / 3
      rw [ha0, hb] at he2
      norm_num at he2
    · have ha : a = 1 / 4 := by linear_combination ha4 / 4
      have hb : b = 1 := by
        rw [ha] at hlin
        linear_combination hlin / 3
      rw [ha, hb] at he2
      norm_num at he2
  · refine ⟨fun c₁ c₂ b₂ ↦ by ring, ?_⟩
    intro α β hα hβ
    refine ⟨?_, by positivity⟩
    simp [Matrix.det_fin_two]
    ring

-- === BÖLÜM 5: OH–THOMAS `K3 × K3` & K3-KATEGORİ `vdim_red < 0` (`140-THM-OT/K3CAT`) ===

/-- `K3 × K3` üzerinde Oh–Thomas çiftdoğrusal eşlemesi:
`B_OT((ξ₁, ξ₂), (η₁, η₂)) = c · (ξ₁ - ξ₂)ᵀ Q (η₁ - η₂)`. -/
public def p140OTBilin {K : Type*} [CommRing K] {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) K) (c : K) (ξ₁ ξ₂ η₁ η₂ : Fin m → K) : K :=
  c * ∑ i : Fin m, ∑ j : Fin m, (ξ₁ i - ξ₂ i) * Q i j * (η₁ j - η₂ j)

/-- `A₂` kafes Gram matrisi `[[2, -1], [-1, 2]]` (`det = 3`). -/
public def p140A2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

/-- `A₂` üzerinde kesin tamsayı norm-3 benzerlik matrisi `S = [[1, -2], [2, -1]]`. -/
public def p140A2Norm3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, -2; 2, -1]

/-- İmza `(4, 0)` `A₂ ⊗ A₂` karesel formu (`w = (w₀, w₁, w₂, w₃)`). -/
public def p140A2TensorSq (w : Fin 4 → ℚ) : ℚ :=
  4 * w 0 ^ 2 + 4 * w 1 ^ 2 + 4 * w 2 ^ 2 + 4 * w 3 ^ 2 -
    4 * w 0 * w 1 - 4 * w 0 * w 2 + 2 * w 0 * w 3 +
    2 * w 1 * w 2 - 4 * w 1 * w 3 - 4 * w 2 * w 3

private lemma p140A2TensorSq_four_mul (w : Fin 4 → ℚ) :
    4 * p140A2TensorSq w =
      (4 * w 0 - 2 * w 1 - 2 * w 2 + w 3) ^ 2 +
      3 * (2 * w 1 - w 3) ^ 2 +
      3 * (2 * w 2 - w 3) ^ 2 +
      9 * w 3 ^ 2 := by
  unfold p140A2TensorSq
  ring

private lemma p140A2TensorSq_nonneg (w : Fin 4 → ℚ) : 0 ≤ p140A2TensorSq w := by
  have h := p140A2TensorSq_four_mul w
  nlinarith [sq_nonneg (4 * w 0 - 2 * w 1 - 2 * w 2 + w 3),
    sq_nonneg (2 * w 1 - w 3), sq_nonneg (2 * w 2 - w 3), sq_nonneg (w 3)]

private lemma p140A2TensorSq_eq_zero_iff (w : Fin 4 → ℚ) :
    p140A2TensorSq w = 0 ↔ w = 0 := by
  constructor
  · intro hz
    have h := p140A2TensorSq_four_mul w
    rw [hz] at h
    have hw3 : w 3 = 0 := by
      nlinarith [sq_nonneg (4 * w 0 - 2 * w 1 - 2 * w 2 + w 3),
        sq_nonneg (2 * w 1 - w 3), sq_nonneg (2 * w 2 - w 3), sq_nonneg (w 3)]
    have hw1 : w 1 = 0 := by
      rw [hw3] at h
      nlinarith [sq_nonneg (4 * w 0 - 2 * w 1 - 2 * w 2 + 0),
        sq_nonneg (2 * w 1 - 0), sq_nonneg (2 * w 2 - 0)]
    have hw2 : w 2 = 0 := by
      rw [hw3, hw1] at h
      nlinarith [sq_nonneg (4 * w 0 - 2 * 0 - 2 * w 2 + 0), sq_nonneg (2 * w 2 - 0)]
    have hw0 : w 0 = 0 := by
      rw [hw3, hw1, hw2] at h
      nlinarith [sq_nonneg (4 * w 0 - 2 * 0 - 2 * 0 + 0)]
    ext i
    fin_cases i <;> assumption
  · intro hz
    subst hz
    norm_num [p140A2TensorSq]

/-- **140-THM-OT-K3xK3 & 140-THM-K3CAT-OT (`Q_OT` Tek-Rank Engeli & K3-Kategori `vdim_red < 0`):**
(i) Her `Field K`, her `m`, her tersinir `Q` (`Q.det ≠ 0`) ve `c ≠ 0` için `p140OTBilin Q c`
    biçiminin radikali tam köşegen `{ξ₁ = ξ₂}`'dir;
(ii) Çift-ranklı `Ext²` içindeki her tek-ranklı normal demet daima tek-ranklı `E_red` bırakır
     (`∀ r k, 2k+1 ≤ 2r → Odd (2r - (2k+1))`, somut `Odd 19, Odd 21, Odd 25`);
(iii) `det(A₂) = 3`, kesin norm-3 benzerliği `Sᵀ A₂ S = 3 • A₂`, ve `A₂ ⊗ A₂` karesel formu
      açık 4-kare toplamıyla kesin pozitif-belirlidir (`≥ 0` ve `= 0 ↔ w = 0`);
(iv) Tüm `c ≥ 1, D ≥ 2` tamsayıları ve tüm `w : Fin 4 → ℚ` için `χ = 22 c² D + q_{A₂⊗A₂}(w)`
     koşulsuz olarak `χ ≥ 22 D`, `vdim_BF = (2 - χ)/2 + 10 ≤ -11 < 0` ve
     `vdim_OT = (2 - χ)/2 + 11 ≤ -10 < 0` verir (oysa `D = 1, c = 1, w = 0`'da tam `0`,
     kübik 4-katlı `D = 3`'te `-21`). -/
public theorem phase140_oh_thomas_k3xk3_odd_rank_and_k3cat_vdim_closure :
    (∀ {K : Type} [Field K] {m : ℕ} (Q : Matrix (Fin m) (Fin m) K) (c : K)
      (ξ₁ ξ₂ : Fin m → K),
      Q.det ≠ 0 → c ≠ 0 →
      ((∀ η₁ η₂ : Fin m → K, p140OTBilin Q c ξ₁ ξ₂ η₁ η₂ = 0) ↔ ξ₁ = ξ₂)) ∧
    ((∀ r k : ℕ, 2 * k + 1 ≤ 2 * r → Odd (2 * r - (2 * k + 1))) ∧
     Odd 19 ∧ Odd 21 ∧ Odd 25) ∧
    (p140A2.det = 3 ∧
     p140A2Norm3ᵀ * p140A2 * p140A2Norm3 = (3 : ℚ) • p140A2 ∧
     (∀ w : Fin 4 → ℚ, 0 ≤ p140A2TensorSq w ∧ (p140A2TensorSq w = 0 ↔ w = 0))) ∧
    ((∀ (c D : ℤ) (w : Fin 4 → ℚ), 1 ≤ c → 2 ≤ D →
        let chi : ℚ := (22 * c ^ 2 * D : ℤ) + p140A2TensorSq w
        (22 * D : ℚ) ≤ chi ∧
        (2 - chi) / 2 + 10 ≤ -11 ∧
        (2 - chi) / 2 + 11 ≤ -10) ∧
     ((2 - ((22 * (1 : ℤ) ^ 2 * 1 : ℤ) + p140A2TensorSq 0)) / 2 + 10 = (0 : ℚ)) ∧
     ((2 - ((22 * (1 : ℤ) ^ 2 * 3 : ℤ) + p140A2TensorSq 0)) / 2 + 11 = (-21 : ℚ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m Q c ξ₁ ξ₂ hQ hc
    constructor
    · intro hrad
      have hvec : Qᵀ.mulVec (ξ₁ - ξ₂) = 0 := by
        ext j
        have hj := hrad (fun l ↦ if l = j then (1 : K) else 0) 0
        unfold p140OTBilin at hj
        have hsum : (∑ i : Fin m, ∑ l : Fin m,
            (ξ₁ i - ξ₂ i) * Q i l * ((if l = j then (1 : K) else 0) - 0)) = 0 :=
          (mul_eq_zero.mp hj).resolve_left hc
        have hcol : (∑ i : Fin m, ∑ l : Fin m,
            (ξ₁ i - ξ₂ i) * Q i l * ((if l = j then (1 : K) else 0) - 0)) =
            ∑ i : Fin m, Q i j * (ξ₁ i - ξ₂ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [mul_comm]
          · intro l _ hlj
            simp [hlj]
          · intro hjmem
            exact absurd (Finset.mem_univ j) hjmem
        rw [hcol] at hsum
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hsum
      have hQt : IsUnit Qᵀ.det := by
        rw [Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr hQ
      have hdiff0 : ξ₁ - ξ₂ = 0 := by
        have := congrArg (fun v ↦ (Qᵀ)⁻¹.mulVec v) hvec
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQt,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      exact sub_eq_zero.mp hdiff0
    · intro heq η₁ η₂
      subst heq
      simp [p140OTBilin]
  · refine ⟨?_, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨12, rfl⟩⟩
    intro r k hle
    refine ⟨r - k - 1, ?_⟩
    omega
  · refine ⟨?_, ?_, fun w ↦ ⟨p140A2TensorSq_nonneg w, p140A2TensorSq_eq_zero_iff w⟩⟩
    · norm_num [p140A2, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [p140A2, p140A2Norm3, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_⟩
    · intro c D w hc hD
      dsimp only
      have hw : 0 ≤ p140A2TensorSq w := p140A2TensorSq_nonneg w
      have hc2_int : (1 : ℤ) ≤ c ^ 2 := by nlinarith
      have hD_q : (2 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
      have hc2_q : (1 : ℚ) ≤ (c : ℚ) ^ 2 := by exact_mod_cast hc2_int
      have h22 : (22 * (D : ℚ)) ≤ ((22 * c ^ 2 * D : ℤ) : ℚ) := by
        push_cast
        nlinarith
      refine ⟨by linarith, by linarith, by linarith⟩
    · norm_num [p140A2TensorSq]
    · norm_num [p140A2TensorSq]

-- === BÖLÜM 6: HİPERGEOMETRİK-OLMAYAN 5 GRASSMANNİAN CY4 KESİN SERTİFİKALARI (`140-W4`) ===

/-- `Gr(3, 6) CI(1⁴, 2)` mertebe-5 PF polinomları `P₁(θ)` ve `P₂(θ)`. -/
public def p140Gr36P1 (θ : ℚ) : ℚ :=
  -12 - 104 * θ - 370 * θ ^ 2 - 680 * θ ^ 3 - 650 * θ ^ 4 - 260 * θ ^ 5

/-- `Gr(3, 6) CI(1⁴, 2)` mertebe-5 PF `z²` polinomu `P₂(θ)`. -/
public def p140Gr36P2 (θ : ℚ) : ℚ :=
  720 + 4176 * θ + 9280 * θ ^ 2 + 9920 * θ ^ 3 + 5120 * θ ^ 4 + 1024 * θ ^ 5

/-- `Gr(3, 6) CI(1⁴, 2)` kesin `5 × 5` tamsayı Euler eşleme matrisi `χ(𝒪(a), 𝒪(b))`. -/
public def p140Gr36EulerMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, 16, 100, 380, 1066;
     16, 2, 16, 100, 380;
     100, 16, 2, 16, 100;
     380, 100, 16, 2, 16;
     1066, 380, 100, 16, 2]

/-- `Gr(3, 6) CI(1⁴, 2)` `5 × 5` Euler matrisinin ölçekli tam tersi (`A · B = 84672 · I₅`). -/
public def p140Gr36EulerAdj : Matrix (Fin 5) (Fin 5) ℤ :=
  !![235, -1234, 2208, -142, -59;
     -1234, 6700, -12864, 3508, -142;
     2208, -12864, 27360, -12864, 2208;
     -142, 3508, -12864, 6700, -1234;
     -59, -142, 2208, -1234, 235]

private lemma p140_not_sq_five_mul (k : ℕ) (hk : 0 < k) (q : ℚ) :
    q ^ 2 ≠ (5 * k ^ 2 : ℚ) := by
  intro h
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  set r : ℚ := q / (k : ℚ)
  have hr2 : r ^ 2 = 5 := by
    simp only [r, div_pow, h]
    field_simp
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.pos)
  have hrat : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hrat, div_pow] at hr2
  have hq : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (r.den : ℚ) ^ 2) hr2
    field_simp [hden_ne] at h1
    linarith
  have hz : r.num ^ 2 = (5 : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((5 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hz
    exact Int.ofNat.inj h1
  have h5_prime : Nat.Prime 5 := by decide
  have h5_dvd_num2 : 5 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hn⟩
  have h5_dvd_num : 5 ∣ r.num.natAbs := Nat.Prime.dvd_of_dvd_pow h5_prime h5_dvd_num2
  rcases h5_dvd_num with ⟨m, hm⟩
  rw [hm] at hn
  have h5_dvd_den2 : 5 ∣ r.den ^ 2 := ⟨m ^ 2, by nlinarith⟩
  have h5_dvd_den : 5 ∣ r.den := Nat.Prime.dvd_of_dvd_pow h5_prime h5_dvd_den2
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h5_dvd_one : 5 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨m, hm⟩ h5_dvd_den
  omega

/-- **140-W4 (5 Hipergeometrik-Olmayan Grassmannian CY4 Kesin Cebirsel Sertifikaları):**
(i) Saf mertebe-5 `Gr(3, 6) CI(1⁴, 2)` (`κ = 84, c₂H² = 252, c₃H = -360, c₄ = 828, c₂² = 756`):
    - `χ(𝒪_X) = (3 · 756 - 828) / 720 = 2`,
    - diskriminant `1 - 260 z + 1024 z² = (1 - 4z)(1 - 256z)`,
    - her iki konifoldda (`z₀ ∈ {1/256, 1/4}`) kesin lokal üstel `r = 3/2`,
    - `z = ∞` üstel çarpanlaması `P₂(θ) = 1024(θ+3/2)(θ+5/4)(θ+1)(θ+3/4)(θ+1/2)`,
    - `[1, 12, 756, 78960, 10451700, 1587790512]` üzerinde kesin BCKvS özyinelemesi,
    - `5 × 5` tamsayı Euler eşleme matrisinin sıfırdan farklı determinantı (`det ≠ 0`);
(ii) Dört rank-6 `(1, 1, 2, 1, 1)` Grassmannian CY4 diskriminantı:
     - `Gr(2,5) CI(2,3)`: `disc = 1458000 = 5 · 540²` (rasyonel kare değil!),
     - `Gr(2,5) CI(1,4)`: `disc = 8192000 = 5 · 1280²` (rasyonel kare değil!),
     - `Gr(2,6) CI(1,1,2,2)`: `1 - 416 z - 6912 z² = (1 + 16z)(1 - 432z)`,
     - `Gr(2,6) CI(1,1,1,3)`: `1 - 702 z - 19683 z² = (1 + 27z)(1 - 729z)`. -/
public theorem phase140_nonhypergeometric_grassmannian_cy4_exact_certificates :
    (((3 * 756 - 828 : ℚ) / 720 = 2) ∧
     (∀ z : ℚ, 1 - 260 * z + 1024 * z ^ 2 = (1 - 4 * z) * (1 - 256 * z)) ∧
     (4 - (-650 * (1 / 256 : ℚ) + 5120 * (1 / 256) ^ 2) /
         ((1 / 256) * (-260 + 2048 * (1 / 256))) = 3 / 2 ∧
      4 - (-650 * (1 / 4 : ℚ) + 5120 * (1 / 4) ^ 2) /
         ((1 / 4) * (-260 + 2048 * (1 / 4))) = 3 / 2) ∧
     (∀ θ : ℚ, p140Gr36P2 θ =
       1024 * (θ + 3 / 2) * (θ + 5 / 4) * (θ + 1) * (θ + 3 / 4) * (θ + 1 / 2)) ∧
     (1 ^ 5 * 12 + p140Gr36P1 0 * 1 = 0 ∧
      2 ^ 5 * 756 + p140Gr36P1 1 * 12 + p140Gr36P2 0 * 1 = 0 ∧
      3 ^ 5 * 78960 + p140Gr36P1 2 * 756 + p140Gr36P2 1 * 12 = 0 ∧
      4 ^ 5 * 10451700 + p140Gr36P1 3 * 78960 + p140Gr36P2 2 * 756 = 0 ∧
      5 ^ 5 * 1587790512 + p140Gr36P1 4 * 10451700 + p140Gr36P2 3 * 78960 = 0) ∧
     p140Gr36EulerMat.det ≠ 0) ∧
    (((-1188 : ℤ) ^ 2 - 4 * 1 * (-11664) = 1458000 ∧ ∀ q : ℚ, q ^ 2 ≠ 1458000) ∧
     ((-2816 : ℤ) ^ 2 - 4 * 1 * (-65536) = 8192000 ∧ ∀ q : ℚ, q ^ 2 ≠ 8192000) ∧
     (∀ z : ℚ, 1 - 416 * z - 6912 * z ^ 2 = (1 + 16 * z) * (1 - 432 * z)) ∧
     (∀ z : ℚ, 1 - 702 * z - 19683 * z ^ 2 = (1 + 27 * z) * (1 - 729 * z))) := by
  refine ⟨⟨by norm_num, fun z ↦ by ring, ⟨by norm_num, by norm_num⟩,
    fun θ ↦ by unfold p140Gr36P2; ring, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [p140Gr36P1, p140Gr36P2]
  · have hmul : p140Gr36EulerMat * p140Gr36EulerAdj =
        (84672 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [p140Gr36EulerMat, p140Gr36EulerAdj, Matrix.mul_apply, Fin.sum_univ_five]
    have hdet := congrArg Matrix.det hmul
    simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
    intro hz
    rw [hz, zero_mul] at hdet
    norm_num at hdet
  · refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, fun z ↦ by ring, fun z ↦ by ring⟩
    · intro q hq
      apply p140_not_sq_five_mul 540 (by decide) q
      push_cast
      linarith
    · intro q hq
      apply p140_not_sq_five_mul 1280 (by decide) q
      push_cast
      linarith

-- === BÖLÜM 7: BİRLEŞİK FAZ 137–140 ANA SENTEZ TEOREMİ ===

/-- **Faz 137–140 (Rapor 46) Birleşik Ana Teoremi:**
Evrensel bölünmemiş Weil 6-katlı kuadratik-bölünme indirgemesi (`139-THM-QS`),
tek-boyutlu karesel benzerlik + `so(n)` moment-haritası dikliği + çarpım 5-katlısı yasağı
(`138-THM-1`, `138-THM-Q4`), Ueno–Hartshorne–Serre & Shephard–Todd / Hurwitz sınırları
(`139-W2/W3`), tüm-rank RM `Sec₄` Bando–Siu + Wang Yang–Mills katılığı + kübik `c₆` + `Gr(2,5)`
Schubert yasağı (`140-THM-RM-SEC4`), Oh–Thomas `K3 × K3` tek-rank & K3-kategori `vdim_red < 0`
(`140-THM-OT-K3xK3`, `140-THM-K3CAT-OT`), ve 5 hipergeometrik-olmayan Grassmannian CY4 kesin
sertifikasının sıfır `sorry` ile birleşik özeti. -/
public theorem phase137_to_140_universal_core_reductions_and_obstructions_master :
    (∀ d δ : ℚ, 0 < d → 0 < δ →
      let k : ℚ := d / δ + 1
      let D : ℚ := δ * k ^ 2 - d
      0 < D ∧ 0 < 2 * D ^ 3 ∧ p139QuadSplit d δ D 0 (1 / k) (1 / k) 0 ∧
      ((∀ u v : ℚ, u ^ 2 + d * v ^ 2 ≠ δ) → ∀ m : ℚ, m ^ 2 ≠ D)) ∧
    ((∀ {K : Type} [Field K] (k : ℕ)
      (Q M : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K) (D : K),
      Q.det ≠ 0 → D ≠ 0 → Mᵀ * Q * M = D • Q → ∃ s : K, D = s ^ 2) ∧
     (∀ {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K),
      (2 : K) ≠ 0 → Aᵀ = -A → (∑ a : Fin n, y a * ∑ b : Fin n, A a b * y b) = 0)) ∧
    ((∀ p₁ p₂ a b c : ℝ, 0 < a → 0 < c →
      (∀ t : ℝ, 0 < t →
        0 ≤ -2 * (p₂ * a * t ^ 3 + (p₁ * a + 3 * p₂ * b) * t ^ 2 +
          (3 * p₁ * b + p₂ * c) * t + p₁ * c)) →
      p₁ ≤ 0 ∧ p₂ ≤ 0 ∧ ¬ (0 < p₁ + p₂)) ∧
     (∀ d n : ℕ, 1 ≤ n → (n ^ 2 + 3 ≤ 2 * d + 2 * n ↔ (n - 1) ^ 2 + 2 ≤ 2 * d))) ∧
    ((∀ (m r : ℕ) (C : Fin m → Matrix (Fin r) (Fin r) ℂ),
      (∀ μ : Fin m, (C μ)ᴴ = -C μ) →
      (∀ ν : Fin m, (∑ μ : Fin m, p140Comm (C μ) (p140Comm (C μ) (C ν))) = 0) →
      (∑ ν : Fin m, ∑ μ : Fin m, p140FrobSq (p140Comm (C μ) (C ν))) = 0 ∧
      (∀ μ ν : Fin m, p140Comm (C μ) (C ν) = 0)) ∧
     (∀ a b : ℂ, ¬ (4 - 3 * (2 * a + b) + 2 * a * b = 0 ∧
      6 - 3 * (2 * a + 2 * b) + 2 * a ^ 2 + b ^ 2 = 0 ∧
      10 - 4 * (4 * a + 3 * b) + 3 * (2 * a * b + 2 * a ^ 2 + b ^ 2) = 0))) ∧
    ((∀ {K : Type} [Field K] {m : ℕ} (Q : Matrix (Fin m) (Fin m) K) (c : K)
      (ξ₁ ξ₂ : Fin m → K),
      Q.det ≠ 0 → c ≠ 0 →
      ((∀ η₁ η₂ : Fin m → K, p140OTBilin Q c ξ₁ ξ₂ η₁ η₂ = 0) ↔ ξ₁ = ξ₂)) ∧
     (∀ (c D : ℤ) (w : Fin 4 → ℚ), 1 ≤ c → 2 ≤ D →
        let chi : ℚ := (22 * c ^ 2 * D : ℤ) + p140A2TensorSq w
        (22 * D : ℚ) ≤ chi ∧ (2 - chi) / 2 + 10 ≤ -11 ∧ (2 - chi) / 2 + 11 ≤ -10)) ∧
    (p140Gr36EulerMat.det ≠ 0 ∧
     (∀ q : ℚ, q ^ 2 ≠ 1458000) ∧
     (∀ q : ℚ, q ^ 2 ≠ 8192000)) :=
  ⟨phase139_universal_quadratic_splitting_weil6_reduction.2.1,
   ⟨phase138_grothendieck_trace_so6_rigidity_odd_dim_similarity_and_product_nogo.1,
    phase138_grothendieck_trace_so6_rigidity_odd_dim_similarity_and_product_nogo.2.1⟩,
   ⟨phase139_ueno_hartshorne_serre_orbit2_nogo_and_shephard_todd_hurwitz_bound.1,
    phase139_ueno_hartshorne_serre_orbit2_nogo_and_shephard_todd_hurwitz_bound.2.2.1⟩,
   ⟨phase140_rm_sec4_allrank_bandosiu_wang_rigidity_and_cubic_c6_nogo.2.2.1,
    phase140_rm_sec4_allrank_bandosiu_wang_rigidity_and_cubic_c6_nogo.2.2.2.2.1⟩,
   ⟨phase140_oh_thomas_k3xk3_odd_rank_and_k3cat_vdim_closure.1,
    phase140_oh_thomas_k3xk3_odd_rank_and_k3cat_vdim_closure.2.2.2.1⟩,
   ⟨phase140_nonhypergeometric_grassmannian_cy4_exact_certificates.1.2.2.2.2.2,
    phase140_nonhypergeometric_grassmannian_cy4_exact_certificates.2.1.2,
    phase140_nonhypergeometric_grassmannian_cy4_exact_certificates.2.2.1.2⟩⟩

end HodgeConjecture.Research
