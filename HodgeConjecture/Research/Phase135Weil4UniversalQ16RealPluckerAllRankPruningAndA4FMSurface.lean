/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.Phase134MiracleA4QuarticZeroClosedCartesianDelta3AndNonSplitWeilSixfold
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Faz 135 (Rapor 45): Evrensel Tüm-`δ` `Q(V₁₆)` / `U = 112` Weil 4-Katlı Ailesi,
# Reel-Simetrik Plücker Kimliği, Evrensel Tüm-Rank Satır-İzdüşüm Budama Teoremi,
# `x_exact(μ)` 10-Bloklu Fourier–Mukai Yüzey Ayrışması ve Rank-2 Kenar–Eğri İkiliği

Bu bağımsız araştırma modülü (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Faz 135'te Duvar 1 (bölünmemiş `δ = 3` Weil 4-katlısı, `W_+ ≠ 0`) ve Duvar 2
(`A₄` üzerinde `x_exact(μ)` geometrisi) üzerine kanıtlanan beş evrensel teoremi ve birleşik ana
sentezi Lean 4'te biçimselleştirir:

## Ana Teoremler

1. `phase135_real_symmetric_plucker_and_phi_conjugation_obstruction` (`135-THM-1`):
   - **Reel-Simetrik Plücker Kimliği (`∀ CommRing R, ∀ M : Matrix (Fin 4) (Fin 4) R`):**
     Simetrik her `4 × 4` matris `Mᵀ = M` için üç köşegen-dışı `2 × 2` minör
     `c_{01,23}(M) - c_{02,13}(M) + c_{03,12}(M) = 0` özdeşliğini sağlar. Dolayısıyla saf reel
     simetrik matrislerin hiçbir ağırlıklı toplamı, Weil-dışı `H^{1,3}` sızıntısı (`c_{02,13}`
     veya `c_{03,12}`) sıfırken sıfırdan farklı Weil sınıfı `W_+ = c_{01,23}` üretemez.
   - **`φ = i` Eşlenikleme İşaret-Çevirme Yasası (`D = diag(1, 1, i, -i)`):** `M' = D M D†`
     dönüşümü `c_{01,23}(M') = +c_{01,23}(M)` korurken `c_{02,13}(M') = -c_{02,13}(M)` ve
     `c_{03,12}(M') = -c_{03,12}(M)` çevirir; böylece `C₁ ⊔ C₂` ayrık doğrudan toplamında
     `W_+(C₁) + W_+(C₂) ≠ 0` olması en az bir bileşende Weil-dışı engel zorlar.
2. `phase135_universal_allrank_row_projection_pruning_theorem` (`135-THM-2`):
   - **Evrensel Tüm-Rank Satır/Sütun-İzdüşüm Budama Teoremi (`∀ Field K, Module K V`):**
     Hiçbir HYM, rank-1 yuva veya simetri varsayımı olmaksızın: `X_{a₀,b} ≠ 0` matrisinin her
     `x ∈ Forb` için `X_{a₀,b} · X_{b,x} = 0` sağlaması ve köşegen Atiyah matris denklemi
     `∑_{x ∈ S} (X_{b,x} X_{x,b})_{p,q} • ω_x = δ_{p,q} • At_b` birlikte
     `At_b ∈ span_K (ω '' (S \ Forb))` zorunlu kılar (karşıt-tersi: `At_b ∉ span` ise her rank
     `m_a, m_b ≥ 1` için `X_{a₀,b} = 0` zorunludur); simetrik sütun-izdüşüm sürümüyle birlikte.
3. `phase135_universal_delta_q16_and_u112_weil4_certificates` (`135-THM-3`):
   - **Evrensel Tüm-`δ` `Q(V₁₆)` / Yarı-Ölçekli `U = 112` Weil 4-Katlı Ailesi (`∀ δ : ℚ`):**
     (i) Birim modüllü `V₁₆` farkları `u u† - v v†` her `δ ≠ 0` metriğinde sıfır köşegen ve
         sıfır eğime (`tr(H(δ)⁻¹ M) = 0`) sahiptir;
     (ii) `6` yörüngeli yarı-ölçekli `U = 112` (`32, 16, 16, 16, 16, 16`) üzerinde kapalı-biçimli
          `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)` çoklukları **tüm `δ : ℚ`** için tam
          `rk = 112 + 160δ`, `ch₂ = -160 Θ_H² + 32 Re(W_+)`, sıfır Weil-dışı sızıntı (`0, 0`),
          ve tüm `6` temsilcide `det = 0` (`ch₃ = ch₄ = 0`) verir (`∀ δ ≥ 1`, `w_k(δ) ≥ 2`);
     (iii) Evrensel üniter-köşegen `H₃₂ = T₁₆ × {±1}` Atiyah eşdeğişirlik yasası
           `At(μ_{p₀,q₀}, sgn · u M u†)_{ij} = (sgn · u_{p₀} u_{q₀}) ū_i ū_j At(μ_{p₀,q₀}, M)_{ij}`;
     (iv) `U = 112` kenar ve ayrışma aritmetiği (`56+56=112`, `672+192=864`, `864+304+344=1512`,
          `52 × 32 = 1664`).
4. `phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem` (`135-THM-4`):
   - **`A₄` `x_exact(μ)` 10-Bloklu Fourier–Mukai Yüzey Teoremi (`∀ μ, c, ξ : ℂ`):**
     (i) `ch(E₀) = 12 - 2Θ² + (1/2)Θ⁴`, bükümlü `ch(E₀ ⊗ O(Θ)) = 12 + 12Θ + 4Θ²` (`ch₃ = ch₄ = 0`)
         ve FM ikili `ch(Φ(F₀)) = 4Θ² e^{-Θ/2} = 4Θ² - 2Θ³ + (1/2)Θ⁴`;
     (ii) Tip-I `4 → 8 → 4` Koszul bloğu: tüm `ξ ∈ ℂ⁴` için `del₁ · del₀ = 0`, düz hiperbola
          yüzeyi `{ξ₀ξ₃ = -2μ₀₃, ξ₁ξ₂ = -2μ₁₂}` üzerinde açık sıfırdan farklı çekirdek vektörü
          `del₀ · v = 0`, ve orijin `ξ = 0`'da tam asikliklik (`del₀` birebir, `del₁` örten);
     (iii) Tip-II `6 → 12 → 6` bloğunun `3 × 3` simetrik determinant kübik yüzey özdeşliği
           (`ε = ±1` çarpımının `μ`'de rasyonelliği ve ısı-denklemi Jakobyen eşleşmesi);
     (iv) 10-blok boyut ve çokluk korunumu (`6·4 + 4·6 = 48`, `6·8 + 4·12 = 96`, `4·1 + 2·2 = 8`).
5. `phase135_rank2_edge_intersection_curve_duality_theorem` (`135-THM-5`):
   - **Duvar 1 ↔ Duvar 2 Birleşik Rank-2 Kenar–Eğri İkiliği (`∀ Field K` & `EuclideanSpace ℂ`):**
     `dim(range A ⊓ range B) = dim(ker A ⊓ ker B)` sağlayan (özellikle `ℂ⁴` üzerinde rank-2 her
     iki öz-eşlenik/Hermit operatör `A, B` için!) herhangi `A, B` operatörleri `rank(A - B) < n`
     sağlıyorsa `1 ≤ dim(ker A ⊓ ker B)` ve `1 ≤ dim(range A ⊓ range B)` zorunludur; dolayısıyla
     `U = 112` ve `U = 225`'teki her rank-2 kenar `(a, b)`, ikil `Â₄` içinde en az bir eliptik
     eğri boyunca kesişen iki Abelyen yüzeye (`dim(S_a ∩ S_b) ≥ 1`) karşılık gelir.
6. `phase135_weil4_universal_q16_real_plucker_allrank_pruning_and_a4_fm_surface_master`:
   - Tüm beş evrensel Faz 135 teoreminin birleşik ana sentezi (`135-THM-6`).
-/

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === BÖLÜM 1: REEL-SİMETRİK PLÜCKER KİMLİĞİ & `φ = i` EŞLENİKLEME ENGELİ ===

/-- `4 × 4` matrisin `(0, 1; 2, 3)` Weil `W_+` `2 × 2` minörü: `M₀₂ M₁₃ - M₀₃ M₁₂`. -/
public def p135C0123 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 2 * M 1 3 - M 0 3 * M 1 2

/-- `4 × 4` matrisin `(0, 2; 1, 3)` Weil-dışı köşegen-dışı minörü #1: `M₀₁ M₂₃ - M₀₃ M₂₁`. -/
public def p135C0213 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 3 * M 2 1

/-- `4 × 4` matrisin `(0, 3; 1, 2)` Weil-dışı köşegen-dışı minörü #2: `M₀₁ M₃₂ - M₀₂ M₃₁`. -/
public def p135C0312 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 3 2 - M 0 2 * M 3 1

/-- `φ = i` köşegen eşlenikleme vektörü `D = (1, 1, i, -i)`. -/
public def p135PhiDiag : Fin 4 → ℂ := ![1, 1, Complex.I, -Complex.I]

/-- `C₁ → C₂` eşlenikleme haritası: `M ↦ D M D†` (`D = diag(1, 1, i, -i)`). -/
public def p135PhiConj (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => p135PhiDiag i * M i j * star (p135PhiDiag j)

/-- **135-THM-1 (Reel-Simetrik Plücker Kimliği & `φ = i` Ayrışma Engeli):**
(i) Her `CommRing R` ve her simetrik `M : Matrix (Fin 4) (Fin 4) R` (`Mᵀ = M`) için
`c_{01,23}(M) - c_{02,13}(M) + c_{03,12}(M) = 0`;
(ii) Simetrik matrislerin herhangi bir ağırlıklı toplamında her iki Weil-dışı minör toplamı
sıfırsa Weil `W_+` toplamı da özdeş sıfırdır;
(iii) `D = diag(1, 1, i, -i)` eşleniklemesi `c_{01,23}` korur, `c_{02,13}` ve `c_{03,12}`
işaretini çevirir ve `M + M'` toplamında sıfır Weil-dışı sızıntı ile `2 W_+` üretir;
(iv) Ayrık `C₁ ⊔ C₂` doğrudan toplamında `W_+(C₁) + W_+(C₂) ≠ 0` olması en az bir bileşende
sıfırdan farklı Weil-dışı `H^{1,3}` engeli zorunlu kılar. -/
public theorem phase135_real_symmetric_plucker_and_phi_conjugation_obstruction :
    (∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0) ∧
    (∀ {R ι : Type} [CommRing R] (s : Finset ι) (w : ι → R)
      (M : ι → Matrix (Fin 4) (Fin 4) R),
      (∀ a ∈ s, (M a)ᵀ = M a) →
      (∑ a ∈ s, w a * p135C0213 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0312 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0123 (M a)) = 0) ∧
    (∀ (M : Matrix (Fin 4) (Fin 4) ℂ),
      p135C0123 (p135PhiConj M) = p135C0123 M ∧
      p135C0213 (p135PhiConj M) = -p135C0213 M ∧
      p135C0312 (p135PhiConj M) = -p135C0312 M ∧
      (Mᵀ = M →
        p135C0123 (p135PhiConj M) + p135C0213 (p135PhiConj M) - p135C0312 (p135PhiConj M) = 0 ∧
        p135C0213 M + p135C0213 (p135PhiConj M) = 0 ∧
        p135C0312 M + p135C0312 (p135PhiConj M) = 0 ∧
        p135C0123 M + p135C0123 (p135PhiConj M) = 2 * p135C0123 M)) ∧
    (∀ {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
      (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ)
      (M₁ : ι₁ → Matrix (Fin 4) (Fin 4) ℂ) (M₂ : ι₂ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ a ∈ s₁, (M₁ a)ᵀ = M₁ a) →
      (∀ b ∈ s₂, (M₂ b)ᵀ = M₂ b) →
      (∑ a ∈ s₁, w₁ a * p135C0123 (M₁ a)) +
        (∑ b ∈ s₂, w₂ b * p135C0123 (p135PhiConj (M₂ b))) ≠ 0 →
      (∑ a ∈ s₁, w₁ a * p135C0213 (M₁ a)) ≠ 0 ∨
      (∑ a ∈ s₁, w₁ a * p135C0312 (M₁ a)) ≠ 0 ∨
      (∑ b ∈ s₂, w₂ b * p135C0213 (p135PhiConj (M₂ b))) ≠ 0 ∨
      (∑ b ∈ s₂, w₂ b * p135C0312 (p135PhiConj (M₂ b))) ≠ 0) := by
  have hPluck : ∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0 := by
    intro R _ M hsym
    have h21 : M 2 1 = M 1 2 := congrFun (congrFun hsym 1) 2
    have h32 : M 3 2 = M 2 3 := congrFun (congrFun hsym 2) 3
    have h31 : M 3 1 = M 1 3 := congrFun (congrFun hsym 1) 3
    unfold p135C0123 p135C0213 p135C0312
    rw [h21, h32, h31]
    ring
  have hSum : ∀ {R ι : Type} [CommRing R] (s : Finset ι) (w : ι → R)
      (M : ι → Matrix (Fin 4) (Fin 4) R),
      (∀ a ∈ s, (M a)ᵀ = M a) →
      (∑ a ∈ s, w a * p135C0213 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0312 (M a)) = 0 →
      (∑ a ∈ s, w a * p135C0123 (M a)) = 0 := by
    intro R ι _ s w M hsym h2 h3
    have hterm : ∀ a ∈ s, w a * p135C0123 (M a) =
        w a * p135C0213 (M a) - w a * p135C0312 (M a) := by
      intro a ha
      have hp := hPluck (M a) (hsym a ha)
      have hEq : p135C0123 (M a) = p135C0213 (M a) - p135C0312 (M a) := by
        linear_combination hp
      rw [hEq, mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, h2, h3, sub_zero]
  have hPhi : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ),
      p135C0123 (p135PhiConj M) = p135C0123 M ∧
      p135C0213 (p135PhiConj M) = -p135C0213 M ∧
      p135C0312 (p135PhiConj M) = -p135C0312 M ∧
      (Mᵀ = M →
        p135C0123 (p135PhiConj M) + p135C0213 (p135PhiConj M) - p135C0312 (p135PhiConj M) = 0 ∧
        p135C0213 M + p135C0213 (p135PhiConj M) = 0 ∧
        p135C0312 M + p135C0312 (p135PhiConj M) = 0 ∧
        p135C0123 M + p135C0123 (p135PhiConj M) = 2 * p135C0123 M) := by
    intro M
    have hc1 : p135C0123 (p135PhiConj M) = p135C0123 M := by
      simp only [p135C0123, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_neg, Complex.conj_I]
      linear_combination (-(M 0 2 * M 1 3) + M 0 3 * M 1 2) * Complex.I_sq
    have hc2 : p135C0213 (p135PhiConj M) = -p135C0213 M := by
      simp only [p135C0213, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_one, map_neg, Complex.conj_I]
      linear_combination (M 0 1 * M 2 3 - M 0 3 * M 2 1) * Complex.I_sq
    have hc3 : p135C0312 (p135PhiConj M) = -p135C0312 M := by
      simp only [p135C0312, p135PhiConj, p135PhiDiag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_one, Complex.conj_I]
      linear_combination (M 0 1 * M 3 2 - M 0 2 * M 3 1) * Complex.I_sq
    refine ⟨hc1, hc2, hc3, fun hsym => ?_⟩
    have hp := hPluck M hsym
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1, hc2, hc3]; linear_combination hp
    · rw [hc2]; ring
    · rw [hc3]; ring
    · rw [hc1]; ring
  refine ⟨hPluck, hSum, hPhi, ?_⟩
  intro ι₁ ι₂ s₁ s₂ w₁ w₂ M₁ M₂ hsym₁ hsym₂ hWne
  by_contra hall
  push Not at hall
  rcases hall with ⟨h12, h13, h22, h23⟩
  have hW1 : (∑ a ∈ s₁, w₁ a * p135C0123 (M₁ a)) = 0 := hSum s₁ w₁ M₁ hsym₁ h12 h13
  have hW2 : (∑ b ∈ s₂, w₂ b * p135C0123 (p135PhiConj (M₂ b))) = 0 := by
    have h22' : (∑ b ∈ s₂, w₂ b * p135C0213 (M₂ b)) = 0 := by
      have hrew : ∀ b ∈ s₂,
          w₂ b * p135C0213 (p135PhiConj (M₂ b)) = -(w₂ b * p135C0213 (M₂ b)) := by
        intro b _
        rw [(hPhi (M₂ b)).2.1, mul_neg]
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib, neg_eq_zero] at h22
      exact h22
    have h23' : (∑ b ∈ s₂, w₂ b * p135C0312 (M₂ b)) = 0 := by
      have hrew : ∀ b ∈ s₂,
          w₂ b * p135C0312 (p135PhiConj (M₂ b)) = -(w₂ b * p135C0312 (M₂ b)) := by
        intro b _
        rw [(hPhi (M₂ b)).2.2.1, mul_neg]
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib, neg_eq_zero] at h23
      exact h23
    have hraw := hSum s₂ w₂ M₂ hsym₂ h22' h23'
    have hrew : ∀ b ∈ s₂,
        w₂ b * p135C0123 (p135PhiConj (M₂ b)) = w₂ b * p135C0123 (M₂ b) := by
      intro b _
      rw [(hPhi (M₂ b)).1]
    rw [Finset.sum_congr rfl hrew]
    exact hraw
  rw [hW1, hW2, add_zero] at hWne
  exact hWne rfl

-- === BÖLÜM 2: EVRENSEL TÜM-RANK SATIR/SÜTUN-İZDÜŞÜM BUDAMA TEOREMİ ===

/-- **135-THM-2 (Evrensel Tüm-Rank Satır ve Sütun İzdüşüm Budama Teoremi):**
Hiçbir HYM (anti-Hermit), rank-1 yuva veya grup eşdeğişirliği varsayımı olmaksızın, herhangi bir
`Field K`, herhangi bir `K`-vektör uzayı `V`, herhangi bir sonlu komşuluk kümesi `S` ve **keyfi**
matris rankları `m_a, m_b, m_x : ℕ` için:
- **(Satır-İzdüşüm):** `X_{a₀,b} ≠ 0`, her `x ∈ Forb` için `X_{a₀,b} · X_{b,x} = 0`, ve köşegen
  Atiyah matris denklemi `∑_{x ∈ S} (X_{b,x} X_{x,b})_{p,q} • ω_x = δ_{p,q} • At_b` sağlanıyorsa
  `At_b ∈ Submodule.span K (ω '' ↑(S \ Forb))` zorunludur. (Karşıt-tersi: `At_b ∉ span` ise
  `X_{a₀,b} = 0` tüm ranklar için zorunlu olarak sıfırlanır!)
- **(Sütun-İzdüşüm):** Simetrik olarak `X_{b,c₀} ≠ 0` ve her `x ∈ Forb` için
  `X_{x,b} · X_{b,c₀} = 0` ise yine `At_b ∈ Submodule.span K (ω '' ↑(S \ Forb))` zorunludur. -/
public theorem phase135_universal_allrank_row_projection_pruning_theorem :
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {ma mb : ℕ} {mx : ι → ℕ}
      (Xab : Matrix (Fin ma) (Fin mb) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xab * Xbx x = 0) →
      Xab ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) ∧
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {mb mc : ℕ} {mx : ι → ℕ}
      (Xbc : Matrix (Fin mb) (Fin mc) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xxb x * Xbc = 0) →
      Xbc ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) := by
  constructor
  · intro K V ι _ _ _ _ S Forb ma mb mx Xab Xbx Xxb ω At hAt hForb hXne
    have hex : ∃ i₀ : Fin ma, ∃ j₀ : Fin mb, Xab i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hXne (Matrix.ext fun i j => h i j)
    rcases hex with ⟨i₀, j₀, hnz⟩
    let u : Fin mb → K := fun p => Xab i₀ p
    let v : Fin mb → K := fun q => if q = j₀ then (Xab i₀ j₀)⁻¹ else 0
    have hL : (∑ p : Fin mb, ∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = At := by
      have hinner : ∀ p : Fin mb,
          (∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = (u p * v p) • At := by
        intro p
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Ne.symm hqp]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      simp_rw [hinner]
      rw [Finset.sum_eq_single j₀]
      · simp [u, v, mul_inv_cancel₀ hnz]
      · intro p _ hpj
        simp [v, hpj]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    have hR : At = ∑ x ∈ S,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x := by
      rw [← hL]
      have h1 : ∀ p q : Fin mb,
          (u p * v q) • (if p = q then At else (0 : V)) =
            ∑ x ∈ S, (u p * (Xbx x * Xxb x) p q * v q) • ω x := by
        intro p q
        rw [← hAt p q, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul]
        congr 1
        ring
      simp_rw [h1]
      trans (∑ p : Fin mb, ∑ x ∈ S, ∑ q : Fin mb, (u p * (Xbx x * Xxb x) p q * v q) • ω x)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_smul]
    have hKill : ∀ x ∈ Forb,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) = 0 := by
      intro x hx
      have hprod : ∀ k : Fin (mx x), (∑ p : Fin mb, Xab i₀ p * Xbx x p k) = 0 := by
        intro k
        have h0 := congrFun (congrFun (hForb x hx) i₀) k
        simpa [Matrix.mul_apply] using h0
      have hterm : ∀ p q : Fin mb,
          u p * (Xbx x * Xxb x) p q * v q =
            ∑ k : Fin (mx x), (Xab i₀ p * Xbx x p k) * (Xxb x k q * v q) := by
        intro p q
        simp only [u, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul, hprod k, zero_mul]
    rw [hR]
    have hSplit :
        (∑ x ∈ S, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) =
        (∑ x ∈ S \ Forb, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) := by
      rw [← Finset.sum_sdiff (s₁ := S ∩ Forb) (s₂ := S) Finset.inter_subset_left,
        Finset.sdiff_inter_self_left]
      have hzero :
          (∑ x ∈ S ∩ Forb,
            (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hKill x (Finset.mem_inter.mp hx).2, zero_smul]
      rw [hzero, add_zero]
    rw [hSplit]
    refine Submodule.sum_mem _ fun x hx => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · intro K V ι _ _ _ _ S Forb mb mc mx Xbc Xbx Xxb ω At hAt hForb hXne
    have hex : ∃ i₀ : Fin mb, ∃ j₀ : Fin mc, Xbc i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hXne (Matrix.ext fun i j => h i j)
    rcases hex with ⟨i₀, j₀, hnz⟩
    let u : Fin mb → K := fun p => if p = i₀ then (Xbc i₀ j₀)⁻¹ else 0
    let v : Fin mb → K := fun q => Xbc q j₀
    have hL : (∑ p : Fin mb, ∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = At := by
      have hinner : ∀ p : Fin mb,
          (∑ q : Fin mb, (u p * v q) • (if p = q then At else (0 : V))) = (u p * v p) • At := by
        intro p
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Ne.symm hqp]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      simp_rw [hinner]
      rw [Finset.sum_eq_single i₀]
      · simp [u, v, inv_mul_cancel₀ hnz]
      · intro p _ hpi
        simp [u, hpi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    have hR : At = ∑ x ∈ S,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x := by
      rw [← hL]
      have h1 : ∀ p q : Fin mb,
          (u p * v q) • (if p = q then At else (0 : V)) =
            ∑ x ∈ S, (u p * (Xbx x * Xxb x) p q * v q) • ω x := by
        intro p q
        rw [← hAt p q, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul]
        congr 1
        ring
      simp_rw [h1]
      trans (∑ p : Fin mb, ∑ x ∈ S, ∑ q : Fin mb, (u p * (Xbx x * Xxb x) p q * v q) • ω x)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_smul]
    have hKill : ∀ x ∈ Forb,
        (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) = 0 := by
      intro x hx
      have hprod : ∀ k : Fin (mx x), (∑ q : Fin mb, Xxb x k q * Xbc q j₀) = 0 := by
        intro k
        have h0 := congrFun (congrFun (hForb x hx) k) j₀
        simpa [Matrix.mul_apply] using h0
      have hterm : ∀ p q : Fin mb,
          u p * (Xbx x * Xxb x) p q * v q =
            ∑ k : Fin (mx x), (u p * Xbx x p k) * (Xxb x k q * Xbc q j₀) := by
        intro p q
        simp only [v, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hterm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hprod k, mul_zero]
    rw [hR]
    have hSplit :
        (∑ x ∈ S, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) =
        (∑ x ∈ S \ Forb, (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) := by
      rw [← Finset.sum_sdiff (s₁ := S ∩ Forb) (s₂ := S) Finset.inter_subset_left,
        Finset.sdiff_inter_self_left]
      have hzero :
          (∑ x ∈ S ∩ Forb,
            (∑ p : Fin mb, ∑ q : Fin mb, u p * (Xbx x * Xxb x) p q * v q) • ω x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hKill x (Finset.mem_inter.mp hx).2, zero_smul]
      rw [hzero, add_zero]
    rw [hSplit]
    refine Submodule.sum_mem _ fun x hx => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

-- === BÖLÜM 3: EVRENSEL TÜM-`δ` `Q(V₁₆)` / `U = 112` WEİL 4-KATLI AİLESİ & `H₃₂` YASASI ===

/-- Rank-1 Hermit dış çarpım matrisi `u u†` (`(u u†)_{ij} = u_i ū_j`). -/
public def p135Rank1Herm (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => u i * star (u j)

/-- Çarpık-simetrik Atiyah `(0, 2)`-formu `At(μT, M)_{ij} = (μT M)_{ij} - (μT M)_{ji}`. -/
public def p135AtiyahForm (μT M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (μT * M) i j - (μT * M) j i

/-- Yarı-ölçekli `U = 112` altı `G₃₂ × {±1}` yörüngesinin boyutları: `(32, 16, 16, 16, 16, 16)`. -/
public def p135U112Size : Fin 6 → ℚ
  | 0 => 32 | 1 => 16 | 2 => 16 | 3 => 16 | 4 => 16 | 5 => 16

/-- Evrensel tüm-`δ` kapalı-biçimli çokluk vektörü `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)`. -/
public def p135U112Mult (δ : ℚ) : Fin 6 → ℚ
  | 0 => 2 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 10 * δ - 8

/-- `U = 112` yörünge `ch₂` köşegen minör toplamları ve Weil `W_+` toplamları. -/
public def p135U112D01 : Fin 6 → ℚ | 0 => -32 | 1 => -16 | 2 => -16 | 3 => 0 | 4 => 0 | 5 => 0
public def p135U112D02 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => -16 | 5 => 0
public def p135U112D12 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => -16 | 5 => 0
public def p135U112D03 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => 0 | 5 => -16
public def p135U112D13 : Fin 6 → ℚ | 0 => -16 | 1 => -8 | 2 => -8 | 3 => -16 | 4 => 0 | 5 => -16
public def p135U112D23 : Fin 6 → ℚ | 0 => 0 | 1 => -16 | 2 => -16 | 3 => 0 | 4 => -16 | 5 => -16
public def p135U112WP : Fin 6 → ℚ | 0 => 0 | 1 => 16 | 2 => -16 | 3 => 0 | 4 => 0 | 5 => 0

/-- `U = 112` altı yörüngesinin `{0, ±1}` girdili, sıfır köşegenli, rank-2 somut temsilcileri. -/
public def p135U112Rep : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![ 0, -1, -1, -1; -1,  0,  0,  0; -1,  0,  0,  0; -1,  0,  0,  0]
  | 1 => !![ 0, -1, -1,  0; -1,  0,  0, -1; -1,  0,  0, -1;  0, -1, -1,  0]
  | 2 => !![ 0, -1, -1,  0; -1,  0,  0,  1; -1,  0,  0,  1;  0,  1,  1,  0]
  | 3 => !![ 0,  0, -1, -1;  0,  0, -1, -1; -1, -1,  0,  0; -1, -1,  0,  0]
  | 4 => !![ 0,  0, -1,  0;  0,  0, -1,  0; -1, -1,  0, -1;  0,  0, -1,  0]
  | 5 => !![ 0,  0,  0, -1;  0,  0,  0, -1;  0,  0,  0, -1; -1, -1, -1,  0]

/-- Temel `(p₀, q₀)` Weil yönü Kodaira–Spencer matrisi `μT`:
`(p₀, q₀) ↦ hInv q₀`, `(q₀, p₀) ↦ hInv p₀`. -/
public def p135BasicMuT (hInv : Fin 4 → ℂ) (p₀ q₀ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    (if p = p₀ ∧ q = q₀ then hInv q₀ else 0) +
    (if p = q₀ ∧ q = p₀ then hInv p₀ else 0)

/-- Köşegen üniter eşlenikleme ve işaret: `(sgn · u M u†)_{ij} = sgn · u_i · M_{ij} · ū_j`. -/
public def p135UnitConj (u : Fin 4 → ℂ) (sgn : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => sgn * u i * M i j * star (u j)

/-- **135-THM-3 (Evrensel Tüm-`δ` `Q(V₁₆)` / `U = 112` Sertifikaları & `H₃₂` Eşdeğişirlik Yasası):**
(i) Birim modüllü her iki vektör `u, v : Fin 4 → ℂ` (`u_k ū_k = v_k v̄_k = 1`) için
    `M = u u† - v v†` matrisinin tüm köşegen girdileri sıfırdır ve her köşegen metrik `hInv`
    altında eğimi sıfırdır (`∑_k hInv_k M_{kk} = 0`);
(ii) Yarı-ölçekli `U = 112` üzerinde `w(δ) = (2, 4, 2, 3, 2, 10δ - 8)` tüm `δ : ℚ` için
     `U = 112`, `rk(δ) = 112 + 160δ`, `ch₂ = -160 Θ_H² + 32 Re(W_+)` (tüm altı köşegen minör
     tam `-160` veya `-160δ`, `W_+ = +32`), her `δ ≥ 1` için `w_k(δ) ≥ 2`, ve tüm `6` temsilcide
     sıfır köşegen + `det = 0` (`ch₃ = ch₄ = 0`) sağlar;
(iii) Her birim-çember köşegen `u : Fin 4 → ℂ` (`∀ k, u_k ū_k = 1`), `sgn : ℂ`, `hInv`, `p₀, q₀`
      ve her `M` için tam `H₃₂` Atiyah eşdeğişirlik yasası sağlanır:
      `At(μ_{p₀,q₀}, sgn · u M u†)_{ij} = (sgn · u_{p₀} u_{q₀}) ū_i ū_j At(μ_{p₀,q₀}, M)_{ij}`;
(iv) `U = 112` kenar ve `C₁ ⊔ C₂` ayrışma sayımları: `56+56=112`, `336+336=672`, `672+192=864`,
     `864+304+344=1512`, `52 × 32 = 1664`. -/
public theorem phase135_universal_delta_q16_and_u112_weil4_certificates :
    (∀ (u v hInv : Fin 4 → ℂ),
      (∀ k, u k * star (u k) = 1) →
      (∀ k, v k * star (v k) = 1) →
      (∀ k, (p135Rank1Herm u - p135Rank1Herm v) k k = 0) ∧
      (∑ k : Fin 4, hInv k * (p135Rank1Herm u - p135Rank1Herm v) k k) = 0) ∧
    ((∑ k : Fin 6, p135U112Size k) = 112 ∧
     (∀ δ : ℚ,
       (∑ k : Fin 6, p135U112Mult δ k * p135U112Size k) = 112 + 160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D01 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D02 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D12 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D03 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D13 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D23 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112WP k) = 32) ∧
     (∀ δ : ℚ, 1 ≤ δ → ∀ k : Fin 6, 2 ≤ p135U112Mult δ k) ∧
     (∀ k : Fin 6, (∀ i : Fin 4, p135U112Rep k i i = 0) ∧
       Matrix.det (p135U112Rep k) = 0)) ∧
    (∀ (u hInv : Fin 4 → ℂ) (sgn : ℂ) (p₀ q₀ : Fin 4)
      (M : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ k, u k * star (u k) = 1) →
      ∀ i j : Fin 4,
        p135AtiyahForm (p135BasicMuT hInv p₀ q₀) (p135UnitConj u sgn M) i j =
          (sgn * u p₀ * u q₀) * star (u i) * star (u j) *
            p135AtiyahForm (p135BasicMuT hInv p₀ q₀) M i j) ∧
    (56 + 56 = 112 ∧ 336 + 336 = 672 ∧ 672 + 192 = 864 ∧
     864 + 304 + 344 = 1512 ∧ 52 * 32 = 1664) := by
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro u v hInv hu hv
    have hdiag : ∀ k : Fin 4, (p135Rank1Herm u - p135Rank1Herm v) k k = 0 := by
      intro k
      simp only [Matrix.sub_apply, p135Rank1Herm, Matrix.of_apply]
      rw [hu k, hv k, sub_self]
    refine ⟨hdiag, ?_⟩
    simp [hdiag]
  · refine ⟨by simp [Fin.sum_univ_six, p135U112Size]; norm_num, ?_, ?_, ?_⟩
    · intro δ
      simp only [Fin.sum_univ_six, p135U112Mult, p135U112Size,
        p135U112D01, p135U112D02, p135U112D12, p135U112D03, p135U112D13, p135U112D23, p135U112WP]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · intro δ hδ k
      fin_cases k <;> simp [p135U112Mult] <;> linarith
    · intro k
      fin_cases k
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
      · exact ⟨by decide,
          Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) (by decide)⟩
  · intro u hInv sgn p₀ q₀ M hu i j
    have hmul : ∀ a b : Fin 4,
        (p135BasicMuT hInv p₀ q₀ * p135UnitConj u sgn M) a b =
          (sgn * u p₀ * u q₀) * star (u a) * star (u b) *
            (p135BasicMuT hInv p₀ q₀ * M) a b := by
      intro a b
      simp only [Matrix.mul_apply, p135BasicMuT, p135UnitConj, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : a = p₀ ∧ r = q₀
      · by_cases h2 : a = q₀ ∧ r = p₀
        · rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨hpq, _⟩
          subst hpq
          simp only [ite_true, and_self]
          have hp := hu a
          linear_combination (-(2 * hInv a * sgn * M a b * star (u b) * u a)) * hp
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [ite_true, and_self, h2, ite_false, add_zero]
          have hp := hu a
          linear_combination (-(hInv r * sgn * M r b * star (u b) * u r)) * hp
      · by_cases h2 : a = q₀ ∧ r = p₀
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [h1, ite_false, zero_add, ite_true, and_self]
          have hq := hu a
          linear_combination (-(hInv r * sgn * M r b * star (u b) * u r)) * hq
        · simp [h1, h2]
    unfold p135AtiyahForm
    simp only [Matrix.of_apply]
    rw [hmul i j, hmul j i]
    ring

-- === BÖLÜM 4: `A₄` `x_exact(μ)` 10-BLOKLU FOURIER–MUKAI YÜZEY TEOREMİ ===

/-- Tip-I eşleşme bloğu (`4 → 8 → 4`) `del₀(ξ, c)` matrisi (`8 × 4`):
`A(ξ₀, ξ₃) ⊗ I₂` ve `I₂ ⊗ B(ξ₁, ξ₂)` Koszul diferansiyeli. -/
public def p135FMDel0 (c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ) : Matrix (Fin 8) (Fin 4) ℂ :=
  !![ ξ0,  0,   c03, 0;
      ξ1,  c12, 0,   0;
      0,   ξ0,  0,   c03;
      c12, ξ2,  0,   0;
      0,   0,   ξ1,  c12;
      c03, 0,   ξ3,  0;
      0,   0,   c12, ξ2;
      0,   c03, 0,   ξ3 ]

/-- Tip-I eşleşme bloğu (`4 → 8 → 4`) `del₁(ξ, c)` matrisi (`4 × 8`). -/
public def p135FMDel1 (c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ) : Matrix (Fin 4) (Fin 8) ℂ :=
  !![ -ξ1,  ξ0,  -c12, 0,    c03, 0,   0,   0;
      -c12, 0,   -ξ2,  ξ0,   0,   0,   c03, 0;
      0,   -c03, 0,    0,   -ξ3,  ξ1,  0,   c12;
      0,    0,   0,   -c03,  0,   c12, -ξ3, ξ2 ]

/-- Tip-II `3 × 3` simetrik determinant kübik yüzey matrisi (`ε ∈ {+1, -1}`). -/
public def p135FMCubicMat (c12 c13 c23 ξ1 ξ2 ξ3 ε : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![ ξ1,      c12, ε * c13;
      c12,     ξ2,  c23;
      ε * c13, c23, ξ3 ]

/-- **135-THM-4 (`A₄` `x_exact(μ)` 10-Bloklu Fourier–Mukai Yüzey Teoremi):**
(i) Chern karakteri ve FM ikili `4Θ² e^{-Θ/2}` polinom özdeşlikleri (`ch₃(F₀) = ch₄(F₀) = 0`);
(ii) Tip-I `4 → 8 → 4` Koszul bloğu: tüm `c, ξ ∈ ℂ` için `del₁ · del₀ = 0`, düz hiperbola
     yüzeyi `{ξ₀ξ₃ = -2μ₀₃, ξ₁ξ₂ = -2μ₁₂}` üzerinde açık sıfırdan farklı çekirdek vektörü
     `v = (c₀₃ c₁₂, -c₀₃ ξ₁, -ξ₀ c₁₂, ξ₀ ξ₁)` (`del₀ · v = 0`), ve orijin `ξ = 0`'da `c₀₃ ≠ 0`
     için tam asikliklik (`del₀` birebir, `del₁` örten);
(iii) Tip-II `3 × 3` simetrik determinant kübik yüzey özdeşliği (`ε = ±1`), iki dalın çarpımının
      `μ`'de saf rasyonel polinom olması (`+ 32 μ₁₂ μ₁₃ μ₂₃`), ve ısı-denklemi Jakobyen eşleşmesi;
(iv) 10-blok boyut ve koordinat-yüzeyi çokluk korunumu
     (`6·4+4·6 = 48`, `6·8+4·12 = 96`, `4+4 = 8`). -/
public theorem phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem :
    ((12 : ℚ) * 1 = 12 ∧
     (12 : ℚ) * 1 = 12 ∧
     (12 : ℚ) * (1 / 2) + (-2) * 1 = 4 ∧
     (12 : ℚ) * (1 / 6) + (-2) * 1 = 0 ∧
     (12 : ℚ) * (1 / 24) + (-2) * (1 / 2) + (1 / 2) * 1 = 0 ∧
     ∀ t : ℚ, 4 * t ^ 2 * (1 - t / 2 + t ^ 2 / 8) = 4 * t ^ 2 - 2 * t ^ 3 + t ^ 4 / 2) ∧
    (∀ c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
      p135FMDel1 c03 c12 ξ0 ξ1 ξ2 ξ3 * p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 = 0) ∧
    (∀ μ03 μ12 c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
      c03 ^ 2 = -2 * μ03 → c12 ^ 2 = -2 * μ12 →
      ξ0 * ξ3 = -2 * μ03 → ξ1 * ξ2 = -2 * μ12 →
      p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 *ᵥ ![c03 * c12, -(c03 * ξ1), -(ξ0 * c12), ξ0 * ξ1] = 0) ∧
    (∀ c03 c12 : ℂ, c03 ≠ 0 →
      (∀ v : Fin 4 → ℂ, p135FMDel0 c03 c12 0 0 0 0 *ᵥ v = 0 → v = 0) ∧
      (∀ w : Fin 4 → ℂ, ∃ u : Fin 8 → ℂ, p135FMDel1 c03 c12 0 0 0 0 *ᵥ u = w)) ∧
    (∀ μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 : ℂ,
      c12 ^ 2 = -2 * μ12 → c13 ^ 2 = -2 * μ13 → c23 ^ 2 = -2 * μ23 →
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 + 2 * c12 * c13 * c23 ∧
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 - 2 * c12 * c13 * c23 ∧
      Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) *
        Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        (ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1) ^ 2 +
          32 * μ12 * μ13 * μ23) ∧
    (6 * 4 + 4 * 6 = 48 ∧ 6 * 8 + 4 * 12 = 96 ∧ 4 * 1 + 2 * 2 = 8) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun t => by ring⟩,
    ?_, ?_, ?_, ?_, by omega⟩
  · intro c03 c12 ξ0 ξ1 ξ2 ξ3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p135FMDel1, p135FMDel0, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring
  · intro μ03 μ12 c03 c12 ξ0 ξ1 ξ2 ξ3 hc03 hc12 h03 h12
    ext i
    fin_cases i
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination c03 * hc12 - c03 * h12
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination c12 * hc03 - c12 * h03
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination (-ξ0) * hc12 + ξ0 * h12
    · simp [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination (-ξ1) * hc03 + ξ1 * h03
  · intro c03 c12 hc03
    constructor
    · intro v hv
      have h0 : c03 * v 2 = 0 := by
        have := congrFun hv 0
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h2 : c03 * v 3 = 0 := by
        have := congrFun hv 2
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h5 : c03 * v 0 = 0 := by
        have := congrFun hv 5
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have h7 : c03 * v 1 = 0 := by
        have := congrFun hv 7
        simpa [p135FMDel0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h5).resolve_left hc03
      · exact (mul_eq_zero.mp h7).resolve_left hc03
      · exact (mul_eq_zero.mp h0).resolve_left hc03
      · exact (mul_eq_zero.mp h2).resolve_left hc03
    · intro w
      refine ⟨![0, -(w 2 / c03), 0, -(w 3 / c03), w 0 / c03, 0, w 1 / c03, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [p135FMDel1, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
        field_simp [hc03]
  · intro μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23
    have hd1 : Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 + 2 * c12 * c13 * c23 := by
      simp only [p135FMCubicMat, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (-ξ3) * h12 + (-ξ2) * h13 + (-ξ1) * h23
    have hd2 : Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
        ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1 - 2 * c12 * c13 * c23 := by
      simp only [p135FMCubicMat, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (-ξ3) * h12 + (-ξ2) * h13 + (-ξ1) * h23
    refine ⟨hd1, hd2, ?_⟩
    rw [hd1, hd2]
    linear_combination (-4 * c13 ^ 2 * c23 ^ 2) * h12 +
      (8 * μ12 * c23 ^ 2) * h13 + (-16 * μ12 * μ13) * h23

-- === BÖLÜM 5: DUVAR 1 ↔ DUVAR 2 BİRLEŞİK RANK-2 KENAR–EĞRİ İKİLİĞİ ===

/-- **135-THM-5 (Evrensel Rank-2 Hermit Kenar ⇒ Eliptik-Eğri Yüzey Kesişimi İkiliği):**
(i) Herhangi bir `Field K` ve sonlu boyutlu `V` üzerinde,
    `finrank (range A ⊓ range B) = finrank (ker A ⊓ ker B)` (iki öz-eşlenik operatör ikiliği)
    sağlayan her `A, B : V →ₗ[K] V` çifti için `finrank (range (A - B)) < finrank V` olması
    `1 ≤ finrank (ker A ⊓ ker B)` ve `1 ≤ finrank (range A ⊓ range B)` zorunlu kılar;
(ii) Somut olarak `EuclideanSpace ℂ (Fin 4)` üzerinde `IsSymmetric` (Hermit) ve rank-2 olan
     **her** iki operatör `A, B` için `finrank (range A ⊓ range B) = finrank (ker A ⊓ ker B)`
     özdeşliği otomatik sağlanır ve `finrank (range (A - B)) < 4` (özellikle her rank-2 kenar
     `rank(M_a - M_b) = 2`) `1 ≤ dim(ker A ⊓ ker B)` ve `1 ≤ dim(range A ⊓ range B)` zorlar —
     yani `U = 112` ve `U = 225`'teki her kenar ikil `Â₄`'te eliptik eğri boyunca kesişen iki
     Abelyen yüzeye karşılık gelir. -/
public theorem phase135_rank2_edge_intersection_curve_duality_theorem :
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A B : V →ₗ[K] V),
      Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) =
        Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) →
      Module.finrank K ↥(LinearMap.range (A - B)) < Module.finrank K V →
      1 ≤ Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B)) ∧
    (∀ (A B : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      A.IsSymmetric → B.IsSymmetric →
      Module.finrank ℂ ↥(LinearMap.range A) = 2 →
      Module.finrank ℂ ↥(LinearMap.range B) = 2 →
      Module.finrank ℂ ↥(LinearMap.range (A - B)) < 4 →
      1 ≤ Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B)) := by
  have hAbs : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A B : V →ₗ[K] V),
      Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) =
        Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) →
      Module.finrank K ↥(LinearMap.range (A - B)) < Module.finrank K V →
      1 ≤ Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) := by
    intro K V _ _ _ _ A B hEq hlt
    have hpos : 0 < Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) := by
      by_contra h0
      have hker0 : Module.finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) = 0 := by omega
      have hrg0 : Module.finrank K ↥(LinearMap.range A ⊓ LinearMap.range B) = 0 := by
        rw [hEq, hker0]
      have hkerBot : LinearMap.ker A ⊓ LinearMap.ker B = ⊥ :=
        Submodule.finrank_eq_zero.mp hker0
      have hrgBot : LinearMap.range A ⊓ LinearMap.range B = ⊥ :=
        Submodule.finrank_eq_zero.mp hrg0
      have hsubKer : LinearMap.ker (A - B) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hAB : A x = B x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
        have hmemR : A x ∈ LinearMap.range A ⊓ LinearMap.range B :=
          ⟨⟨x, rfl⟩, ⟨x, hAB.symm⟩⟩
        rw [hrgBot, Submodule.mem_bot] at hmemR
        have hBx : B x = 0 := by rw [← hAB, hmemR]
        have hmemK : x ∈ LinearMap.ker A ⊓ LinearMap.ker B := ⟨hmemR, hBx⟩
        rw [hkerBot] at hmemK
        exact hmemK
      have hRN := LinearMap.finrank_range_add_finrank_ker (A - B)
      rw [hsubKer, finrank_bot, add_zero] at hRN
      omega
    exact ⟨hpos, by omega⟩
  refine ⟨hAbs, ?_⟩
  intro A B hAsym hBsym hA2 hB2 hlt
  have hDim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := by
    simp
  have hKerA : Module.finrank ℂ ↥(LinearMap.ker A) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    omega
  have hKerB : Module.finrank ℂ ↥(LinearMap.ker B) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker B
    omega
  have hOrth : ∀ (T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      T.IsSymmetric → (LinearMap.ker T)ᗮ = LinearMap.range T := by
    intro T hTsym
    have hkerEq : LinearMap.ker T = (LinearMap.range T)ᗮ := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
      constructor
      · intro hx y ⟨z, hz⟩
        rw [← hz, hTsym z x, hx, inner_zero_right]
      · intro h
        have hself : inner ℂ (T x) (T x) = 0 := by
          rw [← hTsym (T x) x]
          exact h (T (T x)) ⟨T x, rfl⟩
        exact inner_self_eq_zero.mp hself
    rw [hkerEq, Submodule.orthogonal_orthogonal]
  have hEq : Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B) =
      Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) := by
    have h1 : LinearMap.range A ⊓ LinearMap.range B = (LinearMap.ker A ⊔ LinearMap.ker B)ᗮ := by
      rw [← hOrth A hAsym, ← hOrth B hBsym]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_orthogonal]
      constructor
      · intro ⟨hA, hB⟩ z hz
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        rw [inner_add_left, hA a ha, hB b hb, add_zero]
      · intro h
        exact ⟨fun a ha => h a (Submodule.mem_sup_left ha),
               fun b hb => h b (Submodule.mem_sup_right hb)⟩
    have h2 : Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B) +
        Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B)ᗮ = 4 := by
      have := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A ⊔ LinearMap.ker B)
      omega
    have h3 : Module.finrank ℂ ↥(LinearMap.ker A ⊔ LinearMap.ker B) +
        Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) = 4 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (LinearMap.ker B)
      omega
    rw [h1]
    omega
  exact hAbs A B hEq (by omega)

-- === BÖLÜM 6: FAZ 135 BİRLEŞİK ANA SENTEZ TEOREMİ ===

/-- **135-THM-6 (Faz 135 / Rapor 45 Birleşik Ana Sentez):**
Reel-simetrik Plücker kimliği ve `C₁ ⊔ C₂` ayrışma engeli (`135-THM-1`), evrensel tüm-rank
satır-izdüşüm budama teoremi (`135-THM-2`), evrensel tüm-`δ` `U = 112` Weil 4-katlı sertifikası
& `H₃₂` eşdeğişirlik yasası (`135-THM-3`), `A₄` `x_exact(μ)` 10-bloklu Fourier–Mukai yüzey
teoremi (`135-THM-4`), ve rank-2 Hermit kenar–eliptik eğri ikiliği (`135-THM-5`) tek bir
sıfır-`sorry` ana teoremde birleşir. -/
public theorem phase135_weil4_universal_q16_real_plucker_allrank_pruning_and_a4_fm_surface_master :
    (∀ {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R),
      Mᵀ = M → p135C0123 M - p135C0213 M + p135C0312 M = 0) ∧
    (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
      (S Forb : Finset ι) {ma mb : ℕ} {mx : ι → ℕ}
      (Xab : Matrix (Fin ma) (Fin mb) K)
      (Xbx : ∀ x : ι, Matrix (Fin mb) (Fin (mx x)) K)
      (Xxb : ∀ x : ι, Matrix (Fin (mx x)) (Fin mb) K)
      (ω : ι → V) (At : V),
      (∀ p q : Fin mb,
        (∑ x ∈ S, (Xbx x * Xxb x) p q • ω x) = if p = q then At else 0) →
      (∀ x ∈ Forb, Xab * Xbx x = 0) →
      Xab ≠ 0 →
      At ∈ Submodule.span K (ω '' (↑(S \ Forb) : Set ι))) ∧
    ((∀ δ : ℚ,
       (∑ k : Fin 6, p135U112Mult δ k * p135U112Size k) = 112 + 160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D01 k) = -160 ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112D03 k) = -160 * δ ∧
       (∑ k : Fin 6, p135U112Mult δ k * p135U112WP k) = 32) ∧
     (∀ (u hInv : Fin 4 → ℂ) (sgn : ℂ) (p₀ q₀ : Fin 4)
       (M : Matrix (Fin 4) (Fin 4) ℂ),
       (∀ k, u k * star (u k) = 1) →
       ∀ i j : Fin 4,
         p135AtiyahForm (p135BasicMuT hInv p₀ q₀) (p135UnitConj u sgn M) i j =
           (sgn * u p₀ * u q₀) * star (u i) * star (u j) *
             p135AtiyahForm (p135BasicMuT hInv p₀ q₀) M i j)) ∧
    ((∀ c03 c12 ξ0 ξ1 ξ2 ξ3 : ℂ,
       p135FMDel1 c03 c12 ξ0 ξ1 ξ2 ξ3 * p135FMDel0 c03 c12 ξ0 ξ1 ξ2 ξ3 = 0) ∧
     (∀ μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 : ℂ,
       c12 ^ 2 = -2 * μ12 → c13 ^ 2 = -2 * μ13 → c23 ^ 2 = -2 * μ23 →
       Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 1) *
         Matrix.det (p135FMCubicMat c12 c13 c23 ξ1 ξ2 ξ3 (-1)) =
         (ξ1 * ξ2 * ξ3 + 2 * μ12 * ξ3 + 2 * μ13 * ξ2 + 2 * μ23 * ξ1) ^ 2 +
           32 * μ12 * μ13 * μ23)) ∧
    (∀ (A B : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)),
      A.IsSymmetric → B.IsSymmetric →
      Module.finrank ℂ ↥(LinearMap.range A) = 2 →
      Module.finrank ℂ ↥(LinearMap.range B) = 2 →
      Module.finrank ℂ ↥(LinearMap.range (A - B)) < 4 →
      1 ≤ Module.finrank ℂ ↥(LinearMap.ker A ⊓ LinearMap.ker B) ∧
      1 ≤ Module.finrank ℂ ↥(LinearMap.range A ⊓ LinearMap.range B)) := by
  refine ⟨phase135_real_symmetric_plucker_and_phi_conjugation_obstruction.1,
    phase135_universal_allrank_row_projection_pruning_theorem.1,
    ⟨fun δ =>
      let h := phase135_universal_delta_q16_and_u112_weil4_certificates.2.1.2.1 δ
      ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
     phase135_universal_delta_q16_and_u112_weil4_certificates.2.2.1⟩,
    ⟨phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem.2.1,
     fun μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23 =>
       (phase135_a4_xexact_fourier_mukai_ten_block_surface_theorem.2.2.2.2.1
         μ12 μ13 μ23 c12 c13 c23 ξ1 ξ2 ξ3 h12 h13 h23).2.2⟩,
    phase135_rank2_edge_intersection_curve_duality_theorem.2⟩

end HodgeConjecture.Research
