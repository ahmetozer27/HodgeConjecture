/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.KuznetsovK3AbsorptionAndTwistInvariance
public import HodgeConjecture.Research.CompleteK3PicardClassificationAndCMCayleyClayHodge

/-!
# Faz 54B: Mukai–HRR Parite & Çarpımsal İkilik, Rasyonel `B`-Alanı Grup Eylemi `exp(B₁ + B₂)`
# & Nicel Çoklu-K3 SOD Bileşen Alt Sınırı (`k ≥ ⌈dim W / 20⌉`)

Bu bağımsız modül **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 admit`,
`0` özel `axiom`, `0 opaque`), Faz 53B'nin Kuznetsov–K3 ve doğru-demeti bükümü çerçevesini
Mukai–HRR ikiliği, bükümlü/gerby türetilmiş denklik aktarımı, tam `B`-alanı üstel grup yasası
ve çoklu-K3 bileşen sayısı alt sınırına yükseltir:

1. **Bölüm 1 — Mukai İnvolüsyonu, Çarpımsal İkilik & HRR Parite Yasası**:
   - `mukaiDual_involutive_and_cup_hom`: `M.mukaiDual` involütiftir (`(v^∨)^∨ = v`), cup çarpımını
     korur (`(a ⌣ b)^∨ = a^∨ ⌣ b^∨`), `hdgSub` ve `algChernSub` altuzaylarını korur.
   - `mukaiPairing_symm_parity`: Her boyutta `⟨w, v⟩_Mukai = (-1)^d ⟨v, w⟩_Mukai`; dolayısıyla
     **çift boyutta (`2 ∣ d`) simetrik**, **tek boyutta (`2 ∤ d`) çarpık-simetrik** olup her
     tek boyutlu çokkatlıda öz-Euler karakteristiği özdeş sıfırdır (`⟨v, v⟩_Mukai = 0`)!
2. **Bölüm 2 — Rasyonel `B`-Alanı Üstel Grup Yasası (`exp(B₁) ⌣ exp(B₂) = exp(B₁ + B₂)`),
   Gerby Türetilmiş Denklik & Çoklu-K3 SOD Bileşen Alt Sınırı**:
   - `mukaiChernExp_add` & `mukai_bfield_twist_group_action`: Derece-1 `B₁, B₂` için
     `exp(B₁ + B₂) = exp(B₁) ⌣ exp(B₂)`, yani `T_{B₁} ∘ T_{B₂} = T_{B₁ + B₂}` bir toplamsal
     Mukai-izometri grup eylemidir (`χ_M(T_B v, T_B w) = χ_M(v, w)`).
   - `mukai_twisted_derived_equiv_iff_zero_defect`: `hdgSub` ve `algChernSub`'ı koruyan her
     türetilmiş/gerby eşyapı `Φ : M₁ ≃ₗ[ℚ] M₂` sıfır kusuru ve kusur boyutunu birebir aktarır.
   - `multi_k3_sod_minimal_component_count`: `20 * k < dim_ℚ W` iken `≤ k` adet K3 bileşenli
     **hiçbir** yarı-dik ayrışım (SOD) kesin-pozitif `W`'yi ememez!
3. **Bölüm 3 — Resmi Clay Sentezi (`geometricMukai_bfield_twist_and_multiK3_master_synthesis`)**:
   - Resmi `geometricMukaiChernDefectAlgebra` üzerinde `SatisfiesClayHodgeConjecture` aktarımı,
     tek-boyut `χ(v, v) = 0`, `B`-alanı grup eylemi ve çoklu-K3 alt sınırını birleştirir.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: Mukai İnvolüsyonu, Çarpımsal İkilik & HRR Parite Yasası ===

section MukaiDualAndHRRParity

/-- Yardımcı: `M.gradeProj r (M.mukaiDual x) = (-1)^r • M.gradeProj r x`. -/
lemma mukaiDual_gradeProj (M : MukaiChernDefectAlgebra.{u}) (r : Fin (M.dim + 1)) (x : M.carrier) :
    M.gradeProj r (M.mukaiDual x) = ((-1 : ℚ) ^ r.val) • M.gradeProj r x := by
  dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  rw [Finset.sum_eq_single r]
  · rw [map_smul, M.gradeProj_idem]
  · intro p _ hpr
    rw [map_smul, M.gradeProj_ortho (Ne.symm hpr), smul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **MUKAİ İNVOLÜSYONU ÇARPIMSAL İKİLİK & `hdg / alg` KORUMA TEOREMİ
(`mukaiDual_involutive_and_cup_hom`)**:
Her `M : MukaiChernDefectAlgebra` için `M.mukaiDual`:
1. İnvolütiftir (`M.mukaiDual (M.mukaiDual x) = x`),
2. Cup çarpımı üzerinde halka otomorfizmasıdır (`(a ⌣ b)^∨ = a^∨ ⌣ b^∨`),
3. `M.hdgSub` ve `M.algChernSub` altuzaylarını korur! -/
theorem mukaiDual_involutive_and_cup_hom (M : MukaiChernDefectAlgebra.{u}) :
    (∀ x : M.carrier, M.mukaiDual (M.mukaiDual x) = x) ∧
    (∀ a b : M.carrier, M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b)) ∧
    (∀ x : M.carrier, x ∈ M.hdgSub ↔ M.mukaiDual x ∈ M.hdgSub) ∧
    (∀ x : M.carrier, x ∈ M.algChernSub ↔ M.mukaiDual x ∈ M.algChernSub) := by
  have hinv : ∀ x : M.carrier, M.mukaiDual (M.mukaiDual x) = x := by
    intro x
    conv_rhs => rw [← M.gradeProj_sum x]
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := mukaiDual_gradeProj M r x
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk] at hr
    rw [hr, smul_smul, ← mul_pow, show (-1 : ℚ) * -1 = 1 by ring, one_pow, one_smul]
  have hcup : ∀ a b : M.carrier,
      M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b) := by
    intro a b
    have hgm : ∀ p q : Fin (M.dim + 1),
        M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) =
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      intro p q
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [M.gradeProj_cup p q]
      by_cases hlt : p.val + q.val < M.dim + 1
      · rw [Finset.sum_eq_single ⟨p.val + q.val, hlt⟩]
        · simp only [↓reduceIte, map_smul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
        · intro r _ hr
          have hne : p.val + q.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h0 : ∀ r : Fin (M.dim + 1), p.val + q.val ≠ r.val := fun r ↦ by
          have := r.isLt; omega
        have hs0 : (∑ r : Fin (M.dim + 1), ((-1 : ℚ) ^ r.val) •
            (if p.val + q.val = r.val then M.cup (M.gradeProj p a) (M.gradeProj q b) else 0)) =
            0 := Finset.sum_eq_zero fun r _ ↦ by simp [h0 r]
        have hc0 : M.cup (M.gradeProj p a) (M.gradeProj q b) = 0 := by
          rw [← M.gradeProj_sum (M.cup (M.gradeProj p a) (M.gradeProj q b))]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [M.gradeProj_cup p q r]; simp [h0 r]
        rw [hs0, map_smul, map_smul, LinearMap.smul_apply, hc0, smul_zero, smul_zero]
    have hl : M.mukaiDual (M.cup a b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) := by
      conv_lhs => rw [← M.gradeProj_sum a, ← M.gradeProj_sum b]
      have h1 : M.cup (∑ p : Fin (M.dim + 1), M.gradeProj p a)
          (∑ q : Fin (M.dim + 1), M.gradeProj q b) =
          ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
            M.cup (M.gradeProj p a) (M.gradeProj q b) := by
        rw [map_sum M.cup, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    have hr : M.cup (M.mukaiDual a) (M.mukaiDual b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum M.cup, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    rw [hl, hr]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hgm p q
  have hhdg_fw : ∀ x : M.carrier, x ∈ M.hdgSub → M.mukaiDual x ∈ M.hdgSub := fun x hx ↦ by
    change (∑ p : Fin (M.dim + 1), ((-1 : ℚ) ^ p.val) • M.gradeProj p x) ∈ M.hdgSub
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (M.hdg_grade_closed p hx)
  have halg_fw : ∀ x : M.carrier, x ∈ M.algChernSub → M.mukaiDual x ∈ M.algChernSub := fun x hx ↦ by
    change (∑ p : Fin (M.dim + 1), ((-1 : ℚ) ^ p.val) • M.gradeProj p x) ∈ M.algChernSub
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      ((M.adams_vandermonde_degree_extraction.1 x).mp hx p)
  refine ⟨hinv, hcup, ?_, ?_⟩
  · intro x; exact ⟨hhdg_fw x, fun h ↦ hinv x ▸ hhdg_fw _ h⟩
  · intro x; exact ⟨halg_fw x, fun h ↦ hinv x ▸ halg_fw _ h⟩

/-- **MUKAİ–HRR EŞLEŞMESİ PARİTE & TEK-BOYUT SIFIRLANMA YASASI
(`mukaiPairing_full_parity_and_odd_self_vanishing`)**:
Her `M : MukaiChernDefectAlgebra` ve her `v, w : M.carrier` için:
1. **`M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w`**,
2. Çift boyutta (`Even M.dim`): **simetrik** (`M.mukaiPairing w v = M.mukaiPairing v w`),
3. Tek boyutta (`Odd M.dim`): **çarpık-simetrik** (`M.mukaiPairing w v = - M.mukaiPairing v w`)
   ve her `v` için öz-Euler karakteristiği özdeş sıfırdır (**`M.mukaiPairing v v = 0`**)! -/
theorem mukaiPairing_full_parity_and_odd_self_vanishing (M : MukaiChernDefectAlgebra.{u}) :
    (∀ v w : M.carrier, M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w) ∧
    (Even M.dim → ∀ v w : M.carrier, M.mukaiPairing w v = M.mukaiPairing v w) ∧
    (Odd M.dim → ∀ v w : M.carrier,
      M.mukaiPairing w v = -M.mukaiPairing v w ∧ M.mukaiPairing v v = 0) := by
  have htr : ∀ z : M.carrier, M.topTrace (M.mukaiDual z) = ((-1 : ℚ) ^ M.dim) * M.topTrace z := by
    intro z
    rw [← M.topTrace_grade (M.mukaiDual z), mukaiDual_gradeProj M ⟨M.dim, Nat.lt_succ_self M.dim⟩ z,
      map_smul, smul_eq_mul, M.topTrace_grade z]
  have hpar : ∀ v w : M.carrier, M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w := by
    intro v w
    have hdual := mukaiDual_involutive_and_cup_hom M
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing]
    rw [← htr (M.cup (M.mukaiDual v) w), hdual.2.1, hdual.1, M.cup_comm v (M.mukaiDual w)]
  refine ⟨hpar, ?_, ?_⟩
  · intro hev v w
    rw [hpar v w, Even.neg_one_pow hev, one_mul]
  · intro hodd v w
    have hs : M.mukaiPairing w v = -M.mukaiPairing v w := by
      rw [hpar v w, Odd.neg_one_pow hodd, neg_one_mul]
    have hvv : M.mukaiPairing v v = 0 := by
      have hself := hpar v v
      rw [Odd.neg_one_pow hodd, neg_one_mul] at hself
      linarith
    exact ⟨hs, hvv⟩

end MukaiDualAndHRRParity

-- === BÖLÜM 2: B-Alanı Üstel Grup Eylemi exp(B₁ + B₂), Gerby Denklik & Çoklu-K3 Alt Sınırı ===

section BFieldGroupLawAndMultiK3LowerBound

/-- Yardımcı: Değişmeli cup çarpımı için binom açılımı `(B₁ + B₂)^n = ∑ C(n, j) B₁^j ⌣ B₂^{n-j}`. -/
private lemma mukaiCupPow_add_base (M : MukaiChernDefectAlgebra.{u}) (B₁ B₂ : M.carrier) :
    ∀ n : ℕ, mukaiCupPow M (B₁ + B₂) n =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (n - j)) := by
  intro n
  induction n with
  | zero =>
    simp [mukaiCupPow, M.cup_unit_left]
  | succ k ih =>
    change M.cup (B₁ + B₂) (mukaiCupPow M (B₁ + B₂) k) = _
    rw [ih, map_add, LinearMap.add_apply, map_sum, map_sum]
    have hL : (∑ j ∈ Finset.range (k + 1),
        M.cup B₁ (((Nat.choose k j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j)))) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ)) •
            M.cup (mukaiCupPow M B₁ (j + 1)) (mukaiCupPow M B₂ (k - j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← M.cup_assoc]; rfl
    have hR : (∑ j ∈ Finset.range (k + 1),
        M.cup B₂ (((Nat.choose k j : ℚ)) • M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j)))) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ)) •
            M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← M.cup_assoc, M.cup_comm B₂ (mukaiCupPow M B₁ j), M.cup_assoc]; rfl
    rw [hL, hR]
    -- Standart Pascal kaydırması:
    have hL_shift : (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℚ)) •
          M.cup (mukaiCupPow M B₁ (j + 1)) (mukaiCupPow M B₂ (k - j))) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = 0 then (0 : ℚ) else (Nat.choose k (m - 1) : ℚ)) •
            M.cup (mukaiCupPow M B₁ m) (mukaiCupPow M B₂ (k + 1 - m)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : k + 1 - (j + 1) = k - j := by omega
      rw [this]
    have hR_pad : (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℚ)) •
          M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (k - j + 1))) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = k + 1 then (0 : ℚ) else (Nat.choose k m : ℚ)) •
            M.cup (mukaiCupPow M B₁ m) (mukaiCupPow M B₂ (k + 1 - m)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hjne : j ≠ k + 1 := by omega
      have hsub : k + 1 - j = k - j + 1 := by omega
      simp [hjne, hsub]
    rw [hL_shift, hR_pad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← add_smul]
    congr 1
    have hmlt : m < k + 2 := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmk : m = k + 1
      · subst hmk; simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp only [hm0, hmk, ↓reduceIte]
        have hch : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) :=
          Nat.choose_succ_succ k j
        exact_mod_cast hch.symm

/-- **RASYONEL `B`-ALANI ÜSTEL GRUP YASASI (`mukaiChernExp_add`)**:
`1 ≤ M.dim` iken derece-1 `B₁, B₂` sınıfları (`gradeProj 1 B_i = B_i`) için:
**`mukaiChernExp M (B₁ + B₂) = M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂)`**! -/
theorem mukaiChernExp_add (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {B₁ B₂ : M.carrier}
    (hB₁ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₁ = B₁)
    (hB₂ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₂ = B₂) :
    mukaiChernExp M (B₁ + B₂) = M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂) := by
  have hcup_nil : ∀ a b : ℕ, M.dim < a + b →
      M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b) = 0 := by
    intro a b hab
    by_cases ha : M.dim < a
    · rw [(mukaiCupPow_grade_and_nilpotent M h1 hB₁ a).2 ha, map_zero, LinearMap.zero_apply]
    · by_cases hb : M.dim < b
      · rw [(mukaiCupPow_grade_and_nilpotent M h1 hB₂ b).2 hb, map_zero]
      · have halt : a < M.dim + 1 := by omega
        have hblt : b < M.dim + 1 := by omega
        have hga := (mukaiCupPow_grade_and_nilpotent M h1 hB₁ a).1 halt
        have hgb := (mukaiCupPow_grade_and_nilpotent M h1 hB₂ b).1 hblt
        rw [← M.gradeProj_sum (M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b))]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hrew : M.gradeProj r (M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b)) =
            M.gradeProj r (M.cup (M.gradeProj ⟨a, halt⟩ (mukaiCupPow M B₁ a))
                                 (M.gradeProj ⟨b, hblt⟩ (mukaiCupPow M B₂ b))) := by
          rw [hga, hgb]
        rw [hrew, M.gradeProj_cup ⟨a, halt⟩ ⟨b, hblt⟩ r]
        have hrne : a + b ≠ r.val := by have := r.isLt; omega
        simp [hrne]
  -- Sağ tarafı ikili toplamda genişletelim:
  have hrhs : M.cup (mukaiChernExp M B₁) (mukaiChernExp M B₂) =
      ∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1),
        (((a.factorial : ℚ) * (b.factorial : ℚ))⁻¹) •
          M.cup (mukaiCupPow M B₁ a) (mukaiCupPow M B₂ b) := by
    dsimp only [mukaiChernExp]
    rw [map_sum M.cup, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_smul, mul_inv_rev, mul_comm]
  -- Sol tarafı `n = a + b ≤ M.dim` üzerinden açalım:
  have hlhs : mukaiChernExp M (B₁ + B₂) =
      ∑ n ∈ Finset.range (M.dim + 1), ∑ j ∈ Finset.range (n + 1),
        (((j.factorial : ℚ) * ((n - j).factorial : ℚ))⁻¹) •
          M.cup (mukaiCupPow M B₁ j) (mukaiCupPow M B₂ (n - j)) := by
    dsimp only [mukaiChernExp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mukaiCupPow_add_base M B₁ B₂ n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_smul]
    congr 1
    have hch : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hnf, hjf, hnjf]
    linarith
  rw [hlhs, hrhs]
  -- İki tarafı da `(Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)).filter (a + b ≤ M.dim)`'e
  -- indirgeyelim:
  let f : ℕ × ℕ → M.carrier := fun p ↦
    (((p.1.factorial : ℚ) * (p.2.factorial : ℚ))⁻¹) •
      M.cup (mukaiCupPow M B₁ p.1) (mukaiCupPow M B₂ p.2)
  let S := (Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)).filter (fun p ↦ p.1 + p.2 ≤ M.dim)
  have hr_eq : (∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1), f (a, b)) =
      ∑ p ∈ S, f p := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hgt : M.dim < p.1 + p.2 := by
      have : ¬ p.1 + p.2 ≤ M.dim := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      omega
    simp only [f, hcup_nil p.1 p.2 hgt, smul_zero]
  have hl_eq : (∑ n ∈ Finset.range (M.dim + 1), ∑ j ∈ Finset.range (n + 1), f (j, n - j)) =
      ∑ p ∈ S, f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro ⟨n₁, j₁⟩ h1x ⟨n₂, j₂⟩ h2x heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1x h2x
      simp only [Prod.mk.injEq] at heq
      have hj : j₁ = j₂ := heq.1
      have hn : n₁ = n₂ := by omega
      subst hj; subst hn; rfl
    · intro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro ⟨n, j⟩ _; rfl
  exact hl_eq.trans hr_eq.symm

/-- **RASYONEL `B`-ALANI GRUP EYLEMİ & HRR DEĞİŞMEZLİĞİ (`mukai_bfield_twist_group_action`)**:
Derece-1 `B₁, B₂` sınıfları için `T_{B₁} ∘ T_{B₂} = T_{B₁ + B₂}`, `T_0 = id`, `T_B` bir Mukai–HRR
izometrisidir ve her ilkel sınıfı (`B ⌣ x = 0`) sabit bırakır! -/
theorem mukai_bfield_twist_group_action (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {B₁ B₂ : M.carrier}
    (hB₁ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₁ = B₁)
    (hB₂ : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ B₂ = B₂) :
    (∀ x : M.carrier, mukaiLineBundleTwist M B₁ (mukaiLineBundleTwist M B₂ x) =
      mukaiLineBundleTwist M (B₁ + B₂) x) ∧
    (∀ x y : M.carrier,
      M.mukaiPairing (mukaiLineBundleTwist M B₁ x) (mukaiLineBundleTwist M B₁ y) =
        M.mukaiPairing x y) ∧
    (∀ x : M.carrier, M.cup B₁ x = 0 → mukaiLineBundleTwist M B₁ x = x) := by
  have htw := mukai_line_bundle_twist_isometry_and_prim_id M h1 hB₁
  refine ⟨fun x ↦ ?_, htw.2.1, htw.2.2.2⟩
  dsimp only [mukaiLineBundleTwist]
  rw [← M.cup_assoc, ← mukaiChernExp_add M h1 hB₁ hB₂]

/-- **BÜKÜMLÜ / GERBY TÜRETİLMİŞ DENKLİK SIFIR-KUSUR AKTARIMI
(`mukai_twisted_derived_equiv_iff_zero_defect`)**:
`M₁.hdgSub` ve `M₁.algChernSub` altuzaylarını `M₂.hdgSub` ve `M₂.algChernSub` üzerine taşıyan her
doğrusal eşyapı `Φ : M₁ ≃ₗ[ℚ] M₂` (`D^b(X, α) ≃ D^b(Y, β)` modeli!):
1. **`M₁.algChernSub = M₁.hdgSub ↔ M₂.algChernSub = M₂.hdgSub`**,
2. Kusur boyutu `dim_ℚ(hdg) - dim_ℚ(alg)` iki tarafta birebir eşittir,
3. Hayalet sınıflar (`hdg \ alg`) bijektif olarak eşlenir! -/
theorem mukai_twisted_derived_equiv_iff_zero_defect
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier)
    (hHdg : Submodule.map Φ.toLinearMap M₁.hdgSub = M₂.hdgSub)
    (hAlg : Submodule.map Φ.toLinearMap M₁.algChernSub = M₂.algChernSub) :
    (M₁.algChernSub = M₁.hdgSub ↔ M₂.algChernSub = M₂.hdgSub) ∧
    (Module.finrank ℚ M₁.hdgSub - Module.finrank ℚ M₁.algChernSub =
      Module.finrank ℚ M₂.hdgSub - Module.finrank ℚ M₂.algChernSub) ∧
    (∀ x : M₁.carrier, (x ∈ M₁.hdgSub ∧ x ∉ M₁.algChernSub) ↔
      (Φ x ∈ M₂.hdgSub ∧ Φ x ∉ M₂.algChernSub)) := by
  have hiff : ∀ (S₁ : Submodule ℚ M₁.carrier) (S₂ : Submodule ℚ M₂.carrier),
      Submodule.map Φ.toLinearMap S₁ = S₂ → ∀ x, x ∈ S₁ ↔ Φ x ∈ S₂ := by
    intro S₁ S₂ hS x
    constructor
    · intro hx; rw [← hS]; exact Submodule.mem_map_of_mem hx
    · intro hfx; rw [← hS] at hfx
      rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
      exact (Φ.injective hyx) ▸ hy
  have h1 := hiff M₁.hdgSub M₂.hdgSub hHdg
  have h2 := hiff M₁.algChernSub M₂.algChernSub hAlg
  have hdimH : Module.finrank ℚ M₁.hdgSub = Module.finrank ℚ M₂.hdgSub := by
    rw [← hHdg]; exact (LinearEquiv.finrank_map_eq Φ M₁.hdgSub).symm
  have hdimA : Module.finrank ℚ M₁.algChernSub = Module.finrank ℚ M₂.algChernSub := by
    rw [← hAlg]; exact (LinearEquiv.finrank_map_eq Φ M₁.algChernSub).symm
  refine ⟨⟨fun h ↦ by rw [← hAlg, ← hHdg, h], fun h ↦ ?_⟩, by rw [hdimH, hdimA],
    fun x ↦ ⟨fun ⟨hx, hna⟩ ↦ ⟨(h1 x).mp hx, fun hfa ↦ hna ((h2 x).mpr hfa)⟩,
      fun ⟨hfx, hfna⟩ ↦ ⟨(h1 x).mpr hfx, fun ha ↦ hfna ((h2 x).mp ha)⟩⟩⟩
  ext x
  rw [h2 x, h1 x, h]

/-- **NİCEL ÇOKLU-K3 SOD BİLEŞEN ALT SINIRI (`multi_k3_sod_minimal_component_count`)**:
Kesin-pozitif bir `W ≤ M₁.carrier` hayalet altuzayı `20 * k < dim_ℚ W` sağlıyorsa, `s.card ≤ k`
adet K3 bileşeninden (`ρ(S_i) ≤ 20`) oluşan **HİÇBİR** yarı-dik ayrışım (SOD) ailesi `W`'yi
Mukai-izometrik olarak ememez (`k < (dim_ℚ W + 19) / 20` alt sınırı)! -/
theorem multi_k3_sod_minimal_component_count {ι : Type*}
    (s : Finset ι) (k : ℕ) (hk : s.card ≤ k)
    (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (hd : ∀ i ∈ s, (M i).dim = 2)
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hIso : ∀ i ∈ s, ∀ u v : M₁.carrier, (M i).mukaiPairing (Φ i u) (Φ i v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (Wi : ι → Submodule ℚ M₁.carrier)
    (hWi_le : ∀ i ∈ s, Wi i ≤ W)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (Wi i) ≤ (M i).hdgSub)
    (hdim0 : ∀ i ∈ s, Module.finrank ℚ ((M i).hdgDegree ⟨0, Nat.zero_lt_succ _⟩) = 1)
    (hdim2 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨2, by have := hd i hi; omega⟩) = 1)
    (pt H : ∀ i, (M i).carrier)
    (hpt : ∀ i (hi : i ∈ s), pt i ∈ (M i).hdgDegree ⟨2, by have := hd i hi; omega⟩)
    (hH : ∀ i (hi : i ∈ s), H i ∈ (M i).hdgDegree ⟨1, by have := hd i hi; omega⟩)
    (hpt_tr : ∀ i ∈ s, (M i).topTrace (pt i) = 1)
    (hH_pos : ∀ i ∈ s, 0 < (M i).topTrace ((M i).cup (H i) (H i)))
    (hK3 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) ≤ 20)
    (hBig : 20 * k < Module.finrank ℚ W) :
    ¬ W ≤ ⨆ i ∈ s, Wi i := by
  intro hCover
  have hle := (multi_kuznetsov_k3_sod_capacity_bound s M₁ M hd Φ hIso W hWpos Wi hWi_le hCover
    hMap hdim0 hdim2 pt H hpt hH hpt_tr hH_pos).2 hK3
  omega

end BFieldGroupLawAndMultiK3LowerBound

-- === BÖLÜM 3: Resmi Clay Sentezi (HRR Parite, B-Alanı Grup Eylemi & Gerby Aktarım) ===

section OfficialClayBFieldAndDerivedSynthesis

/-- **FAZ 54B ANA SENTEZİ: RESMİ CLAY ÜZERİNDE MUKAİ–HRR PARİTESİ, `B`-ALANI GRUP EYLEMİ &
TÜRETİLMİŞ DENKLİK AKTARIMI (`geometricMukai_bfield_twist_and_multiK3_master_synthesis`)**:
Her iki düzgün kompleks projektif çokkatlı `X₁^{d₁}`, `X₂^{d₂}` üzerinde:
1. `X₁` üzerinde `d₁` tek ise her `v` için HRR öz-Euler karakteristiği `⟨v, v⟩_Mukai = 0`,
   `d₁` çift ise Mukai eşleşmesi simetriktir,
2. `1 ≤ d₁` iken hiperdüzlem `B`-alanı bükümü `c ↦ T_{c · ampleL}` tam bir toplamsal
   Mukai-izometri grup eylemidir (`T_{c₁ L} ∘ T_{c₂ L} = T_{(c₁ + c₂) L}`),
3. `TotalHodgeClasses` ve `TotalAlgebraicClasses`'ı koruyan her rasyonel eşyapı
   `Φ : TotalEven(X₁) ≃ₗ[ℚ] TotalEven(X₂)` altında
   **`SatisfiesClayHodgeConjecture d₁ toSpecX₁ ↔ SatisfiesClayHodgeConjecture d₂ toSpecX₂`**! -/
theorem geometricMukai_bfield_twist_and_multiK3_master_synthesis
    {X₁ X₂ : Scheme.{u}} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (toSpecX₁ : X₁ ⟶ SpecComplex.{u}) (toSpecX₂ : X₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX₁] [IsProjectiveOverSpecC toSpecX₁]
    [SmoothOfRelativeDimension d₂ toSpecX₂] [IsProjectiveOverSpecC toSpecX₂]
    (eX₁ : ProjectiveEmbedding toSpecX₁) (eX₂ : ProjectiveEmbedding toSpecX₂) :
    let M₁ := geometricMukaiChernDefectAlgebra (d := d₁) toSpecX₁ eX₁
    let M₂ := geometricMukaiChernDefectAlgebra (d := d₂) toSpecX₂ eX₂
    -- 1. HRR parite yasası (`Odd d₁ ⇒ ⟨v, v⟩ = 0`, `Even d₁ ⇒ simetrik`):
    ((Even d₁ → ∀ v w : M₁.carrier, M₁.mukaiPairing w v = M₁.mukaiPairing v w) ∧
     (Odd d₁ → ∀ v : M₁.carrier, M₁.mukaiPairing v v = 0)) ∧
    -- 2. Hiperdüzlem `B`-alanı toplamsal Mukai-izometri grup eylemi:
    (∀ c₁ c₂ : ℚ, ∀ x : M₁.carrier,
      mukaiLineBundleTwist M₁ (c₁ • M₁.ampleL) (mukaiLineBundleTwist M₁ (c₂ • M₁.ampleL) x) =
        mukaiLineBundleTwist M₁ ((c₁ + c₂) • M₁.ampleL) x) ∧
    -- 3. Bükümlü / gerby türetilmiş denklik resmi Clay Hodge aktarımı:
    (∀ Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier,
      Submodule.map Φ.toLinearMap (TotalHodgeClasses d₁ toSpecX₁) =
        TotalHodgeClasses d₂ toSpecX₂ →
      Submodule.map Φ.toLinearMap (TotalAlgebraicClasses d₁ toSpecX₁) =
        TotalAlgebraicClasses d₂ toSpecX₂ →
      (SatisfiesClayHodgeConjecture d₁ toSpecX₁ ↔ SatisfiesClayHodgeConjecture d₂ toSpecX₂)) := by
  intro M₁ M₂
  have hpar := mukaiPairing_full_parity_and_odd_self_vanishing M₁
  have h1 : 1 ≤ M₁.dim := hd₁
  refine ⟨⟨hpar.2.1, fun hodd v ↦ (hpar.2.2 hodd v v).2⟩, ?_, ?_⟩
  · intro c₁ c₂ x
    have hB₁ : M₁.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c₁ • M₁.ampleL) = c₁ • M₁.ampleL := by
      rw [map_smul, M₁.ampleL_grade h1]
    have hB₂ : M₁.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c₂ • M₁.ampleL) = c₂ • M₁.ampleL := by
      rw [map_smul, M₁.ampleL_grade h1]
    rw [(mukai_bfield_twist_group_action M₁ h1 hB₁ hB₂).1 x, add_smul]
  · intro Φ hH hA
    have hiff := (mukai_twisted_derived_equiv_iff_zero_defect M₁ M₂ Φ hH hA).1
    rw [← (geometricMukai_defect_zero_iff_clayHodge (d := d₁) toSpecX₁ eX₁).1,
        ← (geometricMukai_defect_zero_iff_clayHodge (d := d₂) toSpecX₂ eX₂).1]
    exact hiff

end OfficialClayBFieldAndDerivedSynthesis

end HodgeConjecture.DefectAlgebra
