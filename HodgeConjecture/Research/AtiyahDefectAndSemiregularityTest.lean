/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.DefectAlgebra.GeometricCorrespondenceInstance

/-!
# Faz 41 (Hat A): Atiyah–Chern–Weil Kusur Motoru ve Buchweitz–Flenner Yarı-Düzenlilik Denetimi

Bu bağımsız modül **tek bir yeni `structure` dahi tanımlamadan** (`0 structure`), Markman'ın
6-katlı kesen demeti stratejisinin cebirsel-diferansiyel kalbini — matris değerli çift-derece
Chern–Weil teorisi ile Atiyah–Buchweitz–Flenner yarı-düzenlilik haritasını — ilk ilkelerden
koşulsuz olarak kanıtlar (`0 sorry`, `0 admit`, `0 axiom`, `0 opaque`):

1. **Bölüm 1 — Değişmeli Çift-Derece Kohomoloji `EvenCoh` ve Kübik Chern–Weil Körlüğü**:
   - `evenSubalgebra n`: `ExteriorAlgebra ℚ (Fin n → ℚ)` içinde 2-formların ürettiği alt cebirin
     merkezî ve değişmeli (`CommRing`) olduğu kanıtlanır.
   - `kahlerB_cube_and_weilFormB_linIndep`: `{(Ω_{6,inv}(δ))³, Im(g₀∧…∧g₅)}` doğrusal bağımsızdır.
   - `projectivelyFlat_chernWeil_in_lefschetz`: Projektif düz (`Δ = 0`) demetlerin tüm Chern–Weil
     izleri `Algebra.adjoin ℚ {μ}` (saf Lefschetz) içinde sıkışır; Weil sınıfına erişemez.
   - `sl2_commRing_cube_trace_eq_zero`: Her değişmeli halka üzerinde `M ∈ sl₂(R)` için `tr(M³) = 0`.
   - `skew_commRing_odd_pow_trace_eq_zero`: Her `M ∈ so_r(R)` (`Mᵀ = -M`) için `tr(M^{2k+1}) = 0`.
   - `symplectic_commRing_odd_pow_trace_eq_zero`: Her `M ∈ sp_r(R)` (`J M J⁻¹ = -Mᵀ`) için
     `tr(M^{2k+1}) = 0`.
   - `selfDual_and_rankTwo_cannot_realize_transferred_secantCh3`: `B_t = A_t × E²` üzerinde hiçbir
     projektif düz Lefschetz, rank-2 (`sl₂`), ortogonal (`so_r`) veya simplektik (`sp_r`) eğrilik
     transfer edilmiş Markman kesen sınıfı `T(ch₃(E_eo))`'yu üretemez!

2. **Bölüm 2 — Kesin `sl₆` / `sl₃` Kübik Weil Kaçışı (Sıfır Kähler Bulaşması)**:
   - `cyclicWeilSl6 : Matrix (Fin 6) (Fin 6) CohB`: Tam `(1,1)`-Hodge çift-derece girişli,
     `c₁ = 0`, `c₂ = 0` ve **`(1/6) tr(Δ³) = Im(g₀∧…∧g₅)`** sağlayan açık `sl₆` matrisi!
   - `cyclicWeilSl6_realizes_transferred_secantCh3`: Her `δ ≠ 0` ve `a²+b²+c²+e² = δ` için
     transfer edilmiş `T(ch₃(E_eo))` sınıfını sıfır Kähler bulaşmasıyla birebir gerçekleştirir!
   - `cyclicSl3Real`: Keskin alt rank eşiği `r = 3` (`sl₂` daima `0`, `sl₃` sıfırdan farklı!).

3. **Bölüm 3 — Atiyah–Buchweitz–Flenner Yarı-Düzenlilik Operatörü `σ_Δ`**:
   - `projectivelyFlat_atiyahSemireg_eq_zero`: `Δ = 0` iken `σ_Δ ≡ 0`.
   - `diagonal_atiyahSemireg_kills_offDiag` ve `offDiagSl3Subspace_finrank_eq_six`: Köşegen /
     ayrışık (`Δ = diag d`) her eğrilik için tüm köşegen-dışı engeller (`sl₃` içinde 6-boyutlu,
     `H^{0,2} ⊗ sl₃` üzerinde `6 × 15 = 90` boyutlu) **tüm derecelerde `ker(σ_q)` içinde kalır!**
   - `mixedSl3Atiyah`: Tam `(1,1)`-Hodge, izsiz, saf kübik Weil'li `sl₃` Atiyah sınıfı için:
     - `mixedSl3Atiyah_codim2_semireg_ker_finrank_eq_three`: Kodimension-2 yarı-düzenliliği `σ_0`
       tek başına 3-boyutlu çekirdeğe sahiptir (enjektif DEĞİLDİR!),
     - `mixedSl3Atiyah_codim3_semireg_injective`: Kodimension-3 Weil dereceli `(σ_0, σ_1)` haritası
       tüm 8-boyutlu `sl₃(ℚ)` üzerinde **%100 enjektiftir (`ker = ⊥`)**,
     - `mixedSl3Atiyah_obstruction_vanishing_bridge`: Faz 40B `semiregularity_obstruction_vanishing`
       ölçütüyle birleşerek Hodge-korunumlu deformasyonlarda tüm `sl₃` engellerini sıfırlar!

4. **Bölüm 4 — Faz 41 Çift-Hat Genel Sentezi**:
   - `phase41_dual_track_defectAlgebra_and_atiyah_synthesis`: `DefectAlgebra` (Hat B1 + B2) ile
     Atiyah–Buchweitz–Flenner motorunun (Hat A) tek teoremde koşulsuz birleşimi.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === BÖLÜM 1: Değişmeli Çift-Derece Kohomoloji EvenCoh ve Kübik Chern–Weil Körlüğü ===

section EvenCohomologyAndChernWeilBlindness

/-- `ExteriorAlgebra ℚ (Fin n → ℚ)` içinde tüm derece-2 çarpımların ürettiği çift-derece
alt cebiri (`H^{2•}`). -/
def evenSubalgebra (n : ℕ) : Subalgebra ℚ (ExteriorAlgebra ℚ (Fin n → ℚ)) :=
  Algebra.adjoin ℚ
    {x | ∃ i j : Fin n,
      x = ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) * ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ))}

private lemma evenGen_comm_all (n : ℕ) (i j : Fin n) (y : ExteriorAlgebra ℚ (Fin n → ℚ)) :
    (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin n → ℚ) *
      ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ) : Fin n → ℚ)) * y =
      y * (ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin n → ℚ) *
        ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ) : Fin n → ℚ)) := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.commutes]
  | ι v =>
    set ei := ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin n → ℚ)
    set ej := ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ) : Fin n → ℚ)
    set w := ExteriorAlgebra.ι ℚ v
    have h1 : ej * w = -(w * ej) := ι_anticomm _ _
    have h2 : ei * w = -(w * ei) := ι_anticomm _ _
    calc ei * ej * w = ei * (ej * w) := by rw [mul_assoc]
      _ = -(ei * w * ej) := by rw [h1]; noncomm_ring
      _ = w * (ei * ej) := by rw [h2]; noncomm_ring
  | mul a b iha ihb =>
    rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  | add a b iha ihb =>
    rw [mul_add, add_mul, iha, ihb]

/-- **ÇİFT-DERECE MERKEZÎLİK (`evenSubalgebra_central`)**:
`evenSubalgebra n` içindeki her çift-derece form, tüm dış cebir elemanlarıyla değişmelidir. -/
theorem evenSubalgebra_central (n : ℕ) {x : ExteriorAlgebra ℚ (Fin n → ℚ)}
    (hx : x ∈ evenSubalgebra n) (y : ExteriorAlgebra ℚ (Fin n → ℚ)) :
    x * y = y * x := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, rfl⟩
    exact evenGen_comm_all n i j y
  · intro r
    exact Algebra.commutes r y
  · intro a b _ _ ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro a b _ _ ha hb
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- `evenSubalgebra n` üzerindeki değişmeli halka yapısı. -/
@[instance_reducible]
def evenSubalgebraCommRing (n : ℕ) : CommRing (evenSubalgebra n) :=
  { (inferInstance : Ring (evenSubalgebra n)) with
    mul_comm := fun a b ↦ Subtype.ext (evenSubalgebra_central n a.prop b.val) }

/-- `B_t = A_t × E²` üzerindeki çift-derece kohomoloji halkası `EvenCohB = H^{2•}(B_t, ℚ)`. -/
abbrev EvenCohB : Type := evenSubalgebra 12

lemma eB_mul_mem_even (i j : Fin 12) : eB i * eB j ∈ evenSubalgebra 12 :=
  Algebra.subset_adjoin ⟨i, j, rfl⟩

lemma kahlerB_mem_even (δ : ℚ) : kahlerB δ ∈ evenSubalgebra 12 := by
  dsimp only [kahlerB, kahlerA, kahlerE]
  simp only [map_add, map_smul, map_mul, pullA_eA, pullE_eE]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) (Subalgebra.smul_mem _ ?_ _))
    (add_mem ?_ (Subalgebra.smul_mem _ ?_ _))
  all_goals exact eB_mul_mem_even _ _

private lemma cmulB_gVec_mem_even (a b : Fin 6) :
    (cmulB (gVec a) (gVec b)).1 ∈ evenSubalgebra 12 ∧
    (cmulB (gVec a) (gVec b)).2 ∈ evenSubalgebra 12 := by
  have hmem : ∀ c : Fin 6, ∃ i : Fin 12,
      (gVec c).1 = eB i ∧ ∃ j : Fin 12, (gVec c).2 = eB j ∨ (gVec c).2 = -eB j := fun c ↦ by
    fin_cases c
    · exact ⟨0, rfl, 1, Or.inl rfl⟩
    · exact ⟨2, rfl, 3, Or.inl rfl⟩
    · exact ⟨8, rfl, 9, Or.inl rfl⟩
    · exact ⟨4, rfl, 5, Or.inr rfl⟩
    · exact ⟨6, rfl, 7, Or.inr rfl⟩
    · exact ⟨10, rfl, 11, Or.inr rfl⟩
  rcases hmem a with ⟨i₁, ha1, j₁, ha2⟩
  rcases hmem b with ⟨i₂, hb1, j₂, hb2⟩
  dsimp only [cmulB]
  rw [ha1, hb1]
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rw [ha2, hb2]
  · exact ⟨sub_mem (eB_mul_mem_even _ _) (eB_mul_mem_even _ _),
      add_mem (eB_mul_mem_even _ _) (eB_mul_mem_even _ _)⟩
  · simp only [mul_neg]
    exact ⟨sub_mem (eB_mul_mem_even _ _) (neg_mem (eB_mul_mem_even _ _)),
      add_mem (neg_mem (eB_mul_mem_even _ _)) (eB_mul_mem_even _ _)⟩
  · simp only [neg_mul]
    exact ⟨sub_mem (eB_mul_mem_even _ _) (neg_mem (eB_mul_mem_even _ _)),
      add_mem (eB_mul_mem_even _ _) (neg_mem (eB_mul_mem_even _ _))⟩
  · simp only [mul_neg, neg_mul, neg_neg]
    exact ⟨sub_mem (eB_mul_mem_even _ _) (eB_mul_mem_even _ _),
      add_mem (neg_mem (eB_mul_mem_even _ _)) (neg_mem (eB_mul_mem_even _ _))⟩

/-- `p₀ = g₀ ∧ g₃`, `p₁ = g₁ ∧ g₄`, `p₂ = g₂ ∧ g₅ ∈ H^{1,1}(B_t, ℚ(i))`. -/
def p0B : CohB × CohB := cmulB (gVec 0) (gVec 3)
def p1B : CohB × CohB := cmulB (gVec 1) (gVec 4)
def p2B : CohB × CohB := cmulB (gVec 2) (gVec 5)

/-- `i · p₀ = (-Im p₀, Re p₀) ∈ H^{1,1}(B_t, ℚ(i))`. -/
def ip0B : CohB × CohB := (-p0B.2, p0B.1)

private lemma cmulB_zero_left (y : CohB × CohB) : cmulB (0 : CohB × CohB) y = 0 := by
  ext <;> simp [cmulB]

private lemma cmulB_zero_right (x : CohB × CohB) : cmulB x (0 : CohB × CohB) = 0 := by
  ext <;> simp [cmulB]

private lemma cmulB_assoc_loc (x y z : CohB × CohB) :
    cmulB (cmulB x y) z = cmulB x (cmulB y z) := by
  ext <;> dsimp only [cmulB] <;> noncomm_ring

private lemma cmulB_neg_left_loc (x y : CohB × CohB) : cmulB (-x) y = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma cmulB_neg_right_loc (x y : CohB × CohB) : cmulB x (-y) = -cmulB x y := by
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg] <;> noncomm_ring

private lemma gVec_mem_deg1_loc (a : Fin 6) :
    (gVec a).1 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) ∧
    (gVec a).2 ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) := by
  fin_cases a
  · exact ⟨⟨Pi.single 0 1, rfl⟩, ⟨Pi.single 1 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 2 1, rfl⟩, ⟨Pi.single 3 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 8 1, rfl⟩, ⟨Pi.single 9 1, rfl⟩⟩
  · exact ⟨⟨Pi.single 4 1, rfl⟩, ⟨-Pi.single 5 1, by simp [gVec, eB]⟩⟩
  · exact ⟨⟨Pi.single 6 1, rfl⟩, ⟨-Pi.single 7 1, by simp [gVec, eB]⟩⟩
  · exact ⟨⟨Pi.single 10 1, rfl⟩, ⟨-Pi.single 11 1, by simp [gVec, eB]⟩⟩

private lemma gVec_swap_loc (a b : Fin 6) : cmulB (gVec a) (gVec b) = -cmulB (gVec b) (gVec a) := by
  have hdeg1 : ∀ {x y : CohB},
      x ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) →
      y ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : (Fin 12 → ℚ) →ₗ[ℚ] CohB) →
      x * y = -(y * x) := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ι_anticomm u v
  rcases gVec_mem_deg1_loc a with ⟨ha1, ha2⟩
  rcases gVec_mem_deg1_loc b with ⟨hb1, hb2⟩
  ext <;> dsimp only [cmulB, Prod.fst_neg, Prod.snd_neg]
  · rw [hdeg1 ha1 hb1, hdeg1 ha2 hb2]; abel
  · rw [hdeg1 ha1 hb2, hdeg1 ha2 hb1]; abel

private lemma p012_eq_neg_weilFormB : cmulB (cmulB p0B p1B) p2B = -weilFormB := by
  dsimp only [p0B, p1B, p2B, weilFormB]
  have hsw := gVec_swap_loc
  have hswL : ∀ (a b : Fin 6) (z : CohB × CohB),
      cmulB (gVec a) (cmulB (gVec b) z) = -cmulB (gVec b) (cmulB (gVec a) z) := fun a b z ↦ by
    rw [← cmulB_assoc_loc, hsw a b, cmulB_neg_left_loc, cmulB_assoc_loc]
  simp only [cmulB_assoc_loc]
  rw [hswL 3 1, cmulB_neg_right_loc]
  rw [hswL 4 2, cmulB_neg_right_loc, cmulB_neg_right_loc, cmulB_neg_right_loc, neg_neg]
  rw [hswL 3 2, cmulB_neg_right_loc, cmulB_neg_right_loc]

private lemma ip012_eq_weilFormB_rot :
    cmulB (cmulB ip0B p1B) p2B = (weilFormB.2, -weilFormB.1) := by
  have hi : ∀ x y : CohB × CohB, cmulB (-x.2, x.1) y = (-(cmulB x y).2, (cmulB x y).1) := by
    intro x y; ext <;> dsimp only [cmulB] <;> noncomm_ring
  dsimp only [ip0B]
  rw [hi p0B p1B, hi (cmulB p0B p1B) p2B, p012_eq_neg_weilFormB]
  ext <;> simp

lemma weilFormB_im_mem_even : weilFormB.2 ∈ evenSubalgebra 12 := by
  have h := congrArg Prod.fst ip012_eq_weilFormB_rot
  dsimp only at h
  rw [← h]
  have h0 := cmulB_gVec_mem_even 0 3
  have h1 := cmulB_gVec_mem_even 1 4
  have h2 := cmulB_gVec_mem_even 2 5
  have hi0 : ip0B.1 ∈ evenSubalgebra 12 ∧ ip0B.2 ∈ evenSubalgebra 12 := ⟨neg_mem h0.2, h0.1⟩
  have hm : ∀ {x y : CohB × CohB},
      (x.1 ∈ evenSubalgebra 12 ∧ x.2 ∈ evenSubalgebra 12) →
      (y.1 ∈ evenSubalgebra 12 ∧ y.2 ∈ evenSubalgebra 12) →
      ((cmulB x y).1 ∈ evenSubalgebra 12 ∧ (cmulB x y).2 ∈ evenSubalgebra 12) :=
    fun hx hy ↦ ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem hx.2 hy.2),
      add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  exact (hm (hm hi0 h1) h2).1

/-- **`(Ω_{6,inv}(δ))³` VE `Im(g₀∧…∧g₅)` DOĞRUSAL BAĞIMSIZDIR**
(`kahlerB_cube_and_weilFormB_linIndep`): Her `δ ≠ 0` için `B_t = A_t × E²` üzerinde Kähler
küpü ile saf Weil `(3,3)`-sınıfı doğrusal bağımsızdır (`weilFormB.2 ≠ 0` ve saf Lefschetz
katı değildir). -/
theorem kahlerB_cube_and_weilFormB_linIndep (δ : ℚ) (hδ : δ ≠ 0) :
    LinearIndependent ℚ ![(kahlerB δ) ^ 3, weilFormB.2] := by
  have hA := suInvariantsA_linearIndependent δ
  have hwRe_ne : weilReA ≠ 0 := hA.ne_zero 1
  have hKA_ne : (kahlerA δ) ^ 2 ≠ 0 := hA.ne_zero 0
  have hcont_add : ∀ (x y : CohB) (ν : CohE),
      contractE2 (x + y) ν = contractE2 x ν + contractE2 y ν := fun x y ν ↦ by
    dsimp only [contractE2]; rw [add_mul, map_add]
  have hcont_smul : ∀ (c : ℚ) (x : CohB) (ν : CohE),
      contractE2 (c • x) ν = c • contractE2 x ν := fun c x ν ↦ by
    dsimp only [contractE2]; rw [smul_mul_assoc, map_smul]
  have hcont_r_add : ∀ (x : CohB) (ν₁ ν₂ : CohE),
      contractE2 x (ν₁ + ν₂) = contractE2 x ν₁ + contractE2 x ν₂ := fun x ν₁ ν₂ ↦ by
    dsimp only [contractE2]; rw [map_add, mul_add, map_add]
  have hcont_r_smul : ∀ (x : CohB) (c : ℚ) (ν : CohE),
      contractE2 x (c • ν) = c • contractE2 x ν := fun x c ν ↦ by
    dsimp only [contractE2]; rw [map_smul, mul_smul_comm, map_smul]
  have hTr1 := transfer_secantCh3EO_eq 1 one_ne_zero 1 0 0 0 (by norm_num)
  have hCw1 := transferred_secantCh3_contractions_recover_weilA 1 one_ne_zero 1 0 0 0 (by norm_num)
  have hTr2 := transfer_secantCh3EO_eq 2 (by norm_num) 1 1 0 0 (by norm_num)
  have hCw2 :=
    transferred_secantCh3_contractions_recover_weilA 2 (by norm_num) 1 1 0 0 (by norm_num)
  have hW_im : contractE2 weilFormB.2 imG25E = (-2 : ℚ) • weilReA := by
    have h1 := hCw1.1
    rw [hTr1, hcont_smul] at h1
    have h2 := congrArg (fun z : CohA ↦ (-16 : ℚ) • z) h1
    simp only [smul_smul] at h2
    have hl : (-16 : ℚ) * -(1 / (16 * 1)) = 1 := by norm_num
    have hr : (-16 : ℚ) * (1 / (8 * 1)) = -2 := by norm_num
    rw [hl, hr, one_smul] at h2
    exact h2
  have hW_k1 : contractE2 weilFormB.2 (kahlerE 1) = 0 := by
    have h1 := hCw1.2.2
    rw [hTr1, hcont_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hW_k2 : contractE2 weilFormB.2 (kahlerE 2) = 0 := by
    have h1 := hCw2.2.2
    rw [hTr2, hcont_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hW_e23 : contractE2 weilFormB.2 (eE 2 * eE 3) = 0 := by
    have hdiff : (kahlerE 1) - (kahlerE 2) = (1 / 2 : ℚ) • (eE 2 * eE 3) := by
      dsimp only [kahlerE]; module
    have h0 : contractE2 weilFormB.2 ((kahlerE 1) - (kahlerE 2)) = 0 := by
      rw [sub_eq_add_neg, hcont_r_add, show -(kahlerE 2) = (-1 : ℚ) • kahlerE 2 by module,
        hcont_r_smul, hW_k1, hW_k2, smul_zero, add_zero]
    rw [hdiff, hcont_r_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hW_e01 : contractE2 weilFormB.2 (eE 0 * eE 1) = 0 := by
    have h1 := hW_k1
    dsimp only [kahlerE] at h1
    rw [inv_one, one_smul, hcont_r_add, hW_e23, add_zero] at h1
    exact h1
  have hW_kah : contractE2 weilFormB.2 (kahlerE δ) = 0 := by
    dsimp only [kahlerE]
    rw [hcont_r_add, hcont_r_smul, hW_e01, hW_e23, smul_zero, add_zero]
  have hOm := omega20_exact_decomposition δ hδ
  have hOmC := omega20_exact_kunneth_contractions δ hδ
  have hK_im : contractE2 ((kahlerB δ) ^ 3) imG25E = 0 := by
    have h1 := hOmC.1
    rw [hOm, hcont_add, hcont_smul, hcont_smul, hW_im, smul_smul] at h1
    have h2 : (-(4 * δ / 3)) • contractE2 ((kahlerB δ) ^ 3) imG25E = 0 := by
      have h20 : (20 : ℚ) * -2 = -40 := by norm_num
      rw [h20] at h1
      have hsub := congrArg (fun z : CohA ↦ z - (-40 : ℚ) • weilReA) h1
      simpa only [add_sub_cancel_right, sub_self] using hsub
    have hc : -(4 * δ / 3) ≠ 0 := by
      intro hz; apply hδ; linarith
    exact (smul_eq_zero.mp h2).resolve_left hc
  have hK_kah : contractE2 ((kahlerB δ) ^ 3) (kahlerE δ) = (6 / δ) • (kahlerA δ) ^ 2 := by
    have h1 := hOmC.2.2
    rw [hOm, hcont_add, hcont_smul, hcont_smul, hW_kah, smul_zero, add_zero] at h1
    have h2 := congrArg (fun z : CohA ↦ (-(3 / (4 * δ))) • z) h1
    simp only [smul_smul] at h2
    have hl : -(3 / (4 * δ)) * -(4 * δ / 3) = 1 := by field_simp [hδ]
    have hr : -(3 / (4 * δ)) * -8 = 6 / δ := by field_simp [hδ]; ring
    rw [hl, hr, one_smul] at h2
    exact h2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hci : c 1 = 0 := by
    have h1 := congrArg (fun x ↦ contractE2 x imG25E) hc
    rw [hcont_add, hcont_smul, hcont_smul, hK_im, hW_im, smul_zero, zero_add, smul_smul] at h1
    have hzero : contractE2 (0 : CohB) imG25E = 0 := by
      dsimp only [contractE2]; rw [zero_mul, map_zero]
    rw [hzero] at h1
    have hmul0 := (smul_eq_zero.mp h1).resolve_right hwRe_ne
    linarith
  have hck : c 0 = 0 := by
    have h1 := congrArg (fun x ↦ contractE2 x (kahlerE δ)) hc
    rw [hcont_add, hcont_smul, hcont_smul, hK_kah, hW_kah, smul_zero, add_zero, smul_smul] at h1
    have hzero : contractE2 (0 : CohB) (kahlerE δ) = 0 := by
      dsimp only [contractE2]; rw [zero_mul, map_zero]
    rw [hzero] at h1
    have hmul0 := (smul_eq_zero.mp h1).resolve_right hKA_ne
    have h6 : (6 : ℚ) / δ ≠ 0 := div_ne_zero (by norm_num) hδ
    exact (mul_eq_zero.mp hmul0).resolve_right h6
  intro i; fin_cases i
  · exact hck
  · exact hci

lemma weilFormB_im_ne_zero : weilFormB.2 ≠ 0 :=
  (kahlerB_cube_and_weilFormB_linIndep 1 one_ne_zero).ne_zero 1

/-- **PROJEKTİF DÜZ / YARI-HOMOJEN DEMET KÖRLÜĞÜ (`projectivelyFlat_chernWeil_in_lefschetz`)**:
Herhangi bir değişmeli `ℚ`-cebiri `R` üzerinde izsiz kusuru sıfır olan (`a = μ • I_r`) bir eğrilik
matrisi için tüm Chern–Weil kuvvet izleri `(a ^ k).trace = (r : ℚ) • μ ^ k` olup
`Algebra.adjoin ℚ {μ}` alt cebirinde kalır! -/
theorem projectivelyFlat_chernWeil_in_lefschetz {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (μ : R) (k : ℕ) :
    ((μ • (1 : Matrix (Fin r) (Fin r) R)) ^ k).trace = (r : ℚ) • (μ ^ k) ∧
    ((μ • (1 : Matrix (Fin r) (Fin r) R)) ^ k).trace ∈ Algebra.adjoin ℚ ({μ} : Set R) := by
  have hpow : (μ • (1 : Matrix (Fin r) (Fin r) R)) ^ k =
      (μ ^ k) • (1 : Matrix (Fin r) (Fin r) R) := by
    rw [smul_pow, one_pow]
  have htr : ((μ • (1 : Matrix (Fin r) (Fin r) R)) ^ k).trace = (r : ℚ) • (μ ^ k) := by
    rw [hpow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    change (μ ^ k) * (r : R) = (r : ℚ) • (μ ^ k)
    rw [Algebra.smul_def, mul_comm, map_natCast]
  refine ⟨htr, ?_⟩
  rw [htr]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin rfl) k) (r : ℚ)

/-- **RANK-2 `sl₂(R)` KÜBİK CHERN–WEİL KÖRLÜĞÜ (`sl2_commRing_cube_trace_eq_zero`)**:
Her değişmeli halka `R` (özellikle tüm çift-derece diferansiyel formlar `H^{2•}`) üzerinde
izsiz her `2 × 2` matris `M ∈ sl₂(R)` için **`(M ^ 3).trace = 0`** özdeş olarak sıfırdır! -/
theorem sl2_commRing_cube_trace_eq_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (hTr : M.trace = 0) :
    (M ^ 3).trace = 0 := by
  have h11 : M 1 1 = -M 0 0 := by
    have h := hTr
    rw [Matrix.trace, Fin.sum_univ_two] at h
    simp only [Matrix.diag_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [pow_succ, pow_two, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, h11]
  ring

private lemma matrix_transpose_pow {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (n : ℕ) : (M ^ n)ᵀ = (Mᵀ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, pow_succ']

/-- **ORTOGONAL `so_r(R)` TEK-DERECE CHERN–WEİL KÖRLÜĞÜ (`skew_commRing_odd_pow_trace_eq_zero`)**:
Her değişmeli `ℚ`-cebiri `R` ve ters-simetrik `Mᵀ = -M` için **tüm tek kuvvetler**
`2k + 1` (özellikle `ch₃`, `k = 1`!) özdeş olarak sıfırlanır: `(M ^ (2 * k + 1)).trace = 0`! -/
theorem skew_commRing_odd_pow_trace_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) R) (hSkew : Mᵀ = -M) (k : ℕ) :
    (M ^ (2 * k + 1)).trace = 0 := by
  have hT : (M ^ (2 * k + 1))ᵀ = -(M ^ (2 * k + 1)) := by
    rw [matrix_transpose_pow, hSkew, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
  have heq : (M ^ (2 * k + 1)).trace = -(M ^ (2 * k + 1)).trace := by
    calc (M ^ (2 * k + 1)).trace = ((M ^ (2 * k + 1))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (-(M ^ (2 * k + 1))).trace := by rw [hT]
      _ = -(M ^ (2 * k + 1)).trace := Matrix.trace_neg _
  have h2 : (2 : ℚ) • (M ^ (2 * k + 1)).trace = 0 := by
    rw [two_smul]
    nth_rw 2 [heq]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **SİMPLEKTİK `sp_r(R)` TEK-DERECE CHERN–WEİL KÖRLÜĞÜ
(`symplectic_commRing_odd_pow_trace_eq_zero`)**:
Her değişmeli `ℚ`-cebiri `R` ve terslenebilir `J` (`Jinv * J = 1`) için `J M Jinv = -Mᵀ` sağlayan
her simplektik eğrilik `M ∈ sp_r(R)` tüm tek kuvvetlerde sıfır izlidir:
`(M ^ (2 * k + 1)).trace = 0`! -/
theorem symplectic_commRing_odd_pow_trace_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (J Jinv M : Matrix (Fin r) (Fin r) R)
    (hInv : Jinv * J = 1) (hSp : J * M * Jinv = -Mᵀ) (k : ℕ) :
    (M ^ (2 * k + 1)).trace = 0 := by
  have hconj_succ : ∀ n : ℕ, J * (M ^ (n + 1)) * Jinv = (-Mᵀ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hSp
    | succ n ih =>
      calc J * (M ^ (n + 2)) * Jinv
          = J * (M ^ (n + 1) * M) * Jinv := by rw [pow_succ]
        _ = (J * M ^ (n + 1)) * (1 * M) * Jinv := by simp only [one_mul, mul_assoc]
        _ = (J * M ^ (n + 1) * Jinv) * (J * M * Jinv) := by
            rw [← hInv]; simp only [mul_assoc]
        _ = (-Mᵀ) ^ (n + 1) * (-Mᵀ) := by rw [ih, hSp]
        _ = (-Mᵀ) ^ (n + 2) := (pow_succ _ _).symm
  have hstep := hconj_succ (2 * k)
  have hT : (-Mᵀ) ^ (2 * k + 1) = -((M ^ (2 * k + 1))ᵀ) := by
    rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul, matrix_transpose_pow]
  have heq : (M ^ (2 * k + 1)).trace = -(M ^ (2 * k + 1)).trace := by
    calc (M ^ (2 * k + 1)).trace
        = (M ^ (2 * k + 1) * 1).trace := by rw [mul_one]
      _ = (M ^ (2 * k + 1) * (Jinv * J)).trace := by rw [hInv]
      _ = ((M ^ (2 * k + 1) * Jinv) * J).trace := by rw [mul_assoc]
      _ = (J * (M ^ (2 * k + 1) * Jinv)).trace := Matrix.trace_mul_comm _ _
      _ = (J * M ^ (2 * k + 1) * Jinv).trace := by rw [mul_assoc]
      _ = ((-Mᵀ) ^ (2 * k + 1)).trace := by rw [hstep]
      _ = (-((M ^ (2 * k + 1))ᵀ)).trace := by rw [hT]
      _ = -(M ^ (2 * k + 1)).trace := by rw [Matrix.trace_neg, Matrix.trace_transpose]
  have h2 : (2 : ℚ) • (M ^ (2 * k + 1)).trace = 0 := by
    rw [two_smul]
    nth_rw 2 [heq]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **ÖZ-EŞLENİK VE RANK-2 DEMETLERİN MARKMAN `T(ch₃(E_eo))` WEİL KÖRLÜĞÜ
(`selfDual_and_rankTwo_cannot_realize_transferred_secantCh3`)**:
Her `δ ≠ 0` ve `a² + b² + c² + e² = δ` için, transfer edilmiş Markman kesen sınıfı
`α = T(ch₃(E_eo)) = -(1/(16δ)) Im(g₀∧…∧g₅) ∈ H⁶(B_t, ℚ)`:
1. Hiçbir projektif düz Lefschetz eğriliği (`a = (c · Ω_{6,inv}(δ)) I_r`) tarafından üretilemez;
2. Hiçbir rank-2 izsiz `Δ ∈ sl₂(EvenCohB)` tarafından üretilemez;
3. Hiçbir ortogonal `Δ ∈ so_r(EvenCohB)` (`Δᵀ = -Δ`) tarafından üretilemez;
4. Hiçbir simplektik `Δ ∈ sp_r(EvenCohB)` (`J Δ Jinv = -Δᵀ`) tarafından üretilemez! -/
theorem selfDual_and_rankTwo_cannot_realize_transferred_secantCh3
    (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    let α : CohB := sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2)
    (∀ (r : ℕ) (q : ℚ),
      (1 / 6 : ℚ) • (((⟨q • kahlerB δ, Subalgebra.smul_mem _ (kahlerB_mem_even δ) q⟩ : EvenCohB) •
        (1 : Matrix (Fin r) (Fin r) EvenCohB)) ^ 3).trace.val ≠ α) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) EvenCohB), M.trace = 0 →
      (1 / 6 : ℚ) • ((M ^ 3).trace).val ≠ α) ∧
    (∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) EvenCohB), Mᵀ = -M →
      (1 / 6 : ℚ) • ((M ^ 3).trace).val ≠ α) ∧
    (∀ (r : ℕ) (J Jinv M : Matrix (Fin r) (Fin r) EvenCohB),
      Jinv * J = 1 → J * M * Jinv = -Mᵀ →
      (1 / 6 : ℚ) • ((M ^ 3).trace).val ≠ α) := by
  intro α
  have hα_eq : α = -(1 / (16 * δ)) • weilFormB.2 :=
    transfer_secantCh3EO_eq δ hδ a b c e hsum
  have hcoeff_ne : -(1 / (16 * δ)) ≠ 0 := by
    intro hz
    have h16 : (16 : ℚ) * δ ≠ 0 := mul_ne_zero (by norm_num) hδ
    have : (1 : ℚ) / (16 * δ) = 0 := by linarith
    exact div_ne_zero one_ne_zero h16 this
  have hα_ne : α ≠ 0 := by
    rw [hα_eq]
    intro h0
    exact hcoeff_ne ((smul_eq_zero.mp h0).resolve_right weilFormB_im_ne_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r q heq
    set μ : EvenCohB := ⟨q • kahlerB δ, Subalgebra.smul_mem _ (kahlerB_mem_even δ) q⟩
    have htr := (@projectivelyFlat_chernWeil_in_lefschetz EvenCohB (evenSubalgebraCommRing 12)
      inferInstance r μ 3).1
    rw [htr] at heq
    have hμ3 : (μ ^ 3).val = (q ^ 3) • (kahlerB δ) ^ 3 := by
      change (q • kahlerB δ) ^ 3 = (q ^ 3) • (kahlerB δ) ^ 3
      rw [smul_pow]
    change (1 / 6 : ℚ) • ((r : ℚ) • (μ ^ 3).val) = α at heq
    rw [hμ3, hα_eq, smul_smul, smul_smul] at heq
    have hli := kahlerB_cube_and_weilFormB_linIndep δ hδ
    have hcomb :
        ((1 / 6 : ℚ) * (r : ℚ) * q ^ 3) • (kahlerB δ) ^ 3 +
          (1 / (16 * δ)) • weilFormB.2 = 0 := by
      rw [heq, neg_smul, neg_add_cancel]
    have hc := Fintype.linearIndependent_iff.mp hli
      ![(1 / 6 : ℚ) * (r : ℚ) * q ^ 3, 1 / (16 * δ)] (by
        rw [Fin.sum_univ_two]
        simpa using hcomb) 1
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    exact hcoeff_ne (by linarith)
  · intro M hTr heq
    rw [@sl2_commRing_cube_trace_eq_zero EvenCohB (evenSubalgebraCommRing 12) M hTr] at heq
    exact hα_ne (by simpa using heq.symm)
  · intro r M hSkew heq
    rw [@skew_commRing_odd_pow_trace_eq_zero EvenCohB (evenSubalgebraCommRing 12)
      inferInstance r M hSkew 1] at heq
    exact hα_ne (by simpa using heq.symm)
  · intro r J Jinv M hInv hSp heq
    rw [@symplectic_commRing_odd_pow_trace_eq_zero EvenCohB (evenSubalgebraCommRing 12)
      inferInstance r J Jinv M hInv hSp 1] at heq
    exact hα_ne (by simpa using heq.symm)

end EvenCohomologyAndChernWeilBlindness

-- === BÖLÜM 2: Kesin sl₆ / sl₃ Kübik Weil Kaçışı (c₁ = 0, c₂ = 0, ch₃ = Im(g₀∧…∧g₅)) ===

section ExactSl6AndSl3CubicWeilEscape

/-- `M₃(CohB ⊗ ℚ(i))` çarpımı. -/
def cmulMat3 (A B : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
  fun i j ↦ ∑ k : Fin 3, cmulB (A i k) (B k j)

/-- `M₃(CohB ⊗ ℚ(i)) ↪ M₆(CohB)` gerçelleştirme gömülmesi (`(u, v) ↦ [[u, -v], [v, u]]`). -/
def realify3x3 (M : Matrix (Fin 3) (Fin 3) (CohB × CohB)) : Matrix (Fin 6) (Fin 6) CohB :=
  fun i j ↦
    let block := M ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
    if i.val % 2 = 0 then
      if j.val % 2 = 0 then block.1 else -block.2
    else
      if j.val % 2 = 0 then block.2 else block.1

private lemma realify3x3_mul (A B : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    realify3x3 A * realify3x3 B = realify3x3 (cmulMat3 A B) := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum6 : ∀ f : Fin 6 → CohB,
      ∑ k : Fin 6, f k =
        ∑ m : Fin 3, (f ⟨2 * m.val, by omega⟩ + f ⟨2 * m.val + 1, by omega⟩) := fun f ↦ by
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5)
    abel
  rw [hsum6]
  dsimp only [realify3x3, cmulMat3]
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp only [hi, hj, ↓reduceIte]
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]
    noncomm_ring
  · rw [Prod.snd_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]
    noncomm_ring
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]
    abel
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (2 * m.val) % 2 = 0 := by omega
    have hm1 : ¬ (2 * m.val + 1) % 2 = 0 := by omega
    have hd0 : (⟨(2 * m.val) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 3) = m := Fin.ext (by dsimp; omega)
    simp only [hm0, hm1, ↓reduceIte, hd0, hd1, cmulB]
    noncomm_ring

private lemma realify3x3_trace (M : Matrix (Fin 3) (Fin 3) (CohB × CohB)) :
    (realify3x3 M).trace = (2 : ℚ) • ∑ m : Fin 3, (M m m).1 := by
  rw [Matrix.trace, Fin.sum_univ_six, Fin.sum_univ_three]
  simp only [Matrix.diag_apply]
  dsimp only [realify3x3]
  change (M 0 0).1 + (M 0 0).1 + (M 1 1).1 + (M 1 1).1 + (M 2 2).1 + (M 2 2).1 =
    (2 : ℚ) • ((M 0 0).1 + (M 1 1).1 + (M 2 2).1)
  module

/-- Döngüsel `sl₃(ℚ(i))` Weil eğrilik matrisi `[[0, i·p₀, 0], [0, 0, p₁], [p₂, 0, 0]]`. -/
def cyclicWeilC3 : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ip0B
    | 1, 2 => p1B
    | 2, 0 => p2B
    | _, _ => 0

/-- **KESİN `sl₆(H^{1,1}(B_t, ℚ))` WEİL EĞRİLİK TANIĞI (`cyclicWeilSl6`)**:
`c₁ = 0`, `c₂ = 0`, `(1/6) tr(Δ³) = Im(g₀∧…∧g₅)` (sıfır Kähler bulaşması!). -/
def cyclicWeilSl6 : Matrix (Fin 6) (Fin 6) CohB :=
  realify3x3 cyclicWeilC3

private lemma hodgeOpB_apply (v : Fin 12 → ℚ) (j : Fin 12) :
    hodgeOpB v j =
      if h : j.val % 2 = 0 then v ⟨j.val + 1, by omega⟩ else -v ⟨j.val - 1, by omega⟩ := by
  dsimp only [hodgeOpB, suH6RealOp, LinearMap.coe_mk, AddHom.coe_mk]
  set a : Fin 6 := gOfSlot ⟨j.val / 2, by omega⟩
  have hslot : slotOfG a = ⟨j.val / 2, by omega⟩ := by
    dsimp only [a]
    generalize (⟨j.val / 2, by omega⟩ : Fin 6) = s
    fin_cases s <;> rfl
  have hslot_val : (slotOfG a).val = j.val / 2 := congrArg Fin.val hslot
  have hsg_all : ∀ c : Fin 6, sixfoldGSign c * sixfoldGSign c = 1 := fun c ↦ by
    fin_cases c <;> norm_num [sixfoldGSign]
  have hsg : sixfoldGSign a * sixfoldGSign a = 1 := hsg_all a
  by_cases hj : j.val % 2 = 0
  · simp only [hj, ↓reduceIte, ↓reduceDIte]
    rw [Finset.sum_eq_single a]
    · simp only [hodgeMatrixB, Matrix.diagonal_apply_eq, zero_mul, zero_add]
      have hidx : (⟨2 * (slotOfG a).val + 1, by omega⟩ : Fin 12) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hslot_val]; omega)
      rw [hidx, hsg, one_mul]
    · intro b _ hba
      simp [hodgeMatrixB, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp only [hj, ↓reduceIte, ↓reduceDIte]
    rw [Finset.sum_eq_single a]
    · simp only [hodgeMatrixB, Matrix.diagonal_apply_eq, zero_mul, add_zero]
      have hidx : (⟨2 * (slotOfG a).val, by omega⟩ : Fin 12) = ⟨j.val - 1, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hslot_val]; omega)
      rw [hidx]; calc sixfoldGSign a * (-(sixfoldGSign a) * v ⟨j.val - 1, by omega⟩)
          = -((sixfoldGSign a * sixfoldGSign a) * v ⟨j.val - 1, by omega⟩) := by ring
        _ = -v ⟨j.val - 1, by omega⟩ := by rw [hsg, one_mul]
    · intro b _ hba
      simp [hodgeMatrixB, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
    · intro h; exact absurd (Finset.mem_univ a) h

/-- `g_a` taban vektörlerinin `J_B` altındaki özdeğerleri (`D_{J_B}(g_a) = ±i · g_a`). -/
private lemma hodgeOpB_on_gVec (a : Fin 6) :
    extDeriv hodgeOpB (gVec a).1 = -(sixfoldGSign a) • (gVec a).2 ∧
    extDeriv hodgeOpB (gVec a).2 = (sixfoldGSign a) • (gVec a).1 := by
  have hev : ∀ k : Fin 6,
      extDeriv hodgeOpB (eB ⟨2 * k.val, by omega⟩) = -(eB ⟨2 * k.val + 1, by omega⟩) ∧
      extDeriv hodgeOpB (eB ⟨2 * k.val + 1, by omega⟩) = eB ⟨2 * k.val, by omega⟩ := by
    intro k
    have h0 : hodgeOpB (Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ)) =
        -Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ) := by
      funext j
      rw [hodgeOpB_apply, Pi.neg_apply]
      by_cases hj : j.val % 2 = 0
      · simp only [hj, ↓reduceDIte]
        have hne1 : (⟨j.val + 1, by omega⟩ : Fin 12) ≠ ⟨2 * k.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : j ≠ ⟨2 * k.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      · simp only [hj, ↓reduceDIte]
        by_cases heq : j = ⟨2 * k.val + 1, by omega⟩
        · have hsub : (⟨j.val - 1, by omega⟩ : Fin 12) = ⟨2 * k.val, by omega⟩ := by
            have hv := congrArg Fin.val heq
            exact Fin.ext (by dsimp at hv ⊢; omega)
          rw [hsub, heq, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨j.val - 1, by omega⟩ : Fin 12) ≠ ⟨2 * k.val, by omega⟩ := by
            intro h; apply heq; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne heq]
    have h1 : hodgeOpB (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin 12) (1 : ℚ)) =
        Pi.single (⟨2 * k.val, by omega⟩ : Fin 12) (1 : ℚ) := by
      funext j
      rw [hodgeOpB_apply]
      by_cases hj : j.val % 2 = 0
      · simp only [hj, ↓reduceDIte]
        by_cases heq : j = ⟨2 * k.val, by omega⟩
        · have hadd : (⟨j.val + 1, by omega⟩ : Fin 12) = ⟨2 * k.val + 1, by omega⟩ := by
            have hv := congrArg Fin.val heq
            exact Fin.ext (by dsimp at hv ⊢; omega)
          rw [hadd, heq, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨j.val + 1, by omega⟩ : Fin 12) ≠ ⟨2 * k.val + 1, by omega⟩ := by
            intro h; apply heq; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne heq]
      · simp only [hj, ↓reduceDIte]
        have hne1 : (⟨j.val - 1, by omega⟩ : Fin 12) ≠ ⟨2 * k.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : j ≠ ⟨2 * k.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    constructor
    · dsimp only [eB]; rw [extDeriv_ι, h0, map_neg]
    · dsimp only [eB]; rw [extDeriv_ι, h1]
  fin_cases a
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 0).1,
      by simpa [gVec, sixfoldGSign] using (hev 0).2⟩
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 1).1,
      by simpa [gVec, sixfoldGSign] using (hev 1).2⟩
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 4).1,
      by simpa [gVec, sixfoldGSign] using (hev 4).2⟩
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 2).1,
      by simpa [gVec, sixfoldGSign, map_neg] using congrArg Neg.neg (hev 2).2⟩
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 3).1,
      by simpa [gVec, sixfoldGSign, map_neg] using congrArg Neg.neg (hev 3).2⟩
  · exact ⟨by simpa [gVec, sixfoldGSign] using (hev 5).1,
      by simpa [gVec, sixfoldGSign, map_neg] using congrArg Neg.neg (hev 5).2⟩

private lemma hodgeOpB_pair_11 (a b : Fin 6)
    (ha : sixfoldGSign a = 1) (hb : sixfoldGSign b = -1) :
    extDeriv hodgeOpB (cmulB (gVec a) (gVec b)).1 = 0 ∧
    extDeriv hodgeOpB (cmulB (gVec a) (gVec b)).2 = 0 := by
  rcases hodgeOpB_on_gVec a with ⟨ha1, ha2⟩
  rcases hodgeOpB_on_gVec b with ⟨hb1, hb2⟩
  rw [ha] at ha1 ha2; rw [hb] at hb1 hb2
  simp only [one_smul, neg_smul, neg_neg] at ha1 ha2 hb1 hb2
  dsimp only [cmulB]
  constructor
  · simp only [map_sub, extDeriv_mul, ha1, ha2, hb1, hb2, mul_neg, neg_mul]
    abel
  · simp only [map_add, extDeriv_mul, ha1, ha2, hb1, hb2, mul_neg, neg_mul]
    abel

private lemma p012_are_hodge11 :
    (extDeriv hodgeOpB p0B.1 = 0 ∧ extDeriv hodgeOpB p0B.2 = 0) ∧
    (extDeriv hodgeOpB p1B.1 = 0 ∧ extDeriv hodgeOpB p1B.2 = 0) ∧
    (extDeriv hodgeOpB p2B.1 = 0 ∧ extDeriv hodgeOpB p2B.2 = 0) :=
  ⟨hodgeOpB_pair_11 0 3 rfl rfl, hodgeOpB_pair_11 1 4 rfl rfl, hodgeOpB_pair_11 2 5 rfl rfl⟩

/-- **KESİN `sl₆` KÜBİK WEİL KAÇIŞI (`cyclicWeilSl6_exact_chernWeil`)**:
`cyclicWeilSl6 ∈ sl₆(H^{1,1}(B_t, ℚ))` için:
1. Her giriş çift-derece (`evenSubalgebra 12`) ve saf `(1,1)`-Hodge (`extDeriv hodgeOpB = 0`),
2. `tr(Δ) = 0` (`c₁ = 0`),
3. `tr(Δ²) = 0` (`c₂ = 0`),
4. **`(1 / 6 : ℚ) • tr(Δ³) = Im(g₀∧g₁∧g₂∧g₃∧g₄∧g₅)`** (sıfır Kähler bulaşması!). -/
theorem cyclicWeilSl6_exact_chernWeil :
    (∀ i j : Fin 6, cyclicWeilSl6 i j ∈ evenSubalgebra 12) ∧
    (∀ i j : Fin 6, extDeriv hodgeOpB (cyclicWeilSl6 i j) = 0) ∧
    cyclicWeilSl6.trace = 0 ∧
    (cyclicWeilSl6 ^ 2).trace = 0 ∧
    (1 / 6 : ℚ) • (cyclicWeilSl6 ^ 3).trace = weilFormB.2 := by
  have hp0e : p0B.1 ∈ evenSubalgebra 12 ∧ p0B.2 ∈ evenSubalgebra 12 := cmulB_gVec_mem_even 0 3
  have hp1e : p1B.1 ∈ evenSubalgebra 12 ∧ p1B.2 ∈ evenSubalgebra 12 := cmulB_gVec_mem_even 1 4
  have hp2e : p2B.1 ∈ evenSubalgebra 12 ∧ p2B.2 ∈ evenSubalgebra 12 := cmulB_gVec_mem_even 2 5
  have hi0e : ip0B.1 ∈ evenSubalgebra 12 ∧ ip0B.2 ∈ evenSubalgebra 12 := ⟨neg_mem hp0e.2, hp0e.1⟩
  have hpH := p012_are_hodge11
  have hcmul_comm_even : ∀ {x y : CohB × CohB},
      (x.1 ∈ evenSubalgebra 12 ∧ x.2 ∈ evenSubalgebra 12) →
      cmulB x y = cmulB y x := fun {x y} hx ↦ by
    ext <;> dsimp only [cmulB]
    · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2]
    · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2, add_comm]
  let sqMat : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 2 => cmulB ip0B p1B
      | 1, 0 => cmulB p1B p2B
      | 2, 1 => cmulB p2B ip0B
      | _, _ => 0
  have hsq : cmulMat3 cyclicWeilC3 cyclicWeilC3 = sqMat := by
    ext i j
    · fin_cases i <;> fin_cases j <;>
      · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
        dsimp [cyclicWeilC3, sqMat]
        simp [cmulB_zero_left, cmulB_zero_right]
    · fin_cases i <;> fin_cases j <;>
      · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
        dsimp [cyclicWeilC3, sqMat]
        simp [cmulB_zero_left, cmulB_zero_right]
  have hcube_diag : ∀ m : Fin 3,
      (cmulMat3 (cmulMat3 cyclicWeilC3 cyclicWeilC3) cyclicWeilC3 m m).1 = weilFormB.2 := by
    intro m
    rw [hsq]
    fin_cases m
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [cyclicWeilC3, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, zero_add]
      exact congrArg Prod.fst ip012_eq_weilFormB_rot
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [cyclicWeilC3, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, add_zero]
      have h12e : (cmulB p1B p2B).1 ∈ evenSubalgebra 12 ∧ (cmulB p1B p2B).2 ∈ evenSubalgebra 12 :=
        ⟨sub_mem (mul_mem hp1e.1 hp2e.1) (mul_mem hp1e.2 hp2e.2),
         add_mem (mul_mem hp1e.1 hp2e.2) (mul_mem hp1e.2 hp2e.1)⟩
      rw [hcmul_comm_even h12e, ← cmulB_assoc_loc, ip012_eq_weilFormB_rot]
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [cyclicWeilC3, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, zero_add, add_zero]
      rw [cmulB_assoc_loc, hcmul_comm_even hp2e, ip012_eq_weilFormB_rot]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · dsimp [cyclicWeilSl6, realify3x3, cyclicWeilC3]
      first
      | exact zero_mem _
      | exact neg_mem (zero_mem _)
      | exact hi0e.1
      | exact hi0e.2
      | exact neg_mem hi0e.2
      | exact hp1e.1
      | exact hp1e.2
      | exact neg_mem hp1e.2
      | exact hp2e.1
      | exact hp2e.2
      | exact neg_mem hp2e.2
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicWeilSl6, realify3x3, cyclicWeilC3, ip0B, hpH.1.1, hpH.1.2, hpH.2.1.1,
        hpH.2.1.2, hpH.2.2.1, hpH.2.2.2, map_neg]
  · rw [cyclicWeilSl6, realify3x3_trace, Fin.sum_univ_three]
    simp [cyclicWeilC3]
  · rw [pow_two, cyclicWeilSl6, realify3x3_mul, hsq, realify3x3_trace, Fin.sum_univ_three]
    simp [sqMat]
  · rw [pow_succ, pow_two, cyclicWeilSl6, realify3x3_mul, realify3x3_mul, realify3x3_trace,
      Fin.sum_univ_three, hcube_diag 0, hcube_diag 1, hcube_diag 2]
    module

/-- **TRANSFER EDİLMİŞ MARKMAN `T(ch₃(E_eo))` SINIFININ `sl₆(H^{1,1})` İLE BİREBİR GERÇEKLEŞMESİ
(`cyclicWeilSl6_realizes_transferred_secantCh3`)**:
Her `δ ≠ 0` ve `a² + b² + c² + e² = δ` için ilk bloğu `-(1/(16δ))` ile ölçeklenmiş döngüsel
`sl₆(H^{1,1})` matrisi `c₁ = 0`, `c₂ = 0` ve `(1/6) tr(Δ³) = T(ch₃(E_eo))` sağlar! -/
theorem cyclicWeilSl6_realizes_transferred_secantCh3
    (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    let γ : ℚ := -(1 / (16 * δ))
    let ΔC : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => γ • ip0B
        | 1, 2 => p1B
        | 2, 0 => p2B
        | _, _ => 0
    let Δ : Matrix (Fin 6) (Fin 6) CohB := realify3x3 ΔC
    (∀ i j : Fin 6, extDeriv hodgeOpB (Δ i j) = 0) ∧
    Δ.trace = 0 ∧
    (Δ ^ 2).trace = 0 ∧
    (1 / 6 : ℚ) • (Δ ^ 3).trace =
      sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) := by
  intro γ ΔC Δ
  have hpH := p012_are_hodge11
  have hp1e : p1B.1 ∈ evenSubalgebra 12 ∧ p1B.2 ∈ evenSubalgebra 12 := cmulB_gVec_mem_even 1 4
  have hp2e : p2B.1 ∈ evenSubalgebra 12 ∧ p2B.2 ∈ evenSubalgebra 12 := cmulB_gVec_mem_even 2 5
  have hcmul_smul_l : ∀ (s : ℚ) (x y : CohB × CohB), cmulB (s • x) y = s • cmulB x y := by
    intro s x y; ext <;> dsimp only [cmulB, Prod.smul_fst, Prod.smul_snd] <;>
      simp only [smul_mul_assoc, smul_sub, smul_add]
  have hcmul_smul_r : ∀ (s : ℚ) (x y : CohB × CohB), cmulB x (s • y) = s • cmulB x y := by
    intro s x y; ext <;> dsimp only [cmulB, Prod.smul_fst, Prod.smul_snd] <;>
      simp only [mul_smul_comm, smul_sub, smul_add]
  have hcmul_comm_even : ∀ {x y : CohB × CohB},
      (x.1 ∈ evenSubalgebra 12 ∧ x.2 ∈ evenSubalgebra 12) →
      cmulB x y = cmulB y x := fun {x y} hx ↦ by
    ext <;> dsimp only [cmulB]
    · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2]
    · rw [evenSubalgebra_central 12 hx.1, evenSubalgebra_central 12 hx.2, add_comm]
  let sqMat : Matrix (Fin 3) (Fin 3) (CohB × CohB) :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 2 => γ • cmulB ip0B p1B
      | 1, 0 => cmulB p1B p2B
      | 2, 1 => γ • cmulB p2B ip0B
      | _, _ => 0
  have hsq : cmulMat3 ΔC ΔC = sqMat := by
    ext i j
    · fin_cases i <;> fin_cases j <;>
      · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
        dsimp [ΔC, sqMat]
        simp [cmulB_zero_left, cmulB_zero_right, hcmul_smul_l, hcmul_smul_r]
    · fin_cases i <;> fin_cases j <;>
      · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
        dsimp [ΔC, sqMat]
        simp [cmulB_zero_left, cmulB_zero_right, hcmul_smul_l, hcmul_smul_r]
  have hcube_diag : ∀ m : Fin 3,
      (cmulMat3 (cmulMat3 ΔC ΔC) ΔC m m).1 = γ • weilFormB.2 := by
    intro m
    rw [hsq]
    fin_cases m
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [ΔC, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, zero_add, hcmul_smul_l]
      rw [ip012_eq_weilFormB_rot]; rfl
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [ΔC, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, add_zero, hcmul_smul_r]
      have h12e : (cmulB p1B p2B).1 ∈ evenSubalgebra 12 ∧ (cmulB p1B p2B).2 ∈ evenSubalgebra 12 :=
        ⟨sub_mem (mul_mem hp1e.1 hp2e.1) (mul_mem hp1e.2 hp2e.2),
         add_mem (mul_mem hp1e.1 hp2e.2) (mul_mem hp1e.2 hp2e.1)⟩
      rw [hcmul_comm_even h12e, ← cmulB_assoc_loc, ip012_eq_weilFormB_rot]; rfl
    · dsimp only [cmulMat3]; rw [Fin.sum_univ_three]
      dsimp [ΔC, sqMat]
      simp only [cmulB_zero_right, Prod.fst_zero, zero_add, add_zero, hcmul_smul_l]
      rw [cmulB_assoc_loc, hcmul_comm_even hp2e, ip012_eq_weilFormB_rot]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Δ, realify3x3, ΔC, ip0B, hpH.1.1, hpH.1.2, hpH.2.1.1, hpH.2.1.2, hpH.2.2.1,
        hpH.2.2.2, map_neg, map_smul]
  · rw [show Δ = realify3x3 ΔC from rfl, realify3x3_trace, Fin.sum_univ_three]
    simp [ΔC]
  · rw [pow_two, show Δ = realify3x3 ΔC from rfl, realify3x3_mul, hsq, realify3x3_trace,
      Fin.sum_univ_three]
    simp [sqMat]
  · rw [pow_succ, pow_two, show Δ = realify3x3 ΔC from rfl, realify3x3_mul, realify3x3_mul,
      realify3x3_trace, Fin.sum_univ_three, hcube_diag 0, hcube_diag 1, hcube_diag 2,
      transfer_secantCh3EO_eq δ hδ a b c e hsum]
    module

/-- Saf gerçel minimal rank `r = 3` (`sl₃`) döngüsel `(1,1)`-eğrilik matrisi. -/
def cyclicSl3Real : Matrix (Fin 3) (Fin 3) CohB :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => p0B.1
    | 1, 2 => p1B.1
    | 2, 0 => p2B.2
    | _, _ => 0

-- --- Genel dış cebir koordinat çıkarıcıları (sıfır `decide` tıkanması!) ---

private lemma extRep_single_loc (n : ℕ) (k : Fin n) :
    extRep n (ExteriorAlgebra.ι ℚ (Pi.single k (1 : ℚ) : Fin n → ℚ)) = extMulOp n k := by
  dsimp only [extRep]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma extMulOp_apply_loc (n : ℕ) (k : Fin n) (F : Finset (Fin n) → ℚ) (s : Finset (Fin n)) :
    extMulOp n k F s =
      if k ∈ s then ((-1 : ℚ) ^ (s.filter (· < k)).card) * F (s.erase k) else 0 := rfl

private lemma extCoord_e2_zero_of_not_mem (n : ℕ) (a b : Fin n) (s : Finset (Fin n))
    (h : a ∉ s ∨ b ∉ s) :
    extCoord n (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))) s = 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, extRep_single_loc, extRep_single_loc]
  change extMulOp n a (extMulOp n b (fun t ↦ if t = ∅ then 1 else 0)) s = 0
  simp only [extMulOp_apply_loc]
  rcases h with ha | hb
  · simp [ha]
  · by_cases ha : a ∈ s <;> simp [ha, Finset.mem_erase, hb]

private lemma extCoord_e2_sorted (n : ℕ) {a b : Fin n} (hab : a < b) :
    extCoord n (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ))) ({a, b} : Finset (Fin n)) = 1 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, extRep_single_loc, extRep_single_loc]
  change extMulOp n a (extMulOp n b (fun t ↦ if t = ∅ then 1 else 0)) {a, b} = 1
  simp only [extMulOp_apply_loc]
  have ha : a ∈ ({a, b} : Finset (Fin n)) := by simp
  have h1 : ({a, b} : Finset (Fin n)).filter (· < a) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | rfl)
    · exact le_rfl
    · exact le_of_lt hab
  have he1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
    ext x
    by_cases hx : x = a
    · simp [hx, ne_of_lt hab]
    · simp [Finset.mem_erase, hx]
  have hb : b ∈ ({b} : Finset (Fin n)) := by simp
  have h2 : ({b} : Finset (Fin n)).filter (· < b) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl; exact lt_irrefl _
  have he2 : ({b} : Finset (Fin n)).erase b = ∅ := by simp
  simp [ha, h1, he1, hb, h2, he2]

private lemma extCoord_e4_zero_of_not_mem (n : ℕ) (a b c d : Fin n) (s : Finset (Fin n))
    (h : a ∉ s ∨ b ∉ s ∨ c ∉ s ∨ d ∉ s) :
    extCoord n (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single c (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single d (1 : ℚ))) s = 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, map_mul, map_mul, extRep_single_loc, extRep_single_loc,
    extRep_single_loc, extRep_single_loc]
  change extMulOp n a (extMulOp n b (extMulOp n c (extMulOp n d
    (fun t ↦ if t = ∅ then 1 else 0)))) s = 0
  simp only [extMulOp_apply_loc]
  rcases h with ha | hb | hc | hd
  · simp [ha]
  · by_cases ha : a ∈ s <;> simp [ha, Finset.mem_erase, hb]
  · by_cases ha : a ∈ s
    · by_cases hb : b ∈ s.erase a <;> simp [ha, hb, Finset.mem_erase, hc]
    · simp [ha]
  · by_cases ha : a ∈ s
    · by_cases hb : b ∈ s.erase a
      · by_cases hc : c ∈ (s.erase a).erase b <;> simp [ha, hb, hc, Finset.mem_erase, hd]
      · simp [ha, hb]
    · simp [ha]

private lemma extCoord_e4_sorted_loc (n : ℕ) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    extCoord n (ExteriorAlgebra.ι ℚ (Pi.single a (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single b (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single c (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Pi.single d (1 : ℚ))) ({a, b, c, d} : Finset (Fin n)) = 1 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, map_mul, map_mul, extRep_single_loc, extRep_single_loc,
    extRep_single_loc, extRep_single_loc]
  change extMulOp n a (extMulOp n b (extMulOp n c (extMulOp n d
    (fun t ↦ if t = ∅ then 1 else 0)))) {a, b, c, d} = 1
  simp only [extMulOp_apply_loc]
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have h1 : ({a, b, c, d} : Finset (Fin n)).filter (· < a) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | rfl | rfl | rfl) <;> [exact le_rfl; exact le_of_lt hab; exact le_of_lt hac;
      exact le_of_lt had]
  have he1 : ({a, b, c, d} : Finset (Fin n)).erase a = {b, c, d} := by
    ext x
    by_cases hx : x = a
    · simp [hx, ne_of_lt hab, ne_of_lt hac, ne_of_lt had]
    · simp [Finset.mem_erase, hx]
  have h2 : ({b, c, d} : Finset (Fin n)).filter (· < b) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | rfl | rfl) <;> [exact le_rfl; exact le_of_lt hbc; exact le_of_lt hbd]
  have he2 : ({b, c, d} : Finset (Fin n)).erase b = {c, d} := by
    ext x
    by_cases hx : x = b
    · simp [hx, ne_of_lt hbc, ne_of_lt hbd]
    · simp [Finset.mem_erase, hx]
  have h3 : ({c, d} : Finset (Fin n)).filter (· < c) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | rfl) <;> [exact le_rfl; exact le_of_lt hcd]
  have he3 : ({c, d} : Finset (Fin n)).erase c = {d} := by
    ext x
    by_cases hx : x = c
    · simp [hx, ne_of_lt hcd]
    · simp [Finset.mem_erase, hx]
  have h4 : ({d} : Finset (Fin n)).filter (· < d) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl; exact lt_irrefl _
  have he4 : ({d} : Finset (Fin n)).erase d = ∅ := by simp
  simp [h1, he1, h2, he2, h3, he3, h4, he4]

private lemma p012_real_cube_ne_zero : p0B.1 * p1B.1 * p2B.2 ≠ 0 := by
  have hp0 : p0B.1 = pullA (eA 0 * eA 4 + eA 1 * eA 5) := by
    dsimp only [p0B, cmulB, gVec]
    simp [map_add, map_mul, pullA_eA, mul_neg, sub_neg_eq_add]
  have hp1 : p1B.1 = pullA (eA 2 * eA 6 + eA 3 * eA 7) := by
    dsimp only [p1B, cmulB, gVec]
    simp [map_add, map_mul, pullA_eA, mul_neg, sub_neg_eq_add]
  have hp2 : p2B.2 = pullE imG25E := by
    dsimp only [p2B, cmulB, gVec, imG25E]
    simp only [map_sub, map_mul, pullE_eE, mul_neg]
    change -(eB 8 * eB 11) + eB 9 * eB 10 = eB 9 * eB 10 - eB 8 * eB 11
    abel
  have hint_im : intE2 (imG25E * imG25E) = -2 := by
    have hsw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
    have hsq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
    have h12 : eE 1 * eE 2 * (eE 1 * eE 2) = 0 := by
      calc eE 1 * eE 2 * (eE 1 * eE 2) = eE 1 * (eE 2 * eE 1) * eE 2 := by simp [mul_assoc]
        _ = -((eE 1 * eE 1) * (eE 2 * eE 2)) := by rw [hsw 2 1]; noncomm_ring
        _ = 0 := by rw [hsq 1, zero_mul, neg_zero]
    have h03 : eE 0 * eE 3 * (eE 0 * eE 3) = 0 := by
      calc eE 0 * eE 3 * (eE 0 * eE 3) = eE 0 * (eE 3 * eE 0) * eE 3 := by simp [mul_assoc]
        _ = -((eE 0 * eE 0) * (eE 3 * eE 3)) := by rw [hsw 3 0]; noncomm_ring
        _ = 0 := by rw [hsq 0, zero_mul, neg_zero]
    have hcross1 : eE 1 * eE 2 * (eE 0 * eE 3) = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 1 * eE 2 * (eE 0 * eE 3) = eE 1 * (eE 2 * eE 0) * eE 3 := by simp [mul_assoc]
        _ = -(eE 1 * eE 0 * eE 2 * eE 3) := by rw [hsw 2 0]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [hsw 1 0]; noncomm_ring
    have hcross2 : eE 0 * eE 3 * (eE 1 * eE 2) = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 0 * eE 3 * (eE 1 * eE 2) = eE 0 * (eE 3 * eE 1) * eE 2 := by simp [mul_assoc]
        _ = -(eE 0 * eE 1 * (eE 3 * eE 2)) := by rw [hsw 3 1]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [hsw 3 2]; noncomm_ring
    have hmul : imG25E * imG25E = (-2 : ℚ) • (eE 0 * eE 1 * eE 2 * eE 3) := by
      dsimp only [imG25E]
      rw [sub_mul, mul_sub, mul_sub, h12, h03, hcross1, hcross2]
      module
    rw [hmul, map_smul]
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    change (-2 : ℚ) * extCoord 4 (eE 0 * eE 1 * eE 2 * eE 3) Finset.univ = -2
    rw [huniv, show extCoord 4 (eE 0 * eE 1 * eE 2 * eE 3) {0, 1, 2, 3} = 1 from
      extCoord_e4_sorted_loc 4 (by decide) (by decide) (by decide)]
    ring
  intro h0
  have hc := congrArg (fun x ↦ contractE2 x imG25E) h0
  rw [hp0, hp1, hp2, ← map_mul, contractE2_pullA_mul_pullE, hint_im] at hc
  have hzero : contractE2 (0 : CohB) imG25E = 0 := by
    dsimp only [contractE2]; rw [zero_mul, map_zero]
  rw [hzero] at hc
  have hA0 : (eA 0 * eA 4 + eA 1 * eA 5) * (eA 2 * eA 6 + eA 3 * eA 7) = 0 :=
    (smul_eq_zero.mp hc).resolve_left (by norm_num)
  have hcoord := congrArg (fun x ↦ extCoord 8 x ({0, 2, 4, 6} : Finset (Fin 8))) hA0
  have h0426 : eA 0 * eA 4 * eA 2 * eA 6 = -(eA 0 * eA 2 * eA 4 * eA 6) := by
    calc eA 0 * eA 4 * eA 2 * eA 6 = eA 0 * (eA 4 * eA 2) * eA 6 := by simp [mul_assoc]
      _ = -(eA 0 * eA 2 * eA 4 * eA 6) := by
          rw [show eA 4 * eA 2 = -(eA 2 * eA 4) from ι_anticomm _ _]; noncomm_ring
  simp only [add_mul, mul_add, ← mul_assoc, map_add, map_zero, Pi.add_apply,
    Pi.zero_apply] at hcoord
  rw [h0426, map_neg, Pi.neg_apply,
    show extCoord 8 (eA 0 * eA 2 * eA 4 * eA 6) {0, 2, 4, 6} = 1 from
      extCoord_e4_sorted_loc 8 (by decide) (by decide) (by decide),
    show extCoord 8 (eA 0 * eA 4 * eA 3 * eA 7) {0, 2, 4, 6} = 0 from
      extCoord_e4_zero_of_not_mem 8 0 4 3 7 {0, 2, 4, 6} (by decide),
    show extCoord 8 (eA 1 * eA 5 * eA 2 * eA 6) {0, 2, 4, 6} = 0 from
      extCoord_e4_zero_of_not_mem 8 1 5 2 6 {0, 2, 4, 6} (by decide),
    show extCoord 8 (eA 1 * eA 5 * eA 3 * eA 7) {0, 2, 4, 6} = 0 from
      extCoord_e4_zero_of_not_mem 8 1 5 3 7 {0, 2, 4, 6} (by decide)] at hcoord
  norm_num at hcoord

/-- **KESKİN RANK EŞİĞİ (`r = 3`, `cyclicSl3Real_nonzero_cube`)**:
Rank `2`'de (`sl₂`) tüm izsiz çift-form eğriliklerinin küp izi özdeş sıfırken
(`sl2_commRing_cube_trace_eq_zero`), rank `3`'te (`sl₃(H^{1,1})`) `tr(Δ) = 0`, `tr(Δ²) = 0` ve
`tr(Δ³) = 3 · p₀.1 · p₁.1 · p₂.2 ≠ 0`! -/
theorem cyclicSl3Real_nonzero_cube :
    (∀ i j : Fin 3, extDeriv hodgeOpB (cyclicSl3Real i j) = 0) ∧
    cyclicSl3Real.trace = 0 ∧
    (cyclicSl3Real ^ 2).trace = 0 ∧
    (cyclicSl3Real ^ 3).trace = (3 : ℚ) • (p0B.1 * p1B.1 * p2B.2) ∧
    (cyclicSl3Real ^ 3).trace ≠ 0 := by
  have hpH := p012_are_hodge11
  have hp0e : p0B.1 ∈ evenSubalgebra 12 := (cmulB_gVec_mem_even 0 3).1
  have hp2e : p2B.2 ∈ evenSubalgebra 12 := (cmulB_gVec_mem_even 2 5).2
  have htr3 : (cyclicSl3Real ^ 3).trace = (3 : ℚ) • (p0B.1 * p1B.1 * p2B.2) := by
    rw [pow_succ, pow_two, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [cyclicSl3Real]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    have hc1 : p1B.1 * p2B.2 * p0B.1 = p0B.1 * p1B.1 * p2B.2 := by
      rw [← evenSubalgebra_central 12 hp0e (p1B.1 * p2B.2), mul_assoc]
    have hc2 : p2B.2 * p0B.1 * p1B.1 = p0B.1 * p1B.1 * p2B.2 := by
      rw [mul_assoc, evenSubalgebra_central 12 hp2e (p0B.1 * p1B.1)]
    rw [hc1, hc2]
    module
  refine ⟨?_, ?_, ?_, htr3, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [cyclicSl3Real, hpH.1.1, hpH.2.1.1, hpH.2.2.2]
  · rw [Matrix.trace, Fin.sum_univ_three]
    dsimp [cyclicSl3Real]; simp
  · rw [pow_two, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [cyclicSl3Real]; simp
  · rw [htr3]
    intro h0
    exact p012_real_cube_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))

end ExactSl6AndSl3CubicWeilEscape

-- === BÖLÜM 3: Atiyah–Buchweitz–Flenner Yarı-Düzenlilik Denetimi (Köşegen Körlük vs sl₃) ===

section AtiyahBuchweitzFlennerSemiregularity

/-- Derece-`q` Atiyah–Buchweitz–Flenner yarı-düzenlilik operatörü:
`σ_q(Δ)(η) := (1 / (q + 1)!) · tr(η · Δ^{q+1})`. -/
def atiyahSemireg {R : Type*} [Ring R] [Module ℚ R] [IsScalarTower ℚ R R]
    {r : ℕ} (Δ : Matrix (Fin r) (Fin r) R) (q : ℕ) :
    Matrix (Fin r) (Fin r) R →ₗ[ℚ] R where
  toFun η := ((Nat.factorial (q + 1) : ℚ)⁻¹) • (η * Δ ^ (q + 1)).trace
  map_add' η₁ η₂ := by rw [add_mul, Matrix.trace_add, smul_add]
  map_smul' c η := by
    rw [smul_mul_assoc, Matrix.trace_smul, RingHom.id_apply, smul_comm]

/-- Projektif düz (`Δ = 0`) eğrilikte yarı-düzenlilik haritası her derecede özdeş sıfırdır. -/
theorem projectivelyFlat_atiyahSemireg_eq_zero {R : Type*} [Ring R] [Module ℚ R]
    [IsScalarTower ℚ R R] {r : ℕ} (q : ℕ) (η : Matrix (Fin r) (Fin r) R) :
    atiyahSemireg (0 : Matrix (Fin r) (Fin r) R) q η = 0 := by
  dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [zero_pow (Nat.succ_ne_zero q), mul_zero, Matrix.trace_zero, smul_zero]

/-- **KÖŞEGEN / AYRIŞIK DEMET YARI-DÜZENLİLİK KÖRLÜĞÜ (`diagonal_atiyahSemireg_kills_offDiag`)**:
Köşegen (ayrışık / abelyen) her eğrilik `Δ = diag(d)` için, tüm köşegen-dışı engeller
(`∀ i, η i i = 0`) **tüm dereceler `q : ℕ` boyunca** yarı-düzenlilik çekirdeğinde kalır:
`σ_q(diag d)(η) = 0`! -/
theorem diagonal_atiyahSemireg_kills_offDiag {R : Type*} [Ring R] [Module ℚ R]
    [IsScalarTower ℚ R R] {r : ℕ} (d : Fin r → R)
    (η : Matrix (Fin r) (Fin r) R) (hOff : ∀ i : Fin r, η i i = 0) (q : ℕ) :
    atiyahSemireg (Matrix.diagonal d) q η = 0 := by
  dsimp only [atiyahSemireg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.diagonal_pow, Matrix.trace]
  have hsum : ∑ i : Fin r, (η * Matrix.diagonal (d ^ (q + 1))).diag i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, hOff i, zero_mul]
  rw [hsum, smul_zero]

/-- `sl₃(ℚ)` alt uzayı (`{η ∈ M₃(ℚ) | tr η = 0}`). -/
def sl3QSubspace : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {η | η.trace = 0}
  add_mem' {a b} ha hb := by change (a + b).trace = 0; rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := Matrix.trace_zero (Fin 3) ℚ
  smul_mem' c {a} ha := by change (c • a).trace = 0; rw [Matrix.trace_smul, ha, smul_zero]

/-- `sl₃(ℚ)` içindeki köşegen-dışı alt uzay (`∀ i, η i i = 0`). -/
def offDiagSl3Subspace : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {η | ∀ i : Fin 3, η i i = 0}
  add_mem' {a b} ha hb i := by change a i i + b i i = 0; rw [ha i, hb i, add_zero]
  zero_mem' _ := rfl
  smul_mem' c {a} ha i := by change c * a i i = 0; rw [ha i, mul_zero]

/-- Köşegen-dışı `sl₃(ℚ)` alt uzayı tam **6-boyutludur** (`15 × 6 = 90` engel yönü!) ve
`sl₃(ℚ)` içindedir. -/
theorem offDiagSl3Subspace_finrank_eq_six :
    offDiagSl3Subspace ≤ sl3QSubspace ∧
    Module.finrank ℚ offDiagSl3Subspace = 6 := by
  have hle : offDiagSl3Subspace ≤ sl3QSubspace := fun η hη ↦ by
    change η.trace = 0
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ hη i
  refine ⟨hle, ?_⟩
  let e : offDiagSl3Subspace ≃ₗ[ℚ] (Fin 6 → ℚ) :=
    { toFun := fun η ↦ ![η.val 0 1, η.val 0 2, η.val 1 0, η.val 1 2, η.val 2 0, η.val 2 1]
      map_add' := fun a b ↦ by funext k; fin_cases k <;> rfl
      map_smul' := fun c a ↦ by funext k; fin_cases k <;> rfl
      invFun := fun v ↦
        ⟨![![0, v 0, v 1], ![v 2, 0, v 3], ![v 4, v 5, 0]], fun i ↦ by fin_cases i <;> rfl⟩
      left_inv := fun ⟨η, hη⟩ ↦ by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [hη 0, hη 1, hη 2]
      right_inv := fun v ↦ by funext k; fin_cases k <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- `sl₃(ℚ)` alt uzayı tam **8-boyutludur**. -/
theorem sl3QSubspace_finrank_eq_eight : Module.finrank ℚ sl3QSubspace = 8 := by
  let e : sl3QSubspace ≃ₗ[ℚ] (Fin 8 → ℚ) :=
    { toFun := fun η ↦
        ![η.val 0 0, η.val 1 1, η.val 0 1, η.val 0 2, η.val 1 0, η.val 1 2, η.val 2 0, η.val 2 1]
      map_add' := fun a b ↦ by funext k; fin_cases k <;> rfl
      map_smul' := fun c a ↦ by funext k; fin_cases k <;> rfl
      invFun := fun v ↦
        ⟨![![v 0, v 2, v 3], ![v 4, v 1, v 5], ![v 6, v 7, -(v 0 + v 1)]], by
          change (Matrix.trace ![![v 0, v 2, v 3], ![v 4, v 1, v 5], ![v 6, v 7, -(v 0 + v 1)]]) = 0
          dsimp only [Matrix.trace, Matrix.diag_apply]
          rw [Fin.sum_univ_three]
          change v 0 + v 1 + -(v 0 + v 1) = 0
          ring⟩
      left_inv := fun ⟨η, hη⟩ ↦ by
        apply Subtype.ext; ext i j
        have h22 : η 2 2 = -(η 0 0 + η 1 1) := by
          have h : η.trace = 0 := hη
          rw [Matrix.trace, Fin.sum_univ_three] at h
          simp only [Matrix.diag_apply] at h
          linarith
        fin_cases i <;> fin_cases j <;> simp [h22]
      right_inv := fun v ↦ by funext k; fin_cases k <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- Skaler `sl₃(ℚ)` engelini `M₃(CohB)` içine gömen doğrusal harita. -/
def embedSl3CohB : sl3QSubspace →ₗ[ℚ] Matrix (Fin 3) (Fin 3) CohB where
  toFun η i j := algebraMap ℚ CohB (η.val i j)
  map_add' a b := by ext i j; exact map_add _ _ _
  map_smul' c a := by
    ext i j
    change algebraMap ℚ CohB (c * a.val i j) = c • algebraMap ℚ CohB (a.val i j)
    rw [map_mul, Algebra.smul_def]

/-- **NON-ABELYEN `sl₃(H^{1,1}(B_t, ℚ))` ATİYAH SINIFI TANIĞI (`mixedSl3Atiyah`)**:
Köşegen `diag(e₀e₁, e₂e₃, -(e₀e₁+e₂e₃))` ile döngüsel Weil bloğu `(p₀.1, p₁.1, p₂.2)` birleşimi. -/
def mixedSl3Atiyah : Matrix (Fin 3) (Fin 3) CohB :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eB 0 * eB 1
    | 0, 1 => p0B.1
    | 1, 1 => eB 2 * eB 3
    | 1, 2 => p1B.1
    | 2, 0 => p2B.2
    | 2, 2 => -(eB 0 * eB 1 + eB 2 * eB 3)
    | _, _ => 0

/-- Kodimension-2 (`σ_0`) yarı-düzenlilik haritası `sl₃(ℚ) →ₗ[ℚ] CohB`. -/
def mixedSl3Codim2Semireg : sl3QSubspace →ₗ[ℚ] CohB :=
  (atiyahSemireg mixedSl3Atiyah 0).comp embedSl3CohB

/-- Kodimension-3 Weil dereceli `(σ_0, σ_1)` yarı-düzenlilik haritası `sl₃(ℚ) →ₗ[ℚ] CohB × CohB`. -/
def mixedSl3Codim3Semireg : sl3QSubspace →ₗ[ℚ] CohB × CohB :=
  LinearMap.prod
    ((atiyahSemireg mixedSl3Atiyah 0).comp embedSl3CohB)
    ((atiyahSemireg mixedSl3Atiyah 1).comp embedSl3CohB)

/-- **`mixedSl3Atiyah` TAM `(1,1)`-HODGE, İZSİZ VE SAF KÜBİK WEİL'LİDİR
(`mixedSl3Atiyah_properties`)**:
`ω₀² = ω₁² = (ω₀+ω₁)³ = 0` sayesinde köşegen bloklar kübik Chern sınıfına **sıfır bulaşma** yapar:
`(mixedSl3Atiyah ^ 3).trace = 3 · p₀.1 · p₁.1 · p₂.2 ≠ 0`! -/
theorem mixedSl3Atiyah_properties :
    (∀ i j : Fin 3, extDeriv hodgeOpB (mixedSl3Atiyah i j) = 0) ∧
    mixedSl3Atiyah.trace = 0 ∧
    (mixedSl3Atiyah ^ 3).trace = (3 : ℚ) • (p0B.1 * p1B.1 * p2B.2) ∧
    (mixedSl3Atiyah ^ 3).trace ≠ 0 := by
  have hpH := p012_are_hodge11
  have hp0e : p0B.1 ∈ evenSubalgebra 12 := (cmulB_gVec_mem_even 0 3).1
  have hp2e : p2B.2 ∈ evenSubalgebra 12 := (cmulB_gVec_mem_even 2 5).2
  have hω0H : extDeriv hodgeOpB (eB 0 * eB 1) = 0 := by
    have h0 := hodgeOpB_on_gVec 0
    have ha : extDeriv hodgeOpB (eB 0) = -(eB 1) := by simpa [gVec, sixfoldGSign] using h0.1
    have hb : extDeriv hodgeOpB (eB 1) = eB 0 := by simpa [gVec, sixfoldGSign] using h0.2
    rw [extDeriv_mul, ha, hb, neg_mul]
    have hsq0 : eB 0 * eB 0 = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsq1 : eB 1 * eB 1 = 0 := ExteriorAlgebra.ι_sq_zero _
    rw [hsq0, hsq1, neg_zero, add_zero]
  have hω1H : extDeriv hodgeOpB (eB 2 * eB 3) = 0 := by
    have h1 := hodgeOpB_on_gVec 1
    have ha : extDeriv hodgeOpB (eB 2) = -(eB 3) := by simpa [gVec, sixfoldGSign] using h1.1
    have hb : extDeriv hodgeOpB (eB 3) = eB 2 := by simpa [gVec, sixfoldGSign] using h1.2
    rw [extDeriv_mul, ha, hb, neg_mul]
    have hsq2 : eB 2 * eB 2 = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsq3 : eB 3 * eB 3 = 0 := ExteriorAlgebra.ι_sq_zero _
    rw [hsq2, hsq3, neg_zero, add_zero]
  have hω0_sq : (eB 0 * eB 1) * (eB 0 * eB 1) = 0 := by
    calc eB 0 * eB 1 * (eB 0 * eB 1) = eB 0 * (eB 1 * eB 0) * eB 1 := by simp [mul_assoc]
      _ = -((eB 0 * eB 0) * (eB 1 * eB 1)) := by
          rw [show eB 1 * eB 0 = -(eB 0 * eB 1) from ι_anticomm _ _]; noncomm_ring
      _ = 0 := by rw [show eB 0 * eB 0 = 0 from ExteriorAlgebra.ι_sq_zero _, zero_mul, neg_zero]
  have hω1_sq : (eB 2 * eB 3) * (eB 2 * eB 3) = 0 := by
    calc eB 2 * eB 3 * (eB 2 * eB 3) = eB 2 * (eB 3 * eB 2) * eB 3 := by simp [mul_assoc]
      _ = -((eB 2 * eB 2) * (eB 3 * eB 3)) := by
          rw [show eB 3 * eB 2 = -(eB 2 * eB 3) from ι_anticomm _ _]; noncomm_ring
      _ = 0 := by rw [show eB 2 * eB 2 = 0 from ExteriorAlgebra.ι_sq_zero _, zero_mul, neg_zero]
  have hω_comm : (eB 2 * eB 3) * (eB 0 * eB 1) = (eB 0 * eB 1) * (eB 2 * eB 3) :=
    evenSubalgebra_central 12 (eB_mul_mem_even 2 3) (eB 0 * eB 1)
  have hsum_cube : (-(eB 0 * eB 1 + eB 2 * eB 3)) * (-(eB 0 * eB 1 + eB 2 * eB 3)) *
      (-(eB 0 * eB 1 + eB 2 * eB 3)) = 0 := by
    set w0 := eB 0 * eB 1
    set w1 := eB 2 * eB 3
    have hsq : (w0 + w1) * (w0 + w1) = (2 : ℚ) • (w0 * w1) := by
      rw [add_mul, mul_add, mul_add, hω0_sq, hω1_sq, hω_comm, zero_add, add_zero, two_smul]
    calc -(w0 + w1) * -(w0 + w1) * -(w0 + w1)
        = -(((w0 + w1) * (w0 + w1)) * (w0 + w1)) := by noncomm_ring
      _ = -(((2 : ℚ) • (w0 * w1)) * (w0 + w1)) := by rw [hsq]
      _ = -((2 : ℚ) • (w0 * w1 * w0 + w0 * w1 * w1)) := by rw [smul_mul_assoc, mul_add]
      _ = 0 := by
          have t1 : w0 * w1 * w0 = 0 := by
            rw [mul_assoc, hω_comm, ← mul_assoc, hω0_sq, zero_mul]
          have t2 : w0 * w1 * w1 = 0 := by
            rw [mul_assoc, hω1_sq, mul_zero]
          rw [t1, t2, add_zero, smul_zero, neg_zero]
  have htr3 : (mixedSl3Atiyah ^ 3).trace = (3 : ℚ) • (p0B.1 * p1B.1 * p2B.2) := by
    rw [pow_succ, pow_two, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp [mixedSl3Atiyah]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    have h0 : (eB 0 * eB 1) * (eB 0 * eB 1) * (eB 0 * eB 1) = 0 := by rw [hω0_sq, zero_mul]
    have h1 : (eB 2 * eB 3) * (eB 2 * eB 3) * (eB 2 * eB 3) = 0 := by rw [hω1_sq, zero_mul]
    have hc1 : p1B.1 * p2B.2 * p0B.1 = p0B.1 * p1B.1 * p2B.2 := by
      rw [← evenSubalgebra_central 12 hp0e (p1B.1 * p2B.2), mul_assoc]
    have hc2 : p2B.2 * p0B.1 * p1B.1 = p0B.1 * p1B.1 * p2B.2 := by
      rw [mul_assoc, evenSubalgebra_central 12 hp2e (p0B.1 * p1B.1)]
    rw [h0, h1, hsum_cube, hc1, hc2]
    module
  refine ⟨?_, ?_, htr3, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mixedSl3Atiyah, hω0H, hω1H, hpH.1.1, hpH.2.1.1, hpH.2.2.2, map_neg, map_add]
  · rw [Matrix.trace, Fin.sum_univ_three]
    change (eB 0 * eB 1) + (eB 2 * eB 3) + -(eB 0 * eB 1 + eB 2 * eB 3) = 0
    exact add_neg_cancel _
  · rw [htr3]
    intro h0
    exact p012_real_cube_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))

private lemma mixedSl3Codim2_apply (η : sl3QSubspace) :
    mixedSl3Codim2Semireg η =
      (η.val 0 0 - η.val 2 2) • (eB 0 * eB 1) +
      (η.val 1 1 - η.val 2 2) • (eB 2 * eB 3) +
      η.val 1 0 • p0B.1 + η.val 2 1 • p1B.1 + η.val 0 2 • p2B.2 := by
  have hem : ∀ i j : Fin 3, embedSl3CohB η i j = η.val i j • (1 : CohB) := fun i j ↦
    Algebra.algebraMap_eq_smul_one (R := ℚ) (A := CohB) (η.val i j)
  dsimp only [mixedSl3Codim2Semireg, LinearMap.comp_apply, atiyahSemireg, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [show Nat.factorial 1 = 1 from rfl, Nat.cast_one, inv_one, one_smul, pow_one,
    Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hem]
  dsimp [mixedSl3Atiyah]
  simp only [mul_zero, add_zero, zero_add, smul_mul_assoc, one_mul,
    sub_smul, smul_neg, smul_add]
  abel

private lemma mixedSl3Codim2_ker_iff (η : sl3QSubspace) :
    η ∈ LinearMap.ker mixedSl3Codim2Semireg ↔
      η.val 0 0 = 0 ∧ η.val 1 1 = 0 ∧ η.val 2 2 = 0 ∧
      η.val 1 0 = 0 ∧ η.val 2 1 = 0 ∧ η.val 0 2 = 0 := by
  rw [LinearMap.mem_ker, mixedSl3Codim2_apply]
  constructor
  · intro h0
    have hprobe : ∀ s : Finset (Fin 12),
        (η.val 0 0 - η.val 2 2) * extCoord 12 (eB 0 * eB 1) s +
        (η.val 1 1 - η.val 2 2) * extCoord 12 (eB 2 * eB 3) s +
        η.val 1 0 * extCoord 12 p0B.1 s +
        η.val 2 1 * extCoord 12 p1B.1 s +
        η.val 0 2 * extCoord 12 p2B.2 s = 0 := fun s ↦ by
      have h := congrArg (fun x ↦ extCoord 12 x s) h0
      simpa only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] using h
    have hp0_c : ∀ s, extCoord 12 p0B.1 s =
        extCoord 12 (eB 0 * eB 4) s + extCoord 12 (eB 1 * eB 5) s := fun s ↦ by
      dsimp only [p0B, cmulB, gVec]
      simp only [mul_neg, sub_neg_eq_add, map_add, Pi.add_apply]
    have hp1_c : ∀ s, extCoord 12 p1B.1 s =
        extCoord 12 (eB 2 * eB 6) s + extCoord 12 (eB 3 * eB 7) s := fun s ↦ by
      dsimp only [p1B, cmulB, gVec]
      simp only [mul_neg, sub_neg_eq_add, map_add, Pi.add_apply]
    have hp2_c : ∀ s, extCoord 12 p2B.2 s =
        -(extCoord 12 (eB 8 * eB 11) s) + extCoord 12 (eB 9 * eB 10) s := fun s ↦ by
      dsimp only [p2B, cmulB, gVec]
      simp only [mul_neg, map_add, map_neg, Pi.add_apply, Pi.neg_apply]
    have hz : ∀ (a b : Fin 12) (s : Finset (Fin 12)), a ∉ s ∨ b ∉ s →
        extCoord 12 (eB a * eB b) s = 0 := extCoord_e2_zero_of_not_mem 12
    have h1 : ∀ {a b : Fin 12}, a < b → extCoord 12 (eB a * eB b) {a, b} = 1 :=
      extCoord_e2_sorted 12
    have he01 : η.val 0 0 - η.val 2 2 = 0 := by
      have h := hprobe ({0, 1} : Finset (Fin 12))
      rw [hp0_c, hp1_c, hp2_c, h1 (by decide : (0 : Fin 12) < 1),
        hz 2 3 _ (by decide), hz 0 4 _ (by decide), hz 1 5 _ (by decide),
        hz 2 6 _ (by decide), hz 3 7 _ (by decide), hz 8 11 _ (by decide),
        hz 9 10 _ (by decide)] at h
      linarith
    have he23 : η.val 1 1 - η.val 2 2 = 0 := by
      have h := hprobe ({2, 3} : Finset (Fin 12))
      rw [hp0_c, hp1_c, hp2_c, hz 0 1 _ (by decide), h1 (by decide : (2 : Fin 12) < 3),
        hz 0 4 _ (by decide), hz 1 5 _ (by decide), hz 2 6 _ (by decide),
        hz 3 7 _ (by decide), hz 8 11 _ (by decide), hz 9 10 _ (by decide)] at h
      linarith
    have he10 : η.val 1 0 = 0 := by
      have h := hprobe ({0, 4} : Finset (Fin 12))
      rw [hp0_c, hp1_c, hp2_c, hz 0 1 _ (by decide), hz 2 3 _ (by decide),
        h1 (by decide : (0 : Fin 12) < 4), hz 1 5 _ (by decide), hz 2 6 _ (by decide),
        hz 3 7 _ (by decide), hz 8 11 _ (by decide), hz 9 10 _ (by decide)] at h
      linarith
    have he21 : η.val 2 1 = 0 := by
      have h := hprobe ({2, 6} : Finset (Fin 12))
      rw [hp0_c, hp1_c, hp2_c, hz 0 1 _ (by decide), hz 2 3 _ (by decide),
        hz 0 4 _ (by decide), hz 1 5 _ (by decide), h1 (by decide : (2 : Fin 12) < 6),
        hz 3 7 _ (by decide), hz 8 11 _ (by decide), hz 9 10 _ (by decide)] at h
      linarith
    have he02 : η.val 0 2 = 0 := by
      have h := hprobe ({9, 10} : Finset (Fin 12))
      rw [hp0_c, hp1_c, hp2_c, hz 0 1 _ (by decide), hz 2 3 _ (by decide),
        hz 0 4 _ (by decide), hz 1 5 _ (by decide), hz 2 6 _ (by decide),
        hz 3 7 _ (by decide), hz 8 11 _ (by decide), h1 (by decide : (9 : Fin 12) < 10)] at h
      linarith
    have htr : η.val.trace = 0 := η.prop
    rw [Matrix.trace, Fin.sum_univ_three] at htr
    simp only [Matrix.diag_apply] at htr
    exact ⟨by linarith, by linarith, by linarith, he10, he21, he02⟩
  · rintro ⟨h00, h11, h22, h10, h21, h02⟩
    simp [h00, h11, h22, h10, h21, h02]

/-- **KODİMENSİON-2 YARI-DÜZENLİLİĞİNİN 3-BOYUTLU ÇEKİRDEĞİ
(`mixedSl3Atiyah_codim2_semireg_ker_finrank_eq_three`)**:
Yalnızca kodimension-2 yarı-düzenlilik haritası `σ_0(η) = tr(η · Δ)` kullanıldığında
`ker(σ_0) = span{E_{01}, E_{12}, E_{20}}` tam **3-boyutludur** (`σ_0` enjektif DEĞİLDİR)! -/
theorem mixedSl3Atiyah_codim2_semireg_ker_finrank_eq_three :
    Module.finrank ℚ (LinearMap.ker mixedSl3Codim2Semireg) = 3 ∧
    ¬ Function.Injective mixedSl3Codim2Semireg := by
  let e : LinearMap.ker mixedSl3Codim2Semireg ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun η ↦ ![η.val.val 0 1, η.val.val 1 2, η.val.val 2 0]
      map_add' := fun a b ↦ by funext k; fin_cases k <;> rfl
      map_smul' := fun c a ↦ by funext k; fin_cases k <;> rfl
      invFun := fun v ↦
        ⟨⟨![![0, v 0, 0], ![0, 0, v 1], ![v 2, 0, 0]], by
          change (Matrix.trace ![![0, v 0, 0], ![0, 0, v 1], ![v 2, 0, 0]]) = 0
          dsimp only [Matrix.trace, Matrix.diag_apply]
          rw [Fin.sum_univ_three]
          change (0 : ℚ) + 0 + 0 = 0
          ring⟩,
          (mixedSl3Codim2_ker_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨η, hη⟩ ↦ by
        rcases (mixedSl3Codim2_ker_iff η).mp hη with ⟨h00, h11, h22, h10, h21, h02⟩
        apply Subtype.ext; apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h21, h02]
      right_inv := fun v ↦ by funext k; fin_cases k <;> rfl }
  have hfin : Module.finrank ℚ (LinearMap.ker mixedSl3Codim2Semireg) = 3 := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  refine ⟨hfin, fun hinj ↦ ?_⟩
  have hbot : LinearMap.ker mixedSl3Codim2Semireg = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  rw [hbot, finrank_bot] at hfin
  omega

/-- **KODİMENSİON-3 WEİL DERECELİ YARI-DÜZENLİLİK %100 ENJEKTİFTİR
(`mixedSl3Atiyah_codim3_semireg_injective`)**:
Kodimension-2 haritasına (`σ_0`) Weil dereceli karesel Atiyah haritası `σ_1(η) = (1/2) tr(η Δ²)`
eklendiğinde, tüm 8-boyutlu `sl₃(ℚ)` engel uzayı üzerinde `ker(σ_0, σ_1) = ⊥` ve
`Function.Injective mixedSl3Codim3Semireg` elde edilir! -/
theorem mixedSl3Atiyah_codim3_semireg_injective :
    LinearMap.ker mixedSl3Codim3Semireg = ⊥ ∧
    Function.Injective mixedSl3Codim3Semireg := by
  have hinj : Function.Injective mixedSl3Codim3Semireg := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro η hη
    rw [LinearMap.mem_ker] at hη
    have h0 : η ∈ LinearMap.ker mixedSl3Codim2Semireg := congrArg Prod.fst hη
    have h1 : atiyahSemireg mixedSl3Atiyah 1 (embedSl3CohB η) = 0 := congrArg Prod.snd hη
    rcases (mixedSl3Codim2_ker_iff η).mp h0 with ⟨h00, h11, h22, h10, h21, h02⟩
    dsimp only [atiyahSemireg, embedSl3CohB, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have htr2 : (Matrix.of (fun i j : Fin 3 ↦ algebraMap ℚ CohB (η.val i j)) *
        mixedSl3Atiyah ^ 2).trace = 0 :=
      (smul_eq_zero.mp h1).resolve_left (by norm_num)
    rw [pow_two, Matrix.trace, Fin.sum_univ_three] at htr2
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply] at htr2
    dsimp [mixedSl3Atiyah] at htr2
    simp only [h00, h11, h22, h10, h21, h02, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at htr2
    have hprobe4 : ∀ s : Finset (Fin 12),
        η.val 0 1 * extCoord 12 (p1B.1 * p2B.2) s +
        η.val 1 2 * extCoord 12 (p2B.2 * p0B.1) s +
        η.val 2 0 * extCoord 12 (p0B.1 * p1B.1) s = 0 := fun s ↦ by
      have h := congrArg (fun x ↦ extCoord 12 x s) htr2
      simpa only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] using h
    have h12_c : ∀ s, extCoord 12 (p1B.1 * p2B.2) s =
        -(extCoord 12 (eB 2 * eB 6 * eB 8 * eB 11) s) +
          extCoord 12 (eB 2 * eB 6 * eB 9 * eB 10) s -
          extCoord 12 (eB 3 * eB 7 * eB 8 * eB 11) s +
          extCoord 12 (eB 3 * eB 7 * eB 9 * eB 10) s := fun s ↦ by
      dsimp only [p1B, p2B, cmulB, gVec]
      simp only [mul_neg, sub_neg_eq_add, add_mul, mul_add, ← mul_assoc,
        map_add, map_neg, Pi.add_apply, Pi.neg_apply]
      ring
    have h20_c : ∀ s, extCoord 12 (p2B.2 * p0B.1) s =
        -(extCoord 12 (eB 8 * eB 11 * eB 0 * eB 4) s) -
          extCoord 12 (eB 8 * eB 11 * eB 1 * eB 5) s +
          extCoord 12 (eB 9 * eB 10 * eB 0 * eB 4) s +
          extCoord 12 (eB 9 * eB 10 * eB 1 * eB 5) s := fun s ↦ by
      dsimp only [p2B, p0B, cmulB, gVec]
      simp only [mul_neg, sub_neg_eq_add, add_mul, mul_add, neg_mul, ← mul_assoc,
        map_add, map_neg, Pi.add_apply, Pi.neg_apply]
      ring
    have h01_c : ∀ s, extCoord 12 (p0B.1 * p1B.1) s =
        extCoord 12 (eB 0 * eB 4 * eB 2 * eB 6) s +
        extCoord 12 (eB 0 * eB 4 * eB 3 * eB 7) s +
        extCoord 12 (eB 1 * eB 5 * eB 2 * eB 6) s +
        extCoord 12 (eB 1 * eB 5 * eB 3 * eB 7) s := fun s ↦ by
      dsimp only [p0B, p1B, cmulB, gVec]
      simp only [mul_neg, sub_neg_eq_add, add_mul, mul_add, ← mul_assoc,
        map_add, Pi.add_apply]
      ring
    have hz4 : ∀ (a b c d : Fin 12) (s : Finset (Fin 12)), a ∉ s ∨ b ∉ s ∨ c ∉ s ∨ d ∉ s →
        extCoord 12 (eB a * eB b * eB c * eB d) s = 0 := extCoord_e4_zero_of_not_mem 12
    have h1_4 : ∀ {a b c d : Fin 12}, a < b → b < c → c < d →
        extCoord 12 (eB a * eB b * eB c * eB d) {a, b, c, d} = 1 := extCoord_e4_sorted_loc 12
    have he01 : η.val 0 1 = 0 := by
      have h := hprobe4 ({2, 6, 9, 10} : Finset (Fin 12))
      rw [h12_c, h20_c, h01_c,
        hz4 2 6 8 11 _ (by decide), h1_4 (by decide) (by decide) (by decide),
        hz4 3 7 8 11 _ (by decide), hz4 3 7 9 10 _ (by decide),
        hz4 8 11 0 4 _ (by decide), hz4 8 11 1 5 _ (by decide),
        hz4 9 10 0 4 _ (by decide), hz4 9 10 1 5 _ (by decide),
        hz4 0 4 2 6 _ (by decide), hz4 0 4 3 7 _ (by decide),
        hz4 1 5 2 6 _ (by decide), hz4 1 5 3 7 _ (by decide)] at h
      linarith
    have he12 : η.val 1 2 = 0 := by
      have h := hprobe4 ({0, 4, 9, 10} : Finset (Fin 12))
      have hord : eB 9 * eB 10 * eB 0 * eB 4 = eB 0 * eB 4 * eB 9 * eB 10 := by
        have hc := evenSubalgebra_central 12 (eB_mul_mem_even 9 10) (eB 0 * eB 4)
        simpa [mul_assoc] using hc
      rw [h12_c, h20_c, h01_c, hord,
        hz4 2 6 8 11 _ (by decide), hz4 2 6 9 10 _ (by decide),
        hz4 3 7 8 11 _ (by decide), hz4 3 7 9 10 _ (by decide),
        hz4 8 11 0 4 _ (by decide), hz4 8 11 1 5 _ (by decide),
        h1_4 (by decide) (by decide) (by decide), hz4 9 10 1 5 _ (by decide),
        hz4 0 4 2 6 _ (by decide), hz4 0 4 3 7 _ (by decide),
        hz4 1 5 2 6 _ (by decide), hz4 1 5 3 7 _ (by decide)] at h
      linarith
    have he20 : η.val 2 0 = 0 := by
      have h := hprobe4 ({0, 2, 4, 6} : Finset (Fin 12))
      have hord : eB 0 * eB 4 * eB 2 * eB 6 = -(eB 0 * eB 2 * eB 4 * eB 6) := by
        calc eB 0 * eB 4 * eB 2 * eB 6 = eB 0 * (eB 4 * eB 2) * eB 6 := by simp [mul_assoc]
          _ = -(eB 0 * eB 2 * eB 4 * eB 6) := by
              rw [show eB 4 * eB 2 = -(eB 2 * eB 4) from ι_anticomm _ _]; noncomm_ring
      rw [h12_c, h20_c, h01_c, hord, map_neg, Pi.neg_apply,
        hz4 2 6 8 11 _ (by decide), hz4 2 6 9 10 _ (by decide),
        hz4 3 7 8 11 _ (by decide), hz4 3 7 9 10 _ (by decide),
        hz4 8 11 0 4 _ (by decide), hz4 8 11 1 5 _ (by decide),
        hz4 9 10 0 4 _ (by decide), hz4 9 10 1 5 _ (by decide),
        h1_4 (by decide) (by decide) (by decide), hz4 0 4 3 7 _ (by decide),
        hz4 1 5 2 6 _ (by decide), hz4 1 5 3 7 _ (by decide)] at h
      linarith
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h21, h02, he01, he12, he20]
  exact ⟨LinearMap.ker_eq_bot.mpr hinj, hinj⟩

/-- **ENGEL YOKOLUŞ KÖPRÜSÜ (`mixedSl3Atiyah_obstruction_vanishing_bridge`)**:
Faz 40B'nin `semiregularity_obstruction_vanishing_criterion` ölçütüyle birleştirildiğinde,
`mixedSl3Codim3Semireg` altında Hodge-tipini koruyan (`∀ v ∈ V_def, σ(ob v) = 0`) her
deformasyon ailesinde **`∀ v ∈ V_def, ob v = 0`** (tüm `sl₃` engelleri özdeş sıfırlanır)! -/
theorem mixedSl3Atiyah_obstruction_vanishing_bridge {Def : Type*}
    (ob : Def → sl3QSubspace) (V_def : Set Def)
    (hPersist : ∀ v ∈ V_def, mixedSl3Codim3Semireg (ob v) = 0) :
    ∀ v ∈ V_def, ob v = 0 :=
  (semiregularity_obstruction_vanishing_criterion mixedSl3Codim3Semireg ob V_def hPersist).2.1
    mixedSl3Atiyah_codim3_semireg_injective.2

end AtiyahBuchweitzFlennerSemiregularity

-- === BÖLÜM 4: Faz 41 Çift-Hat Genel Sentezi (DefectAlgebra + Atiyah–Buchweitz–Flenner) ===

section Phase41MasterSynthesis

/-- **FAZ 41 ÇİFT-HAT KOŞULSUZ GENEL SENTEZİ
(`phase41_dual_track_defectAlgebra_and_atiyah_synthesis`)**:
Hat B (`HodgeConjecture/DefectAlgebra/`) ve Hat A (`AtiyahDefectAndSemiregularityTest`) sonuçlarını
tek koşulsuz teoremde birleştirir (`0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`):
1. **Soyut Kusur Cebiri (`DefectAlgebra`, Hat B1)**: Her `ConiveauStarAlgebra A` ve `n ≥ 1` için
   `P = ⊥ ↔ e_Ph = 0 ↔ tr(e_Ph) = 0 ↔ 1 ∈ R ↔ R = ⊤ ↔ L ⊔ R = ⊤` ve matris kararlılaştırma
   değişmezliği `M_n(A)` (`P(M_n(A)) = ⊥ ↔ P(A) = ⊥`);
2. **Evrensel Pfister–Hamilton `4 × 4` Üniter Kaldırma (Hat B2)**: Her `d ∈ ℚ` (`K = ℚ(√(-d))`)
   ve her `δ > 0` için `H^* H = H H^* = δ I₄` sağlayan açık `M_4(K)` üniter matrisi;
3. **Chern–Weil Körlükleri (Hat A1)**: `{(Ω_{6,inv}(δ))³, Im(g₀∧…∧g₅)}` doğrusal bağımsızdır ve
   her değişmeli `ℚ`-cebiri üzerinde `sl₂`, `so_r` ve `sp_r` eğriliklerinin kübik izi sıfırdır;
4. **Kesin `sl₆` Kübik Weil Kaçışı (Hat A2)**: `c₁ = 0`, `c₂ = 0`, `(1/6) tr(Δ³) = Im(g₀∧…∧g₅)`
   ve her `δ > 0` için `T(ch₃(E_eo))`'nun sıfır Kähler bulaşmalı açık `sl₆(H^{1,1})` gerçekleşmesi;
5. **Buchweitz–Flenner Yarı-Düzenlilik Ayrımı (Hat A3)**: Köşegen eğriliklerin tüm 6-boyutlu
   köşegen-dışı `sl₃` engellerini her derecede körleştirmesi, `mixedSl3Atiyah` için kodimension-2
   çekirdeğinin tam `3`-boyutlu olması, buna karşın kodimension-3 Weil dereceli `(σ_0, σ_1)`
   haritasının tüm 8-boyutlu `sl₃(ℚ)` üzerinde %100 enjektif (`ker = ⊥`) olması! -/
theorem phase41_dual_track_defectAlgebra_and_atiyah_synthesis
    (A : ConiveauStarAlgebra) (n : ℕ) (hn : 0 < n) (d : ℚ) {δ : ℚ} (hδ : 0 < δ) :
    (A.phantomSector = ⊥ ↔ A.phantomIdempotent = 0) ∧
    ((A.matrixStabilization n).phantomSector = ⊥ ↔ A.phantomSector = ⊥) ∧
    (∃ a b c e : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ ∧
      (∀ i j : Fin 4,
        ∑ k : Fin 4,
          qmulD d (qconjD (hamilton4x4Matrix a b c e k i)) (hamilton4x4Matrix a b c e k j) =
          if i = j then (δ, 0) else (0, 0))) ∧
    LinearIndependent ℚ ![(kahlerB δ) ^ 3, weilFormB.2] ∧
    (∀ M : Matrix (Fin 2) (Fin 2) EvenCohB, M.trace = 0 → (M ^ 3).trace = 0) ∧
    (cyclicWeilSl6.trace = 0 ∧ (cyclicWeilSl6 ^ 2).trace = 0 ∧
      (1 / 6 : ℚ) • (cyclicWeilSl6 ^ 3).trace = weilFormB.2) ∧
    (Module.finrank ℚ offDiagSl3Subspace = 6 ∧
      ∀ (diag : Fin 3 → CohB) (η : Matrix (Fin 3) (Fin 3) CohB),
        (∀ i : Fin 3, η i i = 0) → ∀ q : ℕ, atiyahSemireg (Matrix.diagonal diag) q η = 0) ∧
    (Module.finrank ℚ (LinearMap.ker mixedSl3Codim2Semireg) = 3 ∧
      LinearMap.ker mixedSl3Codim3Semireg = ⊥ ∧
      Function.Injective mixedSl3Codim3Semireg) := by
  have hB1 := (A.phantomSector_eq_bot_iff).1
  have hB1M := (A.matrixStabilization_phantom_iff n hn).1
  obtain ⟨a, b, c, e, hsum, hH, _⟩ := exists_hamilton4x4_unitary_lift_all_fields d hδ
  rcases cyclicWeilSl6_exact_chernWeil with ⟨_, _, hc1, hc2, hc3⟩
  exact ⟨hB1, hB1M, ⟨a, b, c, e, hsum, hH⟩,
    kahlerB_cube_and_weilFormB_linIndep δ (ne_of_gt hδ),
    fun M hTr ↦ @sl2_commRing_cube_trace_eq_zero EvenCohB (evenSubalgebraCommRing 12) M hTr,
    ⟨hc1, hc2, hc3⟩,
    ⟨offDiagSl3Subspace_finrank_eq_six.2, fun diag η hOff q ↦
      diagonal_atiyahSemireg_kills_offDiag diag η hOff q⟩,
    ⟨mixedSl3Atiyah_codim2_semireg_ker_finrank_eq_three.1,
      mixedSl3Atiyah_codim3_semireg_injective.1,
      mixedSl3Atiyah_codim3_semireg_injective.2⟩⟩

end Phase41MasterSynthesis

end HodgeConjecture.Research
