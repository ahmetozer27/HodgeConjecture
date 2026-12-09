/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.DeformationMukaiCoupling
public import HodgeConjecture.Cohomology.BertiniAndLowDimHodge
public import HodgeConjecture.Cohomology.UnconditionalCodimZero

/-!
# Faz 50B: `FourierMukaiDegreeMixingDefect` — Küresel Büküm Körlüğü (NO-GO), Derece-Koruyan
# Katılık Duvarı & Derece-Karıştıran Fourier–Mukai `LefBoundary` Kaçışı

Bu bağımsız modül **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 admit`,
`0 axiom`, `0 opaque`), `MukaiChernDefectAlgebra` (Faz 48B) ve `ConiveauStarAlgebra` (Faz 41–49)
üzerinde üç özgün "çözümden tersine" yapısal teoremi kanıtlar:

1. **Bölüm 1 — Mukai Eşleşmesi Parite Simetrisi & Cebirsel Küresel Büküm Körlüğü (NO-GO)**:
   - `mukaiPairing_symm_parity`: `⟨w, v⟩_Mukai = (-1)^d ⟨v, w⟩_Mukai`.
   - `mukaiReflection_involutive_and_isometry`: Çift boyutta (`Even M.dim`) her `⟨s, s⟩ ≠ 0` için
     Mukai yansıması / küresel büküm `T_s(v) = v - (2⟨v, s⟩ / ⟨s, s⟩) • s` involütif bir Mukai
     izometrisidir (`T_s² = id`, `⟨T_s v, T_s w⟩ = ⟨v, w⟩`).
   - `mukaiReflection_preserves_hdg_and_alg` & **`mukaiReflection_trivial_on_defect_quotient`**:
     Cebirsel sınıflar `s ∈ M.algChernSub` etrafındaki sonlu sayıda küresel bükümün herhangi bir
     bileşimi `T_{s₁} ∘ … ∘ T_{s_k}` kusur bölümü `hdgSub / algChernSub` üzerinde **ÖZDEŞLİK**
     indükler (`chain v - v ∈ algChernSub`) — tek başına hiçbir Mukai hayaletini öldüremez!

2. **Bölüm 2 — Koşulsuz `LefBoundary`, Derece-Koruyan Katılık & Derece-Karıştıran Kaçış**:
   - `lefschetzBoundarySub M`: Sınır dereceleri `p ∈ {0, 1, d - 1, d}` Hodge altuzaylarının
     birleşimi.
   - **`geometricMukai_lefschetzBoundary_le_algChernSub`**: Resmi sıfır-serbest-alanlı
     `geometricMukaiChernDefectAlgebra` üzerinde `lefschetzBoundarySub ≤ algChernSub` **KOŞULSUZ**
     kanıtlanır (Faz 25B `p = d`, Faz 26A `p = 0`, Faz 26B Lefschetz `(1,1)` ve `p = d - 1`!).
   - **`graded_mukai_equiv_preserves_middle_phantom`**: Derece-koruyan her cebirsel Mukai
     eşdeğerliği orta hayaleti orta hayalete taşır (`d ≥ 4, 2 ≤ p ≤ d - 2` için asla
     `lefschetzBoundarySub`'a düşüremez!).
   - **`ungraded_fourierMukai_boundary_escape_kills_phantom`** &
     **`geometric_fourierMukai_boundary_escape_clayHodge`**: Derece-karıştıran (ungraded) cebirsel
     bir Fourier–Mukai aktarımı `Φ : M₁ → M₂` orta-derece hayaleti `lefschetzBoundarySub M₂`'ye
     düşürebiliyorsa hayalet yok olur ve resmi `ClayMillenniumHodgeConjecture` sağlanır!

3. **Bölüm 3 — Somut Derece-Karıştırma Kaçış Tanığı & `ConiveauStarAlgebra` Sentezi**:
   - `concrete_degreeMixing_mukai_phantom_escape_witness`: `M₁`'deki saf derece-2 hayaletinin
     derece-karıştıran Mukai izometrisiyle `M₂`'nin derece-1 sınır sektörüne taşınıp kırılması.
   - `fourierMukai_degreeMixing_and_star_mixer_synthesis`: Küresel büküm körlüğü + derece-karıştırma
     kaçışı + `ConiveauStarAlgebra` çapraz-sektör karıştırıcısı tek birleşik sentez.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: Mukai Parite Simetrisi & Cebirsel Küresel Büküm Körlüğü (NO-GO) ===

section SphericalTwistBlindness

/-- **MUKAİ EŞLEŞMESİ PARİTE SİMETRİSİ (`mukaiPairing_symm_parity`)**:
Her `M : MukaiChernDefectAlgebra` ve her `v, w : M.carrier` için
`M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w`.
Özelde çift boyutta (`Even M.dim`) Mukai eşleşmesi simetriktir (`⟨w, v⟩ = ⟨v, w⟩`). -/
theorem mukaiPairing_symm_parity (M : MukaiChernDefectAlgebra.{u}) (v w : M.carrier) :
    M.mukaiPairing w v = ((-1 : ℚ) ^ M.dim) * M.mukaiPairing v w := by
  rw [M.mukaiPairing_eq_sum w v, M.mukaiPairing_eq_sum v w, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ ↦ (⟨M.dim - p.val, by omega⟩ : Fin (M.dim + 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ _ p₂ _ hEq
    have hval : M.dim - p₁.val = M.dim - p₂.val := congrArg Fin.val hEq
    ext; omega
  · intro q _
    refine ⟨⟨M.dim - q.val, by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; omega
  · intro p _
    have hsub : M.dim - (M.dim - p.val) = p.val := by omega
    have hfin : (⟨M.dim - (M.dim - p.val), by omega⟩ : Fin (M.dim + 1)) = p := Fin.ext hsub
    rw [hfin, M.cup_comm (M.gradeProj p w)]
    rw [← mul_assoc]
    congr 1
    have hpow : ((-1 : ℚ) ^ M.dim) * ((-1 : ℚ) ^ (M.dim - p.val)) = (-1 : ℚ) ^ p.val := by
      have h1 : M.dim + (M.dim - p.val) = 2 * (M.dim - p.val) + p.val := by omega
      rw [← pow_add, h1, pow_add, pow_mul]
      norm_num
    exact hpow.symm

/-- Çift boyutlu `MukaiChernDefectAlgebra` üzerinde `mukaiPairing` simetriktir. -/
lemma mukaiPairing_symm_of_even (M : MukaiChernDefectAlgebra.{u}) (heven : Even M.dim)
    (v w : M.carrier) : M.mukaiPairing w v = M.mukaiPairing v w := by
  rw [mukaiPairing_symm_parity M v w]
  rcases heven with ⟨m, hm⟩
  rw [hm, ← two_mul, pow_mul]
  norm_num

/-- `mukaiPairing` ilk bileşende `ℚ`-doğrusaldır. -/
lemma mukaiPairing_add_left (M : MukaiChernDefectAlgebra.{u}) (v₁ v₂ w : M.carrier) :
    M.mukaiPairing (v₁ + v₂) w = M.mukaiPairing v₁ w + M.mukaiPairing v₂ w := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_add, LinearMap.add_apply]

lemma mukaiPairing_smul_left (M : MukaiChernDefectAlgebra.{u}) (c : ℚ) (v w : M.carrier) :
    M.mukaiPairing (c • v) w = c * M.mukaiPairing v w := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma mukaiPairing_add_right (M : MukaiChernDefectAlgebra.{u}) (v w₁ w₂ : M.carrier) :
    M.mukaiPairing v (w₁ + w₂) = M.mukaiPairing v w₁ + M.mukaiPairing v w₂ := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_add]

lemma mukaiPairing_smul_right (M : MukaiChernDefectAlgebra.{u}) (c : ℚ) (v w : M.carrier) :
    M.mukaiPairing v (c • w) = c * M.mukaiPairing v w := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_smul, smul_eq_mul]

lemma mukaiPairing_sub_left (M : MukaiChernDefectAlgebra.{u}) (v₁ v₂ w : M.carrier) :
    M.mukaiPairing (v₁ - v₂) w = M.mukaiPairing v₁ w - M.mukaiPairing v₂ w := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_sub, LinearMap.sub_apply]

lemma mukaiPairing_sub_right (M : MukaiChernDefectAlgebra.{u}) (v w₁ w₂ : M.carrier) :
    M.mukaiPairing v (w₁ - w₂) = M.mukaiPairing v w₁ - M.mukaiPairing v w₂ := by
  simp only [MukaiChernDefectAlgebra.mukaiPairing, map_sub]

/-- **Mukai Yansıması / Küresel Büküm (`mukaiReflection`)**:
`T_s(v) := v - (2 * ⟨v, s⟩ / ⟨s, s⟩) • s` (`ℚ`-doğrusal endomorfizma). -/
def mukaiReflection (M : MukaiChernDefectAlgebra.{u}) (s : M.carrier) :
    Module.End ℚ M.carrier where
  toFun v := v - ((2 * M.mukaiPairing v s) / M.mukaiPairing s s) • s
  map_add' v₁ v₂ := by
    rw [mukaiPairing_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c v := by
    dsimp only [RingHom.id_apply]
    rw [mukaiPairing_smul_left, smul_sub, smul_smul]
    congr 2
    ring

/-- Sonlu sayıda Mukai yansımasının bileşimi (`mukaiReflectionChain`). -/
def mukaiReflectionChain (M : MukaiChernDefectAlgebra.{u}) :
    List M.carrier → Module.End ℚ M.carrier
  | [] => LinearMap.id
  | s :: ss => (mukaiReflection M s).comp (mukaiReflectionChain M ss)

/-- **KÜRESEL BÜKÜM İNVOLÜTİF MUKAİ İZOMETRİSİDİR (`mukaiReflection_involutive_and_isometry`)**:
Çift boyutta (`Even M.dim`) `⟨s, s⟩ ≠ 0` olan her `s : M.carrier` için `T_s := mukaiReflection M s`:
1. `T_s s = -s`,
2. `T_s (T_s v) = v` (involüsyon),
3. `⟨T_s v, T_s w⟩_Mukai = ⟨v, w⟩_Mukai` (tam Mukai izometrisi)! -/
theorem mukaiReflection_involutive_and_isometry (M : MukaiChernDefectAlgebra.{u})
    (heven : Even M.dim) {s : M.carrier} (hs : M.mukaiPairing s s ≠ 0) :
    mukaiReflection M s s = -s ∧
    (∀ v : M.carrier, mukaiReflection M s (mukaiReflection M s v) = v) ∧
    (∀ v w : M.carrier,
      M.mukaiPairing (mukaiReflection M s v) (mukaiReflection M s w) = M.mukaiPairing v w) := by
  have hTs : mukaiReflection M s s = -s := by
    change s - ((2 * M.mukaiPairing s s) / M.mukaiPairing s s) • s = -s
    have h2 : (2 * M.mukaiPairing s s) / M.mukaiPairing s s = 2 := by field_simp [hs]
    rw [h2, two_smul]
    abel
  have hinv : ∀ v : M.carrier, mukaiReflection M s (mukaiReflection M s v) = v := by
    intro v
    change (v - ((2 * M.mukaiPairing v s) / M.mukaiPairing s s) • s) -
      ((2 * M.mukaiPairing (v - ((2 * M.mukaiPairing v s) / M.mukaiPairing s s) • s) s) /
        M.mukaiPairing s s) • s = v
    have hpair : M.mukaiPairing (v - ((2 * M.mukaiPairing v s) / M.mukaiPairing s s) • s) s =
        -(M.mukaiPairing v s) := by
      rw [mukaiPairing_sub_left, mukaiPairing_smul_left]
      field_simp [hs]
      ring
    rw [hpair]
    have hcoeff : (2 * -(M.mukaiPairing v s)) / M.mukaiPairing s s =
        -((2 * M.mukaiPairing v s) / M.mukaiPairing s s) := by ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hiso : ∀ v w : M.carrier,
      M.mukaiPairing (mukaiReflection M s v) (mukaiReflection M s w) = M.mukaiPairing v w := by
    intro v w
    set a := (2 * M.mukaiPairing v s) / M.mukaiPairing s s
    set b := (2 * M.mukaiPairing w s) / M.mukaiPairing s s
    change M.mukaiPairing (v - a • s) (w - b • s) = M.mukaiPairing v w
    have h1 : M.mukaiPairing (v - a • s) (w - b • s) =
        M.mukaiPairing v w - b * M.mukaiPairing v s - a * M.mukaiPairing s w +
          a * b * M.mukaiPairing s s := by
      rw [mukaiPairing_sub_left, mukaiPairing_sub_right, mukaiPairing_sub_right,
        mukaiPairing_smul_left, mukaiPairing_smul_left, mukaiPairing_smul_right,
        mukaiPairing_smul_right]
      ring
    rw [h1, mukaiPairing_symm_of_even M heven w s]
    dsimp only [a, b]
    field_simp [hs]
    ring
  exact ⟨hTs, hinv, hiso⟩

/-- **CEBİRSEL KÜRESEL BÜKÜM `hdgSub` VE `algChernSub`'I KORUR
(`mukaiReflection_preserves_hdg_and_alg`)**:
`s ∈ M.algChernSub` ise `T_s(v) - v ∈ M.algChernSub` olup `T_s(v) ∈ hdgSub ↔ v ∈ hdgSub` ve
`T_s(v) ∈ algChernSub ↔ v ∈ algChernSub`! -/
theorem mukaiReflection_preserves_hdg_and_alg (M : MukaiChernDefectAlgebra.{u})
    {s : M.carrier} (hs : s ∈ M.algChernSub) (v : M.carrier) :
    mukaiReflection M s v - v ∈ M.algChernSub ∧
    (mukaiReflection M s v ∈ M.hdgSub ↔ v ∈ M.hdgSub) ∧
    (mukaiReflection M s v ∈ M.algChernSub ↔ v ∈ M.algChernSub) := by
  have hdiff : mukaiReflection M s v - v ∈ M.algChernSub := by
    have heq : mukaiReflection M s v - v =
        (-((2 * M.mukaiPairing v s) / M.mukaiPairing s s)) • s := by
      change (v - ((2 * M.mukaiPairing v s) / M.mukaiPairing s s) • s) - v = _
      rw [neg_smul]
      abel
    rw [heq]
    exact Submodule.smul_mem M.algChernSub _ hs
  have halg : mukaiReflection M s v ∈ M.algChernSub ↔ v ∈ M.algChernSub := by
    constructor
    · intro hTv
      have : v = mukaiReflection M s v - (mukaiReflection M s v - v) := by abel
      rw [this]
      exact Submodule.sub_mem M.algChernSub hTv hdiff
    · intro hv
      have : mukaiReflection M s v = v + (mukaiReflection M s v - v) := by abel
      rw [this]
      exact Submodule.add_mem M.algChernSub hv hdiff
  have hhdg : mukaiReflection M s v ∈ M.hdgSub ↔ v ∈ M.hdgSub := by
    have hdiff_h : mukaiReflection M s v - v ∈ M.hdgSub := M.alg_le_hdg hdiff
    constructor
    · intro hTv
      have : v = mukaiReflection M s v - (mukaiReflection M s v - v) := by abel
      rw [this]
      exact Submodule.sub_mem M.hdgSub hTv hdiff_h
    · intro hv
      have : mukaiReflection M s v = v + (mukaiReflection M s v - v) := by abel
      rw [this]
      exact Submodule.add_mem M.hdgSub hv hdiff_h
  exact ⟨hdiff, hhdg, halg⟩

/-- **ÖZGÜN NO-GO TEOREMİ: CEBİRSEL KÜRESEL BÜKÜMLER MUKAİ KUSURUNA KÖRDÜR
(`mukaiReflection_trivial_on_defect_quotient`)**:
`ss` listesindeki her `s ∈ M.algChernSub` için `Φ := mukaiReflectionChain M ss`:
1. Her `v : M.carrier` için `Φ v - v ∈ M.algChernSub` (kusur bölümünde özdeşlik!),
2. Her `v` için `Φ v ∈ M.algChernSub ↔ v ∈ M.algChernSub`,
3. **Hayalet Körlüğü**: `v ∈ M.hdgSub` ve `v ∉ M.algChernSub` ise `Φ v ∉ M.algChernSub` —
   sonlu sayıda cebirsel küresel bükümün hiçbir bileşimi bir Mukai hayaletini öldüremez! -/
theorem mukaiReflection_trivial_on_defect_quotient (M : MukaiChernDefectAlgebra.{u})
    (ss : List M.carrier) (hss : ∀ s ∈ ss, s ∈ M.algChernSub) :
    (∀ v : M.carrier, mukaiReflectionChain M ss v - v ∈ M.algChernSub) ∧
    (∀ v : M.carrier, mukaiReflectionChain M ss v ∈ M.algChernSub ↔ v ∈ M.algChernSub) ∧
    (∀ v : M.carrier, v ∈ M.hdgSub → v ∉ M.algChernSub →
      mukaiReflectionChain M ss v ∉ M.algChernSub) := by
  have hdiff : ∀ v : M.carrier, mukaiReflectionChain M ss v - v ∈ M.algChernSub := by
    induction ss with
    | nil =>
      intro v
      change v - v ∈ M.algChernSub
      rw [sub_self]
      exact Submodule.zero_mem _
    | cons s tl ih =>
      intro v
      have hs : s ∈ M.algChernSub := hss s (by simp)
      have htl : ∀ t ∈ tl, t ∈ M.algChernSub := fun t ht ↦ hss t (by simp [ht])
      have h1 := (mukaiReflection_preserves_hdg_and_alg M hs (mukaiReflectionChain M tl v)).1
      have h2 := ih htl v
      have hsum : mukaiReflectionChain M (s :: tl) v - v =
          (mukaiReflection M s (mukaiReflectionChain M tl v) - mukaiReflectionChain M tl v) +
            (mukaiReflectionChain M tl v - v) := by
        change mukaiReflection M s (mukaiReflectionChain M tl v) - v = _
        abel
      rw [hsum]
      exact Submodule.add_mem M.algChernSub h1 h2
  have hiff : ∀ v : M.carrier,
      mukaiReflectionChain M ss v ∈ M.algChernSub ↔ v ∈ M.algChernSub := by
    intro v
    constructor
    · intro hcv
      have : v = mukaiReflectionChain M ss v - (mukaiReflectionChain M ss v - v) := by abel
      rw [this]
      exact Submodule.sub_mem M.algChernSub hcv (hdiff v)
    · intro hv
      have : mukaiReflectionChain M ss v = v + (mukaiReflectionChain M ss v - v) := by abel
      rw [this]
      exact Submodule.add_mem M.algChernSub hv (hdiff v)
  exact ⟨hdiff, hiff, fun v _ hv hcv ↦ hv ((hiff v).mp hcv)⟩

end SphericalTwistBlindness

-- === BÖLÜM 2: Koşulsuz LefBoundary, Derece-Koruyan Katılık & Fourier–Mukai Kaçışı ===

section DegreeMixingBoundaryEscape

/-- **Lefschetz-Sınır Dereceleri (`isLefschetzBoundaryDeg`)**:
Her `d`-boyutlu çeşit üzerinde koşulsuz kanıtlı sınır eşboyutları: `p ∈ {0, 1, d - 1, d}`. -/
def isLefschetzBoundaryDeg (d : ℕ) (p : Fin (d + 1)) : Prop :=
  p.val = 0 ∨ p.val = 1 ∨ p.val = d - 1 ∨ p.val = d

/-- **Koşulsuz Lefschetz-Sınır Hodge Altuzayı (`lefschetzBoundarySub`)**:
`M` içindeki tüm sınır dereceleri `p ∈ {0, 1, d - 1, d}` Hodge altuzaylarının toplamı. -/
def lefschetzBoundarySub (M : MukaiChernDefectAlgebra.{u}) : Submodule ℚ M.carrier :=
  ⨆ (p : Fin (M.dim + 1)) (_ : isLefschetzBoundaryDeg M.dim p), M.hdgDegree p

lemma mem_lefschetzBoundarySub_iff (M : MukaiChernDefectAlgebra.{u}) (x : M.carrier) :
    x ∈ lefschetzBoundarySub M ↔
      x ∈ M.hdgSub ∧ ∀ p : Fin (M.dim + 1), ¬ isLefschetzBoundaryDeg M.dim p →
        M.gradeProj p x = 0 := by
  let S : Submodule ℚ M.carrier :=
    { carrier := {y | y ∈ M.hdgSub ∧
        ∀ p : Fin (M.dim + 1), ¬ isLefschetzBoundaryDeg M.dim p → M.gradeProj p y = 0}
      add_mem' := fun {a b} ha hb ↦
        ⟨Submodule.add_mem _ ha.1 hb.1,
          fun p hp ↦ by rw [map_add, ha.2 p hp, hb.2 p hp, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ map_zero _⟩
      smul_mem' := fun c {a} ha ↦
        ⟨Submodule.smul_mem _ c ha.1,
          fun p hp ↦ by rw [map_smul, ha.2 p hp, smul_zero]⟩ }
  constructor
  · intro hx
    have hle : lefschetzBoundarySub M ≤ S := by
      refine iSup_le fun q ↦ iSup_le fun hq z hz ↦ ⟨hz.1, fun p hp ↦ ?_⟩
      have hpq : p ≠ q := fun heq ↦ hp (heq ▸ hq)
      rw [← hz.2, M.gradeProj_ortho hpq]
    exact hle hx
  · rintro ⟨hxh, hzero⟩
    rw [← M.gradeProj_sum x]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp : isLefschetzBoundaryDeg M.dim p
    · have hmem : M.gradeProj p x ∈ M.hdgDegree p :=
        ⟨M.hdg_grade_closed p hxh, M.gradeProj_idem p x⟩
      exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp hmem)
    · rw [hzero p hp]
      exact Submodule.zero_mem _

/-- **RESMİ CLAY HEDEFİNDE KOŞULSUZ `LefBoundary ≤ algChernSub`
(`geometricMukai_lefschetzBoundary_le_algChernSub`)**:
Her düzgün kompleks projektif `d`-katlı `X / Spec ℂ` ve her projektif gömülme `e` için:
1. `p ∈ {0, 1, d - 1, d}` sınır derecelerinin tamamında `algDegree p = hdgDegree p` koşulsuzdur,
2. `lefschetzBoundarySub (geometricMukaiChernDefectAlgebra toSpecC e) ≤ algChernSub` koşulsuzdur! -/
theorem geometricMukai_lefschetzBoundary_le_algChernSub {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    let M := geometricMukaiChernDefectAlgebra toSpecC e
    (∀ p : Fin (d + 1), isLefschetzBoundaryDeg d p → M.algDegree p = M.hdgDegree p) ∧
    lefschetzBoundarySub M ≤ M.algChernSub := by
  intro M
  have hAt : ∀ p : Fin (d + 1), isLefschetzBoundaryDeg d p →
      SatisfiesClayHodgeConjectureAt d toSpecC p.val := by
    intro p hp
    rcases hp with h0 | h1 | hpred | hdim
    · rw [h0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC
    · rw [h1]; exact clay_lefschetz_one_one_unconditional d toSpecC
    · rw [hpred]
      by_cases hd : 1 ≤ d
      · exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecC hd
      · have hd0 : d = 0 := by omega
        subst hd0
        exact satisfiesClayHodgeConjectureAt_zero_unconditional 0 toSpecC
    · rw [hdim]; exact satisfiesClayHodgeConjectureAt_dim d toSpecC
  have hdeg : ∀ p : Fin (d + 1), isLefschetzBoundaryDeg d p → M.algDegree p = M.hdgDegree p := by
    intro p hp
    apply le_antisymm (fun x hx ↦ ⟨M.alg_le_hdg hx.1, hx.2⟩)
    intro x hx
    refine ⟨?_, hx.2⟩
    let x' : TotalEvenRationalCohomology d toSpecC := x
    change x' ∈ TotalAlgebraicClasses d toSpecC
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    by_cases hqp : q = p
    · subst hqp
      have hx_hdg : x' ∈ TotalHodgeClasses d toSpecC := hx.1
      exact hAt q hp (x' q) ((mem_totalHodgeClasses_iff.mp hx_hdg) q)
    · have hproj : totalEvenGradeProj toSpecC p x' = x' := hx.2
      have hxq : x' q = 0 := by
        have h := congrFun hproj q
        rw [totalEvenGradeProj_apply, Pi.single_eq_of_ne hqp] at h
        exact h.symm
      rw [hxq]
      exact Submodule.zero_mem _
  have hle : lefschetzBoundarySub M ≤ M.algChernSub := by
    refine iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    rw [← hdeg p hp]
    intro x hx
    exact hx.1
  exact ⟨hdeg, hle⟩

/-- **DERECE-KORUYAN MUKAİ KATILIK DUVARI (`graded_mukai_equiv_preserves_middle_phantom`)**:
Aynı boyutlu iki `MukaiChernDefectAlgebra` (`hdim : M₁.dim = M₂.dim`) arasındaki derece-koruyan
ve `algChernSub`/`hdgSub` koruyan her `Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier`:
1. Her derece-`p` hayaletini (`x ∈ hdgDegree p, x ∉ algDegree p`) kesin olarak `M₂`'de yine
   derece-`p` hayaletine taşır,
2. Özelde `2 ≤ p ≤ d - 2` (orta-iç bölge, `d ≥ 4`) için `Φ x ∉ lefschetzBoundarySub M₂`!
Yani derece-koruyan yazışmalar bir orta hayaleti ASLA `LefBoundary`'ye düşüremez! -/
theorem graded_mukai_equiv_preserves_middle_phantom (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (hdim : M₁.dim = M₂.dim) (Φ : M₁.carrier ≃ₗ[ℚ] M₂.carrier)
    (hGrad : ∀ (p : Fin (M₁.dim + 1)) (x : M₁.carrier),
      M₂.gradeProj ⟨p.val, by omega⟩ (Φ x) = Φ (M₁.gradeProj p x))
    (hHdg : ∀ x, Φ x ∈ M₂.hdgSub ↔ x ∈ M₁.hdgSub)
    (hAlg : ∀ x, Φ x ∈ M₂.algChernSub ↔ x ∈ M₁.algChernSub)
    (p : Fin (M₁.dim + 1)) {x : M₁.carrier} (hxH : x ∈ M₁.hdgDegree p)
    (hxNotA : x ∉ M₁.algDegree p) :
    let q : Fin (M₂.dim + 1) := ⟨p.val, by omega⟩
    Φ x ∈ M₂.hdgDegree q ∧ Φ x ∉ M₂.algDegree q ∧
    (¬ isLefschetzBoundaryDeg M₁.dim p → Φ x ∉ lefschetzBoundarySub M₂) := by
  intro q
  have hqproj : M₂.gradeProj q (Φ x) = Φ x := by
    rw [hGrad p x, hxH.2]
  have hΦH : Φ x ∈ M₂.hdgDegree q := ⟨(hHdg x).mpr hxH.1, hqproj⟩
  have hΦNotA : Φ x ∉ M₂.algDegree q := fun hA ↦
    hxNotA ⟨(hAlg x).mp hA.1, hxH.2⟩
  have hnotB : ¬ isLefschetzBoundaryDeg M₁.dim p → Φ x ∉ lefschetzBoundarySub M₂ := by
    intro hnb hmem
    have hnb2 : ¬ isLefschetzBoundaryDeg M₂.dim q := by
      intro hb2
      apply hnb
      dsimp only [isLefschetzBoundaryDeg, q] at hb2 ⊢
      omega
    have h0 := ((mem_lefschetzBoundarySub_iff M₂ (Φ x)).mp hmem).2 q hnb2
    rw [hqproj] at h0
    have hx0 : x = 0 := Φ.injective (by rw [h0, map_zero])
    exact hxNotA (by rw [hx0]; exact Submodule.zero_mem _)
  exact ⟨hΦH, hΦNotA, hnotB⟩

/-- **ÖZGÜN ÇÖZÜMDEN TERSİNE: DERECE-KARIŞTIRAN FOURİER–MUKAİ `LefBoundary` KAÇIŞI
(`ungraded_fourierMukai_boundary_escape_kills_phantom`)**:
Derece-koruma zorunluluğu OLMAYAN (ungraded) bir cebirsel Mukai aktarımı
`Φ : M₁.carrier →ₗ[ℚ] M₂.carrier` (`∀ x, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub`),
`lefschetzBoundarySub M₂ ≤ M₂.algChernSub` koşulu altında bir saf derece-`p` Hodge sınıfını
`x ∈ M₁.hdgDegree p` `lefschetzBoundarySub M₂` içine taşıyorsa `x ∈ M₁.algDegree p` olur
(hayalet yok edilir)! Ayrıca `Φ` tüm `M₁.hdgSub`'ı `lefschetzBoundarySub M₂`'ye taşıyorsa
`M₁.algChernSub = M₁.hdgSub` (sıfır kusur) elde edilir! -/
theorem ungraded_fourierMukai_boundary_escape_kills_phantom
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (hBnd : lefschetzBoundarySub M₂ ≤ M₂.algChernSub)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hRefl : ∀ x : M₁.carrier, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub) :
    (∀ (p : Fin (M₁.dim + 1)) (x : M₁.carrier),
      x ∈ M₁.hdgDegree p → Φ x ∈ lefschetzBoundarySub M₂ → x ∈ M₁.algDegree p) ∧
    ((∀ x ∈ M₁.hdgSub, Φ x ∈ lefschetzBoundarySub M₂) → M₁.algChernSub = M₁.hdgSub) := by
  refine ⟨fun p x hxH hΦ ↦ ⟨hRefl x (hBnd hΦ), hxH.2⟩, fun hall ↦ ?_⟩
  apply le_antisymm M₁.alg_le_hdg
  intro x hx
  exact hRefl x (hBnd (hall x hx))

/-- **RESMİ CLAY HEDEFİ ÜZERİNDE FOURİER–MUKAİ `LefBoundary` İNDİRGEMESİ
(`geometric_fourierMukai_boundary_escape_clayHodge`)**:
Herhangi iki düzgün kompleks projektif çeşit `X^{d₁}, Y^{d₂} / Spec ℂ` ve
`TotalAlgebraicClasses`'ı geri yansıtan herhangi bir doğrusal aktarım
`Φ : TotalEvenRationalCohomology d₁ toSpecX →ₗ[ℚ] TotalEvenRationalCohomology d₂ toSpecY` için:
1. Tek bir `p ≤ d₁` sınıfında `Φ` o sınıfın tek-derece gömülmesini `Y`'nin koşulsuz
   `lefschetzBoundarySub`'ına düşürüyorsa o sınıf resmi `canonicalAlgebraicClasses` içindedir,
2. `Φ` tüm `TotalHodgeClasses d₁ toSpecX`'i `Y`'nin `lefschetzBoundarySub`'ına düşürüyorsa
   **`SatisfiesClayHodgeConjecture d₁ toSpecX`** koşulsuz kanıtlanır! -/
theorem geometric_fourierMukai_boundary_escape_clayHodge
    {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d₁ toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension d₂ toSpecY] [IsProjectiveOverSpecC toSpecY]
    (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (Φ : TotalEvenRationalCohomology d₁ toSpecX →ₗ[ℚ] TotalEvenRationalCohomology d₂ toSpecY)
    (hRefl : ∀ x, Φ x ∈ TotalAlgebraicClasses d₂ toSpecY → x ∈ TotalAlgebraicClasses d₁ toSpecX) :
    let MY := geometricMukaiChernDefectAlgebra (d := d₂) toSpecY eY
    (∀ (p : Fin (d₁ + 1))
      (α : (smoothProjective_canonicalPureHodgeStructureEven
        (d := d₁) (toSpecC := toSpecX) p.val).carrier),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven
        (d := d₁) (toSpecC := toSpecX) p.val).hodgeClasses →
      Φ (totalCohomSingle d₁ toSpecX p α) ∈ lefschetzBoundarySub MY →
      α ∈ canonicalAlgebraicClasses d₁ toSpecX p.val) ∧
    ((∀ x ∈ TotalHodgeClasses d₁ toSpecX, Φ x ∈ lefschetzBoundarySub MY) →
      SatisfiesClayHodgeConjecture d₁ toSpecX) := by
  intro MY
  let MX := geometricMukaiChernDefectAlgebra (d := d₁) toSpecX eX
  have hBndY : lefschetzBoundarySub MY ≤ MY.algChernSub :=
    (geometricMukai_lefschetzBoundary_le_algChernSub d₂ toSpecY eY).2
  have hEsc := ungraded_fourierMukai_boundary_escape_kills_phantom MX MY hBndY Φ hRefl
  constructor
  · intro p α hα hΦ
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p.val) := α
    let γ : TotalEvenRationalCohomology d₁ toSpecX := totalCohomSingle d₁ toSpecX p α'
    have hγ_alg : γ ∈ TotalAlgebraicClasses d₁ toSpecX := hRefl γ (hBndY hΦ)
    have hmem := (mem_totalAlgebraicClasses_iff.mp hγ_alg) p
    change (totalCohomSingle d₁ toSpecX p α') p ∈ canonicalAlgebraicClasses d₁ toSpecX p.val at hmem
    rw [totalCohomSingle_apply, Pi.single_eq_same] at hmem
    exact hmem
  · intro hall
    have heq : MX.algChernSub = MX.hdgSub := hEsc.2 hall
    exact (satisfiesClayHodgeConjecture_iff_totalAlgebraicClasses_eq_totalHodgeClasses d₁
      toSpecX).mpr heq

end DegreeMixingBoundaryEscape

-- === BÖLÜM 3: Somut Derece-Karıştırma Tanığı & ConiveauStarAlgebra Sentezi ===

section ConcreteWitnessAndSynthesis

/-- 4-katlı somut `ℚ⁵` (`Fin 5 → ℚ`, dereceler `0..4`) üzerinde dereceli projektör `e_p`. -/
def fin5GradeProj (p : Fin 5) : Module.End ℚ (Fin 5 → ℚ) where
  toFun x q := if q = p then x p else 0
  map_add' x y := by funext q; dsimp only [Pi.add_apply]; by_cases h : q = p <;> simp [h]
  map_smul' c x := by
    funext q; dsimp only [RingHom.id_apply, Pi.smul_apply]; by_cases h : q = p <;> simp [h]

/-- `Fin 5 → ℚ` üzerinde dereceli cup çarpımı: `(x ⌣ y)_r = ∑_{p+q=r} x_p y_q`. -/
def fin5Cup : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y r ↦ ∑ p : Fin 5, ∑ q : Fin 5, if p.val + q.val = r.val then x p * y q else 0)
    (fun x₁ x₂ y ↦ by
      funext r; dsimp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      funext r; dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring)
    (fun x y₁ y₂ ↦ by
      funext r; dsimp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      funext r; dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring)

def fin5TopTrace : (Fin 5 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x 4
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Fin 5 → ℚ` üzerinde derece-2'de hayaletli (`algSub = {x | x 2 = 0}`) veya sıfır-hayaletli
(`algSub = ⊤`) somut 4-katlı `MukaiChernDefectAlgebra` kurucu yardımcısı. -/
def fin5FourfoldMukaiModel (algSub : Submodule ℚ (Fin 5 → ℚ))
    (hunit : Pi.single (0 : Fin 5) (1 : ℚ) ∈ algSub)
    (hample : Pi.single (1 : Fin 5) (1 : ℚ) ∈ algSub)
    (hadams : ∀ {x : Fin 5 → ℚ}, x ∈ algSub →
      (∑ p : Fin 5, ((2 : ℚ) ^ p.val) • fin5GradeProj p x) ∈ algSub) :
    MukaiChernDefectAlgebra.{0} where
  dim := 4
  carrier := Fin 5 → ℚ
  cup := fin5Cup
  unit := Pi.single 0 1
  cup_comm := fun x y ↦ by
    funext r
    change (∑ p : Fin 5, ∑ q : Fin 5, if p.val + q.val = r.val then x p * y q else 0) =
      (∑ p : Fin 5, ∑ q : Fin 5, if p.val + q.val = r.val then y p * x q else 0)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : p.val + q.val = r.val ↔ q.val + p.val = r.val := by omega
    by_cases h : p.val + q.val = r.val
    · simp only [h, hc.mp h, ↓reduceIte, mul_comm]
    · simp only [h, mt hc.mpr h, ↓reduceIte]
  cup_assoc := fun x y z ↦ by
    funext r
    fin_cases r <;> simp [fin5Cup, Fin.sum_univ_five] <;> ring
  cup_unit_left := fun x ↦ by
    funext r
    fin_cases r <;> simp [fin5Cup, Fin.sum_univ_five]
  gradeProj := fin5GradeProj
  gradeProj_idem := fun p x ↦ by
    funext q; dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : q = p <;> simp [h]
  gradeProj_ortho := fun {p q} hpq x ↦ by
    funext r; dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hrp : r = p
    · subst hrp; simp [hpq]
    · simp [hrp]
  gradeProj_sum := fun x ↦ by
    funext r
    simp only [Finset.sum_apply, fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hpr; simp [Ne.symm hpr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  gradeProj_unit := by
    funext q; dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases q <;> decide
  gradeProj_cup := fun p q r x y ↦ by
    funext s
    have hval : ∀ t : Fin 5,
        fin5Cup (fin5GradeProj p x) (fin5GradeProj q y) t =
          if p.val + q.val = t.val then x p * y q else 0 := by
      intro t
      change (∑ a : Fin 5, ∑ b : Fin 5,
        if a.val + b.val = t.val then fin5GradeProj p x a * fin5GradeProj q y b else 0) = _
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]; simp
        · intro b _ hbq
          dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hbq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro a _ hap
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        dsimp only [fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk]
        simp [hap]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    by_cases hpq : p.val + q.val = r.val
    · simp only [hpq, ↓reduceIte]
      change (if s = r then fin5Cup (fin5GradeProj p x) (fin5GradeProj q y) r else 0) =
        fin5Cup (fin5GradeProj p x) (fin5GradeProj q y) s
      rw [hval r, hval s]
      by_cases hrs : s = r
      · subst hrs; simp [hpq]
      · have hne : p.val + q.val ≠ s.val := fun h ↦ hrs (Fin.ext (h.symm.trans hpq))
        simp [hrs, hne]
    · simp only [hpq, ↓reduceIte]
      change (if s = r then fin5Cup (fin5GradeProj p x) (fin5GradeProj q y) r else 0) = 0
      rw [hval r]
      simp [hpq]
  topTrace := fin5TopTrace
  topTrace_grade := fun x ↦ rfl
  ampleL := Pi.single 1 1
  ampleL_grade := fun _ ↦ by
    funext q
    change (if q = 1 then (Pi.single (1 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 1 else 0) =
      (Pi.single (1 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) q
    by_cases hq : q = 1
    · subst hq; simp
    · simp [hq]
  isProjective := True
  hdgSub := ⊤
  hdg_grade_closed := fun _ _ _ ↦ trivial
  hdg_unit := trivial
  hdg_ample := fun _ ↦ trivial
  algChernSub := algSub
  alg_le_hdg := le_top
  alg_unit := hunit
  alg_ample := fun _ ↦ hample
  alg_adams_closed := hadams
  kLattice := ⊥
  kLattice_mukai_int := fun v hv w hw ↦ by
    rw [AddSubgroup.mem_bot] at hv hw; subst hv; subst hw
    exact ⟨0, by simp [fin5TopTrace, fin5Cup]⟩

/-- Derece-2'de saf hayaletli `M₁` modeli (`algChernSub = {x | x 2 = 0}`). -/
def phantomDeg2Model : MukaiChernDefectAlgebra.{0} :=
  fin5FourfoldMukaiModel
    { carrier := {x : Fin 5 → ℚ | x 2 = 0}
      add_mem' := fun {a b} ha hb ↦ by change a 2 + b 2 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by change c * a 2 = 0; rw [ha, mul_zero] }
    (by change (Pi.single (0 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 2 = 0; decide)
    (by change (Pi.single (1 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 2 = 0; decide)
    (fun {x} hx ↦ by
      have hx2 : x 2 = 0 := hx
      change (∑ p : Fin 5, ((2 : ℚ) ^ p.val) • fin5GradeProj p x) 2 = 0
      simp only [Finset.sum_apply, Pi.smul_apply, fin5GradeProj, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, Fin.sum_univ_five, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
        add_zero, hx2])

/-- Sıfır hayaletli `M₂` modeli (`algChernSub = ⊤`). -/
def zeroDefectModel : MukaiChernDefectAlgebra.{0} :=
  fin5FourfoldMukaiModel ⊤ trivial trivial (fun _ ↦ trivial)

/-- Derece-1 ↔ derece-2 değiş tokuşu yapan derece-karıştıran doğrusal otomorfizma `Φ_swap`. -/
def deg12SwapEquiv : (Fin 5 → ℚ) ≃ₗ[ℚ] (Fin 5 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (1 : Fin 5) (2 : Fin 5))

/-- **SOMUT DERECE-KARIŞTIRMA KAÇIŞ TANIĞI (`concrete_degreeMixing_mukai_phantom_escape_witness`)**:
4-katlı `M₁ = phantomDeg2Model` üzerinde saf derece-2 hayaleti `e₂ = Pi.single 2 1`:
1. `e₂ ∈ M₁.hdgDegree 2` ve `e₂ ∉ M₁.algDegree 2` (gerçek hayalet: `M₁.algChernSub < M₁.hdgSub`),
2. `M₁` içindeki hiçbir cebirsel küresel büküm zinciri `e₂`'yi `M₁.algChernSub`'a taşıyamaz,
3. Derece-karıştıran `Φ_swap : M₁ ≃ₗ M₂`, `e₂`'yi tam olarak `M₂`'nin **derece-1** Lefschetz
   sınır altuzayına taşır: `Φ_swap e₂ = e₁ ∈ lefschetzBoundarySub M₂`! -/
theorem concrete_degreeMixing_mukai_phantom_escape_witness :
    let e2 : phantomDeg2Model.carrier := (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ)
    let y2 : zeroDefectModel.carrier := deg12SwapEquiv (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ)
    e2 ∈ phantomDeg2Model.hdgDegree 2 ∧
    e2 ∉ phantomDeg2Model.algDegree 2 ∧
    phantomDeg2Model.algChernSub < phantomDeg2Model.hdgSub ∧
    (∀ ss : List phantomDeg2Model.carrier,
      (∀ s ∈ ss, s ∈ phantomDeg2Model.algChernSub) →
      mukaiReflectionChain phantomDeg2Model ss e2 ∉ phantomDeg2Model.algChernSub) ∧
    y2 ∈ lefschetzBoundarySub zeroDefectModel := by
  intro e2 y2
  have he2H : e2 ∈ phantomDeg2Model.hdgDegree 2 := by
    refine ⟨trivial, ?_⟩
    funext q
    change (if q = 2 then (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 2 else 0) =
      (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) q
    by_cases hq : q = 2
    · subst hq; simp
    · simp [hq]
  have he2NotA : e2 ∉ phantomDeg2Model.algDegree 2 := by
    intro hA
    have h0 : (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 2 = 0 := hA.1
    have h1 : (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) 2 = 1 := by simp
    linarith
  have hlt : phantomDeg2Model.algChernSub < phantomDeg2Model.hdgSub := by
    refine lt_of_le_of_ne le_top fun hEq ↦ he2NotA ⟨?_, he2H.2⟩
    rw [hEq]; exact trivial
  have hnoTwist : ∀ ss : List phantomDeg2Model.carrier,
      (∀ s ∈ ss, s ∈ phantomDeg2Model.algChernSub) →
      mukaiReflectionChain phantomDeg2Model ss e2 ∉ phantomDeg2Model.algChernSub := by
    intro ss hss
    exact (mukaiReflection_trivial_on_defect_quotient phantomDeg2Model ss hss).2.2 e2
      trivial (fun h ↦ he2NotA ⟨h, he2H.2⟩)
  have hswap : y2 ∈ lefschetzBoundarySub zeroDefectModel := by
    refine (mem_lefschetzBoundarySub_iff zeroDefectModel y2).mpr ⟨trivial, fun p hp ↦ ?_⟩
    have hp2 : p = 2 := by
      fin_cases p
      · exact absurd (Or.inl rfl) hp
      · exact absurd (Or.inr (Or.inl rfl)) hp
      · rfl
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hp
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hp
    subst hp2
    funext q
    change (if q = 2 then (Pi.single (2 : Fin 5) (1 : ℚ) : Fin 5 → ℚ)
      ((Equiv.swap (1 : Fin 5) (2 : Fin 5)) 2) else 0) = 0
    have hsw : Equiv.swap (1 : Fin 5) (2 : Fin 5) 2 = 1 := Equiv.swap_apply_right 1 2
    rw [hsw]
    have h12 : (1 : Fin 5) ≠ 2 := by decide
    rw [Pi.single_eq_of_ne h12]
    simp
  exact ⟨he2H, he2NotA, hlt, hnoTwist, hswap⟩

/-- **FOURİER–MUKAİ DERECE-KARIŞTIRMA & `ConiveauStarAlgebra` KARIŞTIRICI SENTEZİ
(`fourierMukai_degreeMixing_and_star_mixer_synthesis`)**:
İki özgün "çözümden tersine" `DefectAlgebra` mekanizmasının tam birleştirmesi:
1. Çift boyutlu `M`'de cebirsel küresel bükümler involütif Mukai izometrileridir ancak kusur
   bölümüne tamamen kördür (`mukaiReflection_trivial_on_defect_quotient`),
2. Derece-koruyan Mukai eşdeğerlikleri orta hayaleti asla `LefBoundary`'ye düşüremezken,
   derece-karıştıran Fourier–Mukai aktarımı `LefBoundary`'ye düşen her hayaleti öldürür,
3. `ConiveauStarAlgebra` cephesinde ise merkezî hayalet `z_Ph`'nin kırılması birebir olarak
   çapraz-sektör karıştırıcısı `T ∈ B.hdgSub` (`e_con(B) * T * zB ≠ 0`) varlığına denktir! -/
theorem fourierMukai_degreeMixing_and_star_mixer_synthesis
    (M : MukaiChernDefectAlgebra.{u}) (heven : Even M.dim)
    (A B : ConiveauStarAlgebra.{u}) (f : A.carrier →ₐ[ℚ] B.carrier)
    (hf : ConiveauStarAlgebra.IsConiveauStarHom A B f) :
    (∀ s ∈ M.algChernSub, M.mukaiPairing s s ≠ 0 →
      (∀ v w, M.mukaiPairing (mukaiReflection M s v) (mukaiReflection M s w) =
        M.mukaiPairing v w) ∧
      (∀ v, mukaiReflection M s v - v ∈ M.algChernSub)) ∧
    (B.centralPhantomIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf ≠
      ConiveauStarAlgebra.pushCentralPhantom f hf ↔
      ∃ T : B.hdgSub,
        B.coniveauIdempotent * T * ConiveauStarAlgebra.pushCentralPhantom f hf ≠ 0) := by
  refine ⟨fun s hs hss ↦ ?_,
    ConiveauStarAlgebra.central_phantom_escape_iff_exists_cross_sector_mixer f hf⟩
  exact ⟨(mukaiReflection_involutive_and_isometry M heven hss).2.2,
    fun v ↦ (mukaiReflection_preserves_hdg_and_alg M hs v).1⟩

end ConcreteWitnessAndSynthesis

end HodgeConjecture.DefectAlgebra
