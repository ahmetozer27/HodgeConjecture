/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.SylvesterMukaiCapacityAndReciprocalWall

/-!
# Faz 53B: Kuznetsov–K3 Emilim Köprüsü, `ρ ≤ 20` İmza Kapasite Duvarı, Çoklu-K3 SOD Sınırı
# & Doğru-Demeti `exp(D)` Büküm İzometrisi NO-GO Teoremi

Bu bağımsız modül **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 admit`,
`0` özel `axiom`, `0 opaque`), Faz 51B–52B'nin Sylvester–Mukai çerçevesini Kuznetsov–K3 emilimi,
`20`-boyutlu keskin K3 imza duvarı, çoklu-K3 yarı-dik ayrışım (SOD) kapasitesi ve türetilmiş
otomorfizma / doğru-demeti `exp(D)` büküm değişmezliği teoremlerine yükseltir:

1. **Bölüm 1 — Pozitif Cebirsel Hedef Emilimi & Kuznetsov–K3 Resmi Clay Hodge Köprüsü**:
   - `mukai_algebraic_target_absorption_kills_defect`: Cebirsel geri-çekmeli
     (`Φ x ∈ alg₂ → x ∈ alg₁`) `Φ` ile `Φ(W) ≤ M₂.algChernSub` ise `W ≤ M₁.algChernSub`.
   - `mukai_surface_full_algebraic_absorption` & `mukai_semiorthogonal_absorption_kills_defect`:
     `M₂.algChernSub = M₂.hdgSub` olan yüzey/K3 hedefine (veya sonlu SOD ailesine) emilim tüm
     kusuru sıfırlar.
   - `geometricMukai_kuznetsov_surface_absorption_clayHodge`: Resmi Clay Mukai cebirinde
     pürüzsüz projektif yüzey (`d_S = 2`, Lefschetz `(1,1)` ile sıfır-kusurlu!) emilimi
     doğrudan **`SatisfiesClayHodgeConjecture d toSpecX`** verir!
2. **Bölüm 2 — Keskin Kuznetsov–K3 `20`-Boyutlu İmza Duvarı & Çoklu-K3 SOD Sınırı**:
   - `kuznetsov_k3_twenty_dimensional_wall`: K3 Picard sınırı `ρ(S) ≤ 20` altında tek bir K3
     yüzeyine Mukai-izometrik emilen her kesin-pozitif `W` için **`dim_ℚ W ≤ 20`**; dolayısıyla
     `21 ≤ dim_ℚ W` olan hiçbir 4-katlı tek bir K3 bileşeniyle emilemez!
   - `multi_kuznetsov_k3_sod_capacity_bound`: `s.card` adet yüzey/K3 bileşenli SOD ailesi en fazla
     `∑_{i ∈ s} ρ(S_i) ≤ 20 * s.card` boyutlu kesin-pozitif hayalet emebilir!
   - `geometric_kuznetsov_k3_twenty_dim_nogo_wall`: Resmi Clay `geometricMukaiChernDefectAlgebra`
     üzerinde `21 ≤ dim_ℚ W` tek-K3 emilim NO-GO duvarı.
3. **Bölüm 3 — Türetilmiş Otomorfizma Değişmezliği & Doğru-Demeti `exp(D)` Büküm İzometrisi**:
   - `mukai_alg_autoequiv_preserves_defect_finrank`: `hdgSub` ve `algChernSub`'ı koruyan her
     doğrusal eşyapı `Φ : M ≃ₗ[ℚ] M` bölüm kusur boyutunu `dim_ℚ(hdg / alg)` kesin korur ve
     hiçbir hayaleti cebirsel altuzaya taşıyamaz.
   - `mukaiCupPow` & `mukaiChernExp`: Derece-1 `D` için otomatik nilpotentlik (`k > d ⇒ D^k = 0`)
     ve **`mukaiChernExp_mul_neg_eq_unit`**: `exp(D)^∨ = exp(-D)` ile `exp(-D) ⌣ exp(D) = 1`!
   - `mukai_line_bundle_twist_isometry_and_prim_id`: Doğru-demeti bükümü `T_D(x) = exp(D) ⌣ x`
     tersinir bir **Mukai izometrisidir**, `algChernSub`-kararlıdır ve `D ⌣ x = 0` olan her ilkel
     sınıf üzerinde **`T_D(x) = x`** özdeşliğidir (ilkel hayaletleri asla kıpırdatamaz!).
   - `kuznetsov_k3_capacity_and_twist_master_synthesis`: Faz 53B ana sentezi.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: Pozitif Cebirsel Hedef Emilimi & Kuznetsov–K3 Clay Hodge Köprüsü ===

section KuznetsovAlgebraicAbsorption

/-- **POZİTİF CEBİRSEL HEDEF EMİLİMİ (`mukai_algebraic_target_absorption_kills_defect`)**:
Cebirsel geri-çekme özelliğine sahip (`∀ x, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub`) herhangi
bir doğrusal gönderim `Φ : M₁ → M₂`, bir `W ≤ M₁.carrier` altuzayını `M₂.algChernSub` içine
gönderiyorsa **`W ≤ M₁.algChernSub`** (yani `W` üzerindeki kusur tamamen sıfırlanır!). -/
theorem mukai_algebraic_target_absorption_kills_defect
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hRetract : ∀ x : M₁.carrier, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub)
    (W : Submodule ℚ M₁.carrier)
    (hMap : Submodule.map Φ W ≤ M₂.algChernSub) :
    W ≤ M₁.algChernSub ∧
    (∀ p : Fin (M₁.dim + 1), W ⊓ M₁.hdgDegree p ≤ M₁.algDegree p) := by
  have hW : W ≤ M₁.algChernSub := fun x hx ↦
    hRetract x (hMap (Submodule.mem_map_of_mem hx))
  refine ⟨hW, fun p x hx ↦ ⟨hW hx.1, hx.2.2⟩⟩

/-- **SIFIR-KUSURLU YÜZEY / K3 HEDEFİNE EMİLİM (`mukai_surface_full_algebraic_absorption`)**:
Hedef `M₂` koşulsuz sıfır kusurlu ise (`M₂.algChernSub = M₂.hdgSub`, örn. Lefschetz `(1,1)` ile
her pürüzsüz projektif yüzey veya K3 yüzeyi!), `Φ(W) ≤ M₂.hdgSub` ve cebirsel geri-çekme doğrudan
**`W ≤ M₁.algChernSub`** sonucunu verir! -/
theorem mukai_surface_full_algebraic_absorption
    (M₁ M₂ : MukaiChernDefectAlgebra.{u})
    (hZero₂ : M₂.algChernSub = M₂.hdgSub)
    (Φ : M₁.carrier →ₗ[ℚ] M₂.carrier)
    (hRetract : ∀ x : M₁.carrier, Φ x ∈ M₂.algChernSub → x ∈ M₁.algChernSub)
    (W : Submodule ℚ M₁.carrier)
    (hMap : Submodule.map Φ W ≤ M₂.hdgSub) :
    W ≤ M₁.algChernSub := by
  rw [← hZero₂] at hMap
  exact (mukai_algebraic_target_absorption_kills_defect M₁ M₂ Φ hRetract W hMap).1

/-- **SONLU YARI-DİK AYRIŞIM (SOD) EMİLİMİ KUSURU SIFIRLAR
(`mukai_semiorthogonal_absorption_kills_defect`)**:
Sonlu bir `{Φ_i : M₁ → M_i}_{i ∈ s}` ailesi her `W_i` altuzayını cebirsel geri-çekmeyle
`M_i.algChernSub` içine emiyor ve `M₁.hdgSub ≤ M₁.algChernSub ⊔ ⨆ i ∈ s, W_i` ise
**`M₁.algChernSub = M₁.hdgSub`**! -/
theorem mukai_semiorthogonal_absorption_kills_defect {ι : Type*}
    (s : Finset ι) (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hRetract : ∀ i ∈ s, ∀ x : M₁.carrier, Φ i x ∈ (M i).algChernSub → x ∈ M₁.algChernSub)
    (W : ι → Submodule ℚ M₁.carrier)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (W i) ≤ (M i).algChernSub)
    (hCover : M₁.hdgSub ≤ M₁.algChernSub ⊔ ⨆ i ∈ s, W i) :
    M₁.algChernSub = M₁.hdgSub := by
  apply le_antisymm M₁.alg_le_hdg
  refine le_trans hCover (sup_le le_rfl (iSup₂_le fun i hi ↦ ?_))
  exact (mukai_algebraic_target_absorption_kills_defect M₁ (M i) (Φ i)
    (hRetract i hi) (W i) (hMap i hi)).1

/-- **RESMİ CLAY KUZNETSOV–YÜZEY EMİLİM KÖPRÜSÜ
(`geometricMukai_kuznetsov_surface_absorption_clayHodge`)**:
Her düzgün kompleks projektif `d`-katlı `X / Spec ℂ` ve pürüzsüz projektif yüzey `S² / Spec ℂ`
(örn. bir K3 yüzeyi!) için: `S` üzerinde `geometricMukaiChernDefectAlgebra` koşulsuz sıfır
kusurludur (`d_S = 2 ≤ 3`). Dolayısıyla `TotalHodgeClasses d X` uzayının cebirsel-olmayan kısmı
bir `W` altuzayı üzerinden cebirsel geri-çekmeli `Φ : TotalEven X → TotalEven S` ile
`TotalHodgeClasses 2 S` içine emiliyorsa **`SatisfiesClayHodgeConjecture d toSpecX`** koşulsuz
olarak kanıtlanır! -/
theorem geometricMukai_kuznetsov_surface_absorption_clayHodge
    {X S : Scheme.{u}} {d : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS)
    (Φ : TotalEvenRationalCohomology d toSpecX →ₗ[ℚ] TotalEvenRationalCohomology 2 toSpecS)
    (hRetract : ∀ x : TotalEvenRationalCohomology d toSpecX,
      Φ x ∈ TotalAlgebraicClasses 2 toSpecS → x ∈ TotalAlgebraicClasses d toSpecX)
    (W : Submodule ℚ (TotalEvenRationalCohomology d toSpecX))
    (hMap : Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS)
    (hCover : TotalHodgeClasses d toSpecX ≤ TotalAlgebraicClasses d toSpecX ⊔ W) :
    SatisfiesClayHodgeConjecture d toSpecX := by
  have hS0 : (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgSub :=
    (geometricMukai_defect_zero_iff_clayHodge (d := 2) toSpecS eS).2.2 (by omega)
  have hW_alg : W ≤ (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).algChernSub :=
    mukai_surface_full_algebraic_absorption
      (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX)
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS)
      hS0 Φ hRetract W hMap
  have hEq : (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).hdgSub :=
    le_antisymm (geometricMukaiChernDefectAlgebra (d := d) toSpecX eX).alg_le_hdg
      (le_trans hCover (sup_le le_rfl hW_alg))
  exact (geometricMukai_defect_zero_iff_clayHodge (d := d) toSpecX eX).1.mp hEq

end KuznetsovAlgebraicAbsorption

-- === BÖLÜM 2: Keskin Kuznetsov–K3 20-Boyutlu İmza Duvarı & Çoklu-K3 SOD Sınırı ===

section KuznetsovK3CapacityWall

/-- **KESKİN KUZNETSOV–K3 `20`-BOYUTLU İMZA KAPASİTE DUVARI
(`kuznetsov_k3_twenty_dimensional_wall`)**:
`dim = 2`, `dim H⁰ = dim H⁴ = 1`, Hodge İndeksli `(pt, H)` ve K3 Picard sınırı `ρ(S) ≤ 20`
sağlayan her yüzey `M_S` hedefinde, kesin-pozitif `W ≤ M₁.carrier` altuzayını `M_S.hdgSub` içine
gönderen her Mukai izometrisi `Φ : M₁ → M_S` için:
1. **`Module.finrank ℚ W ≤ Module.finrank ℚ (M_S.hdgDegree 1) ≤ 20`**,
2. Özelde **`21 ≤ Module.finrank ℚ W`** olan hiçbir kesin-pozitif orta Hodge altuzayı (örn. düzgün
   kuintik/sekstik 4-katlılar veya yüksek dereceli Fermat 4-katlıları!) tek bir K3 bileşeniyle
   Mukai-izometrik olarak emilemez! -/
theorem kuznetsov_k3_twenty_dimensional_wall
    (M₁ M_S : MukaiChernDefectAlgebra.{u}) (hd₂ : M_S.dim = 2)
    (Φ : M₁.carrier →ₗ[ℚ] M_S.carrier)
    (hIso : ∀ u v : M₁.carrier, M_S.mukaiPairing (Φ u) (Φ v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (hdim0 : Module.finrank ℚ (M_S.hdgDegree ⟨0, by omega⟩) = 1)
    (hdim2 : Module.finrank ℚ (M_S.hdgDegree ⟨2, by omega⟩) = 1)
    (pt H : M_S.carrier)
    (hpt : pt ∈ M_S.hdgDegree ⟨2, by omega⟩)
    (hH : H ∈ M_S.hdgDegree ⟨1, by omega⟩)
    (hpt_tr : M_S.topTrace pt = 1)
    (hH_pos : 0 < M_S.topTrace (M_S.cup H H))
    (hK3 : Module.finrank ℚ (M_S.hdgDegree ⟨1, by omega⟩) ≤ 20) :
    (Submodule.map Φ W ≤ M_S.hdgSub → Module.finrank ℚ W ≤ 20) ∧
    (21 ≤ Module.finrank ℚ W → ¬ Submodule.map Φ W ≤ M_S.hdgSub) := by
  have hle : Submodule.map Φ W ≤ M_S.hdgSub → Module.finrank ℚ W ≤ 20 := fun hMap ↦ by
    have hρ := fourierMukai_surface_target_dim_le_picard M₁ M_S hd₂ Φ hIso W hWpos hMap
      hdim0 hdim2 pt H hpt hH hpt_tr hH_pos
    omega
  exact ⟨hle, fun h21 hMap ↦ by have := hle hMap; omega⟩

/-- Yardımcı: Sonlu `iSup` altuzayının `finrank`'ı bileşen `finrank` toplamıyla sınırlıdır. -/
private lemma finrank_biSup_le_sum {V : Type u} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℚ V) :
    Module.finrank ℚ ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank ℚ (W i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a t ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ t, W i)
    omega

/-- **ÇOKLU-K3 YARI-DİK AYRIŞIM (SOD) KAPASİTE SINIRI
(`multi_kuznetsov_k3_sod_capacity_bound`)**:
Sonlu `s : Finset ι` ailesindeki her yüzey/K3 bileşeni `M_i` (`dim = 2`) için
`Φ_i(W_i) ≤ M_i.hdgSub` sağlanıyor ve kesin-pozitif `W` altuzayı bu bileşenlerle örtülüyorsa
(`W ≤ ⨆ i ∈ s, W_i`):
1. **`Module.finrank ℚ W ≤ ∑ i ∈ s, Module.finrank ℚ ((M i).hdgDegree 1)`**,
2. Her bileşen K3 ise (`ρ(S_i) ≤ 20`), `Module.finrank ℚ W ≤ 20 * s.card` olur
   (`20 * s.card < dim W` iken `s.card` bileşenli K3 SOD imkânsızdır)! -/
theorem multi_kuznetsov_k3_sod_capacity_bound {ι : Type*}
    (s : Finset ι) (M₁ : MukaiChernDefectAlgebra.{u})
    (M : ι → MukaiChernDefectAlgebra.{u})
    (hd : ∀ i ∈ s, (M i).dim = 2)
    (Φ : ∀ i, M₁.carrier →ₗ[ℚ] (M i).carrier)
    (hIso : ∀ i ∈ s, ∀ u v : M₁.carrier,
      (M i).mukaiPairing (Φ i u) (Φ i v) = M₁.mukaiPairing u v)
    (W : Submodule ℚ M₁.carrier)
    (hWpos : ∀ w ∈ W, w ≠ 0 → 0 < M₁.mukaiPairing w w)
    (Wi : ι → Submodule ℚ M₁.carrier)
    (hWi_le : ∀ i ∈ s, Wi i ≤ W)
    (hCover : W ≤ ⨆ i ∈ s, Wi i)
    (hMap : ∀ i ∈ s, Submodule.map (Φ i) (Wi i) ≤ (M i).hdgSub)
    (hdim0 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨0, by have := hd i hi; omega⟩) = 1)
    (hdim2 : ∀ i (hi : i ∈ s),
      Module.finrank ℚ ((M i).hdgDegree ⟨2, by have := hd i hi; omega⟩) = 1)
    (pt H : ∀ i, (M i).carrier)
    (hpt : ∀ i (hi : i ∈ s), pt i ∈ (M i).hdgDegree ⟨2, by have := hd i hi; omega⟩)
    (hH : ∀ i (hi : i ∈ s), H i ∈ (M i).hdgDegree ⟨1, by have := hd i hi; omega⟩)
    (hpt_tr : ∀ i ∈ s, (M i).topTrace (pt i) = 1)
    (hH_pos : ∀ i ∈ s, 0 < (M i).topTrace ((M i).cup (H i) (H i))) :
    Module.finrank ℚ W ≤
      ∑ i ∈ s.attach,
        Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) ∧
    ((∀ i (hi : i ∈ s),
        Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) ≤ 20) →
      Module.finrank ℚ W ≤ 20 * s.card) := by
  have hW_le_sum : Module.finrank ℚ W ≤ ∑ i ∈ s, Module.finrank ℚ (Wi i) :=
    le_trans (Submodule.finrank_mono hCover) (finrank_biSup_le_sum s Wi)
  have hterm : ∀ i (hi : i ∈ s),
      Module.finrank ℚ (Wi i) ≤
        Module.finrank ℚ ((M i).hdgDegree ⟨1, by have := hd i hi; omega⟩) := by
    intro i hi
    exact fourierMukai_surface_target_dim_le_picard M₁ (M i) (hd i hi) (Φ i) (hIso i hi) (Wi i)
      (fun w hw hw0 ↦ hWpos w (hWi_le i hi hw) hw0) (hMap i hi)
      (hdim0 i hi) (hdim2 i hi) (pt i) (H i) (hpt i hi) (hH i hi) (hpt_tr i hi) (hH_pos i hi)
  have hsum_att : ∑ i ∈ s, Module.finrank ℚ (Wi i) ≤
      ∑ i ∈ s.attach,
        Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) := by
    rw [← Finset.sum_attach s (fun i ↦ Module.finrank ℚ (Wi i))]
    exact Finset.sum_le_sum fun i _ ↦ hterm i.val i.prop
  refine ⟨le_trans hW_le_sum hsum_att, fun hK3 ↦ ?_⟩
  have h20 : ∑ i ∈ s.attach,
      Module.finrank ℚ ((M i.val).hdgDegree ⟨1, by have := hd i.val i.prop; omega⟩) ≤
      ∑ _i ∈ s.attach, 20 := Finset.sum_le_sum fun i _ ↦ hK3 i.val i.prop
  have hcard : ∑ _i ∈ s.attach, 20 = 20 * s.card := by
    rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  exact le_trans (le_trans hW_le_sum hsum_att) (hcard ▸ h20)

/-- **RESMİ CLAY `20`-BOYUTLU KUZNETSOV–K3 NO-GO DUVARI
(`geometric_kuznetsov_k3_twenty_dim_nogo_wall`)**:
Her çift boyutlu düzgün kompleks projektif `2m`-katlı `X / Spec ℂ` ve her pürüzsüz projektif
K3 yüzeyi `S² / Spec ℂ` (`ρ(S) ≤ 20`, `dim H⁰ = dim H⁴ = 1`, `pt, H`) için, Mukai izometrisi
`Φ : TotalEven(X) → TotalEven(S)` altında `21 ≤ dim_ℚ W` boyutlu hiçbir kesin-pozitif altuzay
`W` (örneğin `21 ≤ dim PrimHdg^m(X)` olan 4-katlılar!) `TotalHodgeClasses 2 S` içine emilemez! -/
theorem geometric_kuznetsov_k3_twenty_dim_nogo_wall
    {X S : Scheme.{u}} {m : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS)
    (Φ : TotalEvenRationalCohomology (2 * m) toSpecX →ₗ[ℚ] TotalEvenRationalCohomology 2 toSpecS)
    (hIso : ∀ u v,
      (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).mukaiPairing (Φ u) (Φ v) =
      (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX).mukaiPairing u v)
    (hdim0 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨0, by change 0 < 2 + 1; omega⟩) = 1)
    (hdim2 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨2, by change 2 < 2 + 1; omega⟩) = 1)
    (pt H : TotalEvenRationalCohomology 2 toSpecS)
    (hpt : pt ∈ (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
      ⟨2, by change 2 < 2 + 1; omega⟩)
    (hH : H ∈ (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
      ⟨1, by change 1 < 2 + 1; omega⟩)
    (hpt_tr : (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).topTrace pt = 1)
    (hH_pos : 0 < (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).topTrace
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).cup H H))
    (hK3 : Module.finrank ℚ
      ((geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS).hdgDegree
        ⟨1, by change 1 < 2 + 1; omega⟩) ≤ 20)
    (W : Submodule ℚ (TotalEvenRationalCohomology (2 * m) toSpecX))
    (hWpos : ∀ w ∈ W, w ≠ 0 →
      0 < (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX).mukaiPairing w w) :
    (Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS → Module.finrank ℚ W ≤ 20) ∧
    (21 ≤ Module.finrank ℚ W → ¬ Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS) :=
  kuznetsov_k3_twenty_dimensional_wall
    (geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX)
    (geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS)
    rfl Φ hIso W hWpos hdim0 hdim2 pt H hpt hH hpt_tr hH_pos hK3

end KuznetsovK3CapacityWall

-- === BÖLÜM 3: Türetilmiş Otomorfizma Değişmezliği & Doğru-Demeti exp(D) Bükümü ===

section DerivedAutoequivalenceAndLineBundleTwist

/-- **TÜRETİLMİŞ OTOMORFİZMA KUSUR DEĞİŞMEZLİĞİ (`mukai_alg_autoequiv_preserves_defect_finrank`)**:
`M.hdgSub` ve `M.algChernSub` altuzaylarını koruyan her doğrusal eşyapı `Φ : M ≃ₗ[ℚ] M`
(örneğin cebirsel çekirdekli herhangi bir türetilmiş otomorfizma `Φ_P : D^b(X) ≃ D^b(X)`!):
1. Bölüm kusur boyutunu `Module.finrank ℚ (M.hdgSub ⧸ M.algChernSub.comap M.hdgSub.subtype)`
   ve fark boyutunu `dim_ℚ(hdg) - dim_ℚ(alg)` korur,
2. Hiçbir hayalet sınıfı (`x ∈ hdg \ alg`) cebirsel altuzaya taşıyamaz (`Φ x ∈ hdg ∧ Φ x ∉ alg`)! -/
theorem mukai_alg_autoequiv_preserves_defect_finrank
    (M : MukaiChernDefectAlgebra.{u})
    (Φ : M.carrier ≃ₗ[ℚ] M.carrier)
    (hHdg : Submodule.map Φ.toLinearMap M.hdgSub = M.hdgSub)
    (hAlg : Submodule.map Φ.toLinearMap M.algChernSub = M.algChernSub) :
    (∀ x : M.carrier, x ∈ M.hdgSub ↔ Φ x ∈ M.hdgSub) ∧
    (∀ x : M.carrier, x ∈ M.algChernSub ↔ Φ x ∈ M.algChernSub) ∧
    (∀ x : M.carrier, x ∈ M.hdgSub → x ∉ M.algChernSub →
      Φ x ∈ M.hdgSub ∧ Φ x ∉ M.algChernSub) ∧
    (Module.finrank ℚ (Submodule.map Φ.toLinearMap M.hdgSub) -
       Module.finrank ℚ (Submodule.map Φ.toLinearMap M.algChernSub) =
       Module.finrank ℚ M.hdgSub - Module.finrank ℚ M.algChernSub) := by
  have hmem : ∀ (S : Submodule ℚ M.carrier), Submodule.map Φ.toLinearMap S = S →
      ∀ x : M.carrier, x ∈ S ↔ Φ x ∈ S := by
    intro S hS x
    constructor
    · intro hx; rw [← hS]; exact Submodule.mem_map_of_mem hx
    · intro hfx; rw [← hS] at hfx
      rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
      exact (Φ.injective hyx) ▸ hy
  have h1 := hmem M.hdgSub hHdg
  have h2 := hmem M.algChernSub hAlg
  refine ⟨h1, h2, fun x hx hna ↦ ⟨(h1 x).mp hx, fun hfa ↦ hna ((h2 x).mpr hfa)⟩, ?_⟩
  rw [hHdg, hAlg]

/-- `MukaiChernDefectAlgebra` içinde bir `D : M.carrier` elemanının tekrarlı cup kuvveti:
`mukaiCupPow M D 0 = M.unit`, `mukaiCupPow M D (k + 1) = M.cup D (mukaiCupPow M D k)`. -/
def mukaiCupPow (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) : ℕ → M.carrier
  | 0 => M.unit
  | k + 1 => M.cup D (mukaiCupPow M D k)

lemma mukaiCupPow_add (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) (a b : ℕ) :
    M.cup (mukaiCupPow M D a) (mukaiCupPow M D b) = mukaiCupPow M D (a + b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]; exact M.cup_unit_left _
  | succ k ih =>
    rw [Nat.succ_add]
    change M.cup (M.cup D (mukaiCupPow M D k)) (mukaiCupPow M D b) =
      M.cup D (mukaiCupPow M D (k + b))
    rw [M.cup_assoc, ih]

lemma mukaiCupPow_neg (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) (k : ℕ) :
    mukaiCupPow M (-D) k = ((-1 : ℚ) ^ k) • mukaiCupPow M D k := by
  induction k with
  | zero => simp [mukaiCupPow]
  | succ m ih =>
    change M.cup (-D) (mukaiCupPow M (-D) m) = ((-1 : ℚ) ^ (m + 1)) • M.cup D (mukaiCupPow M D m)
    rw [ih, map_neg, LinearMap.neg_apply, map_smul, pow_succ]
    rw [show (-1 : ℚ) ^ m * (-1) = -((-1 : ℚ) ^ m) by ring, neg_smul]

/-- Yardımcı: Saf derece-1 `D` (`gradeProj 1 D = D`) için `D^k` tam derece `k`'dadır ve
`k > M.dim` için **otomatik olarak sıfırdır** (`D^{d+1} = 0`)! -/
lemma mukaiCupPow_grade_and_nilpotent (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    ∀ k : ℕ,
      (∀ hk : k < M.dim + 1, M.gradeProj ⟨k, hk⟩ (mukaiCupPow M D k) = mukaiCupPow M D k) ∧
      (M.dim < k → mukaiCupPow M D k = 0) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ ↦ M.gradeProj_unit, fun h ↦ by omega⟩
  | succ m ih =>
    constructor
    · intro hlt
      have hm_lt : m < M.dim + 1 := by omega
      have hgm := ih.1 hm_lt
      change M.gradeProj ⟨m + 1, hlt⟩ (M.cup D (mukaiCupPow M D m)) =
        M.cup D (mukaiCupPow M D m)
      have hlhs : M.gradeProj ⟨m + 1, hlt⟩ (M.cup D (mukaiCupPow M D m)) =
          M.gradeProj ⟨m + 1, hlt⟩
            (M.cup (M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D)
                   (M.gradeProj ⟨m, hm_lt⟩ (mukaiCupPow M D m))) := by
        rw [hD, hgm]
      rw [hlhs, M.gradeProj_cup ⟨1, Nat.lt_succ_of_le h1⟩ ⟨m, hm_lt⟩ ⟨m + 1, hlt⟩]
      simp [hD, hgm, Nat.add_comm]
    · intro hgt
      by_cases hm : M.dim < m
      · change M.cup D (mukaiCupPow M D m) = 0
        rw [ih.2 hm, map_zero]
      · have hmeq : m = M.dim := by omega
        have hm_lt : m < M.dim + 1 := by omega
        have hgm := ih.1 hm_lt
        rw [← M.gradeProj_sum (mukaiCupPow M D (m + 1))]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        change M.gradeProj r (M.cup D (mukaiCupPow M D m)) = 0
        have hlhs : M.gradeProj r (M.cup D (mukaiCupPow M D m)) =
            M.gradeProj r
              (M.cup (M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D)
                     (M.gradeProj ⟨m, hm_lt⟩ (mukaiCupPow M D m))) := by
          rw [hD, hgm]
        rw [hlhs, M.gradeProj_cup ⟨1, Nat.lt_succ_of_le h1⟩ ⟨m, hm_lt⟩ r]
        have hr : 1 + m ≠ r.val := by have := r.isLt; omega
        simp [hr]

lemma mukaiDual_mukaiCupPow (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) (k : ℕ) :
    M.mukaiDual (mukaiCupPow M D k) = mukaiCupPow M (-D) k := by
  by_cases hk : k < M.dim + 1
  · have hgk := (mukaiCupPow_grade_and_nilpotent M h1 hD k).1 hk
    rw [mukaiCupPow_neg]
    dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [hgk]
    · intro p _ hpk
      rw [← hgk, M.gradeProj_ortho hpk, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hgt : M.dim < k := by omega
    have hz : mukaiCupPow M D k = 0 := (mukaiCupPow_grade_and_nilpotent M h1 hD k).2 hgt
    rw [mukaiCupPow_neg, hz, map_zero, smul_zero]

/-- Derece-1 `D` sınıfının kesilmiş Chern üstel karakteri:
`exp(D) := ∑_{k=0}^{M.dim} (1 / k!) • D^k`. -/
def mukaiChernExp (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) : M.carrier :=
  ∑ k ∈ Finset.range (M.dim + 1), ((k.factorial : ℚ)⁻¹) • mukaiCupPow M D k

/-- Yardımcı: Klasik binom iptal özdeşliği `∑_{a+b=n} (-1)^a / (a! b!) = if n = 0 then 1 else 0`. -/
private lemma alternating_inv_factorial_antidiag_sum (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹ =
      if n = 0 then 1 else 0 := by
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hbin : ∑ p ∈ Finset.antidiagonal n,
      ((n.choose p.1 : ℚ) * (-1 : ℚ) ^ p.1 * (1 : ℚ) ^ p.2) = ((-1 : ℚ) + 1) ^ n := by
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (n.choose a : ℚ) * (-1 : ℚ) ^ a * (1 : ℚ) ^ b)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹ =
        (n.factorial : ℚ)⁻¹ * ((n.choose p.1 : ℚ) * (-1 : ℚ) ^ p.1 * (1 : ℚ) ^ p.2) := by
    intro p hp
    have hab : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hle : p.1 ≤ n := by omega
    have hsub : n - p.1 = p.2 := by omega
    have hch : (n.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) =
        (n.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hnat
      exact_mod_cast hnat
    have ha_ne : (p.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
    have hb_ne : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
    rw [one_pow, mul_one]
    field_simp [hfact_ne, ha_ne, hb_ne]
    nlinarith [hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbin]
  cases n with
  | zero => norm_num
  | succ m =>
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), mul_zero,
      Nat.succ_ne_zero, ↓reduceIte]

/-- **CHERN ÜSTEL TERSİNLİK & MUKAİ İKİLİK ÖZDEŞLİĞİ (`mukaiChernExp_mul_neg_eq_unit`)**:
`1 ≤ M.dim` ve `D ∈ M.gradeProj 1` için:
1. **`M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D)`**,
2. **`M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D) = M.unit`**! -/
theorem mukaiChernExp_mul_neg_eq_unit (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D) ∧
    M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D) = M.unit := by
  have hdual : M.mukaiDual (mukaiChernExp M D) = mukaiChernExp M (-D) := by
    dsimp only [mukaiChernExp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, mukaiDual_mukaiCupPow M h1 hD k]
  refine ⟨hdual, ?_⟩
  dsimp only [mukaiChernExp]
  have hmap_left : M.cup (∑ a ∈ Finset.range (M.dim + 1), ((a.factorial : ℚ)⁻¹) •
      mukaiCupPow M (-D) a)
      (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) =
      ∑ a ∈ Finset.range (M.dim + 1),
        M.cup (((a.factorial : ℚ)⁻¹) • mukaiCupPow M (-D) a)
          (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) := by
    rw [map_sum M.cup, LinearMap.sum_apply]
  rw [hmap_left]
  have hinner : ∀ a ∈ Finset.range (M.dim + 1),
      M.cup (((a.factorial : ℚ)⁻¹) • mukaiCupPow M (-D) a)
        (∑ b ∈ Finset.range (M.dim + 1), ((b.factorial : ℚ)⁻¹) • mukaiCupPow M D b) =
      ∑ b ∈ Finset.range (M.dim + 1),
        (((a.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ a) * (b.factorial : ℚ)⁻¹) •
          mukaiCupPow M D (a + b) := by
    intro a _
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, mukaiCupPow_neg, map_smul, LinearMap.smul_apply, mukaiCupPow_add]
    rw [smul_smul, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hinner]
  -- Toplamı `n = a + b` diyagonallerine ayır (`n > M.dim` iken `D^n = 0`!):
  have hsplit : (∑ a ∈ Finset.range (M.dim + 1), ∑ b ∈ Finset.range (M.dim + 1),
      (((a.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ a) * (b.factorial : ℚ)⁻¹) • mukaiCupPow M D (a + b)) =
      ∑ n ∈ Finset.range (M.dim + 1),
        (∑ p ∈ Finset.antidiagonal n,
          ((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹) •
          mukaiCupPow M D n := by
    rw [← Finset.sum_product']
    let S := Finset.range (M.dim + 1) ×ˢ Finset.range (M.dim + 1)
    let f : ℕ × ℕ → M.carrier := fun p ↦
      (((p.1.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.1) * (p.2.factorial : ℚ)⁻¹) •
        mukaiCupPow M D (p.1 + p.2)
    have hzero : ∀ p ∈ S, p.1 + p.2 ∉ Finset.range (M.dim + 1) → f p = 0 := by
      intro p _ hp
      simp only [Finset.mem_range, not_lt] at hp
      dsimp only [f]
      rw [(mukaiCupPow_grade_and_nilpotent M h1 hD (p.1 + p.2)).2 (by omega), smul_zero]
    have hfilt : ∑ p ∈ S, f p =
        ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1)), f p := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1))]
      have h0 : ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ∉ Finset.range (M.dim + 1)), f p = 0 :=
        Finset.sum_eq_zero fun p hp ↦
          hzero p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      rw [h0, add_zero]
    rw [hfilt]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1)))
      (t := Finset.range (M.dim + 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) f
    rw [← hfiber]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_smul]
    have hset : (S.filter (fun p ↦ p.1 + p.2 ∈ Finset.range (M.dim + 1))).filter
        (fun p ↦ p.1 + p.2 = n) = Finset.antidiagonal n := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal, S]
      have hn_lt : n < M.dim + 1 := Finset.mem_range.mp hn
      constructor
      · intro h; exact h.2
      · intro hab; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, hab⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hab : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    dsimp only [f]; rw [hab]
  rw [hsplit]
  rw [Finset.sum_eq_single 0]
  · rw [alternating_inv_factorial_antidiag_sum 0]
    simp [mukaiCupPow]
  · intro n _ hn0
    rw [alternating_inv_factorial_antidiag_sum n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      zero_smul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M.dim)) h0

/-- Doğru-demeti bükümü doğrusal operatörü: `T_D(x) := exp(D) ⌣ x`. -/
def mukaiLineBundleTwist (M : MukaiChernDefectAlgebra.{u}) (D : M.carrier) :
    M.carrier →ₗ[ℚ] M.carrier :=
  M.cup (mukaiChernExp M D)

/-- **DOĞRU-DEMETİ `exp(D)` BÜKÜMÜ İZOMETRİSİ & İLKEL ORTA ÖZDEŞLİK NO-GO TEOREMİ
(`mukai_line_bundle_twist_isometry_and_prim_id`)**:
`1 ≤ M.dim` ve saf derece-1 `D` (`gradeProj 1 D = D`) için `T_D(x) = exp(D) ⌣ x`:
1. **Tersinirdir**: `T_{-D}(T_D(x)) = x` ve `T_D(T_{-D}(x)) = x`,
2. **Kesin Mukai izometrisidir**: `∀ x y, ⟨T_D x, T_D y⟩_Mukai = ⟨x, y⟩_Mukai`,
3. **Cebirsel kararlıdır**: `cup` çarpımı `algChernSub`'ı koruyorsa ve `D ∈ algChernSub` ise
   `∀ x, x ∈ algChernSub ↔ T_D x ∈ algChernSub` (hiçbir hayaleti cebirsel yapamaz!),
4. **İlkel özdeşlik NO-GO**: `M.cup D x = 0` sağlayan her ilkel sınıf (özelde `D = c • ampleL` ve
   `ampleL ⌣ x = 0`!) üzerinde **`T_D(x) = x`** — doğru-demeti bükümleri hiçbir ilkel orta hayaleti
   kıpırdatamaz! -/
theorem mukai_line_bundle_twist_isometry_and_prim_id
    (M : MukaiChernDefectAlgebra.{u}) (h1 : 1 ≤ M.dim)
    {D : M.carrier} (hD : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ D = D) :
    (∀ x : M.carrier, mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) = x ∧
      mukaiLineBundleTwist M D (mukaiLineBundleTwist M (-D) x) = x) ∧
    (∀ x y : M.carrier, M.mukaiPairing (mukaiLineBundleTwist M D x)
      (mukaiLineBundleTwist M D y) = M.mukaiPairing x y) ∧
    ((∀ a ∈ M.algChernSub, ∀ b ∈ M.algChernSub, M.cup a b ∈ M.algChernSub) →
      D ∈ M.algChernSub →
      ∀ x : M.carrier, x ∈ M.algChernSub ↔ mukaiLineBundleTwist M D x ∈ M.algChernSub) ∧
    (∀ x : M.carrier, M.cup D x = 0 → mukaiLineBundleTwist M D x = x) := by
  have hDneg : M.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (-D) = -D := by rw [map_neg, hD]
  have hexp := mukaiChernExp_mul_neg_eq_unit M h1 hD
  have hexp_neg := mukaiChernExp_mul_neg_eq_unit M h1 hDneg
  have hinv : ∀ x : M.carrier,
      mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) = x ∧
      mukaiLineBundleTwist M D (mukaiLineBundleTwist M (-D) x) = x := by
    intro x
    dsimp only [mukaiLineBundleTwist]
    constructor
    · rw [← M.cup_assoc, hexp.2, M.cup_unit_left]
    · rw [← M.cup_assoc, M.cup_comm (mukaiChernExp M D) (mukaiChernExp M (-D)), hexp.2,
        M.cup_unit_left]
  -- Yardımcı: `mukaiDual (cup a b) = cup (mukaiDual a) (mukaiDual b)`!
  have hdual_cup : ∀ a b : M.carrier,
      M.mukaiDual (M.cup a b) = M.cup (M.mukaiDual a) (M.mukaiDual b) := by
    intro a b
    have hgrade_mul : ∀ (p q : Fin (M.dim + 1)),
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
        have hsum0 : (∑ r : Fin (M.dim + 1),
            ((-1 : ℚ) ^ r.val) •
              (if p.val + q.val = r.val then M.cup (M.gradeProj p a) (M.gradeProj q b) else 0)) =
            0 := Finset.sum_eq_zero fun r _ ↦ by simp [h0 r]
        have hcup0 : M.cup (M.gradeProj p a) (M.gradeProj q b) = 0 := by
          rw [← M.gradeProj_sum (M.cup (M.gradeProj p a) (M.gradeProj q b))]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [M.gradeProj_cup p q r]; simp [h0 r]
        rw [hsum0, map_smul, map_smul, LinearMap.smul_apply, hcup0, smul_zero, smul_zero]
    have hsplit_lhs : M.mukaiDual (M.cup a b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.mukaiDual (M.cup (M.gradeProj p a) (M.gradeProj q b)) := by
      conv_lhs => rw [← M.gradeProj_sum a, ← M.gradeProj_sum b]
      have h1 : M.cup (∑ p : Fin (M.dim + 1), M.gradeProj p a)
          (∑ q : Fin (M.dim + 1), M.gradeProj q b) =
          ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
            M.cup (M.gradeProj p a) (M.gradeProj q b) := by
        rw [map_sum M.cup, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    have hsplit_rhs : M.cup (M.mukaiDual a) (M.mukaiDual b) =
        ∑ p : Fin (M.dim + 1), ∑ q : Fin (M.dim + 1),
          M.cup (((-1 : ℚ) ^ p.val) • M.gradeProj p a)
                (((-1 : ℚ) ^ q.val) • M.gradeProj q b) := by
      dsimp only [MukaiChernDefectAlgebra.mukaiDual, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum M.cup, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ map_sum _ _ _
    rw [hsplit_lhs, hsplit_rhs]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hgrade_mul p q
  have hiso : ∀ x y : M.carrier,
      M.mukaiPairing (mukaiLineBundleTwist M D x) (mukaiLineBundleTwist M D y) =
        M.mukaiPairing x y := by
    intro x y
    dsimp only [MukaiChernDefectAlgebra.mukaiPairing, mukaiLineBundleTwist]
    rw [hdual_cup, hexp.1]
    have hrearr : M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x))
        (M.cup (mukaiChernExp M D) y) = M.cup (M.mukaiDual x) y := by
      calc M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x)) (M.cup (mukaiChernExp M D) y)
          = M.cup (M.cup (M.cup (mukaiChernExp M (-D)) (M.mukaiDual x)) (mukaiChernExp M D)) y :=
              (M.cup_assoc _ _ _).symm
        _ = M.cup (M.cup (mukaiChernExp M (-D)) (M.cup (M.mukaiDual x) (mukaiChernExp M D))) y :=
              congrArg (fun z ↦ M.cup z y) (M.cup_assoc _ _ _)
        _ = M.cup (M.cup (mukaiChernExp M (-D)) (M.cup (mukaiChernExp M D) (M.mukaiDual x))) y :=
              congrArg (fun z ↦ M.cup (M.cup (mukaiChernExp M (-D)) z) y)
                (M.cup_comm (M.mukaiDual x) (mukaiChernExp M D))
        _ = M.cup (M.cup (M.cup (mukaiChernExp M (-D)) (mukaiChernExp M D)) (M.mukaiDual x)) y :=
              congrArg (fun z ↦ M.cup z y) (M.cup_assoc _ _ _).symm
        _ = M.cup (M.mukaiDual x) y := by rw [hexp.2, M.cup_unit_left]
    rw [hrearr]
  have halg : (∀ a ∈ M.algChernSub, ∀ b ∈ M.algChernSub, M.cup a b ∈ M.algChernSub) →
      D ∈ M.algChernSub →
      ∀ x : M.carrier, x ∈ M.algChernSub ↔ mukaiLineBundleTwist M D x ∈ M.algChernSub := by
    intro hcup hDa
    have hpow_alg : ∀ (E : M.carrier), E ∈ M.algChernSub → ∀ k : ℕ,
        mukaiCupPow M E k ∈ M.algChernSub := by
      intro E hE k
      induction k with
      | zero => exact M.alg_unit
      | succ m ih => exact hcup E hE _ ih
    have hexp_alg : ∀ (E : M.carrier), E ∈ M.algChernSub → mukaiChernExp M E ∈ M.algChernSub := by
      intro E hE
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hpow_alg E hE k)
    intro x
    constructor
    · intro hx; exact hcup _ (hexp_alg D hDa) x hx
    · intro htx
      have hback : mukaiLineBundleTwist M (-D) (mukaiLineBundleTwist M D x) ∈ M.algChernSub :=
        hcup _ (hexp_alg (-D) (Submodule.neg_mem _ hDa)) _ htx
      rwa [(hinv x).1] at hback
  have hprim : ∀ x : M.carrier, M.cup D x = 0 → mukaiLineBundleTwist M D x = x := by
    intro x hDx
    dsimp only [mukaiLineBundleTwist, mukaiChernExp]
    rw [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp [mukaiCupPow, M.cup_unit_left]
    · intro k _ hk0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [map_smul, LinearMap.smul_apply]
      change ((Nat.succ m).factorial : ℚ)⁻¹ • M.cup (M.cup D (mukaiCupPow M D m)) x = 0
      rw [M.cup_assoc, M.cup_comm (mukaiCupPow M D m) x, ← M.cup_assoc, hDx,
        M.cup_comm 0, map_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M.dim)) h0
  exact ⟨hinv, hiso, halg, hprim⟩

/-- **FAZ 53B ANA SENTEZİ: KUZNETSOV–K3 KAPASİTE DUVARI, POZİTİF EMİLİM & `exp(D)` BÜKÜMÜ
(`kuznetsov_k3_capacity_and_twist_master_synthesis`)**:
Resmi Clay `geometricMukaiChernDefectAlgebra` üzerinde üç temel sonucu birleştirir:
1. Pozitif Kuznetsov–yüzey emilimi `SatisfiesClayHodgeConjecture d toSpecX` verir,
2. Keskin `20`-boyutlu K3 duvarı: `21 ≤ dim_ℚ W` olan hiçbir kesin-pozitif altuzay tek bir
   K3 bileşenine Mukai-izometrik olarak emilemez,
3. Her `1 ≤ d` projektif `X^d` üzerinde hiperdüzlem bükümü `T_{c · L} = exp(c · ampleL) ⌣ ·`
   tersinir bir Mukai izometrisi olup her ilkel sınıf (`ampleL ⌣ x = 0`) üzerinde özdeşliktir! -/
theorem kuznetsov_k3_capacity_and_twist_master_synthesis
    {X S : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecS : S ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (eX : ProjectiveEmbedding toSpecX) (eS : ProjectiveEmbedding toSpecS) (c : ℚ) :
    let MX := geometricMukaiChernDefectAlgebra (d := 2 * m) toSpecX eX
    let MS := geometricMukaiChernDefectAlgebra (d := 2) toSpecS eS
    -- 1. Pozitif yüzey emilimi → resmi Clay Hodge:
    (∀ (Φ : MX.carrier →ₗ[ℚ] MS.carrier) (W : Submodule ℚ MX.carrier),
      (∀ x, Φ x ∈ TotalAlgebraicClasses 2 toSpecS → x ∈ TotalAlgebraicClasses (2 * m) toSpecX) →
      Submodule.map Φ W ≤ TotalHodgeClasses 2 toSpecS →
      TotalHodgeClasses (2 * m) toSpecX ≤ TotalAlgebraicClasses (2 * m) toSpecX ⊔ W →
      SatisfiesClayHodgeConjecture (2 * m) toSpecX) ∧
    -- 2. Hiperdüzlem bükümü `T_{cL}`: tersinir Mukai izometrisi + ilkel sınıflarda özdeşlik:
    ((∀ x y : MX.carrier,
        MX.mukaiPairing (mukaiLineBundleTwist MX (c • MX.ampleL) x)
          (mukaiLineBundleTwist MX (c • MX.ampleL) y) = MX.mukaiPairing x y) ∧
     (∀ x : MX.carrier, MX.cup MX.ampleL x = 0 →
        mukaiLineBundleTwist MX (c • MX.ampleL) x = x)) := by
  intro MX MS
  have h1 : 1 ≤ MX.dim := by change 1 ≤ 2 * m; omega
  have hD : MX.gradeProj ⟨1, Nat.lt_succ_of_le h1⟩ (c • MX.ampleL) = c • MX.ampleL := by
    rw [map_smul, MX.ampleL_grade h1]
  have htw := mukai_line_bundle_twist_isometry_and_prim_id MX h1 hD
  refine ⟨fun Φ W hRet hMap hCov ↦
    geometricMukai_kuznetsov_surface_absorption_clayHodge toSpecX toSpecS eX eS Φ hRet W hMap hCov,
    htw.2.1, fun x hx ↦ htw.2.2.2 x (by rw [map_smul, LinearMap.smul_apply, hx, smul_zero])⟩

end DerivedAutoequivalenceAndLineBundleTwist

end HodgeConjecture.DefectAlgebra
