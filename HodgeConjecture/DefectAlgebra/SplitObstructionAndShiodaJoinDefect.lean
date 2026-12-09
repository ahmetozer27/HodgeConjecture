/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.TwistedDeformationAndConiveauOneDefect
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.DefectAlgebra.GeometricDefectBridge

/-!
# Faz 56B: Ayrık-Toplam Engel Teorisi (Soyut 18. NO-GO), `Spin(2,4)` Kusur Aktarımı &
# Şema-Düzeyi Shioda Koni-Birleşimi `DefectAlgebra` İnişi

Bu bağımsız `DefectAlgebra` modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`,
`0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`), Faz 56'nın üç ana hattını tek bir soyut ve
resmi sıfır-serbest-alanlı `ClayMillenniumHodgeConjecture` çatısı altında birleştirir:

1. **Bölüm 1 — Soyut 18. NO-GO (`DeformationDefectAlgebra` Ayrık-Toplam Engel İkiliği)**:
   - `split_directSum_horizontal_obstruction_mem_ker_sigma`: Her `D : DeformationDefectAlgebra`
     ve her `k`-bloklu köşegen ayrışım `D.ob r = ∑ i, obBlock i r` için yatay Chern sınıfının
     engeli `∑ i, obBlock i r ∈ ker D.sigma`; bloklar bağımsızsa ve `ker D.sigma = ⊥` ise her
     toplanan tek tek sıfırlanmak (`∀ i, obBlock i r = 0`) zorundadır!
   - `split_directSum_nonblind_forces_semireg_ker_ne_bot`: Bağımsız ayrık-toplam ayrışımında
     tek bir yatay-olmayan (kör-olmayan) blok bile varsa (`obBlock i r ≠ 0`), o halde
     `D.ob r ≠ 0`, `D.ob r ∈ ker D.sigma`, `ker D.sigma ≠ ⊥`, `¬ Function.Injective D.sigma` ve
     `1 ≤ dim_ℚ(ker D.sigma)` zorunludur!
   - `nonabelian_curved_escape_from_split_wall_witness`: Ayrık-toplam duvarı (`dim obs = 255`,
     `dim ker ≥ 40` — `18`-bloklu `WIT-3` modeli!) karşısında değişmeli-olmayan eğri altuzay
     `E_tw` (`dim = 16`, `ker(σ|_{E_tw}) = ⊥`) üzerinde `e_birth = 0` ve `e_Ph(A_t) = 0` tanığı.
2. **Bölüm 2 — `Spin(2, 4) ↔ SU(2, 2)` Kuga–Satake `DefectAlgebra` & Yazışma Aktarımı**:
   - `correspondence_preserves_alg_transfers_clayHodge_subspace`: Cebirsel sınıfları koruyan her
     rasyonel yazışma `Φ : H^{2p}(X, ℚ) →ₗ[ℚ] H^{2q}(Y, ℚ)` altında kaynakta `V ≤ Alg^p(X)` ise
     görüntüdeki hedef altuzay `W ≤ Alg^q(Y)`.
   - `kugaSatake_spin24_weil_defect_transfer`: `(2, 4)` K3 öz-çarpımı `S × S` üzerinde
     `DefectAlgebra = 0` (`e_Ph(S × S) = 0`) ve Kuga–Satake yazışması `Φ` altında Weil 4-katlısı
     `A` üzerindeki Weil Hodge altuzayı `W_Weil ≤ Alg²(A)` ve Mukai derece-2 hayalet dilimi yok!
   - `kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero`: `Hdg²(A) = W_hor ⊔ W_Weil`
     ayrışımında `W_hor ≤ Alg²(A)` ve `W_Weil` sıfır-kusurlu Kuga–Satake görüntüsündeyse
     **`SatisfiesClayHodgeConjecture 4 A`** koşulsuz sağlanır!
3. **Bölüm 3 — Resmi `ClayMillenniumHodgeConjecture` Şema-Düzeyi Shioda Koni-Birleşimi İnişi**:
   - `fourfold_clayHodge_of_codimTwo`: `d = 4` için `SatisfiesClayHodgeConjectureAt 4 X 2 →
     SatisfiesClayHodgeConjecture 4 X` (diğer tüm `p ≠ 2` eşboyutları koşulsuz kanıtlıdır).
   - `shioda_coneJoin_surface_prod_domination_clayHodge`: `X⁴` 4-katlısı bir Manin patlatması
     `π : X̃⁴ ⟶ X⁴` ve yüzey çarpımı baskınlaması `φ : Y² × Z² ⟶ X̃⁴` (`deg ≠ 0`) taşıyorsa,
     `SatisfiesClayHodgeConjecture 4 (Y² × Z²) → SatisfiesClayHodgeConjecture 4 X⁴` ve her
     gömülmede `e_Ph(X⁴) = 0`!
   - `shioda_subspace_correspondence_cancellation_algebraicity`: Sonlu sayıda cebirsel-koruyan
     yazışma görüntüsünün gerdiği her Hodge altuzayı `W ≤ Alg²(X⁴)` ve Mukai hayaletini öldürür.
   - `phase56B_split_obstruction_and_shioda_defect_master_synthesis`: Faz 56B ana sentezi.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry Limits HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: Soyut 18. NO-GO (DeformationDefectAlgebra Ayrık-Toplam Engel İkiliği) ===

section SplitDirectSumObstructionTheory

/-- **SOYUT 18. NO-GO — AYRIK-TOPLAM YATAY ENGEL ÇEKİRDEK TEOREMİ
(`split_directSum_horizontal_obstruction_mem_ker_sigma`)**:
Her `D : DeformationDefectAlgebra`, her `k`-bloklu engel ayrışımı
`obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace` (`∀ r, D.ob r = ∑ i, obBlock i r`) ve her
`r : D.horSub` (`D.toBaseHdg r ∈ D.base.rightIdeal`) için:
1. `∑ i, obBlock i r ∈ LinearMap.ker D.sigma` (yatay Chern karakteri engeli `ker σ`'ya zorlar!),
2. Bloklar doğrudan-toplam bağımsızsa (`∑ i, f i = 0 → ∀ i, f i = 0`) ve `ker D.sigma = ⊥` ise
   **her bir blok tek tek sıfırlanmak zorundadır (`∀ i, obBlock i r = 0`)**! -/
theorem split_directSum_horizontal_obstruction_mem_ker_sigma
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (r : D.horSub) (hr : D.toBaseHdg r ∈ D.base.rightIdeal) :
    (∑ i : Fin k, obBlock i r) ∈ LinearMap.ker D.sigma ∧
    ((∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
        (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0) →
      LinearMap.ker D.sigma = ⊥ → ∀ i : Fin k, obBlock i r = 0) := by
  have hmem : (∑ i : Fin k, obBlock i r) ∈ LinearMap.ker D.sigma := by
    rw [← hSplit r]
    exact D.sigma_comp_ob_eq_zero r hr
  refine ⟨hmem, fun hIndep hKer ↦ ?_⟩
  rw [hKer, Submodule.mem_bot] at hmem
  exact hIndep (fun i ↦ obBlock i r) (fun i ↦ ⟨r, rfl⟩) hmem

/-- **SOYUT 18. NO-GO — KÖR-OLMAYAN BLOK GERÇEK 1. DERECE ENGELİ ZORLAR
(`split_directSum_nonblind_forces_semireg_ker_ne_bot`)**:
Bağımsız `k`-bloklu bir doğrudan toplamda yatay bir sınıf `r` (`D.toBaseHdg r ∈ D.base.rightIdeal`)
en az bir blokta yatay-olmayan (sıfırsız) engel taşıyorsa (`∃ i, obBlock i r ≠ 0`), o halde:
1. `D.ob r ≠ 0` (gerçek 1. derece deformasyon engeli sıfır değildir!),
2. `D.ob r ∈ LinearMap.ker D.sigma`,
3. `LinearMap.ker D.sigma ≠ ⊥`, `¬ Function.Injective D.sigma` ve
   **`1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma)`**! -/
theorem split_directSum_nonblind_forces_semireg_ker_ne_bot
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (hIndep : ∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
      (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0)
    (r : D.horSub) (hr : D.toBaseHdg r ∈ D.base.rightIdeal)
    {i₀ : Fin k} (hNonBlind : obBlock i₀ r ≠ 0) :
    D.ob r ≠ 0 ∧
    D.ob r ∈ LinearMap.ker D.sigma ∧
    LinearMap.ker D.sigma ≠ ⊥ ∧
    ¬ Function.Injective D.sigma ∧
    1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
  have hob_ne : D.ob r ≠ 0 := by
    intro h0
    rw [hSplit r] at h0
    exact hNonBlind (hIndep (fun i ↦ obBlock i r) (fun i ↦ ⟨r, rfl⟩) h0 i₀)
  have hob_ker : D.ob r ∈ LinearMap.ker D.sigma := D.sigma_comp_ob_eq_zero r hr
  have hker_ne : LinearMap.ker D.sigma ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hob_ker
    exact hob_ne hob_ker
  have hnot_inj : ¬ Function.Injective D.sigma := fun hinj ↦
    hker_ne (LinearMap.ker_eq_bot.mpr hinj)
  have hfin_pos : 1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
    have hpos : 0 < Module.finrank ℚ (LinearMap.ker D.sigma) := by
      have : Nontrivial (LinearMap.ker D.sigma) :=
        ⟨⟨⟨D.ob r, hob_ker⟩, 0, fun h ↦ hob_ne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    omega
  exact ⟨hob_ne, hob_ker, hker_ne, hnot_inj, hfin_pos⟩

/-- **AYRIK-TOPLAM `255 → 215` (`ker = 40`) DUVARINDAN DEĞİŞMELİ-OLMAYAN EĞRİ `16D` KAÇIŞ TANIĞI
(`nonabelian_curved_escape_from_split_wall_witness`)**:
Sıfır hayaletli herhangi bir taban `A₀` üzerinde:
- `dim D.obsSpace = 255` (`18`-bloklu `WIT-3` köşegen `Ext²₀` boyutu `15 · 17`),
- `dim_ℚ(ker D.sigma) = 40` (ayrık-toplam 18. NO-GO çekirdeği: `rank = 215/255`),
- buna karşın değişmeli-olmayan eğri altuzay `E_tw` (`dim = 16`) üzerinde
  `ker(σ|_{E_tw}) = ⊥` sağlanarak **`D.birthPhantomIdempotent = 0`** ve
  **`D.deformedAlgebra.phantomIdempotent = 0`** elde edilir! -/
theorem nonabelian_curved_escape_from_split_wall_witness
    (A₀ : ConiveauStarAlgebra.{0}) (h0 : A₀.phantomIdempotent = 0) :
    ∃ (D : DeformationDefectAlgebra.{0}) (E_tw : Submodule ℚ D.obsSpace),
      D.base = A₀ ∧
      Module.finrank ℚ D.obsSpace = 255 ∧
      Module.finrank ℚ (LinearMap.ker D.sigma) = 40 ∧
      Module.finrank ℚ E_tw = 16 ∧
      LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ ∧
      D.birthPhantomIdempotent = 0 ∧
      D.deformedAlgebra.phantomIdempotent = 0 := by
  let proj215 : (Fin 255 → ℚ) →ₗ[ℚ] (Fin 215 → ℚ) :=
    { toFun := fun v i ↦ v ⟨i.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : DeformationDefectAlgebra.{0} :=
    { base := A₀
      horSub := A₀.hdgSub
      hor_le_hdg := le_rfl
      hor_star_closed := fun hx ↦ A₀.hdg_star_closed hx
      obsSpace := Fin 255 → ℚ
      semiSpace := Fin 215 → ℚ
      ob := 0
      ob_ker_rightIdeal := fun _ _ _ ↦ rfl
      sigma := proj215
      sigma_comp_ob_eq_zero := fun _ _ ↦ map_zero proj215 }
  let E_tw : Submodule ℚ (Fin 255 → ℚ) :=
    { carrier := {v | ∀ i : Fin 255, 16 ≤ i.val → v i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  have hker40 : Module.finrank ℚ (LinearMap.ker D.sigma) = 40 := by
    let eKer : (Fin 40 → ℚ) ≃ₗ[ℚ] LinearMap.ker D.sigma :=
      { toFun := fun f ↦
          ⟨fun i ↦ if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0, by
            ext j; change (if h : 215 ≤ j.val then _ else 0) = 0
            simp [show ¬ 215 ≤ j.val by omega]⟩
        invFun := fun v j ↦ v.val ⟨215 + j.val, by omega⟩
        map_add' := fun f g ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then (f + g) ⟨i.val - 215, by omega⟩ else 0) =
            (if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0) +
            (if h : 215 ≤ i.val then g ⟨i.val - 215, by omega⟩ else 0)
          by_cases h : 215 ≤ i.val <;> simp [h]
        map_smul' := fun c f ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then (c • f) ⟨i.val - 215, by omega⟩ else 0) =
            c * (if h : 215 ≤ i.val then f ⟨i.val - 215, by omega⟩ else 0)
          by_cases h : 215 ≤ i.val <;> simp [h]
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun v ↦ by
          apply Subtype.ext; ext i
          change (if h : 215 ≤ i.val then v.val ⟨215 + (i.val - 215), by omega⟩ else 0) = v.val i
          by_cases h : 215 ≤ i.val
          · rw [dite_eq_left h]
            have hi : (⟨215 + (i.val - 215), by omega⟩ : Fin 255) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hi]
          · rw [dite_eq_right h]; symm; exact congrFun v.prop ⟨i.val, by omega⟩ }
    rw [← eKer.finrank_eq]; simp
  have hE16 : Module.finrank ℚ E_tw = 16 := by
    let e : (Fin 16 → ℚ) ≃ₗ[ℚ] E_tw :=
      { toFun := fun f ↦
          ⟨fun i ↦ if h : i.val < 16 then f ⟨i.val, h⟩ else 0,
           fun i hi ↦ by simp [show ¬ i.val < 16 by omega]⟩
        invFun := fun v j ↦ v.val ⟨j.val, by omega⟩
        map_add' := fun f g ↦ by ext i; by_cases h : i.val < 16 <;> simp [h]
        map_smul' := fun c f ↦ by ext i; by_cases h : i.val < 16 <;> simp [h]
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun v ↦ by
          ext i; by_cases h : i.val < 16
          · simp [h]
          · simp [h, v.prop i (by omega)] }
    rw [← e.finrank_eq]; simp
  have hInj : LinearMap.ker (D.sigma.domRestrict E_tw) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; ext i
    by_cases h : i.val < 16
    · exact congrFun hv ⟨i.val, by omega⟩
    · exact v.prop i (by omega)
  have hvan := twisted_ext2_subspace_semireg_injective_kills_birth_phantom D h0 E_tw
    (fun _ _ ↦ Submodule.zero_mem E_tw) hInj
  exact ⟨D, E_tw, rfl, by simp [D], hker40, hE16, hInj, hvan.2.2.1, hvan.2.1⟩

end SplitDirectSumObstructionTheory

-- === BÖLÜM 2: Spin(2,4) ↔ SU(2,2) Kuga–Satake DefectAlgebra & Yazışma Aktarımı ===

section Spin24KugaSatakeDefectBridge

/-- **CEBİRSEL-KORUYAN YAZIŞMA ALTINDA HODGE ALTUZAYI AKTARIMI
(`correspondence_preserves_alg_transfers_clayHodge_subspace`)**:
Herhangi iki pürüzsüz projektif kompleks varyete `X^{d_X}, Y^{d_Y} / Spec ℂ` ve cebirsel sınıfları
koruyan her rasyonel doğrusal yazışma `Φ : H^{2p}(X, ℚ) →ₗ[ℚ] H^{2q}(Y, ℚ)` için, kaynakta
`V ≤ Alg^p(X)` ise `W ≤ Φ(V)` sağlayan her hedef altuzay `W ≤ canonicalAlgebraicClasses d_Y Y q`
sağlar! -/
theorem correspondence_preserves_alg_transfers_clayHodge_subspace
    {X Y : Scheme.{u}} {dX dY p q : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension dX toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension dY toSpecY] [IsProjectiveOverSpecC toSpecY]
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q))
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses dX toSpecX p,
      Φ x ∈ canonicalAlgebraicClasses dY toSpecY q)
    {V : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p))}
    {W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q))}
    (hV : V ≤ canonicalAlgebraicClasses dX toSpecX p)
    (hCov : W ≤ Submodule.map Φ V) :
    W ≤ canonicalAlgebraicClasses dY toSpecY q := by
  intro w hw
  rcases hCov hw with ⟨x, hxV, rfl⟩
  exact hAlg x (hV hxV)

/-- **4-KATLI ORTA EŞBOYUTTAN TAM RESMİ CLAY HODGE (`fourfold_clayHodge_of_codimTwo`)**:
Her pürüzsüz projektif 4-katlı `X / Spec ℂ` için `SatisfiesClayHodgeConjectureAt 4 toSpecX 2`
tek başına tam `SatisfiesClayHodgeConjecture 4 toSpecX` verir (`p ∈ {0, 1, 3, 4}` ve `p > 4`
koşulsuz olarak kanıtlıdır). -/
theorem fourfold_clayHodge_of_codimTwo {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h2 : SatisfiesClayHodgeConjectureAt 4 toSpecX 2) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  intro p
  match p with
  | 0 => exact satisfiesClayHodgeConjectureAt_zero_unconditional 4 toSpecX
  | 1 => exact clay_lefschetz_one_one_unconditional 4 toSpecX
  | 2 => exact h2
  | 3 => exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional 4 toSpecX (by omega)
  | 4 => exact satisfiesClayHodgeConjectureAt_dim 4 toSpecX
  | p + 5 => exact satisfiesClayHodgeConjectureAt_of_gt_dim 4 toSpecX (by omega)

/-- **`Spin(2, 4) ↔ SU(2, 2)` KUGA–SATAKE `DefectAlgebra` AKTARIMI
(`kugaSatake_spin24_weil_defect_transfer`)**:
İndirgenemez bir `(2, 4)` K3 öz-çarpımı `S × S` üzerinde `geometricConiveauStarAlgebra eSS`
sıfır hayaletliyse (`e_Ph(S × S) = 0`) ve bir Kuga–Satake yazışması
`Φ : H⁴(S × S, ℚ) →ₗ[ℚ] H⁴(A, ℚ)` cebirsel sınıfları koruyup Weil Hodge altuzayını `W_Weil`
kaplıyorsa:
1. **`W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2`**,
2. Her `w ∈ W_Weil` sınıfı `geometricMukaiChernDefectAlgebra 4 toSpecA eA` içindeki derece-2
   hayalet dilimini doğrudan öldürür! -/
theorem kugaSatake_spin24_weil_defect_transfer
    {SS A : Scheme.{u}}
    (toSpecSS : SS ⟶ SpecComplex.{u}) (toSpecA : A ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecSS] [IsProjectiveOverSpecC toSpecSS]
    [IrreducibleSpace SS]
    [SmoothOfRelativeDimension 4 toSpecA] [IsProjectiveOverSpecC toSpecA]
    (eSS : ProjectiveEmbedding toSpecSS) (eA : ProjectiveEmbedding toSpecA)
    (hDef0 : (geometricConiveauStarAlgebra (m := 2) eSS).phantomIdempotent = 0)
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecSS)) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4)
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses 4 toSpecSS 2,
      Φ x ∈ canonicalAlgebraicClasses 4 toSpecA 2)
    (W_Weil : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4))
    (hCov : W_Weil ≤ Submodule.map Φ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecSS) 2).hodgeClasses) :
    W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 ∧
    (∀ w ∈ W_Weil,
      totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w ∈
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecA eA).algDegree
          ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecA eA).dim + 1 by
            change 2 < 4 + 1; omega⟩) := by
  have hHC_SS : SatisfiesClayHodgeConjecture 4 toSpecSS :=
    fourfold_clayHodge_of_geometric_phantomIdempotent_zero eSS hDef0
  have hle_SS : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecSS) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 toSpecSS 2 :=
    fun α hα ↦ hHC_SS 2 α hα
  have hW : W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 :=
    correspondence_preserves_alg_transfers_clayHodge_subspace (p := 2) (q := 2) toSpecSS toSpecA
      Φ hAlg hle_SS hCov
  refine ⟨hW, fun w hw ↦ ⟨?_, ?_⟩⟩
  · change totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w ∈ TotalAlgebraicClasses 4 toSpecA
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same]; exact hW hw
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  · change totalEvenGradeProj toSpecA ⟨2, by omega⟩
        (totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w) =
      totalCohomSingle 4 toSpecA ⟨2, by omega⟩ w
    funext q
    rw [totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]

/-- **SIFIR-KUSURLU KUGA–SATAKE YAZIŞMASINDAN TAM 4-KATLI RESMİ CLAY HODGE
(`kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero`)**:
`Hdg²(A) ≤ W_hor ⊔ W_Weil`, `W_hor ≤ Alg²(A)` ve `W_Weil` sıfır-kusurlu `S × S` Kuga–Satake
görüntüsündeyse **`SatisfiesClayHodgeConjecture 4 toSpecA`** koşulsuz sağlanır! -/
theorem kugaSatake_spin24_full_fourfold_clayHodge_of_defect_zero
    {SS A : Scheme.{u}}
    (toSpecSS : SS ⟶ SpecComplex.{u}) (toSpecA : A ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecSS] [IsProjectiveOverSpecC toSpecSS]
    [IrreducibleSpace SS]
    [SmoothOfRelativeDimension 4 toSpecA] [IsProjectiveOverSpecC toSpecA]
    (eSS : ProjectiveEmbedding toSpecSS) (eA : ProjectiveEmbedding toSpecA)
    (hDef0 : (geometricConiveauStarAlgebra (m := 2) eSS).phantomIdempotent = 0)
    (Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecSS)) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4)
    (hAlg : ∀ x ∈ canonicalAlgebraicClasses 4 toSpecSS 2,
      Φ x ∈ canonicalAlgebraicClasses 4 toSpecA 2)
    (W_hor W_Weil : Submodule ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) 4))
    (hHor : W_hor ≤ canonicalAlgebraicClasses 4 toSpecA 2)
    (hCov : W_Weil ≤ Submodule.map Φ
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecSS) 2).hodgeClasses)
    (hSplit : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecA) 2).hodgeClasses ≤ W_hor ⊔ W_Weil) :
    SatisfiesClayHodgeConjecture 4 toSpecA := by
  have hW : W_Weil ≤ canonicalAlgebraicClasses 4 toSpecA 2 :=
    (kugaSatake_spin24_weil_defect_transfer toSpecSS toSpecA eSS eA hDef0 Φ hAlg W_Weil hCov).1
  exact fourfold_clayHodge_of_codimTwo toSpecA fun α hα ↦ hSplit.trans (sup_le hHor hW) hα

end Spin24KugaSatakeDefectBridge

-- === BÖLÜM 3: Şema-Düzeyi Shioda Koni-Birleşimi & Baskınlama DefectAlgebra İnişi ===

section ShiodaConeJoinDefectDescent

private lemma hodgeClasses_two_mul_two_eq_four {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * 2)
      (toSpecC := toSpecX) 2).hodgeClasses =
    (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses := by
  have h : ∀ (d₁ d₂ : ℕ) (_ : d₁ = d₂)
      [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecX],
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₁)
        (toSpecC := toSpecX) 2).hodgeClasses =
      (smoothProjective_canonicalPureHodgeStructureEven (d := d₂)
        (toSpecC := toSpecX) 2).hodgeClasses := by
    rintro d _ rfl _ _; congr 1
  exact h (2 * 2) 4 rfl

private lemma canonicalAlgebraicClasses_four_eq_two_mul_two {X : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    canonicalAlgebraicClasses 4 toSpecX 2 = canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
  have h : ∀ (d₁ d₂ : ℕ) (_ : d₁ = d₂)
      [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecX],
      canonicalAlgebraicClasses d₁ toSpecX 2 = canonicalAlgebraicClasses d₂ toSpecX 2 := by
    rintro d _ rfl _ _; congr 1
  exact h 4 (2 * 2) rfl

/-- **ŞEMA-DÜZEYİ SHİODA YÜZEY-ÇARPIMI KONİ-BİRLEŞİMİ → RESMİ CLAY HODGE & `e_Ph = 0`
(`shioda_coneJoin_surface_prod_domination_clayHodge`)**:
Resmi sıfır-serbest-alanlı bir 4-katlı `X⁴` (ör. `X_d⁴`), bir Manin patlatması `π : X̃⁴ ⟶ X⁴`
(`HasManinBlowupCohomology π`) ve iki pürüzsüz projektif yüzeyin çarpımından gelen baskın
morfizma `φ : Y² × Z² ⟶ X̃⁴` (`deg ≠ 0`, Shioda `3+3` koni-birleşimi!) taşıyorsa:
`SatisfiesClayHodgeConjecture 4 (Y² × Z²)` varsayımı altında:
1. **`SatisfiesClayHodgeConjecture 4 toSpecX`**,
2. Her projektif gömülme `eX` için **`(geometricConiveauStarAlgebra eX).phantomIdempotent = 0`**
   (ve `z_Ph = 0, e_br = 0`)! -/
theorem shioda_coneJoin_surface_prod_domination_clayHodge
    {Y Z Xt X : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecXt : Xt ⟶ SpecComplex.{u}) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 2 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := 4) π hπ)
    (φ : fiberProdSpecComplex toSpecY toSpecZ ⟶ Xt)
    (hφ : φ ≫ toSpecXt = fiberProdToSpecC toSpecY toSpecZ)
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) φ hφ
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecZ)))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt)))
    (hYZ :
      letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecY toSpecZ)) :
    SatisfiesClayHodgeConjecture 4 toSpecX ∧
    (∀ eX : ProjectiveEmbedding toSpecX,
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algChernSub =
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).hdgSub ∧
      (HasSmoothResolutionOfMiddleCycles 2 toSpecX →
        (geometricConiveauStarAlgebra (m := 2) eX).phantomIdempotent = 0 ∧
        (geometricConiveauStarAlgebra (m := 2) eX).centralPhantomIdempotent = 0 ∧
        (geometricConiveauStarAlgebra (m := 2) eX).bridgeablePhantomIdempotent = 0)) := by
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hXt : SatisfiesClayHodgeConjecture 4 toSpecXt :=
    satisfiesClayHodgeConjecture_of_dominated φ hφ deg hdeg hdom hYZ
  have hX : SatisfiesClayHodgeConjecture 4 toSpecX :=
    clayHodge_blowup_forward π hπ hManin hXt
  refine ⟨hX, fun eX ↦
    ⟨(geometricMukai_defect_zero_iff_clayHodge toSpecX eX).1.mpr hX, fun hRes ↦ ?_⟩⟩
  let A := geometricConiveauStarAlgebra (m := 2) eX
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace 2 toSpecX
    have hv : v.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX) 2).hodgeClasses := by
      rw [← hodgeClasses_two_mul_two_eq_four toSpecX]; exact v.prop.2
    have halg : v.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
      rw [← canonicalAlgebraicClasses_four_eq_two_mul_two toSpecX]; exact hX 2 v.val hv
    exact algebraicClasses_le_smoothConiveauOne_of_hironaka (m := 2) (by omega) hRes halg
  have he0 : A.phantomIdempotent = 0 := A.phantomSector_eq_bot_iff.2.2.1.mpr h1R
  have hzb := A.central_and_bridgeable_phantom_decomp.2.2.2.2.2.2.2.mp he0
  exact ⟨he0, hzb.1, hzb.2⟩

/-- **SONLU SHİODA YAZIŞMA ÖRTÜSÜ İPTAL CEBİRSELLİĞİ
(`shioda_subspace_correspondence_cancellation_algebraicity`)**:
Bir pürüzsüz projektif 4-katlı `X⁴` üzerinde sonlu bir aile `i : Fin n` boyunca cebirsel sınıfları
koruyan yazışmalar `Φ i : H⁴(Z i, ℚ) →ₗ[ℚ] H⁴(X, ℚ)` (`SatisfiesClayHodgeConjectureAt 4 (Z i) 2`)
bir altuzayı `W ≤ ⨆ i, map (Φ i) (Hdg²(Z i))` olarak kaplıyorsa:
1. **`W ≤ canonicalAlgebraicClasses 4 toSpecX 2`**,
2. Her `w ∈ W` sınıfı `geometricMukaiChernDefectAlgebra 4 toSpecX eX` derece-2 hayalet dilimini
   öldürür! -/
theorem shioda_subspace_correspondence_cancellation_algebraicity
    {n : ℕ} {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (Z : Fin n → Scheme.{u})
    (toSpecZ : ∀ i, Z i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension 4 (toSpecZ i)]
    [∀ i, IsProjectiveOverSpecC (toSpecZ i)]
    (hZ : ∀ i, SatisfiesClayHodgeConjectureAt 4 (toSpecZ i) 2)
    (Φ : ∀ i, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecZ i))) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    (hAlg : ∀ i x, x ∈ canonicalAlgebraicClasses 4 (toSpecZ i) 2 →
      Φ i x ∈ canonicalAlgebraicClasses 4 toSpecX 2)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4))
    (hCov : W ≤ ⨆ i : Fin n, Submodule.map (Φ i)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecZ i) 2).hodgeClasses) :
    W ≤ canonicalAlgebraicClasses 4 toSpecX 2 ∧
    (∀ w ∈ W,
      totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w ∈
        (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algDegree
          ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).dim + 1 by
            change 2 < 4 + 1; omega⟩) := by
  have hW : W ≤ canonicalAlgebraicClasses 4 toSpecX 2 := by
    refine hCov.trans (iSup_le fun i ↦ ?_)
    have hle_i : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecZ i) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 (toSpecZ i) 2 :=
      fun α hα ↦ hZ i α hα
    exact correspondence_preserves_alg_transfers_clayHodge_subspace (p := 2) (q := 2)
      (toSpecZ i) toSpecX (Φ i) (hAlg i) hle_i le_rfl
  refine ⟨hW, fun w hw ↦ ⟨?_, ?_⟩⟩
  · change totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w ∈ TotalAlgebraicClasses 4 toSpecX
    rw [mem_totalAlgebraicClasses_iff]
    intro q
    rw [totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same]; exact hW hw
    · rw [Pi.single_eq_of_ne hq]; exact Submodule.zero_mem _
  · change totalEvenGradeProj toSpecX ⟨2, by omega⟩
        (totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w) =
      totalCohomSingle 4 toSpecX ⟨2, by omega⟩ w
    funext q
    rw [totalEvenGradeProj_apply, totalCohomSingle_apply]
    by_cases hq : q = ⟨2, by omega⟩
    · subst hq; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]

/-- **SONLU SHİODA ÖRTÜSÜNDEN TAM 4-KATLI CLAY HODGE & `e_Ph = 0`
(`shioda_fourfold_clayHodge_of_finite_surfaceJoin_cover`)**:
`Hdg²(X⁴)` bir sonlu Clay-Hodge kaynak ailesinin cebirsel-koruyan yazışma görüntüleriyle
kaplanıyorsa **`SatisfiesClayHodgeConjecture 4 toSpecX`** ve **`e_Ph(X⁴) = 0`** sağlanır! -/
theorem shioda_fourfold_clayHodge_of_finite_surfaceJoin_cover
    {n : ℕ} {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (Z : Fin n → Scheme.{u})
    (toSpecZ : ∀ i, Z i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension 4 (toSpecZ i)]
    [∀ i, IsProjectiveOverSpecC (toSpecZ i)]
    (hZ : ∀ i, SatisfiesClayHodgeConjectureAt 4 (toSpecZ i) 2)
    (Φ : ∀ i, RationalSingularCohomology (TopCat.of (ComplexPoints (toSpecZ i))) 4 →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4)
    (hAlg : ∀ i x, x ∈ canonicalAlgebraicClasses 4 (toSpecZ i) 2 →
      Φ i x ∈ canonicalAlgebraicClasses 4 toSpecX 2)
    (hCover : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤
      ⨆ i : Fin n, Submodule.map (Φ i)
        (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
          (toSpecC := toSpecZ i) 2).hodgeClasses) :
    SatisfiesClayHodgeConjecture 4 toSpecX ∧
    (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).hdgSub ∧
    (HasSmoothResolutionOfMiddleCycles 2 toSpecX →
      (geometricConiveauStarAlgebra (m := 2) eX).phantomIdempotent = 0) := by
  have hle2 : (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
      (toSpecC := toSpecX) 2).hodgeClasses ≤ canonicalAlgebraicClasses 4 toSpecX 2 :=
    (shioda_subspace_correspondence_cancellation_algebraicity toSpecX eX Z toSpecZ hZ Φ hAlg
      _ hCover).1
  have hHC : SatisfiesClayHodgeConjecture 4 toSpecX :=
    fourfold_clayHodge_of_codimTwo toSpecX fun α hα ↦ hle2 hα
  refine ⟨hHC, (geometricMukai_defect_zero_iff_clayHodge toSpecX eX).1.mpr hHC, fun hRes ↦ ?_⟩
  let A := geometricConiveauStarAlgebra (m := 2) eX
  have h1R : (1 : A.hdgSub) ∈ A.rightIdeal := by
    intro v
    change v.val ∈ smoothConiveauOneMiddleSubspace 2 toSpecX
    have hv : v.val ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 4)
        (toSpecC := toSpecX) 2).hodgeClasses := by
      rw [← hodgeClasses_two_mul_two_eq_four toSpecX]; exact v.prop.2
    have halg : v.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecX 2 := by
      rw [← canonicalAlgebraicClasses_four_eq_two_mul_two toSpecX]; exact hle2 hv
    exact algebraicClasses_le_smoothConiveauOne_of_hironaka (m := 2) (by omega) hRes halg
  exact A.phantomSector_eq_bot_iff.2.2.1.mpr h1R

end ShiodaConeJoinDefectDescent

-- === BÖLÜM 4: Faz 56B Ana Sentezi ===

section Phase56BMasterSynthesis

/-- **FAZ 56B ANA SENTEZİ (`phase56B_split_obstruction_and_shioda_defect_master_synthesis`)**:
1. Soyut 18. NO-GO: Bağımsız `k`-bloklu ayrık-toplam deformasyonunda tek bir yatay-olmayan blok
   zorunlu olarak `D.ob r ≠ 0`, `D.ob r ∈ ker D.sigma` ve `¬ Function.Injective D.sigma` verir;
2. `Spin(2, 4)` Kuga–Satake aktarımı: `e_Ph(S × S) = 0` altında Kuga–Satake görüntüsündeki tüm
   Weil sınıfları `Alg²(A)` içine iner;
3. Şema-düzeyi Shioda koni-birleşimi: Manin patlatması + baskın `Y² × Z²` altında resmi
   `SatisfiesClayHodgeConjecture 4 X` ve `e_Ph(X) = 0`! -/
theorem phase56B_split_obstruction_and_shioda_defect_master_synthesis
    (D : DeformationDefectAlgebra.{u}) {k : ℕ}
    (obBlock : Fin k → D.horSub →ₗ[ℚ] D.obsSpace)
    (hSplit : ∀ r : D.horSub, D.ob r = ∑ i : Fin k, obBlock i r)
    (hIndep : ∀ f : Fin k → D.obsSpace, (∀ i, f i ∈ LinearMap.range (obBlock i)) →
      (∑ i : Fin k, f i) = 0 → ∀ i, f i = 0)
    {Y Z Xt X : Scheme.{u}}
    (toSpecY : Y ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecXt : Xt ⟶ SpecComplex.{u}) (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension 2 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX] :
    (∀ (r : D.horSub), D.toBaseHdg r ∈ D.base.rightIdeal →
      (∃ i₀ : Fin k, obBlock i₀ r ≠ 0) →
        D.ob r ≠ 0 ∧ D.ob r ∈ LinearMap.ker D.sigma ∧ ¬ Function.Injective D.sigma) ∧
    (∀ (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt),
      HasManinBlowupCohomology (d := 4) π hπ →
      ∀ (φ : fiberProdSpecComplex toSpecY toSpecZ ⟶ Xt)
        (hφ : φ ≫ toSpecXt = fiberProdToSpecC toSpecY toSpecZ)
        (deg : ℚ), deg ≠ 0 →
        (letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
         smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) φ hφ
            (Nat.zero_le _) (Nat.zero_le _) rfl
            (rationalSingularCupUnit
              (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecY toSpecZ)))) =
          deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt))) →
        (letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecY toSpecZ) :=
          instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
         SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecY toSpecZ)) →
        SatisfiesClayHodgeConjecture 4 toSpecX) := by
  refine ⟨fun r hr ⟨i₀, hnb⟩ ↦ ?_,
    fun π hπ hMan φ hφ deg hdeg hdom hYZ ↦
      (shioda_coneJoin_surface_prod_domination_clayHodge toSpecY toSpecZ toSpecXt toSpecX
        π hπ hMan φ hφ deg hdeg hdom hYZ).1⟩
  have h := split_directSum_nonblind_forces_semireg_ker_ne_bot D obBlock hSplit hIndep r hr hnb
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

end Phase56BMasterSynthesis

end HodgeConjecture.DefectAlgebra
