/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.DeformationDefectAlgebra
public import HodgeConjecture.DefectAlgebra.MukaiChernDefectAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing
public import HodgeConjecture.Research.EllipticAllPowersAndIsogenousAbelianClayHodge

/-!
# Faz 49C: Birleşik `DeformationMukaiCoupling` — Deformasyon, Mukai–Chern ve Çapraz-Sektör Kısıtları

Bu bağımsız modül **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`, `0 admit`,
`0 axiom`, `0 opaque`), Faz 48'in üç özgün "çözümden tersine `DefectAlgebra`" motorunu
(`DeformationDefectAlgebra` 48A, `MukaiChernDefectAlgebra` 48B, `GeometricBridgeAndKunnethMixing`
48C) ve Faz 47B'nin koşulsuz tüm-boyutlu `E^{2r}` sonucunu tek birleşik engelleme hesabında
birleştirir:

1. **Bölüm 1 — Adams-Dereceli Kaldırma Engeli & Projektif Lefschetz Yetersizliği**:
   - `mukai_phantom_slice_obstructs_all_multidegree_lifts`: Saf `p`-dereceli bir Hodge sınıfı
     `γ ∈ hdgDegree p` cebirsel değilse (`γ ∉ algDegree p`), `p`-bileşeni `γ` olan **HİÇBİR**
     çok-dereceli vektör `v` cebirsel Chern altuzayına (`algChernSub`) giremez.
   - `mukai_strict_defect_iff_exists_phantom_degree`: `algChernSub < hdgSub ↔ ∃ p, algDegree p <
     hdgDegree p`.
   - `mukai_projective_lefschetz_strict_lt_of_defect`: Projektif bir `MukaiChernDefectAlgebra`'da
     kusur varsa (`algChernSub < hdgSub`), Lefschetz kulesi `Span {L^r}` kesinlikle `hdgSub`'dan
     küçüktür.

2. **Bölüm 2 — Deformasyon Doğum Hayaleti × Mukai `χ < 0` × Çapraz-Sektör Karıştırıcı**:
   - `deformation_birth_and_mukai_neg_euler_joint_constraint`: Sıfır-hayaletli özel liften
     (`e_Ph(X₀) = 0`) deformasyon altında bir doğum hayaleti (`e_birth ≠ 0`) doğduğunda,
     EŞZAMANLI olarak hem `1 ≤ dim_ℚ(ker σ)` (yarı-düzenlilik enjektif olamaz) hem de çift-boyutlu
     `MukaiChernDefectAlgebra`'daki her ilkel-pozitif `χ(v,v) < 0` vektöründe çapraz-derece
     bağlaşımı (`∃ p < m, v_p ≠ 0 ∧ v_{2m-p} ≠ 0`) zorunludur!
   - `birthPhantom_central_and_bridgeable_decomp`: `e_Ph(X₀) = 0` altında doğum hayaleti
     `e_birth = z_birth + e_br_birth` olarak dik merkezî ve köprülenebilir bileşenlere ayrılır.
   - `birthPhantom_central_escape_iff_cross_sector_mixer` &
     `birthPhantom_to_bridgeable_iff_cross_sector_mixer`: Merkezî doğum hayaleti `z_birth`'in
     bir genişleme `f : D.deformedAlgebra → B` içinde merkezîlikten çıkması / köprülenebilire
     dönüşmesinin **gerek ve yeter şartı** çapraz-sektör karıştırıcı `m ∈ B` varlığıdır!

3. **Bölüm 3 — Resmi Clay Özel Lifleri `E^{2r}` (`E⁴` ve Weil 6-Katlı Tabanı `B₀ = E⁶`)**:
   - `ellipticPow_even_mukai_and_defectAlgebra_zero`: Her eliptik eğri `E` ve her `r ≥ 1` için
     `E^{2r}` üzerinde HEM `geometricMukaiChernDefectAlgebra` kusuru = 0 HEM DE
     `geometricConiveauStarAlgebra` hayaleti = 0 (koşulsuz!).
   - `ellipticSixfold_specialFiber_deformation_mukai_bridge`: Özel lif `B₀ = E⁶` (`r = 3`) üzerine
     kurulan her `DeformationDefectAlgebra` için `horPhantom = 0`, `e_birth = defPhantom`,
     Peirce hayalet boyutu `≤ dim ker σ` ve enjektif `σ` altında `defPhantom = 0`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: Adams-Dereceli Çok-Dereceli Kaldırma Engeli ===

section AdamsMultidegreeObstruction

/-- **TEK HAYALET DİLİMİ TÜM ÇOK-DERECELİ KALDIRMALARI ENGELLER
(`mukai_phantom_slice_obstructs_all_multidegree_lifts`)**:
Her `M : MukaiChernDefectAlgebra`, her derece `p : Fin (M.dim + 1)` ve her saf `p`-dereceli
Hodge sınıfı `γ ∈ M.hdgDegree p` için:
`γ ∉ M.algDegree p ↔ ∀ v : M.carrier, v ∈ M.algChernSub → M.gradeProj p v ≠ γ`!
Yani tek bir derece-`p` hayaleti, onu `p`-bileşeni olarak içeren *her* çok-dereceli Chern
vektörünü cebirsel altuzaydan dışlar. -/
theorem mukai_phantom_slice_obstructs_all_multidegree_lifts (M : MukaiChernDefectAlgebra.{u})
    (p : Fin (M.dim + 1)) {γ : M.carrier} (hγ : γ ∈ M.hdgDegree p) :
    γ ∉ M.algDegree p ↔ ∀ v : M.carrier, v ∈ M.algChernSub → M.gradeProj p v ≠ γ := by
  have hex := M.adams_vandermonde_degree_extraction.2.1 p γ hγ
  constructor
  · intro hnot v hv hproj
    exact hnot (hex.mpr ⟨v, hv, hproj⟩)
  · intro hall halg
    obtain ⟨v, hv, hproj⟩ := hex.mp halg
    exact hall v hv hproj

/-- **KESİN MUKAİ KUSURU ↔ EN AZ BİR DERECE KUSURU
(`mukai_strict_defect_iff_exists_phantom_degree`)**:
Her `M : MukaiChernDefectAlgebra` için:
`M.algChernSub < M.hdgSub ↔ ∃ p : Fin (M.dim + 1), M.algDegree p < M.hdgDegree p`. -/
theorem mukai_strict_defect_iff_exists_phantom_degree (M : MukaiChernDefectAlgebra.{u}) :
    M.algChernSub < M.hdgSub ↔ ∃ p : Fin (M.dim + 1), M.algDegree p < M.hdgDegree p := by
  have hdeg_le : ∀ p : Fin (M.dim + 1), M.algDegree p ≤ M.hdgDegree p := fun p x hx ↦
    ⟨M.alg_le_hdg hx.1, hx.2⟩
  have heq := M.adams_vandermonde_degree_extraction.2.2
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have halleq : ∀ p : Fin (M.dim + 1), M.algDegree p = M.hdgDegree p := fun p ↦ by
      by_contra hne
      exact hall p (lt_of_le_of_ne (hdeg_le p) hne)
    exact (ne_of_lt hlt) (heq.mpr halleq)
  · rintro ⟨p, hltp⟩
    refine lt_of_le_of_ne M.alg_le_hdg fun hEq ↦ ?_
    exact (ne_of_lt hltp) (heq.mp hEq p)

/-- **PROJEKTİF LEFSCHETZ KULESİ KUSUR ALTINDA KESİN YETERSİZDİR
(`mukai_projective_lefschetz_strict_lt_of_defect`)**:
Projektif (`M.isProjective`) bir `MukaiChernDefectAlgebra`'da `M.algChernSub < M.hdgSub`
ise Lefschetz kulesi `Span {L^r}` kesin olarak `M.hdgSub`'dan küçüktür. -/
theorem mukai_projective_lefschetz_strict_lt_of_defect (M : MukaiChernDefectAlgebra.{u})
    (hProj : M.isProjective)
    (hL : ∀ x ∈ M.algChernSub, M.cup M.ampleL x ∈ M.algChernSub)
    (hdef : M.algChernSub < M.hdgSub) :
    Submodule.span ℚ (Set.range M.lefschetzPow) < M.hdgSub := by
  have hle : Submodule.span ℚ (Set.range M.lefschetzPow) ≤ M.algChernSub := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact (M.lefschetz_tower_le_algChernSub hProj).2.2 hL r
  exact lt_of_le_of_lt hle hdef

end AdamsMultidegreeObstruction

-- === BÖLÜM 2: Deformasyon Doğum Hayaleti × Mukai χ < 0 × Çapraz-Sektör Karıştırıcı ===

section JointDeformationMukaiMixing

/-- **EŞZAMANLI DEFORMASYON + MUKAİ `χ < 0` ÇİFT KISITI
(`deformation_birth_and_mukai_neg_euler_joint_constraint`)**:
Sıfır hayaletli özel lif (`D.base.phantomIdempotent = 0`) üzerinden doğan bir deformasyon hayaleti
(`D.birthPhantomIdempotent ≠ 0`) ile çift-boyutlu (`M.dim = 2 * m`) bir `MukaiChernDefectAlgebra`
üzerinde ilkel orta işaretli negatif-Euler vektörü (`M.mukaiPairing v v < 0`) birlikte bulunduğunda:
1. Yarı-düzenlilik çekirdeği zorunlu olarak sıfırsızdır: `1 ≤ dim_ℚ(ker D.sigma)` ve
   `dim_ℚ(Peirce hayalet bloğu) ≤ dim_ℚ(ker D.sigma)`,
2. `M` üzerinde `v` vektörü zorunlu olarak orta-dışı bir çapraz-derece çiftini
   (`p < m`, `gradeProj p v ≠ 0 ∧ gradeProj (2m - p) v ≠ 0`) eşzamanlı etkinleştirir! -/
theorem deformation_birth_and_mukai_neg_euler_joint_constraint
    (D : DeformationDefectAlgebra.{u}) (h0 : D.base.phantomIdempotent = 0)
    (hbirth : D.birthPhantomIdempotent ≠ 0)
    (M : MukaiChernDefectAlgebra.{u}) {m : ℕ} (hdim : M.dim = 2 * m) (v : M.carrier)
    (hMid : 0 ≤ ((-1 : ℚ) ^ m) *
      M.topTrace (M.cup (M.gradeProj ⟨m, by omega⟩ v) (M.gradeProj ⟨m, by omega⟩ v)))
    (hNeg : M.mukaiPairing v v < 0) :
    1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    (∃ p : Fin (M.dim + 1), p.val < m ∧
      M.gradeProj p v ≠ 0 ∧ M.gradeProj ⟨M.dim - p.val, by omega⟩ v ≠ 0) := by
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hdef_eq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hdef_ne : D.deformedAlgebra.phantomIdempotent ≠ 0 := hdef_eq ▸ hbirth
  have hP_ne_bot : D.deformedAlgebra.phantomSector ≠ ⊥ := fun hbot ↦
    hdef_ne (D.deformedAlgebra.phantomSector_eq_bot_iff.1.mp hbot)
  have hpos_P : 1 ≤ Module.finrank ℚ D.deformedAlgebra.phantomSector := by
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
    have hpos : 0 < Module.finrank ℚ D.deformedAlgebra.phantomSector :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x, hx_mem⟩, fun h ↦ hx_ne (congrArg Subtype.val h)⟩
    omega
  have hcross := M.mukai_evenDim_neg_euler_forces_cross_degree_coupling hdim v hMid hNeg
  exact ⟨by omega, hpeirce, hcross⟩

/-- **DOĞUM HAYALETİNİN DİK MERKEZÎ + KÖPRÜLENEBİLİR AYRIŞIMI
(`birthPhantom_central_and_bridgeable_decomp`)**:
Özel lifte `D.base.phantomIdempotent = 0` olduğunda, doğum hayaleti `e_birth = defPhantom`
deforme cebir `D.deformedAlgebra` içinde dik ve kendine-eşlenik
`z_birth + e_br_birth` (`centralPhantomIdempotent + bridgeablePhantomIdempotent`) olarak ayrışır. -/
theorem birthPhantom_central_and_bridgeable_decomp
    (D : DeformationDefectAlgebra.{u}) (h0 : D.base.phantomIdempotent = 0) :
    let A := D.deformedAlgebra
    D.birthPhantomIdempotent = A.centralPhantomIdempotent + A.bridgeablePhantomIdempotent ∧
    A.centralPhantomIdempotent * A.bridgeablePhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent * A.centralPhantomIdempotent = 0 ∧
    (D.birthPhantomIdempotent = 0 ↔
      A.centralPhantomIdempotent = 0 ∧ A.bridgeablePhantomIdempotent = 0) := by
  intro A
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hdef_eq : D.birthPhantomIdempotent = A.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hdec := A.central_and_bridgeable_phantom_decomp
  rw [hdef_eq]
  exact ⟨hdec.2.2.2.2.1.1, hdec.2.2.1.1, hdec.2.2.1.2, hdec.2.2.2.2.2.2.2⟩

/-- **MERKEZÎ DOĞUM HAYALETİ KAÇIŞI ↔ ÇAPRAZ-SEKTÖR KARIŞTIRICI
(`birthPhantom_central_escape_iff_cross_sector_mixer`)**:
`A := D.deformedAlgebra` cebirinden daha büyük bir `ConiveauStarAlgebra` `B`'ye giden her
yıldız-homomorfizması `f : A → B` için, merkezî doğum hayaleti görüntüsü
`zB := pushCentralPhantom f hf`'nin `B`'nin merkezî hayalet çekirdeğinden kaçmasının
(`z_Ph(B) * zB ≠ zB`) **gerek ve yeter şartı** bir çapraz-sektör karıştırıcısı `T ∈ B.hdgSub`
(`e_con(B) * T * zB ≠ 0`) bulunmasıdır! -/
theorem birthPhantom_central_escape_iff_cross_sector_mixer
    (D : DeformationDefectAlgebra.{u}) (B : ConiveauStarAlgebra.{u})
    (f : D.deformedAlgebra.carrier →ₐ[ℚ] B.carrier)
    (hf : ConiveauStarAlgebra.IsConiveauStarHom D.deformedAlgebra B f) :
    let zB := ConiveauStarAlgebra.pushCentralPhantom f hf
    B.centralPhantomIdempotent * zB ≠ zB ↔
    (∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) :=
  ConiveauStarAlgebra.central_phantom_escape_iff_exists_cross_sector_mixer f hf

/-- **MERKEZÎ DOĞUM HAYALETİNİN KÖPRÜLENEBİLİRE DÖNÜŞÜMÜ ↔ ÇAPRAZ-SEKTÖR KARIŞTIRICI
(`birthPhantom_to_bridgeable_iff_cross_sector_mixer`)**:
`e_con(B) * zB = 0` dikliği altında, merkezî doğum hayaleti görüntüsü `zB`'nin `B`'de
köprülenebilir bileşen kazanmasının (`e_br(B) * zB ≠ 0`) **gerek ve yeter şartı**
çapraz-sektör karıştırıcısı `T ∈ B.hdgSub` (`e_con(B) * T * zB ≠ 0`) varlığıdır! -/
theorem birthPhantom_to_bridgeable_iff_cross_sector_mixer
    (D : DeformationDefectAlgebra.{u}) (B : ConiveauStarAlgebra.{u})
    (f : D.deformedAlgebra.carrier →ₐ[ℚ] B.carrier)
    (hf : ConiveauStarAlgebra.IsConiveauStarHom D.deformedAlgebra B f)
    (hOrtho : B.coniveauIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf = 0) :
    let zB := ConiveauStarAlgebra.pushCentralPhantom f hf
    B.bridgeablePhantomIdempotent * zB ≠ 0 ↔
    (∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) :=
  ConiveauStarAlgebra.central_to_bridgeable_iff_exists_cross_sector_mixer f hf hOrtho

end JointDeformationMukaiMixing

-- === BÖLÜM 3: Resmi Clay Özel Lifleri E^{2r} (E⁴ ve Weil 6-Katlı Tabanı B₀ = E⁶) ===

section EllipticEvenPowerSpecialFiberBase

/-- **KOŞULSUZ TÜM ÇİFT BOYUTLU `E^{2r}` MUKAİ + DEFECTALGEBRA = 0 TABANI
(`ellipticPow_even_mukai_and_defectAlgebra_zero`)**:
Her eliptik eğri `E / Spec ℂ`, her `r ≥ 1` (`d = 2r`, özelde `E⁴` ve Weil 6-katlı özel lifi
`B₀ = E⁶`!) ve her projektif gömülme `e` için:
1. `(geometricMukaiChernDefectAlgebra (ellipticPowToSpecC toSpecE (2 * r)) e).algChernSub = hdgSub`,
2. Her derece `p : Fin (2 * r + 1)` için `algDegree p = hdgDegree p`,
3. `Hdg¹(E × E) ≤ N¹_sm H²(E × E)` altında
   `(geometricConiveauStarAlgebra (m := r) e).phantomIdempotent = 0`! -/
theorem ellipticPow_even_mukai_and_defectAlgebra_zero {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hH1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (r : ℕ) (hr : 1 ≤ r)
    (e : ProjectiveEmbedding (ellipticPowToSpecC toSpecE (2 * r))) :
    let M := geometricMukaiChernDefectAlgebra (d := 2 * r) (ellipticPowToSpecC toSpecE (2 * r)) e
    let A := geometricConiveauStarAlgebra (m := r) e
    M.algChernSub = M.hdgSub ∧
    (∀ p : Fin (2 * r + 1), M.algDegree p = M.hdgDegree p) ∧
    A.phantomIdempotent = 0 := by
  intro M A
  have hclay := ellipticCurve_pow_clayHodge_unconditional toSpecE hH1 (2 * r)
  have hmukai := (geometricMukai_defect_zero_iff_clayHodge (d := 2 * r)
    (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) e).1.mpr hclay
  have hdeg := M.adams_vandermonde_degree_extraction.2.2.mp hmukai
  have hdef := (ellipticCurve_evenPow_geometric_defectAlgebra_zero toSpecE hH1 hCon1 r hr e).1
  exact ⟨hmukai, hdeg, hdef⟩

/-- **WEİL 6-KATLI ÖZEL LİFİ `B₀ = E⁶` DEFORMASYON + MUKAİ KÖPRÜSÜ
(`ellipticSixfold_specialFiber_deformation_mukai_bridge`)**:
Her eliptik eğri `E / Spec ℂ` ve 6-katlı `E⁶` gömülmesi `e` için:
1. Özel lif `B₀ = E⁶` üzerinde `geometricMukaiChernDefectAlgebra` kusuru sıfırdır,
2. Tabanı `geometricConiveauStarAlgebra (m := 3) e` olan HER `DeformationDefectAlgebra D` için:
   - `D.horizontalAlgebra.phantomIdempotent = 0` ve
     `D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent`,
   - Deforme 6-katlının Peirce hayalet + köprü boyutu `≤ dim_ℚ(ker D.sigma)`,
   - `LinearMap.ker D.sigma = ⊥` (enjektif yarı-düzenlilik) ⇒
     `D.deformedAlgebra.phantomIdempotent = 0`! -/
theorem ellipticSixfold_specialFiber_deformation_mukai_bridge {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hH1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (e : ProjectiveEmbedding (ellipticPowToSpecC toSpecE (2 * 3)))
    (D : DeformationDefectAlgebra.{u})
    (hbase : D.base = geometricConiveauStarAlgebra (m := 3) e) :
    (geometricMukaiChernDefectAlgebra (d := 2 * 3)
      (ellipticPowToSpecC toSpecE (2 * 3)) e).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 2 * 3)
        (ellipticPowToSpecC toSpecE (2 * 3)) e).hdgSub ∧
    D.horizontalAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    (LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0) := by
  have hbase6 := ellipticPow_even_mukai_and_defectAlgebra_zero toSpecE hH1 hCon1 3 (by omega) e
  have h0 : D.base.phantomIdempotent = 0 := by rw [hbase]; exact hbase6.2.2
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hbeq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hinj : LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0 := fun hker ↦
    (D.deformation_phantom_vanishes_of_semireg_injective h0 hker).1
  exact ⟨hbase6.1, hhor.2.1, hbeq, hpeirce, hinj⟩

end EllipticEvenPowerSpecialFiberBase

end HodgeConjecture.DefectAlgebra
