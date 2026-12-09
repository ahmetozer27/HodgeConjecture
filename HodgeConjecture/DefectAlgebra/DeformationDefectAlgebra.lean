/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.MoritaEquivalenceAndSpectralDefect
public import HodgeConjecture.Research.AtiyahDefectAndSemiregularityTest
public import HodgeConjecture.Research.EllipticFourthPowerClayHodge

/-!
# Faz 48A: Deformasyon Kusur Cebiri (`DeformationDefectAlgebra`), Hayalet Doğum İdempotenti &
# Peirce–Yarı-Düzenlilik Sınırı

Bu modül, **çözümden tersine** yaklaşımın ilk sütununu kurarak özel liften (`A₀`, örn. Faz 46C'de
`DefectAlgebra(E⁴) = 0` kanıtlanan Abelyen 4-katlı `E⁴`) genel lif `A_t`'ye deformasyon sırasında
hayalet idempotenti `e_Ph(A_t)`'nin nasıl doğduğunu veya nasıl yok olduğunu modelleyen asgari
soyut yapı **`DeformationDefectAlgebra`**'yı inşa eder (`1` minimal `structure`, `0 sorry`,
`0 admit`, `0` özel `axiom`, `0 opaque`):

1. **Bölüm 1 — `DeformationDefectAlgebra` Yapısı, Yatay & Deforme Yıldız-Cebirleri**:
   - Temel `base : ConiveauStarAlgebra`, `⋆`-kapalı yatay Hodge alt-cebiri `horSub ≤ base.hdgSub`,
     deformasyon engel uzayı `obsSpace`, sağ-ideal uyumlu engel haritası
     `ob : horSub →ₗ[ℚ] obsSpace` ve Buchweitz–Flenner / Bloch yataylık kimliğini
     (`∀ r ∈ R_hor, σ(ob r) = 0`) sağlayan yarı-düzenlilik haritası `sigma`.
   - Aynı taşıyıcı `base.carrier` ve aynı `horSub` üzerinde iki `ConiveauStarAlgebra` inşa edilir:
     - `horizontalAlgebra` (`A_hor`): deformasyon engeli öncesi yatay kısıtlama (`R_hor`),
     - `deformedAlgebra` (`A_t`): engelsiz deforme olabilen sınıflar (`R_t = R_hor ∩ ker(ob)`).
2. **Bölüm 2 — Hayalet Doğum İdempotenti `e_birth` & Nicel Peirce–`ker(σ)` Eşitsizliği**:
   - **`birthPhantomIdempotent := e_Ph(A_t) - e_Ph(A_hor)`**: `e_birth² = e_birth = e_birth⋆`,
     `e_Ph(A_hor) * e_birth = 0`, `tr(e_Ph(A_t)) = tr(e_Ph(A_hor)) + tr(e_birth)` ve
     `e_birth = 0 ↔ R_t = R_hor`.
   - **`deformation_birth_finrank_le_ker_semireg`**: Her `DeformationDefectAlgebra` için
     `dim(R_t) + dim(im(horRightOb)) = dim(R_hor)` ve `dim(im(horRightOb)) ≤ dim(ker(σ))`.
   - **`deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero`**: Özel lifte
     `e_Ph(A_0) = 0` iken 4-blok Peirce boyutları doğrudan yarı-düzenlilik çekirdeğiyle sınırlanır:
     `dim(P(A_t)) + dim(B₁₂(A_t)) = dim(im(horRightOb)) ≤ dim(ker(σ))`!
   - **`deformation_phantom_vanishes_of_semireg_injective`**: `e_Ph(A_0) = 0` ve `ker(σ) = ⊥`
     altında genel lifte koşulsuz `e_Ph(A_t) = 0`, `e_birth = 0`, `P(A_t) = ⊥`!
3. **Bölüm 3 — Birim Engeli Ölçütü & Türev vs. Sağ-Modül Dikotomisi**:
   - **`deformation_phantom_vanishes_iff_unit_unobstructed`**: `e_Ph(A_0) = 0` iken
     `e_Ph(A_t) = 0 ↔ ob(1) = 0` (veya tek bir sağ-tersinir engelsiz eleman bulunması).
   - **`derivation_obstruction_kills_birth_phantom`**: Eğer `ob` bir cebir türevi (Leibniz kuralı)
     olsaydı zorunlu olarak `ob(1) = 0` ve `e_Ph(A_t) = 0` olurdu; dolayısıyla hayalet doğumu
     ancak birim-dışı sağ-modül engeli `ob(1) ∈ ker(σ) \ {0}` üzerinden gerçekleşebilir!
4. **Bölüm 4 — Somut & Geometrik Kalibrasyonlar (`mixedSl3`, Doğum Tanığı, `E⁴` Özel Lifi)**:
   - `mixedSl3_deformation_survival`: Faz 41 `mixedSl3Codim3Semireg` (`ker = ⊥`) üzerinde koşulsuz
     `e_Ph(A_t) = 0` ve `e_birth = 0`.
   - `phantom_birth_from_zero_specialFiber_witness`: `e_Ph(A_0) = 0` özel lifinden `dim ker(σ) = 1`
     içinde `ob(1) ≠ 0` ile `e_birth = e_Ph(A_t) ≠ 0` doğuran kesin tanık.
   - `ellipticFourthPower_specialFiber_deformation_bridge`: Faz 46C'nin koşulsuz
     `ellipticCurve_fourthPower_geometric_defectAlgebra_zero` (`A_0 = E⁴`) teoreminin doğrudan
     `DeformationDefectAlgebra` tabanına bağlanması.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === BÖLÜM 1: DeformationDefectAlgebra Yapısı, Yatay & Deforme Yıldız-Cebirleri ===

/-- **Deformasyon Kusur Cebiri (`DeformationDefectAlgebra`)**:
Bir özel-lif `ConiveauStarAlgebra` (`base`) üzerinde `⋆`-kapalı yatay Hodge alt-cebiri
`horSub ≤ base.hdgSub`, sağ-ideal uyumlu deformasyon engel haritası `ob` ve yatay coniveau
sınıflarında `σ ∘ ob = 0` (Buchweitz–Flenner / Bloch yataylık özdeşliği) sağlayan yarı-düzenlilik
haritası `sigma`. -/
structure DeformationDefectAlgebra where
  base : ConiveauStarAlgebra.{u}
  horSub : Subalgebra ℚ base.carrier
  hor_le_hdg : horSub ≤ base.hdgSub
  hor_star_closed : ∀ {x : base.carrier}, x ∈ horSub → base.starOp x ∈ horSub
  obsSpace : Type u
  [obsAddCommGroup : AddCommGroup obsSpace]
  [obsModuleQ : Module ℚ obsSpace]
  [obsFinite : Module.Finite ℚ obsSpace]
  semiSpace : Type u
  [semiAddCommGroup : AddCommGroup semiSpace]
  [semiModuleQ : Module ℚ semiSpace]
  ob : horSub →ₗ[ℚ] obsSpace
  ob_ker_rightIdeal : ∀ {r : horSub} (b : horSub),
    (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal → ob r = 0 → ob (r * b) = 0
  sigma : obsSpace →ₗ[ℚ] semiSpace
  sigma_comp_ob_eq_zero : ∀ r : horSub,
    (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal → sigma (ob r) = 0

attribute [instance] DeformationDefectAlgebra.obsAddCommGroup
  DeformationDefectAlgebra.obsModuleQ DeformationDefectAlgebra.obsFinite
  DeformationDefectAlgebra.semiAddCommGroup DeformationDefectAlgebra.semiModuleQ

namespace DeformationDefectAlgebra

variable (D : DeformationDefectAlgebra.{u})

/-- `horSub` elemanını `base.hdgSub` içine gömer. -/
def toBaseHdg (x : D.horSub) : D.base.hdgSub :=
  ⟨x.val, D.hor_le_hdg x.prop⟩

lemma toBaseHdg_mul (x y : D.horSub) :
    D.toBaseHdg (x * y) = D.toBaseHdg x * D.toBaseHdg y := rfl

lemma toBaseHdg_add (x y : D.horSub) :
    D.toBaseHdg (x + y) = D.toBaseHdg x + D.toBaseHdg y := rfl

lemma toBaseHdg_smul (q : ℚ) (x : D.horSub) :
    D.toBaseHdg (q • x) = q • D.toBaseHdg x := rfl

/-- Yatay kısıtlanmış sağ coniveau ideali (`R_hor = R_0 ∩ H_hor`). -/
def horRightIdeal : Submodule ℚ D.horSub where
  carrier := {x | D.toBaseHdg x ∈ D.base.rightIdeal}
  add_mem' {_ _} hx hy := Submodule.add_mem D.base.rightIdeal hx hy
  zero_mem' := Submodule.zero_mem D.base.rightIdeal
  smul_mem' q {_} hx := Submodule.smul_mem D.base.rightIdeal q hx

/-- Deforme olmuş genel-lif engelsiz sağ coniveau ideali (`R_t = R_hor ∩ ker(ob)`). -/
def deformedRightIdeal : Submodule ℚ D.horSub where
  carrier := {x | D.toBaseHdg x ∈ D.base.rightIdeal ∧ D.ob x = 0}
  add_mem' {_ _} hx hy :=
    ⟨Submodule.add_mem D.base.rightIdeal hx.1 hy.1, by
      change D.ob (_ + _) = 0; rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem D.base.rightIdeal, map_zero D.ob⟩
  smul_mem' q {_} hx :=
    ⟨Submodule.smul_mem D.base.rightIdeal q hx.1, by
      change D.ob (q • _) = 0; rw [map_smul, hx.2, smul_zero]⟩

/-- **Yatay Özel-Lif Cebiri `A_hor` (`horizontalAlgebra`)**:
Deformasyon engeli uygulanmadan önce `H_hor` üzerindeki `ConiveauStarAlgebra`. -/
def horizontalAlgebra : ConiveauStarAlgebra.{u} where
  carrier := D.base.carrier
  starOp := D.base.starOp
  star_one := D.base.star_one
  star_mul := D.base.star_mul
  star_involutive := D.base.star_involutive
  tr := D.base.tr
  tr_mul_comm := D.base.tr_mul_comm
  tr_star := D.base.tr_star
  hdgSub := D.horSub
  hdg_star_closed := fun hx ↦ D.hor_star_closed hx
  tr_pos_def := fun hx hne ↦ D.base.tr_pos_def (D.hor_le_hdg hx) hne
  rightIdeal := D.horRightIdeal
  rightIdeal_mul_right := fun b hr ↦ D.base.rightIdeal_mul_right (D.toBaseHdg b) hr

/-- **Deforme Olmuş Genel-Lif Cebiri `A_t` (`deformedAlgebra`)**:
`H_hor` üzerinde engelsiz (`ob r = 0`) sağ coniveau sınıflarının ürettiği `ConiveauStarAlgebra`. -/
def deformedAlgebra : ConiveauStarAlgebra.{u} where
  carrier := D.base.carrier
  starOp := D.base.starOp
  star_one := D.base.star_one
  star_mul := D.base.star_mul
  star_involutive := D.base.star_involutive
  tr := D.base.tr
  tr_mul_comm := D.base.tr_mul_comm
  tr_star := D.base.tr_star
  hdgSub := D.horSub
  hdg_star_closed := fun hx ↦ D.hor_star_closed hx
  tr_pos_def := fun hx hne ↦ D.base.tr_pos_def (D.hor_le_hdg hx) hne
  rightIdeal := D.deformedRightIdeal
  rightIdeal_mul_right := fun b hr ↦
    ⟨D.base.rightIdeal_mul_right (D.toBaseHdg b) hr.1, D.ob_ker_rightIdeal b hr.1 hr.2⟩

/-- `R_t ≤ R_hor` içermesi. -/
lemma deformedRightIdeal_le_horRightIdeal : D.deformedRightIdeal ≤ D.horRightIdeal :=
  fun _ hx ↦ hx.1

/-- Özel lifte hayalet yoksa (`e_Ph(A_0) = 0`), yatayda `R_hor = ⊤` ve `e_Ph(A_hor) = 0`. -/
theorem horizontal_phantom_eq_zero_of_base_zero (h0 : D.base.phantomIdempotent = 0) :
    D.horRightIdeal = ⊤ ∧
    D.horizontalAlgebra.phantomIdempotent = 0 ∧
    D.horizontalAlgebra.phantomSector = ⊥ := by
  have hRtop : D.base.rightIdeal = ⊤ :=
    D.base.phantomSector_eq_bot_iff.2.2.2.1.mp (D.base.phantomSector_eq_bot_iff.2.2.1.mp h0)
  have hHorTop : D.horRightIdeal = ⊤ := by
    rw [eq_top_iff]; intro x _; change D.toBaseHdg x ∈ D.base.rightIdeal; rw [hRtop]; trivial
  have h1 : (1 : D.horizontalAlgebra.hdgSub) ∈ D.horizontalAlgebra.rightIdeal := by
    change (1 : D.horSub) ∈ D.horRightIdeal
    rw [hHorTop]; trivial
  have hp0 : D.horizontalAlgebra.phantomIdempotent = 0 :=
    D.horizontalAlgebra.phantomSector_eq_bot_iff.2.2.1.mpr h1
  exact ⟨hHorTop, hp0, D.horizontalAlgebra.phantomSector_eq_bot_iff.1.mpr hp0⟩

-- === BÖLÜM 2: Hayalet Doğum İdempotenti `e_birth` ve Nicel Peirce–`ker(σ)` Eşitsizliği ===

/-- `A_hor`'un hayalet idempotenti (`D.horSub` tipinde). -/
abbrev horPhantom : D.horSub := D.horizontalAlgebra.phantomIdempotent

/-- `A_t`'nin hayalet idempotenti (`D.horSub` tipinde). -/
abbrev defPhantom : D.horSub := D.deformedAlgebra.phantomIdempotent

/-- `A_hor`'un coniveau idempotenti (`D.horSub` tipinde). -/
abbrev horConiveau : D.horSub := D.horizontalAlgebra.coniveauIdempotent

/-- `A_t`'nin coniveau idempotenti (`D.horSub` tipinde). -/
abbrev defConiveau : D.horSub := D.deformedAlgebra.coniveauIdempotent

/-- **Hayalet Doğum İdempotenti (`birthPhantomIdempotent`)**:
Deformasyon sırasında `A_hor`'dan `A_t`'ye geçerken *yeni doğan* hayalet projektörü:
`e_birth := e_Ph(A_t) - e_Ph(A_hor)`. -/
def birthPhantomIdempotent : D.horSub :=
  D.defPhantom - D.horPhantom

private lemma coniveau_deformed_mul_hor :
    D.defConiveau * D.horConiveau = D.defConiveau ∧
    D.horConiveau * D.defConiveau = D.defConiveau := by
  have hc_def_mem : D.defConiveau ∈ D.deformedRightIdeal :=
    D.deformedAlgebra.phantomIdempotent_properties.2.2.2.2.1
  have hc_in_hor : D.defConiveau ∈ D.horizontalAlgebra.rightIdeal :=
    D.deformedRightIdeal_le_horRightIdeal hc_def_mem
  have hleft : D.horConiveau * D.defConiveau = D.defConiveau :=
    (D.horizontalAlgebra.mem_rightIdeal_iff_coniveauIdempotent_mul D.defConiveau).mp hc_in_hor
  have hright : D.defConiveau * D.horConiveau = D.defConiveau := by
    have hst := congrArg D.horizontalAlgebra.hdgStar hleft
    have hmul : D.horizontalAlgebra.hdgStar (D.horConiveau * D.defConiveau) =
        D.horizontalAlgebra.hdgStar D.defConiveau * D.horizontalAlgebra.hdgStar D.horConiveau :=
      D.horizontalAlgebra.hdgStar_mul D.horConiveau D.defConiveau
    have h1 : D.horizontalAlgebra.hdgStar D.defConiveau = D.defConiveau :=
      D.deformedAlgebra.phantomIdempotent_properties.1.2
    have h2 : D.horizontalAlgebra.hdgStar D.horConiveau = D.horConiveau :=
      D.horizontalAlgebra.phantomIdempotent_properties.1.2
    rw [hmul, h1, h2] at hst
    exact hst
  exact ⟨hright, hleft⟩

/-- **HAYALET DOĞUM İDEMPOTENTİ AYRİŞIM TEOREMİ (`birthPhantomIdempotent_properties`)**:
Her `DeformationDefectAlgebra` için (özel lifte `e_Ph(A_0) = 0` varsayılmasa bile!):
1. `e_Ph(A_t) = e_Ph(A_hor) + e_birth` (dik `⋆`-idempotent ayrışımı),
2. `e_birth² = e_birth` ve `e_birth⋆ = e_birth`,
3. `e_Ph(A_hor) * e_birth = 0` ve `e_birth * e_Ph(A_hor) = 0`,
4. `tr(e_Ph(A_t)) = tr(e_Ph(A_hor)) + tr(e_birth)` ve `0 ≤ tr(e_birth)`,
5. `e_birth = 0 ↔ R_t = R_hor`! -/
theorem birthPhantomIdempotent_properties :
    let eH : D.horSub := D.horPhantom
    let eT : D.horSub := D.defPhantom
    let eB : D.horSub := D.birthPhantomIdempotent
    eT = eH + eB ∧
    eB * eB = eB ∧
    D.deformedAlgebra.hdgStar eB = eB ∧
    eH * eB = 0 ∧
    eB * eH = 0 ∧
    D.deformedAlgebra.hdgTr eT = D.deformedAlgebra.hdgTr eH + D.deformedAlgebra.hdgTr eB ∧
    0 ≤ D.deformedAlgebra.hdgTr eB ∧
    (eB = 0 ↔ D.deformedRightIdeal = D.horRightIdeal) := by
  intro eH eT eB
  set cH : D.horSub := D.horConiveau
  set cT : D.horSub := D.defConiveau
  have hsumH : cH + eH = 1 := D.horizontalAlgebra.coniveauIdempotent_add_phantomIdempotent
  have hsumT : cT + eT = 1 := D.deformedAlgebra.coniveauIdempotent_add_phantomIdempotent
  have heB_eq : eB = cH - cT := by
    have h1 : eT = 1 - cT := eq_sub_of_add_eq' hsumT
    have h2 : eH = 1 - cH := eq_sub_of_add_eq' hsumH
    change eT - eH = cH - cT
    rw [h1, h2]; abel
  rcases D.coniveau_deformed_mul_hor with ⟨hcTcH, hcHcT⟩
  rcases D.horizontalAlgebra.phantomIdempotent_properties with
    ⟨⟨heH_star, _⟩, ⟨_, hcH_sq_raw, heHcH_raw, hcHeH_raw⟩, _, _, _⟩
  rcases D.deformedAlgebra.phantomIdempotent_properties with
    ⟨⟨heT_star, _⟩, ⟨_, hcT_sq_raw, _, _⟩, _, _, _⟩
  have hcH_sq : cH * cH = cH := hcH_sq_raw
  have hcT_sq : cT * cT = cT := hcT_sq_raw
  have heHcH : eH * cH = 0 := heHcH_raw
  have hcHeH : cH * eH = 0 := hcHeH_raw
  have heB_sq : eB * eB = eB := by
    rw [heB_eq, sub_mul, mul_sub, mul_sub, hcH_sq, hcHcT, hcTcH, hcT_sq]; abel
  have heB_star : D.deformedAlgebra.hdgStar eB = eB := by
    apply Subtype.ext
    change D.base.starOp (eT.val - eH.val) = eT.val - eH.val
    have hstT : D.base.starOp eT.val = eT.val := congrArg Subtype.val heT_star
    have hstH : D.base.starOp eH.val = eH.val := congrArg Subtype.val heH_star
    rw [map_sub, hstT, hstH]
  have heH_eB : eH * eB = 0 := by
    rw [heB_eq, mul_sub, heHcH]
    have h1 : eH * cT = 0 := by
      calc eH * cT = eH * (cH * cT) := by rw [hcHcT]
        _ = (eH * cH) * cT := by rw [mul_assoc]
        _ = 0 := by rw [heHcH, zero_mul]
    rw [h1, sub_zero]
  have heB_eH : eB * eH = 0 := by
    rw [heB_eq, sub_mul, hcHeH]
    have h1 : cT * eH = 0 := by
      calc cT * eH = (cT * cH) * eH := by rw [hcTcH]
        _ = cT * (cH * eH) := by rw [mul_assoc]
        _ = 0 := by rw [hcHeH, mul_zero]
    rw [h1, sub_zero]
  have htr_add : D.deformedAlgebra.hdgTr eT =
      D.deformedAlgebra.hdgTr eH + D.deformedAlgebra.hdgTr eB := by
    change D.base.tr eT.val = D.base.tr eH.val + D.base.tr eB.val
    have hval : eT.val = eH.val + eB.val := by
      change eT.val = eH.val + (eT.val - eH.val); abel
    rw [hval, map_add]
  have htr_nn : 0 ≤ D.deformedAlgebra.hdgTr eB := by
    have hnn : 0 ≤ D.base.tr (D.base.starOp eB.val * eB.val) :=
      D.deformedAlgebra.starInner_nonneg eB
    have hst : D.base.starOp eB.val = eB.val := congrArg Subtype.val heB_star
    have hsq : eB.val * eB.val = eB.val := congrArg Subtype.val heB_sq
    rw [hst, hsq] at hnn
    exact hnn
  have hiff : eB = 0 ↔ D.deformedRightIdeal = D.horRightIdeal := by
    constructor
    · intro h0
      have hcEq : cH = cT := sub_eq_zero.mp (heB_eq ▸ h0)
      apply le_antisymm D.deformedRightIdeal_le_horRightIdeal
      intro x hx
      have hx1 : cH * x = x :=
        (D.horizontalAlgebra.mem_rightIdeal_iff_coniveauIdempotent_mul x).mp hx
      rw [hcEq] at hx1
      exact (D.deformedAlgebra.mem_rightIdeal_iff_coniveauIdempotent_mul x).mpr hx1
    · intro hEq
      have hcEq : cT = cH := by
        have hmem : cH ∈ D.deformedAlgebra.rightIdeal := by
          change cH ∈ D.deformedRightIdeal
          rw [hEq]
          exact D.horizontalAlgebra.phantomIdempotent_properties.2.2.2.2.1
        have hmul : cT * cH = cH :=
          (D.deformedAlgebra.mem_rightIdeal_iff_coniveauIdempotent_mul cH).mp hmem
        exact hcTcH.symm.trans hmul
      rw [heB_eq, hcEq, sub_self]
  exact ⟨by change eT = eH + (eT - eH); abel, heB_sq, heB_star, heH_eB, heB_eH,
    htr_add, htr_nn, hiff⟩

/-- `R_hor` üzerine kısıtlanmış deformasyon engel haritası `horRightOb : R_hor →ₗ[ℚ] obsSpace`. -/
def horRightOb : D.horRightIdeal →ₗ[ℚ] D.obsSpace where
  toFun r := D.ob r.val
  map_add' r s := D.ob.map_add r.val s.val
  map_smul' q r := D.ob.map_smul q r.val

/-- Buchweitz–Flenner / Bloch yataylığı: `im(horRightOb) ≤ ker(sigma)`. -/
theorem range_horRightOb_le_ker_sigma :
    LinearMap.range D.horRightOb ≤ LinearMap.ker D.sigma := by
  rintro _ ⟨r, rfl⟩
  rw [LinearMap.mem_ker]
  exact D.sigma_comp_ob_eq_zero r.val r.prop

/-- `ker(horRightOb)` boyutu tam olarak `dim_ℚ(R_t)`'ye eşittir. -/
private lemma finrank_ker_horRightOb_eq :
    Module.finrank ℚ (LinearMap.ker D.horRightOb) = Module.finrank ℚ D.deformedRightIdeal := by
  let e : LinearMap.ker D.horRightOb ≃ₗ[ℚ] D.deformedRightIdeal :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val.prop, x.prop⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, y.prop.1⟩, y.prop.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

/-- **NİCEL DOĞUM BOYUTU–YARI-DÜZENLİLİK EŞİTSİZLİĞİ (`deformation_birth_finrank_le_ker_semireg`)**:
Her `DeformationDefectAlgebra` için:
1. `dim_ℚ(R_t) + dim_ℚ(im(horRightOb)) = dim_ℚ(R_hor)`,
2. `dim_ℚ(im(horRightOb)) ≤ dim_ℚ(ker(σ))`! -/
theorem deformation_birth_finrank_le_ker_semireg :
    Module.finrank ℚ D.deformedRightIdeal + Module.finrank ℚ (LinearMap.range D.horRightOb) =
      Module.finrank ℚ D.horRightIdeal ∧
    Module.finrank ℚ (LinearMap.range D.horRightOb) ≤ Module.finrank ℚ (LinearMap.ker D.sigma) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker D.horRightOb
  rw [D.finrank_ker_horRightOb_eq] at h1
  have h2 : Module.finrank ℚ (LinearMap.range D.horRightOb) ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) :=
    Submodule.finrank_mono D.range_horRightOb_le_ker_sigma
  exact ⟨by omega, h2⟩

/-- **PEİRCE–YARI-DÜZENLİLİK ANA SINIRI
(`deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero`)**:
Özel lifte `e_Ph(A_0) = 0` (ör. `A_0 = E⁴`) olduğunda, deforme olmuş genel lif `A_t`'nin
4-blok Peirce ayrışımındaki hayalet + köprülenebilir blok boyut toplamı **KESİN OLARAK**
yarı-düzenlilik çekirdeğiyle üstten sınırlanır:
`dim_ℚ(P(A_t)) + dim_ℚ(B₁₂(A_t)) = dim_ℚ(im(horRightOb)) ≤ dim_ℚ(ker(σ))`! -/
theorem deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero
    (h0 : D.base.phantomIdempotent = 0) :
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 =
      Module.finrank ℚ (LinearMap.range D.horRightOb) ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) := by
  have hHorTop : D.horRightIdeal = ⊤ := (D.horizontal_phantom_eq_zero_of_base_zero h0).1
  have hbirth := D.deformation_birth_finrank_le_ker_semireg
  have hP := D.deformedAlgebra.peirce_fourBlock_finrank_eq
  have hp := D.deformedAlgebra.peirce_fourBlock_pairwise_ortho_and_span
  have hdisj : Disjoint D.deformedAlgebra.peirce11 D.deformedAlgebra.peirce12 := by
    rw [Submodule.disjoint_def]
    intro x h1 h2
    exact (D.deformedAlgebra.starInner_self_eq_zero_iff x).mp (hp.1 x h1 x h2)
  have hdimR : Module.finrank ℚ D.deformedRightIdeal =
      Module.finrank ℚ D.deformedAlgebra.peirce11 +
        Module.finrank ℚ D.deformedAlgebra.peirce12 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      D.deformedAlgebra.peirce11 D.deformedAlgebra.peirce12
    rw [hp.2.2.2.2.2.2.1, hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h
  have htop_dim : Module.finrank ℚ D.horRightIdeal =
      Module.finrank ℚ D.deformedAlgebra.hdgSub := by
    rw [hHorTop, finrank_top]; rfl
  have hEq : Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 =
      Module.finrank ℚ (LinearMap.range D.horRightOb) := by
    omega
  exact ⟨hEq, hEq.le.trans hbirth.2⟩

/-- **YARI-DÜZENLİLİK HAYALET YOKOLUŞ TEOREMİ
(`deformation_phantom_vanishes_of_semireg_injective`)**:
Özel lifte `e_Ph(A_0) = 0` ve yarı-düzenlilik haritası enjektif (`ker(σ) = ⊥`) ise, genel lifte
hiç hayalet doğmaz: **`e_Ph(A_t) = 0`**, **`e_birth = 0`**, **`P(A_t) = ⊥`**, **`R_t = ⊤`**! -/
theorem deformation_phantom_vanishes_of_semireg_injective
    (h0 : D.base.phantomIdempotent = 0) (hker : LinearMap.ker D.sigma = ⊥) :
    D.deformedAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = 0 ∧
    D.deformedAlgebra.phantomSector = ⊥ ∧
    D.deformedRightIdeal = ⊤ := by
  have hHorTop : D.horRightIdeal = ⊤ := (D.horizontal_phantom_eq_zero_of_base_zero h0).1
  have hR1 : D.toBaseHdg 1 ∈ D.base.rightIdeal := by
    have h1 : (1 : D.horSub) ∈ D.horRightIdeal := by rw [hHorTop]; trivial
    exact h1
  have hob1 : D.ob 1 = 0 := by
    have hs : D.sigma (D.ob 1) = 0 := D.sigma_comp_ob_eq_zero 1 hR1
    have hmem : D.ob 1 ∈ LinearMap.ker D.sigma := hs
    rwa [hker, Submodule.mem_bot] at hmem
  have h1T : (1 : D.deformedAlgebra.hdgSub) ∈ D.deformedAlgebra.rightIdeal := ⟨hR1, hob1⟩
  have hpT : D.deformedAlgebra.phantomIdempotent = 0 :=
    D.deformedAlgebra.phantomSector_eq_bot_iff.2.2.1.mpr h1T
  have hRT : D.deformedRightIdeal = ⊤ :=
    D.deformedAlgebra.phantomSector_eq_bot_iff.2.2.2.1.mp h1T
  have hB0 : D.birthPhantomIdempotent = 0 :=
    D.birthPhantomIdempotent_properties.2.2.2.2.2.2.2.mpr (hRT.trans hHorTop.symm)
  exact ⟨hpT, hB0, D.deformedAlgebra.phantomSector_eq_bot_iff.1.mpr hpT, hRT⟩

-- === BÖLÜM 3: Birim Engeli Ölçütü & Türev vs. Sağ-Modül Dikotomisi ===

/-- **BİRİM ENGELİ TAM DENKLİĞİ (`deformation_phantom_vanishes_iff_unit_unobstructed`)**:
Özel lifte `e_Ph(A_0) = 0` iken genel lifte hayalet yokoluşu **BİREBİR** birim elemanının
engelsiz olmasına denktir: `e_Ph(A_t) = 0 ↔ e_birth = 0 ↔ ob(1) = 0`! -/
theorem deformation_phantom_vanishes_iff_unit_unobstructed
    (h0 : D.base.phantomIdempotent = 0) :
    (D.deformedAlgebra.phantomIdempotent = 0 ↔ D.ob 1 = 0) ∧
    (D.birthPhantomIdempotent = 0 ↔ D.ob 1 = 0) := by
  have hHor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hR1 : D.toBaseHdg 1 ∈ D.base.rightIdeal := by
    have : (1 : D.horSub) ∈ D.horRightIdeal := by rw [hHor.1]; trivial
    exact this
  have h1 : D.deformedAlgebra.phantomIdempotent = 0 ↔ D.ob 1 = 0 := by
    rw [D.deformedAlgebra.phantomSector_eq_bot_iff.2.2.1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR1, h⟩⟩
  have h2 : D.birthPhantomIdempotent = 0 ↔ D.deformedAlgebra.phantomIdempotent = 0 := by
    change D.defPhantom - D.horPhantom = 0 ↔ _
    have hhor0 : D.horPhantom = 0 := hHor.2.1
    rw [hhor0, sub_zero]; rfl
  exact ⟨h1, h2.trans h1⟩

/-- **TERSİNİR ENGELSİZ ELEMAN KAÇIŞI
(`deformation_phantom_vanishes_of_unobstructed_rightInvertible`)**:
Özel lifte `e_Ph(A_0) = 0` iken `H_hor` içinde sağ-tersinir (`u * v = 1`) ve engelsiz (`ob u = 0`)
tek bir eleman bulunması dahi `e_Ph(A_t) = 0` sonucunu zorunlu kılar! -/
theorem deformation_phantom_vanishes_of_unobstructed_rightInvertible
    (h0 : D.base.phantomIdempotent = 0) {u v : D.horSub} (huv : u * v = 1) (hu : D.ob u = 0) :
    D.deformedAlgebra.phantomIdempotent = 0 ∧ D.birthPhantomIdempotent = 0 := by
  have hRtop : D.base.rightIdeal = ⊤ :=
    D.base.phantomSector_eq_bot_iff.2.2.2.1.mp (D.base.phantomSector_eq_bot_iff.2.2.1.mp h0)
  have huR : D.toBaseHdg u ∈ D.base.rightIdeal := by rw [hRtop]; trivial
  have hob1 : D.ob 1 = 0 := by
    rw [← huv]
    exact D.ob_ker_rightIdeal v huR hu
  have hiff := D.deformation_phantom_vanishes_iff_unit_unobstructed h0
  exact ⟨hiff.1.mpr hob1, hiff.2.mpr hob1⟩

/-- **TÜREV vs. SAĞ-MODÜL DİKOTOMİSİ (`derivation_obstruction_kills_birth_phantom`)**:
Eğer engel haritası `ob`, birim-uyumlu herhangi bir sol/sağ eylem (`lAct 1 v = v`, `rAct 1 v = v`)
altında bir **cebir türevi** (`ob(x * y) = lAct x (ob y) + rAct y (ob x)`) olsaydı, zorunlu
olarak `ob(1) = 0` olur ve `e_Ph(A_0) = 0` altında hiçbir hayalet doğamazdı (`e_Ph(A_t) = 0`)!
Gerçek hayalet doğumu zorunlu olarak `ob(1) ∈ ker(σ) \ {0}` birim-dışı sağ-modül kusurudur. -/
theorem derivation_obstruction_kills_birth_phantom
    (h0 : D.base.phantomIdempotent = 0)
    (lAct rAct : D.horSub → D.obsSpace → D.obsSpace)
    (hl1 : ∀ v : D.obsSpace, lAct 1 v = v)
    (hr1 : ∀ v : D.obsSpace, rAct 1 v = v)
    (hDeriv : ∀ x y : D.horSub, D.ob (x * y) = lAct x (D.ob y) + rAct y (D.ob x)) :
    D.ob 1 = 0 ∧ D.deformedAlgebra.phantomIdempotent = 0 ∧ D.birthPhantomIdempotent = 0 := by
  have h1 : D.ob 1 = D.ob 1 + D.ob 1 := by
    have h := hDeriv 1 1
    rw [mul_one, hl1, hr1] at h
    exact h
  have hob1 : D.ob 1 = 0 := by
    have hsub := congrArg (fun z ↦ z - D.ob 1) h1
    simpa [add_sub_cancel_right, sub_self] using hsub.symm
  have hiff := D.deformation_phantom_vanishes_iff_unit_unobstructed h0
  exact ⟨hob1, hiff.1.mpr hob1, hiff.2.mpr hob1⟩

end DeformationDefectAlgebra

-- === BÖLÜM 4: Somut & Geometrik Kalibrasyonlar (`mixedSl3`, Doğum Tanığı, `E⁴` Özel Lifi) ===

section DeformationCalibrations

/-- `mixedSl3Codim3Semireg` (Faz 41) üzerinde kurulan `DeformationDefectAlgebra` örneği. -/
def mixedSl3DeformationModel (base : ConiveauStarAlgebra.{0})
    (horSub : Subalgebra ℚ base.carrier)
    (hor_le_hdg : horSub ≤ base.hdgSub)
    (hor_star_closed : ∀ {x : base.carrier}, x ∈ horSub → base.starOp x ∈ horSub)
    (ob : horSub →ₗ[ℚ] sl3QSubspace)
    (hob_ker : ∀ {r : horSub} (b : horSub),
      (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal → ob r = 0 → ob (r * b) = 0)
    (hPersist : ∀ r : horSub,
      (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal →
        mixedSl3Codim3Semireg (ob r) = 0) :
    DeformationDefectAlgebra.{0} where
  base := base
  horSub := horSub
  hor_le_hdg := hor_le_hdg
  hor_star_closed := hor_star_closed
  obsSpace := sl3QSubspace
  semiSpace := CohB × CohB
  ob := ob
  ob_ker_rightIdeal := hob_ker
  sigma := mixedSl3Codim3Semireg
  sigma_comp_ob_eq_zero := hPersist

/-- **FAZ 41 `mixedSl3` DEFORMASYON YAŞAM TEOREMİ (`mixedSl3_deformation_survival`)**:
Faz 41'deki `mixedSl3Atiyah_codim3_semireg_injective` (`ker = ⊥`) nedeniyle, özel lifi
`e_Ph(A_0) = 0` olan her `mixedSl3DeformationModel` genel lifte koşulsuz `e_Ph(A_t) = 0` ve
`e_birth = 0` verir! -/
theorem mixedSl3_deformation_survival (base : ConiveauStarAlgebra.{0})
    (h0 : base.phantomIdempotent = 0)
    (horSub : Subalgebra ℚ base.carrier)
    (hor_le_hdg : horSub ≤ base.hdgSub)
    (hor_star_closed : ∀ {x : base.carrier}, x ∈ horSub → base.starOp x ∈ horSub)
    (ob : horSub →ₗ[ℚ] sl3QSubspace)
    (hob_ker : ∀ {r : horSub} (b : horSub),
      (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal → ob r = 0 → ob (r * b) = 0)
    (hPersist : ∀ r : horSub,
      (⟨r.val, hor_le_hdg r.prop⟩ : base.hdgSub) ∈ base.rightIdeal →
        mixedSl3Codim3Semireg (ob r) = 0) :
    let D := mixedSl3DeformationModel base horSub hor_le_hdg hor_star_closed ob hob_ker hPersist
    D.deformedAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = 0 ∧
    D.deformedAlgebra.phantomSector = ⊥ := by
  intro D
  have h := D.deformation_phantom_vanishes_of_semireg_injective h0
    mixedSl3Atiyah_codim3_semireg_injective.1
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- 1-boyutlu sıfır-hayalet özel lif cebiri (`R_0 = ⊤`, `e_Ph(A_0) = 0`). -/
def scalarZeroBaseAlgebra : ConiveauStarAlgebra.{0} where
  carrier := ℚ
  starOp := LinearMap.id
  star_one := rfl
  star_mul := fun x y ↦ mul_comm x y
  star_involutive := fun _ ↦ rfl
  tr := LinearMap.id
  tr_mul_comm := fun x y ↦ mul_comm x y
  tr_star := fun _ ↦ rfl
  hdgSub := ⊤
  hdg_star_closed := fun _ ↦ trivial
  tr_pos_def := fun _ hx ↦ mul_self_pos.mpr hx
  rightIdeal := ⊤
  rightIdeal_mul_right := fun _ _ ↦ trivial

/-- 1-boyutlu sıfır-hayalet özel liften `σ = 0` (`dim ker(σ) = 1`) içine hayalet doğuran model. -/
def scalarBirthDeformationModel : DeformationDefectAlgebra.{0} where
  base := scalarZeroBaseAlgebra
  horSub := ⊤
  hor_le_hdg := le_rfl
  hor_star_closed := fun _ ↦ trivial
  obsSpace := ℚ
  semiSpace := ℚ
  ob :=
    { toFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ob_ker_rightIdeal := fun {r} b _ hr ↦ by
    change r.val * b.val = 0
    change r.val = 0 at hr
    rw [hr, zero_mul]
  sigma := 0
  sigma_comp_ob_eq_zero := fun _ _ ↦ rfl

/-- **SIFIR ÖZEL LİFTEN HAYALET DOĞUMU SOMUT TANIĞI
(`phantom_birth_from_zero_specialFiber_witness`)**:
Özel lifi `e_Ph(A_0) = 0` (`R_0 = ⊤`) olan, `dim ker(σ) = 1` ve `ob(1) = 1 ≠ 0` taşıyan somut
`DeformationDefectAlgebra` örneği:
`e_Ph(A_0) = 0`, `e_Ph(A_hor) = 0`, ama genel lifte **`e_birth = e_Ph(A_t) = 1 ≠ 0`** ve
`dim P(A_t) = 1 = dim ker(σ)` (Peirce–`ker(σ)` sınırında kesin eşitlik)! -/
theorem phantom_birth_from_zero_specialFiber_witness :
    let D := scalarBirthDeformationModel
    D.base.phantomIdempotent = 0 ∧
    D.horizontalAlgebra.phantomIdempotent = 0 ∧
    D.deformedAlgebra.phantomIdempotent = 1 ∧
    D.birthPhantomIdempotent = 1 ∧
    D.birthPhantomIdempotent ≠ 0 ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector = 1 ∧
    Module.finrank ℚ (LinearMap.ker D.sigma) = 1 := by
  intro D
  have h1base : (1 : D.base.hdgSub) ∈ D.base.rightIdeal := by
    change (1 : (⊤ : Subalgebra ℚ ℚ)) ∈ (⊤ : Submodule ℚ (⊤ : Subalgebra ℚ ℚ))
    trivial
  have hbase0 : D.base.phantomIdempotent = 0 :=
    D.base.phantomSector_eq_bot_iff.2.2.1.mpr h1base
  have hhor0 : D.horizontalAlgebra.phantomIdempotent = 0 :=
    (D.horizontal_phantom_eq_zero_of_base_zero hbase0).2.1
  have hRbot : D.deformedAlgebra.rightIdeal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : x.val = 0 := hx.2
    exact Subtype.ext h0
  have hc0 : D.deformedAlgebra.coniveauIdempotent = 0 := by
    have hmem := D.deformedAlgebra.phantomIdempotent_properties.2.2.2.2.1
    rw [hRbot, Submodule.mem_bot] at hmem
    exact hmem
  have hp1 : D.deformedAlgebra.phantomIdempotent = 1 := by
    have hsum := D.deformedAlgebra.coniveauIdempotent_add_phantomIdempotent
    rwa [hc0, zero_add] at hsum
  have hb1 : D.birthPhantomIdempotent = 1 := by
    change D.defPhantom - D.horPhantom = 1
    have hp1' : D.defPhantom = 1 := hp1
    have hhor0' : D.horPhantom = 0 := hhor0
    rw [hp1', hhor0', sub_zero]
  have hb_ne : D.birthPhantomIdempotent ≠ 0 := by
    rw [hb1]; intro h10
    have hval : (1 : ℚ) = 0 := congrArg (fun z : D.horSub ↦ z.val) h10
    exact one_ne_zero hval
  have hker_dim : Module.finrank ℚ (LinearMap.ker D.sigma) = 1 := by
    have hk : LinearMap.ker D.sigma = ⊤ := LinearMap.ker_zero
    rw [hk, finrank_top]
    exact Module.finrank_self ℚ
  have hP_top : D.deformedAlgebra.phantomSector = ⊤ := by
    rw [eq_top_iff]; intro x _
    exact (D.deformedAlgebra.phantomIdempotent_properties.2.2.2.1 x).mpr
      ⟨x, by rw [hp1, one_mul, mul_one]⟩
  have hP_dim : Module.finrank ℚ D.deformedAlgebra.phantomSector = 1 := by
    rw [hP_top, finrank_top]
    let e : D.deformedAlgebra.hdgSub ≃ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ x.val
        invFun := fun q ↦ ⟨q, trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  exact ⟨hbase0, hhor0, hp1, hb1, hb_ne, hP_dim, hker_dim⟩

/-- **`E⁴` ÖZEL LİF GEOMETRİK DEFORMASYON KÖPRÜSÜ
(`ellipticFourthPower_specialFiber_deformation_bridge`)**:
Faz 46C'de `DefectAlgebra(E⁴) = 0` olduğu koşulsuz kanıtlanan her eliptik eğri 4. kuvveti `E⁴`
özel lifi üzerine kurulan HER `DeformationDefectAlgebra D` için:
1. Yatay özel-lif hayaleti sıfırdır (`e_Ph(A_hor) = 0`), dolayısıyla `e_birth = e_Ph(A_t)`,
2. Deformasyon sonrası hayalet + köprülenebilir blok boyutları
   `dim(P(A_t)) + dim(B₁₂(A_t)) ≤ dim(ker σ)`,
3. `e_Ph(A_t) = 0 ↔ ob(1) = 0`, ve özellikle `ker(σ) = ⊥ → e_Ph(A_t) = 0`! -/
theorem ellipticFourthPower_specialFiber_deformation_bridge {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    [SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE)]
    (hdim : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 : (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
      smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (e : ProjectiveEmbedding
      (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
        (fiberProdToSpecC toSpecE toSpecE)))
    (D : DeformationDefectAlgebra.{u})
    (hBase : D.base =
      (letI : SmoothOfRelativeDimension (2 * 2)
          (fiberProdToSpecC (fiberProdToSpecC toSpecE toSpecE)
            (fiberProdToSpecC toSpecE toSpecE)) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
      geometricConiveauStarAlgebra (m := 2) e)) :
    D.horizontalAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    (D.deformedAlgebra.phantomIdempotent = 0 ↔ D.ob 1 = 0) ∧
    (LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0) := by
  have hE4 := ellipticCurve_fourthPower_geometric_defectAlgebra_zero toSpecE hdim hCon1 e
  have h0 : D.base.phantomIdempotent = 0 := by
    have hE4_0 := hE4.1
    rw [hBase]
    exact hE4_0
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hbirth_eq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0' : D.horPhantom = 0 := hhor.2.1
    rw [hhor0', sub_zero]
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hiff := (D.deformation_phantom_vanishes_iff_unit_unobstructed h0).1
  have hsurv : LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0 :=
    fun hk ↦ (D.deformation_phantom_vanishes_of_semireg_injective h0 hk).1
  exact ⟨hhor.2.1, hbirth_eq, hpeirce, hiff, hsurv⟩

end DeformationCalibrations

end HodgeConjecture.DefectAlgebra
