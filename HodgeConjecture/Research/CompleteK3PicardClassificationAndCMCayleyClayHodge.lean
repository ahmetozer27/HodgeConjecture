/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ZarhinRosatiDichotomyAndOddPrimeK3ClayHodge

/-!
# Faz 52C: Resmi Clay CM Cayley Dönüşümü (`O_HS` Germe) & Tüm 20 K3 Picard Rankının
# (`ρ ∈ {1..20}`) Eksiksiz 5-Katmanlı Sınıflandırması

Bu bağımsız araştırma modülü **hiçbir yeni `structure` tanımlamadan** (`0 structure`, `0 sorry`,
`0 admit`, `0` özel `axiom`, `0 opaque`), resmi sıfır-serbest-alanlı `ClayMillenniumHodgeConjecture`
hedefi üzerinde CM yüzeyleri için **Cayley dönüşümü** (`u(η) = (1 - η)(1 + η)⁻¹`) teoremini ve
tüm 20 cebirsel K3 Picard rankının (`1 ≤ ρ ≤ 20`) eksiksiz 5-katmanlı sınıflandırmasını kanıtlar:

1. **Bölüm 1 — Resmi Clay CM Cayley Dönüşümü & `O_HS(T(S))` Germe Teoremi**:
   - `surfaceTranscendentalHodgeIsometrySet`: `E(S)` içindeki Hodge izometrileri
     `O_HS(T(S)) := {u ∈ E(S) | u · u* = 1 ∧ u* · u = 1}` (tam olarak `Q_T`-koruyanlar!).
   - `surface_cm_skew_one_add_ne_zero_and_cayley_isometry`: `h^{2,0}(S) = 1` olan her yüzeyde
     her çarpık-eşlenik `η ∈ E(S)` (`η* = -η`) için `1 + η ≠ 0` (özdeğer `λ(η) ∈ iℝ`!) ve
     Cayley dönüşümü `u(η) := (1 - η) · (1 + η)⁻¹ ∈ O_HS(T(S))` bir Hodge izometrisidir!
   - `surface_cm_isometries_span_endT`: **HER** CM yüzeyinde (`∃ f ∈ E(S), f* ≠ f`), Hodge
     izometrilerinin `ℚ`-doğrusal germesi tüm endomorfizma cismini doldurur:
     **`Submodule.span ℚ (O_HS(T(S))) = ⊤`**!
   - `surface_cm_selfProd_clayHodge_of_algIsometries`: CM yüzeyinde her `u ∈ O_HS(T(S))` cebirsel
     ise **koşulsuz tam `SatisfiesClayHodgeConjecture 4 (S × S)`** sağlanır!
2. **Bölüm 2 — Tek-Bileşik `dim T < 27`, Düşük-Çift `dim T ≤ 5` & Çift Asal-RM Sınıflandırması**:
   - `surface_odd_lt27_noCM_and_prime_or_one_endT`: Tek `dim_ℚ T(S) < 27` (K3 `ρ ∈ {1, 7, 13}`)
     için CM imkânsızdır ve `dim_ℚ E(S)` ya `1` ya da tek asaldır (`dim E ∈ {1, 3, 5, 7}`)!
   - `surface_dimT_le_five_complete_dichotomy`: `dim_ℚ T(S) ≤ 5` (K3 `ρ ∈ {17, 18, 19, 20}`) için
     gerçek RM imkânsızdır; `dim T ∈ {3, 5}` koşulsuz Clay Hodge, `dim T = 2` zorunlu CM,
     `dim T = 4` ya koşulsuz Clay Hodge ya da `O_HS`-gerili CM!
   - `surface_even_primeRM_only_dichotomy`: `dim_ℚ T(S) ∈ {6, 8, 10, 14}` (K3 `ρ ∈ {8, 12, 14, 16}`)
     için bileşik RM imkânsızdır; ya koşulsuz Clay Hodge, ya `O_HS`-gerili CM, ya asal kuadratik RM!
3. **Bölüm 3 — Tüm 20 K3 Picard Rankı (`7 + 3 + 2 + 4 + 4 = 20`) & Eşit-Picard Sentez**:
   - `k3_complete_twenty_picard_rank_classification`: `b₂ = 22`, `h^{2,0} = 1`, `1 ≤ ρ ≤ 20` için
     tam 5-katmanlı sınıflandırma.
   - `k3_sixteen_picard_ranks_no_composite_RM`: 20 Picard rankının **16/20**'sinde
     (`ρ ∉ {2, 4, 6, 10}`) bileşik RM (`¬ Prime (dim E)`) imkânsızdır!
   - `k3_equalPicard_pair_complete_classification_synthesis`: Faz 52C ana sentezi.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement HodgeConjecture HodgeConjecture.DefectAlgebra
open scoped BigOperators

universe u

-- === BÖLÜM 1: Resmi Clay CM Cayley Dönüşümü & O_HS(T(S)) Germe Teoremi ===

section CMCayleyTransformAndIsometrySpan

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- Aşkın Hodge endomorfizma cebiri `E(S)` içindeki Poincaré-izometrileri kümesi:
`O_HS(T(S)) := {u ∈ E(S) | u · u* = 1 ∧ u* · u = 1}`. -/
def surfaceTranscendentalHodgeIsometrySet :
    Set (surfaceTranscendentalHodgeEndAlg toSpecS) :=
  {u | u * surfaceEndTRosati toSpecS u = 1 ∧ surfaceEndTRosati toSpecS u * u = 1}

/-- Yardımcı: `u ∈ O_HS(T(S))` tam olarak `u`'nun `Q_T` eşleşmesini korumasına denktir
(`h^{2,0}(S) = 1` iken `E(S)` değişmeli olduğundan `u* · u = 1 ↔ u · u* = 1`). -/
lemma mem_surfaceTranscendentalHodgeIsometrySet_iff_preserves_pairing
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (u : surfaceTranscendentalHodgeEndAlg toSpecS) :
    u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS ↔
      ∀ x y : surfaceTranscendentalSubspace toSpecS,
        surfaceTranscendentalPairing toSpecS (u.val x) (u.val y) =
          surfaceTranscendentalPairing toSpecS x y := by
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hNondeg := (surface_poincare_nondegenerate_on_transcendental toSpecS).2.1
  have hAdj : ∀ x y : surfaceTranscendentalSubspace toSpecS,
      surfaceTranscendentalPairing toSpecS (u.val x) (u.val y) =
        surfaceTranscendentalPairing toSpecS x ((surfaceEndTRosati toSpecS u * u).val y) := by
    intro x y
    have hs := (surface_poincare_nondegenerate_on_transcendental toSpecS).1
    rw [hs (u.val x) (u.val y), ← surfaceTranscendentalAdjoint_spec toSpecS u.val (u.val y) x,
      hs _ x]
    rfl
  constructor
  · rintro ⟨_, hlu⟩ x y
    rw [hAdj x y, hlu]; rfl
  · intro hpres
    have hlu : surfaceEndTRosati toSpecS u * u = 1 := by
      apply Subtype.ext; apply LinearMap.ext; intro y
      have heq : (surfaceEndTRosati toSpecS u * u).val y - y = 0 :=
        hNondeg.2 _ fun x ↦ by rw [map_sub, ← hAdj x y, hpres x y, sub_self]
      exact sub_eq_zero.mp heq
    exact ⟨by rw [hE.1]; exact hlu, hlu⟩

/-- Yardımcı: Sonlu boyutlu `ℚ`-cismi `E(S)` içindeki her `ℚ`-altcebiri `A ≤ E(S)` ters-kapalıdır
(`a ∈ A, a ≠ 0 → ∃ b ∈ A, a * b = 1`). -/
private lemma subalgebra_of_endT_inv_closed
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (A : Subalgebra ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))
    {a : surfaceTranscendentalHodgeEndAlg toSpecS} (ha : a ∈ A) (ha0 : a ≠ 0) :
    ∃ b ∈ A, a * b = 1 := by
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hint : IsIntegral ℚ (⟨a, ha⟩ : A) := Algebra.IsIntegral.isIntegral _
  -- `⟨a, ha⟩`'nın sıfırsız monik minimal/iptal polinomu `p` üzerinden sabit terimi ayıralım:
  obtain ⟨p, hpMon, hpEval⟩ := hint
  -- `E(S)` bir cisim olduğundan `1 ≠ 0` ve `a` çarpımı enjektiftir:
  have h1ne0 : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using congrArg (surfaceEndTEigenvalueHom toSpecS h20) h0)
  have hmul_inj : ∀ x : surfaceTranscendentalHodgeEndAlg toSpecS, a * x = 0 → x = 0 := by
    intro x hax
    obtain ⟨ainv, _, hainv⟩ := hE.2.1 a ha0
    calc x = 1 * x := (one_mul x).symm
      _ = (ainv * a) * x := by rw [hainv]
      _ = ainv * (a * x) := mul_assoc _ _ _
      _ = 0 := by rw [hax, mul_zero]
  -- `p ≠ 0` üzerinde `p.natDegree` tümevarımı: `eval₂ ⟨a, ha⟩ q = 0 ∧ q ≠ 0 → ∃ b ∈ A, a * b = 1`
  have hstep : ∀ (n : ℕ) (q : Polynomial ℚ), q.natDegree ≤ n → q ≠ 0 →
      Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) q = 0 → ∃ b ∈ A, a * b = 1 := by
    intro n
    induction n with
    | zero =>
      intro q hdeg hq0 hqev
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hqC, hc, map_zero])
      rw [hqC, Polynomial.eval₂_C] at hqev
      have hval : algebraMap ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) (q.coeff 0) = 0 :=
        congrArg Subtype.val hqev
      have h10 : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) = 0 := by
        have hmul := congrArg ((q.coeff 0)⁻¹ • ·) hval
        simp only [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          smul_zero] at hmul
        exact hmul
      exact absurd h10 h1ne0
    | succ m ih =>
      intro q hdeg hq0 hqev
      by_cases hc0 : q.coeff 0 = 0
      · -- `q = X * r = r * X`, `r.natDegree < q.natDegree ≤ m + 1`, `eval₂ a r = 0`:
        obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
        have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [hr, h, mul_zero])
        have hr_deg : r.natDegree ≤ m := by
          have h1 : q.natDegree = r.natDegree + 1 := by
            rw [hr, Polynomial.natDegree_X_mul hr0]
          omega
        have hrev : Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r = 0 := by
          apply Subtype.ext
          apply hmul_inj
          have hmul : Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) (r * Polynomial.X) = 0 := by
            rw [mul_comm, ← hr]; exact hqev
          rw [Polynomial.eval₂_mul_X] at hmul
          have hv : (Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r).val * a = 0 :=
            congrArg Subtype.val hmul
          rw [hE.1]; exact hv
        exact ih r hr_deg hr0 hrev
      · -- `q = C (q.coeff 0) + r * X` ⇒ `a * (-(q.coeff 0)⁻¹ • eval₂ r) = 1`!
        let r : Polynomial ℚ := Polynomial.divX q
        have hqr : Polynomial.C (q.coeff 0) + r * Polynomial.X = q := by
          rw [add_comm, mul_comm]; exact Polynomial.X_mul_divX_add q
        have hev' : algebraMap ℚ A (q.coeff 0) +
            Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r * (⟨a, ha⟩ : A) = 0 := by
          have h1 := hqev
          rw [← hqr, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul_X] at h1
          exact h1
        let bA : A := -(q.coeff 0)⁻¹ • Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r
        refine ⟨bA.val, bA.prop, ?_⟩
        have hval : (q.coeff 0) • (1 : surfaceTranscendentalHodgeEndAlg toSpecS) +
            a * (Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r).val = 0 := by
          have hv := congrArg Subtype.val hev'
          simp only [ZeroMemClass.coe_zero, AddMemClass.coe_add, MulMemClass.coe_mul,
            Algebra.algebraMap_eq_smul_one] at hv
          rw [hE.1] at hv
          exact hv
        have hab : a * (Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r).val =
            -(q.coeff 0) • (1 : surfaceTranscendentalHodgeEndAlg toSpecS) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hval
        change a * (-(q.coeff 0)⁻¹ •
          (Polynomial.eval₂ (algebraMap ℚ A) (⟨a, ha⟩ : A) r).val) = 1
        rw [mul_smul_comm, hab, smul_smul, neg_mul_neg, inv_mul_cancel₀ hc0, one_smul]
  exact hstep p.natDegree p le_rfl hpMon.ne_zero hpEval

/-- **RESMİ CLAY CM CAYLEY DÖNÜŞÜMÜ (`surface_cm_skew_one_add_ne_zero_and_cayley_isometry`)**:
`h^{2,0}(S) = 1` olan her pürüzsüz projektif yüzeyde, her çarpık-eşlenik `η ∈ E(S)` (`η* = -η`):
1. `(λ(η)).re = 0` ve **`1 + η ≠ 0`** (`(1 + η)` tersinirdir!),
2. Her `inv ∈ E(S)` (`(1 + η) * inv = 1`) için Cayley dönüşümü `u := (1 - η) * inv ∈ E(S)`:
   - **`u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS`** (`u · u* = 1 ∧ u* · u = 1`),
   - **`∀ x y : T(S), Q_T (u x) (u y) = Q_T x y`**,
   - **`(1 + u) * (1 + η) = 2`** ve **`(1 - u) * (1 + η) = 2 * η`**! -/
theorem surface_cm_skew_one_add_ne_zero_and_cayley_isometry
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (η : surfaceTranscendentalHodgeEndAlg toSpecS)
    (hSkew : surfaceEndTRosati toSpecS η = -η) :
    (surfaceEndTEigenvalueHom toSpecS h20 η).re = 0 ∧
    (1 + η ≠ 0) ∧
    ∃ u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS,
      (∀ x y : surfaceTranscendentalSubspace toSpecS,
        surfaceTranscendentalPairing toSpecS (u.val x) (u.val y) =
          surfaceTranscendentalPairing toSpecS x y) ∧
      (1 + u) * (1 + η) = (2 : ℚ) • 1 ∧
      (1 - u) * (1 + η) = (2 : ℚ) • η := by
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hRos := surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20
  let lam := surfaceEndTEigenvalueHom toSpecS h20
  let ros := surfaceEndTRosati toSpecS
  have hre0 : (lam η).re = 0 := by
    have h1 : lam (ros η) = starRingEnd ℂ (lam η) := hRos.2.2.2 η
    dsimp only [ros] at h1
    rw [hSkew, map_neg] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.conj_re] at hre
    linarith
  have h1ne : 1 + η ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ (lam x).re) h0
    rw [map_add, map_one, map_zero, Complex.add_re, Complex.one_re, Complex.zero_re, hre0] at h1
    linarith
  obtain ⟨inv, hinv, _⟩ := hE.2.1 (1 + η) h1ne
  let u : surfaceTranscendentalHodgeEndAlg toSpecS := (1 - η) * inv
  have hros_one : ros 1 = 1 := hRos.2.2.1.1
  have hros_add : ∀ a b, ros (a + b) = ros a + ros b := hRos.2.2.1.2.1
  have hros_sub : ∀ a b, ros (a - b) = ros a - ros b := fun a b ↦
    eq_sub_of_add_eq (by rw [← hros_add, sub_add_cancel])
  have hros_mul : ∀ a b, ros (a * b) = ros a * ros b := hRos.2.2.1.2.2.2
  have hros_inv : (1 - η) * ros inv = 1 := by
    have h1 : ros ((1 + η) * inv) = ros 1 := congrArg ros hinv
    rw [hros_mul, hros_add, hros_one] at h1
    have hSk : ros η = -η := hSkew
    rw [hSk, ← sub_eq_add_neg] at h1
    exact h1
  have hu_iso : u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS := by
    have hlu : ros u * u = 1 := by
      dsimp only [u]
      have hSk : ros η = -η := hSkew
      rw [hros_mul, hros_sub, hros_one, hSk, sub_neg_eq_add]
      calc (1 + η) * ros inv * ((1 - η) * inv)
          = (1 + η) * (ros inv * ((1 - η) * inv)) := mul_assoc _ _ _
        _ = (1 + η) * (((1 - η) * ros inv) * inv) := by
              rw [← mul_assoc (ros inv), hE.1 (ros inv) (1 - η)]
        _ = (1 + η) * (1 * inv) := by rw [hros_inv]
        _ = (1 + η) * inv := by rw [one_mul]
        _ = 1 := hinv
    exact ⟨by rw [hE.1]; exact hlu, hlu⟩
  have h1plus : (1 + u) * (1 + η) = (2 : ℚ) • 1 := by
    dsimp only [u]
    rw [add_mul, one_mul, mul_assoc, hE.1 inv (1 + η), hinv, mul_one]
    rw [show (1 + η) + (1 - η) = (1 : surfaceTranscendentalHodgeEndAlg toSpecS) + 1 by abel,
      two_smul]
  have h1minus : (1 - u) * (1 + η) = (2 : ℚ) • η := by
    dsimp only [u]
    rw [sub_mul, one_mul, mul_assoc, hE.1 inv (1 + η), hinv, mul_one]
    rw [show (1 + η) - (1 - η) = η + η by abel, two_smul]
  exact ⟨hre0, h1ne, u, hu_iso,
    (mem_surfaceTranscendentalHodgeIsometrySet_iff_preserves_pairing toSpecS h20 u).mp hu_iso,
    h1plus, h1minus⟩

/-- **RESMİ CLAY CM HİPER-TEOREMİ: HODGE İZOMETRİLERİ TÜM `E(S)`'Yİ GERER
(`surface_cm_isometries_span_endT`)**:
`h^{2,0}(S) = 1` olan **HER** CM yüzeyinde (`∃ f : E(S), ros f ≠ f`), Hodge izometrileri
`O_HS(T(S))` tüm aşkın endomorfizma cismini `ℚ`-vektör uzayı olarak gerer:
**`Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤`**! -/
theorem surface_cm_isometries_span_endT
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hCM : ∃ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f ≠ f) :
    Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤ := by
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have hRos := surface_endT_rosati_adjoint_and_conj_eigenvalue toSpecS h20
  let E := surfaceTranscendentalHodgeEndAlg toSpecS
  let ros := surfaceEndTRosati toSpecS
  have hros_invol : ∀ a : E, ros (ros a) = a := hRos.2.1
  have hros_one : ros 1 = 1 := hRos.2.2.1.1
  have hros_add : ∀ a b : E, ros (a + b) = ros a + ros b := hRos.2.2.1.2.1
  have hros_smul : ∀ (q : ℚ) (a : E), ros (q • a) = q • ros a := hRos.2.2.1.2.2.1
  have hros_sub : ∀ a b : E, ros (a - b) = ros a - ros b := fun a b ↦
    eq_sub_of_add_eq (by rw [← hros_add, sub_add_cancel])
  have hros_mul : ∀ a b : E, ros (a * b) = ros a * ros b := hRos.2.2.1.2.2.2
  -- 1. `O_HS(T(S))` çarpım altında kapalı ve `1 ∈ O_HS` olduğundan `span ℚ O_HS` bir `ℚ`-altcebiri!
  have h1_iso : (1 : E) ∈ surfaceTranscendentalHodgeIsometrySet toSpecS := by
    change (1 : E) * ros 1 = 1 ∧ ros 1 * 1 = 1
    exact ⟨by rw [hros_one, one_mul], by rw [hros_one, one_mul]⟩
  have hmul_iso : ∀ u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS,
      ∀ v ∈ surfaceTranscendentalHodgeIsometrySet toSpecS,
      u * v ∈ surfaceTranscendentalHodgeIsometrySet toSpecS := by
    intro u hu v hv
    have hlu : ros (u * v) * (u * v) = 1 := by
      rw [hros_mul]
      calc ros u * ros v * (u * v)
          = (ros u * u) * (ros v * v) := by
              rw [mul_assoc, ← mul_assoc (ros v), hE.1 (ros v) u, mul_assoc, ← mul_assoc]
        _ = 1 * 1 := by rw [hu.2, hv.2]
        _ = 1 := one_mul 1
    exact ⟨by rw [hE.1]; exact hlu, hlu⟩
  have hspan_mul : ∀ x ∈ Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS),
      ∀ y ∈ Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS),
      x * y ∈ Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => intro y _; rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact Submodule.add_mem _ (ha y hy) (hb y hy)
    | smul q a _ ha => intro y hy; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q (ha y hy)
    | mem u hu =>
      intro y hy
      induction hy using Submodule.span_induction with
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul q a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ha
      | mem v hv => exact Submodule.subset_span (hmul_iso u hu v hv)
  let A_iso : Subalgebra ℚ E :=
    { carrier := Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS)
      mul_mem' := fun ha hb ↦ hspan_mul _ ha _ hb
      one_mem' := Submodule.subset_span h1_iso
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun q ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ q (Submodule.subset_span h1_iso) }
  -- 2. Her çarpık `η ∈ E` (`ros η = -η`) `A_iso` içindedir!
  have hskew_mem : ∀ η : E, ros η = -η → η ∈ A_iso := by
    intro η hSkew
    obtain ⟨_, h1ne, u, hu_iso, _, h1plus, h1minus⟩ :=
      surface_cm_skew_one_add_ne_zero_and_cayley_isometry toSpecS h20 η hSkew
    have hu_mem : u ∈ A_iso := Submodule.subset_span hu_iso
    have h1pu_mem : 1 + u ∈ A_iso := A_iso.add_mem A_iso.one_mem hu_mem
    have h1mu_mem : 1 - u ∈ A_iso := A_iso.sub_mem A_iso.one_mem hu_mem
    have h1pu_ne : 1 + u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1plus
      have hlam := congrArg (surfaceEndTEigenvalueHom toSpecS h20) h1plus
      simp only [map_zero, map_smul, map_one, Rat.smul_def, mul_one] at hlam
      norm_num at hlam
    obtain ⟨inv1pu, hinv1pu_mem, hinv1pu_eq⟩ :=
      subalgebra_of_endT_inv_closed toSpecS h20 A_iso h1pu_mem h1pu_ne
    have hη_eq : η = (1 - u) * inv1pu := by
      have hmul_eq : (1 + u) * ((1 + η) * η) = (1 + u) * ((1 + η) * ((1 - u) * inv1pu)) := by
        calc (1 + u) * ((1 + η) * η)
            = ((1 + u) * (1 + η)) * η := (mul_assoc _ _ _).symm
          _ = (2 : ℚ) • η := by rw [h1plus, smul_mul_assoc, one_mul]
          _ = (1 - u) * (1 + η) := h1minus.symm
          _ = ((1 + u) * inv1pu) * ((1 - u) * (1 + η)) := by rw [hinv1pu_eq, one_mul]
          _ = (1 + u) * (inv1pu * ((1 - u) * (1 + η))) := mul_assoc _ _ _
          _ = (1 + u) * (((1 - u) * (1 + η)) * inv1pu) := by rw [hE.1 inv1pu]
          _ = (1 + u) * (((1 + η) * (1 - u)) * inv1pu) := by rw [hE.1 (1 - u) (1 + η)]
          _ = (1 + u) * ((1 + η) * ((1 - u) * inv1pu)) := by rw [mul_assoc (1 + η)]
      have hcancel : ∀ a b c : E, a ≠ 0 → a * b = a * c → b = c := by
        intro a b c ha0 hab
        obtain ⟨ainv, _, hainv⟩ := hE.2.1 a ha0
        calc b = (ainv * a) * b := by rw [hainv, one_mul]
          _ = ainv * (a * b) := mul_assoc _ _ _
          _ = ainv * (a * c) := by rw [hab]
          _ = (ainv * a) * c := (mul_assoc _ _ _).symm
          _ = c := by rw [hainv, one_mul]
      exact hcancel (1 + η) _ _ h1ne (hcancel (1 + u) _ _ h1pu_ne hmul_eq)
    rw [hη_eq]
    exact A_iso.mul_mem h1mu_mem hinv1pu_mem
  -- 3. `S` CM olduğundan sıfırsız çarpık `η₀ := f₀ - ros f₀ ≠ 0` vardır ⇒ her simetrik `a ∈ A_iso`!
  rcases hCM with ⟨f₀, hf₀⟩
  let η₀ : E := f₀ - ros f₀
  have hη₀_ne : η₀ ≠ 0 := fun h0 ↦ hf₀ (sub_eq_zero.mp h0).symm
  have hη₀_skew : ros η₀ = -η₀ := by
    dsimp only [η₀]; rw [hros_sub, hros_invol f₀]; abel
  have hη₀_mem : η₀ ∈ A_iso := hskew_mem η₀ hη₀_skew
  obtain ⟨η₀_inv, hη₀_inv_mem, hη₀_inv_eq⟩ :=
    subalgebra_of_endT_inv_closed toSpecS h20 A_iso hη₀_mem hη₀_ne
  rw [eq_top_iff]
  intro g _
  let gSym : E := (1 / 2 : ℚ) • (g + ros g)
  let gSkew : E := (1 / 2 : ℚ) • (g - ros g)
  have hg_split : g = gSym + gSkew := by
    dsimp only [gSym, gSkew]
    rw [← smul_add, show g + ros g + (g - ros g) = (2 : ℚ) • g by rw [two_smul]; abel, smul_smul]
    norm_num
  have hgSym_ros : ros gSym = gSym := by
    dsimp only [gSym]; rw [hros_smul, hros_add, hros_invol g, add_comm]
  have hgSkew_ros : ros gSkew = -gSkew := by
    dsimp only [gSkew]; rw [hros_smul, hros_sub, hros_invol g, ← smul_neg, neg_sub]
  have hprod_skew : ros (gSym * η₀) = -(gSym * η₀) := by
    rw [hros_mul, hgSym_ros, hη₀_skew]
    exact mul_neg gSym η₀
  have hgSym_mem : gSym ∈ A_iso := by
    have h1 : gSym * η₀ ∈ A_iso := hskew_mem (gSym * η₀) hprod_skew
    have heq : gSym = (gSym * η₀) * η₀_inv := by
      rw [mul_assoc, hη₀_inv_eq, mul_one]
    rw [heq]
    exact A_iso.mul_mem h1 hη₀_inv_mem
  have hgSkew_mem : gSkew ∈ A_iso := hskew_mem gSkew hgSkew_ros
  rw [hg_split]
  exact A_iso.add_mem hgSym_mem hgSkew_mem

/-- **CM YÜZEYİ CEBİRSEL HODGE İZOMETRİLERİ ⇒ TAM RESMİ CLAY HODGE (`S × S`)
(`surface_cm_selfProd_clayHodge_of_algIsometries`)**:
`h^{2,0}(S) = 1` olan herhangi bir CM yüzeyinde (`∃ f : E(S), ros f ≠ f`), her Hodge izometrisi
`u ∈ O_HS(T(S))` cebirsel bir yazışma (`α ∈ TrH(S × S) ∩ Alg²(S × S)`) tarafından indirgeniyorsa:
1. **`TrH(S × S) ≤ canonicalAlgebraicClasses 4 (S × S) 2`**,
2. Koşulsuz tam 4-katlı **`SatisfiesClayHodgeConjecture 4 (S × S)`** sağlanır! -/
theorem surface_cm_selfProd_clayHodge_of_algIsometries
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hCM : ∃ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f ≠ f)
    (hIsoAlg : ∀ u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS,
      ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
        surfaceTranscendentalHodgeToEnd toSpecS α = u) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    surfaceProdTranscendentalHodge toSpecS toSpecS ≤
      canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS) := by
  have hspan := surface_cm_isometries_span_endT toSpecS h20 hCM
  have hAll : ∀ g : surfaceTranscendentalHodgeEndAlg toSpecS,
      ∃ α : surfaceProdTranscendentalHodge toSpecS toSpecS,
        α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS toSpecS) 2 ∧
        (surfaceTranscendentalHodgeToEnd toSpecS α).val = g.val := by
    intro g
    have hmem : g ∈ Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) := by
      rw [hspan]; trivial
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, hαAlg, hαEq⟩ := hIsoAlg u hu
      exact ⟨α, hαAlg, congrArg Subtype.val hαEq⟩
    | zero =>
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨α, hαAlg, hαEq⟩ := ha
      obtain ⟨β, hβAlg, hβEq⟩ := hb
      refine ⟨α + β, Submodule.add_mem _ hαAlg hβAlg, ?_⟩
      rw [map_add]; exact congrArg₂ (· + ·) hαEq hβEq
    | smul q a _ ha =>
      obtain ⟨α, hαAlg, hαEq⟩ := ha
      refine ⟨q • α, Submodule.smul_mem _ q hαAlg, ?_⟩
      rw [map_smul]; exact congrArg (q • ·) hαEq
  exact surface_selfProd_clayHodge_of_alg_subalgebra_eq_top toSpecS
    (surfaceTranscendentalHodgeEndAlg toSpecS) le_rfl rfl (fun f hf ↦ hAll ⟨f, hf⟩)

end CMCayleyTransformAndIsometrySpan

-- === BÖLÜM 2: Tek-Bileşik (dim T < 27), Düşük-Çift (dim T ≤ 5) & Çift Asal-RM ===

section CompleteDimTClassification

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- Yardımcı: `h^{2,0}(S) = 1` iken `0 < dim_ℚ E(S)` ve `dim_ℚ E(S) ∣ dim_ℚ T(S)`. -/
private lemma endT_pos_and_dvd_dimT
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1) :
    0 < Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∧
    Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∣
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) := by
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  have hE := surface_endT_field_and_comm_of_h20_eq_one toSpecS h20
  have h1ne0 : (1 : surfaceTranscendentalHodgeEndAlg toSpecS) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using congrArg (surfaceEndTEigenvalueHom toSpecS h20) h0)
  have : Nontrivial (surfaceTranscendentalHodgeEndAlg toSpecS) := ⟨⟨1, 0, h1ne0⟩⟩
  exact ⟨Module.finrank_pos, hE.2.2⟩

/-- **TEK `dim_ℚ T(S) < 27` YÜZEYLERDE CM İMKÂNSIZ & ASAL-TEK-RM VEYA `dim E = 1`
(`surface_odd_lt27_noCM_and_prime_or_one_endT`)**:
`h^{2,0}(S) = 1`, `Odd (dim_ℚ T(S))` ve `dim_ℚ T(S) < 27` (özelde K3 Picard rankları
`ρ ∈ {1, 7, 13}` ⇒ `dim_ℚ T ∈ {21, 15, 9}`!) olan her yüzeyde:
1. **CM imkânsızdır**: `∀ f, ros f = f` ve `3 * dim_ℚ E(S) ≤ dim_ℚ T(S)`,
2. **Bileşik RM imkânsızdır**: `dim_ℚ E(S) = 1 ∨ (Nat.Prime (dim_ℚ E(S)) ∧ Odd (dim_ℚ E(S)))`
   (yani `dim_ℚ E(S) ∈ {1, 3, 5, 7}`!). -/
theorem surface_odd_lt27_noCM_and_prime_or_one_endT
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hOdd : Odd (Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)))
    (hLt : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) < 27) :
    (∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f) ∧
    3 * Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ≤
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ∧
    (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1 ∨
      (Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)) ∧
       Odd (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)))) := by
  have ⟨hE_pos, hdvd⟩ := endT_pos_and_dvd_dimT toSpecS h20
  have hRM : ∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f := by
    rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hrm, _, _⟩ | ⟨_, h2dvd⟩
    · exact hrm
    · exfalso
      have h2T : 2 ∣ Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) :=
        dvd_trans h2dvd hdvd
      rcases h2T with ⟨k, hk⟩
      rcases hOdd with ⟨m, hm⟩
      omega
  have h3le := surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM
  have hOddE : Odd (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)) := by
    rcases Nat.even_or_odd (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)) with
      ⟨r, hr⟩ | ho
    · exfalso
      have h2t : 2 ∣ Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) :=
        dvd_trans ⟨r, by omega⟩ hdvd
      rcases h2t with ⟨k, hk⟩
      rcases hOdd with ⟨m, hm⟩
      omega
    · exact ho
  have hEle8 : Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ≤ 8 := by omega
  refine ⟨hRM, h3le, ?_⟩
  set e := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
  rcases hOddE with ⟨m, hm⟩
  have hcases : e = 1 ∨ e = 3 ∨ e = 5 ∨ e = 7 := by omega
  rcases hcases with h | h | h | h
  · left; exact h
  · right; rw [h]; exact ⟨by decide, ⟨1, by omega⟩⟩
  · right; rw [h]; exact ⟨by decide, ⟨2, by omega⟩⟩
  · right; rw [h]; exact ⟨by decide, ⟨3, by omega⟩⟩

/-- **DÜŞÜK `dim_ℚ T(S) ≤ 5` (K3 `ρ ∈ {17, 18, 19, 20}`) EKSİKSİZ İKİLİK
(`surface_dimT_le_five_complete_dichotomy`)**:
`h^{2,0}(S) = 1` ve `dim_ℚ T(S) ≤ 5` iken gerçek RM imkânsızdır:
1. Ya **koşulsuz `dim_ℚ E(S) = 1` & `SatisfiesClayHodgeConjecture 4 (S × S)`**,
2. Ya da **CM (`∃ f, ros f ≠ f`, `2 ∣ dim_ℚ E(S)` ve `Submodule.span ℚ (O_HS(T(S))) = ⊤`)**! -/
theorem surface_dimT_le_five_complete_dichotomy
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hLe5 : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) ≤ 5) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1 ∧
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
    ((∃ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f ≠ f) ∧
      2 ∣ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∧
      Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤) := by
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hRM, _, _⟩ | ⟨hCM, h2dvd⟩
  · left
    have hE1 := (surface_no_trueRM_of_dimT_le_five toSpecS h20).1 hLe5 hRM
    have hTrLe : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1 := by
      have hle := (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).2; omega
    exact ⟨hE1, (surface_selfProd_clayHodge_of_endT_dim_le_one toSpecS hTrLe).1⟩
  · right
    exact ⟨hCM, h2dvd, surface_cm_isometries_span_endT toSpecS h20 hCM⟩

/-- **ÇİFT ASAL-RM-VEYA-CM (`dim_ℚ T(S) ∈ {6, 8, 10, 14}`, K3 `ρ ∈ {8, 12, 14, 16}`)
(`surface_even_primeRM_only_dichotomy`)**:
`dim_ℚ T(S) ∈ {6, 8, 10, 14}` olan her `h^{2,0}(S) = 1` yüzeyinde bileşik RM İMKÂNSIZDIR;
tam olarak üç durumdan biri geçerlidir:
1. **Koşulsuz `dim_ℚ E(S) = 1` & `SatisfiesClayHodgeConjecture 4 (S × S)`**,
2. **CM (`∃ f, ros f ≠ f`, `2 ∣ dim_ℚ E(S)` & `span ℚ O_HS = ⊤`)**,
3. **Asal kuadratik RM (`∀ f, ros f = f` & `dim_ℚ E(S) = 2`)**! -/
theorem surface_even_primeRM_only_dichotomy
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hDim : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 6 ∨
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 8 ∨
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 10 ∨
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 14) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 1 ∧
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
    ((∃ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f ≠ f) ∧
      2 ∣ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∧
      Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤) ∨
    ((∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f) ∧
      Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) = 2) := by
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have ⟨hE_pos, hdvd⟩ := endT_pos_and_dvd_dimT toSpecS h20
  rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hRM, _, _⟩ | ⟨hCM, h2dvd⟩
  · have h3le := surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM
    set e := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    have he12 : e = 1 ∨ e = 2 := by
      rcases hDim with h | h | h | h
      · rw [h] at h3le; omega
      · rw [h] at h3le; omega
      · rw [h] at hdvd h3le
        rcases hdvd with ⟨q, hq⟩
        have hcases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases hcases with he | he | he
        · left; exact he
        · right; exact he
        · rw [he] at hq; omega
      · rw [h] at hdvd h3le
        rcases hdvd with ⟨q, hq⟩
        have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
        rcases hcases with he | he | he | he
        · left; exact he
        · right; exact he
        · rw [he] at hq; omega
        · rw [he] at hq; omega
    rcases he12 with h1 | h2
    · left
      have hTrLe : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1 := by
        have hle := (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).2; omega
      exact ⟨h1, (surface_selfProd_clayHodge_of_endT_dim_le_one toSpecS hTrLe).1⟩
    · right; right; exact ⟨hRM, h2⟩
  · right; left
    exact ⟨hCM, h2dvd, surface_cm_isometries_span_endT toSpecS h20 hCM⟩

end CompleteDimTClassification

-- === BÖLÜM 3: Tüm 20 K3 Picard Rankının (ρ ∈ {1..20}) Eksiksiz 5-Katmanlı Sınıflandırması ===

section CompleteTwentyK3PicardClassification

variable {S : Scheme.{u}} (toSpecS : S ⟶ SpecComplex.{u})
  [SmoothOfRelativeDimension 2 toSpecS] [hprojS : IsProjectiveOverSpecC toSpecS]

/-- Yardımcı: `b₂(S) = 22` iken `ρ(S) + dim_ℚ T(S) = 22`. -/
private lemma k3_rho_add_dimT_eq_22
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22) :
    Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2)) +
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS) = 22 := by
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    smoothProjective_rationalSingularCohomology_finite (d := 2) (toSpecC := toSpecS) 2
  let NS : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) :=
    (smoothProjective_canonicalPureHodgeStructureEven (d := 2) (toSpecC := toSpecS) 1).hodgeClasses
  have hcompl : IsCompl NS (surfaceTranscendentalSubspace toSpecS) :=
    surface_H2_isCompl_ns_transcendental toSpecS
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq NS (surfaceTranscendentalSubspace toSpecS)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hb2] at hsum
  exact hsum.symm

/-- **TÜM 20 K3 PİCARD RANKININ (`1 ≤ ρ ≤ 20`) EKSİKSİZ 5-KATMANLI RESMİ CLAY SINIFLANDIRMASI
(`k3_complete_twenty_picard_rank_classification`)**:
`b₂(S) = 22`, `h^{2,0}(S) = 1` ve `1 ≤ ρ(S) ≤ 20` sağlayan **HER** cebirsel K3 yüzeyi
`S / Spec ℂ` tam olarak 5 ayrık katmandan birine düşer (`7 + 3 + 2 + 4 + 4 = 20`):
1. **Katman 1 (7 rank `ρ ∈ {3, 5, 9, 11, 15, 17, 19}`)**: Koşulsuz `dim E = 1` ve
   **`SatisfiesClayHodgeConjecture 4 (S × S)`**,
2. **Katman 2 (3 rank `ρ ∈ {1, 7, 13}`)**: CM yok, bileşik RM yok; ya koşulsuz Clay Hodge
   ya da tek-asal RM (`dim E ∈ {3, 5, 7}`),
3. **Katman 3 (2 rank `ρ ∈ {18, 20}`)**: Gerçek RM yok; ya koşulsuz Clay Hodge ya da `O_HS`-gerili
   CM (`ρ = 20` zorunlu CM `dim E = 2`),
4. **Katman 4 (4 rank `ρ ∈ {8, 12, 14, 16}`)**: Bileşik RM yok; ya koşulsuz Clay Hodge, ya
   `O_HS`-gerili CM, ya da asal kuadratik RM (`dim E = 2`),
5. **Katman 5 (4 rank `ρ ∈ {2, 4, 6, 10}`)**: Bileşik RM'nin (`dim E ∈ {4, 6}`) mümkün olabildiği
   **YALNIZCA 4** K3 Picard rankı! -/
theorem k3_complete_twenty_picard_rank_classification
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20) :
    let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
      (toSpecC := toSpecS) 1).hodgeClasses :
      Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
    let e := Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS)
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    -- Katman 1 (7 rank): koşulsuz Clay Hodge
    ((ρ = 3 ∨ ρ = 5 ∨ ρ = 9 ∨ ρ = 11 ∨ ρ = 15 ∨ ρ = 17 ∨ ρ = 19) ∧
      e = 1 ∧ SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
    -- Katman 2 (3 rank): tek-bileşik, CM yok, yalnız asal-tek RM veya Clay Hodge
    ((ρ = 1 ∨ ρ = 7 ∨ ρ = 13) ∧
      (∀ f, surfaceEndTRosati toSpecS f = f) ∧
      ((e = 1 ∧ SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
       (Nat.Prime e ∧ Odd e))) ∨
    -- Katman 3 (2 rank): düşük-çift, gerçek RM yok, koşulsuz Clay Hodge veya O_HS-gerili CM
    ((ρ = 18 ∨ ρ = 20) ∧
      ((e = 1 ∧ SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
       ((∃ f, surfaceEndTRosati toSpecS f ≠ f) ∧ 2 ∣ e ∧
         Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤))) ∨
    -- Katman 4 (4 rank): çift, bileşik RM yok, koşulsuz Clay Hodge / O_HS-gerili CM / asal-2 RM
    ((ρ = 8 ∨ ρ = 12 ∨ ρ = 14 ∨ ρ = 16) ∧
      ((e = 1 ∧ SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS toSpecS)) ∨
       ((∃ f, surfaceEndTRosati toSpecS f ≠ f) ∧ 2 ∣ e ∧
         Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤) ∨
       ((∀ f, surfaceEndTRosati toSpecS f = f) ∧ e = 2))) ∨
    -- Katman 5 (yalnız 4 rank): bileşik RM'ye açık tek kalan 4 Picard rankı!
    ((ρ = 2 ∨ ρ = 4 ∨ ρ = 6 ∨ ρ = 10) ∧
      (((∀ f, surfaceEndTRosati toSpecS f = f) ∧
          3 * e ≤ Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)) ∨
       ((∃ f, surfaceEndTRosati toSpecS f ≠ f) ∧ 2 ∣ e ∧
         Submodule.span ℚ (surfaceTranscendentalHodgeIsometrySet toSpecS) = ⊤))) := by
  dsimp only at hRhoRange ⊢
  have : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS toSpecS) :=
    instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
  have hsum := k3_rho_add_dimT_eq_22 toSpecS hb2
  set ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
    (toSpecC := toSpecS) 1).hodgeClasses :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
  set t := Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS)
  have hpart :
      (ρ = 3 ∨ ρ = 5 ∨ ρ = 9 ∨ ρ = 11 ∨ ρ = 15 ∨ ρ = 17 ∨ ρ = 19) ∨
      (ρ = 1 ∨ ρ = 7 ∨ ρ = 13) ∨
      (ρ = 18 ∨ ρ = 20) ∨
      (ρ = 8 ∨ ρ = 12 ∨ ρ = 14 ∨ ρ = 16) ∨
      (ρ = 2 ∨ ρ = 4 ∨ ρ = 6 ∨ ρ = 10) := by omega
  rcases hpart with hT1 | hT2 | hT3 | hT4 | hT5
  · left
    have h7 := k3_seven_picard_ranks_unconditional_clayHodge toSpecS hb2 h20 hT1
    have hPrimeOdd : Nat.Prime t ∧ t ≠ 2 := by
      rcases hT1 with h | h | h | h | h | h | h
      · rw [show t = 19 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 17 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 13 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 11 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 7 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 5 by omega]; exact ⟨by decide, by decide⟩
      · rw [show t = 3 by omega]; exact ⟨by decide, by decide⟩
    exact ⟨hT1, surface_endT_dim_eq_one_of_oddPrime_dimT toSpecS h20 hPrimeOdd.1 hPrimeOdd.2,
      h7.1⟩
  · right; left
    have hOdd : Odd t := by
      rcases hT2 with h | h | h
      · exact ⟨10, by omega⟩
      · exact ⟨7, by omega⟩
      · exact ⟨4, by omega⟩
    have hres := surface_odd_lt27_noCM_and_prime_or_one_endT toSpecS h20 hOdd (by omega)
    refine ⟨hT2, hres.1, ?_⟩
    rcases hres.2.2 with h1 | hp
    · left
      have hTrLe : Module.finrank ℚ (surfaceProdTranscendentalHodge toSpecS toSpecS) ≤ 1 := by
        have hle := (surface_transcendentalHodge_finrank_le_endT_finrank toSpecS).2; omega
      exact ⟨h1, (surface_selfProd_clayHodge_of_endT_dim_le_one toSpecS hTrLe).1⟩
    · right; exact hp
  · right; right; left
    have hLe5 : t ≤ 5 := by rcases hT3 with h | h <;> omega
    exact ⟨hT3, surface_dimT_le_five_complete_dichotomy toSpecS h20 hLe5⟩
  · right; right; right; left
    have hD : t = 6 ∨ t = 8 ∨ t = 10 ∨ t = 14 := by rcases hT4 with h | h | h | h <;> omega
    exact ⟨hT4, surface_even_primeRM_only_dichotomy toSpecS h20 hD⟩
  · right; right; right; right
    refine ⟨hT5, ?_⟩
    rcases surface_endT_rosati_dichotomy toSpecS h20 with ⟨hRM, _, _⟩ | ⟨hCM, h2dvd⟩
    · left; exact ⟨hRM, surface_trueRM_forces_dim_over_endT_ge_three toSpecS h20 hRM⟩
    · right; exact ⟨hCM, h2dvd, surface_cm_isometries_span_endT toSpecS h20 hCM⟩

/-- **16/20 K3 PİCARD RANKINDA BİLEŞİK RM İMKÂNSIZLIĞI TEOREMİ
(`k3_sixteen_picard_ranks_no_composite_RM`)**:
`b₂(S) = 22`, `h^{2,0}(S) = 1`, `1 ≤ ρ(S) ≤ 20` olan her K3 yüzeyinde `ρ(S) ∉ {2, 4, 6, 10}` ise
(20 Picard rankının **16/20**'si!) bileşik gerçek çarpım (`∀ f, ros f = f` ve `2 ≤ dim E` ve
`¬ Nat.Prime (dim E)`) **KESİNLİKLE İMKÂNSIZDIR**! -/
theorem k3_sixteen_picard_ranks_no_composite_RM
    (hb2 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2) = 22)
    (h20 : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS) 2).hodgePiece 2) = 1)
    (hRhoRange :
      let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := toSpecS) 1).hodgeClasses :
        Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS)) 2))
      1 ≤ ρ ∧ ρ ≤ 20 ∧ ρ ≠ 2 ∧ ρ ≠ 4 ∧ ρ ≠ 6 ∧ ρ ≠ 10) :
    ¬ ((∀ f : surfaceTranscendentalHodgeEndAlg toSpecS, surfaceEndTRosati toSpecS f = f) ∧
       2 ≤ Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS) ∧
       ¬ Nat.Prime (Module.finrank ℚ (surfaceTranscendentalHodgeEndAlg toSpecS))) := by
  dsimp only at hRhoRange
  rintro ⟨hRM, hGe2, hNotPrime⟩
  have hcl := k3_complete_twenty_picard_rank_classification toSpecS hb2 h20
    ⟨hRhoRange.1, hRhoRange.2.1⟩
  rcases hcl with ⟨_, h1, _⟩ | ⟨_, _, h1 | hp⟩ | ⟨_, h1 | hcm⟩ | ⟨_, h1 | hcm | h2⟩ | ⟨hT5, _⟩
  · omega
  · omega
  · exact hNotPrime hp.1
  · omega
  · rcases hcm.1 with ⟨f, hf⟩; exact hf (hRM f)
  · omega
  · rcases hcm.1 with ⟨f, hf⟩; exact hf (hRM f)
  · rw [h2.2] at hNotPrime; exact hNotPrime (by decide)
  · rcases hT5 with h | h | h | h
    · exact hRhoRange.2.2.1 h
    · exact hRhoRange.2.2.2.1 h
    · exact hRhoRange.2.2.2.2.1 h
    · exact hRhoRange.2.2.2.2.2 h

/-- **FAZ 52C ANA SENTEZİ: CM CAYLEY GERME + 20-RANK SINIFLANDIRMA + EŞİT-PİCARD `S₁ × S₂`
(`k3_equalPicard_pair_complete_classification_synthesis`)**:
Resmi sıfır-serbest-alanlı `ClayMillenniumHodgeConjecture` hedefi üzerinde:
1. `S₁` üzerinde her CM durumunda `O_HS(T(S₁))` tüm `E(S₁)`'yi gerer ve cebirsel Hodge izometrileri
   tam `SatisfiesClayHodgeConjecture 4 (S₁ × S₁)` verir,
2. `S₁` bir K3 yüzeyi (`b₂ = 22`, `1 ≤ ρ ≤ 20`) ise `ρ ∉ {2, 4, 6, 10}` (**16/20**) iken
   bileşik RM imkânsızdır,
3. Eşit-Picard sıfırsız morfizma `f : S₁ ⟶ S₂` (`dim T(S₁) = dim T(S₂)`, `f^*|_{T(S₂)} ≠ 0`)
   altında `S₁ × S₁` üzerindeki her CM-Cayley veya Katman-1 Clay Hodge sonucu doğrudan
   **`SatisfiesClayHodgeConjecture 4 (S₁ × S₂)`** olarak aktarılır! -/
theorem k3_equalPicard_pair_complete_classification_synthesis {S₁ S₂ : Scheme.{u}}
    (toSpecS₁ : S₁ ⟶ SpecComplex.{u}) (toSpecS₂ : S₂ ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 2 toSpecS₁] [SmoothOfRelativeDimension 2 toSpecS₂]
    [IsProjectiveOverSpecC toSpecS₁] [IsProjectiveOverSpecC toSpecS₂]
    (h20₁ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₁) 2).hodgePiece 2) = 1)
    (h20₂ : Module.finrank ℂ ((smoothProjective_canonicalPureHodgeStructure (d := 2)
      (toSpecC := toSpecS₂) 2).hodgePiece 2) = 1)
    (hDimEq : Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₁) =
      Module.finrank ℚ (surfaceTranscendentalSubspace toSpecS₂))
    (f : S₁ ⟶ S₂) (hf : f ≫ toSpecS₂ = toSpecS₁)
    (hNonZero : ∃ v ∈ surfaceTranscendentalSubspace toSpecS₂,
      smoothProjective_pullback (d₁ := 2) (d₂ := 2) f hf 2 v ≠ 0) :
    letI : SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecS₁ toSpecS₂) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 2)
    -- 1. CM + cebirsel Hodge izometrileri ⇒ `S₁ × S₂` resmi Clay Hodge!
    ((∃ g : surfaceTranscendentalHodgeEndAlg toSpecS₁, surfaceEndTRosati toSpecS₁ g ≠ g) →
      (∀ u ∈ surfaceTranscendentalHodgeIsometrySet toSpecS₁,
        ∃ α : surfaceProdTranscendentalHodge toSpecS₁ toSpecS₁,
          α.val ∈ canonicalAlgebraicClasses (2 + 2) (fiberProdToSpecC toSpecS₁ toSpecS₁) 2 ∧
          surfaceTranscendentalHodgeToEnd toSpecS₁ α = u) →
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂)) ∧
    -- 2. K3 `ρ(S₁) ∈ {3, 5, 9, 11, 15, 17, 19}` ⇒ koşulsuz `S₁ × S₂` resmi Clay Hodge!
    (Module.finrank ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2) = 22 →
      (let ρ := Module.finrank ℚ ((smoothProjective_canonicalPureHodgeStructureEven (d := 2)
          (toSpecC := toSpecS₁) 1).hodgeClasses :
          Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecS₁)) 2));
        ρ = 3 ∨ ρ = 5 ∨ ρ = 9 ∨ ρ = 11 ∨ ρ = 15 ∨ ρ = 17 ∨ ρ = 19) →
      SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecS₁ toSpecS₂)) := by
  dsimp only
  refine ⟨fun hCM hIsoAlg ↦ ?_, fun hb2 hRho7 ↦ ?_⟩
  · have h11 := (surface_cm_selfProd_clayHodge_of_algIsometries toSpecS₁ h20₁ hCM hIsoAlg).2
    exact (surface_prod_equalPicard_clayHodge_of_morphism_and_algEnd toSpecS₁ toSpecS₂ h20₂ hDimEq
      f hf hNonZero h11).1
  · have h11 := (k3_seven_picard_ranks_unconditional_clayHodge toSpecS₁ hb2 h20₁ hRho7).1
    exact (surface_prod_equalPicard_clayHodge_of_morphism_and_algEnd toSpecS₁ toSpecS₂ h20₂ hDimEq
      f hf hNonZero h11).1

end CompleteTwentyK3PicardClassification

end HodgeConjecture.Research
