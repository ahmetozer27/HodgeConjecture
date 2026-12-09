/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.ChernTwoHyperholomorphicAttack
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Faz 37: Brauer Sınıfı, Kuaterniyon Cebiri ve Projektif Hiperholomorfik Azumaya Cebiri

Faz 36'da `δ(h) ∉ N_{K/ℚ}(K^×)` olduğunda (`(ℚ(i), 3)` ve `(ℚ(√-3), 2)`) bükülmemiş K3 iniş
involüsyonunun yok olduğunu kanıtladık. Bu modül aynı engeli (yapay `ℚ(√δ)` genişlemesine
kaçmadan) kuaterniyon cebiri `(-d, δ)_ℚ`, endomorfizm Azumaya cebiri `A = End(E)` ve onun
`c_2(A)` sınıfı üzerinden inceler.

## Dört Bölüm (`0 sorry`, `0 axiom`, `0 opaque`)

1. **Bölüm 1 — Kuaterniyon cebiri köprüsü** (tamamen kanıtlı):
   - `QuatAlg.HasZeroDivisor (-d) δ ↔ IsQuadNorm d δ` (`hasZeroDivisor_iff_isQuadNorm`),
   - `K3 iniş involüsyonu vardır ↔ (-d, δ)_ℚ bölünmüştür` (`no_k3DescentInvolution_iff_...`),
   - `(-1, 3)_ℚ` ve `(-3, 2)_ℚ` sıfır böleni olmayan bölümlü cebirlerdir,
   - **Dürüstlük bulgusu:** her kuaterniyon cebiri `ℂ` üzerinde bölünür
     (`quat_splits_over_complex`); yani `ℚ` üzerindeki aritmetik Brauer sınıfı karmaşık
     varyetede doğrudan bir Brauer sınıfı DEĞİLDİR.
2. **Bölüm 2 — `c_2(A)` kaldırması** (tamamen kanıtlı, Bertini yüzeyi veri olarak):
   - `c_1(End E) = 0`, `c_2(End E) = Δ(E)` (bölme ilkesi formülünden türetilir),
   - `Δ(E)` biçimsel B-alanı bükümünden bağımsızdır (`bogomolovDiscriminant_formalTwist_...`),
   - `c_2(A) = [S] - q H²` ve `[S]` cebirseldir, `⟨c_2(A), α⟩ ≠ 0 ⇒ α ∉ Phantom`.
3. **Bölüm 3 — Projektif hiperholomorfik transfer** (koşullu, girdiler açık yazılı):
   - `⟨c_2(A_t), τα₀⟩ = ⟨c_2(A_0), α₀⟩`, dolayısıyla `τα₀ ∉ Phantom`,
   - transferin ZORUNLU koşulu: `τ c_2(A_0) + q H²` cebirsel olmalıdır.
4. **Bölüm 4 — Sentez ve kalan engeller** (`brauerAzumaya_frontier`).

## Kalan Somut Engeller (gizlenmeden)

- **R1:** `(-d, δ)_ℚ` karmaşık varyetede bölünür; Azumaya sınıfı `H²(X, 𝒪^*)_tors` içinde
  transandantal kafesten gelmelidir. `(-d, δ)_ℚ` ile bu sınıf arasındaki bağ KURULMADI.
- **R2:** Özel liflerde `⟨Δ(A_0), α₀⟩ ≠ 0` veren `A_0` varlığı (Kummer/Mukai) AÇIK.
- **R3:** `F^{0,2} = 0 ⇒ A_t` deforme olur (Verbitsky/Markman) formalize EDİLMEDİ;
  `flat_c₂` alanı girdidir.
- **R4:** Dejenerelik yüzeyinin pürüzsüzlüğü (Kleiman–Bertini) girdidir.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === BÖLÜM 1: Kuaterniyon Cebiri (-d, δ) ve Brauer Sınıfı Köprüsü ===

/-- Genelleştirilmiş kuaterniyon cebiri `(a, b)_R` (`i² = a`, `j² = b`, `ij = -ji`),
`R` üzerinde 4 bileşenli: `x0 + x1 i + x2 j + x3 ij`. -/
@[ext]
structure QuatAlg (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R

namespace QuatAlg

section CommRingPart

variable {R : Type*} [CommRing R]

/-- Sıfır elemanı. -/
def zero : QuatAlg R := ⟨0, 0, 0, 0⟩

/-- Sıfırdan farklılık (bileşen bazlı, `Zero` örneği gerektirmeden). -/
def NonzeroQ (x : QuatAlg R) : Prop := ¬ (x.x0 = 0 ∧ x.x1 = 0 ∧ x.x2 = 0 ∧ x.x3 = 0)

/-- `(a, b)` kuaterniyon çarpımı. -/
def mul (a b : R) (x y : QuatAlg R) : QuatAlg R where
  x0 := x.x0 * y.x0 + a * x.x1 * y.x1 + b * x.x2 * y.x2 - a * b * x.x3 * y.x3
  x1 := x.x0 * y.x1 + x.x1 * y.x0 - b * x.x2 * y.x3 + b * x.x3 * y.x2
  x2 := x.x0 * y.x2 + x.x2 * y.x0 + a * x.x1 * y.x3 - a * x.x3 * y.x1
  x3 := x.x0 * y.x3 + x.x3 * y.x0 + x.x1 * y.x2 - x.x2 * y.x1

/-- Kuaterniyon eşleniği. -/
def conj (x : QuatAlg R) : QuatAlg R := ⟨x.x0, -x.x1, -x.x2, -x.x3⟩

/-- İndirgenmiş norm `x0² - a x1² - b x2² + ab x3²`. -/
def nrm (a b : R) (x : QuatAlg R) : R :=
  x.x0 ^ 2 - a * x.x1 ^ 2 - b * x.x2 ^ 2 + a * b * x.x3 ^ 2

/-- Sıfır bölenli (yani `M₂` ile bölünmüş) olma: Brauer sınıfının aşikâr olması ölçütü. -/
def HasZeroDivisor (a b : R) : Prop :=
  ∃ x y : QuatAlg R, NonzeroQ x ∧ NonzeroQ y ∧ mul a b x y = zero

/-- `x · x̄ = nrm(x)`. -/
theorem mul_conj_self (a b : R) (x : QuatAlg R) :
    mul a b x (conj x) = ⟨nrm a b x, 0, 0, 0⟩ := by
  ext <;> (dsimp only [mul, conj, nrm]; ring)

/-- İndirgenmiş norm çarpımsaldır. -/
theorem nrm_mul (a b : R) (x y : QuatAlg R) :
    nrm a b (mul a b x y) = nrm a b x * nrm a b y := by
  dsimp only [nrm, mul]; ring

end CommRingPart

section FieldPart

variable {K : Type*} [Field K]

/-- Sıfır bölen varlığı ⇔ sıfırdan farklı izotropik eleman varlığı. -/
theorem hasZeroDivisor_iff_isotropic (a b : K) :
    HasZeroDivisor a b ↔ ∃ x : QuatAlg K, NonzeroQ x ∧ nrm a b x = 0 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have h := nrm_mul a b x y
    have hz : nrm a b (zero : QuatAlg K) = 0 := by dsimp only [nrm, zero]; ring
    rw [hxy, hz] at h
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact ⟨x, hx, h0⟩
    · exact ⟨y, hy, h0⟩
  · rintro ⟨x, hx, hn⟩
    refine ⟨x, conj x, hx, ?_, ?_⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact hx ⟨h0, neg_eq_zero.mp h1, neg_eq_zero.mp h2, neg_eq_zero.mp h3⟩
    · rw [mul_conj_self, hn]; rfl

end FieldPart

end QuatAlg

/-- Yardımcı: `d > 0` iken `u² + d v² = 0 ⇒ u = v = 0`. -/
private lemma b37_sq_add_mul_sq_eq_zero {d : ℚ} (hd : 0 < d) {u v : ℚ}
    (h : u ^ 2 + d * v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have hu : u ^ 2 = 0 := by linarith [sq_nonneg u, mul_nonneg hd.le (sq_nonneg v)]
  have hv : d * v ^ 2 = 0 := by linarith [sq_nonneg u, mul_nonneg hd.le (sq_nonneg v)]
  refine ⟨(pow_eq_zero_iff two_ne_zero).mp hu, ?_⟩
  have hv2 : v ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left hd.ne'
  exact (pow_eq_zero_iff two_ne_zero).mp hv2

/-- **KUATERNİYON–NORM KÖPRÜSÜ (`hasZeroDivisor_iff_isQuadNorm`)**:
`(-d, δ)_ℚ` cebirinin sıfır böleni vardır **ancak ve ancak** `δ ∈ N_{ℚ(√-d)/ℚ}`. -/
theorem hasZeroDivisor_iff_isQuadNorm (d δ : ℚ) (hd : 0 < d) :
    QuatAlg.HasZeroDivisor (-d) δ ↔ IsQuadNorm d δ := by
  rw [QuatAlg.hasZeroDivisor_iff_isotropic]
  constructor
  · rintro ⟨x, hx, hn⟩
    dsimp only [QuatAlg.nrm] at hn
    have hkey : x.x0 ^ 2 + d * x.x1 ^ 2 = δ * (x.x2 ^ 2 + d * x.x3 ^ 2) := by
      linear_combination hn
    have hw : x.x2 ^ 2 + d * x.x3 ^ 2 ≠ 0 := by
      intro hw
      have hz : x.x0 ^ 2 + d * x.x1 ^ 2 = 0 := by rw [hkey, hw, mul_zero]
      obtain ⟨e2, e3⟩ := b37_sq_add_mul_sq_eq_zero hd hw
      obtain ⟨e0, e1⟩ := b37_sq_add_mul_sq_eq_zero hd hz
      exact hx ⟨e0, e1, e2, e3⟩
    generalize hN : x.x2 ^ 2 + d * x.x3 ^ 2 = N at hkey hw
    have hid : (x.x0 * x.x2 + d * x.x1 * x.x3) ^ 2 + d * (x.x1 * x.x2 - x.x0 * x.x3) ^ 2 =
        (x.x0 ^ 2 + d * x.x1 ^ 2) * N := by
      rw [← hN]; ring
    refine ⟨((x.x0 * x.x2 + d * x.x1 * x.x3) * N⁻¹, (x.x1 * x.x2 - x.x0 * x.x3) * N⁻¹), ?_⟩
    dsimp only [qnorm]
    calc ((x.x0 * x.x2 + d * x.x1 * x.x3) * N⁻¹) ^ 2 +
          d * ((x.x1 * x.x2 - x.x0 * x.x3) * N⁻¹) ^ 2
        = ((x.x0 * x.x2 + d * x.x1 * x.x3) ^ 2 + d * (x.x1 * x.x2 - x.x0 * x.x3) ^ 2) *
            (N⁻¹) ^ 2 := by ring
      _ = (δ * N) * N * (N⁻¹) ^ 2 := by rw [hid, hkey]
      _ = δ * (N * N⁻¹) ^ 2 := by ring
      _ = δ := by rw [mul_inv_cancel₀ hw, one_pow, mul_one]
  · rintro ⟨z, hz⟩
    refine ⟨⟨z.1, z.2, 1, 0⟩, ?_, ?_⟩
    · rintro ⟨_, _, h, _⟩
      exact one_ne_zero h
    · dsimp only [QuatAlg.nrm]
      dsimp only [qnorm] at hz
      linear_combination hz

/-- **K3 İNİŞ İNVOLÜSYONU ⇔ KUATERNİYON CEBİRİ BÖLÜNMÜŞ
(`k3DescentInvolution_exists_iff_quat_splits`)**:
`(λ ⋆_h)² = id` involüsyonu vardır ⇔ `(-d, δ(h))_ℚ` sıfır bölenlidir. -/
theorem k3DescentInvolution_exists_iff_quat_splits (d c₀ c₁ c₂ c₃ : ℚ) (hd : 0 < d)
    (hδ : c₀ * c₁ * c₂ * c₃ ≠ 0) :
    (∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
        scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) = ξ) ↔
      QuatAlg.HasZeroDivisor (-d) (c₀ * c₁ * c₂ * c₃) :=
  (exists_k3DescentInvolution_iff_disc_is_norm d c₀ c₁ c₂ c₃ hδ).trans
    (hasZeroDivisor_iff_isQuadNorm d _ hd).symm

/-- **İNİŞ İNVOLÜSYONU YOK ⇔ `(-d, δ)_ℚ` BÖLÜMLÜ CEBİR
(`no_k3DescentInvolution_iff_quat_division`)**. -/
theorem no_k3DescentInvolution_iff_quat_division (d c₀ c₁ c₂ c₃ : ℚ) (hd : 0 < d)
    (hδ : c₀ * c₁ * c₂ * c₃ ≠ 0) :
    (¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
        scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) = ξ) ↔
      ¬ QuatAlg.HasZeroDivisor (-d) (c₀ * c₁ * c₂ * c₃) :=
  not_congr (k3DescentInvolution_exists_iff_quat_splits d c₀ c₁ c₂ c₃ hd hδ)

/-- **`(-1, 3)_ℚ` BÖLÜMLÜ CEBİRDİR** (`K = ℚ(i)`, `δ = 3`). -/
theorem quat_neg1_three_isDivision : ¬ QuatAlg.HasZeroDivisor (-1 : ℚ) 3 := by
  have h := hasZeroDivisor_iff_isQuadNorm 1 3 one_pos
  rw [h]
  exact not_isQuadNorm_one_three

/-- **`(-3, 2)_ℚ` BÖLÜMLÜ CEBİRDİR** (`K = ℚ(√-3)`, `δ = 2`). -/
theorem quat_neg3_two_isDivision : ¬ QuatAlg.HasZeroDivisor (-3 : ℚ) 2 := by
  have h := hasZeroDivisor_iff_isQuadNorm 3 2 (by norm_num)
  rw [h]
  exact not_isQuadNorm_three_two

/-- `δ = 1` (norm) durumunda cebir her `d` için bölünmüştür (Markman'ın çalıştığı bölge). -/
theorem quat_splits_of_disc_one (d : ℚ) : QuatAlg.HasZeroDivisor (-d) (1 : ℚ) := by
  refine ⟨⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ?_, ?_, ?_⟩
  · rintro ⟨h, _, _, _⟩
    exact one_ne_zero h
  · rintro ⟨h, _, _, _⟩
    exact one_ne_zero h
  · ext <;> (dsimp only [QuatAlg.mul, QuatAlg.zero]; ring)

/-- **DÜRÜSTLÜK BULGUSU (`quat_splits_over_complex`)**: `ℂ` üzerinde HER kuaterniyon cebiri
bölünür. Dolayısıyla `ℚ` üzerindeki `(-d, δ)` Brauer sınıfı karmaşık varyetede
doğrudan bir Brauer sınıfı vermez. -/
theorem quat_splits_over_complex (a b : ℂ) : QuatAlg.HasZeroDivisor a b := by
  rw [QuatAlg.hasZeroDivisor_iff_isotropic]
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare a
  refine ⟨⟨s, 1, 0, 0⟩, ?_, ?_⟩
  · rintro ⟨_, h, _, _⟩
    exact one_ne_zero h
  · dsimp only [QuatAlg.nrm]
    rw [hs]; ring

-- === BÖLÜM 2: Azumaya Cebiri A = End(E) ve c₂(A) Kaldırması ===

section AzumayaChern

/-- `H^k(X(ℂ), ℚ)` kısaltması. -/
abbrev CohDeg {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) [IsProjectiveOverSpecC toSpecX]
    (k : ℕ) :=
  RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k

/-- `H² × H² → H⁴` kesişim çarpımı. -/
def cup22 {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecX]
    (u v : CohDeg toSpecX 2) : CohDeg toSpecX 4 :=
  rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 u v

variable {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecX]

theorem cup22_add_left (u u' v : CohDeg toSpecX 2) :
    cup22 (u + u') v = cup22 u v + cup22 u' v := by
  unfold cup22; rw [map_add, LinearMap.add_apply]

theorem cup22_add_right (u v v' : CohDeg toSpecX 2) :
    cup22 u (v + v') = cup22 u v + cup22 u v' := by
  unfold cup22; rw [map_add]

theorem cup22_smul_left (q : ℚ) (u v : CohDeg toSpecX 2) :
    cup22 (q • u) v = q • cup22 u v := by
  unfold cup22; rw [map_smul, LinearMap.smul_apply]

theorem cup22_smul_right (q : ℚ) (u v : CohDeg toSpecX 2) :
    cup22 u (q • v) = q • cup22 u v := by
  unfold cup22; rw [map_smul]

theorem cup22_neg_left (u v : CohDeg toSpecX 2) : cup22 (-u) v = -cup22 u v := by
  unfold cup22; rw [map_neg, LinearMap.neg_apply]

theorem cup22_neg_right (u v : CohDeg toSpecX 2) : cup22 u (-v) = -cup22 u v := by
  unfold cup22; rw [map_neg]

theorem cup22_zero_left (v : CohDeg toSpecX 2) : cup22 0 v = 0 := by
  unfold cup22; rw [map_zero, LinearMap.zero_apply]

/-- Yardımcı: `cohomCast` `m = m` boyunca özdeşliktir. -/
private lemma b37_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- Derece-2 sınıflar için kesişim çarpımı değişmelidir. -/
theorem cup22_comm [SmoothOfRelativeDimension 4 toSpecX]
    (u v : CohDeg toSpecX 2) : cup22 u v = cup22 v u := by
  have hcomm := smoothProjective_cup_comm (d := 4) (toSpecC := toSpecX) u v
  have hev : Even (2 * 2) := ⟨2, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  exact hcomm.symm.trans (b37_cohomCast_self _ _)

/-- Bogomolov diskriminantının `cup22` biçimi. -/
theorem bogomolovDiscriminant_eq_cup22 (r : ℚ)
    (c₁ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    bogomolovDiscriminant r c₁ c₂ = (2 * r) • c₂ - (r - 1) • cup22 c₁ c₁ := rfl

/-- Tensör çarpımının birinci Chern sınıfı: `c₁(E ⊗ F) = rk F · c₁(E) + rk E · c₁(F)`. -/
def tensorChernOne (rE rF : ℚ) (a b : CohDeg toSpecX 2) : CohDeg toSpecX 2 :=
  rF • a + rE • b

/-- Tensör çarpımının ikinci Chern sınıfı (bölme ilkesi formülü; girdi olarak alınır). -/
def tensorChernTwo (rE rF : ℚ) (a₁ b₁ : CohDeg toSpecX 2) (a₂ b₂ : CohDeg toSpecX 4) :
    CohDeg toSpecX 4 :=
  rF • a₂ + rE • b₂ + (rF * (rF - 1) / 2) • cup22 a₁ a₁ +
    (rE * (rE - 1) / 2) • cup22 b₁ b₁ + (rE * rF - 1) • cup22 a₁ b₁

/-- **`c₁(End E) = 0`** (`End E = E ⊗ E^∨`, `c₁(E^∨) = -c₁(E)`). -/
theorem tensorChernOne_end_eq_zero (r : ℚ) (c₁ : CohDeg toSpecX 2) :
    tensorChernOne r r c₁ (-c₁) = 0 := by
  unfold tensorChernOne; module

/-- **`c₂(End E) = Δ(E)`** (`c₂(E^∨) = c₂(E)`): endomorfizm Azumaya cebirinin ikinci Chern
sınıfı, Bogomolov diskriminantına eşittir. -/
theorem tensorChernTwo_end_eq_bogomolov (r : ℚ)
    (c₁ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    tensorChernTwo r r c₁ (-c₁) c₂ c₂ = bogomolovDiscriminant r c₁ c₂ := by
  rw [bogomolovDiscriminant_eq_cup22]
  unfold tensorChernTwo
  simp only [cup22_neg_left, cup22_neg_right, neg_neg, smul_neg]
  module

/-- **`Δ(E)` BİÇİMSEL B-ALANI BÜKÜMÜNDEN BAĞIMSIZDIR**:
`E ↦ E ⊗ L` (`c₁(L) = ℓ`, biçimsel) altında `Δ` değişmez; böylece bükülü demetin `c₁, c₂`
sınıfları yalnızca `ℚ`-katsayılı seçilse de `c₂(End E)` iyi tanımlıdır. -/
theorem bogomolovDiscriminant_formalTwist_invariant [SmoothOfRelativeDimension 4 toSpecX]
    (r : ℚ) (c₁ ℓ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    bogomolovDiscriminant r (c₁ + r • ℓ)
        (c₂ + (r - 1) • cup22 c₁ ℓ + (r * (r - 1) / 2) • cup22 ℓ ℓ) =
      bogomolovDiscriminant r c₁ c₂ := by
  rw [bogomolovDiscriminant_eq_cup22, bogomolovDiscriminant_eq_cup22]
  simp only [cup22_add_left, cup22_add_right, cup22_smul_left, cup22_smul_right]
  rw [cup22_comm ℓ c₁]
  module

/-- **Azumaya Cebiri Verisi (`AzumayaBundleData`)**: `β`-bükülü rank-`r` bir `E` demetinin
(biçimsel `ℚ`-katsayılı) `c₁, c₂` sınıfları ve `A = End(E)` bükülmemiş cebirsel vektör
demetinin (rank `r²`, `c₁(A) = 0`) Serre bükümü `A(k)` için pürüzsüz dejenerelik yüzeyi
`S² → X⁴` (`[S] = c₂(A(k))`; Kleiman–Bertini girdisi). -/
structure AzumayaBundleData [SmoothOfRelativeDimension 4 toSpecX]
    (e : ProjectiveEmbedding toSpecX) where
  rk : ℚ
  c₁ : CohDeg toSpecX 2
  c₂ : CohDeg toSpecX 4
  twistK : ℚ
  S : Scheme.{u}
  toSpecS : S ⟶ SpecComplex.{u}
  [smS : SmoothOfRelativeDimension 2 toSpecS]
  [prS : IsProjectiveOverSpecC toSpecS]
  i_S : S ⟶ X
  i_S_comm : i_S ≫ toSpecX = toSpecS
  c₂A_twist_eq_surface :
    serreTwistedChernTwo e (rk * rk) twistK (tensorChernOne rk rk c₁ (-c₁))
      (tensorChernTwo rk rk c₁ (-c₁) c₂ c₂) =
    smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
      (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))

attribute [instance] AzumayaBundleData.smS AzumayaBundleData.prS

namespace AzumayaBundleData

variable [SmoothOfRelativeDimension 4 toSpecX]
  {e : ProjectiveEmbedding toSpecX} (A : AzumayaBundleData e)

/-- `c₂(A)`, `A = End(E)`. -/
def c₂A : CohDeg toSpecX 4 := tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂

/-- Dejenerelik yüzeyinin sınıfı `[S] = i_{S*}(1_S)`. -/
def surfaceClass : CohDeg toSpecX 4 :=
  smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) A.i_S A.i_S_comm
    (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints A.toSpecS)))

/-- Serre bükümündeki Lefschetz katsayısı `q = rk_A (rk_A - 1) k² / 2`. -/
def lefschetzCoeff : ℚ := (A.rk * A.rk) * (A.rk * A.rk - 1) / 2 * A.twistK ^ 2

/-- `c₂(A) = Δ(E)`. -/
theorem c₂A_eq_disc : A.c₂A = bogomolovDiscriminant A.rk A.c₁ A.c₂ :=
  tensorChernTwo_end_eq_bogomolov A.rk A.c₁ A.c₂

/-- **`c₂(A) = [S] - q H²`**: `A` bükülmemiş olduğundan (`c₁(A) = 0`) `c₂(A)`, cebirsel yüzey
sınıfı eksi Lefschetz `H²` terimidir. -/
theorem c₂A_eq_surface_sub_lefschetz :
    A.c₂A = A.surfaceClass - A.lefschetzCoeff •
      cup22 (toSpecX := toSpecX) e.hyperplaneClass e.hyperplaneClass := by
  have h := A.c₂A_twist_eq_surface
  have hs : serreTwistedChernTwo e (A.rk * A.rk) A.twistK
      (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂) =
      tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂ +
        ((A.rk * A.rk - 1) * A.twistK) •
          cup22 (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) e.hyperplaneClass +
        ((A.rk * A.rk) * (A.rk * A.rk - 1) / 2 * A.twistK ^ 2) •
          cup22 (toSpecX := toSpecX) e.hyperplaneClass e.hyperplaneClass := rfl
  rw [hs, tensorChernOne_end_eq_zero, cup22_zero_left, smul_zero, add_zero] at h
  exact eq_sub_of_add_eq h

/-- `[S]` koşulsuz cebirseldir: `[S] ∈ canonicalAlgebraicClasses 4 X 2`. -/
theorem surfaceClass_mem_canonicalAlgebraicClasses :
    A.surfaceClass ∈ canonicalAlgebraicClasses 4 toSpecX 2 := by
  have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := 2) (d_X := 4) (q := 0) A.i_S A.i_S_comm (by omega) (Nat.zero_le 2)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := 2) (toSpecC := A.toSpecS))
  exact h1

end AzumayaBundleData

/-- Yardımcı: pürüzsüz yüzey sınıfı her hayalet sınıfla `0` eşlenir. -/
private lemma b37_surface_pairing {S : Scheme.{u}} {toSpecS : S ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (e : ProjectiveEmbedding toSpecX) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e)
    (i_S : S ⟶ X) (i_S_comm : i_S ≫ toSpecX = toSpecS) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
        (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))) α.val = 0 := by
  have hpb0 : smoothProjective_pullback (d₁ := 2) (d₂ := 4) i_S i_S_comm 4 α.val = 0 :=
    hα S 2 toSpecS i_S i_S_comm (by omega) (by omega)
  have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 4)
    (k₁ := 0) (k₂ := 4) i_S i_S_comm (Nat.zero_le _) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))
    (cohomCast (by omega : 4 = 2 * 4 - 4) α.val)
  change smoothProjective_rationalPoincarePairing (d := 4) (toSpecC := toSpecX) (by omega)
    (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
      (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS))))
    (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0
  rw [hpair]
  have hpb_cast : smoothProjective_pullback (d₁ := 2) (d₂ := 4) i_S i_S_comm (2 * 4 - 4)
      (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0 := hpb0
  rw [hpb_cast, map_zero, map_zero]

/-- **`⟨c₂(A), α⟩ = 0` HER HAYALET `α` İÇİN (`azumaya_c2A_pairing_phantom_eq_zero`)**. -/
theorem azumaya_c2A_pairing_phantom_eq_zero [SmoothOfRelativeDimension 4 toSpecX]
    {e : ProjectiveEmbedding toSpecX}
    (A : AzumayaBundleData e) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) A.c₂A α.val = 0 := by
  change smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
    (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂) α.val = 0
  rw [← serreTwistedChernTwo_pairing_primitive e (A.rk * A.rk) A.twistK
    (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂)
    α.prop.1, A.c₂A_twist_eq_surface]
  exact b37_surface_pairing e hα A.i_S A.i_S_comm

/-- **`⟨c₂(A), α⟩ ≠ 0 ⇒ α ∉ Phantom₄(X, e)`
(`not_mem_phantom_of_azumaya_c2_pairing_ne_zero`)**. -/
theorem not_mem_phantom_of_azumaya_c2_pairing_ne_zero [SmoothOfRelativeDimension 4 toSpecX]
    {e : ProjectiveEmbedding toSpecX}
    (A : AzumayaBundleData e) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hDet : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) A.c₂A α.val ≠ 0) :
    α ∉ primitivePhantomSubspace (m := 2) e :=
  fun hα ↦ hDet (azumaya_c2A_pairing_phantom_eq_zero A hα)

end AzumayaChern

-- === BÖLÜM 3: Projektif Hiperholomorfik Deformasyon Transferi ===

section ProjectiveHyperholomorphicTransfer

/-- **Projektif Hiperholomorfik Transfer Verisi**: özel lif `A₀` üzerindeki Azumaya cebiri ve
genel lif `A_t` üzerindeki deformasyonu. `flat_c₂` (düz ailede Chern sınıfı sabittir) ve
`deformed` varlığı girdidir: `F^{0,2} = 0 ⇒ deformasyon vardır` teoremi (Verbitsky/Markman)
formalize EDİLMEMİŞTİR. -/
structure ProjectiveHyperholomorphicTransfer {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    (e₀ : ProjectiveEmbedding toSpec₀) (e_t : ProjectiveEmbedding toSpec_t) where
  τ : CohDeg toSpec₀ 4 ≃ₗ[ℚ] CohDeg toSpec_t 4
  τ_isometry : ∀ u v,
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) (τ u) (τ v) =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) u v
  special : AzumayaBundleData e₀
  deformed : AzumayaBundleData e_t
  flat_c₂ : deformed.c₂A = τ special.c₂A

variable {A₀ A_t : Scheme.{u}}
  {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
  [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
  {e₀ : ProjectiveEmbedding toSpec₀} {e_t : ProjectiveEmbedding toSpec_t}

/-- **ÇİFTLEŞME KORUNUR VE TRANSFER HAYALETİ ÖLDÜRÜR
(`transfer_kills_phantom`)**. -/
theorem transfer_kills_phantom (H : ProjectiveHyperholomorphicTransfer e₀ e_t)
    (α₀ : CohDeg toSpec₀ 4)
    (hDet₀ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0)
    (α_t : primitiveMiddleHodgeSubspace (m := 2) e_t) (hT : α_t.val = H.τ α₀) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) H.deformed.c₂A α_t.val =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ∧
    α_t ∉ primitivePhantomSubspace (m := 2) e_t := by
  have hEq : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) H.deformed.c₂A
      α_t.val = smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀)
        H.special.c₂A α₀ := by
    rw [hT, H.flat_c₂, H.τ_isometry]
  refine ⟨hEq, not_mem_phantom_of_azumaya_c2_pairing_ne_zero H.deformed ?_⟩
  rw [hEq]
  exact hDet₀

/-- **TRANSFERİN ZORUNLU KOŞULU (`transfer_necessary_algebraicity`)**:
deformasyon varsa `τ c₂(A₀) + q H²` cebirsel olmak zorundadır (`F^{0,2} = 0` koşulunun
kohomolojik karşılığından güçlü bir gerekli koşul). -/
theorem transfer_necessary_algebraicity (H : ProjectiveHyperholomorphicTransfer e₀ e_t) :
    H.τ H.special.c₂A +
        H.deformed.lefschetzCoeff •
          cup22 (toSpecX := toSpec_t) e_t.hyperplaneClass e_t.hyperplaneClass ∈
      canonicalAlgebraicClasses 4 toSpec_t 2 := by
  have h := H.deformed.c₂A_eq_surface_sub_lefschetz
  rw [H.flat_c₂] at h
  rw [eq_sub_iff_add_eq.mp h]
  exact H.deformed.surfaceClass_mem_canonicalAlgebraicClasses

/-- **WEİL ALT UZAYI ÖLDÜRME (`transfer_weilSubspace_inf_phantom_eq_bot`)**. -/
theorem transfer_weilSubspace_inf_phantom_eq_bot (H : ProjectiveHyperholomorphicTransfer e₀ e_t)
    (W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := 2) e_t))
    (hdet : ∀ w ∈ W, w ≠ 0 → ∃ α₀ : CohDeg toSpec₀ 4, w.val = H.τ α₀ ∧
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0) :
    W ⊓ primitivePhantomSubspace (m := 2) e_t = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨hW, hP⟩ := hw
  by_contra hne
  obtain ⟨α₀, hT, hne0⟩ := hdet w hW hne
  exact (transfer_kills_phantom H α₀ hne0 w hT).2 hP

end ProjectiveHyperholomorphicTransfer

-- === BÖLÜM 4: Sentez ve Kalan Engeller ===

section Phase37Synthesis

/-- **FAZ 37 SENTEZİ (`brauerAzumaya_frontier`)**:
1. `(-1, 3)_ℚ` ve `(-3, 2)_ℚ` bölümlü cebirlerdir; `δ = 1` için cebir bölünmüştür,
2. her kuaterniyon cebiri `ℂ` üzerinde bölünür (R1: aritmetik Brauer sınıfı kaybolur),
3. herhangi bir projektif hiperholomorfik transfer verisi varsa `τα₀` hayalet olamaz ve
   transfer `τ c₂(A₀) + q H²` cebirselliğini zorunlu kılar (R2–R4 girdidir). -/
theorem brauerAzumaya_frontier {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    {e₀ : ProjectiveEmbedding toSpec₀} {e_t : ProjectiveEmbedding toSpec_t}
    (H : ProjectiveHyperholomorphicTransfer e₀ e_t) (α₀ : CohDeg toSpec₀ 4)
    (hDet₀ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0)
    (α_t : primitiveMiddleHodgeSubspace (m := 2) e_t) (hT : α_t.val = H.τ α₀) :
    (¬ QuatAlg.HasZeroDivisor (-1 : ℚ) 3) ∧ (¬ QuatAlg.HasZeroDivisor (-3 : ℚ) 2) ∧
    (∀ d : ℚ, QuatAlg.HasZeroDivisor (-d) (1 : ℚ)) ∧
    (∀ a b : ℂ, QuatAlg.HasZeroDivisor a b) ∧
    (α_t ∉ primitivePhantomSubspace (m := 2) e_t) ∧
    (H.τ H.special.c₂A +
        H.deformed.lefschetzCoeff •
          cup22 (toSpecX := toSpec_t) e_t.hyperplaneClass e_t.hyperplaneClass ∈
      canonicalAlgebraicClasses 4 toSpec_t 2) :=
  ⟨quat_neg1_three_isDivision, quat_neg3_two_isDivision, quat_splits_of_disc_one,
    quat_splits_over_complex, (transfer_kills_phantom H α₀ hDet₀ α_t hT).2,
    transfer_necessary_algebraicity H⟩

end Phase37Synthesis

end HodgeConjecture.Research
