/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.SpinSixSixSecantOrlovEngine
public import HodgeConjecture.Research.SimilitudeAndDefect
public import HodgeConjecture.Research.PhantomVanishingAttack

/-!
# Faz 40B: Lagrange 4-Kare Üniter Transfer, Saf `E²` Künneth Büzmesi ve `Phantom₄` Köprüsü

Bu bağımsız modül **tek bir yeni `structure` dahi tanımlamadan** (`0 structure`), Faz 40A'nın
(`SpinSixSixSecantOrlovEngine`) `Spin(6,6)` kesen Orlov–Mukai motorunu Faz 39'un
(`SixfoldToWeilKunnethTest`) 6-katlı `B_t = A_t × E²` Weil–Casimir yapısına ve Faz 29'un
(`PhantomVanishingAttack`) `Phantom_{2m}(X, e)` yokoluş köprüsüne bağlar
(`0 sorry`, `0 admit`, `0 axiom`, `0 opaque`):

1. **Bölüm 1 — Lagrange 4-Kare Üniter Geçiş Matrisi ve Her `δ > 0` İçin `A₀ ≃ B_t` Eşyapısı**:
   - Her `K = ℚ(√(-d))` üzerinde `M(a,b,c,e) ∈ M₂(K)` Lagrange üniter matrisi:
     `M^* M = M M^* = Δ · I₂` ve `det_K M = Δ` (`Δ = a² + d b² + c² + d e²`).
   - Norm-dışı somut tanıklar: `(K = ℚ(i), δ = 3)` için `(1,1,1,0)` ve
     `(K = ℚ(√(-3)), δ = 2)` için `(1,0,1,0)` ile birlikte `not_norm_two_in_qSqrtNeg3`.
   - `rat_sum_four_squares` ile **her `δ > 0`** için kurucu cebir eşyapısı
     `sixfoldUnitaryEquiv : CohXXhat ≃ₐ[ℚ] CohB` (`T(kahlerSplit 1) = (1/2) Ω_{6,inv}(δ)`,
     `T(ch₃(E_eo)) = -(1/(16δ)) Im(g₀∧…∧g₅)` ve
     `Ω₂₀(δ) = -(4δ/3) Ω_{6,inv}(δ)³ - 320δ · T(ch₃(E_eo))`).

2. **Bölüm 2 — Saf `E²` Künneth Büzmesi, Cebirsellik Denkliği ve `Phantom₄(A_t)` Köprüsü**:
   - `transferred_secantCh3_contractions_recover_weilA`:
     `⟨T(ch₃(E_eo)), Im(g₂∧g₅)⟩ = (1/(8δ)) w_re`,
     `⟨T(ch₃(E_eo)), Re(g₂∧g₅)⟩ = (1/(8δ)) w_im`,
     `⟨T(ch₃(E_eo)), Ω_{E,inv}(δ)⟩ = 0` (sıfır Kähler bulaşması!).
   - `transferred_secantCh3_algebraicity_equiv`:
     `T(ch₃(E_eo)) ∈ AlgB ↔ Ω₂₀(δ) ∈ AlgB ↔ W_K(A_t) ≤ AlgA`.
   - `algebraic_subspace_ortho_and_disjoint_phantom_of_hironaka` ve
     `fourfold_weil_phantom_elimination_bridge`:
     Hironaka çözünürlüğü altında `T(ch₃(E_eo)) ∈ AlgB` varsayımı, `W_K(A_t)`'yi `Phantom₄(A_t)`'ye
     kesin dik ve ayrık kılar; genel Weil 4-katlısında (`P⁴ ∩ Hdg² ≤ Alg² ⊔ W_K(A_t)`) ise doğrudan
     `Phantom₄(A_t, e) = ⊥`, `(Π_{Phantom})_* = 0` ve `HasRightConiveauOneHodgeProjector` verir.

3. **Bölüm 3 — Buchweitz–Flenner Yarı-Düzenlilik Denetimi ve Faz 40 Genel Sentezi**:
   - `sixfold_hodge_obstruction_dimensions`: `A₀⁶` üzerinde `∑_{q=0}^4 h^{q, q+2} = 495 = C(12, 4)`
     (`15+120+225+120+15`), Siegel moduli `dim = 21`, `SU(3,3)` Weil ailesi `dim = 9`, kodim `12`.
   - `semiregularity_obstruction_vanishing_criterion`: Enjektif yarı-düzenlilik haritası altında
     Hodge-korunumlu deformasyonların engel yokoluşu ve rank-nullity ölçütü.
   - `phase40_markman_secant_orlov_weil_phantom_synthesis`: Faz 38, 39, 40A ve 40B'nin tek teoremde
     koşulsuz sentezi.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture
open scoped BigOperators Matrix TensorProduct

universe u

-- === BÖLÜM 1: Lagrange 4-Kare Üniter Matrisi ve Her δ > 0 İçin A₀ ≃ B_t Cebir Eşyapısı ===

section LagrangeUnitarySixfoldTransfer

/-- `K = ℚ(√(-d))` çarpımı `(x₁, x₂) ·_d (y₁, y₂) = (x₁ y₁ - d x₂ y₂, x₁ y₂ + x₂ y₁)`. -/
def qmulD (d : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `K = ℚ(√(-d))` eşleniği `(x₁, x₂) ↦ (x₁, -x₂)`. -/
def qconjD (x : ℚ × ℚ) : ℚ × ℚ := (x.1, -x.2)

/-- Lagrange / Hamilton `2 × 2` üniter geçiş matrisi `M(a,b,c,e) ∈ M₂(ℚ(√(-d)))`:
`[[a + b√(-d), c + e√(-d)], [-c + e√(-d), a - b√(-d)]]`. -/
def lagrange2x2Matrix (a b c e : ℚ) : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  ![![(a, b), (c, e)], ![(-c, e), (a, -b)]]

/-- **LAGRANGE 4-KARE ÜNİTER ÖLÇEKLEME TEOREMİ (`lagrange2x2Matrix_hermitian_scale`)**:
Her `d, a, b, c, e ∈ ℚ` için `M = lagrange2x2Matrix a b c e` matrisi `Δ = a² + d b² + c² + d e²`
ile `M^* M = Δ · I₂`, `M M^* = Δ · I₂` ve `det_K(M) = (Δ, 0)` sağlar. -/
theorem lagrange2x2Matrix_hermitian_scale (d a b c e : ℚ) :
    let M := lagrange2x2Matrix a b c e
    let Δ : ℚ := a ^ 2 + d * b ^ 2 + c ^ 2 + d * e ^ 2
    (∀ i j : Fin 2,
      ∑ k : Fin 2, qmulD d (qconjD (M k i)) (M k j) = if i = j then (Δ, 0) else (0, 0)) ∧
    (∀ i j : Fin 2,
      ∑ k : Fin 2, qmulD d (M i k) (qconjD (M j k)) = if i = j then (Δ, 0) else (0, 0)) ∧
    qmulD d (M 0 0) (M 1 1) - qmulD d (M 0 1) (M 1 0) = (Δ, 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · rw [Fin.sum_univ_two]
      ext <;> dsimp [lagrange2x2Matrix, qmulD, qconjD] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · rw [Fin.sum_univ_two]
      ext <;> dsimp [lagrange2x2Matrix, qmulD, qconjD] <;> ring
  · ext <;> dsimp [lagrange2x2Matrix, qmulD] <;> ring

/-- **SOMUT NORM-DIŞI TANIK I (`lagrange2x2_discThree_witness`)**:
`K = ℚ(i)` (`d = 1`) ve norm-dışı `δ = 3` için `(a, b, c, e) = (1, 1, 1, 0)` matrisi
`M^* M = 3 I₂` ve `det_K(M) = 3` verir (4-katlıda imkânsız olan `δ = 3` norm geçişini 6-katlıda
`2 × 2` üniter blokla gerçekleştirir!). -/
theorem lagrange2x2_discThree_witness :
    let M := lagrange2x2Matrix 1 1 1 0
    (∀ i j : Fin 2,
      ∑ k : Fin 2, qmulD 1 (qconjD (M k i)) (M k j) = if i = j then (3, 0) else (0, 0)) ∧
    qmulD 1 (M 0 0) (M 1 1) - qmulD 1 (M 0 1) (M 1 0) = (3, 0) := by
  have h := lagrange2x2Matrix_hermitian_scale 1 1 1 1 0
  have hΔ : (1 : ℚ) ^ 2 + 1 * 1 ^ 2 + 1 ^ 2 + 1 * 0 ^ 2 = 3 := by norm_num
  rw [hΔ] at h
  exact ⟨h.1, h.2.2⟩

/-- **NORM-DIŞI `δ = 2` (`K = ℚ(√(-3))`) ARİTMETİK ENGELLİLİK TEOREMİ
(`not_norm_two_in_qSqrtNeg3`)**: `2` sayısı `ℚ(√(-3))` cisminin normu değildir:
`¬ ∃ x y : ℚ, x² + 3 y² = 2` (mod-3 sonsuz iniş). -/
theorem not_norm_two_in_qSqrtNeg3 : ¬ ∃ x y : ℚ, x ^ 2 + 3 * y ^ 2 = 2 := by
  have hnat : ∀ D : ℕ, 0 < D → ∀ a b : ℕ, a ^ 2 + 3 * b ^ 2 ≠ 2 * D ^ 2 := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro hD a b heq
      have hmod : (a ^ 2 + 3 * b ^ 2) % 3 = (2 * D ^ 2) % 3 := congrArg (· % 3) heq
      have ha3 : a % 3 = 0 ∧ D % 3 = 0 := by
        have h1 : (a ^ 2 + 3 * b ^ 2) % 3 = (a % 3) ^ 2 % 3 := by
          rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.pow_mod]
        have h2 : (2 * D ^ 2) % 3 = (2 * (D % 3) ^ 2) % 3 := by
          rw [Nat.mul_mod, Nat.pow_mod]; simp [Nat.mul_mod]
        rw [h1, h2] at hmod
        have ha_lt : a % 3 < 3 := Nat.mod_lt a (by decide)
        have hD_lt : D % 3 < 3 := Nat.mod_lt D (by decide)
        interval_cases (a % 3) <;> interval_cases (D % 3) <;> simp_all
      obtain ⟨a', ha'⟩ := Nat.dvd_of_mod_eq_zero ha3.1
      obtain ⟨D', hD'⟩ := Nat.dvd_of_mod_eq_zero ha3.2
      have heq1 : 3 * a' ^ 2 + b ^ 2 = 6 * D' ^ 2 := by
        have hmul : 3 * (3 * a' ^ 2 + b ^ 2) = 3 * (6 * D' ^ 2) := by
          calc 3 * (3 * a' ^ 2 + b ^ 2) = (3 * a') ^ 2 + 3 * b ^ 2 := by ring
            _ = a ^ 2 + 3 * b ^ 2 := by rw [← ha']
            _ = 2 * D ^ 2 := heq
            _ = 2 * (3 * D') ^ 2 := by rw [hD']
            _ = 3 * (6 * D' ^ 2) := by ring
        omega
      have hb3 : b % 3 = 0 := by
        have hmb : (3 * a' ^ 2 + b ^ 2) % 3 = (6 * D' ^ 2) % 3 := congrArg (· % 3) heq1
        have h1 : (3 * a' ^ 2 + b ^ 2) % 3 = (b % 3) ^ 2 % 3 := by
          rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.pow_mod]
        have h2 : (6 * D' ^ 2) % 3 = 0 := by
          rw [show 6 * D' ^ 2 = 3 * (2 * D' ^ 2) by ring, Nat.mul_mod_right]
        rw [h1, h2] at hmb
        have hb_lt : b % 3 < 3 := Nat.mod_lt b (by decide)
        interval_cases (b % 3) <;> simp_all
      obtain ⟨b', hb'⟩ := Nat.dvd_of_mod_eq_zero hb3
      have heq2 : a' ^ 2 + 3 * b' ^ 2 = 2 * D' ^ 2 := by
        have hmul : 3 * (a' ^ 2 + 3 * b' ^ 2) = 3 * (2 * D' ^ 2) := by
          calc 3 * (a' ^ 2 + 3 * b' ^ 2) = 3 * a' ^ 2 + (3 * b') ^ 2 := by ring
            _ = 3 * a' ^ 2 + b ^ 2 := by rw [← hb']
            _ = 6 * D' ^ 2 := heq1
            _ = 3 * (2 * D' ^ 2) := by ring
        omega
      exact ih D' (by omega) (by omega) a' b' heq2
  rintro ⟨x, y, hxy⟩
  let D : ℕ := x.den * y.den
  have hD_pos : 0 < D := Nat.mul_pos x.pos y.pos
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  let u : ℤ := x.num * (y.den : ℤ)
  let v : ℤ := y.num * (x.den : ℤ)
  have hint : u ^ 2 + 3 * v ^ 2 = 2 * (D : ℤ) ^ 2 := by
    have hq : ((u ^ 2 + 3 * v ^ 2 : ℤ) : ℚ) = ((2 * (D : ℤ) ^ 2 : ℤ) : ℚ) := by
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      rw [hx, hy] at hxy
      have hclear : ((x.num : ℚ) * (y.den : ℚ)) ^ 2 + 3 * ((y.num : ℚ) * (x.den : ℚ)) ^ 2 =
          2 * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := by
        field_simp [hxden, hyden] at hxy
        linarith
      push_cast [u, v, D]
      exact hclear
    exact_mod_cast hq
  have hnat_eq : u.natAbs ^ 2 + 3 * v.natAbs ^ 2 = 2 * D ^ 2 := by
    have hz : ((u.natAbs ^ 2 + 3 * v.natAbs ^ 2 : ℕ) : ℤ) = ((2 * D ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs u, sq_abs v]
      exact hint
    exact_mod_cast hz
  exact hnat D hD_pos u.natAbs v.natAbs hnat_eq

/-- **SOMUT NORM-DIŞI TANIK II (`lagrange2x2_discTwo_qSqrtNeg3_witness`)**:
`K = ℚ(√(-3))` (`d = 3`) ve norm-dışı `δ = 2` için `(a, b, c, e) = (1, 0, 1, 0)` matrisi
`M^* M = 2 I₂` ve `det_K(M) = 2` verir! -/
theorem lagrange2x2_discTwo_qSqrtNeg3_witness :
    let M := lagrange2x2Matrix 1 0 1 0
    (∀ i j : Fin 2,
      ∑ k : Fin 2, qmulD 3 (qconjD (M k i)) (M k j) = if i = j then (2, 0) else (0, 0)) ∧
    qmulD 3 (M 0 0) (M 1 1) - qmulD 3 (M 0 1) (M 1 0) = (2, 0) := by
  have h := lagrange2x2Matrix_hermitian_scale 3 1 0 1 0
  have hΔ : (1 : ℚ) ^ 2 + 3 * 0 ^ 2 + 1 ^ 2 + 3 * 0 ^ 2 = 2 := by norm_num
  rw [hΔ] at h
  exact ⟨h.1, h.2.2⟩

/-- **HER `δ > 0` İÇİN LAGRANGE 4-KARE ÜNİTER GEÇİŞ MATRİSİ VARLIĞI
(`exists_lagrange2x2_of_pos`)**: `K = ℚ(i)` üzerinde her pozitif rasyonel diskriminant `δ > 0`
için `a² + b² + c² + e² = δ`, `M^* M = δ I₂`, `M M^* = δ I₂` ve `det_K(M) = δ` sağlayan rasyonel
`a, b, c, e` vardır. -/
theorem exists_lagrange2x2_of_pos {δ : ℚ} (hδ : 0 < δ) :
    ∃ a b c e : ℚ,
      a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ ∧
      (∀ i j : Fin 2,
        ∑ k : Fin 2,
          qmulD 1 (qconjD (lagrange2x2Matrix a b c e k i)) (lagrange2x2Matrix a b c e k j) =
          if i = j then (δ, 0) else (0, 0)) ∧
      qmulD 1 (lagrange2x2Matrix a b c e 0 0) (lagrange2x2Matrix a b c e 1 1) -
        qmulD 1 (lagrange2x2Matrix a b c e 0 1) (lagrange2x2Matrix a b c e 1 0) = (δ, 0) := by
  obtain ⟨a, b, c, e, hsum⟩ := rat_sum_four_squares hδ
  have h := lagrange2x2Matrix_hermitian_scale 1 a b c e
  have hΔ : a ^ 2 + 1 * b ^ 2 + c ^ 2 + 1 * e ^ 2 = δ := by linarith
  refine ⟨a, b, c, e, hsum, ?_, ?_⟩
  · simpa only [hΔ] using h.1
  · simpa only [hΔ] using h.2.2

-- --- Kurucu 6-katlı üniter cebir eşyapısı: CohXXhat ≃ₐ[ℚ] CohB ---

/-- `B_t = A_t × E²` üzerinde `g₀..g₅` taban koordinatlarından `ℚ¹²`'ye geçiş:
`ι (gCoordToB c) = ∑ j, ((c j).1 • (gVec j).1 + (c j).2 • (gVec j).2)`. -/
def gCoordToB (c : Fin 6 → ℚ × ℚ) : Fin 12 → ℚ
  | 0  => (c 0).1
  | 1  => (c 0).2
  | 2  => (c 1).1
  | 3  => (c 1).2
  | 4  => (c 3).1
  | 5  => -(c 3).2
  | 6  => (c 4).1
  | 7  => -(c 4).2
  | 8  => (c 2).1
  | 9  => (c 2).2
  | 10 => (c 5).1
  | 11 => -(c 5).2

/-- `gCoordToB`'nin tersi `bToGCoord : (Fin 12 → ℚ) → (Fin 6 → ℚ × ℚ)`. -/
def bToGCoord (w : Fin 12 → ℚ) : Fin 6 → ℚ × ℚ
  | 0 => (w 0, w 1)
  | 1 => (w 2, w 3)
  | 2 => (w 8, w 9)
  | 3 => (w 4, -w 5)
  | 4 => (w 6, -w 7)
  | 5 => (w 10, -w 11)

/-- Faz-döndürülmüş Lagrange üniter blok eylemi `(h₀..h₅) ↦ (i·g₀, g₁, g₂, g₃, δ⁻¹ M(g₄, g₅))`. -/
def unitaryBlockAction (δ a b c e : ℚ) (x : Fin 6 → ℚ × ℚ) : Fin 6 → ℚ × ℚ
  | 0 => ((x 0).2, -(x 0).1)
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | 4 => ((a * (x 4).1 + b * (x 4).2 - c * (x 5).1 + e * (x 5).2) / δ,
          (-b * (x 4).1 + a * (x 4).2 - e * (x 5).1 - c * (x 5).2) / δ)
  | 5 => ((c * (x 4).1 + e * (x 4).2 + a * (x 5).1 - b * (x 5).2) / δ,
          (-e * (x 4).1 + c * (x 4).2 + b * (x 5).1 + a * (x 5).2) / δ)

/-- `unitaryBlockAction`'ın tam tersi `unitaryBlockActionInv`. -/
def unitaryBlockActionInv (a b c e : ℚ) (y : Fin 6 → ℚ × ℚ) : Fin 6 → ℚ × ℚ
  | 0 => (-(y 0).2, (y 0).1)
  | 1 => y 1
  | 2 => y 2
  | 3 => y 3
  | 4 => (a * (y 4).1 - b * (y 4).2 + c * (y 5).1 - e * (y 5).2,
          b * (y 4).1 + a * (y 4).2 + e * (y 5).1 + c * (y 5).2)
  | 5 => (-c * (y 4).1 - e * (y 4).2 + a * (y 5).1 + b * (y 5).2,
          e * (y 4).1 - c * (y 4).2 - b * (y 5).1 + a * (y 5).2)

/-- `H¹(X × X̂, ℚ) →ₗ[ℚ] H¹(B_t, ℚ)` Lagrange üniter izometri haritası (`sixfoldTransferLin`). -/
def sixfoldTransferLin (δ a b c e : ℚ) : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun v := gCoordToB (unitaryBlockAction δ a b c e (splitToHCoord 1 v))
  map_add' x y := by
    funext j
    fin_cases j <;>
      (dsimp [gCoordToB, unitaryBlockAction, splitToHCoord]; ring)
  map_smul' r x := by
    funext j
    fin_cases j <;>
      (dsimp [gCoordToB, unitaryBlockAction, splitToHCoord, RingHom.id_apply]; ring)

/-- `H¹(B_t, ℚ) →ₗ[ℚ] H¹(X × X̂, ℚ)` ters Lagrange üniter haritası (`sixfoldTransferInvLin`). -/
def sixfoldTransferInvLin (a b c e : ℚ) : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) where
  toFun w := hCoordToSplit 1 (unitaryBlockActionInv a b c e (bToGCoord w))
  map_add' x y := by
    funext j
    fin_cases j <;>
      (dsimp [hCoordToSplit, unitaryBlockActionInv, bToGCoord]; ring)
  map_smul' r x := by
    funext j
    fin_cases j <;>
      (dsimp [hCoordToSplit, unitaryBlockActionInv, bToGCoord, RingHom.id_apply]; ring)

/-- `H•(X × X̂, ℚ) →ₐ[ℚ] H•(B_t, ℚ)` dış cebir üniter transfer homomorfizması. -/
def sixfoldUnitaryTransfer (δ a b c e : ℚ) : CohXXhat →ₐ[ℚ] CohB :=
  ExteriorAlgebra.map (sixfoldTransferLin δ a b c e)

/-- `H•(B_t, ℚ) →ₐ[ℚ] H•(X × X̂, ℚ)` ters dış cebir transfer homomorfizması. -/
def sixfoldUnitaryTransferInv (a b c e : ℚ) : CohB →ₐ[ℚ] CohXXhat :=
  ExteriorAlgebra.map (sixfoldTransferInvLin a b c e)

private lemma splitToHCoord_hCoordToSplit_one (x : Fin 6 → ℚ × ℚ) :
    splitToHCoord 1 (hCoordToSplit 1 x) = x := by
  funext k
  fin_cases k <;> (ext <;> dsimp [splitToHCoord, hCoordToSplit] <;> ring)

private lemma hCoordToSplit_splitToHCoord_one (v : Fin 12 → ℚ) :
    hCoordToSplit 1 (splitToHCoord 1 v) = v := by
  funext j
  fin_cases j <;> (dsimp [hCoordToSplit, splitToHCoord]; ring)

private lemma bToGCoord_gCoordToB (x : Fin 6 → ℚ × ℚ) :
    bToGCoord (gCoordToB x) = x := by
  funext k
  fin_cases k <;> (ext <;> simp [bToGCoord, gCoordToB])

private lemma gCoordToB_bToGCoord (w : Fin 12 → ℚ) :
    gCoordToB (bToGCoord w) = w := by
  funext j
  fin_cases j <;> simp [gCoordToB, bToGCoord]

private lemma unitaryBlockAction_comp_inv (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) (y : Fin 6 → ℚ × ℚ) :
    unitaryBlockAction δ a b c e (unitaryBlockActionInv a b c e y) = y := by
  funext k
  fin_cases k
  · ext <;> simp [unitaryBlockAction, unitaryBlockActionInv]
  · rfl
  · rfl
  · rfl
  · ext <;> dsimp [unitaryBlockAction, unitaryBlockActionInv] <;>
      (field_simp [hδ]; rw [← hsum]; ring)
  · ext <;> dsimp [unitaryBlockAction, unitaryBlockActionInv] <;>
      (field_simp [hδ]; rw [← hsum]; ring)

private lemma unitaryBlockActionInv_comp (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) (x : Fin 6 → ℚ × ℚ) :
    unitaryBlockActionInv a b c e (unitaryBlockAction δ a b c e x) = x := by
  funext k
  fin_cases k
  · ext <;> simp [unitaryBlockAction, unitaryBlockActionInv]
  · rfl
  · rfl
  · rfl
  · ext <;> dsimp [unitaryBlockAction, unitaryBlockActionInv] <;>
      (field_simp [hδ]; rw [← hsum]; ring)
  · ext <;> dsimp [unitaryBlockAction, unitaryBlockActionInv] <;>
      (field_simp [hδ]; rw [← hsum]; ring)

/-- **KURUCU 6-KATLI ÜNİTER CEBİR EŞYAPISI (`sixfoldUnitaryEquiv : CohXXhat ≃ₐ[ℚ] CohB`)**:
`a² + b² + c² + e² = δ ≠ 0` sağlayan her Lagrange 4-kare ayrışımı için
`H•(X × X̂, ℚ) ≃ₐ[ℚ] H•(A_t × E², ℚ)` dereceli dış cebir izomorfizmasıdır. -/
def sixfoldUnitaryEquiv (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) : CohXXhat ≃ₐ[ℚ] CohB :=
  AlgEquiv.ofAlgHom (sixfoldUnitaryTransfer δ a b c e) (sixfoldUnitaryTransferInv a b c e)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext; intro w
      change sixfoldUnitaryTransfer δ a b c e
        (sixfoldUnitaryTransferInv a b c e (ExteriorAlgebra.ι ℚ w)) = ExteriorAlgebra.ι ℚ w
      dsimp only [sixfoldUnitaryTransfer, sixfoldUnitaryTransferInv]
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      congr 1
      dsimp only [sixfoldTransferLin, sixfoldTransferInvLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [splitToHCoord_hCoordToSplit_one, unitaryBlockAction_comp_inv δ hδ a b c e hsum,
        gCoordToB_bToGCoord])
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext; intro v
      change sixfoldUnitaryTransferInv a b c e
        (sixfoldUnitaryTransfer δ a b c e (ExteriorAlgebra.ι ℚ v)) = ExteriorAlgebra.ι ℚ v
      dsimp only [sixfoldUnitaryTransfer, sixfoldUnitaryTransferInv]
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      congr 1
      dsimp only [sixfoldTransferLin, sixfoldTransferInvLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [bToGCoord_gCoordToB, unitaryBlockActionInv_comp δ hδ a b c e hsum,
        hCoordToSplit_splitToHCoord_one])

-- --- Yardımcı karmaşık çift skaler eylemi ve h₀..h₅ görüntüleri ---

/-- `ℚ(i)` skalerinin `CohB × CohB` üzerindeki çarpma eylemi. -/
def qactB (z : ℚ × ℚ) (u : CohB × CohB) : CohB × CohB :=
  (z.1 • u.1 - z.2 • u.2, z.2 • u.1 + z.1 • u.2)

private lemma mapPair_cmulSplit_one (T : CohXXhat →ₐ[ℚ] CohB) (x y : CohXXhat × CohXXhat) :
    (T (cmulSplit 1 x y).1, T (cmulSplit 1 x y).2) = cmulB (T x.1, T x.2) (T y.1, T y.2) := by
  ext <;> simp [cmulSplit, cmulB]

private lemma mapPair_cconjSplit (T : CohXXhat →ₐ[ℚ] CohB) (x : CohXXhat × CohXXhat) :
    (T (cconjSplit x).1, T (cconjSplit x).2) = cconjB (T x.1, T x.2) := by
  ext <;> simp [cconjSplit, cconjB]

private lemma cmulB_assoc' (x y z : CohB × CohB) :
    cmulB (cmulB x y) z = cmulB x (cmulB y z) := by
  ext <;> dsimp only [cmulB] <;> noncomm_ring

private lemma cmulB_add_left' (x y z : CohB × CohB) :
    cmulB (x + y) z = cmulB x z + cmulB y z := by
  ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;> noncomm_ring

private lemma cmulB_add_right' (x y z : CohB × CohB) :
    cmulB x (y + z) = cmulB x y + cmulB x z := by
  ext <;> dsimp only [cmulB, Prod.fst_add, Prod.snd_add] <;> noncomm_ring

private lemma cconjB_add' (x y : CohB × CohB) : cconjB (x + y) = cconjB x + cconjB y := by
  ext
  · rfl
  · dsimp only [cconjB, Prod.snd_add]; abel

private lemma cmulB_qactB_left (z : ℚ × ℚ) (u v : CohB × CohB) :
    cmulB (qactB z u) v = qactB z (cmulB u v) := by
  ext <;> dsimp only [cmulB, qactB] <;>
    simp only [sub_mul, add_mul, smul_mul_assoc, smul_sub, smul_add] <;> abel

private lemma cmulB_qactB_right (z : ℚ × ℚ) (u v : CohB × CohB) :
    cmulB u (qactB z v) = qactB z (cmulB u v) := by
  ext <;> dsimp only [cmulB, qactB] <;>
    simp only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_add] <;> abel

private lemma cconjB_qactB (z : ℚ × ℚ) (u : CohB × CohB) :
    cconjB (qactB z u) = qactB (qconjD z) (cconjB u) := by
  ext <;> dsimp only [cconjB, qactB, qconjD] <;> simp only [smul_neg, neg_smul] <;> abel

private lemma qactB_qactB (z w : ℚ × ℚ) (u : CohB × CohB) :
    qactB z (qactB w u) = qactB (qmulD 1 z w) u := by
  ext <;> dsimp only [qactB, qmulD] <;>
    simp only [one_mul, smul_sub, smul_add, smul_smul] <;> module

private lemma qactB_add_left (z w : ℚ × ℚ) (u : CohB × CohB) :
    qactB z u + qactB w u = qactB (z + w) u := by
  ext <;> dsimp only [qactB, Prod.fst_add, Prod.snd_add] <;> module

private lemma qactB_add_right (z : ℚ × ℚ) (u v : CohB × CohB) :
    qactB z (u + v) = qactB z u + qactB z v := by
  ext <;> dsimp only [qactB, Prod.fst_add, Prod.snd_add] <;> module

private lemma qactB_zero (u : CohB × CohB) : qactB (0, 0) u = 0 := by
  ext <;> simp [qactB]

private lemma qactB_real (r : ℚ) (u : CohB × CohB) : qactB (r, 0) u = r • u := by
  ext <;> simp [qactB]

private lemma eB_sq_zero' (k : Fin 12) : eB k * eB k = 0 := ExteriorAlgebra.ι_sq_zero _

private lemma eB_swap' (j k : Fin 12) : eB j * eB k = -(eB k * eB j) := ι_anticomm _ _

private lemma cmulB_gVec_self_conj' (k : Fin 6) :
    cmulB (gVec k) (cconjB (gVec k)) = (0, (-2 * sixfoldGSign k) • omegaPair k) := by
  fin_cases k <;>
  · ext <;> dsimp [cmulB, cconjB, gVec, sixfoldGSign, omegaPair]
    · simp only [mul_neg, neg_mul, neg_neg, eB_sq_zero', sub_self, neg_zero]
    · simp only [mul_neg, neg_mul, neg_neg]
      rw [eB_swap' _ _]
      try rw [neg_neg]
      module

private lemma cmulB_gVec_45_sq_and_swap :
    cmulB (gVec 4) (gVec 4) = 0 ∧
    cmulB (gVec 5) (gVec 5) = 0 ∧
    cmulB (gVec 5) (gVec 4) = -cmulB (gVec 4) (gVec 5) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> dsimp [cmulB, gVec]
    · simp [mul_neg, neg_mul, eB_sq_zero']
    · simp only [mul_neg, neg_mul]; rw [eB_swap' 7 6]; abel
  · ext <;> dsimp [cmulB, gVec]
    · simp [mul_neg, neg_mul, eB_sq_zero']
    · simp only [mul_neg, neg_mul]; rw [eB_swap' 11 10]; abel
  · ext <;> dsimp [cmulB, gVec]
    · simp only [mul_neg, neg_mul, neg_neg]
      rw [eB_swap' 10 6, eB_swap' 11 7]; abel
    · simp only [mul_neg, neg_mul]
      rw [eB_swap' 10 7, eB_swap' 11 6]; abel

private lemma iota_hCoordToSplit_one (x : Fin 6 → ℚ × ℚ) :
    ExteriorAlgebra.ι ℚ (hCoordToSplit 1 x) =
      ∑ k : Fin 6, ((x k).1 • (hSplitVec 1 k).1 + (x k).2 • (hSplitVec 1 k).2) := by
  have hsum12 : ∀ f : Fin 12 → CohXXhat,
      ∑ j : Fin 12, f j =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + f 11)))))))))) = _
    simp only [add_assoc]
  have hw : hCoordToSplit 1 x = ∑ j : Fin 12, hCoordToSplit 1 x j • Pi.single j (1 : ℚ) := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, hsum12, Fin.sum_univ_six]
  dsimp only [hCoordToSplit, hSplitVec, eU, eW]
  have hc0 : Fin.castAdd 6 (0 : Fin 6) = 0 := by decide
  have hc1 : Fin.castAdd 6 (1 : Fin 6) = 1 := by decide
  have hc2 : Fin.castAdd 6 (2 : Fin 6) = 2 := by decide
  have hc3 : Fin.castAdd 6 (3 : Fin 6) = 3 := by decide
  have hc4 : Fin.castAdd 6 (4 : Fin 6) = 4 := by decide
  have hc5 : Fin.castAdd 6 (5 : Fin 6) = 5 := by decide
  have hn0 : Fin.natAdd 6 (0 : Fin 6) = 6 := by decide
  have hn1 : Fin.natAdd 6 (1 : Fin 6) = 7 := by decide
  have hn2 : Fin.natAdd 6 (2 : Fin 6) = 8 := by decide
  have hn3 : Fin.natAdd 6 (3 : Fin 6) = 9 := by decide
  have hn4 : Fin.natAdd 6 (4 : Fin 6) = 10 := by decide
  have hn5 : Fin.natAdd 6 (5 : Fin 6) = 11 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hn0, hn1, hn2, hn3, hn4, hn5]
  module

private lemma iota_gCoordToB (y : Fin 6 → ℚ × ℚ) :
    ExteriorAlgebra.ι ℚ (gCoordToB y) =
      ∑ k : Fin 6, ((y k).1 • (gVec k).1 + (y k).2 • (gVec k).2) := by
  have hsum12 : ∀ f : Fin 12 → CohB,
      ∑ j : Fin 12, f j =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + f 11)))))))))) = _
    simp only [add_assoc]
  have hw : gCoordToB y = ∑ j : Fin 12, gCoordToB y j • Pi.single j (1 : ℚ) := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, hsum12, Fin.sum_univ_six]
  dsimp only [gCoordToB, gVec, eB]
  module

private lemma transfer_on_hSplitVec (δ a b c e : ℚ) :
    let T := sixfoldUnitaryTransfer δ a b c e
    (T (hSplitVec 1 0).1, T (hSplitVec 1 0).2) = qactB (0, 1) (gVec 0) ∧
    (T (hSplitVec 1 1).1, T (hSplitVec 1 1).2) = gVec 1 ∧
    (T (hSplitVec 1 2).1, T (hSplitVec 1 2).2) = gVec 2 ∧
    (T (hSplitVec 1 3).1, T (hSplitVec 1 3).2) = gVec 3 ∧
    (T (hSplitVec 1 4).1, T (hSplitVec 1 4).2) =
      qactB (a / δ, b / δ) (gVec 4) + qactB (c / δ, e / δ) (gVec 5) ∧
    (T (hSplitVec 1 5).1, T (hSplitVec 1 5).2) =
      qactB (-c / δ, e / δ) (gVec 4) + qactB (a / δ, -b / δ) (gVec 5) := by
  intro T
  have hT_h : ∀ x : Fin 6 → ℚ × ℚ,
      T (∑ k : Fin 6, ((x k).1 • (hSplitVec 1 k).1 + (x k).2 • (hSplitVec 1 k).2)) =
        ∑ k : Fin 6, ((unitaryBlockAction δ a b c e x k).1 • (gVec k).1 +
          (unitaryBlockAction δ a b c e x k).2 • (gVec k).2) := by
    intro x
    rw [← iota_hCoordToSplit_one, ← iota_gCoordToB]
    dsimp only [T, sixfoldUnitaryTransfer]
    rw [ExteriorAlgebra.map_apply_ι]
    congr 1
    dsimp only [sixfoldTransferLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [splitToHCoord_hCoordToSplit_one]
  have h1 : ∀ k : Fin 6,
      T (hSplitVec 1 k).1 =
        ∑ j : Fin 6,
          ((unitaryBlockAction δ a b c e (fun i ↦ if i = k then (1, 0) else (0, 0)) j).1 •
            (gVec j).1 +
           (unitaryBlockAction δ a b c e (fun i ↦ if i = k then (1, 0) else (0, 0)) j).2 •
            (gVec j).2) := by
    intro k
    have heq : (hSplitVec 1 k).1 =
        ∑ i : Fin 6,
          (((fun i ↦ if i = k then (1, 0) else (0, 0) : Fin 6 → ℚ × ℚ) i).1 • (hSplitVec 1 i).1 +
           ((fun i ↦ if i = k then (1, 0) else (0, 0) : Fin 6 → ℚ × ℚ) i).2 • (hSplitVec 1 i).2) :=
      by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
    rw [heq]; exact hT_h _
  have h2 : ∀ k : Fin 6,
      T (hSplitVec 1 k).2 =
        ∑ j : Fin 6,
          ((unitaryBlockAction δ a b c e (fun i ↦ if i = k then (0, 1) else (0, 0)) j).1 •
            (gVec j).1 +
           (unitaryBlockAction δ a b c e (fun i ↦ if i = k then (0, 1) else (0, 0)) j).2 •
            (gVec j).2) := by
    intro k
    have heq : (hSplitVec 1 k).2 =
        ∑ i : Fin 6,
          (((fun i ↦ if i = k then (0, 1) else (0, 0) : Fin 6 → ℚ × ℚ) i).1 • (hSplitVec 1 i).1 +
           ((fun i ↦ if i = k then (0, 1) else (0, 0) : Fin 6 → ℚ × ℚ) i).2 • (hSplitVec 1 i).2) :=
      by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
    rw [heq]; exact hT_h _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext
    · rw [h1 0, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; module
    · rw [h2 0, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; module
  · ext
    · rw [h1 1, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
    · rw [h2 1, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
  · ext
    · rw [h1 2, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
    · rw [h2 2, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
  · ext
    · rw [h1 3, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
    · rw [h2 3, Fin.sum_univ_six]; dsimp [unitaryBlockAction]; module
  · ext
    · rw [h1 4, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; ring_nf; module
    · rw [h2 4, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; ring_nf; module
  · ext
    · rw [h1 5, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; ring_nf; module
    · rw [h2 5, Fin.sum_univ_six]; dsimp [unitaryBlockAction, qactB]; ring_nf; module

/-- **KÄHLER TRANSFER KİMLİĞİ (`transfer_kahlerSplit_eq`)**:
`a² + b² + c² + e² = δ ≠ 0` için Lagrange üniter transferi `T` bölünmüş Kähler 2-formunu
tam olarak `B_t = A_t × E²` üzerindeki `su(h₆(δ))`-değişmez Kähler 2-formuna taşır:
`T(kahlerSplit 1) = (1/2) · kahlerB δ`. -/
theorem transfer_kahlerSplit_eq (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    sixfoldUnitaryTransfer δ a b c e (kahlerSplit 1) = (1 / 2 : ℚ) • kahlerB δ := by
  let T := sixfoldUnitaryTransfer δ a b c e
  have hrel : kahlerSplit 1 =
      ∑ k : Fin 6, (-(sixfoldGSign k) / 4) •
        (cmulSplit 1 (hSplitVec 1 k) (cconjSplit (hSplitVec 1 k))).2 := by
    rw [Fin.sum_univ_six]
    dsimp only [kahlerSplit, kahlerSplitBlock, sixfoldGSign, hSplitVec, cmulSplit, cconjSplit,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpair : ∀ i0 i1 : Fin 6,
        (-1 / 4 : ℚ) • ((eW i0 + (1 / 2 : ℚ) • eU i0) * -(eW i1 + (1 / 2 : ℚ) • eU i1) +
            (eW i1 + (1 / 2 : ℚ) • eU i1) * (eW i0 + (1 / 2 : ℚ) • eU i0)) +
        (- -1 / 4 : ℚ) • ((eW i0 - (1 / 2 : ℚ) • eU i0) * -(-eW i1 + (1 / 2 : ℚ) • eU i1) +
            (-eW i1 + (1 / 2 : ℚ) • eU i1) * (eW i0 - (1 / 2 : ℚ) • eU i0)) =
        (1 / 4 : ℚ) • (eU i0 * eU i1) + eW i0 * eW i1 := by
      intro i0 i1
      have hws : eW i1 * eW i0 = -(eW i0 * eW i1) := ι_anticomm _ _
      have hwu : eW i1 * eU i0 = -(eU i0 * eW i1) := ι_anticomm _ _
      have huw : eU i1 * eW i0 = -(eW i0 * eU i1) := ι_anticomm _ _
      have hus : eU i1 * eU i0 = -(eU i0 * eU i1) := ι_anticomm _ _
      simp only [mul_neg, neg_mul, add_mul, mul_add, sub_mul, mul_sub, neg_neg,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul]
      rw [hws, hwu, huw, hus]; module
    have hp0 := hpair 0 1; have hp1 := hpair 2 3; have hp2 := hpair 4 5
    have hreord : ∀ a0 a1 a2 b0 b1 b2 : CohXXhat,
        a0 + a1 + a2 + b0 + b1 + b2 = (a0 + b0) + (a1 + b1) + (a2 + b2) := fun _ _ _ _ _ _ ↦ by abel
    rw [hreord, hp0, hp1, hp2]; rfl
  rcases transfer_on_hSplitVec δ a b c e with ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
  have hT_term : ∀ k : Fin 6,
      T (cmulSplit 1 (hSplitVec 1 k) (cconjSplit (hSplitVec 1 k))).2 =
        (cmulB (T (hSplitVec 1 k).1, T (hSplitVec 1 k).2)
          (cconjB (T (hSplitVec 1 k).1, T (hSplitVec 1 k).2))).2 := by
    intro k
    have h1 := congrArg Prod.snd
      (mapPair_cmulSplit_one T (hSplitVec 1 k) (cconjSplit (hSplitVec 1 k)))
    rwa [mapPair_cconjSplit] at h1
  have h0 : (cmulB (qactB (0, 1) (gVec 0)) (cconjB (qactB (0, 1) (gVec 0)))).2 =
      (-2 : ℚ) • omegaPair 0 := by
    rw [cconjB_qactB, cmulB_qactB_left, cmulB_qactB_right, qactB_qactB,
      show qmulD 1 (0, 1) (qconjD (0, 1)) = (1, 0) by ext <;> simp [qmulD, qconjD],
      qactB_real, one_smul, cmulB_gVec_self_conj' 0]
    simp [sixfoldGSign]
  have h45 :
      cmulB (qactB (a / δ, b / δ) (gVec 4) + qactB (c / δ, e / δ) (gVec 5))
          (cconjB (qactB (a / δ, b / δ) (gVec 4) + qactB (c / δ, e / δ) (gVec 5))) +
      cmulB (qactB (-c / δ, e / δ) (gVec 4) + qactB (a / δ, -b / δ) (gVec 5))
          (cconjB (qactB (-c / δ, e / δ) (gVec 4) + qactB (a / δ, -b / δ) (gVec 5))) =
        (1 / δ) • cmulB (gVec 4) (cconjB (gVec 4)) +
        (1 / δ) • cmulB (gVec 5) (cconjB (gVec 5)) := by
    set α : ℚ × ℚ := (a / δ, b / δ)
    set β : ℚ × ℚ := (c / δ, e / δ)
    set γ : ℚ × ℚ := (-c / δ, e / δ)
    set η : ℚ × ℚ := (a / δ, -b / δ)
    have h44 : qmulD 1 (qconjD α) α + qmulD 1 (qconjD γ) γ = (1 / δ, 0) := by
      ext
      · dsimp [α, γ, qmulD, qconjD]; field_simp [hδ]; rw [← hsum]; ring
      · dsimp [α, γ, qmulD, qconjD]; field_simp [hδ]; ring
    have h54c : qmulD 1 (qconjD α) β + qmulD 1 (qconjD γ) η = (0, 0) := by
      ext <;> dsimp [α, β, γ, η, qmulD, qconjD] <;> (field_simp [hδ]; ring)
    have h45c : qmulD 1 (qconjD β) α + qmulD 1 (qconjD η) γ = (0, 0) := by
      ext <;> dsimp [α, β, γ, η, qmulD, qconjD] <;> (field_simp [hδ]; ring)
    have h55 : qmulD 1 (qconjD β) β + qmulD 1 (qconjD η) η = (1 / δ, 0) := by
      ext
      · dsimp [β, η, qmulD, qconjD]; field_simp [hδ]; rw [← hsum]; ring
      · dsimp [β, η, qmulD, qconjD]; field_simp [hδ]; ring
    simp only [cconjB_add', cmulB_add_left', cmulB_add_right', cconjB_qactB, cmulB_qactB_left,
      cmulB_qactB_right, qactB_add_right, qactB_qactB]
    have hgroup : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : CohB × CohB,
        (x1 + x2 + (x3 + x4)) + (y1 + y2 + (y3 + y4)) =
          (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) := fun _ _ _ _ _ _ _ _ ↦ by abel
    rw [hgroup, qactB_add_left, qactB_add_left, qactB_add_left, qactB_add_left,
      h44, h54c, h45c, h55, qactB_zero, qactB_zero, qactB_real, qactB_real, add_zero, add_zero]
  have hkah : kahlerB δ =
      omegaPair 0 + omegaPair 1 + omegaPair 2 + omegaPair 3 +
      δ⁻¹ • omegaPair 4 + δ⁻¹ • omegaPair 5 := by
    dsimp only [kahlerB, kahlerA, kahlerE, omegaPair]
    simp only [map_add, map_mul, map_smul, pullA_eA, pullE_eE]
    have hc0 : Fin.castAdd 4 (0 : Fin 8) = 0 := by decide
    have hc1 : Fin.castAdd 4 (1 : Fin 8) = 1 := by decide
    have hc2 : Fin.castAdd 4 (2 : Fin 8) = 2 := by decide
    have hc3 : Fin.castAdd 4 (3 : Fin 8) = 3 := by decide
    have hc4 : Fin.castAdd 4 (4 : Fin 8) = 4 := by decide
    have hc5 : Fin.castAdd 4 (5 : Fin 8) = 5 := by decide
    have hc6 : Fin.castAdd 4 (6 : Fin 8) = 6 := by decide
    have hc7 : Fin.castAdd 4 (7 : Fin 8) = 7 := by decide
    have hn0 : Fin.natAdd 8 (0 : Fin 4) = 8 := by decide
    have hn1 : Fin.natAdd 8 (1 : Fin 4) = 9 := by decide
    have hn2 : Fin.natAdd 8 (2 : Fin 4) = 10 := by decide
    have hn3 : Fin.natAdd 8 (3 : Fin 4) = 11 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hn0, hn1, hn2, hn3]
    abel
  change T (kahlerSplit 1) = (1 / 2 : ℚ) • kahlerB δ
  rw [hrel, map_sum, Fin.sum_univ_six]
  simp only [map_smul, hT_term]
  dsimp only [T]
  rw [ht0, ht1, ht2, ht3, ht4, ht5, h0]
  have h45_snd := congrArg Prod.snd h45
  simp only [Prod.snd_add, Prod.smul_snd, cmulB_gVec_self_conj'] at h45_snd
  dsimp only [sixfoldGSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h45_snd ⊢
  rw [cmulB_gVec_self_conj' 1, cmulB_gVec_self_conj' 2, cmulB_gVec_self_conj' 3]
  dsimp only [sixfoldGSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcombine :
      (-(-1 : ℚ) / 4) •
          (cmulB (qactB (a / δ, b / δ) (gVec 4) + qactB (c / δ, e / δ) (gVec 5))
            (cconjB (qactB (a / δ, b / δ) (gVec 4) + qactB (c / δ, e / δ) (gVec 5)))).2 +
      (-(-1 : ℚ) / 4) •
          (cmulB (qactB (-c / δ, e / δ) (gVec 4) + qactB (a / δ, -b / δ) (gVec 5))
            (cconjB (qactB (-c / δ, e / δ) (gVec 4) + qactB (a / δ, -b / δ) (gVec 5)))).2 =
      (1 / 4 : ℚ) • ((1 / δ) • ((-2 * -1 : ℚ) • omegaPair 4) +
        (1 / δ) • ((-2 * -1 : ℚ) • omegaPair 5)) := by
    rw [← smul_add, h45_snd]; norm_num
  rw [add_assoc _ _ ((_ : ℚ) • _), hcombine, hkah]
  simp only [smul_add, smul_smul, one_div]
  module

/-- **WEİL 6-FORMU TRANSFER KİMLİĞİ (`transfer_weilSplitForm_eq`)**:
`a² + b² + c² + e² = δ ≠ 0` için Lagrange üniter transferi `T` karmaşık Weil 6-formunu
**sıfır faz bulaşmasıyla** tam olarak `B_t` üzerindeki `weilFormB`'ye taşır:
`T((weilSplitForm 1).1) = -(1/(8δ)) · weilFormB.1` ve
`T((weilSplitForm 1).2) = -(1/(8δ)) · weilFormB.2`! -/
theorem transfer_weilSplitForm_eq (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    sixfoldUnitaryTransfer δ a b c e (weilSplitForm 1).1 =
      -(1 / (8 * δ)) • weilFormB.1 ∧
    sixfoldUnitaryTransfer δ a b c e (weilSplitForm 1).2 =
      -(1 / (8 * δ)) • weilFormB.2 := by
  let T := sixfoldUnitaryTransfer δ a b c e
  rcases transfer_on_hSplitVec δ a b c e with ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
  rcases cmulB_gVec_45_sq_and_swap with ⟨h44, h55, h54⟩
  have h45_wedge :
      cmulB (T (hSplitVec 1 4).1, T (hSplitVec 1 4).2)
        (T (hSplitVec 1 5).1, T (hSplitVec 1 5).2) =
      (1 / δ) • cmulB (gVec 4) (gVec 5) := by
    rw [ht4, ht5]
    set α : ℚ × ℚ := (a / δ, b / δ)
    set β : ℚ × ℚ := (c / δ, e / δ)
    set γ : ℚ × ℚ := (-c / δ, e / δ)
    set η : ℚ × ℚ := (a / δ, -b / δ)
    have hdet : qmulD 1 γ (-β) + qmulD 1 η α = (1 / δ, 0) := by
      ext
      · dsimp [α, β, γ, η, qmulD]; field_simp [hδ]; rw [← hsum]; ring
      · dsimp [α, β, γ, η, qmulD]; field_simp [hδ]; ring
    have hq0 : ∀ z : ℚ × ℚ, qactB z (0 : CohB × CohB) = 0 := fun z ↦ by
      ext <;> simp [qactB]
    have hqn : ∀ (z : ℚ × ℚ) (u : CohB × CohB), qactB z (-u) = qactB (-z) u := fun z u ↦ by
      ext <;> dsimp [qactB] <;> module
    simp only [cmulB_add_left', cmulB_add_right', cmulB_qactB_left, cmulB_qactB_right, qactB_qactB,
      h44, h55, h54, hq0, hqn, zero_add, add_zero]
    rw [qactB_add_left, hdet, qactB_real]
  have hprod : (T (hSplitProd 1).1, T (hSplitProd 1).2) =
      (-(1 / δ) • weilFormB.2, (1 / δ) • weilFormB.1) := by
    have hstep : (T (hSplitProd 1).1, T (hSplitProd 1).2) =
        cmulB (cmulB (cmulB (cmulB (T (hSplitVec 1 0).1, T (hSplitVec 1 0).2)
          (T (hSplitVec 1 1).1, T (hSplitVec 1 1).2))
          (T (hSplitVec 1 2).1, T (hSplitVec 1 2).2))
          (T (hSplitVec 1 3).1, T (hSplitVec 1 3).2))
          (cmulB (T (hSplitVec 1 4).1, T (hSplitVec 1 4).2)
            (T (hSplitVec 1 5).1, T (hSplitVec 1 5).2)) := by
      dsimp only [hSplitProd]
      simp only [mapPair_cmulSplit_one, cmulB_assoc']
    rw [hstep, ht0, ht1, ht2, ht3, h45_wedge, ← qactB_real (1 / δ)]
    simp only [cmulB_qactB_left, cmulB_qactB_right, qactB_qactB]
    have hq : qmulD 1 (1 / δ, 0) (0, 1) = (0, 1 / δ) := by ext <;> simp [qmulD]
    rw [hq]
    have hwb : cmulB (cmulB (cmulB (cmulB (gVec 0) (gVec 1)) (gVec 2)) (gVec 3))
        (cmulB (gVec 4) (gVec 5)) = weilFormB := by
      dsimp only [weilFormB]; simp only [cmulB_assoc']
    rw [hwb]
    ext <;> dsimp [qactB] <;> simp [neg_smul]
  have hhp := hSplitProd_eq_weilSplitForm 1
  have h1 := congrArg Prod.fst hprod
  have h2 := congrArg Prod.snd hprod
  rw [hhp] at h1 h2
  dsimp only at h1 h2
  simp only [one_pow, mul_one, map_smul] at h1 h2
  constructor
  · have hsc := congrArg (fun z : CohB ↦ (-1 / 8 : ℚ) • z) h2
    rw [smul_smul, show (-1 / 8 : ℚ) * -8 = 1 by norm_num, one_smul, smul_smul] at hsc
    rw [hsc]
    congr 1; field_simp [hδ]
  · have hsc := congrArg (fun z : CohB ↦ (1 / 8 : ℚ) • z) h1
    rw [smul_smul, show (1 / 8 : ℚ) * 8 = 1 by norm_num, one_smul, smul_smul] at hsc
    rw [hsc]
    congr 1; field_simp [hδ]

/-- **TRANSFER EDİLMİŞ KESEN `ch₃` KİMLİĞİ (`transfer_secantCh3EO_eq`)**:
`T(ch₃(E_eo)) = T((1/2) Im(ω_Weil⁺(1))) = -(1/(16δ)) · Im(g₀∧…∧g₅)` (sıfır faz bulaşması!). -/
theorem transfer_secantCh3EO_eq (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) =
      -(1 / (16 * δ)) • weilFormB.2 := by
  rw [map_smul, (transfer_weilSplitForm_eq δ hδ a b c e hsum).2, smul_smul]
  congr 1; field_simp [hδ]; ring

/-- **TAM TRANSFER EDİLMİŞ KESEN CHERN KARAKTERİ (`transfer_secantChEO_full_closed_form`)**:
`secantChEO 1`'in `B_t = A_t × E²` üzerindeki tüm derece bileşenleri (`ch₀, ch₂, ch₄, ch₆` ve saf
`ch₃ = -(1/(16δ)) · weilFormB.2`). -/
theorem transfer_secantChEO_full_closed_form (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    sixfoldUnitaryTransfer δ a b c e (secantChEO 1) =
      (-1 / 16 : ℚ) • (1 : CohB) + (1 / 32 : ℚ) • (kahlerB δ) ^ 2 -
      (1 / 384 : ℚ) • (kahlerB δ) ^ 4 + (1 / 11520 : ℚ) • (kahlerB δ) ^ 6 -
      (1 / (16 * δ)) • weilFormB.2 := by
  rw [secantChEO_exact_closed_form 1 (by norm_num)]
  simp only [map_add, map_sub, map_smul, map_one, map_pow,
    transfer_kahlerSplit_eq δ hδ a b c e hsum, (transfer_weilSplitForm_eq δ hδ a b c e hsum).2,
    smul_pow, smul_smul]
  norm_num
  rw [← sub_eq_add_neg]
  congr 2; field_simp [hδ]; ring

/-- **FAZ 39 `Ω₂₀(δ)` ↔ FAZ 40 KESEN `ch₃` KÖPRÜSÜ (`omega20_from_transferred_secantCh3`)**:
`a² + b² + c² + e² = δ ≠ 0` için Faz 39'daki kanonik Casimir `(3,3)`-sınıfı `Ω₂₀(δ)` tam olarak
`Ω₂₀(δ) = -(4δ/3) · (kahlerB δ)³ - (320δ) · T(ch₃(E_eo))` biçimindedir! -/
theorem omega20_from_transferred_secantCh3 (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    omega20 δ hδ =
      (-(4 * δ / 3)) • (kahlerB δ) ^ 3 -
      (320 * δ) • sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) := by
  rw [omega20_exact_decomposition δ hδ, transfer_secantCh3EO_eq δ hδ a b c e hsum,
    smul_smul, show (320 * δ) * -(1 / (16 * δ)) = -(20 : ℚ) by field_simp [hδ]; ring]
  module

/-- **HER `δ > 0` İÇİN TAM ÜNİTER TRANSFER VARLIĞI
(`exists_sixfold_unitary_transfer_for_all_pos`)**:
`K = ℚ(i)` üzerindeki her `δ > 0` için (özellikle norm-dışı `δ = 3`!), `CohXXhat ≃ₐ[ℚ] CohB`
cebir eşyapısı kurulup `kahlerSplit 1`, `(weilSplitForm 1).2` ve `omega20 δ` tam taşınır. -/
theorem exists_sixfold_unitary_transfer_for_all_pos {δ : ℚ} (hδ : 0 < δ) :
    ∃ a b c e : ℚ, ∃ hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ,
      let eAlg := sixfoldUnitaryEquiv δ (ne_of_gt hδ) a b c e hsum
      eAlg (kahlerSplit 1) = (1 / 2 : ℚ) • kahlerB δ ∧
      eAlg ((1 / 2 : ℚ) • (weilSplitForm 1).2) = -(1 / (16 * δ)) • weilFormB.2 ∧
      omega20 δ (ne_of_gt hδ) =
        (-(4 * δ / 3)) • (kahlerB δ) ^ 3 -
        (320 * δ) • eAlg ((1 / 2 : ℚ) • (weilSplitForm 1).2) := by
  obtain ⟨a, b, c, e, hsum⟩ := rat_sum_four_squares hδ
  refine ⟨a, b, c, e, hsum, ?_, ?_, ?_⟩
  · exact transfer_kahlerSplit_eq δ (ne_of_gt hδ) a b c e hsum
  · exact transfer_secantCh3EO_eq δ (ne_of_gt hδ) a b c e hsum
  · exact omega20_from_transferred_secantCh3 δ (ne_of_gt hδ) a b c e hsum

end LagrangeUnitarySixfoldTransfer

-- === BÖLÜM 2: Saf E² Künneth Büzmesi, Cebirsellik Denkliği ve Phantom₄(A_t) Köprüsü ===

section PureKunnethRecoveryAndPhantomBridge

private lemma eE_sq_zero' (r : Fin 4) : eE r * eE r = 0 := ExteriorAlgebra.ι_sq_zero _

private lemma eE_swap' (r s : Fin 4) : eE r * eE s = -(eE s * eE r) := ι_anticomm _ _

private lemma extRep4_eE (r : Fin 4) : extRep 4 (eE r) = extMulOp 4 r := by
  dsimp only [extRep, eE]
  rw [ExteriorAlgebra.lift_ι_apply]
  dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hjr; simp [Pi.single_eq_of_ne hjr]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma intE2_e0123' : intE2 (eE 0 * eE 1 * eE 2 * eE 3) = 1 := by
  change extRep 4 (eE 0 * eE 1 * eE 2 * eE 3) (fun s ↦ if s = ∅ then 1 else 0) Finset.univ = 1
  simp only [map_mul, extRep4_eE]
  change extMulOp 4 0 (extMulOp 4 1 (extMulOp 4 2 (extMulOp 4 3
    (fun s ↦ if s = ∅ then 1 else 0)))) Finset.univ = 1
  have h0 : (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 0 := by decide
  have h2 : (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 := by decide
  have h3 : (3 : Fin 4) ∈ (((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2 := by decide
  have hf0 : ((Finset.univ : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
  have hf1 : (((Finset.univ : Finset (Fin 4)).erase 0).filter (· < 1)).card = 0 := by decide
  have hf2 : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).filter (· < 2)).card = 0 := by
    decide
  have hf3 : (((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).filter (· < 3)).card =
      0 := by decide
  have hemp : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2).erase 3 = ∅ := by decide
  dsimp only [extMulOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [h0, h1, h2, h3, hf0, hf1, hf2, hf3, hemp, ↓reduceIte, pow_zero, one_mul]

private lemma weilFormB_im_contractions (δ : ℚ) :
    contractE2 weilFormB.2 imG25E = (-2 : ℚ) • weilReA ∧
    contractE2 weilFormB.2 reG25E = (-2 : ℚ) • weilImA ∧
    contractE2 weilFormB.2 (kahlerE δ) = 0 := by
  have h10 : intE2 (eE 1 * eE 2 * eE 0 * eE 3) = 1 := by
    have h : eE 1 * eE 2 * eE 0 * eE 3 = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 1 * eE 2 * eE 0 * eE 3 = eE 1 * (eE 2 * eE 0) * eE 3 := by simp [mul_assoc]
        _ = -(eE 1 * eE 0 * eE 2 * eE 3) := by rw [eE_swap' 2 0]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [eE_swap' 1 0]; noncomm_ring
    rw [h, intE2_e0123']
  have h03 : intE2 (eE 0 * eE 3 * eE 1 * eE 2) = 1 := by
    have h : eE 0 * eE 3 * eE 1 * eE 2 = eE 0 * eE 1 * eE 2 * eE 3 := by
      calc eE 0 * eE 3 * eE 1 * eE 2 = eE 0 * (eE 3 * eE 1) * eE 2 := by simp [mul_assoc]
        _ = -(eE 0 * eE 1 * (eE 3 * eE 2)) := by rw [eE_swap' 3 1]; noncomm_ring
        _ = eE 0 * eE 1 * eE 2 * eE 3 := by rw [eE_swap' 3 2]; noncomm_ring
    rw [h, intE2_e0123']
  have h02 : intE2 (eE 0 * eE 2 * eE 1 * eE 3) = -1 := by
    have h : eE 0 * eE 2 * eE 1 * eE 3 = -(eE 0 * eE 1 * eE 2 * eE 3) := by
      calc eE 0 * eE 2 * eE 1 * eE 3 = eE 0 * (eE 2 * eE 1) * eE 3 := by simp [mul_assoc]
        _ = -(eE 0 * eE 1 * eE 2 * eE 3) := by rw [eE_swap' 2 1]; noncomm_ring
    rw [h, map_neg, intE2_e0123']
  have h13 : intE2 (eE 1 * eE 3 * eE 0 * eE 2) = -1 := by
    have h : eE 1 * eE 3 * eE 0 * eE 2 = -(eE 0 * eE 1 * eE 2 * eE 3) := by
      calc eE 1 * eE 3 * eE 0 * eE 2 = eE 1 * (eE 3 * eE 0) * eE 2 := by simp [mul_assoc]
        _ = -(eE 1 * eE 0 * (eE 3 * eE 2)) := by rw [eE_swap' 3 0]; noncomm_ring
        _ = eE 0 * eE 1 * (eE 3 * eE 2) := by rw [eE_swap' 1 0]; noncomm_ring
        _ = -(eE 0 * eE 1 * eE 2 * eE 3) := by rw [eE_swap' 3 2]; noncomm_ring
    rw [h, map_neg, intE2_e0123']
  have hz : ∀ a b c d : Fin 4, (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) →
      eE a * eE b * eE c * eE d = 0 := by
    intro a b c d h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eE_sq_zero', zero_mul, zero_mul]
    · calc eE a * eE b * eE a * eE d = -(eE a * eE a * eE b * eE d) := by
            rw [mul_assoc (eE a), eE_swap' b a]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero', zero_mul, zero_mul, neg_zero]
    · calc eE a * eE b * eE c * eE a = eE a * eE b * (eE c * eE a) := by simp [mul_assoc]
        _ = -(eE a * (eE b * eE a) * eE c) := by rw [eE_swap' c a]; noncomm_ring
        _ = (eE a * eE a) * eE b * eE c := by rw [eE_swap' b a]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero', zero_mul, zero_mul]
    · rw [mul_assoc (eE a), eE_sq_zero', mul_zero, zero_mul]
    · calc eE a * eE b * eE c * eE b = eE a * (eE b * (eE c * eE b)) := by simp [mul_assoc]
        _ = -(eE a * ((eE b * eE b) * eE c)) := by rw [eE_swap' c b]; noncomm_ring
        _ = 0 := by rw [eE_sq_zero', zero_mul, mul_zero, neg_zero]
    · rw [mul_assoc, mul_assoc, eE_sq_zero', mul_zero, mul_zero]
  have hii : intE2 (imG25E * imG25E) = -2 := by
    dsimp only [imG25E]; simp only [sub_mul, mul_sub, map_sub, ← mul_assoc]
    rw [hz 1 2 1 2 (by simp), hz 0 3 0 3 (by simp), map_zero, h10, h03]; ring
  have hrr : intE2 (reG25E * reG25E) = -2 := by
    dsimp only [reG25E]; simp only [add_mul, mul_add, map_add, ← mul_assoc]
    rw [hz 0 2 0 2 (by simp), hz 1 3 1 3 (by simp), map_zero, h02, h13]; ring
  have hri : intE2 (reG25E * imG25E) = 0 := by
    dsimp only [reG25E, imG25E]; simp only [add_mul, mul_sub, map_add, map_sub, ← mul_assoc]
    rw [hz 0 2 1 2 (by simp), hz 0 2 0 3 (by simp), hz 1 3 1 2 (by simp), hz 1 3 0 3 (by simp),
      map_zero]; ring
  have hir : intE2 (imG25E * reG25E) = 0 := by
    dsimp only [reG25E, imG25E]; simp only [sub_mul, mul_add, map_sub, map_add, ← mul_assoc]
    rw [hz 1 2 0 2 (by simp), hz 1 2 1 3 (by simp), hz 0 3 0 2 (by simp), hz 0 3 1 3 (by simp),
      map_zero]; ring
  have hik : intE2 (imG25E * kahlerE δ) = 0 := by
    dsimp only [kahlerE, imG25E]
    simp only [sub_mul, mul_add, mul_smul_comm, map_sub, map_add, map_smul, ← mul_assoc]
    rw [hz 1 2 0 1 (by simp), hz 1 2 2 3 (by simp), hz 0 3 0 1 (by simp), hz 0 3 2 3 (by simp),
      map_zero]; ring
  have hrk : intE2 (reG25E * kahlerE δ) = 0 := by
    dsimp only [kahlerE, reG25E]
    simp only [add_mul, mul_add, mul_smul_comm, map_add, map_smul, ← mul_assoc]
    rw [hz 0 2 0 1 (by simp), hz 0 2 2 3 (by simp), hz 1 3 0 1 (by simp), hz 1 3 2 3 (by simp),
      map_zero]; ring
  have hexp : ∀ ν : CohE,
      contractE2 weilFormB.2 ν = intE2 (imG25E * ν) • weilReA + intE2 (reG25E * ν) • weilImA := by
    intro ν
    rw [weilFormB_im_eq_kunneth]
    dsimp only [contractE2]
    rw [add_mul, map_add]
    exact congrArg₂ (· + ·) (contractE2_pullA_mul_pullE weilReA imG25E ν)
      (contractE2_pullA_mul_pullE weilImA reG25E ν)
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp imG25E, hii, hri, zero_smul, add_zero]
  · rw [hexp reG25E, hir, hrr, zero_smul, zero_add]
  · rw [hexp (kahlerE δ), hik, hrk, zero_smul, zero_smul, add_zero]

/-- **SAF `E²` KÜNNETH BÜZMESİYLE `W_K(A_t)` GERİ KAZANIMI
(`transferred_secantCh3_contractions_recover_weilA`)**:
`a² + b² + c² + e² = δ ≠ 0` için transfer edilmiş kesen Chern sınıfı
`T(ch₃(E_eo)) = T((1/2) Im(ω_Weil⁺(1)))` sınıfının `E²` üzerindeki `(1,1)`-bölen sınıflarıyla
büzmeleri **sıfır Kähler bulaşmasıyla** tam `W_K(A_t)` Weil uzayını geri verir:
1. `⟨T(ch₃(E_eo)), Im(g₂∧g₅)⟩ = (1/(8δ)) · w_re`,
2. `⟨T(ch₃(E_eo)), Re(g₂∧g₅)⟩ = (1/(8δ)) · w_im`,
3. `⟨T(ch₃(E_eo)), Ω_{E,inv}(δ)⟩ = 0`! -/
theorem transferred_secantCh3_contractions_recover_weilA (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ) :
    let α := sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2)
    contractE2 α imG25E = (1 / (8 * δ)) • weilReA ∧
    contractE2 α reG25E = (1 / (8 * δ)) • weilImA ∧
    contractE2 α (kahlerE δ) = 0 := by
  intro α
  have hα : α = -(1 / (16 * δ)) • weilFormB.2 := transfer_secantCh3EO_eq δ hδ a b c e hsum
  have hsm : ∀ (r : ℚ) (x : CohB) (ν : CohE), contractE2 (r • x) ν = r • contractE2 x ν :=
    fun r x ν ↦ by dsimp only [contractE2]; rw [smul_mul_assoc, map_smul]
  rcases weilFormB_im_contractions δ with ⟨hre, him, hkah⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hα, hsm, hre, smul_smul]; congr 1; field_simp [hδ]; ring
  · rw [hα, hsm, him, smul_smul]; congr 1; field_simp [hδ]; ring
  · rw [hα, hsm, hkah, smul_zero]

/-- **KESEN `ch₃` ↔ `Ω₂₀(δ)` ↔ `W_K(A_t)` CEBİRSELLİK DENKLİĞİ
(`transferred_secantCh3_algebraicity_equiv`)**:
`a² + b² + c² + e² = δ ≠ 0` için, `(1,1)`-bölen itmesi ve çarpımı altında kapalı herhangi iki
alt uzay `AlgB ≤ H•(B_t, ℚ)` ve `AlgA ≤ H•(A_t, ℚ)` için:
1. `T(ch₃(E_eo)) ∈ AlgB ↔ W_K(A_t) ≤ AlgA` (`(kahlerB δ)³ ∈ AlgB` varsayımı bile gerekmeden!),
2. `(kahlerB δ)³ ∈ AlgB` altında ayrıca `T(ch₃(E_eo)) ∈ AlgB ↔ Ω₂₀(δ) ∈ AlgB`! -/
theorem transferred_secantCh3_algebraicity_equiv (δ : ℚ) (hδ : δ ≠ 0) (a b c e : ℚ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ)
    (AlgB : Submodule ℚ CohB) (AlgA : Submodule ℚ CohA)
    (hPush : ∀ α ∈ AlgB, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → contractE2 α ν ∈ AlgA)
    (hProd : ∀ β ∈ AlgA, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → pullA β * pullE ν ∈ AlgB) :
    (sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) ∈ AlgB ↔
      weilSpaceA ≤ AlgA) ∧
    ((kahlerB δ) ^ 3 ∈ AlgB →
      (sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) ∈ AlgB ↔
        omega20 δ hδ ∈ AlgB)) := by
  rcases transferred_secantCh3_contractions_recover_weilA δ hδ a b c e hsum with ⟨hre, him, _⟩
  rcases e2_contraction_classes_are_hodge11 δ with ⟨h11_re, h11_im, _⟩
  have h1 : sixfoldUnitaryTransfer δ a b c e ((1 / 2 : ℚ) • (weilSplitForm 1).2) ∈ AlgB ↔
      weilSpaceA ≤ AlgA := by
    constructor
    · intro hT
      rw [weilSpaceA, Submodule.span_le]
      rintro x (rfl | rfl)
      · have hm : (1 / (8 * δ)) • weilReA ∈ AlgA := hre ▸ hPush _ hT imG25E h11_im
        have hs := AlgA.smul_mem (8 * δ) hm
        rwa [smul_smul, show (8 * δ) * (1 / (8 * δ)) = 1 by field_simp [hδ], one_smul] at hs
      · have hm : (1 / (8 * δ)) • weilImA ∈ AlgA := him ▸ hPush _ hT reG25E h11_re
        have hs := AlgA.smul_mem (8 * δ) hm
        rwa [smul_smul, show (8 * δ) * (1 / (8 * δ)) = 1 by field_simp [hδ], one_smul] at hs
    · intro hW
      have hwre : weilReA ∈ AlgA := hW (Submodule.subset_span (by simp))
      have hwim : weilImA ∈ AlgA := hW (Submodule.subset_span (by simp))
      rw [transfer_secantCh3EO_eq δ hδ a b c e hsum, weilFormB_im_eq_kunneth]
      exact AlgB.smul_mem _ (AlgB.add_mem (hProd _ hwre imG25E h11_im) (hProd _ hwim reG25E h11_re))
  refine ⟨h1, fun hKah ↦ ?_⟩
  rw [h1, ← sixfold_omega20_algebraicity_equiv δ hδ AlgB AlgA hPush hProd hKah]

-- --- Faz 29 Phantom_{2m}(X, e) Köprüsü ---

/-- **CEBİRSEL ALT UZAY ↔ `Phantom_{2m}(X, e)` DİKLİK, AYRIKLIK VE YOKOLUŞ TEOREMİ
(`algebraic_subspace_ortho_and_disjoint_phantom_of_hironaka`)**:
Her `m ≥ 1`, pürüzsüz projektif `2m`-katlı `X`, Hironaka çözünürlüğü
`HasSmoothResolutionOfMiddleCycles m toSpecX` ve herhangi bir cebirsel alt uzay
`W ≤ canonicalAlgebraicClasses (2 * m) toSpecX m` için:
1. `W` içindeki her sınıf `Phantom_{2m}(X, e)` içindeki tüm hayalet sınıflarına diktir;
2. `W` hiçbir sıfırdan farklı hayalet sınıfı içermez (`W ∩ Phantom_{2m}(X, e) = ⊥`);
3. `P^{2m}(X) ∩ Hdg^m(X)` tümüyle `canonicalAlgebraicClasses ⊔ W` içinde kalıyorsa,
   **`primitivePhantomSubspace (m := m) e = ⊥`** (hayalet uzayı tam sıfırlanır!). -/
theorem algebraic_subspace_ortho_and_disjoint_phantom_of_hironaka {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (e : ProjectiveEmbedding toSpecX) (hRes : HasSmoothResolutionOfMiddleCycles m toSpecX)
    (W : Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)))
    (hW : W ≤ canonicalAlgebraicClasses (2 * m) toSpecX m) :
    (∀ α : primitiveMiddleHodgeSubspace (m := m) e, α ∈ primitivePhantomSubspace (m := m) e →
      ∀ w ∈ W, smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w α.val = 0) ∧
    (∀ α : primitiveMiddleHodgeSubspace (m := m) e, α ∈ primitivePhantomSubspace (m := m) e →
      α.val ∈ W → α = 0) ∧
    ((∀ α : primitiveMiddleHodgeSubspace (m := m) e,
        α.val ∈ canonicalAlgebraicClasses (2 * m) toSpecX m ⊔ W) →
      primitivePhantomSubspace (m := m) e = ⊥) := by
  have hortho := (phantom_ortho_and_counterexample_of_hironaka hm e hRes).1
  have h1 : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e → ∀ w ∈ W,
        smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) w α.val = 0 :=
    fun α hα w hw ↦ hortho α hα w (hW hw)
  have h2 : ∀ α : primitiveMiddleHodgeSubspace (m := m) e,
      α ∈ primitivePhantomSubspace (m := m) e → α.val ∈ W → α = 0 := by
    intro α hα hαW
    have hself0 := h1 α hα α.val hαW
    exact Subtype.ext
      ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1 α.prop.2).mpr hself0)
  refine ⟨h1, h2, fun hcov ↦ ?_⟩
  rw [Submodule.eq_bot_iff]
  intro α hα
  have hsup : canonicalAlgebraicClasses (2 * m) toSpecX m ⊔ W =
      canonicalAlgebraicClasses (2 * m) toSpecX m := sup_eq_left.mpr hW
  have hα_alg : α.val ∈ canonicalAlgebraicClasses (2 * m) toSpecX m := by
    have hm' := hcov α
    rwa [hsup] at hm'
  have hself0 := hortho α hα α.val hα_alg
  exact Subtype.ext
    ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) e α.prop.1 α.prop.2).mpr hself0)

/-- **4-KATLI WEİL `Phantom₄(A_t)` YOKOLUŞ KÖPRÜSÜ (`fourfold_weil_phantom_elimination_bridge`)**:
`a² + b² + c² + e_q² = δ ≠ 0` (ör. norm-dışı `δ = 3`!) için pürüzsüz projektif indirgenemez
4-katlı `A` (`2 * 2 = 4`), Hironaka çözünürlüğü `HasSmoothResolutionOfMiddleCycles 2 toSpecA`,
`(1,1)`-bölen büzmesine kapalı `AlgB, AlgA` ve `AlgA`'yı `canonicalAlgebraicClasses` içine taşıyan
`φ : CohA →ₗ[ℚ] H⁴(A, ℚ)` için:
**Transfer edilmiş Markman kesen Chern sınıfı `T(ch₃(E_eo)) ∈ AlgB` ise**:
1. Tüm 2-boyutlu Weil uzayı `W_K(A_t)` cebirseldir (`weilSpaceA ≤ AlgA` ve
   `φ(W_K(A_t)) ≤ canonicalAlgebraicClasses 4 toSpecA 2`);
2. `φ(W_K(A_t))` tüm `Phantom₄(A, emb)` uzayına diktir ve hiçbir sıfırdan farklı hayalet sınıfı
   `φ(W_K(A_t))` içinde olamaz;
3. Genel Weil 4-katlısında (`∀ α ∈ P⁴ ∩ Hdg², α ∈ Alg²(A) ⊔ φ(W_K(A_t))`),
   **`Phantom₄(A, emb) = ⊥`**, **`(Π_{Phantom}(emb))_* = 0`** ve
   **`HasRightConiveauOneHodgeProjector (m := 2) emb`** koşulsuz çıkar! -/
theorem fourfold_weil_phantom_elimination_bridge {A : Scheme.{u}}
    {toSpecA : A ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * 2) toSpecA] [IsProjectiveOverSpecC toSpecA]
    [IrreducibleSpace A] (emb : ProjectiveEmbedding toSpecA)
    (hRes : HasSmoothResolutionOfMiddleCycles 2 toSpecA)
    (δ : ℚ) (hδ : δ ≠ 0) (a b c e_q : ℚ) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + e_q ^ 2 = δ)
    (AlgB : Submodule ℚ CohB) (AlgA : Submodule ℚ CohA)
    (hPush : ∀ α ∈ AlgB, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → contractE2 α ν ∈ AlgA)
    (hProd : ∀ β ∈ AlgA, ∀ ν : CohE, extDeriv hodgeOpE ν = 0 → pullA β * pullE ν ∈ AlgB)
    (φ : CohA →ₗ[ℚ] RationalSingularCohomology (TopCat.of (ComplexPoints toSpecA)) (2 * 2))
    (hφ : ∀ β ∈ AlgA, φ β ∈ canonicalAlgebraicClasses (2 * 2) toSpecA 2)
    (hSecAlg : sixfoldUnitaryTransfer δ a b c e_q ((1 / 2 : ℚ) • (weilSplitForm 1).2) ∈ AlgB) :
    weilSpaceA ≤ AlgA ∧
    Submodule.map φ weilSpaceA ≤ canonicalAlgebraicClasses (2 * 2) toSpecA 2 ∧
    (∀ α : primitiveMiddleHodgeSubspace (m := 2) emb,
      α ∈ primitivePhantomSubspace (m := 2) emb →
      ∀ w ∈ Submodule.map φ weilSpaceA,
        smoothProjective_middlePairing (m := 2) (toSpecX := toSpecA) w α.val = 0) ∧
    (∀ α : primitiveMiddleHodgeSubspace (m := 2) emb,
      α ∈ primitivePhantomSubspace (m := 2) emb →
      α.val ∈ Submodule.map φ weilSpaceA → α = 0) ∧
    ((∀ α : primitiveMiddleHodgeSubspace (m := 2) emb,
        α.val ∈ canonicalAlgebraicClasses (2 * 2) toSpecA 2 ⊔ Submodule.map φ weilSpaceA) →
      primitivePhantomSubspace (m := 2) emb = ⊥ ∧
      correspondenceAction (d := 2 * 2) (toSpecX := toSpecA) (by omega : 2 * 2 ≤ 2 * (2 * 2))
        (primitivePhantomProjector (m := 2) emb) = 0 ∧
      HasRightConiveauOneHodgeProjector (m := 2) emb) := by
  have hW : weilSpaceA ≤ AlgA :=
    (transferred_secantCh3_algebraicity_equiv δ hδ a b c e_q hsum AlgB AlgA hPush hProd).1.mp
      hSecAlg
  have hmap : Submodule.map φ weilSpaceA ≤ canonicalAlgebraicClasses (2 * 2) toSpecA 2 := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hφ β (hW hβ)
  rcases algebraic_subspace_ortho_and_disjoint_phantom_of_hironaka (m := 2) (by omega)
      emb hRes (Submodule.map φ weilSpaceA) hmap with ⟨hortho, hdisj, hbot⟩
  refine ⟨hW, hmap, hortho, hdisj, fun hcov ↦ ?_⟩
  have hPbot : primitivePhantomSubspace (m := 2) emb = ⊥ := hbot hcov
  have hSub : Subsingleton (primitivePhantomSubspace (m := 2) emb) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    rw [hPbot, Submodule.mem_bot] at hx hy
    change x = y
    rw [hx, hy]
  have hEq := hasRightConiveauOneHodgeProjector_iff_phantomProjector_zero (m := 2) (by omega) emb
  have hProj0 : correspondenceAction (d := 2 * 2) (toSpecX := toSpecA)
      (by omega : 2 * 2 ≤ 2 * (2 * 2)) (primitivePhantomProjector (m := 2) emb) = 0 :=
    hEq.2.mpr hSub
  exact ⟨hPbot, hProj0, hEq.1.mpr hProj0⟩

end PureKunnethRecoveryAndPhantomBridge

-- === BÖLÜM 3: Buchweitz–Flenner Yarı-Düzenlilik Denetimi ve Faz 40 Genel Sentezi ===

section SemiregularityAuditAndPhase40Synthesis

/-- **6-KATLI `A₀⁶` HODGE ENGEL VE MODULİ BOYUT DENETİMİ
(`sixfold_hodge_obstruction_dimensions`)**:
Abelian 6-katlı `A₀⁶` üzerinde Buchweitz–Flenner yarı-düzenlilik hedef uzayı
`⨁_{q=0}^4 H^{q, q+2}(A₀⁶)` boyutları tam `15 + 120 + 225 + 120 + 15 = 495 = C(12, 4)` olup,
Siegel moduli boyutu `21`, `SU(3,3)` Weil ailesi boyutu `9`, kodimension `12` ve `W₂₀⁺` boyutu
`20`'dir. -/
theorem sixfold_hodge_obstruction_dimensions :
    Nat.choose 6 0 * Nat.choose 6 2 = 15 ∧
    Nat.choose 6 1 * Nat.choose 6 3 = 120 ∧
    Nat.choose 6 2 * Nat.choose 6 4 = 225 ∧
    Nat.choose 6 3 * Nat.choose 6 5 = 120 ∧
    Nat.choose 6 4 * Nat.choose 6 6 = 15 ∧
    (∑ q ∈ Finset.range 5, Nat.choose 6 q * Nat.choose 6 (q + 2)) = 495 ∧
    Nat.choose 12 4 = 495 ∧
    Nat.choose 7 2 = 21 ∧
    3 * 3 = 9 ∧
    Nat.choose 7 2 - 3 * 3 = 12 ∧
    Nat.choose 6 3 = 20 := by
  decide

/-- **BUCHWEİTZ–FLENNER YARI-DÜZENLİLİK ENGEL YOKOLUŞ ÖLÇÜTÜ
(`semiregularity_obstruction_vanishing_criterion`)**:
Doğrusal cebirsel çekirdek: `σ : Obs →ₗ[ℚ] H` yarı-düzenlilik haritası ve `V_def` boyunca
Hodge-tipini koruyan (`∀ v ∈ V_def, σ (ob v) = 0`) deformasyonlar için:
1. `σ` enjektif (`ker σ = ⊥`) ise `V_def` boyunca **tüm engeller sıfırlanır**
   (`∀ v ∈ V_def, ob v = 0`);
2. Sonlu boyutlu `Obs` için `finrank (range σ) = finrank Obs` eşitliği `σ`'nın enjektifliğini
   (ve dolayısıyla tüm engellerin sıfırlanmasını) garanti eder! -/
theorem semiregularity_obstruction_vanishing_criterion
    {Obs Def H : Type*} [AddCommGroup Obs] [Module ℚ Obs]
    [AddCommGroup H] [Module ℚ H]
    (σ : Obs →ₗ[ℚ] H) (ob : Def → Obs) (V_def : Set Def)
    (hHodgePersist : ∀ v ∈ V_def, σ (ob v) = 0) :
    (∀ v ∈ V_def, ob v ∈ LinearMap.ker σ) ∧
    (Function.Injective σ → ∀ v ∈ V_def, ob v = 0) ∧
    (Module.Finite ℚ Obs →
      Module.finrank ℚ (LinearMap.range σ) = Module.finrank ℚ Obs →
      Function.Injective σ ∧ ∀ v ∈ V_def, ob v = 0) := by
  have hker : ∀ v ∈ V_def, ob v ∈ LinearMap.ker σ := fun v hv ↦ by
    rw [LinearMap.mem_ker]; exact hHodgePersist v hv
  have hinj : Function.Injective σ → ∀ v ∈ V_def, ob v = 0 := fun hσ v hv ↦
    hσ (by rw [hHodgePersist v hv, map_zero])
  refine ⟨hker, hinj, fun hfin hrank ↦ ?_⟩
  have hker0 : Module.finrank ℚ (LinearMap.ker σ) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker σ
    omega
  have hbot : LinearMap.ker σ = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hσinj : Function.Injective σ := LinearMap.ker_eq_bot.mp hbot
  exact ⟨hσinj, hinj hσinj⟩

/-- **FAZ 40 KOŞULSUZ GENEL SENTEZ TEOREMİ
(`phase40_markman_secant_orlov_weil_phantom_synthesis`)**:
Sıfır yeni `structure`, `0 sorry`, `0 admit`, `0` özel `axiom` ile Faz 38 + 39 + 40A + 40B'nin
tek teoremde birleşimi:
1. **4-katlı K3 iniş imkânsızlığı**: `δ = 3` (`K = ℚ(i)`) için `V₁₂` indirgenemez ve
   `dim_ℚ W_K(A_t) = 2`;
2. **Norm-dışı engel ve Lagrange 4-kare aşımı**: `2 ∉ N(ℚ(√(-3)))` (`not_norm_two_in_qSqrtNeg3`),
   buna karşın hem `(K = ℚ(i), δ = 3)` hem `(K = ℚ(√(-3)), δ = 2)` hem de `K = ℚ(i)` üzerinde
   **her `δ > 0`** Lagrange `2 × 2` üniter matrisiyle 6-katlıda çözülür;
3. **`Spin(6,6)` + Simetrik Orlov–Mukai motoru (`d = 1`)**:
   - `(cliffordAct66 u ξ)² = (∑ ξ_i u_i) · id`,
   - `⟨v_even(1), v_odd(1)⟩_Muk = -4`,
   - `secantChEO 1` için `rk = -1/16`, `c₁ = 0`, saf `ch₃ = (1/2) Im(ω_Weil⁺(1))`,
   - Tüm 35-boyutlu `su(3,3)` altında `secantChEO 1`, `secantChEE 1`, `secantChOO 1` her derecede
     tam değişmez;
4. **Kurucu `A₀ ≃ B_t` üniter transfer ve saf `E²` Künneth geri kazanımı (her `δ > 0`)**:
   - `eAlg : CohXXhat ≃ₐ[ℚ] CohB` için `eAlg (kahlerSplit 1) = (1/2) Ω_{6,inv}(δ)`,
     `eAlg (ch₃(E_eo)) = -(1/(16δ)) Im(g₀∧…∧g₅)`,
   - `Ω₂₀(δ) = -(4δ/3) Ω_{6,inv}(δ)³ - (320δ) eAlg(ch₃(E_eo))`,
   - `⟨eAlg(ch₃(E_eo)), Im(g₂∧g₅)⟩ = (1/(8δ)) w_re`,
     `⟨eAlg(ch₃(E_eo)), Re(g₂∧g₅)⟩ = (1/(8δ)) w_im`,
     `⟨eAlg(ch₃(E_eo)), Ω_{E,inv}(δ)⟩ = 0`;
5. **Buchweitz–Flenner engel boyutu**: `∑_{q=0}^4 h^{q, q+2}(A₀⁶) = 495 = C(12, 4)`,
   `dim SU(3,3)-Weil = 9`, kodimension `12`. -/
theorem phase40_markman_secant_orlov_weil_phantom_synthesis {δ : ℚ} (hδ : 0 < δ) :
    (∀ U : Submodule ℚ ExtTwoK4, IsSuInvariant 3 U → U = ⊥ ∨ U = ⊤) ∧
    Module.finrank ℚ weilSpaceA = 2 ∧
    (¬ ∃ x y : ℚ, x ^ 2 + 3 * y ^ 2 = 2) ∧
    (∀ u ξ : Fin 6 → ℚ, ∀ x : CohX,
      cliffordAct66 u ξ (cliffordAct66 u ξ x) = (∑ i : Fin 6, ξ i * u i) • x) ∧
    mukaiPairingX (secantEven 1) (secantOdd 1) = -4 ∧
    (extCoord 12 (secantChEO 1) ∅ = -1 / 16 ∧
      (∀ s : Finset (Fin 12), s.card = 2 → extCoord 12 (secantChEO 1) s = 0) ∧
      (∀ s : Finset (Fin 12), s.card = 6 →
        extCoord 12 (secantChEO 1) s = extCoord 12 ((1 / 2 : ℚ) • (weilSplitForm 1).2) s)) ∧
    (∀ X : Matrix (Fin 6) (Fin 6) (ℚ × ℚ), IsSuSplit X →
      extDeriv (suSplitRealOp 1 X) (secantChEO 1) = 0 ∧
      extDeriv (suSplitRealOp 1 X) (secantChEE 1) = 0 ∧
      extDeriv (suSplitRealOp 1 X) (secantChOO 1) = 0) ∧
    (∃ a b c e : ℚ, ∃ hsum : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = δ,
      let eAlg := sixfoldUnitaryEquiv δ (ne_of_gt hδ) a b c e hsum
      let α := eAlg ((1 / 2 : ℚ) • (weilSplitForm 1).2)
      eAlg (kahlerSplit 1) = (1 / 2 : ℚ) • kahlerB δ ∧
      α = -(1 / (16 * δ)) • weilFormB.2 ∧
      omega20 δ (ne_of_gt hδ) = (-(4 * δ / 3)) • (kahlerB δ) ^ 3 - (320 * δ) • α ∧
      contractE2 α imG25E = (1 / (8 * δ)) • weilReA ∧
      contractE2 α reG25E = (1 / (8 * δ)) • weilImA ∧
      contractE2 α (kahlerE δ) = 0) ∧
    ((∑ q ∈ Finset.range 5, Nat.choose 6 q * Nat.choose 6 (q + 2)) = 495 ∧
      Nat.choose 7 2 - 3 * 3 = 12) := by
  have h1 := phase40A_spinSixSix_secant_orlov_synthesis 1 (by norm_num)
  obtain ⟨a, b, c, e, hsum⟩ := rat_sum_four_squares hδ
  have hδne : δ ≠ 0 := ne_of_gt hδ
  rcases transferred_secantCh3_contractions_recover_weilA δ hδne a b c e hsum with
    ⟨hc_re, hc_im, hc_kah⟩
  rcases sixfold_hodge_obstruction_dimensions with ⟨_, _, _, _, _, h495, _, _, _, h12, _⟩
  refine ⟨discThree_V12_irreducible_over_Q, weilSpaceA_finrank_eq_two, not_norm_two_in_qSqrtNeg3,
    h1.1, by simpa using h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2, ?_, h495, h12⟩
  refine ⟨a, b, c, e, hsum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact transfer_kahlerSplit_eq δ hδne a b c e hsum
  · exact transfer_secantCh3EO_eq δ hδne a b c e hsum
  · exact omega20_from_transferred_secantCh3 δ hδne a b c e hsum
  · exact hc_re
  · exact hc_im
  · exact hc_kah

end SemiregularityAuditAndPhase40Synthesis

end HodgeConjecture.Research
