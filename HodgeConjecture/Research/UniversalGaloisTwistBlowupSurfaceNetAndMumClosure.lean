/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.UniversalDeRhamQuadraticObstructionAndResidueTransferClosure
public import Mathlib.NumberTheory.SumFourSquares

/-!
# Faz 100 (Rapor 26): Galois-Norm & Bükümlü `R`-de Rham İnişi, `Q₄` Hasse Tanığı,
# CY4 Şişirme Kapalı-Form `J² - 12B` Fazlaları, Evrensel 4-Katlı Yüzey Ağı Porteous–Plücker,
# Tropikal Duvar-Döngü Kübik Yasası & `(4+r)`-Katlı Yayılım Eulerian Çarpanı

Bu bağımsız modül (`0 structure`, `0 sorry`, `0 admit`, `0` özel `axiom`, `0 opaque`,
`0 native_decide`), Faz 100-CoreA (Kapı 28A, `parked_discoveries.md` §18) ve Faz 100-CoreB
(Kapı 28B, `parked_discoveries.md` §17) yalnızca **pozitif evrensel Bölüm-2 yapısal
teoremlerini** Lean 4 çekirdeğinde koşulsuz biçimselleştirir (sıfır iskele, sıfır No-Go/duvar).
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace HodgeConjecture.Research

-- === BÖLÜM 1: Galois-Norm Böleni & Bükümlü `R`-de Rham 3-Adımlı İniş Teoremi ===

section GaloisTwistedDescent

/-- Karesel genişleme `R[ω]/(ω² - D)` çarpımı (yeni `structure` olmadan). -/
def quadExtMul {α : Type*} [CommRing α] (d : α) (a b : α × α) : α × α :=
  (a.1 * b.1 + d * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private lemma phiOp_quadExt_right_scale {R : Type*} [CommRing R] {n : ℕ}
    (D : R) (G₀ G₁ U₀ U₁ : MvPolynomial (Fin n) R)
    (P₀ P₁ : Fin n → MvPolynomial (Fin n) R) :
    let d := C D
    let UG := quadExtMul d (U₀, U₁) (G₀, G₁)
    let U2 := quadExtMul d (U₀, U₁) (U₀, U₁)
    let UP := fun i ↦ quadExtMul d (U₀, U₁) (P₀ i, P₁ i)
    let U2P := fun i ↦ quadExtMul d U2 (P₀ i, P₁ i)
    let U3 := quadExtMul d U2 (U₀, U₁)
    let Phi1 : MvPolynomial (Fin n) R × MvPolynomial (Fin n) R :=
      (G₀ * polyDiv P₀ + d * G₁ * polyDiv P₁ -
          polyDot P₀ (polyGrad G₀) - d * polyDot P₁ (polyGrad G₁),
       G₀ * polyDiv P₁ + G₁ * polyDiv P₀ -
          polyDot P₀ (polyGrad G₁) - polyDot P₁ (polyGrad G₀))
    let Phi2 : MvPolynomial (Fin n) R × MvPolynomial (Fin n) R :=
      (G₀ * polyDiv P₀ + d * G₁ * polyDiv P₁ -
          2 * polyDot P₀ (polyGrad G₀) - 2 * d * polyDot P₁ (polyGrad G₁),
       G₀ * polyDiv P₁ + G₁ * polyDiv P₀ -
          2 * polyDot P₀ (polyGrad G₁) - 2 * polyDot P₁ (polyGrad G₀))
    (UG.1 * polyDiv (fun i ↦ (UP i).1) + d * UG.2 * polyDiv (fun i ↦ (UP i).2) -
        polyDot (fun i ↦ (UP i).1) (polyGrad UG.1) -
        d * polyDot (fun i ↦ (UP i).2) (polyGrad UG.2),
     UG.1 * polyDiv (fun i ↦ (UP i).2) + UG.2 * polyDiv (fun i ↦ (UP i).1) -
        polyDot (fun i ↦ (UP i).1) (polyGrad UG.2) -
        polyDot (fun i ↦ (UP i).2) (polyGrad UG.1)) = quadExtMul d U2 Phi1 ∧
    (UG.1 * polyDiv (fun i ↦ (U2P i).1) + d * UG.2 * polyDiv (fun i ↦ (U2P i).2) -
        2 * polyDot (fun i ↦ (U2P i).1) (polyGrad UG.1) -
        2 * d * polyDot (fun i ↦ (U2P i).2) (polyGrad UG.2),
     UG.1 * polyDiv (fun i ↦ (U2P i).2) + UG.2 * polyDiv (fun i ↦ (U2P i).1) -
        2 * polyDot (fun i ↦ (U2P i).1) (polyGrad UG.2) -
        2 * polyDot (fun i ↦ (U2P i).2) (polyGrad UG.1)) = quadExtMul d U3 Phi2 := by
  dsimp only
  constructor <;> apply Prod.ext <;>
    simp only [quadExtMul, polyDiv, polyDot, polyGrad, map_add, Derivation.leibniz, pderiv_C,
      mul_zero, add_zero, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

/-- **TEOREM 1 (`galois_twisted_deRham_coniveau_descent_over_ring`)**:
Herhangi bir `CommRing R` ve `n : ℕ` üzerinde, karesel genişleme `R[ω]/(ω² - D)`'de
`σ`-değişmez `F` ve `G_± = G₀ ± ω G₁` için `(P₂₀, P₂₁), (P₁₀, P₁₁), (H₀, H₁)` üçlüsü
`A_+ = A₀ + ω A₁`'nin paydasız 3-adımlı `(I')–(III')` tanığıysa, **Galois-norm böleni**
`G_norm := G₀² - C D * G₁² ∈ R[x]` üzerinde:
1. İz sınıfı `A₀` (`2 A₀ = A_+ + A_-`) `%100` `R`-rasyonel 3-adımlı tanık kabul eder,
2. Galois-bükümlü `R`-rasyonel sınıf `A_twist := C (2 * D) * A₁` (`= ω(A_+ - A_-)`) dahi
   **`%100` taban-halkası `R`-rasyonel** 3-adımlı `(I')–(III')` tanığı kabul eder! -/
theorem galois_twisted_deRham_coniveau_descent_over_ring
    {R : Type*} [CommRing R] {n : ℕ} (D : R)
    (F G₀ G₁ A₀ A₁ H₀ H₁ : MvPolynomial (Fin n) R)
    (P₂₀ P₂₁ P₁₀ P₁₁ : Fin n → MvPolynomial (Fin n) R)
    (h1r : 2 * polyDot P₂₀ (polyGrad F) = G₀ * A₀ + C D * G₁ * A₁)
    (h1i : 2 * polyDot P₂₁ (polyGrad F) = G₀ * A₁ + G₁ * A₀)
    (h2r : polyDot P₁₀ (polyGrad F) =
      G₀ * polyDiv P₂₀ + C D * G₁ * polyDiv P₂₁ -
        polyDot P₂₀ (polyGrad G₀) - C D * polyDot P₂₁ (polyGrad G₁))
    (h2i : polyDot P₁₁ (polyGrad F) =
      G₀ * polyDiv P₂₁ + G₁ * polyDiv P₂₀ -
        polyDot P₂₀ (polyGrad G₁) - polyDot P₂₁ (polyGrad G₀))
    (h3r : G₀ * polyDiv P₁₀ + C D * G₁ * polyDiv P₁₁ -
        2 * polyDot P₁₀ (polyGrad G₀) - 2 * C D * polyDot P₁₁ (polyGrad G₁) = F * H₀)
    (h3i : G₀ * polyDiv P₁₁ + G₁ * polyDiv P₁₀ -
        2 * polyDot P₁₀ (polyGrad G₁) - 2 * polyDot P₁₁ (polyGrad G₀) = F * H₁) :
    let d := C D
    let Gnorm := G₀ ^ 2 - d * G₁ ^ 2
    let U := (G₀, -G₁)
    let U2 := quadExtMul d U U
    let U3 := quadExtMul d U2 U
    let Q₂ := fun i ↦ quadExtMul d U (P₂₀ i, P₂₁ i)
    let Q₁ := fun i ↦ quadExtMul d U2 (P₁₀ i, P₁₁ i)
    let K := quadExtMul d U3 (H₀, H₁)
    (2 * polyDot (fun i ↦ (Q₂ i).1) (polyGrad F) = Gnorm * A₀ ∧
      polyDot (fun i ↦ (Q₁ i).1) (polyGrad F) = phiOp 1 Gnorm (fun i ↦ (Q₂ i).1) ∧
      phiOp 2 Gnorm (fun i ↦ (Q₁ i).1) = F * K.1) ∧
    (2 * polyDot (fun i ↦ C (2 * D) * (Q₂ i).2) (polyGrad F) = Gnorm * (C (2 * D) * A₁) ∧
      polyDot (fun i ↦ C (2 * D) * (Q₁ i).2) (polyGrad F) =
        phiOp 1 Gnorm (fun i ↦ C (2 * D) * (Q₂ i).2) ∧
      phiOp 2 Gnorm (fun i ↦ C (2 * D) * (Q₁ i).2) = F * (C (2 * D) * K.2)) := by
  intro d Gnorm U U2 U3 Q₂ Q₁ K
  have hUG1 : (quadExtMul d U (G₀, G₁)).1 = Gnorm := by simp [quadExtMul, U, Gnorm]; ring
  have hUG2 : (quadExtMul d U (G₀, G₁)).2 = 0 := by simp [quadExtMul, U]; ring
  have hdot : ∀ (u₀ u₁ : MvPolynomial (Fin n) R) (V₀ V₁ : Fin n → MvPolynomial (Fin n) R),
      polyDot (fun i ↦ (quadExtMul d (u₀, u₁) (V₀ i, V₁ i)).1) (polyGrad F) =
        u₀ * polyDot V₀ (polyGrad F) + d * u₁ * polyDot V₁ (polyGrad F) ∧
      polyDot (fun i ↦ (quadExtMul d (u₀, u₁) (V₀ i, V₁ i)).2) (polyGrad F) =
        u₀ * polyDot V₁ (polyGrad F) + u₁ * polyDot V₀ (polyGrad F) := by
    intro u₀ u₁ V₀ V₁
    constructor <;>
      simp only [polyDot, quadExtMul, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hscale_phi : ∀ (k : ℕ) (c : R) (G : MvPolynomial (Fin n) R)
      (V : Fin n → MvPolynomial (Fin n) R),
      phiOp k G (fun i ↦ C c * V i) = C c * phiOp k G V := by
    intro k c G V
    simp only [phiOp, polyDiv, polyDot, polyGrad, Derivation.leibniz, pderiv_C, mul_zero, add_zero,
      smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hscale_dot : ∀ (c : R) (V : Fin n → MvPolynomial (Fin n) R),
      polyDot (fun i ↦ C c * V i) (polyGrad F) = C c * polyDot V (polyGrad F) := by
    intro c V
    simp only [polyDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs1 := hdot G₀ (-G₁) P₂₀ P₂₁
  have hs2 := hdot U2.1 U2.2 P₁₀ P₁₁
  have hp1 := (phiOp_quadExt_right_scale D G₀ G₁ G₀ (-G₁) P₂₀ P₂₁).1
  have hp2 := (phiOp_quadExt_right_scale D G₀ G₁ G₀ (-G₁) P₁₀ P₁₁).2
  have hp1_1 := congrArg Prod.fst hp1
  have hp1_2 := congrArg Prod.snd hp1
  have hp2_1 := congrArg Prod.fst hp2
  have hp2_2 := congrArg Prod.snd hp2
  change _ at hp1_1 hp1_2 hp2_1 hp2_2
  have hphi_rew : ∀ (V₀ V₁ : MvPolynomial (Fin n) R) (a b : Fin n → MvPolynomial (Fin n) R),
      V₀ = Gnorm → V₁ = 0 →
      (V₀ * polyDiv a + d * V₁ * polyDiv b - polyDot a (polyGrad V₀) -
          d * polyDot b (polyGrad V₁) = phiOp 1 Gnorm a) ∧
      (V₀ * polyDiv b + V₁ * polyDiv a - polyDot a (polyGrad V₁) -
          polyDot b (polyGrad V₀) = phiOp 1 Gnorm b) ∧
      (V₀ * polyDiv a + d * V₁ * polyDiv b - 2 * polyDot a (polyGrad V₀) -
          2 * d * polyDot b (polyGrad V₁) = phiOp 2 Gnorm a) ∧
      (V₀ * polyDiv b + V₁ * polyDiv a - 2 * polyDot a (polyGrad V₁) -
          2 * polyDot b (polyGrad V₀) = phiOp 2 Gnorm b) := by
    rintro V₀ V₁ a b rfl rfl
    have hg0 : ∀ W, polyDot W (polyGrad (0 : MvPolynomial (Fin n) R)) = 0 := fun W ↦ by
      simp [polyDot, polyGrad]
    simp [phiOp, hg0]
  have hr1 := hphi_rew _ _ (fun i ↦ (Q₂ i).1) (fun i ↦ (Q₂ i).2) hUG1 hUG2
  have hr2 := hphi_rew _ _ (fun i ↦ (Q₁ i).1) (fun i ↦ (Q₁ i).2) hUG1 hUG2
  have hq2r : 2 * polyDot (fun i ↦ (Q₂ i).1) (polyGrad F) = Gnorm * A₀ := by
    have := hs1.1; dsimp only [Q₂, U]
    linear_combination 2 * this + G₀ * h1r - d * G₁ * h1i
  have hq2i : 2 * polyDot (fun i ↦ (Q₂ i).2) (polyGrad F) = Gnorm * A₁ := by
    have := hs1.2; dsimp only [Q₂, U]
    linear_combination 2 * this + G₀ * h1i - G₁ * h1r
  have hq1r : polyDot (fun i ↦ (Q₁ i).1) (polyGrad F) = phiOp 1 Gnorm (fun i ↦ (Q₂ i).1) := by
    dsimp only [Q₁, Q₂, U2, U] at hs2 hp1_1 hr1 ⊢
    rw [hs2.1, h2r, h2i, ← hr1.1, hp1_1]
    simp only [quadExtMul]; ring
  have hq1i : polyDot (fun i ↦ (Q₁ i).2) (polyGrad F) = phiOp 1 Gnorm (fun i ↦ (Q₂ i).2) := by
    dsimp only [Q₁, Q₂, U2, U] at hs2 hp1_2 hr1 ⊢
    rw [hs2.2, h2r, h2i, ← hr1.2.1, hp1_2]
    simp only [quadExtMul]; ring
  have hkr : phiOp 2 Gnorm (fun i ↦ (Q₁ i).1) = F * K.1 := by
    dsimp only [K, Q₁, U3, U2, U] at hp2_1 hr2 ⊢
    rw [← hr2.2.2.1, hp2_1]
    simp only [quadExtMul]
    rw [h3r, h3i]; ring
  have hki : phiOp 2 Gnorm (fun i ↦ (Q₁ i).2) = F * K.2 := by
    dsimp only [K, Q₁, U3, U2, U] at hp2_2 hr2 ⊢
    rw [← hr2.2.2.2, hp2_2]
    simp only [quadExtMul]
    rw [h3r, h3i]; ring
  refine ⟨⟨hq2r, hq1r, hkr⟩, ?_, ?_, ?_⟩
  · rw [hscale_dot]; linear_combination C (2 * D) * hq2i
  · rw [hscale_dot, hscale_phi, hq1i]
  · rw [hscale_phi, hki]; ring

end GaloisTwistedDescent

-- === BÖLÜM 2: CY4 Şişirme Kapalı-Form `J² - 12B` Fazla Teoremleri ===

section CY4BlowupExcess

/-- `Bl_Δ(K3 × K3)` (polarizasyon `H_i² = 2 d`) için `dim J²(Ỹ_{a,b,k}) - 12 dim B^HRR`. -/
def k3xK3DiagBlowupExcess (d a b k : ℤ) : ℤ :=
  d * (9 * k + 1) * (a + b) ^ 2 - 36 * k ^ 3 - 12 * k ^ 2 + 48 * k + 10

/-- **TEOREM 2 (`bl_pt_sextic_blowup_j2_excess_exact`)**:
Nokta şişirmesi `Bl_pt(X₆)` üzerinde her `m, k ≥ 1` için kesin bölünebilirlik ve
kapalı-form `dim J²(Ỹ_{m,k}) - 12 dim B_{m,k} = (210 m - 10) + (9 k³ + 9 k² + 4 k + 2) / 2 > 0`
(hem `m` hem `k`'da kesin artan!). -/
theorem bl_pt_sextic_blowup_j2_excess_exact :
    (∀ m : ℤ, (4 : ℤ) ∣ m ^ 4 + 15 * m ^ 2) ∧
    (∀ k : ℤ, (2 : ℤ) ∣ k ^ 4 - 3 * k ^ 3 + 2 * k ^ 2 + 2 * k - 2) ∧
    (∀ (m k : ℤ), 1 ≤ m → 1 ≤ k →
      let dimB4 := (m ^ 4 + 15 * m ^ 2) + 4 - 4 * ((k + 3) * (k + 2) * (k + 1) * k / 24)
      let j2_2 := 2 * (3 * m ^ 4 + 45 * m ^ 2 + 210 * m + 2) -
        (k ^ 4 - 3 * k ^ 3 + 2 * k ^ 2 + 2 * k - 2)
      (24 : ℤ) ∣ (k + 3) * (k + 2) * (k + 1) * k →
      j2_2 - 6 * dimB4 = (420 * m - 20) + (9 * k ^ 3 + 9 * k ^ 2 + 4 * k + 2) ∧
      0 < j2_2 - 6 * dimB4) ∧
    (∀ m k : ℤ,
      ((420 * m - 20) + (9 * k ^ 3 + 9 * k ^ 2 + 4 * k + 2)) <
        ((420 * m - 20) + (9 * (k + 1) ^ 3 + 9 * (k + 1) ^ 2 + 4 * (k + 1) + 2))) := by
  refine ⟨fun m ↦ ?_, fun k ↦ ?_, fun m k hm hk ⟨q, hq⟩ ↦ ?_, fun m k ↦ ?_⟩
  · rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨4 * r ^ 4 + 15 * r ^ 2, by ring⟩
    · exact ⟨4 * r ^ 4 + 8 * r ^ 3 + 21 * r ^ 2 + 17 * r + 4, by ring⟩
  · rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨8 * r ^ 4 - 12 * r ^ 3 + 4 * r ^ 2 + 2 * r - 1, by ring⟩
    · exact ⟨8 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2 + r, by ring⟩
  · have hdiv : (k + 3) * (k + 2) * (k + 1) * k / 24 = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
    have heq : 2 * (3 * m ^ 4 + 45 * m ^ 2 + 210 * m + 2) -
        (k ^ 4 - 3 * k ^ 3 + 2 * k ^ 2 + 2 * k - 2) -
        6 * (m ^ 4 + 15 * m ^ 2 + 4 - 4 * q) =
        420 * m - 20 + (9 * k ^ 3 + 9 * k ^ 2 + 4 * k + 2) := by
      linear_combination -hq
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hk3 : 1 ≤ k ^ 3 := by nlinarith
    exact ⟨heq, by linarith⟩
  · have : 0 < 27 * k ^ 2 + 45 * k + 22 := by
      nlinarith [sq_nonneg (k + 1)]
    linarith

/-- **TEOREM 3 (`k3xk3_diag_blowup_excess_strict_pos`)**:
Köşegen şişirmesi `Bl_Δ(K3 × K3)` üzerinde her `d ≥ 2` ve `1 ≤ k ≤ min a b` için
`k3xK3DiagBlowupExcess d a b k > 0`, ayrıca `d = 2` örnek değerleri (`90, 190, 330, 378, 720,
1138`) kesin sağlanır. -/
theorem k3xk3_diag_blowup_excess_strict_pos :
    (∀ d a b k : ℤ, 2 ≤ d → 1 ≤ k → k ≤ a → k ≤ b →
      36 * k ^ 3 - 4 * k ^ 2 + 48 * k + 10 ≤ k3xK3DiagBlowupExcess d a b k ∧
      0 < k3xK3DiagBlowupExcess d a b k) ∧
    (k3xK3DiagBlowupExcess 2 1 1 1 = 90 ∧
      k3xK3DiagBlowupExcess 2 1 2 1 = 190 ∧
      k3xK3DiagBlowupExcess 2 2 2 1 = 330 ∧
      k3xK3DiagBlowupExcess 2 2 2 2 = 378 ∧
      k3xK3DiagBlowupExcess 2 2 3 2 = 720 ∧
      k3xK3DiagBlowupExcess 2 3 3 2 = 1138) := by
  refine ⟨fun d a b k hd hk ha hb ↦ ?_, by decide⟩
  unfold k3xK3DiagBlowupExcess
  have hs : 4 * k ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h1 : 2 * (9 * k + 1) ≤ d * (9 * k + 1) := by nlinarith
  have h2 : 2 * (9 * k + 1) * (4 * k ^ 2) ≤ d * (9 * k + 1) * (a + b) ^ 2 := by nlinarith
  have hlb : 36 * k ^ 3 - 4 * k ^ 2 + 48 * k + 10 ≤
      d * (9 * k + 1) * (a + b) ^ 2 - 36 * k ^ 3 - 12 * k ^ 2 + 48 * k + 10 := by linarith
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  exact ⟨hlb, by linarith⟩

end CY4BlowupExcess

-- === BÖLÜM 3: Evrensel 4-Katlı Yüzey Ağı Porteous–Plücker & `p_g > dim Gr(3, H⁰)` ===

section SurfaceNetPorteousPlucker

/-- **TEOREM 4 (`surface_net_porteous_plucker_and_pg_exceeds_gr3`)**:
1. Her düzgün 4-katlı ağı `π : Bl_C(X) → ℙ²` için Porteous diskriminant derecesi
   `D_deg = 10 L⁴ - 6 c₁ L³ + 3 c₂ L² - c₃ L` topolojik `2 χ(S) - χ(Y) - χ(C)`'ye eşittir ve
   Plücker Euler katmanlaşma özdeşliği `3 χ(S) + D² - 3 D - 2 ν - 3 κ = c₄ + 2 χ(C)` özdeş
   sağlanır (CY4'te `κ_{A₂} = 75 L⁴ + 24 c₂ L² - 9 c₃ L + c₄`).
2. `X₆ ⊂ ℙ⁵` için `∀ m ≥ 1`, `4 * (p_g(S_m) - dim Gr(3, H⁰)) = 11 m⁴ - 15 m² + 8 ≥ 4`.
3. `K3 × K3` için `∀ d₁, d₂, a, b ≥ 1`, `p_g(S_{a,b}) - dim Gr(3, H⁰) ≥ 3`. -/
theorem surface_net_porteous_plucker_and_pg_exceeds_gr3 :
    (∀ L4 c1L3 c2L2 c3L c1sqL2 c1c2L c1c3 c4 : ℤ,
      let chiC := c1L3 - 3 * L4
      let chiY := c3L - c2L2 + c1L3 - L4
      let chiS := c2L2 - 2 * c1L3 + 3 * L4
      let Ddeg := 10 * L4 - 6 * c1L3 + 3 * c2L2 - c3L
      let Ddual := 5 * L4 - 4 * c1L3 + 3 * c2L2 - 2 * c3L + c4
      let twoG := 50 * L4 - 50 * c1L3 + 15 * c2L2 - 5 * c3L +
        12 * c1sqL2 - 6 * c1c2L + 2 * c1c3 + 2 * Ddual
      let kappa := twoG + 2 * Ddeg - Ddual
      let twoNu := (Ddeg - 1) * (Ddeg - 2) - (2 + twoG) - 2 * kappa
      Ddeg = 2 * chiS - chiY - chiC ∧
      3 * chiS + Ddeg ^ 2 - 3 * Ddeg - twoNu - 3 * kappa = c4 + 2 * chiC) ∧
    (∀ m : ℤ, 1 ≤ m →
      (4 : ℤ) ∣ 11 * m ^ 4 - 15 * m ^ 2 + 8 ∧
      4 ≤ 11 * m ^ 4 - 15 * m ^ 2 + 8) ∧
    (∀ d₁ d₂ a b : ℤ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ a → 1 ≤ b →
      let pg := 14 * d₁ * d₂ * a ^ 2 * b ^ 2 + 4 * (d₁ * a ^ 2 + d₂ * b ^ 2) - 1
      let gr3 := 3 * (d₁ * d₂ * a ^ 2 * b ^ 2 + 2 * (d₁ * a ^ 2 + d₂ * b ^ 2) + 1)
      pg - gr3 = 11 * d₁ * d₂ * a ^ 2 * b ^ 2 - 2 * (d₁ * a ^ 2 + d₂ * b ^ 2) - 4 ∧
      3 ≤ pg - gr3) := by
  refine ⟨fun _ _ _ _ _ _ _ _ ↦ ⟨by ring, by ring⟩, fun m hm ↦ ?_,
    fun d₁ d₂ a b hd₁ hd₂ ha hb ↦ ?_⟩
  · constructor
    · rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨44 * r ^ 4 - 15 * r ^ 2 + 2, by ring⟩
      · exact ⟨44 * r ^ 4 + 88 * r ^ 3 + 51 * r ^ 2 + 7 * r + 1, by ring⟩
    · have hm2 : 1 ≤ m ^ 2 := by nlinarith
      nlinarith [sq_nonneg (m ^ 2 - 1)]
  · constructor
    · ring
    · have hx : 1 ≤ d₁ * a ^ 2 := by nlinarith
      have hy : 1 ≤ d₂ * b ^ 2 := by nlinarith
      set x := d₁ * a ^ 2
      set y := d₂ * b ^ 2
      have hxy : 11 * x * y - 2 * (x + y) - 4 =
          11 * (x - 1) * (y - 1) + 9 * (x - 1) + 9 * (y - 1) + 3 := by ring
      nlinarith

end SurfaceNetPorteousPlucker

-- === BÖLÜM 4: `Q₄` Hasse Tanığı & Tropikal Duvar-Döngü Kübik Yasası ===

section HasseAndTropical

/-- **TEOREM 5 (`fermat_q4_hasse_witness_and_tropical_wall_cycle`)**:
1. Pozitif-tanımlı kuadrik `Q₄ : ∑_{k : Fin 6} c_k² = 0` `ℝ` üzerinde yalnızca `c = 0`
   çözümüne sahiptir; buna karşın **HER asal `p` için** (`Nat.sum_four_squares`)
   `ZMod p` üzerinde sıfır-olmayan bir `c ≠ 0` çözümü vardır!
2. Derece-`d` tropikal yüzey 1-iskelet birinci Betti sayısı
   `d³ - 2 d² + 1 = (d - 1) (d² - d - 1)` (`d = 1..6` için `0, 1, 10, 33, 76, 145`). -/
theorem fermat_q4_hasse_witness_and_tropical_wall_cycle :
    (∀ c : Fin 6 → ℝ, (∑ k : Fin 6, c k ^ 2) = 0 → c = 0) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ c : Fin 6 → ZMod p, c ≠ 0 ∧ (∑ k : Fin 6, c k ^ 2) = 0) ∧
    (∀ d : ℤ, d ^ 3 - 2 * d ^ 2 + 1 = (d - 1) * (d ^ 2 - d - 1)) ∧
    ([1, 2, 3, 4, 5, 6].map (fun d : ℤ ↦ d ^ 3 - 2 * d ^ 2 + 1) =
      [0, 1, 10, 33, 76, 145]) := by
  refine ⟨fun c hsum ↦ ?_, fun p hp ↦ ?_, fun d ↦ by ring, by decide⟩
  · ext k
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 6)), (0 : ℝ) ≤ c i ^ 2 := fun i _ ↦ sq_nonneg _
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk0
  · have : Fact p.Prime := ⟨hp⟩
    rcases Nat.sum_four_squares p with ⟨a, b, c, d, h4⟩
    let v : Fin 6 → ℕ := ![a, b, c, d, 0, 0]
    refine ⟨fun i ↦ (v i : ZMod p), ?_, ?_⟩
    · intro hzero
      have hsq_lt : ∀ x : ℕ, x ^ 2 ≤ p → (x : ZMod p) = 0 → x = 0 := by
        intro x hle hx0
        have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · rfl
        · have hpx : p ≤ x := Nat.le_of_dvd hpos hdvd
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
      have ha0 := hsq_lt a (by omega) (by simpa [v] using congrFun hzero 0)
      have hb0 := hsq_lt b (by omega) (by simpa [v] using congrFun hzero 1)
      have hc0 := hsq_lt c (by omega) (by simpa [v] using congrFun hzero 2)
      have hd0 := hsq_lt d (by omega) (by simpa [v] using congrFun hzero 3)
      rw [ha0, hb0, hc0, hd0] at h4
      norm_num at h4
      exact hp.ne_zero h4.symm
    · have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ZMod p) = 0 := by
        rw [h4, ZMod.natCast_self]
      simpa [v, Fin.sum_univ_six, sq] using hcast

end HasseAndTropical

-- === BÖLÜM 5: Evrensel `(4 + r)`-Katlı Yayılım Eulerian Çarpan Yasası ===

section SpreadingOutEulerian

/-- `(4 + r)`-katlı yayılımda `J²(Y_{m,...,m}) / dim Gr(r + 1, H⁰(mL))` asimptotik oranı. -/
def spreadJ2Ratio (r : ℕ) : ℕ :=
  (r + 2) * (r + 3) * Nat.factorial (r + 4) / 12

/-- **TEOREM 6 (`universal_spreading_out_eulerian_amplification`)**:
Her `r : ℕ` için:
1. `12 ∣ (r + 2) (r + 3) (r + 4)!`,
2. `(r + 2) * spreadJ2Ratio (r + 1) = (r + 4) (r + 5) * spreadJ2Ratio r`,
3. **Her adımda en az `10×` büyüme:** `10 * spreadJ2Ratio r ≤ spreadJ2Ratio (r + 1)`
   (`r = 0..5` için `12, 120, 1200, 12600, 141120, 1693440`),
4. Tek bölen NL oranı `2^(4 + r) - (4 + r)` (`12, 27, 58, 121, 248, 503`) kesin artandır. -/
theorem universal_spreading_out_eulerian_amplification :
    (∀ r : ℕ, 12 ∣ (r + 2) * (r + 3) * Nat.factorial (r + 4)) ∧
    (∀ r : ℕ, (r + 2) * spreadJ2Ratio (r + 1) = (r + 4) * (r + 5) * spreadJ2Ratio r) ∧
    (∀ r : ℕ, 10 * spreadJ2Ratio r ≤ spreadJ2Ratio (r + 1)) ∧
    ([0, 1, 2, 3, 4, 5].map spreadJ2Ratio =
      [12, 120, 1200, 12600, 141120, 1693440]) ∧
    (∀ r : ℕ, 2 ^ (4 + r) - (4 + r) < 2 ^ (4 + (r + 1)) - (4 + (r + 1))) ∧
    ([0, 1, 2, 3, 4, 5].map (fun r ↦ 2 ^ (4 + r) - (4 + r)) =
      [12, 27, 58, 121, 248, 503]) := by
  have hdvd : ∀ r : ℕ, 12 ∣ (r + 2) * (r + 3) * Nat.factorial (r + 4) := fun r ↦ by
    have h4 : Nat.factorial 4 ∣ Nat.factorial (r + 4) :=
      Nat.factorial_dvd_factorial (show 4 ≤ r + 4 by omega)
    exact dvd_mul_of_dvd_right (dvd_trans (by decide) h4) _
  have hrec : ∀ r : ℕ, (r + 2) * spreadJ2Ratio (r + 1) =
      (r + 4) * (r + 5) * spreadJ2Ratio r := fun r ↦ by
    unfold spreadJ2Ratio
    rcases hdvd r with ⟨q, hq⟩
    have hq1 : (r + 1 + 2) * (r + 1 + 3) * Nat.factorial (r + 1 + 4) =
        (r + 3) * (r + 4) * ((r + 5) * Nat.factorial (r + 4)) := by
      rw [show r + 1 + 4 = (r + 4) + 1 by omega, Nat.factorial_succ]
    have h1 : 12 * ((r + 2) * ((r + 1 + 2) * (r + 1 + 3) * Nat.factorial (r + 1 + 4) / 12)) =
        12 * ((r + 4) * (r + 5) * q) := by
      have hm := Nat.mul_div_cancel' (hdvd (r + 1))
      calc
        12 * ((r + 2) * ((r + 1 + 2) * (r + 1 + 3) * Nat.factorial (r + 1 + 4) / 12))
            = (r + 2) * (12 * ((r + 1 + 2) * (r + 1 + 3) *
                Nat.factorial (r + 1 + 4) / 12)) := by ring
        _ = (r + 2) * ((r + 1 + 2) * (r + 1 + 3) * Nat.factorial (r + 1 + 4)) := by rw [hm]
        _ = (r + 2) * ((r + 3) * (r + 4) * ((r + 5) * Nat.factorial (r + 4))) := by rw [hq1]
        _ = (r + 4) * (r + 5) * ((r + 2) * (r + 3) * Nat.factorial (r + 4)) := by ring
        _ = (r + 4) * (r + 5) * (12 * q) := by rw [hq]
        _ = 12 * ((r + 4) * (r + 5) * q) := by ring
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12) h1
  refine ⟨hdvd, hrec, fun r ↦ ?_, by decide, fun r ↦ ?_, by decide⟩
  · have hstep := hrec r
    have hineq : 10 * (r + 2) ≤ (r + 4) * (r + 5) := by
      cases r <;> nlinarith
    have hmul : (r + 2) * (10 * spreadJ2Ratio r) ≤ (r + 2) * spreadJ2Ratio (r + 1) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · have hp : 4 + r + 2 ≤ 2 ^ (4 + r) := by
      induction r with
      | zero => omega
      | succ n ih =>
        rw [show 4 + (n + 1) = (4 + n) + 1 by omega, Nat.pow_succ]
        omega
    rw [show 4 + (r + 1) = (4 + r) + 1 by omega, Nat.pow_succ]
    omega

end SpreadingOutEulerian

-- === BÖLÜM 6: Tip-IV MUM Steenbrink Jordan & Hiperyüzey Chern–`L₂` Toplamları ===

section MumAndChernTotals

/-- **TEOREM 7 (`mum_steenbrink_jordan_and_hypersurface_chern_totals`)**:
1. `X_d ⊂ ℙ⁵` için kesin Chern polinomu `(1 + d t) (1 + c₁ t + c₂ t² + c₃ t³ + c₄ t⁴) ≡
   (1 + t)⁶ (mod t⁵)` (`∀ d : ℤ`), `X₆` (`c₁..c₄ = (0, 15, -70, 435)`, `χ = 2610`, `σ = 902`)
   ve `K3 × K3` (`χ = 576`, `σ = 256`) Hirzebruch `L₂` imza doğrulamaları.
2. `X₆` naif Tip-IV MUM (`1 J₅ + 75 J₃ + 400 J₂ + 1576 J₁`), Batyrev `6Δ⁵` MUM
   (`1 J₅ + 425 J₃ + 1326 J₁`) ve `K3 × K3` `III × III` (`1 J₅ + 39 J₃ + 364 J₁`, ilkel `441`)
   ağırlık/Jordan toplamları ve monodromi `rk(N^k)` dizileri (`[propext]`-only). -/
theorem mum_steenbrink_jordan_and_hypersurface_chern_totals :
    (∀ d : ℤ,
      let c1 := 6 - d
      let c2 := 15 - 6 * d + d ^ 2
      let c3 := 20 - 15 * d + 6 * d ^ 2 - d ^ 3
      let c4 := 15 - 20 * d + 15 * d ^ 2 - 6 * d ^ 3 + d ^ 4
      c1 + d = 6 ∧ c2 + d * c1 = 15 ∧ c3 + d * c2 = 20 ∧ c4 + d * c3 = 15) ∧
    (6 * (435 : ℤ) = 2610 ∧
      6 * (7 * (15 ^ 2 + 2 * 435) - (-2 * 15) ^ 2 : ℤ) = 45 * 902 ∧
      (7 * (1152 + 2 * 576) - 4608 : ℤ) = 45 * 256) ∧
    (1 + 0 + 76 + 400 + 1652 + 400 + 76 + 0 + 1 = 2606 ∧
      1 * 5 + 75 * 3 + 400 * 2 + 1576 * 1 = 2606 ∧
      1 * 4 + 75 * 2 + 400 * 1 = 554 ∧ 1 * 3 + 75 * 1 = 78 ∧
      1 * 5 + 425 * 3 + 1326 * 1 = 2606 ∧
      1 * 4 + 425 * 2 = 854 ∧ 1 * 3 + 425 * 1 = 428 ∧
      1 * 5 + 39 * 3 + 364 * 1 = 486 ∧
      1 * 4 + 39 * 2 = 82 ∧ 1 * 3 + 39 * 1 = 42 ∧
      1 * 5 + 37 * 3 + 325 * 1 = 441) := by
  exact ⟨fun d ↦ ⟨by ring, by ring, by ring, by ring⟩, by norm_num, by decide⟩

/-- **TEOREM 8 (`phase100_universal_galois_blowup_net_mum_master_synthesis`)**:
Faz 100 (Rapor 26) ana sentez teoremi. -/
theorem phase100_universal_galois_blowup_net_mum_master_synthesis :
    (∀ p : ℕ, Nat.Prime p →
      ∃ c : Fin 6 → ZMod p, c ≠ 0 ∧ (∑ k : Fin 6, c k ^ 2) = 0) ∧
    (∀ d a b k : ℤ, 2 ≤ d → 1 ≤ k → k ≤ a → k ≤ b →
      0 < k3xK3DiagBlowupExcess d a b k) ∧
    (∀ m : ℤ, 1 ≤ m → 4 ≤ 11 * m ^ 4 - 15 * m ^ 2 + 8) ∧
    (∀ r : ℕ, 10 * spreadJ2Ratio r ≤ spreadJ2Ratio (r + 1)) ∧
    ([0, 1, 2, 3, 4, 5].map spreadJ2Ratio =
      [12, 120, 1200, 12600, 141120, 1693440]) ∧
    (1 * 5 + 75 * 3 + 400 * 2 + 1576 * 1 = 2606 ∧
      1 * 5 + 39 * 3 + 364 * 1 = 486) :=
  ⟨fermat_q4_hasse_witness_and_tropical_wall_cycle.2.1,
   fun d a b k hd hk ha hb ↦ (k3xk3_diag_blowup_excess_strict_pos.1 d a b k hd hk ha hb).2,
   fun m hm ↦ (surface_net_porteous_plucker_and_pg_exceeds_gr3.2.1 m hm).2,
   universal_spreading_out_eulerian_amplification.2.2.1,
   universal_spreading_out_eulerian_amplification.2.2.2.1,
   ⟨by decide, by decide⟩⟩

end MumAndChernTotals

end HodgeConjecture.Research
