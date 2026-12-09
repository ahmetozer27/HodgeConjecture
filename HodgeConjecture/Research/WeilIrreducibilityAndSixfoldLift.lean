/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.BrauerAzumayaWeilAttack

/-!
# Faz 38: Sıfır-`structure` Somut Teoremler — `δ = 3` K3 İmkânsızlığı ve 6-Katlı Diskriminant İptali

Bu bağımsız modül **tek bir yeni `structure` dahi tanımlamadan**, tamamen somut `ℚ`-vektör
uzayları ve açık doğrusal operatörler üzerinde üç gerçek matematiksel teorem kanıtlar (`0 sorry`,
`0 axiom`, `0 opaque`):

1. **Bölüm 1 — `ExtTwoK4 = ⋀²_K K⁴` Üzerinde Somut `su(h_δ)` Eylemi ve `δ = 1` K3 Bölünmesi**:
   - `h_δ = diag(1, 1, -1, -δ)` için 7 açık `su(h_δ)` üreteci (`suCartan01`, `suCartan02`,
     `suCartan03`, `suCartanHalf`, `suRoot01`, `suRoot12`, `suRoot03 δ`) tanımlanır ve hepsinin
     Hermityen formu ters-simetrik koruduğu (`su_generators_skewHermitian`) ile `⋆_{h_δ}`
     yıldızıyla değiştiği (`su_generators_comm_hodgeStar`) koşulsuz kanıtlanır.
   - `discOne_k3Subspace_suInvariant_and_h20_eq_one`: `δ = 1` iken `W₆⁺ = ker(⋆_{h₁} - id)`
     özgün, sıfırdan farklı bir `su(h₁)`-değişmez alt uzaydır (`dim_ℚ = 6`, Hodge `(2,0)+(0,2)`
     parçası `dim_ℚ = 2`, yani tam K3 tipi `h^{2,0} = 1`).

2. **Bölüm 2 — `δ = 3`'te Koşulsuz `ℚ`-İndirgenemezlik ve K3 / Hiperkähler İmkânsızlık Teoremi**:
   - `discThree_V12_irreducible_over_Q`: `δ = 3` (`K = ℚ(i)`) için `ExtTwoK4` içindeki **her**
     `su(h₃)`-değişmez `ℚ`-alt uzayı `U` zorunlu olarak `U = ⊥ ∨ U = ⊤` sağlar! Kanıt, Cartan
     projektörleri `I + H_j²` ve `S_{05}` üzerindeki `(-1, 3)_ℚ` bölümlü cebir normu
     `a₀² + a₁² - 3a₂² - 3a₃² ≠ 0` (`quat_neg1_three_isDivision`) ile tamamen açık ve somuttur.
   - `hodgeOpV12_range_finrank_eq_four`: `V₁₂` üzerindeki Hodge `(2,0)+(0,2)` görüntüsünün
     `dim_ℚ = 4` (`h^{2,0} = 2`) olduğu kanıtlanır.
   - `discThree_no_nonzero_k3_hodge_morphism` & `discThree_no_nonzero_morphism_from_V12_to_k3`:
     Hangi Betti sayısına sahip olursa olsun (`b₂ = 22` K3 yüzeyi, `b₂ = 23` hiperkähler, kübik
     4-katlı, Abelian yüzey) `dim_ℚ(range J_H) ≤ 2` (`h^{2,0} ≤ 1`) sağlayan **her** Hodge
     uzayı `H` için, `H → V₁₂` ve `V₁₂ → H` yönündeki **her** `su(h₃)`-eşdeğişir Hodge morfizması
     **özdeş sıfırdır (`φ = 0`, `ψ = 0`)**!

3. **Bölüm 3 — 6-Katlı Diskriminant İptali (`B_t = A_t × E²`, Keyfi `δ ≠ 0`) ve CY3 `(1,9,9,1)`**:
   - `A_t⁴` (`diag(1, 1, -1, -δ)`) ile CM Abelian yüzeyi `E²` (`diag(1, -δ)`) çarpıldığında
     `h₆(δ) = diag(1, 1, 1, -1, -δ, -δ)` formunun determinantı `-δ²` olur.
   - `sixfoldInvolution_sq_eq_id`: **Keyfi `δ ≠ 0`** için (özellikle `δ = 3` ve `δ = 2`!),
     `ℚ(√δ)` genişlemesine gitmeden `τ₆ = δ⁻¹ ⋆_{h₆(δ)}` doğrudan `ℚ` üzerinde `τ₆² = id` sağlar!
   - `sixfold_CY3Subspace_finrank_and_hodge_split`: Sabit uzay `W₂₀⁺ = {ξ | τ₆ ξ = ξ}` tam
     `dim_ℚ = 20` olup `(3,0)+(0,3)` parçası `dim_ℚ = 2` (`h^{3,0} = 1`) ve `(2,1)+(1,2)` parçası
     `dim_ℚ = 18` (`h^{2,1} = 9`) — yani tam **Calabi–Yau 3-katlı `(1, 9, 9, 1)`** tipindedir.

4. **Bölüm 4 — Tam Somut Sentez (`weil_fourfold_vs_sixfold_concrete_dichotomy`)**.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open scoped BigOperators

-- === BÖLÜM 1: ExtTwoK4 Üzerinde Somut su(h_δ) Üreteçleri ve δ = 1 K3 Bölünmesi ===

section ConcreteSuActionAndDiscOne

/-- `i`-çarpımı `(a, b) ↦ (-b, a)` `K = ℚ(i)` üzerinde. -/
def qiMulI (z : ℚ × ℚ) : ℚ × ℚ := (-z.2, z.1)

/-- `su(h_δ)` Cartan üreteci `H₁ = diag(i, -i, 0, 0)`'nın `⋀²_K K⁴` üzerindeki türevi:
`(0,1)` ve `(2,3)` üzerinde `0`, `(0,2),(0,3)` üzerinde `+i`, `(1,2),(1,3)` üzerinde `-i`. -/
def suCartan01 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => (0, 0)
    | 1 => qiMulI (ξ 1)
    | 2 => qiMulI (ξ 2)
    | 3 => -qiMulI (ξ 3)
    | 4 => -qiMulI (ξ 4)
    | 5 => (0, 0)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)

/-- `su(h_δ)` Cartan üreteci `H₂ = diag(i, 0, -i, 0)`'nın `⋀²_K K⁴` üzerindeki türevi:
`(0,2)` ve `(1,3)` üzerinde `0`. -/
def suCartan02 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => qiMulI (ξ 0)
    | 1 => (0, 0)
    | 2 => qiMulI (ξ 2)
    | 3 => -qiMulI (ξ 3)
    | 4 => (0, 0)
    | 5 => -qiMulI (ξ 5)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)

/-- `su(h_δ)` Cartan üreteci `H₃ = diag(i, 0, 0, -i)`'nın `⋀²_K K⁴` üzerindeki türevi:
`(0,3)` ve `(1,2)` üzerinde `0`. -/
def suCartan03 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => qiMulI (ξ 0)
    | 1 => qiMulI (ξ 1)
    | 2 => (0, 0)
    | 3 => (0, 0)
    | 4 => -qiMulI (ξ 4)
    | 5 => -qiMulI (ξ 5)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)

/-- `su(h_δ)` Cartan üreteci `(1/2) H₀ = (1/2) diag(i, i, -i, -i)`'nın `⋀²_K K⁴` üzerindeki
türevi: `(0,1)` üzerinde `+i`, `(2,3)` üzerinde `-i`, geri kalan `(1,1)` bileşenlerinde `0`.
Aynı zamanda `V₁₂` üzerindeki kesin Hodge `(2,0) ⊕ (0,2)` operatörüdür! -/
def suCartanHalf : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => qiMulI (ξ 0)
    | 1 => (0, 0)
    | 2 => (0, 0)
    | 3 => (0, 0)
    | 4 => (0, 0)
    | 5 => -qiMulI (ξ 5)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> dsimp [qiMulI] <;> ring)

/-- `su(h_δ)` kök üreteci `X₀₁` (`e₀ ↦ -e₁, e₁ ↦ e₀`)'nın `⋀²_K K⁴` üzerindeki türevi. -/
def suRoot01 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => (0, 0)
    | 1 => ξ 3
    | 2 => ξ 4
    | 3 => -(ξ 1)
    | 4 => -(ξ 2)
    | 5 => (0, 0)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> simp)

/-- `su(h_δ)` kök üreteci `X₁₂` (`e₁ ↦ e₂, e₂ ↦ e₁`)'nin `⋀²_K K⁴` üzerindeki türevi. -/
def suRoot12 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => ξ 1
    | 1 => ξ 0
    | 2 => (0, 0)
    | 3 => (0, 0)
    | 4 => ξ 5
    | 5 => ξ 4
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> simp)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> simp)

/-- `su(h_δ)` kök üreteci `X₀₃(δ)` (`e₀ ↦ e₃, e₃ ↦ δ e₀`)'nın `⋀²_K K⁴` üzerindeki türevi. -/
def suRoot03 (δ : ℚ) : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 where
  toFun ξ
    | 0 => qsmul (-δ) (ξ 4)
    | 1 => qsmul (-δ) (ξ 5)
    | 2 => (0, 0)
    | 3 => (0, 0)
    | 4 => -(ξ 0)
    | 5 => -(ξ 1)
  map_add' x y := by
    funext i; fin_cases i <;> (ext <;> dsimp [qsmul] <;> ring)
  map_smul' q x := by
    funext i; fin_cases i <;> (ext <;> dsimp [qsmul] <;> ring)

/-- `V₁₂` üzerindeki somut Hodge operatörü (`(2,0) ⊕ (0,2)` üzerinde `±2i`, `(1,1)` üzerinde `0`):
`hodgeOpV12 = 2 • suCartanHalf`. -/
def hodgeOpV12 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 := (2 : ℚ) • suCartanHalf

/-- **HERMİTYEN TERS-SİMETRİ DOĞRULAMASI (`su_generators_skewHermitian`)**:
Yedi somut operatörün her biri `h_δ = diag(1, 1, -1, -δ)`'nın `⋀²_K K⁴` üzerindeki Hermityen
formunu ters-simetrik korur: `h(X η, ξ) + h(η, X ξ) = 0` — yani gerçekten `su(h_δ)` içindedirler! -/
theorem su_generators_skewHermitian (δ : ℚ) (η ξ : ExtTwoK4) :
    let h := extTwoHermitian 1 1 1 (-1) (-δ)
    (h (suCartan01 η) ξ + h η (suCartan01 ξ) = 0) ∧
    (h (suCartan02 η) ξ + h η (suCartan02 ξ) = 0) ∧
    (h (suCartan03 η) ξ + h η (suCartan03 ξ) = 0) ∧
    (h (suCartanHalf η) ξ + h η (suCartanHalf ξ) = 0) ∧
    (h (suRoot01 η) ξ + h η (suRoot01 ξ) = 0) ∧
    (h (suRoot12 η) ξ + h η (suRoot12 ξ) = 0) ∧
    (h (suRoot03 δ η) ξ + h η (suRoot03 δ ξ) = 0) := by
  intro h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> (simp [h, extTwoHermitian, suCartan01, suCartan02, suCartan03, suCartanHalf,
      suRoot01, suRoot12, suRoot03, qiMulI, qmul, qconj, qsmul]; ring))

/-- **HODGE YILDIZIYLA DEĞİŞME DOĞRULAMASI (`su_generators_comm_hodgeStar`)**:
Yedi somut `su(h_δ)` operatörünün tamamı `⋆_{h_δ} = weilHodgeStar 1 1 (-1) (-δ)` ile değişir! -/
theorem su_generators_comm_hodgeStar (δ : ℚ) (ξ : ExtTwoK4) :
    let st := weilHodgeStar 1 1 (-1) (-δ)
    (st (suCartan01 ξ) = suCartan01 (st ξ)) ∧
    (st (suCartan02 ξ) = suCartan02 (st ξ)) ∧
    (st (suCartan03 ξ) = suCartan03 (st ξ)) ∧
    (st (suCartanHalf ξ) = suCartanHalf (st ξ)) ∧
    (st (suRoot01 ξ) = suRoot01 (st ξ)) ∧
    (st (suRoot12 ξ) = suRoot12 (st ξ)) ∧
    (st (suRoot03 δ ξ) = suRoot03 δ (st ξ)) := by
  intro st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;>
      (ext <;> simp [st, weilHodgeStar, suCartan01, suCartan02, suCartan03, suCartanHalf,
        suRoot01, suRoot12, suRoot03, qiMulI, qconj, qsmul]))

/-- Bir `ℚ`-alt uzayı `U ≤ ExtTwoK4`'ün somut `su(h_δ)` üreteçleri altında değişmezliği. -/
def IsSuInvariant (δ : ℚ) (U : Submodule ℚ ExtTwoK4) : Prop :=
  (∀ x ∈ U, suCartan01 x ∈ U) ∧
  (∀ x ∈ U, suCartan02 x ∈ U) ∧
  (∀ x ∈ U, suCartan03 x ∈ U) ∧
  (∀ x ∈ U, suCartanHalf x ∈ U) ∧
  (∀ x ∈ U, suRoot01 x ∈ U) ∧
  (∀ x ∈ U, suRoot12 x ∈ U) ∧
  (∀ x ∈ U, suRoot03 δ x ∈ U)

/-- `δ = 1` için 6-boyutlu K3-tipi sabit alt uzay `W₆⁺ = {ξ | ⋆_{h₁}(ξ) = ξ}`. -/
def discOneK3Subspace : Submodule ℚ ExtTwoK4 where
  carrier := {ξ | weilHodgeStar 1 1 (-1) (-1) ξ = ξ}
  zero_mem' := by
    funext i; fin_cases i <;> (ext <;> dsimp [weilHodgeStar, qconj, qsmul] <;> ring)
  add_mem' {x y} hx hy := by
    funext i
    have hxi := congrFun hx i
    have hyi := congrFun hy i
    fin_cases i <;>
      (ext <;> dsimp only [weilHodgeStar, qconj, qsmul, Pi.add_apply, Prod.fst_add,
        Prod.snd_add] at hxi hyi ⊢ <;>
        have hxf := congrArg Prod.fst hxi <;> have hxs := congrArg Prod.snd hxi <;>
        have hyf := congrArg Prod.fst hyi <;> have hys := congrArg Prod.snd hyi <;>
        dsimp only at hxf hxs hyf hys <;> linarith)
  smul_mem' q {x} hx := by
    funext i
    have hxi := congrFun hx i
    fin_cases i <;>
      (have hxf := congrArg Prod.fst hxi; have hxs := congrArg Prod.snd hxi;
       dsimp [weilHodgeStar, qconj, qsmul] at hxf hxs;
       ext
       · dsimp [weilHodgeStar, qconj, qsmul]; linear_combination q * hxf
       · dsimp [weilHodgeStar, qconj, qsmul]; linear_combination q * hxs)

/-- **`δ = 1` K3 BÖLÜNMESİ (`discOne_k3Subspace_suInvariant_and_h20_eq_one`)**:
`δ = 1` iken `W₆⁺` özgün (`≠ ⊥`, `≠ ⊤`), `su(h₁)`-değişmez bir 6-boyutlu `ℚ`-alt uzayıdır
ve Hodge `(2,0)+(0,2)` görüntüsünün boyutu `2` (`h^{2,0} = 1`, K3-tipi!)'dir. -/
theorem discOne_k3Subspace_suInvariant_and_h20_eq_one :
    IsSuInvariant 1 discOneK3Subspace ∧
    discOneK3Subspace ≠ ⊥ ∧
    discOneK3Subspace ≠ ⊤ ∧
    Module.finrank ℚ discOneK3Subspace = 6 ∧
    Module.finrank ℚ (Submodule.map hodgeOpV12 discOneK3Subspace) = 2 := by
  have hinv : IsSuInvariant 1 discOneK3Subspace := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suCartan01 x) = suCartan01 x
      rw [(su_generators_comm_hodgeStar 1 x).1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suCartan02 x) = suCartan02 x
      rw [(su_generators_comm_hodgeStar 1 x).2.1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suCartan03 x) = suCartan03 x
      rw [(su_generators_comm_hodgeStar 1 x).2.2.1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suCartanHalf x) = suCartanHalf x
      rw [(su_generators_comm_hodgeStar 1 x).2.2.2.1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suRoot01 x) = suRoot01 x
      rw [(su_generators_comm_hodgeStar 1 x).2.2.2.2.1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suRoot12 x) = suRoot12 x
      rw [(su_generators_comm_hodgeStar 1 x).2.2.2.2.2.1, hx]
    · intro x hx; change weilHodgeStar 1 1 (-1) (-1) (suRoot03 1 x) = suRoot03 1 x
      rw [(su_generators_comm_hodgeStar 1 x).2.2.2.2.2.2, hx]
  have h1 := discOne_k3Descent_signature_2_4 1 one_pos
  have hbot : discOneK3Subspace ≠ ⊥ := by
    intro h
    have hm : k3DescentBasis 0 ∈ discOneK3Subspace := h1.1 0
    rw [h, Submodule.mem_bot] at hm
    have h0 := congrArg Prod.fst (congrFun hm 0)
    simp [k3DescentBasis] at h0
  have htop : discOneK3Subspace ≠ ⊤ := by
    intro h
    let e0 : ExtTwoK4 := ![(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
    have hm : e0 ∈ discOneK3Subspace := by rw [h]; trivial
    have h5 := congrArg Prod.fst (congrFun hm 5)
    simp [weilHodgeStar, qconj, qsmul, e0] at h5
  -- Açık ℚ-doğrusal eşyapı `discOneK3Subspace ≃ₗ[ℚ] (Fin 6 → ℚ)`
  let eK3 : discOneK3Subspace ≃ₗ[ℚ] (Fin 6 → ℚ) :=
    { toFun := fun ⟨ξ, _⟩ ↦ ![(ξ 0).1, (ξ 0).2, (ξ 1).1, (ξ 1).2, (ξ 2).1, (ξ 2).2]
      map_add' := fun ⟨x, _⟩ ⟨y, _⟩ ↦ by funext k; fin_cases k <;> rfl
      map_smul' := fun q ⟨x, _⟩ ↦ by funext k; fin_cases k <;> rfl
      invFun := fun c ↦
        ⟨c 0 • k3DescentBasis 0 + c 1 • k3DescentBasis 1 + c 2 • k3DescentBasis 2 +
         c 3 • k3DescentBasis 3 + c 4 • k3DescentBasis 4 + c 5 • k3DescentBasis 5, by
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
            exact Submodule.smul_mem _ _ (h1.1 _)⟩
      left_inv := fun ⟨ξ, hξ⟩ ↦ Subtype.ext (h1.2.2.2.2 ξ hξ).symm
      right_inv := fun c ↦ by
        funext k; fin_cases k <;> simp [k3DescentBasis] }
  have hfin6 : Module.finrank ℚ discOneK3Subspace = 6 := by
    rw [eK3.finrank_eq, Module.finrank_pi_fintype]
    simp
  -- Açık ℚ-doğrusal eşyapı `Submodule.map hodgeOpV12 discOneK3Subspace ≃ₗ[ℚ] (ℚ × ℚ)`
  have hmem_map : ∀ a b : ℚ,
      a • k3DescentBasis 0 + b • k3DescentBasis 1 ∈
        Submodule.map hodgeOpV12 discOneK3Subspace := by
    intro a b
    refine ⟨(-a / 2) • k3DescentBasis 1 + (b / 2) • k3DescentBasis 0,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (h1.1 1)) (Submodule.smul_mem _ _ (h1.1 0)), ?_⟩
    funext i; fin_cases i <;>
      (ext <;> simp [hodgeOpV12, suCartanHalf, qiMulI, k3DescentBasis] <;> ring)
  let eH20 : Submodule.map hodgeOpV12 discOneK3Subspace ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun ⟨y, _⟩ ↦ y 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨p.1 • k3DescentBasis 0 + p.2 • k3DescentBasis 1, hmem_map p.1 p.2⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases hy with ⟨x, hx, rfl⟩
        apply Subtype.ext
        have hx5 : (x 5).1 = (x 0).1 ∧ (x 5).2 = -(x 0).2 := by
          have h5 := congrFun hx 5
          dsimp only [weilHodgeStar, qconj, qsmul] at h5
          exact ⟨by simpa using (congrArg Prod.fst h5).symm,
                 by simpa using (congrArg Prod.snd h5).symm⟩
        funext i; fin_cases i <;>
          (ext <;> simp [hodgeOpV12, suCartanHalf, qiMulI, k3DescentBasis, hx5.1, hx5.2])
      right_inv := fun p ↦ by ext <;> simp [k3DescentBasis] }
  have hfin2 : Module.finrank ℚ (Submodule.map hodgeOpV12 discOneK3Subspace) = 2 := by
    rw [eH20.finrank_eq]
    simp [Module.finrank_prod, Module.finrank_self]
  exact ⟨hinv, hbot, htop, hfin6, hfin2⟩

end ConcreteSuActionAndDiscOne

-- === BÖLÜM 2: δ = 3 Koşulsuz ℚ-İndirgenemezlik ve K3 / Hiperkähler İmkânsızlık Teoremi ===

section DiscThreeIrreducibilityAndK3Impossibility

/-- Standart 12-boyutlu `ExtTwoK4` taban vektörleri: `e_{i, 0} = (1, 0)` veya `e_{i, 1} = (0, 1)`
yalnızca `i : Fin 6` bileşeninde. -/
private def extStd (i : Fin 6) (p : ℚ × ℚ) : ExtTwoK4 :=
  fun j ↦ if j = i then p else (0, 0)

/-- Cartan projektörü `P₀₅ = I + H₁²`: yalnızca `0` ve `5` bileşenlerini tutar. -/
private def proj05 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 :=
  LinearMap.id + suCartan01 ∘ₗ suCartan01

/-- Cartan projektörü `P₁₄ = I + H₂²`: yalnızca `1` ve `4` bileşenlerini tutar. -/
private def proj14 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 :=
  LinearMap.id + suCartan02 ∘ₗ suCartan02

/-- Cartan projektörü `P₂₃ = I + H₃²`: yalnızca `2` ve `3` bileşenlerini tutar. -/
private def proj23 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 :=
  LinearMap.id + suCartan03 ∘ₗ suCartan03

private lemma proj05_apply (ξ : ExtTwoK4) :
    proj05 ξ = fun i ↦ if i = 0 ∨ i = 5 then ξ i else (0, 0) := by
  funext i; fin_cases i <;> (ext <;> simp [proj05, suCartan01, qiMulI])

private lemma proj14_apply (ξ : ExtTwoK4) :
    proj14 ξ = fun i ↦ if i = 1 ∨ i = 4 then ξ i else (0, 0) := by
  funext i; fin_cases i <;> (ext <;> simp [proj14, suCartan02, qiMulI])

private lemma proj23_apply (ξ : ExtTwoK4) :
    proj23 ξ = fun i ↦ if i = 2 ∨ i = 3 then ξ i else (0, 0) := by
  funext i; fin_cases i <;> (ext <;> simp [proj23, suCartan03, qiMulI])

/-- `B := X₁₂ ∘ X₀₃(3)`: `S₀₅` üzerinde `B² = 3 · id` ve `A B = -B A` sağlayan `su(h₃)` elemanı! -/
private def opB3 : ExtTwoK4 →ₗ[ℚ] ExtTwoK4 := suRoot12 ∘ₗ suRoot03 3

set_option linter.unusedTactic false in
/-- Yardımcı: `S₀₅` içindeki sıfırdan farklı her `v ∈ U` için `e₀₁ = extStd 0 (1, 0) ∈ U`! -/
private lemma mem_e01_of_nonzero_in_S05 {U : Submodule ℚ ExtTwoK4} (hU : IsSuInvariant 3 U)
    (v : ExtTwoK4) (hvU : v ∈ U) (hv_ne : v ≠ 0)
    (hv_supp : v 1 = (0, 0) ∧ v 2 = (0, 0) ∧ v 3 = (0, 0) ∧ v 4 = (0, 0)) :
    extStd 0 (1, 0) ∈ U := by
  let a0 := (v 0).1
  let a1 := (v 0).2
  let a2 := (v 5).1
  let a3 := (v 5).2
  have hAv : suCartanHalf v ∈ U := hU.2.2.2.1 v hvU
  have hBv : opB3 v ∈ U := hU.2.2.2.2.2.1 _ (hU.2.2.2.2.2.2 v hvU)
  have hABv : suCartanHalf (opB3 v) ∈ U := hU.2.2.2.1 _ hBv
  let w : ExtTwoK4 := a0 • v - a1 • suCartanHalf v + a2 • opB3 v - a3 • suCartanHalf (opB3 v)
  have hwU : w ∈ U :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ hvU) (Submodule.smul_mem _ _ hAv))
      (Submodule.smul_mem _ _ hBv)) (Submodule.smul_mem _ _ hABv)
  let N : ℚ := a0 ^ 2 + a1 ^ 2 - 3 * a2 ^ 2 - 3 * a3 ^ 2
  have hw_eq : w = N • extStd 0 (1, 0) := by
    funext i
    fin_cases i <;>
      (ext <;>
        (simp [w, N, a0, a1, a2, a3, opB3, suCartanHalf, suRoot12, suRoot03,
          qiMulI, qsmul, extStd, hv_supp.1, hv_supp.2.1, hv_supp.2.2.1, hv_supp.2.2.2] <;>
         ring))
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hq_iso : ∃ q : QuatAlg ℚ, QuatAlg.NonzeroQ q ∧ QuatAlg.nrm (-1 : ℚ) 3 q = 0 := by
      refine ⟨⟨a0, a1, a2, a3⟩, ?_, ?_⟩
      · rintro ⟨e0, e1, e2, e3⟩
        apply hv_ne
        funext i
        fin_cases i
        · exact Prod.ext e0 e1
        · exact hv_supp.1
        · exact hv_supp.2.1
        · exact hv_supp.2.2.1
        · exact hv_supp.2.2.2
        · exact Prod.ext e2 e3
      · dsimp only [QuatAlg.nrm]
        linear_combination hN0
    exact quat_neg1_three_isDivision ((QuatAlg.hasZeroDivisor_iff_isotropic (-1 : ℚ) 3).mpr hq_iso)
  have he01 : extStd 0 (1, 0) = N⁻¹ • w := by
    rw [hw_eq, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  rw [he01]
  exact Submodule.smul_mem _ _ hwU

/-- Yardımcı: `e₀₁ ∈ U` olduğunda `U` tüm 12 taban vektörünü kapsar (`U = ⊤`). -/
private lemma eq_top_of_mem_e01 {U : Submodule ℚ ExtTwoK4} (hU : IsSuInvariant 3 U)
    (he01 : extStd 0 (1, 0) ∈ U) : U = ⊤ := by
  have he0_1 : extStd 0 (0, 1) ∈ U := by
    have h : suCartanHalf (extStd 0 (1, 0)) = extStd 0 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suCartanHalf, qiMulI, extStd])
    rw [← h]; exact hU.2.2.2.1 _ he01
  have he5_0 : extStd 5 (1, 0) ∈ U := by
    have h : -(opB3 (extStd 0 (1, 0))) = extStd 5 (1, 0) := by
      funext i; fin_cases i <;> (ext <;> simp [opB3, suRoot12, suRoot03, qsmul, extStd])
    rw [← h]; exact Submodule.neg_mem _ (hU.2.2.2.2.2.1 _ (hU.2.2.2.2.2.2 _ he01))
  have he5_1 : extStd 5 (0, 1) ∈ U := by
    have h : -(suCartanHalf (extStd 5 (1, 0))) = extStd 5 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suCartanHalf, qiMulI, extStd])
    rw [← h]; exact Submodule.neg_mem _ (hU.2.2.2.1 _ he5_0)
  have he1_0 : extStd 1 (1, 0) ∈ U := by
    have h : suRoot12 (extStd 0 (1, 0)) = extStd 1 (1, 0) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot12, extStd])
    rw [← h]; exact hU.2.2.2.2.2.1 _ he01
  have he1_1 : extStd 1 (0, 1) ∈ U := by
    have h : suRoot12 (extStd 0 (0, 1)) = extStd 1 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot12, extStd])
    rw [← h]; exact hU.2.2.2.2.2.1 _ he0_1
  have he4_0 : extStd 4 (1, 0) ∈ U := by
    have h : suRoot12 (extStd 5 (1, 0)) = extStd 4 (1, 0) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot12, extStd])
    rw [← h]; exact hU.2.2.2.2.2.1 _ he5_0
  have he4_1 : extStd 4 (0, 1) ∈ U := by
    have h : suRoot12 (extStd 5 (0, 1)) = extStd 4 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot12, extStd])
    rw [← h]; exact hU.2.2.2.2.2.1 _ he5_1
  have he3_0 : extStd 3 (1, 0) ∈ U := by
    have h : -(suRoot01 (extStd 1 (1, 0))) = extStd 3 (1, 0) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot01, extStd])
    rw [← h]; exact Submodule.neg_mem _ (hU.2.2.2.2.1 _ he1_0)
  have he3_1 : extStd 3 (0, 1) ∈ U := by
    have h : -(suRoot01 (extStd 1 (0, 1))) = extStd 3 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot01, extStd])
    rw [← h]; exact Submodule.neg_mem _ (hU.2.2.2.2.1 _ he1_1)
  have he2_0 : extStd 2 (1, 0) ∈ U := by
    have h : suRoot01 (extStd 4 (1, 0)) = extStd 2 (1, 0) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot01, extStd])
    rw [← h]; exact hU.2.2.2.2.1 _ he4_0
  have he2_1 : extStd 2 (0, 1) ∈ U := by
    have h : suRoot01 (extStd 4 (0, 1)) = extStd 2 (0, 1) := by
      funext i; fin_cases i <;> (ext <;> simp [suRoot01, extStd])
    rw [← h]; exact hU.2.2.2.2.1 _ he4_1
  rw [eq_top_iff]
  intro ξ _
  have hdecomp : ξ =
      (ξ 0).1 • extStd 0 (1, 0) + (ξ 0).2 • extStd 0 (0, 1) +
      (ξ 1).1 • extStd 1 (1, 0) + (ξ 1).2 • extStd 1 (0, 1) +
      (ξ 2).1 • extStd 2 (1, 0) + (ξ 2).2 • extStd 2 (0, 1) +
      (ξ 3).1 • extStd 3 (1, 0) + (ξ 3).2 • extStd 3 (0, 1) +
      (ξ 4).1 • extStd 4 (1, 0) + (ξ 4).2 • extStd 4 (0, 1) +
      (ξ 5).1 • extStd 5 (1, 0) + (ξ 5).2 • extStd 5 (0, 1) := by
    funext i; fin_cases i <;> (ext <;> simp [extStd])
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_ <;> exact Submodule.smul_mem _ _ ‹_›

/-- **KOŞULSUZ `ℚ`-İNDİRGENEMEZLİK TEOREMİ (`discThree_V12_irreducible_over_Q`)**:
Sıfır `structure`, sıfır aksiyom! `(K = ℚ(i), δ = 3)` Weil formunda `V₁₂ = ⋀²_K K⁴` üzerindeki
**her** `su(h₃)`-değişmez `ℚ`-alt uzayı ya `⊥` ya da `⊤`'tür! -/
theorem discThree_V12_irreducible_over_Q (U : Submodule ℚ ExtTwoK4) (hU : IsSuInvariant 3 U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ u ∈ U, u ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr h)
    rcases hex with ⟨u, huU, hu_ne⟩
    have hp05U : proj05 u ∈ U := Submodule.add_mem _ huU (hU.1 _ (hU.1 u huU))
    have hp14U : proj14 u ∈ U := Submodule.add_mem _ huU (hU.2.1 _ (hU.2.1 u huU))
    have hp23U : proj23 u ∈ U := Submodule.add_mem _ huU (hU.2.2.1 _ (hU.2.2.1 u huU))
    -- `proj05 u`, `proj14 u`, `proj23 u` toplamı `u ≠ 0` olduğundan en az biri sıfırdan farklı!
    have hsum : proj05 u + proj14 u + proj23 u = u := by
      funext i; rw [Pi.add_apply, Pi.add_apply, proj05_apply, proj14_apply, proj23_apply]
      fin_cases i <;> (ext <;> simp)
    by_cases h05 : proj05 u ≠ 0
    · apply eq_top_of_mem_e01 hU
      refine mem_e01_of_nonzero_in_S05 hU (proj05 u) hp05U h05 ?_
      rw [proj05_apply]; exact ⟨rfl, rfl, rfl, rfl⟩
    · push Not at h05
      by_cases h14 : proj14 u ≠ 0
      · -- `X₁₂` haritası `proj14 u ≠ 0`'ı `S₀₅` içine sıfırdan farklı taşır!
        let v := suRoot12 (proj14 u)
        have hvU : v ∈ U := hU.2.2.2.2.2.1 _ hp14U
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply h14
          funext i
          have h0 := congrFun hv0 0
          have h5 := congrFun hv0 5
          dsimp [v, suRoot12] at h0 h5
          rw [proj14_apply] at h0 h5 ⊢
          fin_cases i <;> simp_all
        have hv_supp : v 1 = (0, 0) ∧ v 2 = (0, 0) ∧ v 3 = (0, 0) ∧ v 4 = (0, 0) := by
          dsimp [v, suRoot12]; rw [proj14_apply]; exact ⟨rfl, rfl, rfl, rfl⟩
        exact eq_top_of_mem_e01 hU (mem_e01_of_nonzero_in_S05 hU v hvU hv_ne hv_supp)
      · push Not at h14
        have h23 : proj23 u ≠ 0 := by
          intro h23; rw [h05, h14, h23, add_zero, add_zero] at hsum; exact hu_ne hsum.symm
        -- `X₁₂ ∘ X₀₁` haritası `proj23 u ≠ 0`'ı `S₀₅` içine sıfırdan farklı taşır!
        let v := suRoot12 (suRoot01 (proj23 u))
        have hvU : v ∈ U := hU.2.2.2.2.2.1 _ (hU.2.2.2.2.1 _ hp23U)
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply h23
          funext i
          have h0 := congrFun hv0 0
          have h5 := congrFun hv0 5
          dsimp [v, suRoot12, suRoot01] at h0 h5
          rw [proj23_apply] at h0 h5 ⊢
          fin_cases i
          · rfl
          · rfl
          · simp only [true_or, ↓reduceIte] at h5 ⊢
            exact neg_eq_zero.mp h5
          · simp only [or_true, ↓reduceIte] at h0 ⊢
            exact h0
          · rfl
          · rfl
        have hv_supp : v 1 = (0, 0) ∧ v 2 = (0, 0) ∧ v 3 = (0, 0) ∧ v 4 = (0, 0) := by
          dsimp [v, suRoot12, suRoot01]; exact ⟨rfl, rfl, rfl, rfl⟩
        exact eq_top_of_mem_e01 hU (mem_e01_of_nonzero_in_S05 hU v hvU hv_ne hv_supp)

/-- `V₁₂` üzerindeki Hodge `(2,0) ⊕ (0,2)` görüntüsünün tam `ℚ`-boyutu `4`'tür (`h^{2,0} = 2`). -/
theorem hodgeOpV12_range_finrank_eq_four :
    Module.finrank ℚ (LinearMap.range hodgeOpV12) = 4 := by
  let e4 : LinearMap.range hodgeOpV12 ≃ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
    { toFun := fun ⟨y, _⟩ ↦ (y 0, y 5)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨p, q⟩ ↦
        ⟨fun i ↦ if i = 0 then p else if i = 5 then q else (0, 0),
          ⟨fun i ↦ if i = 0 then (p.2 / 2, -p.1 / 2)
                   else if i = 5 then (-q.2 / 2, q.1 / 2) else (0, 0), by
            funext i; fin_cases i <;>
              (ext <;> simp [hodgeOpV12, suCartanHalf, qiMulI] <;> ring)⟩⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases hy with ⟨x, rfl⟩
        apply Subtype.ext
        funext i; fin_cases i <;> (ext <;> simp [hodgeOpV12, suCartanHalf, qiMulI])
      right_inv := fun ⟨p, q⟩ ↦ by ext <;> simp }
  rw [e4.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_self]

/-- **SIFIR-`structure` K3 / HİPERKÄHLER İMKÂNSIZLIK TEOREMİ — GELEN YÖN
(`discThree_no_nonzero_k3_hodge_morphism`)**:
Hangi Betti sayısına sahip olursa olsun (`b₂ = 22` K3, `b₂ = 23` hiperkähler, kübik 4-katlı,
Abelian yüzey), `h^{2,0} ≤ 1` (`Module.finrank ℚ (LinearMap.range J_H) ≤ 2`) sağlayan **her**
`ℚ`-Hodge uzayı `(H, J_H)` için, görüntüsü `su(h₃)`-değişmez olan her Hodge morfizması
`φ : H →ₗ[ℚ] ExtTwoK4` (`hodgeOpV12 ∘ₗ φ = φ ∘ₗ J_H`) **ÖZDEŞ SIFIRDIR (`φ = 0`)**! -/
theorem discThree_no_nonzero_k3_hodge_morphism {H : Type*} [AddCommGroup H] [Module ℚ H]
    (J_H : H →ₗ[ℚ] H) [Module.Finite ℚ (LinearMap.range J_H)]
    (hh20 : Module.finrank ℚ (LinearMap.range J_H) ≤ 2)
    (φ : H →ₗ[ℚ] ExtTwoK4) (hHodge : hodgeOpV12.comp φ = φ.comp J_H)
    (hInv : IsSuInvariant 3 (LinearMap.range φ)) :
    φ = 0 := by
  rcases discThree_V12_irreducible_over_Q (LinearMap.range φ) hInv with hbot | htop
  · apply LinearMap.ext; intro x
    have hx : φ x ∈ LinearMap.range φ := LinearMap.mem_range_self φ x
    rw [hbot, Submodule.mem_bot] at hx
    exact hx
  · exfalso
    have hrange_le : LinearMap.range hodgeOpV12 ≤ Submodule.map φ (LinearMap.range J_H) := by
      rintro y ⟨v, rfl⟩
      have hv : v ∈ LinearMap.range φ := by rw [htop]; trivial
      rcases hv with ⟨x, rfl⟩
      have hcomm : hodgeOpV12 (φ x) = φ (J_H x) := LinearMap.congr_fun hHodge x
      rw [hcomm]
      exact ⟨J_H x, LinearMap.mem_range_self J_H x, rfl⟩
    have h4 : 4 ≤ Module.finrank ℚ (Submodule.map φ (LinearMap.range J_H)) := by
      rw [← hodgeOpV12_range_finrank_eq_four]
      exact Submodule.finrank_mono hrange_le
    have hle2 : Module.finrank ℚ (Submodule.map φ (LinearMap.range J_H)) ≤ 2 :=
      le_trans (Submodule.finrank_map_le φ (LinearMap.range J_H)) hh20
    omega

/-- **SIFIR-`structure` K3 / HİPERKÄHLER İMKÂNSIZLIK TEOREMİ — GİDEN YÖN
(`discThree_no_nonzero_morphism_from_V12_to_k3`)**:
Çekirdeği `su(h₃)`-değişmez olan ve `V₁₂`'den herhangi bir `h^{2,0} ≤ 1` Hodge uzayına
(`finrank ℚ (range J_H) ≤ 2`) giden her Hodge morfizması `ψ : ExtTwoK4 →ₗ[ℚ] H` de
**ÖZDEŞ SIFIRDIR (`ψ = 0`)**! -/
theorem discThree_no_nonzero_morphism_from_V12_to_k3 {H : Type*} [AddCommGroup H] [Module ℚ H]
    (J_H : H →ₗ[ℚ] H) [Module.Finite ℚ (LinearMap.range J_H)]
    (hh20 : Module.finrank ℚ (LinearMap.range J_H) ≤ 2)
    (ψ : ExtTwoK4 →ₗ[ℚ] H) (hHodge : J_H.comp ψ = ψ.comp hodgeOpV12)
    (hInv : IsSuInvariant 3 (LinearMap.ker ψ)) :
    ψ = 0 := by
  rcases discThree_V12_irreducible_over_Q (LinearMap.ker ψ) hInv with hbot | htop
  · exfalso
    have hinj : Function.Injective ψ := LinearMap.ker_eq_bot.mp hbot
    have hmap_le : Submodule.map ψ (LinearMap.range hodgeOpV12) ≤ LinearMap.range J_H := by
      rintro y ⟨_, ⟨v, rfl⟩, rfl⟩
      have hcomm : J_H (ψ v) = ψ (hodgeOpV12 v) := LinearMap.congr_fun hHodge v
      exact ⟨ψ v, hcomm⟩
    let ψR := ψ.comp (LinearMap.range hodgeOpV12).subtype
    have hinj' : Function.Injective ψR := hinj.comp Subtype.val_injective
    have heq : LinearMap.range ψR = Submodule.map ψ (LinearMap.range hodgeOpV12) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have h4 : Module.finrank ℚ (Submodule.map ψ (LinearMap.range hodgeOpV12)) = 4 := by
      rw [← heq, ← (LinearEquiv.ofInjective ψR hinj').finrank_eq,
        hodgeOpV12_range_finrank_eq_four]
    have hle2 : Module.finrank ℚ (Submodule.map ψ (LinearMap.range hodgeOpV12)) ≤ 2 :=
      le_trans (Submodule.finrank_mono hmap_le) hh20
    omega
  · apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker ψ := by rw [htop]; trivial
    exact LinearMap.mem_ker.mp hv

end DiscThreeIrreducibilityAndK3Impossibility

-- === BÖLÜM 3: 6-Katlı Diskriminant İptali (A_t × E², Keyfi δ ≠ 0) ve CY3 (1, 9, 9, 1) ===

section SixfoldDiscriminantCancellation

/-- 6-katlı `B_t = A_t × E²` üzerindeki 20-boyutlu `K`-uzayı `⋀³_K K⁶` (`dim_ℚ = 40`).
Sıralama: `{0..5}`'in sözlük sırasındaki 20 adet 3-elemanlı altkümesi (`j ↔ j.rev = 19 - j`
tümleyen çiftleri; `j = 0 ↔ (0,1,2)` tipi `(3,0)`, `j = 19 ↔ (3,4,5)` tipi `(0,3)`,
`j = 1..18` tipi `(2,1)` ve `(1,2)`). -/
abbrev ExtThreeK6 : Type := Fin 20 → (ℚ × ℚ)

/-- `h₆(δ) = diag(1, 1, 1, -1, -δ, -δ)` (`det = -δ²`) için `⋆_{h₆(δ)}` katsayıları. -/
def sixfoldStarCoeff (δ : ℚ) : Fin 20 → ℚ :=
  ![δ ^ 2, δ ^ 2, -δ, δ, -(δ ^ 2), δ, -δ, δ, -δ, 1,
    δ ^ 2, -δ, δ, -δ, δ, -1, δ, -δ, 1, 1]

private lemma sixfoldStarCoeff_mul_rev (δ : ℚ) (j : Fin 20) :
    sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev = δ ^ 2 := by
  fin_cases j <;> (dsimp [sixfoldStarCoeff, Fin.rev]; ring)

/-- `⋀³_K K⁶` üzerinde `h₆(δ) = diag(1, 1, 1, -1, -δ, -δ)` eşlenik-doğrusal Hodge yıldızı. -/
def sixfoldHodgeStar (δ : ℚ) (ξ : ExtThreeK6) : ExtThreeK6 :=
  fun j ↦ qsmul (sixfoldStarCoeff δ j) (qconj (ξ j.rev))

/-- **6-KATLI KARE YASASI (`sixfoldHodgeStar_sq_eq_disc_sq`)**:
**Her** `δ ∈ ℚ` için `(⋆_{h₆(δ)})² = +δ² · id` (negatif işaret `(-1)^{3·3} = -1` ile
`det(h₆) = -δ²` birbirini iptal eder ve tam bir rasyonel kare `+δ²` üretir!). -/
theorem sixfoldHodgeStar_sq_eq_disc_sq (δ : ℚ) (ξ : ExtThreeK6) :
    sixfoldHodgeStar δ (sixfoldHodgeStar δ ξ) = fun j ↦ qsmul (δ ^ 2) (ξ j) := by
  funext j
  have hmul := sixfoldStarCoeff_mul_rev δ j
  dsimp only [sixfoldHodgeStar, qsmul, qconj]
  rw [Fin.rev_rev]
  ext
  · calc sixfoldStarCoeff δ j * (sixfoldStarCoeff δ j.rev * (ξ j).1)
        = (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * (ξ j).1 := by ring
      _ = δ ^ 2 * (ξ j).1 := by rw [hmul]
  · calc sixfoldStarCoeff δ j * -(sixfoldStarCoeff δ j.rev * -(ξ j).2)
        = (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * (ξ j).2 := by ring
      _ = δ ^ 2 * (ξ j).2 := by rw [hmul]

/-- **KEYFİ `δ ≠ 0` İÇİN RASYONEL 6-KATLI İNVOLÜSYON `τ₆ := δ⁻¹ · ⋆_{h₆(δ)}`**. -/
def sixfoldInvolution (δ : ℚ) (ξ : ExtThreeK6) : ExtThreeK6 :=
  fun j ↦ qsmul δ⁻¹ (sixfoldHodgeStar δ ξ j)

/-- **6-KATLI DİSKRİMİNANT İPTALİ (`sixfoldInvolution_sq_eq_id`)**:
**Her** `δ ≠ 0` için (özellikle norm-dışı `δ = 3` ve `δ = 2`!), hiçbir `ℚ(√δ)` genişlemesine
gerek kalmadan `τ₆² = id` doğrudan `ℚ` üzerinde sağlanır! -/
theorem sixfoldInvolution_sq_eq_id (δ : ℚ) (hδ : δ ≠ 0) (ξ : ExtThreeK6) :
    sixfoldInvolution δ (sixfoldInvolution δ ξ) = ξ := by
  funext j
  have hmul := sixfoldStarCoeff_mul_rev δ j
  dsimp only [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj]
  rw [Fin.rev_rev]
  ext
  · have h1 : δ⁻¹ * (sixfoldStarCoeff δ j * (δ⁻¹ * (sixfoldStarCoeff δ j.rev * (ξ j).1))) =
        (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * (ξ j).1 := by ring
    rw [h1, hmul]
    field_simp [hδ]
  · have h2 : δ⁻¹ * (sixfoldStarCoeff δ j * -(δ⁻¹ * (sixfoldStarCoeff δ j.rev * -(ξ j).2))) =
        (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * (ξ j).2 := by ring
    rw [h2, hmul]
    field_simp [hδ]

/-- `B_t = A_t × E²` üzerinde `τ₆`-sabit 20-boyutlu Calabi–Yau 3-katlı tipi `ℚ`-alt uzayı
`W₂₀⁺ = {ξ ∈ ExtThreeK6 | τ₆ ξ = ξ}`. -/
def sixfoldCY3Subspace (δ : ℚ) : Submodule ℚ ExtThreeK6 where
  carrier := {ξ | sixfoldInvolution δ ξ = ξ}
  zero_mem' := by
    funext j; ext <;> dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj] <;> ring
  add_mem' {x y} hx hy := by
    funext j
    have hxj := congrFun hx j; have hyj := congrFun hy j
    have hxf := congrArg Prod.fst hxj; have hxs := congrArg Prod.snd hxj
    have hyf := congrArg Prod.fst hyj; have hys := congrArg Prod.snd hyj
    dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj] at hxf hxs hyf hys
    ext <;> (dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj]; linarith)
  smul_mem' q {x} hx := by
    funext j
    have hxj := congrFun hx j
    have hxf := congrArg Prod.fst hxj; have hxs := congrArg Prod.snd hxj
    dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj] at hxf hxs
    ext
    · dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj]
      linear_combination q * hxf
    · dsimp [sixfoldInvolution, sixfoldHodgeStar, qsmul, qconj]
      linear_combination q * hxs

/-- `W₂₀⁺` içindeki `(3,0) ⊕ (0,3)` alt uzayı (yalnızca `j = 0` ve `j = 19` bileşenleri). -/
def sixfoldCY3_h30Part (δ : ℚ) : Submodule ℚ (sixfoldCY3Subspace δ) where
  carrier := {v | ∀ j : Fin 20, j ≠ 0 → j ≠ 19 → v.val j = (0, 0)}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy j h0 h19 := by
    change x.val j + y.val j = (0, 0)
    rw [hx j h0 h19, hy j h0 h19]; simp
  smul_mem' q {x} hx j h0 h19 := by
    change q • x.val j = (0, 0)
    rw [hx j h0 h19]; ext <;> simp

/-- `W₂₀⁺` içindeki `(2,1) ⊕ (1,2)` alt uzayı (`j = 0` ve `j = 19` sıfır, geri kalan 9 çift). -/
def sixfoldCY3_h21Part (δ : ℚ) : Submodule ℚ (sixfoldCY3Subspace δ) where
  carrier := {v | v.val 0 = (0, 0) ∧ v.val 19 = (0, 0)}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by change x.val 0 + y.val 0 = (0, 0); rw [hx.1, hy.1]; simp,
    by change x.val 19 + y.val 19 = (0, 0); rw [hx.2, hy.2]; simp⟩
  smul_mem' q {x} hx := ⟨by change q • x.val 0 = (0, 0); rw [hx.1]; ext <;> simp,
    by change q • x.val 19 = (0, 0); rw [hx.2]; ext <;> simp⟩

private def sixfoldLift10 (δ : ℚ) (y : Fin 10 → ℚ × ℚ) : ExtThreeK6 := fun j ↦
  if hj : j.val < 10 then y ⟨j.val, hj⟩
  else qsmul (δ⁻¹ * sixfoldStarCoeff δ j) (qconj (y ⟨j.rev.val, by simp [Fin.rev]; omega⟩))

private lemma sixfoldLift10_fixed (δ : ℚ) (hδ : δ ≠ 0) (y : Fin 10 → ℚ × ℚ) :
    sixfoldInvolution δ (sixfoldLift10 δ y) = sixfoldLift10 δ y := by
  funext j
  have hmul := sixfoldStarCoeff_mul_rev δ j
  by_cases hj : j.val < 10
  · have hrev : ¬ j.rev.val < 10 := by simp [Fin.rev]; omega
    dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLift10]
    simp only [hrev, hj, ↓reduceDIte]
    have hidx : (⟨j.rev.rev.val, by simp [Fin.rev]; omega⟩ : Fin 10) = ⟨j.val, hj⟩ := by
      ext; simp [Fin.rev]; omega
    rw [hidx]
    dsimp only [qsmul, qconj]
    ext
    · set c1 := (y ⟨j.val, hj⟩).1
      have h1 : δ⁻¹ * (sixfoldStarCoeff δ j * (δ⁻¹ * sixfoldStarCoeff δ j.rev * c1)) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * c1 := by ring
      rw [h1, hmul]; field_simp [hδ]
    · set c2 := (y ⟨j.val, hj⟩).2
      have h2 : δ⁻¹ * (sixfoldStarCoeff δ j * -(δ⁻¹ * sixfoldStarCoeff δ j.rev * -c2)) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ j * sixfoldStarCoeff δ j.rev) * c2 := by ring
      rw [h2, hmul]; field_simp [hδ]
  · have hrev : j.rev.val < 10 := by simp [Fin.rev]; omega
    dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLift10]
    simp only [hrev, hj, ↓reduceDIte]
    ext <;> dsimp only [qsmul, qconj] <;> ring

private def sixfoldEquiv20 (δ : ℚ) (hδ : δ ≠ 0) :
    sixfoldCY3Subspace δ ≃ₗ[ℚ] (Fin 10 → ℚ × ℚ) where
  toFun v k := v.val ⟨k.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨sixfoldLift10 δ y, sixfoldLift10_fixed δ hδ y⟩
  left_inv := fun ⟨ξ, hξ⟩ ↦ by
    apply Subtype.ext; funext j
    by_cases hj : j.val < 10
    · dsimp only [sixfoldLift10]; simp [hj]
    · dsimp only [sixfoldLift10]; simp only [hj, ↓reduceDIte]
      have hj_eq := congrFun hξ j
      dsimp only [sixfoldInvolution, sixfoldHodgeStar] at hj_eq
      rw [← hj_eq]
      ext <;> dsimp only [qsmul, qconj] <;> ring
  right_inv y := by
    funext k; dsimp only [sixfoldLift10]; simp [k.isLt]

private def sixfoldLiftH30 (δ : ℚ) (p : ℚ × ℚ) : ExtThreeK6 := fun j ↦
  if j = 0 then p
  else if j = 19 then qsmul (δ⁻¹ * sixfoldStarCoeff δ 19) (qconj p)
  else (0, 0)

private lemma sixfoldLiftH30_fixed (δ : ℚ) (hδ : δ ≠ 0) (p : ℚ × ℚ) :
    sixfoldInvolution δ (sixfoldLiftH30 δ p) = sixfoldLiftH30 δ p := by
  funext j
  by_cases h0 : j = 0
  · subst h0
    dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLiftH30]
    have hr : (0 : Fin 20).rev = 19 := rfl
    rw [hr]
    have hmul := sixfoldStarCoeff_mul_rev δ 0
    have h19 : (19 : Fin 20) ≠ 0 := by decide
    simp only [↓reduceIte, h19]
    dsimp only [qsmul, qconj]
    ext
    · have h1 : δ⁻¹ * (sixfoldStarCoeff δ 0 * (δ⁻¹ * sixfoldStarCoeff δ 19 * p.1)) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ 0 * sixfoldStarCoeff δ 19) * p.1 := by ring
      rw [h1, show (19 : Fin 20) = (0 : Fin 20).rev from rfl, hmul]; field_simp [hδ]
    · have h2 : δ⁻¹ * (sixfoldStarCoeff δ 0 * -(δ⁻¹ * sixfoldStarCoeff δ 19 * -p.2)) =
          (δ⁻¹ * δ⁻¹) * (sixfoldStarCoeff δ 0 * sixfoldStarCoeff δ 19) * p.2 := by ring
      rw [h2, show (19 : Fin 20) = (0 : Fin 20).rev from rfl, hmul]; field_simp [hδ]
  · by_cases h19 : j = 19
    · subst h19
      dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLiftH30]
      have hr : (19 : Fin 20).rev = 0 := rfl
      rw [hr]
      simp only [↓reduceIte, h0]
      ext <;> dsimp only [qsmul, qconj] <;> ring
    · have hr0 : j.rev ≠ 0 := by intro h; apply h19; have := congrArg Fin.rev h; simpa using this
      have hr19 : j.rev ≠ 19 := by
        intro h; apply h0; have := congrArg Fin.rev h; simpa using this
      dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLiftH30]
      simp only [h0, h19, hr0, hr19, ↓reduceIte]
      ext <;> dsimp only [qsmul, qconj] <;> ring

private def sixfoldEquivH30 (δ : ℚ) (hδ : δ ≠ 0) :
    sixfoldCY3_h30Part δ ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun w := w.val.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨sixfoldLiftH30 δ p, sixfoldLiftH30_fixed δ hδ p⟩, fun j h0 h19 ↦ by
    dsimp only [sixfoldLiftH30]; simp [h0, h19]⟩
  left_inv := fun ⟨⟨ξ, hξ⟩, h30⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; funext j
    by_cases h0 : j = 0
    · subst h0; dsimp only [sixfoldLiftH30]; simp
    · by_cases h19 : j = 19
      · subst h19
        have h19_eq := congrFun hξ 19
        dsimp only [sixfoldInvolution, sixfoldHodgeStar, sixfoldLiftH30] at h19_eq ⊢
        have hr : (19 : Fin 20).rev = 0 := rfl
        rw [← h19_eq, hr]; simp only [h0, ↓reduceIte]
        ext <;> dsimp only [qsmul, qconj] <;> ring
      · rw [h30 j h0 h19]
        dsimp only [sixfoldLiftH30]; simp [h0, h19]
  right_inv p := by dsimp only [sixfoldLiftH30]; simp

/-- **6-KATLI CALABİ–YAU 3-KATLI `(1, 9, 9, 1)` PARÇALANMASI
(`sixfold_CY3Subspace_finrank_and_hodge_split`)**:
**Her** `δ ≠ 0` için (özellikle `δ = 3` ve `δ = 2`!):
1. `dim_ℚ W₂₀⁺ = 20`,
2. `dim_ℚ (W₂₀⁺)^{3,0 ⊕ 0,3} = 2` (yani `h^{3,0} = h^{0,3} = 1`!),
3. `dim_ℚ (W₂₀⁺)^{2,1 ⊕ 1,2} = 18` (yani `h^{2,1} = h^{1,2} = 9`!),
4. `W₂₀⁺ = (W₂₀⁺)^{3,0 ⊕ 0,3} ⊕ (W₂₀⁺)^{2,1 ⊕ 1,2}` (doğrudan toplam)! -/
theorem sixfold_CY3Subspace_finrank_and_hodge_split (δ : ℚ) (hδ : δ ≠ 0) :
    Module.finrank ℚ (sixfoldCY3Subspace δ) = 20 ∧
    Module.finrank ℚ (sixfoldCY3_h30Part δ) = 2 ∧
    Module.finrank ℚ (sixfoldCY3_h21Part δ) = 18 ∧
    IsCompl (sixfoldCY3_h30Part δ) (sixfoldCY3_h21Part δ) := by
  have hfin20 : Module.finrank ℚ (sixfoldCY3Subspace δ) = 20 := by
    rw [(sixfoldEquiv20 δ hδ).finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Module.finrank_self]
  have hfin2 : Module.finrank ℚ (sixfoldCY3_h30Part δ) = 2 := by
    rw [(sixfoldEquivH30 δ hδ).finrank_eq]
    simp [Module.finrank_prod, Module.finrank_self]
  have hcompl : IsCompl (sixfoldCY3_h30Part δ) (sixfoldCY3_h21Part δ) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨ξ, hξ⟩ ⟨h30, h21⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext; funext j
      by_cases h0 : j = 0
      · subst h0; exact h21.1
      · by_cases h19 : j = 19
        · subst h19; exact h21.2
        · exact h30 j h0 h19
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let v30 : sixfoldCY3_h30Part δ := (sixfoldEquivH30 δ hδ).symm (v.val 0)
      have hv30_0 : v30.val.val 0 = v.val 0 := (sixfoldEquivH30 δ hδ).apply_symm_apply (v.val 0)
      have hv30_19 : v30.val.val 19 = v.val 19 := by
        have h1 := congrFun v30.val.prop 19
        have h2 := congrFun v.prop 19
        rw [← h1, ← h2]
        dsimp only [sixfoldInvolution, sixfoldHodgeStar]
        have hr : (19 : Fin 20).rev = 0 := rfl
        rw [hr, hv30_0]
      have hv21 : v - v30.val ∈ sixfoldCY3_h21Part δ :=
        ⟨by change v.val 0 - v30.val.val 0 = (0, 0); rw [hv30_0, sub_self]; rfl,
         by change v.val 19 - v30.val.val 19 = (0, 0); rw [hv30_19, sub_self]; rfl⟩
      have hdecomp : v = v30.val + (v - v30.val) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup v30.prop hv21
  have hfin18 : Module.finrank ℚ (sixfoldCY3_h21Part δ) = 18 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  exact ⟨hfin20, hfin2, hfin18, hcompl⟩

end SixfoldDiscriminantCancellation

-- === BÖLÜM 4: Sıfır-`structure` Tam Sentez ===

section ConcreteSynthesis

/-- **FAZ 38 SIFIR-`structure` SENTEZİ (`weil_fourfold_vs_sixfold_concrete_dichotomy`)**:
Tek bir yeni `structure` dahi kullanmadan 4-katlılar (`δ = 1` vs `δ = 3`) ile 6-katlı
`B_t = A_t × E²` diskriminant iptali arasındaki tam matematiksel ayrımı kanıtlar:
1. `δ = 1` (4-katlı): `V₁₂` içinde özgün 6-boyutlu `su(h₁)`-değişmez K3-tipi (`h^{2,0} = 1`)
   alt uzay `W₆⁺` vardır;
2. `δ = 3` (4-katlı): `V₁₂` `ℚ` üzerinde **koşulsuz indirgenemezdir** (`h^{2,0} = 2`) ve
   `h^{2,0} ≤ 1` sağlayan **hiçbir** Hodge uzayı (K3, hiperkähler, kübik 4-katlı, Abelian yüzey)
   ile `V₁₂` arasında sıfırdan farklı `su(h₃)`-eşdeğişir Hodge morfizması **olamaz**;
3. `B_t = A_t × E²` (6-katlı, **keyfi `δ ≠ 0`**, özellikle `δ = 3` ve `δ = 2`!): diskriminant
   tamamen iptal olur (`τ₆² = id` over `ℚ`) ve `⋀³_K K⁶`, tam `(1, 9, 9, 1)` Calabi–Yau 3-katlı
   tipinde 20-boyutlu `ℚ`-alt uzayına bölünür! -/
theorem weil_fourfold_vs_sixfold_concrete_dichotomy (δ : ℚ) (hδ : δ ≠ 0) :
    (IsSuInvariant 1 discOneK3Subspace ∧
      Module.finrank ℚ discOneK3Subspace = 6 ∧
      Module.finrank ℚ (Submodule.map hodgeOpV12 discOneK3Subspace) = 2) ∧
    (∀ U : Submodule ℚ ExtTwoK4, IsSuInvariant 3 U → U = ⊥ ∨ U = ⊤) ∧
    (Module.finrank ℚ (LinearMap.range hodgeOpV12) = 4) ∧
    (∀ ξ : ExtThreeK6, sixfoldInvolution δ (sixfoldInvolution δ ξ) = ξ) ∧
    (Module.finrank ℚ (sixfoldCY3Subspace δ) = 20 ∧
      Module.finrank ℚ (sixfoldCY3_h30Part δ) = 2 ∧
      Module.finrank ℚ (sixfoldCY3_h21Part δ) = 18 ∧
      IsCompl (sixfoldCY3_h30Part δ) (sixfoldCY3_h21Part δ)) :=
  let h1 := discOne_k3Subspace_suInvariant_and_h20_eq_one
  ⟨⟨h1.1, h1.2.2.2.1, h1.2.2.2.2⟩,
   discThree_V12_irreducible_over_Q,
   hodgeOpV12_range_finrank_eq_four,
   sixfoldInvolution_sq_eq_id δ hδ,
   sixfold_CY3Subspace_finrank_and_hodge_split δ hδ⟩

end ConcreteSynthesis

end HodgeConjecture.Research
