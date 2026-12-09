/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.MonodromyDeformationAttack

/-!
# Faz 33: Köşegen Hiperyüzey Dejenerasyonu, Zorunlu Tekillik ve Patlatma Köprüsü (Dal A Saldırısı)

Bu bağımsız araştırma modülü, Faz 31 (`ProductDiagonalAttack.lean`) ve Faz 32'nin
(`MonodromyDeformationAttack.lean`) devamında **Dal A** cephesine — yani `X × X` üzerinde
köşegeni (`Δ_X`) içeren hiperyüzeylere, bunların zorunlu tekilliklerine, `Bl_{Δ_X}(X × X)`
patlatmasındaki kesin dönüşüm (`Z̃`) kusuruna ve kalıntı bağlantı (residual linkage) / geometrik
cins (`p_g = 0`) engellerine — doğrudan saldırır.

## Bu Modülün Dört Temel Bilimsel Kazanımı (`0 sorry`, `0 axiom`, `0 opaque`)

1. **Bölüm 1 — Evrensel Hodge–Riemann İşaret Çelişkisi ve Zorunlu Tekillik Teoremi**:
   - `oddDim_primitiveHodge_lefschetzPairing_pos`: Her pürüzsüz projektif `(2n - 1)`-katlı `Y`
     üzerinde, sıfırdan farklı her ilkel Hodge sınıfı `η ∈ P^{2n - 2}(Y) ∩ Hdg^{n - 1}(Y)` için
     `(-1)^{n - 1} · ∫_Y (η ⌣ L_Y η) > 0` eşitsizliğini kanıtlar.
   - `smoothHypersurface_kills_primitiveHodge_of_ampleClass`: Herhangi bir `2n`-katlı `M`
     üzerinde, sınıfı `[Y] = k · H_M` (`k > 0`) olan, kısıtlı kutuplaşmalı ve bölen öz-kesişim
     özdeşliğini (`i_Y^* (i_Y)_* η = η ⌣ i_Y^*[Y]`) sağlayan her pürüzsüz hiperyüzey `Y ↪ M`,
     **her** ilkel orta Hodge sınıfını (`γ ∈ P^{2n}(M) ∩ Hdg^n(M)`) sıfırlar: `i_Y^* γ = 0`!
     (Kanıt yalnızca 6 satırlık Hodge–Riemann işaret çelişkisi `(-1)^n = -(-1)^{n-1}` kullanır.)
   - `no_smooth_ample_hypersurface_contains_diagonal_of_primitiveHodge`: `M = X × X` ve
     `γ = α ⊠ α` için uygulandığında: `P^{2m}(X) ∩ Hdg^m(X) ≠ 0` (özellikle `Phantom_{2m}(X) ≠ 0`)
     iken, `X × X` üzerinde sınıfı `k · H_{prod}` (`k > 0`) olan **hiçbir pürüzsüz hiperyüzey
     `Δ_X`'i içeremez!** Her `Z ∈ |k H_{prod} ⊗ ℐ_{Δ_X}|` mecburen **tekil** olmak zorundadır;
     tersine `Δ_X`'i içeren pürüzsüz bir bölen (ör. Abelian dört-katlılardaki `μ^{-1}(Θ)` gibi)
     mecburen çarpım-dışı (non-product) bir bölen sınıfına sahip olmalıdır.

2. **Bölüm 2 — `Bl_{Δ_X}(X × X)` Patlatması, Kesin Dönüşüm ve Düğüm Kaybolan Sınıfı**:
   - `DiagonalBlowupStrictTransformData`: `σ : M̃ → X × X` patlatmasını, istisnai bölen
     `E_Δ = ℙ(T_X)`'yi, bir düğüm üzerindeki lif `F ≅ ℙ^{2m - 1}`'yi ve sınıfı
     `[Z̃] = k · σ^* H_{prod} - [E_Δ]` olan pürüzsüz kesin dönüşümü (`Z̃`) aksiyomsuz modeller.
   - `blowup_exceptional_selfLift_pushforward_eq_fiber` ve
     `strictTransform_pushforward_pullback_selfLift_eq_neg_fiber`:
     `[E_Δ] ⌣ σ^*(α ⊠ α) = ⟨α, α⟩_X · [F]_{M̃}` ve
     `(i_{Z̃})_*(i_{Z̃}^*(σ^*(α ⊠ α))) = -⟨α, α⟩_X · [F]_{M̃}` tam özdeşliklerini kanıtlar.
   - `strictTransform_vanishingClass_mem_hodge_and_ker_pushforward`: Düzeltilmiş Hodge sınıfı
     `θ_{Z̃}(α) := i_{Z̃}^*(σ^*(α ⊠ α)) + ⟨α, α⟩_X · [F]_{Z̃} ∈ Hdg^{2m}(Z̃)` için
     `(i_{Z̃})_*(θ_{Z̃}(α)) = 0` olduğunu (tam kaybolan çekirdek) ve `[F]_{M̃} ≠ 0` iken
     `i_{Z̃}^*(σ^*(α ⊠ α)) ≠ 0` olduğunu kanıtlar — `-[E_Δ]` eksi işaretinin Bölüm 1 engelini
     tam olarak nasıl aştığını gösterir.

3. **Bölüm 3 — Geometrik Cins (`p_g = 0`) Körlüğü ve Kalıntı Bağlantı (Residual Linkage) Ayrışımı**:
   - `dominant_pullback_injective_on_hodgePiece`: Baskın (`deg f ≠ 0`) her `f : W^{2m} → X^{2m}`
     morfizması için `f^*_ℂ : H^{r, k - r}(X) ↪ H^{r, k - r}(W)` birebirdir.
   - `correspondence_blind_to_phantom_of_topHolomorphic_eq_bot`: `H^{2m, 0}(X) ≠ 0` iken,
     `H^{2m, 0}(W) = 0` olan (Fano, rasyonel bağlantılı, uniruled, `p_g(W) = 0`) hiçbir
     `g : W^{2m} → X × X` karşılığı `X`'i örtemez ve tüm hayalet sınıflar için
     `⟨g_*(1_W), α ⊠ α⟩_{X × X} = 0` olur.
   - `residualLinkage_sum_detects_phantom_and_forces_highGenus_component`: `[Δ_X] + ∑ c_i [W_i]`
     biçimindeki herhangi bir kalıntı bağlantıda (`∈ im(L_{prod}) + split`), toplam mutlaka
     `-⟨α, α⟩_X ≠ 0` eşleşmesini taşır ve mutlaka **çift-baskın + `H^{2m, 0}(W_i) ≠ 0`** bir
     bileşen `W_i` bulunmak zorundadır.

4. **Bölüm 4 — Kusur Sınıfından Karşılık Çıkarımı ve Birleşik `X × X` Kapanış Köprüsü**:
   - `hypersurface_defect_yields_detecting_correspondence`: `Z̃ → X × X` üzerinde `α ⊠ α`'yı
     tespit eden herhangi bir `D ∈ Hdg^{2m - 1}(Z̃)` sınıfının Gysin ileri-itimi
     `Γ_D := (i_{Z̃})_*(D) ∈ Hdg^{2m}(X × X)`, doğrudan `⟨(Γ_D)_*(α), α⟩_X ≠ 0` sağlar.
   - `phantom_eq_zero_of_defect_spanned_by_lowGenus_and_nonDominant`: Tespit eden kusur sınıfı
     `p_g = 0` veya tek-taraflı baskın olmayan çevrimlerle geriliyorsa, `α = 0` zorlanır.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === BÖLÜM 1: Evrensel Hodge–Riemann İşaret Çelişkisi ve Zorunlu Tekillik Teoremi ===

section ForcedSingularityOfDiagonalHypersurface

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the left. -/
private lemma dda_cup_cohomCast_left {T : TopCat.{u}} {k₁ k₁' k₂ : ℕ} (hk : k₁ = k₁')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁' k₂ (cohomCast hk u) v =
      cohomCast (by omega : k₁ + k₂ = k₁' + k₂) (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: shifting `cohomCast` past `rationalSingularCupProduct` on the right. -/
private lemma dda_cup_cohomCast_right {T : TopCat.{u}} {k₁ k₂ k₂' : ℕ} (hk : k₂ = k₂')
    (u : RationalSingularCohomology T k₁) (v : RationalSingularCohomology T k₂) :
    rationalSingularCupProduct T k₁ k₂' u (cohomCast hk v) =
      cohomCast (by omega : k₁ + k₂ = k₁ + k₂') (rationalSingularCupProduct T k₁ k₂ u v) := by
  subst hk; rfl

/-- Private helper: shifting `cohomCast` past `smoothProjective_pullback`. -/
private lemma dda_pullback_cohomCast {Y X : Scheme.{u}} {d₁ d₂ a b : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecY] [SmoothOfRelativeDimension d₂ toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY) (hab : a = b)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a) :
    smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf b (cohomCast hab u) =
      cohomCast hab (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf a u) := by
  subst hab; rfl

/-- Private helper: shifting `cohomCast` past `smoothProjective_gysinPushforward`. -/
private lemma dda_gysin_cohomCast {Y X : Scheme.{u}} {d₁ d₂ a b c d' : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecY] [SmoothOfRelativeDimension d₂ toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hab : a = b) (hcd : c = d')
    (ha : a ≤ 2 * d₁) (hb : b ≤ 2 * d₁) (hc : c ≤ 2 * d₂) (hd' : d' ≤ 2 * d₂)
    (h1 : 2 * d₁ - a = 2 * d₂ - c) (h2 : 2 * d₁ - b = 2 * d₂ - d')
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a) :
    smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf hb hd' h2 (cohomCast hab u) =
      cohomCast hcd (smoothProjective_gysinPushforward (d₁ := d₁) (d₂ := d₂) f hf ha hc h1 u) := by
  subst hab; subst hcd; rfl

/-- Private helper: `cohomCast` along `m = m` is the identity. -/
private lemma dda_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) :
    cohomCast h x = x := rfl

/-- Private helper: `(-1 : ℚ) ^ (2 * k * (2 * k - 1) / 2) = (-1 : ℚ) ^ k`. -/
private lemma dda_neg_one_pow_two_mul_pred_div_two (k : ℕ) :
    (-1 : ℚ) ^ (2 * k * (2 * k - 1) / 2) = (-1 : ℚ) ^ k := by
  cases k with
  | zero => simp
  | succ k' =>
    have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    have hmul : 2 * (k' + 1) * (2 * k' + 1) = 2 * ((k' + 1) + 2 * (k' * (k' + 1))) := by ring
    have hdiv : 2 * (k' + 1) * (2 * (k' + 1) - 1) / 2 = (k' + 1) + 2 * (k' * (k' + 1)) := by
      rw [hsub, hmul]; omega
    rw [hdiv, pow_add, pow_mul]; norm_num

/-- Private helper: EVERY degree-`0` class lies in `Hdg^0(X)`. -/
private lemma dda_mem_hodgeClasses_zero {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 0) :
    u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecX)
      0).hodgeClasses := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX) 0
  have hneg_bot : ∀ r : ℤ, r < 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
    change canonicalHodgePieceOfCInfHarmonics _ _ _ _ _ r = ⊥
    dsimp only [canonicalHodgePieceOfCInfHarmonics]
    simp [not_le.mpr hr]
  have hne0_bot : ∀ r : ℤ, r ≠ 0 → V.hodgePiece r = ⊥ := fun r hr ↦ by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact hneg_bot r hlt
    · rw [Submodule.eq_bot_iff]
      intro z hz
      have hmem : complexificationConj V.carrier z ∈ V.hodgePiece ((0 : ℕ) - r) :=
        V.hodgeSymmetry r z hz
      have hbot : V.hodgePiece ((0 : ℕ) - r) = ⊥ := hneg_bot _ (by omega)
      rw [hbot, Submodule.mem_bot] at hmem
      have hinv := congrArg (complexificationConj V.carrier) hmem
      rw [complexificationConj_involutive, map_zero] at hinv
      exact hinv
  change complexificationMap V.carrier u ∈ V.hodgePiece (0 : ℤ)
  let z := complexificationMap V.carrier u
  change z ∈ V.hodgePiece (0 : ℤ)
  have hsum := (DirectSum.sum_support_decompose V.hodgePiece z).symm
  have hother0 : ∀ r : ℤ, r ≠ 0 → (DirectSum.decompose V.hodgePiece z r :
      Complexification V.carrier) = 0 := fun r hr ↦ by
    have hmem : (DirectSum.decompose V.hodgePiece z r : Complexification V.carrier) ∈
        (⊥ : Submodule ℂ (Complexification V.carrier)) :=
      hne0_bot r hr ▸ (DirectSum.decompose V.hodgePiece z r).prop
    exact (Submodule.mem_bot ℂ).mp hmem
  by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose V.hodgePiece z).support
  · have hzeq : z = (DirectSum.decompose V.hodgePiece z (0 : ℤ) : Complexification V.carrier) := by
      conv_lhs => rw [hsum]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · intro r _ hr; exact hother0 r hr
      · intro hnot; exact (hnot h0).elim
    rw [hzeq]; exact (DirectSum.decompose V.hodgePiece z (0 : ℤ)).prop
  · have hz0 : z = 0 := by
      conv_lhs => rw [hsum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : r ≠ 0 := fun h ↦ h0 (h ▸ hr)
      exact hother0 r hne
    rw [hz0]; exact Submodule.zero_mem _

/-- Private helper: on an irreducible smooth projective `X`, every `u ∈ H^0(X, ℚ)` is a rational
multiple of `1_X = rationalSingularCupUnit`. -/
private lemma dda_cohomZero_eq_smul_cupUnit_of_irreducible {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecX] [IrreducibleSpace X]
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 0) :
    ∃ c : ℚ, u = c • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) := by
  have _ : ConnectedSpace (ComplexPoints toSpecX) :=
    irreducible_smoothProjective_connectedSpace d toSpecX
  obtain ⟨z, hz⟩ := satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecX u
    (dda_mem_hodgeClasses_zero u)
  let f : X → RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 0 := fun η ↦
    if hη : Order.coheight η = (0 : ℕ∞) then
      (z.val η) • irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecX) η hη
    else 0
  have hu_span : finsum f ∈
      Submodule.span ℚ {rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))} := by
    by_cases hfin : (Function.support f).Finite
    · rw [finsum_eq_sum f hfin]
      refine Submodule.sum_mem _ fun η _ ↦ ?_
      dsimp only [f]
      split_ifs with hη
      · rw [irreducibleCycleClass_zero_eq_cupUnit_of_connected η hη]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.zero_mem _
    · rw [finsum_of_infinite_support hfin]; exact Submodule.zero_mem _
  have hfz : finsum f = u := hz
  rw [hfz] at hu_span
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_span
  exact ⟨c, hc.symm⟩

/-- Private helper: canonical identification between `smoothProjective_rationalPoincarePairing` and
`smoothProjective_canonicalTraceTop` on `X × X` in middle degree `4m`. -/
private lemma dda_prodPairing_eq_traceTop {X : Scheme.{u}} {m : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (Γ u : RationalSingularCohomology
      (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))) :
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      Γ (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m)) u) =
    smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX)
      (cohomCast (by omega : 2 * (2 * m) + 2 * (2 * m) = 2 * (2 * m + 2 * m))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX)))
          (2 * (2 * m)) (2 * (2 * m)) Γ u)) := by
  change smoothProjective_canonicalTraceTop (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) _ = _
  congr 1; rw [dda_cup_cohomCast_right, cohomCast_comp]

/-- **ODD-DIMENSIONAL PRIMITIVE HODGE–RIEMANN POSITIVITY
(`oddDim_primitiveHodge_lefschetzPairing_pos`)**:
On **EVERY** smooth complex projective `(2n - 1)`-fold `Y / Spec ℂ` (`n ≥ 1`) with projective
embedding `eY`, every nonzero primitive `(n - 1, n - 1)` Hodge class
`η ∈ P^{2n - 2}(Y, eY) ∩ Hdg^{n - 1}(Y)` satisfies the strict Hodge–Riemann sign:
`0 < (-1)^{n - 1} * traceTop_Y(η ⌣ L_{eY}(η))`! -/
theorem oddDim_primitiveHodge_lefschetzPairing_pos {Y : Scheme.{u}} {n : ℕ} (hn : 1 ≤ n)
    {toSpecY : Y ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * n - 1) toSpecY]
    [IsProjectiveOverSpecC toSpecY] (eY : ProjectiveEmbedding toSpecY)
    {η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1))}
    (hprim : η ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * n - 1) eY
      (by omega : 2 * (n - 1) ≤ 2 * n - 1))
    (hhdg : η ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n - 1)
      (toSpecC := toSpecY) (n - 1)).hodgeClasses)
    (hne : η ≠ 0) :
    0 < (-1 : ℚ) ^ (n - 1) *
      smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
        (cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
            (2 * (n - 1)) (2 * (n - 1) + 2) η
            (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η))) := by
  have hk : 2 * (n - 1) ≤ 2 * n - 1 := by omega
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := 2 * n - 1) eY hk
  let Vp := W.toPureHodgeStructure
  let P_prim : Polarization Vp := smoothProjective_primitivePolarization (d := 2 * n - 1) eY hk
  let x : Vp.carrier := ⟨η, hprim⟩
  let u : Complexification Vp.carrier := complexificationMap Vp.carrier x
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hx0 : x = 0 :=
      complexificationMap_injective (V := Vp.carrier) (hu0.trans (map_zero _).symm)
    exact hne (congrArg Subtype.val hx0)
  have hu_mem : u ∈ Vp.hodgePiece ((n - 1 : ℕ) : ℤ) := by
    change LinearMap.baseChange ℂ W.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] x) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := 2 * n - 1) (toSpecC := toSpecY)
        (2 * (n - 1))).hodgePiece ((n - 1 : ℕ) : ℤ)
    rw [LinearMap.baseChange_tmul]
    exact hhdg
  have hweil : Vp.weilOperator u = u := by
    rw [Vp.weilOperator_apply_of_mem hu_mem]
    have hexp : 2 * ((n - 1 : ℕ) : ℤ) - ((2 * (n - 1) : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hexp, zpow_zero, one_smul]
  have hconj : complexificationConj Vp.carrier u = u := by
    change complexificationConj Vp.carrier ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x
    simp [complexificationConj]
  have hpos_real : 0 < (complexifyBilinForm P_prim.form (Vp.weilOperator u)
      (complexificationConj Vp.carrier u)).re :=
    P_prim.hodgeRiemann_pos u hu_ne
  rw [hweil, hconj] at hpos_real
  have hcf_eq : complexifyBilinForm P_prim.form u u = ((P_prim.form x x : ℚ) : ℂ) := by
    change complexifyBilinForm P_prim.form ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [complexifyBilinForm_tmul]; simp
  rw [hcf_eq] at hpos_real
  have hre : (((P_prim.form x x : ℚ) : ℂ)).re = (P_prim.form x x : ℝ) := by simp
  rw [hre] at hpos_real
  have hpos_q : 0 < P_prim.form x x := Rat.cast_pos.mp hpos_real
  have hform_eq : P_prim.form x x =
      (-1 : ℚ) ^ (n - 1) *
        smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
          (cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
              (2 * (n - 1)) (2 * (n - 1) + 2) η
              (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η))) := by
    change (-1 : ℚ) ^ (2 * (n - 1) * (2 * (n - 1) - 1) / 2) *
        smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
          (cohomCast (by omega : 2 * (n - 1) +
              (2 * (n - 1) + 2 * (2 * n - 1 - 2 * (n - 1))) = 2 * (2 * n - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1))
              (2 * (n - 1) + 2 * (2 * n - 1 - 2 * (n - 1))) η
              (eY.canonicalLefschetzPowGeneral (2 * (n - 1)) (2 * n - 1 - 2 * (n - 1)) η))) = _
    rw [dda_neg_one_pow_two_mul_pred_div_two (n - 1)]
    congr 1
    have hL1 : ∀ {r : ℕ} (hr : r = 1),
        cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2 * r) = 2 * (2 * n - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1))
              (2 * (n - 1) + 2 * r) η (eY.canonicalLefschetzPowGeneral (2 * (n - 1)) r η)) =
          cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1))
              (2 * (n - 1) + 2) η (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η)) := by
      rintro _ rfl; rfl
    exact congrArg (smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY))
      (hL1 (by omega : 2 * n - 1 - 2 * (n - 1) = 1))
  rwa [← hform_eq]

/-- **Divisor Self-Intersection Predicate (`HasDivisorSelfIntersection`)**:
Clean geometric hypothesis encoding the classical self-intersection formula
`i_Y^*((i_Y)_* η) = η ⌣ i_Y^*([Y])` in degree `2n` for a smooth hypersurface `i_Y : Y → M`
(where `[Y] := (i_Y)_*(1_Y) ∈ H^2(M, ℚ)` is the divisor class). No custom axiom is introduced! -/
def HasDivisorSelfIntersection {Y M : Scheme.{u}} (n : ℕ) (hn : 1 ≤ n)
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecM : M ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * n - 1) toSpecY] [SmoothOfRelativeDimension (2 * n) toSpecM]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecM]
    (i_Y : Y ⟶ M) (hi_Y : i_Y ≫ toSpecM = toSpecY) : Prop :=
  ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1)),
    smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y (2 * n)
      (smoothProjective_gysinPushforward (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
        (by omega : 2 * (n - 1) ≤ 2 * (2 * n - 1))
        (by omega : 2 * n ≤ 2 * (2 * n)) (by omega) η) =
    cohomCast (by omega : 2 * (n - 1) + 2 = 2 * n)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1)) 2 η
        (smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y 2
          (smoothProjective_gysinPushforward (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
            (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * n)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))))))

/-- **UNIVERSAL HODGE–RIEMANN SIGN-OBSTRUCTION VANISHING THEOREM
(`smoothHypersurface_kills_primitiveHodge_of_ampleClass`)**:
On **EVERY** smooth projective `2n`-fold `M` (`n ≥ 1`), let `i_Y : Y^{2n-1} ⟶ M` be a smooth
projective hypersurface of ample class `[Y] = k • H_M` (`k > 0`) equipped with the restricted
polarization `eY.hyperplaneClass = i_Y^*(eM.hyperplaneClass)` and divisor self-intersection.
Then **EVERY** primitive middle Hodge class `γ ∈ P^{2n}(M, eM) ∩ Hdg^n(M)` vanishes upon
restriction to `Y`:
$$i_Y^*(\gamma) \;=\; 0 \quad \text{in } H^{2n}(Y, \mathbb{Q})!$$
Proof: Pure 6-line Hodge–Riemann sign contradiction `(-1)^n = -(-1)^{n-1}` between `M^{2n}` and
`Y^{2n - 1}` — requiring **NO** Lefschetz Hyperplane Theorem! -/
theorem smoothHypersurface_kills_primitiveHodge_of_ampleClass {Y M : Scheme.{u}} {n : ℕ}
    (hn : 1 ≤ n) {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecM : M ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * n - 1) toSpecY] [SmoothOfRelativeDimension (2 * n) toSpecM]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecM]
    (eM : ProjectiveEmbedding toSpecM) (eY : ProjectiveEmbedding toSpecY)
    (i_Y : Y ⟶ M) (hi_Y : i_Y ≫ toSpecM = toSpecY)
    (hRestr : eY.hyperplaneClass =
      smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y 2 eM.hyperplaneClass)
    (k : ℚ) (hk : 0 < k)
    (hClass : smoothProjective_gysinPushforward (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * n)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) =
      k • eM.hyperplaneClass)
    (hSelfInt : HasDivisorSelfIntersection n hn i_Y hi_Y)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecM)) (2 * n)}
    (hγ_prim : γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * n) eM (le_rfl))
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n)
      (toSpecC := toSpecM) n).hodgeClasses) :
    smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y (2 * n) γ = 0 := by
  let β := smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y (2 * n) γ
  have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n - 1)
      (toSpecC := toSpecY) n).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y n hγ_hdg
  -- Step 1: Hard Lefschetz on `Hdg^{n - 1}(Y) ≃ Hdg^n(Y)` lifts `β = i_Y^* γ` to `η ∈ Hdg^{n - 1}`!
  have hbij := smoothProjective_hardLefschetz_hodgeClasses_bijective (d := 2 * n - 1) eY
    (p := n - 1) (by omega)
  have hsub_n : 2 * n - 1 - (n - 1) = n := by omega
  have hβ_hdg' : cohomCast (by omega : 2 * n = 2 * (2 * n - 1 - (n - 1))) β ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n - 1) (toSpecC := toSpecY)
        (2 * n - 1 - (n - 1))).hodgeClasses := by
    have haux : ∀ {a : ℕ} (ha : a = n)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * n)),
        u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n - 1)
          (toSpecC := toSpecY) n).hodgeClasses →
        cohomCast (by omega : 2 * n = 2 * a) u ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n - 1)
            (toSpecC := toSpecY) a).hodgeClasses := by
      rintro _ rfl u hu; exact hu
    exact haux hsub_n β hβ_hdg
  obtain ⟨⟨η, hη_hdg⟩, hη_eq_sub⟩ := hbij.2 ⟨_, hβ_hdg'⟩
  -- Unpack `L_{eY}(η) = cohomCast (2*n = 2*(n-1)+2) β`:
  have hLη_eq : eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η =
      cohomCast (by omega : 2 * n = 2 * (n - 1) + 2) β := by
    have hv := congrArg Subtype.val hη_eq_sub
    have hpow1 : ∀ {r : ℕ} (hr : r = 1),
        cohomCast (by omega : 2 * ((n - 1) + r) = 2 * (2 * n - 1 - (n - 1)))
          (eY.canonicalLefschetzPow (n - 1) r η) =
        cohomCast (by omega : 2 * (n - 1) + 2 = 2 * (2 * n - 1 - (n - 1)))
          (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η) := by
      rintro _ rfl
      change cohomCast (by omega : 2 * ((n - 1) + 1) = 2 * (2 * n - 1 - (n - 1)))
        (cohomCast (by omega : 2 * (n - 1) + 2 = 2 * ((n - 1) + 1))
          (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η)) = _
      rw [cohomCast_comp]
    have hv' : cohomCast (by omega : 2 * (n - 1) + 2 = 2 * (2 * n - 1 - (n - 1)))
        (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η) =
        cohomCast (by omega : 2 * n = 2 * (2 * n - 1 - (n - 1))) β := by
      change cohomCast (by omega : 2 * ((n - 1) + (2 * n - 1 - 2 * (n - 1))) =
          2 * (2 * n - 1 - (n - 1)))
        (eY.canonicalLefschetzPow (n - 1) (2 * n - 1 - 2 * (n - 1)) η) = _ at hv
      rwa [hpow1 (by omega : 2 * n - 1 - 2 * (n - 1) = 1)] at hv
    have hb := congrArg (cohomCast (by omega : 2 * (2 * n - 1 - (n - 1)) = 2 * (n - 1) + 2)) hv'
    rw [cohomCast_comp, cohomCast_comp] at hb
    exact hb
  -- Step 2: `L_M γ = 0` forces `L_Y^2 η = 0`, so `η ∈ P^{2(n - 1)}(Y, eY)`!
  have hLγ0 : eM.canonicalLefschetzOpGeneral (2 * n) γ = 0 := by
    have h1 : ∀ {r : ℕ} (hr : r = 1),
        eM.canonicalLefschetzPowGeneral (2 * n) r γ = 0 →
        eM.canonicalLefschetzOpGeneral (2 * n) γ = 0 := by
      rintro _ rfl h; exact h
    exact h1 (by omega : 2 * n - 2 * n + 1 = 1) hγ_prim
  have hη_prim : η ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * n - 1) eY
      (by omega : 2 * (n - 1) ≤ 2 * n - 1) := by
    have hL2 : ∀ {r : ℕ} (hr : r = 2),
        eY.canonicalLefschetzOpGeneral (2 * (n - 1) + 2)
          (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η) = 0 →
        eY.canonicalLefschetzPowGeneral (2 * (n - 1)) r η = 0 := by
      rintro _ rfl h; exact h
    apply hL2 (by omega : 2 * n - 1 - 2 * (n - 1) + 1 = 2)
    rw [hLη_eq]
    change rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
      (2 * (n - 1) + 2) 2 (cohomCast (by omega : 2 * n = 2 * (n - 1) + 2) β)
      eY.hyperplaneClass = 0
    rw [dda_cup_cohomCast_left, hRestr]
    dsimp only [β]
    rw [← smoothProjective_pullback_cup (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y (2 * n) 2 γ
      eM.hyperplaneClass]
    change cohomCast _ (smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
      (2 * n + 2) (eM.canonicalLefschetzOpGeneral (2 * n) γ)) = 0
    rw [hLγ0, map_zero, map_zero]
  -- Step 3: Push forward `Γ := (i_Y)_* η ∈ P^{2n}(M, eM) ∩ Hdg^n(M)`!
  let Γ := smoothProjective_gysinPushforward (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
    (by omega : 2 * (n - 1) ≤ 2 * (2 * n - 1)) (by omega : 2 * n ≤ 2 * (2 * n)) (by omega) η
  have hΓ_hdg : Γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * n)
      (toSpecC := toSpecM) n).hodgeClasses :=
    smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2 * n - 1) (d₂ := 2 * n)
      (p₁ := n - 1) (p₂ := n) i_Y hi_Y (by omega) (by omega) (by omega) hη_hdg
  have hΓ_prim : Γ ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * n) eM (le_rfl) := by
    have hL1 : ∀ {r : ℕ} (hr : r = 1),
        eM.canonicalLefschetzOpGeneral (2 * n) Γ = 0 →
        eM.canonicalLefschetzPowGeneral (2 * n) r Γ = 0 := by
      rintro _ rfl h; exact h
    apply hL1 (by omega : 2 * n - 2 * n + 1 = 1)
    change rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecM)) (2 * n) 2 Γ
      eM.hyperplaneClass = 0
    have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * n - 1) (d₂ := 2 * n)
      (k₁ := 2 * (n - 1)) (k₂ := 2 * n) (m := 2) i_Y hi_Y
      (by omega) (by omega) (by omega) η eM.hyperplaneClass
    rw [← hproj]
    have hcup_eq : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) (2 * (n - 1)) 2 η
        (smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y 2 eM.hyperplaneClass) =
        cohomCast (by omega : 2 * n = 2 * (n - 1) + 2) β := by
      rw [← hRestr]; exact hLη_eq
    rw [hcup_eq]
    have hproj2 := smoothProjective_gysinPushforward_projection (d₁ := 2 * n - 1) (d₂ := 2 * n)
      (k₁ := 0) (k₂ := 2) (m := 2 * n) i_Y hi_Y
      (by omega) (by omega) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) γ
    rw [hClass] at hproj2
    have h1l : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * n)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) β =
        cohomCast (by omega : 2 * n = 0 + 2 * n) β := by
      have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecY)) (2 * n) β
      have hb := congrArg (cohomCast (by omega : 2 * n = 0 + 2 * n)) h0
      rw [cohomCast_comp] at hb; exact hb
    rw [show smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y (2 * n) γ = β
      from rfl, h1l] at hproj2
    have hcomm := smoothProjective_cup_comm (d := 2 * n) (toSpecC := toSpecM) eM.hyperplaneClass γ
    have hev : Even (2 * (2 * n)) := ⟨2 * n, by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    have hRHS0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecM)) 2 (2 * n)
        (k • eM.hyperplaneClass) γ = 0 := by
      rw [map_smul, LinearMap.smul_apply, ← hcomm]
      change k • cohomCast (by omega : 2 * n + 2 = 2 + 2 * n)
        (eM.canonicalLefschetzOpGeneral (2 * n) γ) = 0
      rw [hLγ0, map_zero, smul_zero]
    rw [hRHS0] at hproj2
    have hcast_g := dda_gysin_cohomCast (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
      (by omega : 0 + 2 * n = 2 * (n - 1) + 2) (by omega : 2 + 2 * n = 2 * n + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (cohomCast (by omega : 2 * n = 0 + 2 * n) β)
    rw [cohomCast_comp] at hcast_g
    rw [hcast_g, hproj2, map_zero]
  -- Step 4: Compare `⟨Γ, Γ⟩_M` with `k * ∫_Y (η ⌣ L_Y η)` via Gysin adjunction + self-intersection!
  have hpair_eq : smoothProjective_middlePairing (m := n) (toSpecX := toSpecM) Γ Γ =
      k * smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
        (cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
            (2 * (n - 1)) (2 * (n - 1) + 2) η
            (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η))) := by
    have hadj := smoothProjective_gysinPushforward_pairing (d₁ := 2 * n - 1) (d₂ := 2 * n)
      (k₁ := 2 * (n - 1)) (k₂ := 2 * n) i_Y hi_Y
      (by omega) (by omega) (by omega) η (cohomCast (by omega : 2 * n = 2 * (2 * n) - 2 * n) Γ)
    have hL_eq : smoothProjective_rationalPoincarePairing (d := 2 * n) (toSpecC := toSpecM)
        (by omega : 2 * n ≤ 2 * (2 * n)) Γ
        (cohomCast (by omega : 2 * n = 2 * (2 * n) - 2 * n) Γ) =
        smoothProjective_middlePairing (m := n) (toSpecX := toSpecM) Γ Γ := by
      change smoothProjective_canonicalTraceTop (d := 2 * n) (toSpecC := toSpecM) _ =
        smoothProjective_canonicalTraceTop (d := 2 * n) (toSpecC := toSpecM) _
      congr 1; rw [dda_cup_cohomCast_right, cohomCast_comp]
    rw [hL_eq] at hadj
    rw [hadj]
    have hpb_Γ : smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
        (2 * (2 * n) - 2 * n) (cohomCast (by omega : 2 * n = 2 * (2 * n) - 2 * n) Γ) =
        cohomCast (by omega : 2 * (n - 1) + 2 = 2 * (2 * n) - 2 * n)
          (k • eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η) := by
      rw [dda_pullback_cohomCast, hSelfInt η, hClass, map_smul, ← hRestr,
        map_smul, cohomCast_comp]
      rfl
    have hcast_r : cohomCast (by omega : 2 * (2 * n) - 2 * n = 2 * (2 * n - 1) - 2 * (n - 1))
        (smoothProjective_pullback (d₁ := 2 * n - 1) (d₂ := 2 * n) i_Y hi_Y
          (2 * (2 * n) - 2 * n) (cohomCast (by omega : 2 * n = 2 * (2 * n) - 2 * n) Γ)) =
        cohomCast (by omega : 2 * (n - 1) + 2 = 2 * (2 * n - 1) - 2 * (n - 1))
          (k • eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η) := by
      rw [hpb_Γ, cohomCast_comp]
    change smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY) _ = _
    rw [hcast_r, dda_cup_cohomCast_right, cohomCast_comp, map_smul, map_smul, map_smul, smul_eq_mul]
  -- Step 5: Opposite Hodge–Riemann signs force `η = 0`, hence `β = 0`!
  have hη0 : η = 0 := by
    by_contra hη_ne
    have hpos_Y := oddDim_primitiveHodge_lefschetzPairing_pos hn eY hη_prim hη_hdg hη_ne
    have hnonneg_M : 0 ≤ (-1 : ℚ) ^ n *
        smoothProjective_middlePairing (m := n) (toSpecX := toSpecM) Γ Γ := by
      by_cases hΓ0 : Γ = 0
      · rw [hΓ0, map_zero, mul_zero]
      · exact (primitive_hodgeClasses_poincareSelfPairing_pos (m := n) eM hΓ_prim hΓ_hdg hΓ0).le
    rw [hpair_eq] at hnonneg_M
    have hsign : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq]
      rw [pow_succ]; ring
    have hneg_M : (-1 : ℚ) ^ n *
        (k * smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
          (cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
              (2 * (n - 1)) (2 * (n - 1) + 2) η
              (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η)))) < 0 := by
      rw [hsign]
      have hmul : 0 < k * ((-1 : ℚ) ^ (n - 1) *
          smoothProjective_canonicalTraceTop (d := 2 * n - 1) (toSpecC := toSpecY)
            (cohomCast (by omega : 2 * (n - 1) + (2 * (n - 1) + 2) = 2 * (2 * n - 1))
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY))
                (2 * (n - 1)) (2 * (n - 1) + 2) η
                (eY.canonicalLefschetzOpGeneral (2 * (n - 1)) η)))) := mul_pos hk hpos_Y
      linarith
    exact not_lt_of_ge hnonneg_M hneg_M
  have hcast_β : cohomCast (by omega : 2 * n = 2 * (n - 1) + 2) β = 0 := by
    rw [← hLη_eq, hη0, map_zero]
  have hb0 := congrArg (cohomCast (by omega : 2 * (n - 1) + 2 = 2 * n)) hcast_β
  rw [cohomCast_comp, map_zero] at hb0
  exact hb0

/-- **FORCED SINGULARITY OF EVERY AMPLE DIAGONAL-CONTAINING HYPERSURFACE
(`no_smooth_ample_hypersurface_contains_diagonal_of_primitiveHodge`)**:
If `X^{2m}` (`m ≥ 1`) carries ANY nonzero primitive middle Hodge class
`α ∈ P^{2m}(X, eX) ∩ Hdg^m(X)` (in particular, ANY nonzero phantom class `α ∈ Phantom_{2m}(X)`!),
then **NO** smooth projective hypersurface `i_Z : Z^{4m - 1} ⟶ X × X` of positive product-ample
class `[Z] = k • H_{prod}` (`k > 0`) with restricted polarization and divisor self-intersection
can **EVER** contain the diagonal `Δ_X` (`j_Δ ≫ i_Z = Δ_X`)!
Equivalently, every hypersurface `Z ∈ |k H_{prod} ⊗ ℐ_{Δ_X}|` is **FORCED TO BE SINGULAR**,
and any smooth divisor `Z ⊃ Δ_X` (e.g. `μ^{-1}(Θ)` on an Abelian 4-fold) **MUST** have a
non-product class `[Z] ∉ ℚ_{>0} • H_{prod}`! -/
theorem no_smooth_ample_hypersurface_contains_diagonal_of_primitiveHodge {X Z : Scheme.{u}}
    {m : ℕ} (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (eZ : ProjectiveEmbedding toSpecZ)
    (hProd : IsProductPolarization m eX eXX)
    (i_Z : Z ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hi_Z : i_Z ≫ fiberProdToSpecC toSpecX toSpecX = toSpecZ)
    (j_Δ : X ⟶ Z) (hj_Δ : j_Δ ≫ i_Z = fiberProdDiag toSpecX)
    (hRestr : letI := prodSmoothOfEvenDim m toSpecX
      eZ.hyperplaneClass =
        smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z hi_Z 2
          eXX.hyperplaneClass)
    (k : ℚ) (hk : 0 < k)
    (hClass : letI := prodSmoothOfEvenDim m toSpecX
      smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z hi_Z
          (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) =
        k • eXX.hyperplaneClass)
    (hSelfInt : letI := prodSmoothOfEvenDim m toSpecX
      HasDivisorSelfIntersection (2 * m) (by omega) i_Z hi_Z)
    {α : primitiveMiddleHodgeSubspace (m := m) eX} (hα_ne : α ≠ 0) :
    False := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  have hZ_ne := (diagonalContainingHypersurface_detects_selfLift_and_forces_defect hm eX eXX hProd
    i_Z hi_Z j_Δ hj_Δ hα_ne).1
  obtain ⟨hmem, _⟩ := phantom_selfExternalProd_not_phantom_on_product hm eX eXX hProd hα_ne
  have hZ_zero := smoothHypersurface_kills_primitiveHodge_of_ampleClass (n := 2 * m) (by omega)
    eXX eZ i_Z hi_Z hRestr k hk hClass hSelfInt hmem.1 hmem.2
  exact hZ_ne hZ_zero

end ForcedSingularityOfDiagonalHypersurface

-- === BÖLÜM 2: Bl_{Δ_X}(X × X) Patlatması, Kesin Dönüşüm (Z̃) ve Düğüm Kaybolan Sınıfı ===

section BlowupStrictTransformAndVanishingClass

/-- **Diagonal Blow-Up & Smooth Strict-Transform Data (`DiagonalBlowupStrictTransformData`)**:
Faithful, zero-axiom geometric packaging of:
- the blow-up `σ : M̃^{4m} ⟶ X × X` along `Δ_X`,
- the exceptional divisor `ι_E : E^{4m - 1} ⟶ M̃` with bundle projection `π_E : E ⟶ X`
  (`ι_E ≫ σ = π_E ≫ Δ_X`),
- an exceptional nodal fiber `j_F : F^{2m - 1} ⟶ E` (`F ≅ ℙ(T_{x_0} X)`) representing the fiber
  class `π_E^*([pt_X])` (so `π_E^*(u) = (traceTop_X u) • (j_F)_*(1_F)` for every top class
  `u ∈ H^{4m}(X, ℚ)`),
- a smooth strict transform `i_Z̃ : Z̃^{4m - 1} ⟶ M̃` of class `[Z̃] = k • σ^* H_{prod} - [E_Δ]`
  containing the nodal fiber `F` (`j_{F, Z̃} ≫ i_Z̃ = j_F ≫ ι_E`)! -/
structure DiagonalBlowupStrictTransformData {X : Scheme.{u}} (m : ℕ)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)) where
  M_tilde : Scheme.{u}
  toSpecM : M_tilde ⟶ SpecComplex.{u}
  [smM : SmoothOfRelativeDimension (2 * (2 * m)) toSpecM]
  [prM : IsProjectiveOverSpecC toSpecM]
  σ : M_tilde ⟶ fiberProdSpecComplex toSpecX toSpecX
  σ_comm : σ ≫ fiberProdToSpecC toSpecX toSpecX = toSpecM
  E : Scheme.{u}
  toSpecE : E ⟶ SpecComplex.{u}
  [smE : SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecE]
  [prE : IsProjectiveOverSpecC toSpecE]
  ι_E : E ⟶ M_tilde
  ι_E_comm : ι_E ≫ toSpecM = toSpecE
  π_E : E ⟶ X
  π_E_comm : π_E ≫ toSpecX = toSpecE
  blowup_square : ι_E ≫ σ = π_E ≫ fiberProdDiag toSpecX
  F : Scheme.{u}
  toSpecF : F ⟶ SpecComplex.{u}
  [smF : SmoothOfRelativeDimension (2 * m - 1) toSpecF]
  [prF : IsProjectiveOverSpecC toSpecF]
  j_F : F ⟶ E
  j_F_comm : j_F ≫ toSpecE = toSpecF
  /-- Top-class pullback along `π_E : ℙ(T_X) ⟶ X` is `traceTop_X(u) • [F]_E`! -/
  fiber_pullback_top : ∀ (hm : 1 ≤ m)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (2 * m))),
    smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) π_E π_E_comm
        (2 * (2 * m)) u =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) u •
        smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1) j_F j_F_comm
          (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecF)))
  Z_tilde : Scheme.{u}
  toSpecZ : Z_tilde ⟶ SpecComplex.{u}
  [smZ : SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecZ]
  [prZ : IsProjectiveOverSpecC toSpecZ]
  i_Z : Z_tilde ⟶ M_tilde
  i_Z_comm : i_Z ≫ toSpecM = toSpecZ
  j_FZ : F ⟶ Z_tilde
  j_FZ_comm : j_FZ ≫ toSpecZ = toSpecF
  /-- The exceptional fiber `F = ℙ(T_{x_0} X)` over a node lies inside the strict transform `Z̃`! -/
  fiber_in_Z : j_FZ ≫ i_Z = j_F ≫ ι_E
  /-- Degree `k` of the strict transform class `[Z̃] = k • σ^* H_{prod} - [E_Δ]`. -/
  k_deg : ℚ
  strictTransform_class : ∀ (hm : 1 ≤ m),
    letI := prodSmoothOfEvenDim m toSpecX
    smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) i_Z i_Z_comm
        (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) =
      k_deg • smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) σ σ_comm 2
          eXX.hyperplaneClass -
        smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) ι_E ι_E_comm
          (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecE)))

attribute [instance] DiagonalBlowupStrictTransformData.smM DiagonalBlowupStrictTransformData.prM
  DiagonalBlowupStrictTransformData.smE DiagonalBlowupStrictTransformData.prE
  DiagonalBlowupStrictTransformData.smF DiagonalBlowupStrictTransformData.prF
  DiagonalBlowupStrictTransformData.smZ DiagonalBlowupStrictTransformData.prZ

/-- Ambient class `[F]_{M̃} ∈ H^{4m + 2}(M̃, ℚ)` of the nodal exceptional fiber `F ⊂ E_Δ ⊂ M̃`. -/
def DiagonalBlowupStrictTransformData.fiberClassAmbient {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)}
    (B : DiagonalBlowupStrictTransformData m eXX) :
    RationalSingularCohomology (TopCat.of (ComplexPoints B.toSpecM)) (2 * (2 * m) + 2) :=
  smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m)) (B.j_F ≫ B.ι_E)
    (by rw [Category.assoc, B.ι_E_comm, B.j_F_comm])
    (Nat.zero_le _) (by omega : 2 * (2 * m) + 2 ≤ 2 * (2 * (2 * m))) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecF)))

/-- Strict-transform class `[F]_{Z̃} ∈ H^{4m}(Z̃, ℚ)` of the nodal fiber `F ⊂ Z̃`. -/
def DiagonalBlowupStrictTransformData.fiberClassInZ {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)}
    (B : DiagonalBlowupStrictTransformData m eXX) :
    RationalSingularCohomology (TopCat.of (ComplexPoints B.toSpecZ)) (2 * (2 * m)) :=
  smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1) B.j_FZ B.j_FZ_comm
    (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1)) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecF)))

/-- **EXACT EXCEPTIONAL-DIVISOR CUP IDENTITY ON `Bl_{Δ_X}(X × X)`
(`blowup_exceptional_selfLift_pushforward_eq_fiber`)**:
For **EVERY** `α ∈ H^{2m}(X, ℚ)` (`m ≥ 1`), the cup product of `[E_Δ]` with the blow-up lift
`σ^*(α ⊠ α)` equals **EXACTLY** `⟨α, α⟩_X` times the nodal fiber class `[F]_{M̃}`:
$$[E_\Delta] \smile \sigma^*(\alpha \boxtimes \alpha)
  \;=\; \langle \alpha, \alpha \rangle_X \cdot [F]_{\widetilde{M}}
  \quad \text{in } H^{4m + 2}(\widetilde{M}, \mathbb{Q})!$$ -/
theorem blowup_exceptional_selfLift_pushforward_eq_fiber {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)}
    (B : DiagonalBlowupStrictTransformData m eXX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    letI := prodSmoothOfEvenDim m toSpecX
    let γ := smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
      (2 * (2 * m)) (externalProdClass toSpecX α α)
    cohomCast (by omega : 2 + 2 * (2 * m) = 2 * (2 * m) + 2)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints B.toSpecM)) 2 (2 * (2 * m))
        (smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.ι_E
          B.ι_E_comm (Nat.zero_le _) (by omega : 2 ≤ 2 * (2 * (2 * m))) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecE))))
        γ) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α α •
        B.fiberClassAmbient hm := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  intro γ
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * (2 * m) - 1)
    (d₂ := 2 * (2 * m)) (k₁ := 0) (k₂ := 2) (m := 2 * (2 * m)) B.ι_E B.ι_E_comm
    (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecE))) γ
  rw [← hproj]
  have h1l : rationalSingularCupProduct (TopCat.of (ComplexPoints B.toSpecE)) 0 (2 * (2 * m))
      (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecE)))
      (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.ι_E B.ι_E_comm
        (2 * (2 * m)) γ) =
      cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m))
        (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.ι_E B.ι_E_comm
          (2 * (2 * m)) γ) := by
    have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints B.toSpecE))
      (2 * (2 * m)) (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m))
        B.ι_E B.ι_E_comm (2 * (2 * m)) γ)
    have hb := congrArg (cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m))) h0
    rw [cohomCast_comp] at hb; exact hb
  rw [h1l]
  -- Compute `ι_E^* γ = ι_E^*(σ^*(α ⊠ α)) = π_E^*(Δ_X^*(α ⊠ α)) = π_E^*(α ⌣ α)`!
  have hpb_eq : smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.ι_E
      B.ι_E_comm (2 * (2 * m)) γ =
      smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) B.π_E B.π_E_comm
        (2 * (2 * m)) (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * m) (2 * m) α α)) := by
    dsimp only [γ]
    rw [← smoothProjective_pullback_comp (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m))
        (d₃ := 2 * (2 * m)) B.ι_E B.ι_E_comm B.σ B.σ_comm
        (by rw [Category.assoc, B.σ_comm, B.ι_E_comm]) (2 * (2 * m)),
      smoothProjective_pullback_congr B.blowup_square (by rw [Category.assoc, B.σ_comm, B.ι_E_comm])
        (by rw [Category.assoc, fiberProdDiag_comm, B.π_E_comm]) (2 * (2 * m)),
      smoothProjective_pullback_comp (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m) (d₃ := 2 * (2 * m))
        B.π_E B.π_E_comm (fiberProdDiag toSpecX) (fiberProdDiag_comm toSpecX)
        (by rw [Category.assoc, fiberProdDiag_comm, B.π_E_comm]) (2 * (2 * m))]
    have hdiag_d : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂)
        [SmoothOfRelativeDimension d₁ (fiberProdToSpecC toSpecX toSpecX)]
        [SmoothOfRelativeDimension d₂ (fiberProdToSpecC toSpecX toSpecX)]
        (z : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecX))) (2 * (2 * m))),
        smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₁) (fiberProdDiag toSpecX)
            (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z =
          smoothProjective_pullback (d₁ := 2 * m) (d₂ := d₂) (fiberProdDiag toSpecX)
            (fiberProdDiag_comm toSpecX) (2 * (2 * m)) z := by
      rintro _ _ rfl _ _ z; rfl
    rw [hdiag_d (by omega : 2 * (2 * m) = 2 * m + 2 * m), fiberProdDiag_pullback_externalProd]
  rw [hpb_eq, B.fiber_pullback_top hm]
  set u_E := smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) α α)) •
    smoothProjective_gysinPushforward (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1) B.j_F B.j_F_comm
      (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecF)))
  have hcast := dda_gysin_cohomCast (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.ι_E B.ι_E_comm
    (by omega : 0 + 2 * (2 * m) = 2 * (2 * m)) (by omega : 2 + 2 * (2 * m) = 2 * (2 * m) + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m)) u_E)
  rw [cohomCast_comp, dda_cohomCast_self] at hcast
  rw [← hcast]
  dsimp only [u_E]
  rw [map_smul,
    ← smoothProjective_gysinPushforward_comp (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1)
      (d₃ := 2 * (2 * m)) (k₁ := 0) (k₂ := 2 * (2 * m)) (k₃ := 2 * (2 * m) + 2)
      B.j_F B.j_F_comm B.ι_E B.ι_E_comm
      (by rw [Category.assoc, B.ι_E_comm, B.j_F_comm])
      (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega)]
  rfl

/-- **EXACT STRICT-TRANSFORM PUSHFORWARD FORMULA
(`strictTransform_pushforward_pullback_selfLift_eq_neg_fiber`)**:
For **EVERY** primitive middle cohomology class `α ∈ P^{2m}(X, eX)` (`m ≥ 1`), the Gysin
pushforward of `i_Z̃^*(σ^*(α ⊠ α))` from the smooth strict transform `Z̃ ⊂ Bl_{Δ_X}(X × X)`
equals **EXACTLY** minus `⟨α, α⟩_X` times the nodal fiber class `[F]_{M̃}`:
$$(i_{\widetilde{Z}})_*\bigl(i_{\widetilde{Z}}^*(\sigma^*(\alpha \boxtimes \alpha))\bigr)
  \;=\; -\langle \alpha, \alpha \rangle_X \cdot [F]_{\widetilde{M}}
  \quad \text{in } H^{4m + 2}(\widetilde{M}, \mathbb{Q})!$$
This pinpoints the EXACT role of the `-[E_Δ]` blow-up subtraction in bypassing Bölüm 1! -/
theorem strictTransform_pushforward_pullback_selfLift_eq_neg_fiber {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (hProd : IsProductPolarization m eX eXX)
    (B : DiagonalBlowupStrictTransformData m eXX)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)}
    (hα_prim : α ∈ smoothProjective_rationalPrimitiveSubspace (d := 2 * m) eX (le_rfl)) :
    letI := prodSmoothOfEvenDim m toSpecX
    let γ := smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
      (2 * (2 * m)) (externalProdClass toSpecX α α)
    smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
      (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1))
      (by omega : 2 * (2 * m) + 2 ≤ 2 * (2 * (2 * m))) (by omega)
      (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
        (2 * (2 * m)) γ) =
      -(smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α α •
        B.fiberClassAmbient hm) := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  intro γ
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := 2 * (2 * m) - 1)
    (d₂ := 2 * (2 * m)) (k₁ := 0) (k₂ := 2) (m := 2 * (2 * m)) B.i_Z B.i_Z_comm
    (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecZ))) γ
  have h1l : rationalSingularCupProduct (TopCat.of (ComplexPoints B.toSpecZ)) 0 (2 * (2 * m))
      (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecZ)))
      (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
        (2 * (2 * m)) γ) =
      cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m))
        (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
          (2 * (2 * m)) γ) := by
    have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints B.toSpecZ))
      (2 * (2 * m)) (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m))
        B.i_Z B.i_Z_comm (2 * (2 * m)) γ)
    have hb := congrArg (cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m))) h0
    rw [cohomCast_comp] at hb; exact hb
  rw [h1l] at hproj
  have hcast := dda_gysin_cohomCast (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
    (by omega : 0 + 2 * (2 * m) = 2 * (2 * m)) (by omega : 2 + 2 * (2 * m) = 2 * (2 * m) + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (cohomCast (by omega : 2 * (2 * m) = 0 + 2 * (2 * m))
      (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
        (2 * (2 * m)) γ))
  rw [cohomCast_comp, dda_cohomCast_self] at hcast
  rw [hcast, hproj, B.strictTransform_class hm, map_sub, LinearMap.sub_apply, map_sub]
  -- First term `k • σ^*(H_{prod}) ⌣ σ^*(α ⊠ α) = 0` because `α ⊠ α` is primitive on `X × X`!
  have hprim_prod := externalProd_mem_primitive_of_primitive eX eXX hProd hα_prim hα_prim
  have hL0 : eXX.canonicalLefschetzOpGeneral (2 * (2 * m)) (externalProdClass toSpecX α α) = 0 := by
    have h1 : ∀ {r : ℕ} (hr : r = 1),
        eXX.canonicalLefschetzPowGeneral (2 * (2 * m)) r (externalProdClass toSpecX α α) = 0 →
        eXX.canonicalLefschetzOpGeneral (2 * (2 * m)) (externalProdClass toSpecX α α) = 0 := by
      rintro _ rfl h; exact h
    exact h1 (by omega : 2 * m + 2 * m - 2 * (2 * m) + 1 = 1) hprim_prod
  have hterm1 : cohomCast (by omega : 2 + 2 * (2 * m) = 2 * (2 * m) + 2)
      (rationalSingularCupProduct (TopCat.of (ComplexPoints B.toSpecM)) 2 (2 * (2 * m))
        (B.k_deg • smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m))
          B.σ B.σ_comm 2 eXX.hyperplaneClass) γ) = 0 := by
    rw [map_smul, LinearMap.smul_apply, map_smul]
    dsimp only [γ]
    rw [← smoothProjective_pullback_cup (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
      2 (2 * (2 * m)) eXX.hyperplaneClass (externalProdClass toSpecX α α)]
    have hcomm := smoothProjective_cup_comm (d := 2 * (2 * m))
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) eXX.hyperplaneClass
      (externalProdClass toSpecX α α)
    have hev : Even (2 * (2 * (2 * m))) := ⟨2 * (2 * m), by ring⟩
    rw [hev.neg_one_pow, one_smul] at hcomm
    rw [← hcomm, dda_pullback_cohomCast]
    change B.k_deg • cohomCast _ (cohomCast _ (smoothProjective_pullback (d₁ := 2 * (2 * m))
      (d₂ := 2 * (2 * m)) B.σ B.σ_comm (2 * (2 * m) + 2)
      (eXX.canonicalLefschetzOpGeneral (2 * (2 * m)) (externalProdClass toSpecX α α)))) = 0
    rw [hL0, map_zero, map_zero, map_zero, smul_zero]
  rw [hterm1, zero_sub, blowup_exceptional_selfLift_pushforward_eq_fiber hm B α]

/-- **NODAL VANISHING CLASS ON THE STRICT TRANSFORM (`strictTransformVanishingClass`)**:
$$\theta_{\widetilde{Z}}(\alpha)
  \;:=\; i_{\widetilde{Z}}^*(\sigma^*(\alpha \boxtimes \alpha))
       + \langle \alpha, \alpha \rangle_X \cdot [F]_{\widetilde{Z}}
  \;\in\; H^{4m}(\widetilde{Z}, \mathbb{Q}).$$ -/
def strictTransformVanishingClass {X : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    {eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX)}
    (B : DiagonalBlowupStrictTransformData m eXX)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    RationalSingularCohomology (TopCat.of (ComplexPoints B.toSpecZ)) (2 * (2 * m)) :=
  letI := prodSmoothOfEvenDim m toSpecX
  smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
    (2 * (2 * m))
    (smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
      (2 * (2 * m)) (externalProdClass toSpecX α α)) +
  smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α α • B.fiberClassInZ hm

/-- **EXACT KERNEL & DETECTION THEOREM FOR THE STRICT-TRANSFORM VANISHING CLASS
(`strictTransform_vanishingClass_mem_hodge_and_ker_pushforward`)**:
For **EVERY** nonzero primitive middle Hodge class `α ∈ P^{2m}(X, eX) ∩ Hdg^m(X)` (`m ≥ 1`):
1. `θ_{Z̃}(α)` is a genuine Hodge class in `Hdg^{2m}(Z̃)`,
2. `(i_{Z̃})_*(θ_{Z̃}(α)) = 0` in `H^{4m + 2}(M̃, ℚ)` (exact vanishing-cycle kernel!), AND
3. Whenever `[F]_{M̃} ≠ 0`, `i_{Z̃}^*(σ^*(α ⊠ α)) ≠ 0` (the smooth strict transform `Z̃` ALWAYS
   detects `σ^*(α ⊠ α)`!). -/
theorem strictTransform_vanishingClass_mem_hodge_and_ker_pushforward {X : Scheme.{u}} {m : ℕ}
    (hm : 1 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (eXX : ProjectiveEmbedding (fiberProdToSpecC toSpecX toSpecX))
    (hProd : IsProductPolarization m eX eXX)
    (B : DiagonalBlowupStrictTransformData m eXX)
    {α : primitiveMiddleHodgeSubspace (m := m) eX} (hα_ne : α ≠ 0) :
    letI := prodSmoothOfEvenDim m toSpecX
    strictTransformVanishingClass hm B α.val ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * (2 * m) - 1)
        (toSpecC := B.toSpecZ) (2 * m)).hodgeClasses ∧
    smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
      (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1))
      (by omega : 2 * (2 * m) + 2 ≤ 2 * (2 * (2 * m))) (by omega)
      (strictTransformVanishingClass hm B α.val) = 0 ∧
    (B.fiberClassAmbient hm ≠ 0 →
      smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z B.i_Z_comm
        (2 * (2 * m))
        (smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
          (2 * (2 * m)) (externalProdClass toSpecX α.val α.val)) ≠ 0) := by
  let _ : SmoothOfRelativeDimension (2 * (2 * m)) (fiberProdToSpecC toSpecX toSpecX) :=
    prodSmoothOfEvenDim m toSpecX
  have h1_hdg : smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m)) B.i_Z
      B.i_Z_comm (2 * (2 * m))
      (smoothProjective_pullback (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m)) B.σ B.σ_comm
        (2 * (2 * m)) (externalProdClass toSpecX α.val α.val)) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * (2 * m) - 1)
        (toSpecC := B.toSpecZ) (2 * m)).hodgeClasses := by
    obtain ⟨hmem, _⟩ := phantom_selfExternalProd_not_phantom_on_product hm eX eXX hProd hα_ne
    exact smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m))
      B.i_Z B.i_Z_comm (2 * m)
      (smoothProjective_pullback_mem_hodgeClasses (d₁ := 2 * (2 * m)) (d₂ := 2 * (2 * m))
        B.σ B.σ_comm (2 * m) hmem.2)
  have hunit_hdg : rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecF)) ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m - 1) (toSpecC := B.toSpecF)
        0).hodgeClasses :=
    dda_mem_hodgeClasses_zero (rationalSingularCupUnit (TopCat.of (ComplexPoints B.toSpecF)))
  have hF_hdg : B.fiberClassInZ hm ∈
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * (2 * m) - 1)
        (toSpecC := B.toSpecZ) (2 * m)).hodgeClasses :=
    smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1)
      (p₁ := 0) (p₂ := 2 * m) B.j_FZ B.j_FZ_comm (Nat.zero_le _) (by omega) (by omega) hunit_hdg
  have hpush_F : smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * (2 * m))
      B.i_Z B.i_Z_comm (by omega : 2 * (2 * m) ≤ 2 * (2 * (2 * m) - 1))
      (by omega : 2 * (2 * m) + 2 ≤ 2 * (2 * (2 * m))) (by omega) (B.fiberClassInZ hm) =
      B.fiberClassAmbient hm := by
    dsimp only [DiagonalBlowupStrictTransformData.fiberClassInZ,
      DiagonalBlowupStrictTransformData.fiberClassAmbient]
    rw [← smoothProjective_gysinPushforward_comp (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m) - 1)
      (d₃ := 2 * (2 * m)) B.j_FZ B.j_FZ_comm B.i_Z B.i_Z_comm
      (by rw [Category.assoc, B.i_Z_comm, B.j_FZ_comm])
      (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega)]
    exact congrFun (congrArg DFunLike.coe (smoothProjective_gysinPushforward_congr
      (d₁ := 2 * m - 1) (d₂ := 2 * (2 * m)) B.fiber_in_Z
      (by rw [Category.assoc, B.i_Z_comm, B.j_FZ_comm])
      (by rw [Category.assoc, B.ι_E_comm, B.j_F_comm])
      (Nat.zero_le _) (by omega : 2 * (2 * m) + 2 ≤ 2 * (2 * (2 * m))) (by omega))) _
  have hpush_main := strictTransform_pushforward_pullback_selfLift_eq_neg_fiber hm eX eXX hProd B
    α.prop.1
  dsimp only at hpush_main
  refine ⟨Submodule.add_mem _ h1_hdg (Submodule.smul_mem _ _ hF_hdg), ?_, fun hF_ne hpb0 ↦ ?_⟩
  · dsimp only [strictTransformVanishingClass]
    rw [map_add, map_smul, hpush_main, hpush_F, neg_add_cancel]
  · rw [hpb0, map_zero] at hpush_main
    have hsmul0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val •
        B.fiberClassAmbient hm = 0 := neg_eq_zero.mp hpush_main.symm
    have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val ≠ 0 :=
      fun h0 ↦ hα_ne (Subtype.ext ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX
        α.prop.1 α.prop.2).mpr h0))
    exact hF_ne ((smul_eq_zero.mp hsmul0).resolve_left hself_ne)

end BlowupStrictTransformAndVanishingClass

-- === BÖLÜM 3: Geometrik Cins (p_g = 0) Körlüğü ve Kalıntı Bağlantı (Residual Linkage) ===

section ResidualLinkageAndGeometricGenusBarrier

/-- **DOMINANT PULLBACK INJECTIVITY ON EVERY HODGE PIECE
(`dominant_pullback_injective_on_hodgePiece`)**:
For **EVERY** dominant morphism `f : W^d ⟶ X^d` between smooth projective `d`-folds
(`f_*(1_W) = deg • 1_X` with `deg ≠ 0`), **EVERY** degree `k ≤ 2d`, and **EVERY** `r : ℤ`,
the complexified pullback `f^*_ℂ` is **INJECTIVE** on `H^{r, k - r}(X)` (in particular,
`H^{d, 0}(X) ↪ H^{d, 0}(W)` is injective)! -/
theorem dominant_pullback_injective_on_hodgePiece {W X : Scheme.{u}} {d : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (f : W ⟶ X) (hf : f ≫ toSpecX = toSpecW) (deg : ℚ) (hdeg_ne : deg ≠ 0)
    (hdeg : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)))
    (k : ℕ) (hk : k ≤ 2 * d) :
    Function.Injective
      (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k)) := by
  have hcomp : (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf hk hk rfl).comp
      (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k) = deg • LinearMap.id := by
    apply LinearMap.ext; intro u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hproj := smoothProjective_gysinPushforward_projection (d₁ := d) (d₂ := d)
      (k₁ := 0) (k₂ := 0) (m := k) f hf (by omega) (by omega) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) u
    rw [hdeg] at hproj
    have h1W : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecW)) 0 k
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k u) =
        cohomCast (by omega : k = 0 + k)
          (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k u) := by
      have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecW)) k
        (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k u)
      have hb := congrArg (cohomCast (by omega : k = 0 + k)) h0
      rw [cohomCast_comp] at hb; exact hb
    have h1X : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 k
        (deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) u =
        cohomCast (by omega : k = 0 + k) (deg • u) := by
      have h0 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecX)) k u
      have hb := congrArg (cohomCast (by omega : k = 0 + k)) h0
      rw [cohomCast_comp, dda_cohomCast_self] at hb
      rw [map_smul, LinearMap.smul_apply, hb, map_smul]
    rw [h1W, h1X] at hproj
    have hcg := dda_gysin_cohomCast (d₁ := d) (d₂ := d) f hf
      (by omega : 0 + k = k) (by omega : 0 + k = k)
      (by omega) hk (by omega) hk (by omega) rfl
      (cohomCast (by omega : k = 0 + k) (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k u))
    rw [cohomCast_comp, dda_cohomCast_self] at hcg
    rw [hcg, hproj, cohomCast_comp, dda_cohomCast_self]
  intro x y hxy
  have hpush : LinearMap.baseChange ℂ
      (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf hk hk rfl)
      (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k) x) =
      LinearMap.baseChange ℂ
      (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf hk hk rfl)
      (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf k) y) :=
    congrArg _ hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    hcomp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at hpush
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hpush
  have hsub : deg • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hpush
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hdeg_ne)

/-- **NO DOMINANT MORPHISM FROM `H^{d, 0}(W) = 0` TO `H^{d, 0}(X) ≠ 0`
(`degree_eq_zero_of_topHolomorphic_eq_bot`)**:
If `H^{d, 0}(X) ≠ ⊥` and `H^{d, 0}(W) = ⊥` (e.g. `W` is Fano, uniruled, rationally connected, or
has geometric genus `p_g(W) = 0`), then **EVERY** morphism `f : W^d ⟶ X^d` with
`f_*(1_W) = deg • 1_X` MUST have `deg = 0`! -/
theorem degree_eq_zero_of_topHolomorphic_eq_bot {W X : Scheme.{u}} {d : ℕ}
    {toSpecW : W ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecW] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecW] [IsProjectiveOverSpecC toSpecX]
    (hX_top : (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecX)
      d).hodgePiece (d : ℤ) ≠ ⊥)
    (hW_top : (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecW)
      d).hodgePiece (d : ℤ) = ⊥)
    (f : W ⟶ X) (hf : f ≫ toSpecX = toSpecW) (deg : ℚ)
    (hdeg : smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hf
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) :
    deg = 0 := by
  by_contra hdeg_ne
  obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX_top
  have hpb_mem := smoothProjective_pullback_mem_hodgePiece (d₁ := d) (d₂ := d) f hf d (d : ℤ)
    ω hω_mem
  rw [hW_top] at hpb_mem
  have hpb0 : LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d) (d₂ := d) f hf d) ω = 0 :=
    (Submodule.mem_bot ℂ).mp hpb_mem
  have hinj := dominant_pullback_injective_on_hodgePiece f hf deg hdeg_ne hdeg d (by omega)
  exact hω_ne (hinj (hpb0.trans (map_zero _).symm))

/-- **`p_g = 0` / RATIONALLY-CONNECTED CORRESPONDENCE BLINDNESS TO PHANTOMS
(`correspondence_blind_to_phantom_of_topHolomorphic_eq_bot`)**:
On **EVERY** irreducible smooth projective `2m`-fold `X` (`m ≥ 2`) with `H^{2m, 0}(X) ≠ 0`,
**EVERY** smooth projective `2m`-fold correspondence `g : W^{2m} ⟶ X × X` with `H^{2m, 0}(W) = 0`
(Fano, uniruled, rationally connected, or `p_g(W) = 0`) is **100% BLIND** to `α ⊠ α` for every
phantom class `α ∈ Phantom_{2m}(X, eX)`:
$$\langle g_*(1_W), \; \alpha \boxtimes \alpha \rangle_{X \times X} \;=\; 0!$$ -/
theorem correspondence_blind_to_phantom_of_topHolomorphic_eq_bot {X W : Scheme.{u}} {m : ℕ}
    (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * m) toSpecW] [IsProjectiveOverSpecC toSpecW]
    [IrreducibleSpace X] [IrreducibleSpace W]
    (eX : ProjectiveEmbedding toSpecX) (eW : ProjectiveEmbedding toSpecW)
    (hX_top : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥)
    (hW_top : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecW)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) = ⊥)
    (g : W ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hg : g ≫ fiberProdToSpecC toSpecX toSpecX = toSpecW)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) :
    smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m))
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g hg
        (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val)) = 0 := by
  obtain ⟨d₁, hd₁⟩ := dda_cohomZero_eq_smul_cupUnit_of_irreducible (d := 2 * m) (toSpecX := toSpecX)
    (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
      (g ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg])
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW))))
  have hd₁_zero : d₁ = 0 :=
    degree_eq_zero_of_topHolomorphic_eq_bot hX_top hW_top (g ≫ fiberProdFst toSpecX toSpecX)
      (by rw [Category.assoc, fiberProdFst_comm, hg]) d₁ hd₁
  rw [hd₁_zero, zero_smul] at hd₁
  exact phantom_selfLift_ortho_nonDominant_correspondence hm eX eW g hg (Or.inl hd₁) hα

/-- **RESIDUAL LINKAGE TO THE DIAGONAL — FORCED HIGH-GENUS DOUBLY-DOMINANT COMPONENT
(`residualLinkage_sum_detects_phantom_and_forces_highGenus_component`)**:
Suppose a weighted sum of smooth `2m`-fold correspondences `g_i : W_i^{2m} ⟶ X × X` (`i ∈ I`)
is **residually linked** to the diagonal modulo split correspondences:
$$[\Delta_X] + \sum_{i \in I} c_i \, (g_i)_*(1_{W_i})
  \;\in\; \mathrm{LeftCorr}_{< 2m} \;\sqcup\; \mathrm{RightCorr}_{< 2m}$$
(for example, a complete intersection `Z_1 ∩ … ∩ Z_{2m} = Δ_X ∪ ⋃ W_i` of class `c • H_{prod}^{2m}`,
since `H_{prod}^{2m}` is split!).
Then for **EVERY** nonzero phantom class `α ∈ Phantom_{2m}(X, eX)` (`m ≥ 2`):
1. The residual sum pairs nontrivially against `α ⊠ α` with exact value
   `∑_{i ∈ I} c_i ⟨(g_i)_*(1_{W_i}), α ⊠ α⟩_{X × X} = -⟨α, α⟩_X ≠ 0`,
2. There **MUST** exist a component `i ∈ I` that is **DOUBLY DOMINANT** (`d₁ ≠ 0` AND `d₂ ≠ 0`),
   AND
3. Whenever `H^{2m, 0}(X) ≠ 0`, that detecting component `W_i` **MUST** carry nonzero top
   holomorphic forms: `H^{2m, 0}(W_i) ≠ ⊥` (NO `p_g = 0` / rationally-connected component can
   carry the residual detection)! -/
theorem residualLinkage_sum_detects_phantom_and_forces_highGenus_component
    {X : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m) {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [IrreducibleSpace X] (eX : ProjectiveEmbedding toSpecX)
    {ι : Type*} (I : Finset ι)
    (W : ι → Scheme.{u}) (toSpecW : ∀ i, W i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension (2 * m) (toSpecW i)]
    [∀ i, IsProjectiveOverSpecC (toSpecW i)]
    [∀ i, IrreducibleSpace (W i)]
    (eW : ∀ i, ProjectiveEmbedding (toSpecW i))
    (g : ∀ i, W i ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hg : ∀ i, g i ≫ fiberProdToSpecC toSpecX toSpecX = toSpecW i)
    (c : ι → ℚ)
    (hLink : diagonalClass (d := 2 * m) toSpecX +
        ∑ i ∈ I, c i • smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
          (g i) (hg i) (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))) ∈
        leftLowerDimCorrSubmodule (d := 2 * m) toSpecX ⊔
          rightLowerDimCorrSubmodule (d := 2 * m) toSpecX)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX) (hα_ne : α ≠ 0) :
    (∑ i ∈ I, c i * smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
          (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val)) =
      -smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val) ∧
    ∃ i ∈ I,
      (∃ d₁ d₂ : ℚ, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
          (g i ≫ fiberProdFst toSpecX toSpecX)
          (by rw [Category.assoc, fiberProdFst_comm, hg i])
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))) =
          d₁ • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) ∧
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
          (g i ≫ fiberProdSnd toSpecX toSpecX)
          (by rw [Category.assoc, fiberProdSnd_comm, hg i])
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))) =
          d₂ • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) ∧
      ((smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
          (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥ →
        (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecW i)
          (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥) := by
  have hortho_tr := phantom_selfExternalProd_ortho_left_sup_right eX hα hLink
  have hortho : smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
      (diagonalClass (d := 2 * m) toSpecX +
        ∑ i ∈ I, c i • smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m)
          (g i) (hg i) (Nat.zero_le _) (by omega) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val)) = 0 := by
    rw [dda_prodPairing_eq_traceTop]; exact hortho_tr
  rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply] at hortho
  have hdiag_pair : smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
      (diagonalClass (d := 2 * m) toSpecX)
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val)) =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val := by
    rw [dda_prodPairing_eq_traceTop]
    have h1 := correspondence_pairing_externalProd_eq (m := m) (toSpecX := toSpecX)
      (diagonalClass (d := 2 * m) toSpecX) α.val α.val
    rw [diagonalClass_correspondenceAction_eq_id (d := 2 * m) (toSpecX := toSpecX) (k := 2 * m)
      (by omega)] at h1
    exact h1
  have hsum_eq : ∑ i ∈ I, c i * smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
          (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val)) =
      -smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val := by
    have hsum_rw : (∑ i ∈ I,
        smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
          (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
          (c i • smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
            (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
          (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
            (externalProdClass toSpecX α.val α.val))) =
        ∑ i ∈ I, c i * smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
          (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
          (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
            (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
            (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
          (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
            (externalProdClass toSpecX α.val α.val)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hdiag_pair, hsum_rw] at hortho
    exact eq_neg_of_add_eq_zero_right hortho
  refine ⟨hsum_eq, ?_⟩
  have hself_ne : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α.val α.val ≠ 0 :=
    fun h0 ↦ hα_ne (Subtype.ext ((primitive_hodgeClasses_eq_zero_iff_selfPairing (m := m) eX
      α.prop.1 α.prop.2).mpr h0))
  have hsum_ne : ∑ i ∈ I, c i * smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
          (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val)) ≠ 0 := by
    rw [hsum_eq]; exact neg_ne_zero.mpr hself_ne
  obtain ⟨i, hiI, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hpair_ne : smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) (g i) (hg i)
        (Nat.zero_le _) (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α.val α.val)) ≠ 0 :=
    right_ne_zero_of_mul hterm_ne
  obtain ⟨d₁, hdeg₁⟩ := dda_cohomZero_eq_smul_cupUnit_of_irreducible (d := 2 * m)
    (toSpecX := toSpecX)
    (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
      (g i ≫ fiberProdFst toSpecX toSpecX) (by rw [Category.assoc, fiberProdFst_comm, hg i])
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
  obtain ⟨d₂, hdeg₂⟩ := dda_cohomZero_eq_smul_cupUnit_of_irreducible (d := 2 * m)
    (toSpecX := toSpecX)
    (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m)
      (g i ≫ fiberProdSnd toSpecX toSpecX) (by rw [Category.assoc, fiberProdSnd_comm, hg i])
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
  have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ hpair_ne <|
    phantom_selfLift_ortho_nonDominant_correspondence hm eX (eW i) (g i) (hg i)
      (Or.inl (by rw [hdeg₁, h0, zero_smul])) hα
  have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ hpair_ne <|
    phantom_selfLift_ortho_nonDominant_correspondence hm eX (eW i) (g i) (hg i)
      (Or.inr (by rw [hdeg₂, h0, zero_smul])) hα
  refine ⟨i, hiI, ⟨d₁, d₂, hd₁_ne, hd₂_ne, hdeg₁, hdeg₂⟩, fun hX_top hW_top ↦ ?_⟩
  exact hpair_ne (correspondence_blind_to_phantom_of_topHolomorphic_eq_bot hm eX (eW i) hX_top
    hW_top (g i) (hg i) hα)

end ResidualLinkageAndGeometricGenusBarrier

-- === BÖLÜM 4: Kusur Sınıfından Karşılık Çıkarımı ve Birleşik X × X Kapanış Köprüsü ===

section DefectToCorrespondenceBridge

/-- **HYPERSURFACE DEFECT TO DETECTING SELF-CORRESPONDENCE BRIDGE
(`hypersurface_defect_yields_detecting_correspondence`)**:
For **EVERY** smooth projective `(4m - 1)`-fold morphism `i_Z : Z̃^{4m - 1} ⟶ X × X` (such as
the strict transform `Z̃ ↪ Bl_{Δ_X}(X × X) → X × X`, a resolution of a nodal hypersurface
`Z ⊃ Δ_X`, or a smooth non-product divisor `Z = μ^{-1}(Θ) ⊂ A × A`) and **EVERY** Hodge class
`D ∈ Hdg^{2m - 1}(Z̃)` detecting `i_Z^*(α ⊠ α)`:
its Gysin pushforward `Γ_D := (i_Z)_*(D)` is a middle Hodge self-correspondence in
`Hdg^{2m}(X × X)` satisfying **EXACTLY**:
$$\langle (\Gamma_D)_*(\alpha), \; \alpha \rangle_X
  \;=\; \langle D, \; i_Z^*(\alpha \boxtimes \alpha) \rangle_{\widetilde{Z}} \;\neq\; 0!$$
This feeds any Branch-A defect class directly into the Phase 31–32 correspondence / idempotent
engine on `X`! -/
theorem hypersurface_defect_yields_detecting_correspondence {X Z : Scheme.{u}} {m : ℕ} (hm : 1 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    (i_Z : Z ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hi_Z : i_Z ≫ fiberProdToSpecC toSpecX toSpecX = toSpecZ)
    (D : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (2 * m - 1)))
    (hD_hdg : D ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * (2 * m) - 1)
      (toSpecC := toSpecZ) (2 * m - 1)).hodgeClasses)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m)) :
    let Γ_D := smoothProjective_gysinPushforward (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m)
      i_Z hi_Z (by omega : 2 * (2 * m - 1) ≤ 2 * (2 * (2 * m) - 1))
      (by omega : 2 * (2 * m) ≤ 2 * (2 * m + 2 * m)) (by omega) D
    Γ_D ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 2 * m + 2 * m)
      (toSpecC := fiberProdToSpecC toSpecX toSpecX) (2 * m)).hodgeClasses ∧
    smoothProjective_middlePairing (m := m) (toSpecX := toSpecX)
        (correspondenceAction (d := 2 * m) (toSpecX := toSpecX) (by omega) Γ_D α) α =
      smoothProjective_rationalPoincarePairing (d := 2 * (2 * m) - 1) (toSpecC := toSpecZ)
        (by omega : 2 * (2 * m - 1) ≤ 2 * (2 * (2 * m) - 1)) D
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * (2 * m) - 1) - 2 * (2 * m - 1))
          (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m) i_Z hi_Z
            (2 * (2 * m)) (externalProdClass toSpecX α α))) := by
  intro Γ_D
  refine ⟨?_, ?_⟩
  · exact smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := 2 * (2 * m) - 1)
      (d₂ := 2 * m + 2 * m) (p₁ := 2 * m - 1) (p₂ := 2 * m) i_Z hi_Z
      (by omega) (by omega) (by omega) hD_hdg
  · rw [← correspondence_pairing_externalProd_eq (m := m) (toSpecX := toSpecX) Γ_D α α,
      ← dda_prodPairing_eq_traceTop]
    have hadj := smoothProjective_gysinPushforward_pairing (d₁ := 2 * (2 * m) - 1)
      (d₂ := 2 * m + 2 * m) (k₁ := 2 * (2 * m - 1)) (k₂ := 2 * (2 * m)) i_Z hi_Z
      (by omega) (by omega) (by omega) D
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
        (externalProdClass toSpecX α α))
    rw [hadj]
    congr 1
    rw [dda_pullback_cohomCast, cohomCast_comp]

/-- **UNIFIED BRANCH-A VANISHING CRITERION ON `Z̃ → X × X`
(`phantom_eq_zero_of_detecting_defect_in_lowGenus_or_nonDominant`)**:
Suppose a phantom class `α ∈ Phantom_{2m}(X, eX)` (`m ≥ 2`, `H^{2m, 0}(X) ≠ 0`) is tested on a
smooth `(4m - 1)`-fold `i_Z : Z̃ ⟶ X × X` whose pullback `i_Z^*(α ⊠ α)` is detected by a class
`D ∈ Hdg^{2m - 1}(Z̃)`. If `D` is a linear combination of cycles pushed forward from smooth
`2m`-folds `h_i : W_i^{2m} ⟶ Z̃` each of which is EITHER:
- **non-dominant on a factor** (`(h_i ≫ i_Z ≫ pr₁)_*(1_{W_i}) = 0` or `pr₂` degree `= 0`), OR
- **low geometric genus** (`H^{2m, 0}(W_i) = ⊥`),
then `⟨D, i_Z^*(α ⊠ α)⟩_{Z̃} = 0` (contradicting detection — forcing `α = 0` whenever `i_Z^*(α ⊠ α)`
can only be detected by such classes)! -/
theorem phantom_eq_zero_of_detecting_defect_in_lowGenus_or_nonDominant
    {X Z : Scheme.{u}} {m : ℕ} (hm : 2 ≤ m)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecZ : Z ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m) toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension (2 * (2 * m) - 1) toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [IrreducibleSpace X]
    (eX : ProjectiveEmbedding toSpecX)
    (hX_top : (smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecX)
      (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) ≠ ⊥)
    (i_Z : Z ⟶ fiberProdSpecComplex toSpecX toSpecX)
    (hi_Z : i_Z ≫ fiberProdToSpecC toSpecX toSpecX = toSpecZ)
    {α : primitiveMiddleHodgeSubspace (m := m) eX}
    (hα : α ∈ primitivePhantomSubspace (m := m) eX)
    (D : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (2 * m - 1)))
    (hDet : smoothProjective_rationalPoincarePairing (d := 2 * (2 * m) - 1) (toSpecC := toSpecZ)
      (by omega : 2 * (2 * m - 1) ≤ 2 * (2 * (2 * m) - 1)) D
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * (2 * m) - 1) - 2 * (2 * m - 1))
        (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m) i_Z hi_Z
          (2 * (2 * m)) (externalProdClass toSpecX α.val α.val))) ≠ 0)
    {ι : Type*} (I : Finset ι)
    (W : ι → Scheme.{u}) (toSpecW : ∀ i, W i ⟶ SpecComplex.{u})
    [∀ i, SmoothOfRelativeDimension (2 * m) (toSpecW i)]
    [∀ i, IsProjectiveOverSpecC (toSpecW i)]
    [∀ i, IrreducibleSpace (W i)]
    (eW : ∀ i, ProjectiveEmbedding (toSpecW i))
    (h : ∀ i, W i ⟶ Z) (hh : ∀ i, h i ≫ toSpecZ = toSpecW i) (c : ι → ℚ)
    (hD_span : D = ∑ i ∈ I, c i • smoothProjective_gysinPushforward (d₁ := 2 * m)
      (d₂ := 2 * (2 * m) - 1) (h i) (hh i) (Nat.zero_le _)
      (by omega : 2 * (2 * m - 1) ≤ 2 * (2 * (2 * m) - 1)) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
    (hBlind : ∀ i ∈ I,
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) (toSpecY := toSpecX)
          (h i ≫ i_Z ≫ fiberProdFst toSpecX toSpecX)
          (by rw [Category.assoc, Category.assoc, fiberProdFst_comm, hi_Z, hh i])
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))) = 0) ∨
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m) (toSpecY := toSpecX)
          (h i ≫ i_Z ≫ fiberProdSnd toSpecX toSpecX)
          (by rw [Category.assoc, Category.assoc, fiberProdSnd_comm, hi_Z, hh i])
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))) = 0) ∨
      ((smoothProjective_canonicalPureHodgeStructure (d := 2 * m) (toSpecC := toSpecW i)
          (2 * m)).hodgePiece ((2 * m : ℕ) : ℤ) = ⊥)) :
    α = 0 := by
  exfalso
  apply hDet
  rw [hD_span, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hiI ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  suffices h0 : smoothProjective_rationalPoincarePairing (d := 2 * (2 * m) - 1)
      (toSpecC := toSpecZ) (by omega)
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * (2 * m) - 1) (h i) (hh i)
        (Nat.zero_le _) (by omega) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * (2 * m) - 1) - 2 * (2 * m - 1))
        (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m) i_Z hi_Z
          (2 * (2 * m)) (externalProdClass toSpecX α.val α.val))) = 0 by
    rw [h0, mul_zero]
  let g_i := h i ≫ i_Z
  have hg_i : g_i ≫ fiberProdToSpecC toSpecX toSpecX = toSpecW i := by
    rw [Category.assoc, hi_Z, hh i]
  -- Move the pairing from `Z̃` up to `X × X` via Gysin adjunction on `i_Z`!
  have hpush_eq : smoothProjective_rationalPoincarePairing (d := 2 * (2 * m) - 1)
      (toSpecC := toSpecZ) (by omega)
      (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * (2 * m) - 1) (h i) (hh i)
        (Nat.zero_le _) (by omega) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
      (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * (2 * m) - 1) - 2 * (2 * m - 1))
        (smoothProjective_pullback (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m) i_Z hi_Z
          (2 * (2 * m)) (externalProdClass toSpecX α.val α.val))) =
      smoothProjective_rationalPoincarePairing (d := 2 * m + 2 * m)
        (toSpecC := fiberProdToSpecC toSpecX toSpecX) (by omega)
        (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 2 * m) g_i hg_i
          (Nat.zero_le _) (by omega) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (toSpecW i)))))
        (cohomCast (by omega : 2 * (2 * m) = 2 * (2 * m + 2 * m) - 2 * (2 * m))
          (externalProdClass toSpecX α.val α.val)) := by
    symm
    dsimp only [g_i]
    rw [smoothProjective_gysinPushforward_comp (d₁ := 2 * m) (d₂ := 2 * (2 * m) - 1)
        (d₃ := 2 * m + 2 * m) (k₁ := 0) (k₂ := 2 * (2 * m - 1)) (k₃ := 2 * (2 * m))
        (h i) (hh i) i_Z hi_Z hg_i
        (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega),
      smoothProjective_gysinPushforward_pairing (d₁ := 2 * (2 * m) - 1) (d₂ := 2 * m + 2 * m)
        (k₁ := 2 * (2 * m - 1)) (k₂ := 2 * (2 * m)) i_Z hi_Z (by omega) (by omega) (by omega)]
    congr 1; rw [dda_pullback_cohomCast, cohomCast_comp]
  rw [hpush_eq]
  rcases hBlind i hiI with hdeg1 | hdeg2 | hW_top
  · refine phantom_selfLift_ortho_nonDominant_correspondence hm eX (eW i) g_i hg_i (Or.inl ?_) hα
    simpa only [g_i, Category.assoc] using hdeg1
  · refine phantom_selfLift_ortho_nonDominant_correspondence hm eX (eW i) g_i hg_i (Or.inr ?_) hα
    simpa only [g_i, Category.assoc] using hdeg2
  · exact correspondence_blind_to_phantom_of_topHolomorphic_eq_bot hm eX (eW i) hX_top hW_top
      g_i hg_i hα

end DefectToCorrespondenceBridge

end HodgeConjecture.Research
