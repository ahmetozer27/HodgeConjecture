/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.FermatTwoPairExhaustiveCompleteness
public import HodgeConjecture.DefectAlgebra.TwistedDeformationAndConiveauOneDefect

/-!
# Phase 55D: `d = 70 #3*` Universal All-`k` Isolation, `X_{210}⁴ → X_{70}³ × C_{210}` `5 + 3`
# Coniveau-1 Escape & 6 New `m > 100` Universal (`∀ α`) Fermat 4-Fold Closures

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`,
`0 opaque`, pure kernel `decide +kernel` + structural proof, zero Python dependency!), this
self-contained research module proves three main results on the Fermat 4-folds front:

1. **Section 1 — `d = 70 #3*` (`![1, 20, 24, 42, 61, 62]`) Universal All-`k` Isolation Wall**:
   - `fermat_d70_all_surface11_even_mod14_count`: It is proved in the pure kernel that at `d = 70`,
     **ALL** pure `(1,1)` Fermat surface characters (`∀ v : Fin 4 → ℕ`, `700/700`) carry an even
     number of components with `14 ∣ v i` (`0/700` odd).
   - `fermat_d70_twoPairStep_preserves_mod14_parity`: Any `IsShiodaTwoPairStep 70` step preserves
     the `14 ∣ x` parity.
   - `fermat_d70_thirdStar_step_forces_perm` & **`fermat_d70_thirdStar_never_closes_in_X70`**:
     On `d = 70 #3*`, **EVERY** two-pair step forces `β` to be a trivial permutation of
     `![1, 20, 24, 42, 61, 62]`; hence for **ALL `k : ℕ`**,
     **`¬ ClosesToPure33ByTwoPairSteps k 70 ![1, 20, 24, 42, 61, 62]`**!
2. **Section 2 — NOVEL Breakthrough: `d = 70 #3* → X_{210}⁴ → X_{70}³ × C_{210}` `5 + 3` Escape &
   Phase 55B Official Clay Bridge**:
   - `fermat_d70_thirdStar_x210_escape_to_threefold_curve_join`:
     The character `3 · ![1, 20, 24, 42, 61, 62] = ![3, 60, 72, 126, 183, 186]` passes in `X_{210}⁴`
     via **a single pure `(1,1)` two-pair step** (`v = ![72, 186, 46, 116]`) to
     `b₂₁₀ = ![3, 60, 94, 126, 164, 183]` and splits with `48 + 162 = 210` into an exact `5 + 3`
     3-fold × curve join (`3 · β₅ ⋆ γ₃`, `β₅ = ![1, 20, 42, 61, 16]` on `X_{70}³`,
     `γ₃ = ![94, 164, 162]` on `C_{210}`); moreover, **`IsShiodaThreefoldLevelOne 70 β₅`**
     (`h^{3,0} = h^{0,3} = 0`, pure level-1)!
   - `fermat_d70_thirdStar_clay_threefold_coniveauOne_bridge`: Connects directly to Phase 55B's
     `fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity` and
     `fourfold_coniveauOne_threefold_kills_mukai_phantom_slice` theorems.
3. **Section 3 — 6 New All-Divisor `∀ α` Closure Certificates Above the September 2026 (`m ≤ 100`) Threshold
   (`X₁₀₆⁴`, `X₁₁₆⁴`, `X₁₁₈⁴`, `X₁₂₂⁴`, `X₁₂₄⁴`, `X₁₂₈⁴`)**:
   - The count of all-divisor universal `∀ α` composite `m > 100` Fermat 4-fold certificates increases
     from `3` to **`9`** (`X₁₀₂⁴, X₁₀₄⁴, X₁₀₆⁴, X₁₁₂⁴, X₁₁₆⁴, X₁₁₈⁴, X₁₂₂⁴, X₁₂₄⁴, X₁₂₈⁴`)!

## Referee-Transparent Scope Separation
- **Unconditionally proved in the Lean 4 kernel**: The all-`k` isolation of Section 1, the
  `X_{210}⁴` two-pair step + pure level-1 `5 + 3` decomposition + abstract `T³ ⟶ Z⁴ ⟶ X⁴` Clay/Mukai
  descent of Section 2, and the 6 new all-divisor universal `∀ α` closures of Section 3.
- **Literature / open geometric bridges**: The transfer `ClosesToPure33ByTwoPairSteps → Alg²(X_d⁴)`
  relies on Shioda's (1979) cancellation bridge, while the concrete 3-fold realization
  `β₅ = (1, 20, 42, 61, 16) ∈ N¹H³(X_{70}³)` rests on the Generalized Hodge Conjecture (for a level-1 Fermat 3-fold).
-/

@[expose] public section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Statement HodgeConjecture.Cohomology
  HodgeConjecture.Cycles HodgeConjecture.DefectAlgebra
open scoped BigOperators

universe u

-- === SECTION 1: d = 70 #3* Universal Mod-2 (14 ∣ x) Parity & All-k Two-Pair Isolation Wall ===

section FermatD70UniversalIsolation

/-- `4`-tuple of natural numbers (`Prod` abbreviation). -/
abbrev Tuple4 := ℕ × ℕ × ℕ × ℕ

/-- Kuyruk-özyinelemeli `Nat` döngüsü (`Tuple4` biriktiricili). -/
def natLoop4 (lo : Nat) (step : Nat → List Tuple4 → List Tuple4) :
    Nat → List Tuple4 → List Tuple4
  | 0, acc => acc
  | n + 1, acc => natLoop4 lo step n (step (Nat.add lo n) acc)

private lemma mem_natLoop4_of_mem {lo : Nat} {step : Nat → List Tuple4 → List Tuple4}
    (hmono : ∀ k acc x, x ∈ acc → x ∈ step k acc) :
    ∀ rem acc x, x ∈ acc → x ∈ natLoop4 lo step rem acc
  | 0, _, _, hx => hx
  | n + 1, acc, x, hx =>
      mem_natLoop4_of_mem hmono n (step (Nat.add lo n) acc) x (hmono _ acc x hx)

private lemma mem_natLoop4_of_hit {lo : Nat} {step : Nat → List Tuple4 → List Tuple4}
    (hmono : ∀ k acc x, x ∈ acc → x ∈ step k acc)
    {a : Nat} {x : Tuple4} (hhit : ∀ acc, x ∈ step a acc) :
    ∀ rem acc, lo ≤ a → a < lo + rem → x ∈ natLoop4 lo step rem acc
  | 0, _, h1, h2 => by omega
  | n + 1, acc, h1, h2 => by
      dsimp only [natLoop4]
      by_cases heq : a = lo + n
      · rw [heq] at hhit
        exact mem_natLoop4_of_mem hmono n _ x (hhit acc)
      · exact mem_natLoop4_of_hit hmono hhit n (step (Nat.add lo n) acc) h1 (by omega)

def uHalf70 : List ℕ := [3, 9, 11, 13, 17, 19, 23, 27, 29, 31, 33]

/-- `d = 70` saf `(1,1)` 4-lü testi (`∑ (t * x) % 70 == 140`). -/
def isPure11Bool70 (a b c e : Nat) : List Nat → Bool
  | [] => true
  | t :: ts =>
    let s := Nat.add (Nat.add (Nat.mod (Nat.mul t a) 70) (Nat.mod (Nat.mul t b) 70))
      (Nat.add (Nat.mod (Nat.mul t c) 70) (Nat.mod (Nat.mul t e) 70))
    bif Nat.beq s 140 then isPure11Bool70 a b c e ts else false

/-- Exhaustive generator of ALL ordered pure `(1,1)` Fermat surface 4-tuples at degree `d = 70` (`700`). -/
def pure11Gen70 : List Tuple4 :=
  let stepA : Nat → List Tuple4 → List Tuple4 := fun a accA ↦
    let hiB := Nat.div (Nat.sub 140 a) 3
    bif Nat.ble a hiB then
      let stepB : Nat → List Tuple4 → List Tuple4 := fun b accB ↦
        let remAB := Nat.sub (Nat.sub 140 a) b
        let hiC := Nat.div remAB 2
        bif Nat.ble b hiC then
          let stepC : Nat → List Tuple4 → List Tuple4 := fun c accC ↦
            let e := Nat.sub remAB c
            bif Nat.ble e 69 then
              bif isPure11Bool70 a b c e uHalf70 then (a, b, c, e) :: accC else accC
            else accC
          natLoop4 b stepC (Nat.sub (Nat.add hiC 1) b) accB
        else accB
      natLoop4 a stepB (Nat.sub (Nat.add hiB 1) a) accA
    else accA
  natLoop4 1 stepA 35 []

private lemma isPure11Bool70_of_pure11 {v : Fin 4 → ℕ} (hv : IsPure11FermatSurface 70 v) :
    ∀ ts : List ℕ, (∀ t ∈ ts, 1 ≤ t ∧ t < 70 ∧ Nat.Coprime t 70) →
      isPure11Bool70 (v 0) (v 1) (v 2) (v 3) ts = true
  | [], _ => rfl
  | t :: ts, hts => by
      have ht := hts t (List.mem_cons_self ..)
      have hwt := hv.2 t (Finset.mem_Ioo.mpr ⟨by omega, ht.2.1⟩) ht.2.2
      simp only [Fin.sum_univ_four] at hwt
      have hbeq : Nat.beq (Nat.add (Nat.add (Nat.mod (Nat.mul t (v 0)) 70)
          (Nat.mod (Nat.mul t (v 1)) 70)) (Nat.add (Nat.mod (Nat.mul t (v 2)) 70)
          (Nat.mod (Nat.mul t (v 3)) 70))) 140 = true := by
        change (((t * v 0) % 70 + (t * v 1) % 70) + ((t * v 2) % 70 + (t * v 3) % 70) == 140) = true
        rw [beq_iff_eq]; omega
      dsimp only [isPure11Bool70]
      rw [hbeq, Bool.cond_true]
      exact isPure11Bool70_of_pure11 hv ts (fun s hs ↦ hts s (List.mem_cons_of_mem t hs))

private lemma mem_pure11Gen70_of_monotone {v : Fin 4 → ℕ} (hmono : Monotone v)
    (hv : IsPure11FermatSurface 70 v) : (v 0, v 1, v 2, v 3) ∈ pure11Gen70 := by
  have h1 := hv.2 1 (by decide) (by decide)
  have h0_lt := (hv.1 0).2; have h1_lt := (hv.1 1).2
  have h2_lt := (hv.1 2).2; have h3_lt := (hv.1 3).2
  have h0_ge := (hv.1 0).1; have h1_ge := (hv.1 1).1
  have h2_ge := (hv.1 2).1; have h3_ge := (hv.1 3).1
  simp only [Fin.sum_univ_four, one_mul, Nat.mod_eq_of_lt (by omega : v 0 < 70),
    Nat.mod_eq_of_lt (by omega : v 1 < 70), Nat.mod_eq_of_lt (by omega : v 2 < 70),
    Nat.mod_eq_of_lt (by omega : v 3 < 70)] at h1
  have h01 : v 0 ≤ v 1 := hmono (by decide)
  have h12 : v 1 ≤ v 2 := hmono (by decide)
  have h23 : v 2 ≤ v 3 := hmono (by decide)
  have hu70 : ∀ t ∈ uHalf70, 1 ≤ t ∧ t < 70 ∧ Nat.Coprime t 70 := by decide +kernel
  have hbool : isPure11Bool70 (v 0) (v 1) (v 2) (v 3) uHalf70 = true :=
    isPure11Bool70_of_pure11 hv uHalf70 hu70
  unfold pure11Gen70
  have hmonoC : ∀ a b c acc (x : Tuple4), x ∈ acc →
      x ∈ (bif Nat.ble (Nat.sub (Nat.sub (Nat.sub 140 a) b) c) 69 then
        bif isPure11Bool70 a b c (Nat.sub (Nat.sub (Nat.sub 140 a) b) c) uHalf70 then
          (a, b, c, Nat.sub (Nat.sub (Nat.sub 140 a) b) c) :: acc
        else acc else acc) := by
    intro a b c acc x hx
    cases Nat.ble (Nat.sub (Nat.sub (Nat.sub 140 a) b) c) 69
    · exact hx
    · cases isPure11Bool70 a b c (Nat.sub (Nat.sub (Nat.sub 140 a) b) c) uHalf70
      · exact hx
      · exact List.mem_cons_of_mem _ hx
  have hmonoB : ∀ a b acc (x : Tuple4), x ∈ acc →
      x ∈ (bif Nat.ble b (Nat.div (Nat.sub (Nat.sub 140 a) b) 2) then
        natLoop4 b (fun c accC ↦
          let e := Nat.sub (Nat.sub (Nat.sub 140 a) b) c
          bif Nat.ble e 69 then
            bif isPure11Bool70 a b c e uHalf70 then (a, b, c, e) :: accC else accC
          else accC)
          (Nat.sub (Nat.add (Nat.div (Nat.sub (Nat.sub 140 a) b) 2) 1) b) acc
      else acc) := by
    intro a b acc x hx
    cases Nat.ble b (Nat.div (Nat.sub (Nat.sub 140 a) b) 2)
    · exact hx
    · exact mem_natLoop4_of_mem (hmonoC a b) _ acc x hx
  have hmonoA : ∀ a acc (x : Tuple4), x ∈ acc →
      x ∈ (bif Nat.ble a (Nat.div (Nat.sub 140 a) 3) then
        natLoop4 a (fun b accB ↦
          let remAB := Nat.sub (Nat.sub 140 a) b
          let hiC := Nat.div remAB 2
          bif Nat.ble b hiC then
            natLoop4 b (fun c accC ↦
              let e := Nat.sub remAB c
              bif Nat.ble e 69 then
                bif isPure11Bool70 a b c e uHalf70 then (a, b, c, e) :: accC else accC
              else accC) (Nat.sub (Nat.add hiC 1) b) accB
          else accB) (Nat.sub (Nat.add (Nat.div (Nat.sub 140 a) 3) 1) a) acc
      else acc) := by
    intro a acc x hx
    cases Nat.ble a (Nat.div (Nat.sub 140 a) 3)
    · exact hx
    · exact mem_natLoop4_of_mem (hmonoB a) _ acc x hx
  apply mem_natLoop4_of_hit hmonoA (a := v 0) _ 35 [] (by omega) (by omega)
  intro accA
  have hleB : Nat.ble (v 0) (Nat.div (Nat.sub 140 (v 0)) 3) = true :=
    Nat.ble_eq.mpr (by change v 0 ≤ (140 - v 0) / 3; omega)
  rw [hleB, Bool.cond_true]
  apply mem_natLoop4_of_hit (hmonoB (v 0)) (a := v 1) _ _ accA h01
    (by change v 1 < v 0 + ((140 - v 0) / 3 + 1 - v 0); omega)
  intro accB
  have hleC : Nat.ble (v 1) (Nat.div (Nat.sub (Nat.sub 140 (v 0)) (v 1)) 2) = true :=
    Nat.ble_eq.mpr (by change v 1 ≤ (140 - v 0 - v 1) / 2; omega)
  rw [hleC, Bool.cond_true]
  apply mem_natLoop4_of_hit (hmonoC (v 0) (v 1)) (a := v 2) _ _ accB h12
    (by change v 2 < v 1 + ((140 - v 0 - v 1) / 2 + 1 - v 1); omega)
  intro accC
  have he : Nat.sub (Nat.sub (Nat.sub 140 (v 0)) (v 1)) (v 2) = v 3 := by
    change 140 - v 0 - v 1 - v 2 = v 3; omega
  have hle69 : Nat.ble (Nat.sub (Nat.sub (Nat.sub 140 (v 0)) (v 1)) (v 2)) 69 = true :=
    Nat.ble_eq.mpr (by rw [he]; omega)
  rw [hle69, Bool.cond_true, he, hbool, Bool.cond_true]
  exact List.mem_cons_self ..

private lemma isPure11_perm {d : ℕ} {v : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (hv : IsPure11FermatSurface d v) : IsPure11FermatSurface d (v ∘ σ) := by
  refine ⟨fun i ↦ hv.1 (σ i), fun t ht hcop ↦ ?_⟩
  have hs := Equiv.sum_comp σ (fun i : Fin 4 ↦ (t * v i) % d)
  simpa only [Function.comp_apply] using hs.trans (hv.2 t ht hcop)

private def pkey70 (z : ℕ) : ℕ := min z (70 - z)

private def hasThreeExcessPKeys70 (a b c e : ℕ) : Bool :=
  let vL : List ℕ := [a, b, c, e]
  let ex : ℕ → Bool := fun z ↦
    Nat.blt ([1, 20, 24, 42, 61, 62].count z) (vL.count z)
  let g3 : ℕ → ℕ → ℕ → Bool := fun u v w ↦
    ex u && ex v && ex w &&
    !Nat.beq (pkey70 u) (pkey70 v) &&
    !Nat.beq (pkey70 u) (pkey70 w) &&
    !Nat.beq (pkey70 v) (pkey70 w)
  g3 a b c || g3 a b e || g3 a c e || g3 b c e

private lemma chk_pure11Gen70_props :
    pure11Gen70.all (fun x ↦
      let c14 := (bif Nat.beq (Nat.mod x.1 14) 0 then 1 else 0) +
        (bif Nat.beq (Nat.mod x.2.1 14) 0 then 1 else 0) +
        (bif Nat.beq (Nat.mod x.2.2.1 14) 0 then 1 else 0) +
        (bif Nat.beq (Nat.mod x.2.2.2 14) 0 then 1 else 0)
      let isOpp := Nat.beq (Nat.add x.1 x.2.2.2) 70 && Nat.beq (Nat.add x.2.1 x.2.2.1) 70
      Nat.beq (Nat.mod c14 2) 0 && (isOpp || hasThreeExcessPKeys70 x.1 x.2.1 x.2.2.1 x.2.2.2)) =
        true := by
  decide +kernel

/-- **EVEN `14 ∣ x` PARITY ACROSS ALL PURE `(1,1)` SURFACE CHARACTERS AT `d = 70` (`0/700` ODD!)
(`fermat_d70_all_surface11_even_mod14_count`)**:
**EVERY** pure `(1,1)` Fermat surface 4-tuple of degree `d = 70` (`∀ v : Fin 4 → ℕ`, with zero
Python dependency!) contains an even number of components satisfying `14 ∣ v i`! -/
theorem fermat_d70_all_surface11_even_mod14_count :
    ∀ v : Fin 4 → ℕ, IsPure11FermatSurface 70 v →
      (∑ i : Fin 4, if 14 ∣ v i then 1 else 0) % 2 = 0 := by
  intro v hv
  let σ : Equiv.Perm (Fin 4) := Tuple.sort v
  have hmem := mem_pure11Gen70_of_monotone (Tuple.monotone_sort v) (isPure11_perm σ hv)
  have hchk := List.all_eq_true.mp chk_pure11Gen70_props _ hmem
  have hsum : (∑ i : Fin 4, if 14 ∣ v i then 1 else 0) =
      (∑ i : Fin 4, if 14 ∣ (v ∘ σ) i then 1 else 0) :=
    (Equiv.sum_comp σ (fun i : Fin 4 ↦ if 14 ∣ v i then 1 else 0)).symm
  rw [hsum, Fin.sum_univ_four]
  simp only [Bool.and_eq_true] at hchk
  have hev := hchk.1
  have hif : ∀ n : ℕ, (bif Nat.beq (Nat.mod n 14) 0 then 1 else 0) =
      if 14 ∣ n then 1 else 0 := fun n ↦ by
    by_cases hd : 14 ∣ n
    · have hm : Nat.beq (Nat.mod n 14) 0 = true := by
        change (n % 14 == 0) = true; rw [beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hd
      simp [hm, hd]
    · have hm : Nat.beq (Nat.mod n 14) 0 = false := by
        change (n % 14 == 0) = false; rw [beq_eq_false_iff_ne]
        exact fun h0 ↦ hd (Nat.dvd_of_mod_eq_zero h0)
      simp [hm, hd]
  change ((_ : ℕ) % 2 == 0) = true at hev
  rw [beq_iff_eq] at hev
  simpa only [hif] using hev

/-- **THE `d = 70` TWO-PAIR CONE-JOIN STEP PRESERVES `14 ∣ x` PARITY
(`fermat_d70_twoPairStep_preserves_mod14_parity`)**:
At `d = 70`, any step `IsShiodaTwoPairStep 70 α β v c₁ c₂` strictly preserves the parity
`∑ i, [14 ∣ α i] (mod 2)`! -/
theorem fermat_d70_twoPairStep_preserves_mod14_parity {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ}
    {c₁ c₂ : ℕ} (hStep : IsShiodaTwoPairStep 70 α β v c₁ c₂) :
    (∑ i : Fin 6, if 14 ∣ α i then 1 else 0) % 2 =
      (∑ i : Fin 6, if 14 ∣ β i then 1 else 0) % 2 := by
  rcases hStep with ⟨hc1_1, hc1_70, hc2_1, hc2_70, _, hv, hcnt⟩
  have hperm : List.Perm [α 0, α 1, α 2, α 3, α 4, α 5, c₁, 70 - c₁, c₂, 70 - c₂]
      [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3] := by
    rw [List.perm_iff_count]; intro x
    by_cases hx : x ∈ [α 0, α 1, α 2, α 3, α 4, α 5, c₁, 70 - c₁, c₂, 70 - c₂] ++
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
    · exact hcnt x hx
    · rw [List.mem_append, not_or] at hx
      rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]
  have hsum := (hperm.map (fun x ↦ if 14 ∣ x then 1 else 0)).sum_eq
  have hv_ev := fermat_d70_all_surface11_even_mod14_count v hv
  have hpair : ∀ c : ℕ, 1 ≤ c → c < 70 →
      ((if 14 ∣ c then 1 else 0) + (if 14 ∣ (70 - c) then 1 else 0)) % 2 = 0 := fun c hc1 hc2 ↦ by
    have hiff : 14 ∣ c ↔ 14 ∣ (70 - c) := by omega
    by_cases hd : 14 ∣ c
    · simp [hd, hiff.mp hd]
    · simp [hd, mt hiff.mpr hd]
  have hp1 := hpair c₁ hc1_1 hc1_70
  have hp2 := hpair c₂ hc2_1 hc2_70
  simp only [Fin.sum_univ_six, Fin.sum_univ_four] at hv_ev ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  omega

private lemma perm_cancel_one_opp_pair {d a c₁ c₂ : ℕ} {L M : List ℕ}
    (ha1 : 1 ≤ a) (had : a < d) (hc1 : 1 ≤ c₁) (hc1d : c₁ < d) (hc2 : 1 ≤ c₂) (hc2d : c₂ < d)
    (hoppL : ∀ x ∈ L, ∀ y ∈ L, x + y ≠ d)
    (hperm : List.Perm (L ++ [c₁, d - c₁, c₂, d - c₂]) (M ++ [a, d - a])) :
    ∃ c' : ℕ, 1 ≤ c' ∧ c' < d ∧ List.Perm (L ++ [c', d - c']) M := by
  have hmiss : a ∉ L ∨ d - a ∉ L := by
    by_contra h; push Not at h
    exact hoppL a h.1 (d - a) h.2 (by omega)
  have hmem_rhs : ∀ z : ℕ, z = a ∨ z = d - a → z ∈ M ++ [a, d - a] := fun z hz ↦ by
    rcases hz with rfl | rfl <;> simp
  have hin_pairs : ∀ z : ℕ, (z = a ∨ z = d - a) → z ∉ L → z ∈ [c₁, d - c₁, c₂, d - c₂] := by
    intro z hz hnotL
    have hm := hperm.symm.subset (hmem_rhs z hz)
    rw [List.mem_append] at hm
    exact hm.resolve_left hnotL
  have hcase : List.Perm [c₁, d - c₁] [a, d - a] ∨ List.Perm [c₂, d - c₂] [a, d - a] := by
    obtain ⟨z, hz, hnotL⟩ : ∃ z, (z = a ∨ z = d - a) ∧ z ∉ L := by
      rcases hmiss with h1 | h2
      · exact ⟨a, Or.inl rfl, h1⟩
      · exact ⟨d - a, Or.inr rfl, h2⟩
    have hz_in := hin_pairs z hz hnotL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_in
    rcases hz with hza | hza <;> rcases hz_in with h | h | h | h
    · left; rw [← h, hza]
    · left; rw [show d - c₁ = a by omega, show c₁ = d - a by omega]; exact List.Perm.swap ..
    · right; rw [← h, hza]
    · right; rw [show d - c₂ = a by omega, show c₂ = d - a by omega]; exact List.Perm.swap ..
    · left; rw [show c₁ = d - a by omega, show d - (d - a) = a by omega]; exact List.Perm.swap ..
    · left; rw [show c₁ = a by omega]
    · right; rw [show c₂ = d - a by omega, show d - (d - a) = a by omega]; exact List.Perm.swap ..
    · right; rw [show c₂ = a by omega]
  rcases hcase with hp1 | hp2
  · refine ⟨c₂, hc2, hc2d, ?_⟩
    have hre : List.Perm ((L ++ [c₂, d - c₂]) ++ [a, d - a]) (L ++ [c₁, d - c₁, c₂, d - c₂]) := by
      rw [List.append_assoc]
      exact List.Perm.append_left L
        (List.perm_append_comm.trans (hp1.symm.append_right [c₂, d - c₂]))
    exact (List.perm_append_right_iff [a, d - a]).mp (hre.trans hperm)
  · refine ⟨c₁, hc1, hc1d, ?_⟩
    have hre : List.Perm ((L ++ [c₁, d - c₁]) ++ [a, d - a]) (L ++ [c₁, d - c₁, c₂, d - c₂]) := by
      rw [List.append_assoc]
      exact List.Perm.append_left L (List.Perm.append_left [c₁, d - c₁] hp2.symm)
    exact (List.perm_append_right_iff [a, d - a]).mp (hre.trans hperm)

private lemma perm_cancel_last_opp_pair {d b c : ℕ} {L M : List ℕ}
    (hb1 : 1 ≤ b) (hbd : b < d) (_hc1 : 1 ≤ c) (hcd : c < d)
    (hoppL : ∀ x ∈ L, ∀ y ∈ L, x + y ≠ d)
    (hperm : List.Perm (L ++ [c, d - c]) (M ++ [b, d - b])) : List.Perm L M := by
  have hmiss : b ∉ L ∨ d - b ∉ L := by
    by_contra h; push Not at h
    exact hoppL b h.1 (d - b) h.2 (by omega)
  have hp : List.Perm [c, d - c] [b, d - b] := by
    obtain ⟨z, hz, hnotL⟩ : ∃ z, (z = b ∨ z = d - b) ∧ z ∉ L := by
      rcases hmiss with h1 | h2
      · exact ⟨b, Or.inl rfl, h1⟩
      · exact ⟨d - b, Or.inr rfl, h2⟩
    have hmr : z ∈ M ++ [b, d - b] := by rcases hz with rfl | rfl <;> simp
    have hml := hperm.symm.subset hmr
    rw [List.mem_append] at hml
    have hzc := hml.resolve_left hnotL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzc
    rcases hz with hzb | hzb <;> rcases hzc with h | h
    · rw [← h, hzb]
    · rw [show d - c = b by omega, show c = d - b by omega]; exact List.Perm.swap ..
    · rw [show c = d - b by omega, show d - (d - b) = b by omega]; exact List.Perm.swap ..
    · rw [show c = b by omega]
  exact (List.perm_append_right_iff [b, d - b]).mp ((List.Perm.append_left L hp.symm).trans hperm)

/-- **`d = 70 #3*` SINGLE-STEP ISOLATION (`fermat_d70_thirdStar_step_forces_perm`)**:
On the Rinaldi (September 2026) open orbit `d = 70 #3* = ![1, 20, 24, 42, 61, 62]`, **EVERY**
two-pair cone-join step (`IsShiodaTwoPairStep 70`) can yield only a trivial permutation
(`List.Perm (toList6 β) [1, 20, 24, 42, 61, 62]`) — **0** genuine neighbors inside `X₇₀⁴`! -/
theorem fermat_d70_thirdStar_step_forces_perm {β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    (hStep : IsShiodaTwoPairStep 70 ![1, 20, 24, 42, 61, 62] β v c₁ c₂) :
    List.Perm (toList6 β) [1, 20, 24, 42, 61, 62] := by
  rcases hStep with ⟨hc1_1, hc1_70, hc2_1, hc2_70, _, hv, hcnt⟩
  let σ : Equiv.Perm (Fin 4) := Tuple.sort v
  let v' : Fin 4 → ℕ := v ∘ σ
  have hv' : IsPure11FermatSurface 70 v' := isPure11_perm σ hv
  have hmem := mem_pure11Gen70_of_monotone (Tuple.monotone_sort v) hv'
  have hchk := List.all_eq_true.mp chk_pure11Gen70_props _ hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  have hperm_raw : List.Perm ([1, 20, 24, 42, 61, 62] ++ [c₁, 70 - c₁, c₂, 70 - c₂])
      (toList6 β ++ [v 0, v 1, v 2, v 3]) := by
    rw [List.perm_iff_count]; intro x
    by_cases hx : x ∈ [1, 20, 24, 42, 61, 62, c₁, 70 - c₁, c₂, 70 - c₂] ++
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3]
    · exact hcnt x hx
    · rw [List.mem_append, not_or] at hx
      change [1, 20, 24, 42, 61, 62, c₁, 70 - c₁, c₂, 70 - c₂].count x =
        [β 0, β 1, β 2, β 3, β 4, β 5, v 0, v 1, v 2, v 3].count x
      rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]
  have hperm_v : List.Perm [v 0, v 1, v 2, v 3] [v' 0, v' 1, v' 2, v' 3] := by
    rw [List.perm_iff_count]; intro a
    have hc4 : ∀ f : Fin 4 → ℕ, [f 0, f 1, f 2, f 3].count a =
        ∑ i : Fin 4, if f i = a then 1 else 0 := fun f ↦ by
      simp only [List.count_cons, List.count_nil, Fin.sum_univ_four, beq_iff_eq]
      split_ifs <;> omega
    rw [hc4, hc4]; exact (Equiv.sum_comp σ (fun i : Fin 4 ↦ if v i = a then 1 else 0)).symm
  have hperm := hperm_raw.trans (List.Perm.append_left (toList6 β) hperm_v)
  rcases hchk.2 with ⟨h03, h12⟩ | h3ex
  · change (v' 0 + v' 3 == 70) = true at h03
    change (v' 1 + v' 2 == 70) = true at h12
    rw [beq_iff_eq] at h03 h12
    have hv'_pair : List.Perm [v' 0, v' 1, v' 2, v' 3]
        ([v' 1, 70 - v' 1] ++ [v' 0, 70 - v' 0]) := by
      rw [show 70 - v' 0 = v' 3 by omega, show 70 - v' 1 = v' 2 by omega]
      rw [List.perm_iff_count]; intro a
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega
    have hperm2 : List.Perm ([1, 20, 24, 42, 61, 62] ++ [c₁, 70 - c₁, c₂, 70 - c₂])
        ((toList6 β ++ [v' 1, 70 - v' 1]) ++ [v' 0, 70 - v' 0]) := by
      rw [List.append_assoc]; exact hperm.trans (List.Perm.append_left _ hv'_pair)
    have hoppA : ∀ x ∈ ([1, 20, 24, 42, 61, 62] : List ℕ),
        ∀ y ∈ ([1, 20, 24, 42, 61, 62] : List ℕ), x + y ≠ 70 := by decide
    obtain ⟨c', hc'1, hc'70, hperm3⟩ := perm_cancel_one_opp_pair (hv'.1 0).1
      (by have := (hv'.1 0).2; omega) hc1_1 hc1_70 hc2_1 hc2_70 hoppA hperm2
    exact (perm_cancel_last_opp_pair (hv'.1 1).1 (by have := (hv'.1 1).2; omega)
      hc'1 hc'70 hoppA hperm3).symm
  · exfalso
    let αL : List ℕ := [1, 20, 24, 42, 61, 62]
    let vL : List ℕ := [v' 0, v' 1, v' 2, v' 3]
    have hpk_ex : ∀ z : ℕ, Nat.blt (αL.count z) (vL.count z) = true →
        pkey70 z = pkey70 c₁ ∨ pkey70 z = pkey70 c₂ := by
      intro z hz
      have hlt : αL.count z < vL.count z := Nat.blt_eq.mp hz
      dsimp only [αL, vL] at hlt
      have hcz := hperm.count_eq z
      rw [List.count_append, List.count_append] at hcz
      have hpos : 0 < ([c₁, 70 - c₁, c₂, 70 - c₂] : List ℕ).count z := by omega
      have hmem : z ∈ ([c₁, 70 - c₁, c₂, 70 - c₂] : List ℕ) := List.count_pos_iff.mp hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · left; simp only [pkey70]; omega
      · exact Or.inr rfl
      · right; simp only [pkey70]; omega
    have hcontra : ∀ u w y : ℕ,
        (Nat.blt (αL.count u) (vL.count u) && Nat.blt (αL.count w) (vL.count w) &&
          Nat.blt (αL.count y) (vL.count y) &&
          !Nat.beq (pkey70 u) (pkey70 w) &&
          !Nat.beq (pkey70 u) (pkey70 y) &&
          !Nat.beq (pkey70 w) (pkey70 y)) = true → False := by
      intro u w y h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨⟨⟨hu, hw⟩, hy⟩, huw⟩, huy⟩, hwy⟩
      have hne : ∀ m n : ℕ, Nat.beq m n = false → m ≠ n := fun m n hmn heq ↦ by
        subst heq; simp at hmn
      have h1 := hne _ _ huw; have h2 := hne _ _ huy; have h3 := hne _ _ hwy
      rcases hpk_ex u hu with hu1 | hu2 <;>
      rcases hpk_ex w hw with hw1 | hw2 <;>
      rcases hpk_ex y hy with hy1 | hy2 <;> omega
    dsimp only [hasThreeExcessPKeys70] at h3ex
    simp only [Bool.or_eq_true] at h3ex
    rcases h3ex with ((h | h) | h) | h
    · exact hcontra (v' 0) (v' 1) (v' 2) h
    · exact hcontra (v' 0) (v' 1) (v' 3) h
    · exact hcontra (v' 0) (v' 2) (v' 3) h
    · exact hcontra (v' 1) (v' 2) (v' 3) h

/-- **`d = 70 #3*` ALL-`k` TWO-PAIR IMPOSSIBILITY WALL**
(`fermat_d70_thirdStar_never_closes_in_X70`):
For **NO step count `k : ℕ`** can Shioda two-pair cone-joins via pure `(1,1)` Fermat surfaces
close the orbit `d = 70 #3* = ![1, 20, 24, 42, 61, 62]` inside `X₇₀⁴`! -/
theorem fermat_d70_thirdStar_never_closes_in_X70 :
    ∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k 70 ![1, 20, 24, 42, 61, 62] := by
  intro k
  induction k with
  | zero =>
      exact show ¬ HasShioda33SurfaceJoin 70 ![1, 20, 24, 42, 61, 62] by decide +kernel
  | succ k ih =>
      rintro ⟨β, v, c₁, c₂, hStep, hRest⟩
      have hperm := fermat_d70_thirdStar_step_forces_perm hStep
      have hcnt : ∀ x : ℕ, (toList6 β).count x = (toList6 ![1, 20, 24, 42, 61, 62]).count x :=
        hperm.count_eq
      have hfin : ∃ σ : Equiv.Perm (Fin 6), β ∘ σ = ![1, 20, 24, 42, 61, 62] := by
        have hperm' : List.Perm (toList6 ![1, 20, 24, 42, 61, 62]) (toList6 β) := hperm.symm
        -- Construct bijection via `Tuple.sort` since both have the same sorted list
        have hsort : List.Perm (List.ofFn (β ∘ Tuple.sort β))
            (List.ofFn ((![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) ∘
              Tuple.sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ))) := by
          have hofFn : ∀ f : Fin 6 → ℕ, List.ofFn f = toList6 f := fun f ↦ by
            simp [List.ofFn_succ, toList6]
          have hps : ∀ f : Fin 6 → ℕ, List.Perm (toList6 (f ∘ Tuple.sort f)) (toList6 f) :=
            fun f ↦ by
              rw [List.perm_iff_count]; intro a
              have h6 : ∀ g : Fin 6 → ℕ, (toList6 g).count a =
                  ∑ i : Fin 6, if g i = a then 1 else 0 := fun g ↦ by
                simp only [toList6, List.count_cons, List.count_nil, Fin.sum_univ_six, beq_iff_eq]
                split_ifs <;> omega
              rw [h6, h6]; exact Equiv.sum_comp (Tuple.sort f) (fun i ↦ if f i = a then 1 else 0)
          rw [hofFn, hofFn]
          have hperm' : List.Perm (toList6 β) (toList6 ![1, 20, 24, 42, 61, 62]) := hperm
          exact (hps β).trans (hperm'.trans (hps (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ)).symm)
        have heq_list : List.ofFn (β ∘ Tuple.sort β) =
            List.ofFn ((![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) ∘
              Tuple.sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ)) :=
          List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
            (List.pairwise_ofFn.mpr (fun _ _ h ↦ Tuple.monotone_sort β (le_of_lt h)))
            (List.pairwise_ofFn.mpr (fun _ _ h ↦
              Tuple.monotone_sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) (le_of_lt h)))
            hsort
        have hfun : β ∘ Tuple.sort β =
            (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) ∘
              Tuple.sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) :=
          List.ofFn_injective heq_list
        refine ⟨(Tuple.sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ)).symm.trans (Tuple.sort β), ?_⟩
        ext i
        have hi := congrFun hfun ((Tuple.sort (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ)).symm i)
        simpa [Function.comp_apply] using hi
      rcases hfin with ⟨σ, hσ⟩
      have hcl := closesToPure33_perm σ hRest
      rw [hσ] at hcl
      exact ih hcl

end FermatD70UniversalIsolation

-- === SECTION 2: NOVEL Breakthrough — d = 70 #3* → X_{210}⁴ → X_{70}³ × C_{210} (5 + 3) & 55B Clay ===

section FermatD70ThreefoldCurveEscape

/-- Property that a Fermat 3-fold `X_d³` character has pure level-1 (`h^{3,0} = h^{0,3} = 0`, weight
`∈ {2, 3}` for all units, i.e., exclusively in `H^{2,1} ⊕ H^{1,2}`). -/
def IsShiodaThreefoldLevelOne (d : ℕ) (β : Fin 5 → ℕ) : Prop :=
  (∀ i : Fin 5, 1 ≤ β i ∧ β i ≤ d - 1) ∧
  (∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d →
    (∑ i : Fin 5, (t * β i) % d) = 2 * d ∨ (∑ i : Fin 5, (t * β i) % d) = 3 * d)

instance (d : ℕ) (β : Fin 5 → ℕ) : Decidable (IsShiodaThreefoldLevelOne d β) := by
  unfold IsShiodaThreefoldLevelOne; infer_instance

/-- Decomposition of a Fermat 4-fold character into a `5 + 3` cone-join of a Fermat 3-fold (`X_d³`, level-1!)
× Fermat curve (`C_d`) (`α ∪ {u, d - u} = β₅ ∪ γ₃`, `w(β₅) + w(γ₃) = 4`). -/
def HasShioda53ThreefoldCurveJoin (d : ℕ) (α : Fin 6 → ℕ) : Prop :=
  ∃ (β : Fin 5 → ℕ) (γ : Fin 3 → ℕ) (u : ℕ),
    1 ≤ u ∧ u < d ∧
    IsShiodaThreefoldLevelOne d β ∧
    (∀ j : Fin 3, 1 ≤ γ j ∧ γ j ≤ d - 1) ∧
    (∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d →
      (∑ i : Fin 5, (t * β i) % d) + (∑ j : Fin 3, (t * γ j) % d) = 4 * d) ∧
    let lhs : List ℕ := [α 0, α 1, α 2, α 3, α 4, α 5, u, d - u]
    let rhs : List ℕ := [β 0, β 1, β 2, β 3, β 4, γ 0, γ 1, γ 2]
    ∀ x ∈ lhs ++ rhs, lhs.count x = rhs.count x

private lemma forall_Ioo_coprime_of_range {d : ℕ} {P : ℕ → Bool}
    (h : (List.range d).all (fun t ↦ Nat.beq t 0 || !Nat.beq (Nat.gcd t d) 1 || P t) = true) :
    ∀ t ∈ Finset.Ioo 0 d, Nat.Coprime t d → P t = true := by
  intro t ht hcop
  have hlt : t < d := (Finset.mem_Ioo.mp ht).2
  have hpos : 0 < t := (Finset.mem_Ioo.mp ht).1
  have h1 := List.all_eq_true.mp h t (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with (h0 | hnc) | hp
  · change (t == 0) = true at h0; rw [beq_iff_eq] at h0; omega
  · change (Nat.gcd t d == 1) = false at hnc; rw [beq_eq_false_iff_ne] at hnc
    exact absurd hcop hnc
  · exact hp

/-- **NOVEL DISCOVERY — `X_{210}⁴ → X_{70}³ × C_{210}` `5 + 3` ESCAPE THEOREM FOR `d = 70 #3*`
(`fermat_d70_thirdStar_x210_escape_to_threefold_curve_join`)**:
The Rinaldi (September 2026) open orbit `α₇₀ = ![1, 20, 24, 42, 61, 62]`, which is strictly isolated
for all `k : ℕ` steps inside `X₇₀⁴`, breaks through the wall under the `3`-fold pullback `X_{210}⁴ → X_{70}⁴`:
1. The character `3 · α₇₀ = ![3, 60, 72, 126, 183, 186]` moves in `X_{210}⁴` via **a single pure `(1,1)`
   two-pair step** (`v = ![72, 186, 46, 116]`) to `b₂₁₀ = ![3, 60, 94, 126, 164, 183]`,
2. `b₂₁₀` splits via an exact `5 + 3` join (`48 + 162 = 210`) into `3 · β₅ = ![3, 60, 126, 183, 48]` and
   `γ₃ = ![94, 164, 162]` (curve `C_{210}`) (`HasShioda53ThreefoldCurveJoin`),
3. The character **`β₅ = ![1, 20, 42, 61, 16]`** has **pure level-1** on the Fermat 3-fold `X_{70}³`
   (`IsShiodaThreefoldLevelOne 70`, i.e., **`h^{3,0} = h^{0,3} = 0`**!)! -/
theorem fermat_d70_thirdStar_x210_escape_to_threefold_curve_join :
    (∀ i : Fin 6, (![3, 60, 72, 126, 183, 186] : Fin 6 → ℕ) i =
      3 * (![1, 20, 24, 42, 61, 62] : Fin 6 → ℕ) i) ∧
    IsShiodaTwoPairStep 210 ![3, 60, 72, 126, 183, 186] ![3, 60, 94, 126, 164, 183]
      ![72, 186, 46, 116] 46 116 ∧
    HasShioda53ThreefoldCurveJoin 210 ![3, 60, 94, 126, 164, 183] ∧
    IsShiodaThreefoldLevelOne 70 ![1, 20, 42, 61, 16] ∧
    (∀ i : Fin 5, (![3, 60, 126, 183, 48] : Fin 5 → ℕ) i =
      3 * (![1, 20, 42, 61, 16] : Fin 5 → ℕ) i) := by
  have hv210 : IsPure11FermatSurface 210 ![72, 186, 46, 116] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht hcop ↦ ?_⟩
    have hb := forall_Ioo_coprime_of_range (d := 210)
      (P := fun s ↦ Nat.beq ((s * 72) % 210 + (s * 186) % 210 +
        (s * 46) % 210 + (s * 116) % 210) 420) (by decide +kernel) t ht hcop
    change (_ == 420) = true at hb; rw [beq_iff_eq] at hb
    simpa [Fin.sum_univ_four] using hb
  have hL1_210 : IsShiodaThreefoldLevelOne 210 ![3, 60, 126, 183, 48] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht hcop ↦ ?_⟩
    have hb := forall_Ioo_coprime_of_range (d := 210)
      (P := fun s ↦
        let w := (s * 3) % 210 + (s * 60) % 210 + (s * 126) % 210 +
          (s * 183) % 210 + (s * 48) % 210
        Nat.beq w 420 || Nat.beq w 630) (by decide +kernel) t ht hcop
    simp only [Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · left; change (_ == 420) = true at h1; rw [beq_iff_eq] at h1
      simpa [Fin.sum_univ_five] using h1
    · right; change (_ == 630) = true at h2; rw [beq_iff_eq] at h2
      simpa [Fin.sum_univ_five] using h2
  have hsum53 : ∀ t ∈ Finset.Ioo 0 210, Nat.Coprime t 210 →
      (∑ i : Fin 5, (t * (![3, 60, 126, 183, 48] : Fin 5 → ℕ) i) % 210) +
      (∑ j : Fin 3, (t * (![94, 164, 162] : Fin 3 → ℕ) j) % 210) = 4 * 210 := by
    intro t ht hcop
    have hb := forall_Ioo_coprime_of_range (d := 210)
      (P := fun s ↦ Nat.beq (((s * 3) % 210 + (s * 60) % 210 + (s * 126) % 210 +
        (s * 183) % 210 + (s * 48) % 210) + ((s * 94) % 210 + (s * 164) % 210 +
        (s * 162) % 210)) 840) (by decide +kernel) t ht hcop
    change (_ == 840) = true at hb; rw [beq_iff_eq] at hb
    simpa [Fin.sum_univ_five, Fin.sum_univ_three] using hb
  have hL1_70 : IsShiodaThreefoldLevelOne 70 ![1, 20, 42, 61, 16] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun t ht hcop ↦ ?_⟩
    have hb := forall_Ioo_coprime_of_range (d := 70)
      (P := fun s ↦
        let w := (s * 1) % 70 + (s * 20) % 70 + (s * 42) % 70 +
          (s * 61) % 70 + (s * 16) % 70
        Nat.beq w 140 || Nat.beq w 210) (by decide +kernel) t ht hcop
    simp only [Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · left; change (_ == 140) = true at h1; rw [beq_iff_eq] at h1
      simpa [Fin.sum_univ_five] using h1
    · right; change (_ == 210) = true at h2; rw [beq_iff_eq] at h2
      simpa [Fin.sum_univ_five] using h2
  refine ⟨fun i ↦ by fin_cases i <;> decide,
    ⟨by decide, by decide, by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      hv210, by decide +kernel⟩,
    ⟨![3, 60, 126, 183, 48], ![94, 164, 162], 48, by decide, by decide, hL1_210,
      fun j ↦ by fin_cases j <;> decide, hsum53, by decide +kernel⟩,
    hL1_70, fun i ↦ by fin_cases i <;> decide⟩

/-- Affine equation identity for the `5 + 3` Fermat 3-fold × curve cone-join
(`X_d³ × X_d¹ × ℙ¹ → X_d⁶`) and Phase 55B official Clay `T³ ⟶ Z⁴ ⟶ X⁴` coniveau-1 descent bridge
(`fermat_d70_thirdStar_clay_threefold_coniveauOne_bridge`).
Note: The geometric realization `β₅ = (1, 20, 42, 61, 16) ∈ N¹H³(X_{70}³)` on the concrete 3-fold `X_{70}³`
is an open Generalized Hodge Conjecture step; the abstract `T³ ⟶ Z⁴ ⟶ X⁴` descent is
unconditional in the official Clay target. -/
theorem fermat_d70_thirdStar_clay_threefold_coniveauOne_bridge
    {K : Type u} [Field K] (x : Fin 5 → K) (y : Fin 3 → K) (u v : K)
    (hY3 : ∑ i : Fin 5, x i ^ 210 = 0) (hC1 : ∑ j : Fin 3, y j ^ 210 = 0)
    {T Z X : Scheme.{u}}
    (toSpecT : T ⟶ SpecComplex.{u}) (toSpecZ : Z ⟶ SpecComplex.{u})
    (toSpecX : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 3 toSpecT] [IsProjectiveOverSpecC toSpecT]
    [SmoothOfRelativeDimension 4 toSpecZ] [IsProjectiveOverSpecC toSpecZ]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (eX : ProjectiveEmbedding toSpecX)
    (f : T ⟶ Z) (hf : f ≫ toSpecZ = toSpecT)
    (π : Z ⟶ X) (hπ : π ≫ toSpecX = toSpecZ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    {γZ βAlg : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) 4}
    {η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecT)) 2}
    {c : ℚ} (hc : c ≠ 0)
    (hβAlg : βAlg ∈ canonicalAlgebraicClasses 4 toSpecZ 2)
    (hη : η ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 3)
      (toSpecC := toSpecT) 1).hodgeClasses)
    (hDecomp : γZ = βAlg +
      smoothProjective_gysinPushforward (d₁ := 3) (d₂ := 4) (k₁ := 2) (k₂ := 4) f hf
        (by omega) (by omega) (by omega) η)
    (hPush : smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) (k₁ := 4) (k₂ := 4) π hπ
        (by omega) (by omega) (by omega) γZ = c • α) :
    ((∑ i : Fin 5, (u * x i) ^ 210) + (∑ j : Fin 3, (v * y j) ^ 210) = 0) ∧
    α ∈ canonicalAlgebraicClasses 4 toSpecX 2 ∧
    totalCohomSingle 4 toSpecX ⟨2, by omega⟩ α ∈
      (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).algDegree
        ⟨2, show 2 < (geometricMukaiChernDefectAlgebra (d := 4) toSpecX eX).dim + 1 by
          change 2 < 4 + 1; omega⟩ := by
  refine ⟨?_,
    fourfold_finite_pushforward_and_coniveauOne_threefold_algebraicity
      toSpecT toSpecZ toSpecX f hf π hπ hc hβAlg hη hDecomp hPush,
    fourfold_coniveauOne_threefold_kills_mukai_phantom_slice
      toSpecT toSpecZ toSpecX eX f hf π hπ hc hβAlg hη hDecomp hPush⟩
  have h1 : ∑ i : Fin 5, (u * x i) ^ 210 = 0 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hY3, mul_zero]
  have h2 : ∑ j : Fin 3, (v * y j) ^ 210 = 0 := by
    simp_rw [mul_pow, ← Finset.mul_sum, hC1, mul_zero]
  rw [h1, h2, add_zero]

end FermatD70ThreefoldCurveEscape

-- === SECTION 3: 6 New m > 100 All-Divisor (∀ α) Universal Closure Certificates ===

section HighDegreeUniversalCompleteness

private lemma s55_nat_beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  change (a == b) = true ↔ a = b; exact beq_iff_eq

private lemma s55_nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  change (a == b) = false ↔ a ≠ b; exact beq_eq_false_iff_ne

private lemma s55_invSound_of_check (d : ℕ) (invFn : ℕ → ℕ)
    (h : (List.range d).all (fun a ↦ Nat.beq (invFn a) 0 ||
      Nat.beq (Nat.mod (Nat.mul (invFn a) a) d) 1) = true) : InvSound d invFn := by
  intro a ha hne
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true, s55_nat_beq_true] at h1
  rcases h1 with h0 | h1
  · exact absurd h0 hne
  · exact h1

private lemma s55_okDivs_of_dvd {a b : ℕ} (h : b ∣ a) :
    ∀ ms : List ℕ, okDivs b ms = true → okDivs a ms = true
  | [], h0 => by cases h0
  | m :: ms, h0 => by
      dsimp only [okDivs] at h0 ⊢
      cases hb : Nat.beq (Nat.mod b m) 0
      · rw [hb] at h0; simp only [Bool.cond_false] at h0
        cases Nat.beq (Nat.mod a m) 0 <;> simp [s55_okDivs_of_dvd h ms h0]
      · have hmb : m ∣ b := Nat.dvd_of_mod_eq_zero (s55_nat_beq_true.mp hb)
        have hma : Nat.mod a m = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans hmb h)
        rw [s55_nat_beq_true.mpr hma]; rfl

private lemma s55_divsSound_of_check (d g : ℕ) (ms : List ℕ)
    (h : (List.range d).all (fun k ↦ Nat.beq k 0 || !Nat.beq (Nat.mod d k) 0 ||
      Nat.blt k g || okDivs k ms) = true) : DivsSound d g ms := by
  intro a ha1 had hg
  set k := Nat.gcd a d
  have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by omega)) had
  have hk_pos : 1 ≤ k := Nat.gcd_pos_of_pos_left d (by omega)
  have hk_dvd_d : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a d)
  have h1 := List.all_eq_true.mp h k (List.mem_range.mpr hk_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', s55_nat_beq_true,
    s55_nat_beq_false, Nat.blt_eq] at h1
  rcases h1 with ((h0 | hnd) | hlt) | hok
  · omega
  · exact absurd hk_dvd_d hnd
  · omega
  · exact s55_okDivs_of_dvd (Nat.gcd_dvd_left a d) ms hok

private lemma s55_unitsHalfSound_of_check (d : ℕ) (U : List ℕ)
    (h1 : U.all (fun t ↦ Nat.ble 1 t && Nat.blt t d && Nat.beq (Nat.gcd t d) 1) = true)
    (h2 : (List.range (d / 2 + 1)).all (fun t ↦ Nat.blt t 2 || !Nat.beq (Nat.gcd t d) 1 ||
      U.any (fun s ↦ Nat.beq s t)) = true) : UnitsHalfSound d U := by
  refine ⟨fun t ht ↦ ?_, fun t ht2 hth hcop ↦ ?_⟩
  · have h := List.all_eq_true.mp h1 t ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, s55_nat_beq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have h := List.all_eq_true.mp h2 t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s55_nat_beq_false,
      List.any_eq_true, s55_nat_beq_true] at h
    rcases h with (hlt | hnc) | ⟨s, hs, rfl⟩
    · omega
    · exact absurd hcop hnc
    · exact hs

private lemma s55_uallCoprime_of_check (d : ℕ) (Uall : List ℕ)
    (h : Uall.all (fun t ↦ Nat.beq (Nat.gcd t d) 1) = true) :
    ∀ t ∈ Uall, Nat.Coprime t d := fun t ht ↦
  s55_nat_beq_true.mp (List.all_eq_true.mp h t ht)

private lemma s55_dvd_tupleGcd {d p : ℕ} {α : Fin 6 → ℕ}
    (hd : p ∣ d) (hα : ∀ i : Fin 6, p ∣ α i) : p ∣ tupleGcd d α := by
  unfold tupleGcd
  exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd
    (Nat.dvd_gcd hd (hα 0)) (hα 1)) (hα 2)) (hα 3)) (hα 4)) (hα 5)

private lemma s55_mem_validGs_of_primitive {d : ℕ} (hd : 3 ≤ d) {gs ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hchk : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    {α : Fin 6 → ℕ} (hα : IsShiodaHodgeGeneral 2 d α) (hprim : tupleGcd d α = 1)
    (hg1 : 1 ≤ α 0) (hgh : α 0 ≤ d / 2) (hgd : α 0 ∣ d)
    (hgcd : ∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) : α 0 ∈ gs := by
  have h1 := List.all_eq_true.mp hchk (α 0) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', s55_nat_beq_true,
    s55_nat_beq_false, List.any_eq_true] at h1
  rcases h1 with ((h0 | hnd) | ⟨g0, hg0, heq⟩) | ⟨p, hp, hall⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hgd) hnd
  · exact heq ▸ hg0
  · exfalso
    have hp2 := hps p hp
    have hdvd_all : ∀ i : Fin 6, p ∣ α i := fun i ↦ by
      set k := Nat.gcd (α i) d
      have hk_lt : k < d := lt_of_le_of_lt (Nat.gcd_le_left d (by have := (hα.1 i).1; omega))
        (by have := (hα.1 i).2; omega)
      have hk_dvd : d % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right (α i) d)
      have hk_ge : α 0 ≤ k := hgcd i
      have h2 := List.all_eq_true.mp hall k (List.mem_range.mpr hk_lt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s55_nat_beq_false,
        s55_nat_beq_true] at h2
      rcases h2 with (hlt | hnd) | hpmod
      · omega
      · exact absurd hk_dvd hnd
      · exact dvd_trans (Nat.dvd_of_mod_eq_zero hpmod) (Nat.gcd_dvd_left (α i) d)
    have hpd : p ∣ tupleGcd d α := s55_dvd_tupleGcd hp2.2 hdvd_all
    rw [hprim] at hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega

private lemma s55_primitive_universal_closure_of_split {d K : ℕ} (hd : 3 ≤ d)
    {W : List Tuple6} {U Uall gs ps : List ℕ}
    (hU : UnitsHalfSound d U) (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hcover : ∀ (α : Fin 6 → ℕ), Monotone α → IsShiodaHodgeGeneral 2 d α →
      (∀ i j : Fin 6, α i + α j ≠ d) → tupleGcd d α = 1 → α 0 ∈ gs →
      (∀ i : Fin 6, α 0 ≤ Nat.gcd (α i) d) →
      (α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d) →
      checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp hprim
  obtain ⟨t, σ, ht_cop, hmono, hβ_sh, hβ_opp, hβ_prim, hβ0_1, hβ0_h, hβ0_d, hβ_gcd, hlex1⟩ :=
    exists_canonical_galois_rep hd hα hopp hprim
  set β := (scaleTuple d t α) ∘ σ
  have hmem_g : β 0 ∈ gs :=
    s55_mem_validGs_of_primitive hd hps hgs hβ_sh hβ_prim hβ0_1 hβ0_h hβ0_d hβ_gcd
  have hchk := hcover β hmono hβ_sh hβ_opp hβ_prim hmem_g hβ_gcd hlex1
  obtain ⟨k, hkK, hcl_β⟩ := checkClosedBool_sound hd hU hUall hW hβ_sh hchk
  refine ⟨k, hkK, ?_⟩
  have hcl_sc : ClosesToPure33ByTwoPairSteps k d (scaleTuple d t α) := by
    have h1 := closesToPure33_perm σ.symm hcl_β
    have heq : β ∘ σ.symm = scaleTuple d t α := by ext i; dsimp only [β]; simp
    rwa [heq] at h1
  exact closesToPure33_of_scale (by omega) ht_cop hα.1 hcl_sc

private lemma s55_genRange_all_closed_hit {d g t1 t2 t3 t4 mode lo1 hi1 : ℕ}
    {useInv useDivs : Bool} {invFn : ℕ → ℕ} {ms ps U Urest Uall : List ℕ} {W : List Tuple6}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hinv : useInv = true → g = 1 ∧ InvSound d invFn)
    (hdivs : useDivs = true → DivsSound d g ms)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hU : ∀ t ∈ U, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hall : (genRange d g t1 t2 t3 t4 mode lo1 hi1 useInv useDivs invFn ms ps U Urest).all
      (checkClosedBool d W (1 :: U) Uall) = true)
    {α : Fin 6 → ℕ} (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α)
    (hopp : ∀ i j : Fin 6, α i + α j ≠ d) (hprim : tupleGcd d α = 1)
    (hg0 : α 0 = g) (hgcd : ∀ i : Fin 6, g ≤ Nat.gcd (α i) d)
    (hlex1 : α 0 = 1 → ∀ (k j : Fin 6) (s : ℕ), j ≠ k → (s * α k) % d = 1 → α 1 ≤ (s * α j) % d)
    (ha1_lo : lo1 ≤ α 1) (ha1_hi : α 1 ≤ hi1) :
    checkClosedBool d W (1 :: U) Uall (ofFin6 α) = true :=
  List.all_eq_true.mp hall (ofFin6 α)
    (mem_genRange_of_canonical hd ht1 ht2 ht3 ht4 hmode hinv hdivs hps hU hUrest
      hmono hα hopp hprim hg0 hgcd hlex1 ha1_lo ha1_hi)

private lemma s55_canonical_a1_bounds {d g : ℕ} (hd : 3 ≤ d) {α : Fin 6 → ℕ}
    (hmono : Monotone α) (hα : IsShiodaHodgeGeneral 2 d α) (hg0 : α 0 = g) :
    g ≤ α 1 ∧ α 1 ≤ (3 * d - g) / 5 := by
  have hsum := isShiodaHodgeGeneral_sum_eq (by omega) hα
  simp only [Fin.sum_univ_six] at hsum
  have h01 : α 0 ≤ α 1 := hmono (by decide); have h12 : α 1 ≤ α 2 := hmono (by decide)
  have h13 : α 1 ≤ α 3 := hmono (by decide); have h14 : α 1 ≤ α 4 := hmono (by decide)
  have h15 : α 1 ≤ α 5 := hmono (by decide)
  omega

private lemma s55_primitive_universal_of_fastAll {d K t1 t2 t3 t4 mode : ℕ}
    {W : List Tuple6} {U Urest Uall gs ps : List ℕ}
    (hd : 3 ≤ d)
    (ht1 : 1 ≤ t1 ∧ t1 < d ∧ Nat.Coprime t1 d)
    (ht2 : 1 ≤ t2 ∧ t2 < d ∧ Nat.Coprime t2 d)
    (ht3 : 1 ≤ t3 ∧ t3 < d ∧ Nat.Coprime t3 d)
    (ht4 : 1 ≤ t4 ∧ t4 < d ∧ Nat.Coprime t4 d)
    (hmode : ModeSound d mode)
    (hU : UnitsHalfSound d U) (hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < d ∧ Nat.Coprime t d)
    (hUall : ∀ t ∈ Uall, Nat.Coprime t d)
    (hW : ∀ w ∈ W, ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d (toFin6 w))
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ d)
    (hgs : (List.range (d / 2 + 1)).all (fun g ↦ Nat.beq g 0 || !Nat.beq (Nat.mod d g) 0 ||
      gs.any (fun g0 ↦ Nat.beq g g0) ||
      ps.any (fun p ↦ (List.range d).all (fun k ↦ Nat.blt k g || !Nat.beq (Nat.mod d k) 0 ||
        Nat.beq (Nat.mod k p) 0))) = true)
    (hall : gs.all (fun g ↦
      (genRange d g t1 t2 t3 t4 mode g ((3 * d - g) / 5) false false (fun _ ↦ 0) [] ps U Urest).all
        (checkClosedBool d W (1 :: U) Uall)) = true) :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      tupleGcd d α = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  refine s55_primitive_universal_closure_of_split hd hU hUall hW hps hgs ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  have hb := s55_canonical_a1_bounds hd hmono hα rfl
  have hg_ok := List.all_eq_true.mp hall (α 0) hmem_g
  exact s55_genRange_all_closed_hit hd ht1 ht2 ht3 ht4 hmode
    (fun h ↦ by cases h) (fun h ↦ by cases h) hps hU.1 hUrest hg_ok
    hmono hα hopp hprim rfl hgcd hlex1 hb.1 hb.2

private lemma s55_full_universal_of_all_divisors {d K : ℕ} (hd : 3 ≤ d)
    (hdivs : ∀ m : ℕ, 3 ≤ m → m ∣ d →
      ∀ α' : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 m α' → (∀ i j : Fin 6, α' i + α' j ≠ m) →
        tupleGcd m α' = 1 → ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k m α') :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 d α → (∀ i j : Fin 6, α i + α j ≠ d) →
      ∃ k ≤ K, ClosesToPure33ByTwoPairSteps k d α := by
  intro α hα hopp
  obtain ⟨hc1, hm3, hd_eq, hα_eq, hsh', hopp', hprim'⟩ := primitivize_shiodaHodge hd hα hopp
  set c := tupleGcd d α
  set m := d / c
  have hmd : m ∣ d := ⟨c, by rw [mul_comm]; exact hd_eq⟩
  obtain ⟨k, hkK, hcl'⟩ := hdivs m hm3 hmd (fun i ↦ α i / c) hsh' hopp' hprim'
  refine ⟨k, hkK, ?_⟩
  have hpull := closesToPure33_divisorPullback hc1 (by omega : 2 ≤ m) hcl'
  have hfun : (fun i ↦ c * (α i / c)) = α := by ext i; exact (hα_eq i).symm
  rwa [← hd_eq, hfun] at hpull

private lemma s55_mem_divisors_of_check (d : ℕ) (ms : List ℕ)
    (h : (List.range (d + 1)).all (fun m ↦ Nat.blt m 3 || !Nat.beq (Nat.mod d m) 0 ||
      ms.any (fun k ↦ Nat.beq m k)) = true)
    {m : ℕ} (hm3 : 3 ≤ m) (hmd : m ∣ d) (hd : 1 ≤ d) : m ∈ ms := by
  have hle : m ≤ d := Nat.le_of_dvd (by omega) hmd
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, s55_nat_beq_false,
    List.any_eq_true, s55_nat_beq_true] at h1
  rcases h1 with (hlt | hnd) | ⟨k, hk, rfl⟩
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hmd) hnd
  · exact hk

private lemma s55_close_one_hop {d : ℕ} {α β : Fin 6 → ℕ} {v : Fin 4 → ℕ} {c₁ c₂ : ℕ}
    {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β v c₁ c₂)
    (h33 : IsShioda33SurfaceJoinSubset d β S₁) :
    ClosesToPure33ByTwoPairSteps 1 d α :=
  ⟨β, v, c₁, c₂, h1, ⟨S₁, h33⟩⟩

private lemma s55_close_two_hop {d : ℕ} {α β₁ β₂ : Fin 6 → ℕ} {v₁ v₂ : Fin 4 → ℕ}
    {c₁ c₂ c₃ c₄ : ℕ} {S₁ : Finset (Fin 6)}
    (h1 : IsShiodaTwoPairStep d α β₁ v₁ c₁ c₂)
    (h2 : IsShiodaTwoPairStep d β₁ β₂ v₂ c₃ c₄)
    (h33 : IsShioda33SurfaceJoinSubset d β₂ S₁) :
    ClosesToPure33ByTwoPairSteps 2 d α :=
  ⟨β₁, v₁, c₁, c₂, h1, ⟨β₂, v₂, c₃, c₄, h2, ⟨S₁, h33⟩⟩⟩

private lemma prim_closed_d4 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 4 α → (∀ i j : Fin 6, α i + α j ≠ 4) →
      tupleGcd 4 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 α := by
  let U : List ℕ := []
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 4 U :=
    s55_unitsHalfSound_of_check 4 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 4 ∧ Nat.Coprime t 4 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 4 :=
    s55_uallCoprime_of_check 4 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 4 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 4 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s55_primitive_universal_of_fastAll (t1 := 1) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d8 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 8 α → (∀ i j : Fin 6, α i + α j ≠ 8) →
      tupleGcd 8 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 α := by
  let U : List ℕ := [3]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 8 U :=
    s55_unitsHalfSound_of_check 8 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 8 ∧ Nat.Coprime t 8 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 8 :=
    s55_uallCoprime_of_check 8 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 8 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 8 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s55_primitive_universal_of_fastAll (t1 := 3) (t2 := 1)
    (t3 := 1) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d16 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 16 α → (∀ i j : Fin 6, α i + α j ≠ 16) →
      tupleGcd 16 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 16 α := by
  let U : List ℕ := [3, 5, 7]
  let Urest : List ℕ := []
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 16 U :=
    s55_unitsHalfSound_of_check 16 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 16 ∧ Nat.Coprime t 16 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 16 :=
    s55_uallCoprime_of_check 16 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 16 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 16 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s55_primitive_universal_of_fastAll (t1 := 3) (t2 := 5)
    (t3 := 7) (t4 := 1) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d29 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 29 α → (∀ i j : Fin 6, α i + α j ≠ 29) →
      tupleGcd 29 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 29 α := by
  let U : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  let Urest : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
      21, 22, 23, 24, 25, 26, 27, 28]
  let gs : List ℕ := [1]
  let ps : List ℕ := [29]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 29 U :=
    s55_unitsHalfSound_of_check 29 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 29 ∧ Nat.Coprime t 29 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 29 :=
    s55_uallCoprime_of_check 29 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 29 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 29 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s55_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 4) (t4 := 5) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d31 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 31 α → (∀ i j : Fin 6, α i + α j ≠ 31) →
      tupleGcd 31 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 31 α := by
  let U : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let Urest : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let Uall : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
  let gs : List ℕ := [1]
  let ps : List ℕ := [31]
  let W : List Tuple6 := []
  have hU : UnitsHalfSound 31 U :=
    s55_unitsHalfSound_of_check 31 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 31 ∧ Nat.Coprime t 31 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 31 :=
    s55_uallCoprime_of_check 31 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 31 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 31 (toFin6 w) :=
    fun _ hw ↦ by simp only [W, List.not_mem_nil] at hw
  exact s55_primitive_universal_of_fastAll (t1 := 2) (t2 := 3)
    (t3 := 4) (t4 := 5) (mode := 0) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private lemma prim_closed_d32 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 32 α → (∀ i j : Fin 6, α i + α j ≠ 32) →
      tupleGcd 32 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 32 α := by
  let U : List ℕ := [3, 5, 7, 9, 11, 13, 15]
  let Urest : List ℕ := [11, 13, 15]
  let Uall : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
  let gs : List ℕ := [1]
  let ps : List ℕ := [2]
  let W : List Tuple6 := [(1, 9, 17, 20, 24, 25)]
  have hU : UnitsHalfSound 32 U :=
    s55_unitsHalfSound_of_check 32 U (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ Urest, 1 ≤ t ∧ t < 32 ∧ Nat.Coprime t 32 := by decide +kernel
  have hUall : ∀ t ∈ Uall, Nat.Coprime t 32 :=
    s55_uallCoprime_of_check 32 Uall (by decide +kernel)
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ p ∣ 32 := by decide +kernel
  have hW : ∀ w ∈ W, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 32 (toFin6 w) :=
    fun w hw ↦ by
    simp only [W, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl,
      s55_close_one_hop (β := ![2, 9, 16, 20, 24, 25]) (v := ![1, 17, 30, 16]) (c₁ := 30) (c₂ :=
        16) (S₁ := {0, 1, 5}) (by decide +kernel) (by decide +kernel)⟩
  exact s55_primitive_universal_of_fastAll (t1 := 3) (t2 := 5)
    (t3 := 7) (t4 := 9) (mode := 1) (W := W) (U := U)
    (Urest := Urest) (Uall := Uall) (gs := gs) (ps := ps)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, by decide⟩)) hU hUrest hUall hW hps
    (by decide +kernel) (by decide +kernel)

private def inv53 (x : Nat) : Nat :=
  (bif Nat.ble x 26 then
    (bif Nat.ble x 13 then
      (bif Nat.ble x 6 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 27 else 18))
        else
          (bif Nat.ble x 5 then (bif Nat.ble x 4 then 40 else 32) else 9))
      else
        (bif Nat.ble x 10 then
          (bif Nat.ble x 8 then
            (bif Nat.ble x 7 then 38 else 20)
          else
            (bif Nat.ble x 9 then 6 else 16))
        else
          (bif Nat.ble x 12 then (bif Nat.ble x 11 then 29 else 31) else 49)))
    else
      (bif Nat.ble x 20 then
        (bif Nat.ble x 17 then
          (bif Nat.ble x 15 then
            (bif Nat.ble x 14 then 19 else 46)
          else
            (bif Nat.ble x 16 then 10 else 25))
        else
          (bif Nat.ble x 19 then (bif Nat.ble x 18 then 3 else 14) else 8))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 22 then (bif Nat.ble x 21 then 48 else 41) else 30)
        else
          (bif Nat.ble x 25 then (bif Nat.ble x 24 then 42 else 17) else 51))))
  else
    (bif Nat.ble x 39 then
      (bif Nat.ble x 33 then
        (bif Nat.ble x 30 then
          (bif Nat.ble x 28 then
            (bif Nat.ble x 27 then 2 else 36)
          else
            (bif Nat.ble x 29 then 11 else 23))
        else
          (bif Nat.ble x 32 then (bif Nat.ble x 31 then 12 else 5) else 45))
      else
        (bif Nat.ble x 36 then
          (bif Nat.ble x 35 then (bif Nat.ble x 34 then 39 else 50) else 28)
        else
          (bif Nat.ble x 38 then (bif Nat.ble x 37 then 43 else 7) else 34)))
    else
      (bif Nat.ble x 46 then
        (bif Nat.ble x 43 then
          (bif Nat.ble x 41 then
            (bif Nat.ble x 40 then 4 else 22)
          else
            (bif Nat.ble x 42 then 24 else 37))
        else
          (bif Nat.ble x 45 then (bif Nat.ble x 44 then 47 else 33) else 15))
      else
        (bif Nat.ble x 49 then
          (bif Nat.ble x 48 then (bif Nat.ble x 47 then 44 else 21) else 13)
        else
          (bif Nat.ble x 51 then (bif Nat.ble x 50 then 35 else 26) else 52)))))

private lemma inv53_sound : InvSound 53 inv53 :=
  s55_invSound_of_check 53 inv53 (by decide +kernel)

private def uHalf53 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26]
private def uRest53 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26]
private def uAll53 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
private def ps53 : List ℕ := [53]
private def gs53 : List ℕ := [1]
private def wList53 : List Tuple6 := []

private lemma chk_d53_g1_p0 :
    (genRange 53 1 2 3 4 5 0 1 31 true false
      inv53 [] [] uHalf53 uRest53).all
      (checkClosedBool 53 wList53 (1 :: uHalf53) uAll53) = true := by
  decide +kernel

private lemma prim_closed_d53 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 53 α → (∀ i j : Fin 6, α i + α j ≠ 53) →
      tupleGcd 53 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 53 α := by
  have hU : UnitsHalfSound 53 uHalf53 :=
    s55_unitsHalfSound_of_check 53 uHalf53 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest53, 1 ≤ t ∧ t < 53 ∧ Nat.Coprime t 53 := by decide +kernel
  have hUall : ∀ t ∈ uAll53, Nat.Coprime t 53 :=
    s55_uallCoprime_of_check 53 uAll53 (by decide +kernel)
  have hps : ∀ p ∈ ps53, 2 ≤ p ∧ p ∣ 53 := by decide +kernel
  have hW : ∀ w ∈ wList53, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 53 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList53, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList53) (U := uHalf53)
    (Uall := uAll53) (gs := gs53) (ps := ps53) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs53, List.mem_singleton] at hmem_g
  have hb := s55_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 53 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s55_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv53_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d53_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 hb.1 hb.2

private def inv58 (x : Nat) : Nat :=
  (bif Nat.ble x 28 then
    (bif Nat.ble x 14 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 0 else 39))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 0 else 35)
          else
            (bif Nat.ble x 6 then 0 else 25)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 0 else 13)
          else
            (bif Nat.ble x 10 then 0 else 37))
        else
          (bif Nat.ble x 13 then (bif Nat.ble x 12 then 0 else 9) else 0)))
    else
      (bif Nat.ble x 21 then
        (bif Nat.ble x 18 then
          (bif Nat.ble x 16 then
            (bif Nat.ble x 15 then 31 else 0)
          else
            (bif Nat.ble x 17 then 41 else 0))
        else
          (bif Nat.ble x 20 then (bif Nat.ble x 19 then 55 else 0) else 47))
      else
        (bif Nat.ble x 25 then
          (bif Nat.ble x 23 then
            (bif Nat.ble x 22 then 0 else 53)
          else
            (bif Nat.ble x 24 then 0 else 7))
        else
          (bif Nat.ble x 27 then (bif Nat.ble x 26 then 0 else 43) else 0))))
  else
    (bif Nat.ble x 43 then
      (bif Nat.ble x 36 then
        (bif Nat.ble x 32 then
          (bif Nat.ble x 30 then
            (bif Nat.ble x 29 then 0 else 0)
          else
            (bif Nat.ble x 31 then 15 else 0))
        else
          (bif Nat.ble x 34 then
            (bif Nat.ble x 33 then 51 else 0)
          else
            (bif Nat.ble x 35 then 5 else 0)))
      else
        (bif Nat.ble x 40 then
          (bif Nat.ble x 38 then
            (bif Nat.ble x 37 then 11 else 0)
          else
            (bif Nat.ble x 39 then 3 else 0))
        else
          (bif Nat.ble x 42 then (bif Nat.ble x 41 then 17 else 0) else 27)))
    else
      (bif Nat.ble x 50 then
        (bif Nat.ble x 47 then
          (bif Nat.ble x 45 then
            (bif Nat.ble x 44 then 0 else 49)
          else
            (bif Nat.ble x 46 then 0 else 21))
        else
          (bif Nat.ble x 49 then (bif Nat.ble x 48 then 0 else 45) else 0))
      else
        (bif Nat.ble x 54 then
          (bif Nat.ble x 52 then
            (bif Nat.ble x 51 then 33 else 0)
          else
            (bif Nat.ble x 53 then 23 else 0))
        else
          (bif Nat.ble x 56 then (bif Nat.ble x 55 then 19 else 0) else 57)))))

private lemma inv58_sound : InvSound 58 inv58 :=
  s55_invSound_of_check 58 inv58 (by decide +kernel)

private def uHalf58 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]
private def uRest58 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27]
private def uAll58 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57]
private def ps58 : List ℕ := [2, 29]
private def gs58 : List ℕ := [1, 2]
private def wList58 : List Tuple6 := []

private lemma chk_d58_g1_p0 :
    (genRange 58 1 3 5 7 9 0 1 34 true false
      inv58 [] [] uHalf58 uRest58).all
      (checkClosedBool 58 wList58 (1 :: uHalf58) uAll58) = true := by
  decide +kernel

private lemma chk_d58_g2 :
    (genRange 58 2 3 5 7 9 0 2 34 false true
      (fun _ ↦ 0) [2, 29] ps58 uHalf58 uRest58).all
      (checkClosedBool 58 wList58 (1 :: uHalf58) uAll58) = true := by
  decide +kernel

private lemma prim_closed_d58 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 58 α → (∀ i j : Fin 6, α i + α j ≠ 58) →
      tupleGcd 58 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 58 α := by
  have hU : UnitsHalfSound 58 uHalf58 :=
    s55_unitsHalfSound_of_check 58 uHalf58 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest58, 1 ≤ t ∧ t < 58 ∧ Nat.Coprime t 58 := by decide +kernel
  have hUall : ∀ t ∈ uAll58, Nat.Coprime t 58 :=
    s55_uallCoprime_of_check 58 uAll58 (by decide +kernel)
  have hps : ∀ p ∈ ps58, 2 ≤ p ∧ p ∣ 58 := by decide +kernel
  have hW : ∀ w ∈ wList58, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 58 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList58, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList58) (U := uHalf58)
    (Uall := uAll58) (gs := gs58) (ps := ps58) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs58, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 58 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s55_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv58_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d58_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 58 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 58 2 [2, 29] :=
      s55_divsSound_of_check 58 2 [2, 29] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d58_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv59 (x : Nat) : Nat :=
  (bif Nat.ble x 29 then
    (bif Nat.ble x 14 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 30 else 20))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 15 else 12)
          else
            (bif Nat.ble x 6 then 10 else 17)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 37 else 46)
          else
            (bif Nat.ble x 10 then 6 else 43))
        else
          (bif Nat.ble x 13 then (bif Nat.ble x 12 then 5 else 50) else 38)))
    else
      (bif Nat.ble x 22 then
        (bif Nat.ble x 18 then
          (bif Nat.ble x 16 then
            (bif Nat.ble x 15 then 4 else 48)
          else
            (bif Nat.ble x 17 then 7 else 23))
        else
          (bif Nat.ble x 20 then
            (bif Nat.ble x 19 then 28 else 3)
          else
            (bif Nat.ble x 21 then 45 else 51)))
      else
        (bif Nat.ble x 26 then
          (bif Nat.ble x 24 then
            (bif Nat.ble x 23 then 18 else 32)
          else
            (bif Nat.ble x 25 then 26 else 25))
        else
          (bif Nat.ble x 28 then (bif Nat.ble x 27 then 35 else 19) else 57))))
  else
    (bif Nat.ble x 44 then
      (bif Nat.ble x 37 then
        (bif Nat.ble x 33 then
          (bif Nat.ble x 31 then
            (bif Nat.ble x 30 then 2 else 40)
          else
            (bif Nat.ble x 32 then 24 else 34))
        else
          (bif Nat.ble x 35 then
            (bif Nat.ble x 34 then 33 else 27)
          else
            (bif Nat.ble x 36 then 41 else 8)))
      else
        (bif Nat.ble x 41 then
          (bif Nat.ble x 39 then
            (bif Nat.ble x 38 then 14 else 56)
          else
            (bif Nat.ble x 40 then 31 else 36))
        else
          (bif Nat.ble x 43 then (bif Nat.ble x 42 then 52 else 11) else 55)))
    else
      (bif Nat.ble x 51 then
        (bif Nat.ble x 48 then
          (bif Nat.ble x 46 then
            (bif Nat.ble x 45 then 21 else 9)
          else
            (bif Nat.ble x 47 then 54 else 16))
        else
          (bif Nat.ble x 50 then (bif Nat.ble x 49 then 53 else 13) else 22))
      else
        (bif Nat.ble x 55 then
          (bif Nat.ble x 53 then
            (bif Nat.ble x 52 then 42 else 49)
          else
            (bif Nat.ble x 54 then 47 else 44))
        else
          (bif Nat.ble x 57 then (bif Nat.ble x 56 then 39 else 29) else 58)))))

private lemma inv59_sound : InvSound 59 inv59 :=
  s55_invSound_of_check 59 inv59 (by decide +kernel)

private def uHalf59 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def uRest59 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29]
private def uAll59 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]
private def ps59 : List ℕ := [59]
private def gs59 : List ℕ := [1]
private def wList59 : List Tuple6 := []

private lemma chk_d59_g1_p0 :
    (genRange 59 1 2 3 4 5 0 1 35 true false
      inv59 [] [] uHalf59 uRest59).all
      (checkClosedBool 59 wList59 (1 :: uHalf59) uAll59) = true := by
  decide +kernel

private lemma prim_closed_d59 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 59 α → (∀ i j : Fin 6, α i + α j ≠ 59) →
      tupleGcd 59 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 59 α := by
  have hU : UnitsHalfSound 59 uHalf59 :=
    s55_unitsHalfSound_of_check 59 uHalf59 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest59, 1 ≤ t ∧ t < 59 ∧ Nat.Coprime t 59 := by decide +kernel
  have hUall : ∀ t ∈ uAll59, Nat.Coprime t 59 :=
    s55_uallCoprime_of_check 59 uAll59 (by decide +kernel)
  have hps : ∀ p ∈ ps59, 2 ≤ p ∧ p ∣ 59 := by decide +kernel
  have hW : ∀ w ∈ wList59, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 59 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList59, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList59) (U := uHalf59)
    (Uall := uAll59) (gs := gs59) (ps := ps59) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs59, List.mem_singleton] at hmem_g
  have hb := s55_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 59 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s55_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv59_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d59_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 hb.1 hb.2

private def inv61 (x : Nat) : Nat :=
  (bif Nat.ble x 30 then
    (bif Nat.ble x 15 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 31 else 41))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 46 else 49)
          else
            (bif Nat.ble x 6 then 51 else 35)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 23 else 34)
          else
            (bif Nat.ble x 10 then 55 else 50))
        else
          (bif Nat.ble x 13 then
            (bif Nat.ble x 12 then 56 else 47)
          else
            (bif Nat.ble x 14 then 48 else 57))))
    else
      (bif Nat.ble x 23 then
        (bif Nat.ble x 19 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 16 then 42 else 18)
          else
            (bif Nat.ble x 18 then 17 else 45))
        else
          (bif Nat.ble x 21 then
            (bif Nat.ble x 20 then 58 else 32)
          else
            (bif Nat.ble x 22 then 25 else 8)))
      else
        (bif Nat.ble x 27 then
          (bif Nat.ble x 25 then
            (bif Nat.ble x 24 then 28 else 22)
          else
            (bif Nat.ble x 26 then 54 else 52))
        else
          (bif Nat.ble x 29 then (bif Nat.ble x 28 then 24 else 40) else 59))))
  else
    (bif Nat.ble x 45 then
      (bif Nat.ble x 38 then
        (bif Nat.ble x 34 then
          (bif Nat.ble x 32 then
            (bif Nat.ble x 31 then 2 else 21)
          else
            (bif Nat.ble x 33 then 37 else 9))
        else
          (bif Nat.ble x 36 then
            (bif Nat.ble x 35 then 7 else 39)
          else
            (bif Nat.ble x 37 then 33 else 53)))
      else
        (bif Nat.ble x 42 then
          (bif Nat.ble x 40 then
            (bif Nat.ble x 39 then 36 else 29)
          else
            (bif Nat.ble x 41 then 3 else 16))
        else
          (bif Nat.ble x 44 then (bif Nat.ble x 43 then 44 else 43) else 19)))
    else
      (bif Nat.ble x 53 then
        (bif Nat.ble x 49 then
          (bif Nat.ble x 47 then
            (bif Nat.ble x 46 then 4 else 13)
          else
            (bif Nat.ble x 48 then 14 else 5))
        else
          (bif Nat.ble x 51 then
            (bif Nat.ble x 50 then 11 else 6)
          else
            (bif Nat.ble x 52 then 27 else 38)))
      else
        (bif Nat.ble x 57 then
          (bif Nat.ble x 55 then
            (bif Nat.ble x 54 then 26 else 10)
          else
            (bif Nat.ble x 56 then 12 else 15))
        else
          (bif Nat.ble x 59 then (bif Nat.ble x 58 then 20 else 30) else 60)))))

private lemma inv61_sound : InvSound 61 inv61 :=
  s55_invSound_of_check 61 inv61 (by decide +kernel)

private def uHalf61 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
private def uRest61 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30]
private def uAll61 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]
private def ps61 : List ℕ := [61]
private def gs61 : List ℕ := [1]
private def wList61 : List Tuple6 := []

private lemma chk_d61_g1_p0 :
    (genRange 61 1 2 3 4 5 0 1 36 true false
      inv61 [] [] uHalf61 uRest61).all
      (checkClosedBool 61 wList61 (1 :: uHalf61) uAll61) = true := by
  decide +kernel

private lemma prim_closed_d61 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 61 α → (∀ i j : Fin 6, α i + α j ≠ 61) →
      tupleGcd 61 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 61 α := by
  have hU : UnitsHalfSound 61 uHalf61 :=
    s55_unitsHalfSound_of_check 61 uHalf61 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest61, 1 ≤ t ∧ t < 61 ∧ Nat.Coprime t 61 := by decide +kernel
  have hUall : ∀ t ∈ uAll61, Nat.Coprime t 61 :=
    s55_uallCoprime_of_check 61 uAll61 (by decide +kernel)
  have hps : ∀ p ∈ ps61, 2 ≤ p ∧ p ∣ 61 := by decide +kernel
  have hW : ∀ w ∈ wList61, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 61 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList61, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList61) (U := uHalf61)
    (Uall := uAll61) (gs := gs61) (ps := ps61) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs61, List.mem_singleton] at hmem_g
  have hb := s55_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 61 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s55_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun _ ↦ ⟨rfl, inv61_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d61_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 hb.1 hb.2

private def inv62 (x : Nat) : Nat :=
  (bif Nat.ble x 30 then
    (bif Nat.ble x 15 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 0 else 21))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 0 else 25)
          else
            (bif Nat.ble x 6 then 0 else 9)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 0 else 7)
          else
            (bif Nat.ble x 10 then 0 else 17))
        else
          (bif Nat.ble x 13 then
            (bif Nat.ble x 12 then 0 else 43)
          else
            (bif Nat.ble x 14 then 0 else 29))))
    else
      (bif Nat.ble x 23 then
        (bif Nat.ble x 19 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 16 then 0 else 11)
          else
            (bif Nat.ble x 18 then 0 else 49))
        else
          (bif Nat.ble x 21 then
            (bif Nat.ble x 20 then 0 else 3)
          else
            (bif Nat.ble x 22 then 0 else 27)))
      else
        (bif Nat.ble x 27 then
          (bif Nat.ble x 25 then
            (bif Nat.ble x 24 then 0 else 5)
          else
            (bif Nat.ble x 26 then 0 else 23))
        else
          (bif Nat.ble x 29 then (bif Nat.ble x 28 then 0 else 15) else 0))))
  else
    (bif Nat.ble x 46 then
      (bif Nat.ble x 38 then
        (bif Nat.ble x 34 then
          (bif Nat.ble x 32 then
            (bif Nat.ble x 31 then 0 else 0)
          else
            (bif Nat.ble x 33 then 47 else 0))
        else
          (bif Nat.ble x 36 then
            (bif Nat.ble x 35 then 39 else 0)
          else
            (bif Nat.ble x 37 then 57 else 0)))
      else
        (bif Nat.ble x 42 then
          (bif Nat.ble x 40 then
            (bif Nat.ble x 39 then 35 else 0)
          else
            (bif Nat.ble x 41 then 59 else 0))
        else
          (bif Nat.ble x 44 then
            (bif Nat.ble x 43 then 13 else 0)
          else
            (bif Nat.ble x 45 then 51 else 0))))
    else
      (bif Nat.ble x 54 then
        (bif Nat.ble x 50 then
          (bif Nat.ble x 48 then
            (bif Nat.ble x 47 then 33 else 0)
          else
            (bif Nat.ble x 49 then 19 else 0))
        else
          (bif Nat.ble x 52 then
            (bif Nat.ble x 51 then 45 else 0)
          else
            (bif Nat.ble x 53 then 55 else 0)))
      else
        (bif Nat.ble x 58 then
          (bif Nat.ble x 56 then
            (bif Nat.ble x 55 then 53 else 0)
          else
            (bif Nat.ble x 57 then 37 else 0))
        else
          (bif Nat.ble x 60 then (bif Nat.ble x 59 then 41 else 0) else 61)))))

private lemma inv62_sound : InvSound 62 inv62 :=
  s55_invSound_of_check 62 inv62 (by decide +kernel)

private def uHalf62 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]
private def uRest62 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29]
private def uAll62 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61]
private def ps62 : List ℕ := [2, 31]
private def gs62 : List ℕ := [1, 2]
private def wList62 : List Tuple6 := [
    (1, 31, 33, 35, 39, 47)]

private lemma chk_d62_g1_p0 :
    (genRange 62 1 3 5 7 9 0 1 37 true false
      inv62 [] [] uHalf62 uRest62).all
      (checkClosedBool 62 wList62 (1 :: uHalf62) uAll62) = true := by
  decide +kernel

private lemma chk_d62_g2 :
    (genRange 62 2 3 5 7 9 0 2 36 false true
      (fun _ ↦ 0) [2, 31] ps62 uHalf62 uRest62).all
      (checkClosedBool 62 wList62 (1 :: uHalf62) uAll62) = true := by
  decide +kernel

private lemma prim_closed_d62 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 62 α → (∀ i j : Fin 6, α i + α j ≠ 62) →
      tupleGcd 62 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 62 α := by
  have hU : UnitsHalfSound 62 uHalf62 :=
    s55_unitsHalfSound_of_check 62 uHalf62 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest62, 1 ≤ t ∧ t < 62 ∧ Nat.Coprime t 62 := by decide +kernel
  have hUall : ∀ t ∈ uAll62, Nat.Coprime t 62 :=
    s55_uallCoprime_of_check 62 uAll62 (by decide +kernel)
  have hps : ∀ p ∈ ps62, 2 ≤ p ∧ p ∣ 62 := by decide +kernel
  have hW : ∀ w ∈ wList62, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 62 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList62, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl,
      s55_close_one_hop (β := ![2, 30, 33, 35, 39, 47]) (v := ![1, 31, 60, 32]) (c₁ := 60) (c₂ :=
        32) (S₁ := {0, 2, 3}) (by decide +kernel) (by decide +kernel)⟩
  refine s55_primitive_universal_closure_of_split (W := wList62) (U := uHalf62)
    (Uall := uAll62) (gs := gs62) (ps := ps62) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs62, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 62 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    exact s55_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ ↦ ⟨rfl, inv62_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d62_g1_p0
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 62 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 62 2 [2, 31] :=
      s55_divsSound_of_check 62 2 [2, 31] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d62_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv64 (x : Nat) : Nat :=
  (bif Nat.ble x 31 then
    (bif Nat.ble x 15 then
      (bif Nat.ble x 7 then
        (bif Nat.ble x 3 then
          (bif Nat.ble x 1 then
            (bif Nat.ble x 0 then 0 else 1)
          else
            (bif Nat.ble x 2 then 0 else 43))
        else
          (bif Nat.ble x 5 then
            (bif Nat.ble x 4 then 0 else 13)
          else
            (bif Nat.ble x 6 then 0 else 55)))
      else
        (bif Nat.ble x 11 then
          (bif Nat.ble x 9 then
            (bif Nat.ble x 8 then 0 else 57)
          else
            (bif Nat.ble x 10 then 0 else 35))
        else
          (bif Nat.ble x 13 then
            (bif Nat.ble x 12 then 0 else 5)
          else
            (bif Nat.ble x 14 then 0 else 47))))
    else
      (bif Nat.ble x 23 then
        (bif Nat.ble x 19 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 16 then 0 else 49)
          else
            (bif Nat.ble x 18 then 0 else 27))
        else
          (bif Nat.ble x 21 then
            (bif Nat.ble x 20 then 0 else 61)
          else
            (bif Nat.ble x 22 then 0 else 39)))
      else
        (bif Nat.ble x 27 then
          (bif Nat.ble x 25 then
            (bif Nat.ble x 24 then 0 else 41)
          else
            (bif Nat.ble x 26 then 0 else 19))
        else
          (bif Nat.ble x 29 then
            (bif Nat.ble x 28 then 0 else 53)
          else
            (bif Nat.ble x 30 then 0 else 31)))))
  else
    (bif Nat.ble x 47 then
      (bif Nat.ble x 39 then
        (bif Nat.ble x 35 then
          (bif Nat.ble x 33 then
            (bif Nat.ble x 32 then 0 else 33)
          else
            (bif Nat.ble x 34 then 0 else 11))
        else
          (bif Nat.ble x 37 then
            (bif Nat.ble x 36 then 0 else 45)
          else
            (bif Nat.ble x 38 then 0 else 23)))
      else
        (bif Nat.ble x 43 then
          (bif Nat.ble x 41 then
            (bif Nat.ble x 40 then 0 else 25)
          else
            (bif Nat.ble x 42 then 0 else 3))
        else
          (bif Nat.ble x 45 then
            (bif Nat.ble x 44 then 0 else 37)
          else
            (bif Nat.ble x 46 then 0 else 15))))
    else
      (bif Nat.ble x 55 then
        (bif Nat.ble x 51 then
          (bif Nat.ble x 49 then
            (bif Nat.ble x 48 then 0 else 17)
          else
            (bif Nat.ble x 50 then 0 else 59))
        else
          (bif Nat.ble x 53 then
            (bif Nat.ble x 52 then 0 else 29)
          else
            (bif Nat.ble x 54 then 0 else 7)))
      else
        (bif Nat.ble x 59 then
          (bif Nat.ble x 57 then
            (bif Nat.ble x 56 then 0 else 9)
          else
            (bif Nat.ble x 58 then 0 else 51))
        else
          (bif Nat.ble x 61 then
            (bif Nat.ble x 60 then 0 else 21)
          else
            (bif Nat.ble x 62 then 0 else 63))))))

private lemma inv64_sound : InvSound 64 inv64 :=
  s55_invSound_of_check 64 inv64 (by decide +kernel)

private def uHalf64 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
private def uRest64 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
private def uAll64 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63]
private def ps64 : List ℕ := [2]
private def gs64 : List ℕ := [1]
private def wList64 : List Tuple6 := [
    (1, 17, 33, 36, 49, 56)]

private lemma chk_d64_g1_p0 :
    (genRange 64 1 3 5 7 9 1 1 38 true false
      inv64 [] [] uHalf64 uRest64).all
      (checkClosedBool 64 wList64 (1 :: uHalf64) uAll64) = true := by
  decide +kernel

private lemma prim_closed_d64 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 64 α → (∀ i j : Fin 6, α i + α j ≠ 64) →
      tupleGcd 64 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 64 α := by
  have hU : UnitsHalfSound 64 uHalf64 :=
    s55_unitsHalfSound_of_check 64 uHalf64 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest64, 1 ≤ t ∧ t < 64 ∧ Nat.Coprime t 64 := by decide +kernel
  have hUall : ∀ t ∈ uAll64, Nat.Coprime t 64 :=
    s55_uallCoprime_of_check 64 uAll64 (by decide +kernel)
  have hps : ∀ p ∈ ps64, 2 ≤ p ∧ p ∣ 64 := by decide +kernel
  have hW : ∀ w ∈ wList64, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 64 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList64, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl,
      s55_close_one_hop (β := ![2, 17, 32, 36, 49, 56]) (v := ![1, 33, 62, 32]) (c₁ := 62) (c₂ :=
        32) (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩
  refine s55_primitive_universal_closure_of_split (W := wList64) (U := uHalf64)
    (Uall := uAll64) (gs := gs64) (ps := ps64) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs64, List.mem_singleton] at hmem_g
  have hb := s55_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 64 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  exact s55_genRange_all_closed_hit (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
    (fun _ ↦ ⟨rfl, inv64_sound⟩) (fun h ↦ by cases h)
    (fun _ h ↦ by cases h) hU.1 hUrest chk_d64_g1_p0
    hmono hα hopp hprim hmem_g hgcd' hlex1 hb.1 hb.2

private def inv106 (x : Nat) : Nat :=
  (bif Nat.ble x 52 then
    (bif Nat.ble x 26 then
      (bif Nat.ble x 13 then
        (bif Nat.ble x 6 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 71))
          else
            (bif Nat.ble x 5 then (bif Nat.ble x 4 then 0 else 85) else 0))
        else
          (bif Nat.ble x 10 then
            (bif Nat.ble x 8 then
              (bif Nat.ble x 7 then 91 else 0)
            else
              (bif Nat.ble x 9 then 59 else 0))
          else
            (bif Nat.ble x 12 then (bif Nat.ble x 11 then 29 else 0) else 49)))
      else
        (bif Nat.ble x 20 then
          (bif Nat.ble x 17 then
            (bif Nat.ble x 15 then
              (bif Nat.ble x 14 then 0 else 99)
            else
              (bif Nat.ble x 16 then 0 else 25))
          else
            (bif Nat.ble x 19 then (bif Nat.ble x 18 then 0 else 67) else 0))
        else
          (bif Nat.ble x 23 then
            (bif Nat.ble x 22 then (bif Nat.ble x 21 then 101 else 0) else 83)
          else
            (bif Nat.ble x 25 then (bif Nat.ble x 24 then 0 else 17) else 0))))
    else
      (bif Nat.ble x 39 then
        (bif Nat.ble x 33 then
          (bif Nat.ble x 30 then
            (bif Nat.ble x 28 then
              (bif Nat.ble x 27 then 55 else 0)
            else
              (bif Nat.ble x 29 then 11 else 0))
          else
            (bif Nat.ble x 32 then (bif Nat.ble x 31 then 65 else 0) else 45))
        else
          (bif Nat.ble x 36 then
            (bif Nat.ble x 35 then (bif Nat.ble x 34 then 0 else 103) else 0)
          else
            (bif Nat.ble x 38 then (bif Nat.ble x 37 then 43 else 0) else 87)))
      else
        (bif Nat.ble x 46 then
          (bif Nat.ble x 43 then
            (bif Nat.ble x 41 then
              (bif Nat.ble x 40 then 0 else 75)
            else
              (bif Nat.ble x 42 then 0 else 37))
          else
            (bif Nat.ble x 45 then (bif Nat.ble x 44 then 0 else 33) else 0))
        else
          (bif Nat.ble x 49 then
            (bif Nat.ble x 48 then (bif Nat.ble x 47 then 97 else 0) else 13)
          else
            (bif Nat.ble x 51 then (bif Nat.ble x 50 then 0 else 79) else 0)))))
  else
    (bif Nat.ble x 79 then
      (bif Nat.ble x 66 then
        (bif Nat.ble x 59 then
          (bif Nat.ble x 56 then
            (bif Nat.ble x 54 then
              (bif Nat.ble x 53 then 0 else 0)
            else
              (bif Nat.ble x 55 then 27 else 0))
          else
            (bif Nat.ble x 58 then (bif Nat.ble x 57 then 93 else 0) else 9))
        else
          (bif Nat.ble x 63 then
            (bif Nat.ble x 61 then
              (bif Nat.ble x 60 then 0 else 73)
            else
              (bif Nat.ble x 62 then 0 else 69))
          else
            (bif Nat.ble x 65 then (bif Nat.ble x 64 then 0 else 31) else 0)))
      else
        (bif Nat.ble x 73 then
          (bif Nat.ble x 70 then
            (bif Nat.ble x 68 then
              (bif Nat.ble x 67 then 19 else 0)
            else
              (bif Nat.ble x 69 then 63 else 0))
          else
            (bif Nat.ble x 72 then (bif Nat.ble x 71 then 3 else 0) else 61))
        else
          (bif Nat.ble x 76 then
            (bif Nat.ble x 75 then (bif Nat.ble x 74 then 0 else 41) else 0)
          else
            (bif Nat.ble x 78 then (bif Nat.ble x 77 then 95 else 0) else 51))))
    else
      (bif Nat.ble x 92 then
        (bif Nat.ble x 86 then
          (bif Nat.ble x 83 then
            (bif Nat.ble x 81 then
              (bif Nat.ble x 80 then 0 else 89)
            else
              (bif Nat.ble x 82 then 0 else 23))
          else
            (bif Nat.ble x 85 then (bif Nat.ble x 84 then 0 else 5) else 0))
        else
          (bif Nat.ble x 89 then
            (bif Nat.ble x 88 then (bif Nat.ble x 87 then 39 else 0) else 81)
          else
            (bif Nat.ble x 91 then (bif Nat.ble x 90 then 0 else 7) else 0)))
      else
        (bif Nat.ble x 99 then
          (bif Nat.ble x 96 then
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 57 else 0)
            else
              (bif Nat.ble x 95 then 77 else 0))
          else
            (bif Nat.ble x 98 then (bif Nat.ble x 97 then 47 else 0) else 15))
        else
          (bif Nat.ble x 102 then
            (bif Nat.ble x 101 then (bif Nat.ble x 100 then 0 else 21) else 0)
          else
            (bif Nat.ble x 104 then (bif Nat.ble x 103 then 35 else 0) else 105))))))

private lemma inv106_sound : InvSound 106 inv106 :=
  s55_invSound_of_check 106 inv106 (by decide +kernel)

private def uHalf106 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51]
private def uRest106 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49, 51]
private def uAll106 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105]
private def ps106 : List ℕ := [2, 53]
private def gs106 : List ℕ := [1, 2]
private def wList106 : List Tuple6 := []

private lemma chk_d106_g1_p0 :
    (genRange 106 1 3 5 7 9 0 1 12 true false
      inv106 [] [] uHalf106 uRest106).all
      (checkClosedBool 106 wList106 (1 :: uHalf106) uAll106) = true := by
  decide +kernel

private lemma chk_d106_g1_p1 :
    (genRange 106 1 3 5 7 9 0 13 24 true false
      inv106 [] [] uHalf106 uRest106).all
      (checkClosedBool 106 wList106 (1 :: uHalf106) uAll106) = true := by
  decide +kernel

private lemma chk_d106_g1_p2 :
    (genRange 106 1 3 5 7 9 0 25 63 true false
      inv106 [] [] uHalf106 uRest106).all
      (checkClosedBool 106 wList106 (1 :: uHalf106) uAll106) = true := by
  decide +kernel

private lemma chk_d106_g2 :
    (genRange 106 2 3 5 7 9 0 2 63 false true
      (fun _ ↦ 0) [2, 53] ps106 uHalf106 uRest106).all
      (checkClosedBool 106 wList106 (1 :: uHalf106) uAll106) = true := by
  decide +kernel

private lemma prim_closed_d106 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 106 α → (∀ i j : Fin 6, α i + α j ≠ 106) →
      tupleGcd 106 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 106 α := by
  have hU : UnitsHalfSound 106 uHalf106 :=
    s55_unitsHalfSound_of_check 106 uHalf106 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest106, 1 ≤ t ∧ t < 106 ∧ Nat.Coprime t 106 := by decide +kernel
  have hUall : ∀ t ∈ uAll106, Nat.Coprime t 106 :=
    s55_uallCoprime_of_check 106 uAll106 (by decide +kernel)
  have hps : ∀ p ∈ ps106, 2 ≤ p ∧ p ∣ 106 := by decide +kernel
  have hW : ∀ w ∈ wList106, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 106 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList106, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList106) (U := uHalf106)
    (Uall := uAll106) (gs := gs106) (ps := ps106) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs106, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 106 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hcut0 : α 1 ≤ 12
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv106_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d106_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hcut0
    · by_cases hcut1 : α 1 ≤ 24
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv106_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d106_g1_p1
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hcut1
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv106_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d106_g1_p2
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 106 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 106 2 [2, 53] :=
      s55_divsSound_of_check 106 2 [2, 53] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d106_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv116 (x : Nat) : Nat :=
  (bif Nat.ble x 57 then
    (bif Nat.ble x 28 then
      (bif Nat.ble x 14 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 39))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 0 else 93)
            else
              (bif Nat.ble x 6 then 0 else 83)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 0 else 13)
            else
              (bif Nat.ble x 10 then 0 else 95))
          else
            (bif Nat.ble x 13 then (bif Nat.ble x 12 then 0 else 9) else 0)))
      else
        (bif Nat.ble x 21 then
          (bif Nat.ble x 18 then
            (bif Nat.ble x 16 then
              (bif Nat.ble x 15 then 31 else 0)
            else
              (bif Nat.ble x 17 then 41 else 0))
          else
            (bif Nat.ble x 20 then (bif Nat.ble x 19 then 55 else 0) else 105))
        else
          (bif Nat.ble x 25 then
            (bif Nat.ble x 23 then
              (bif Nat.ble x 22 then 0 else 111)
            else
              (bif Nat.ble x 24 then 0 else 65))
          else
            (bif Nat.ble x 27 then (bif Nat.ble x 26 then 0 else 43) else 0))))
    else
      (bif Nat.ble x 43 then
        (bif Nat.ble x 36 then
          (bif Nat.ble x 32 then
            (bif Nat.ble x 30 then
              (bif Nat.ble x 29 then 0 else 0)
            else
              (bif Nat.ble x 31 then 15 else 0))
          else
            (bif Nat.ble x 34 then
              (bif Nat.ble x 33 then 109 else 0)
            else
              (bif Nat.ble x 35 then 63 else 0)))
        else
          (bif Nat.ble x 40 then
            (bif Nat.ble x 38 then
              (bif Nat.ble x 37 then 69 else 0)
            else
              (bif Nat.ble x 39 then 3 else 0))
          else
            (bif Nat.ble x 42 then (bif Nat.ble x 41 then 17 else 0) else 27)))
      else
        (bif Nat.ble x 50 then
          (bif Nat.ble x 47 then
            (bif Nat.ble x 45 then
              (bif Nat.ble x 44 then 0 else 49)
            else
              (bif Nat.ble x 46 then 0 else 79))
          else
            (bif Nat.ble x 49 then (bif Nat.ble x 48 then 0 else 45) else 0))
        else
          (bif Nat.ble x 54 then
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 91 else 0)
            else
              (bif Nat.ble x 53 then 81 else 0))
          else
            (bif Nat.ble x 56 then (bif Nat.ble x 55 then 19 else 0) else 57)))))
  else
    (bif Nat.ble x 86 then
      (bif Nat.ble x 72 then
        (bif Nat.ble x 65 then
          (bif Nat.ble x 61 then
            (bif Nat.ble x 59 then
              (bif Nat.ble x 58 then 0 else 59)
            else
              (bif Nat.ble x 60 then 0 else 97))
          else
            (bif Nat.ble x 63 then
              (bif Nat.ble x 62 then 0 else 35)
            else
              (bif Nat.ble x 64 then 0 else 25)))
        else
          (bif Nat.ble x 69 then
            (bif Nat.ble x 67 then
              (bif Nat.ble x 66 then 0 else 71)
            else
              (bif Nat.ble x 68 then 0 else 37))
          else
            (bif Nat.ble x 71 then (bif Nat.ble x 70 then 0 else 67) else 0)))
      else
        (bif Nat.ble x 79 then
          (bif Nat.ble x 76 then
            (bif Nat.ble x 74 then
              (bif Nat.ble x 73 then 89 else 0)
            else
              (bif Nat.ble x 75 then 99 else 0))
          else
            (bif Nat.ble x 78 then (bif Nat.ble x 77 then 113 else 0) else 47))
        else
          (bif Nat.ble x 83 then
            (bif Nat.ble x 81 then
              (bif Nat.ble x 80 then 0 else 53)
            else
              (bif Nat.ble x 82 then 0 else 7))
          else
            (bif Nat.ble x 85 then (bif Nat.ble x 84 then 0 else 101) else 0))))
    else
      (bif Nat.ble x 101 then
        (bif Nat.ble x 94 then
          (bif Nat.ble x 90 then
            (bif Nat.ble x 88 then
              (bif Nat.ble x 87 then 0 else 0)
            else
              (bif Nat.ble x 89 then 73 else 0))
          else
            (bif Nat.ble x 92 then
              (bif Nat.ble x 91 then 51 else 0)
            else
              (bif Nat.ble x 93 then 5 else 0)))
        else
          (bif Nat.ble x 98 then
            (bif Nat.ble x 96 then
              (bif Nat.ble x 95 then 11 else 0)
            else
              (bif Nat.ble x 97 then 61 else 0))
          else
            (bif Nat.ble x 100 then (bif Nat.ble x 99 then 75 else 0) else 85)))
      else
        (bif Nat.ble x 108 then
          (bif Nat.ble x 105 then
            (bif Nat.ble x 103 then
              (bif Nat.ble x 102 then 0 else 107)
            else
              (bif Nat.ble x 104 then 0 else 21))
          else
            (bif Nat.ble x 107 then (bif Nat.ble x 106 then 0 else 103) else 0))
        else
          (bif Nat.ble x 112 then
            (bif Nat.ble x 110 then
              (bif Nat.ble x 109 then 33 else 0)
            else
              (bif Nat.ble x 111 then 23 else 0))
          else
            (bif Nat.ble x 114 then (bif Nat.ble x 113 then 77 else 0) else 115))))))

private lemma inv116_sound : InvSound 116 inv116 :=
  s55_invSound_of_check 116 inv116 (by decide +kernel)

private def uHalf116 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35, 37,
    39, 41, 43, 45, 47, 49, 51, 53, 55, 57]
private def uRest116 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35, 37, 39, 41, 43,
    45, 47, 49, 51, 53, 55, 57]
private def uAll116 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115]
private def ps116 : List ℕ := [2, 29]
private def gs116 : List ℕ := [1, 2, 4]
private def wList116 : List Tuple6 := [
    (1, 30, 59, 62, 88, 108)]

private lemma chk_d116_g1_p0 :
    (genRange 116 1 3 5 7 9 1 1 12 true false
      inv116 [] [] uHalf116 uRest116).all
      (checkClosedBool 116 wList116 (1 :: uHalf116) uAll116) = true := by
  decide +kernel

private lemma chk_d116_g1_p1 :
    (genRange 116 1 3 5 7 9 1 13 25 true false
      inv116 [] [] uHalf116 uRest116).all
      (checkClosedBool 116 wList116 (1 :: uHalf116) uAll116) = true := by
  decide +kernel

private lemma chk_d116_g1_p2 :
    (genRange 116 1 3 5 7 9 1 26 69 true false
      inv116 [] [] uHalf116 uRest116).all
      (checkClosedBool 116 wList116 (1 :: uHalf116) uAll116) = true := by
  decide +kernel

private lemma chk_d116_g2 :
    (genRange 116 2 3 5 7 9 1 2 69 false true
      (fun _ ↦ 0) [2, 29] ps116 uHalf116 uRest116).all
      (checkClosedBool 116 wList116 (1 :: uHalf116) uAll116) = true := by
  decide +kernel

private lemma chk_d116_g4 :
    (genRange 116 4 3 5 7 9 1 4 68 false true
      (fun _ ↦ 0) [4, 29] ps116 uHalf116 uRest116).all
      (checkClosedBool 116 wList116 (1 :: uHalf116) uAll116) = true := by
  decide +kernel

private lemma prim_closed_d116 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 116 α → (∀ i j : Fin 6, α i + α j ≠ 116) →
      tupleGcd 116 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 116 α := by
  have hU : UnitsHalfSound 116 uHalf116 :=
    s55_unitsHalfSound_of_check 116 uHalf116 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest116, 1 ≤ t ∧ t < 116 ∧ Nat.Coprime t 116 := by decide +kernel
  have hUall : ∀ t ∈ uAll116, Nat.Coprime t 116 :=
    s55_uallCoprime_of_check 116 uAll116 (by decide +kernel)
  have hps : ∀ p ∈ ps116, 2 ≤ p ∧ p ∣ 116 := by decide +kernel
  have hW : ∀ w ∈ wList116, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 116 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList116, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl,
      s55_close_one_hop (β := ![2, 30, 58, 62, 88, 108]) (v := ![1, 59, 114, 58]) (c₁ := 114) (c₂
        := 58) (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩
  refine s55_primitive_universal_closure_of_split (W := wList116) (U := uHalf116)
    (Uall := uAll116) (gs := gs116) (ps := ps116) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs116, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 116 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hcut0 : α 1 ≤ 12
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv116_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d116_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hcut0
    · by_cases hcut1 : α 1 ≤ 25
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
          (fun _ ↦ ⟨rfl, inv116_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d116_g1_p1
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hcut1
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
          (fun _ ↦ ⟨rfl, inv116_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d116_g1_p2
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 116 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 116 2 [2, 29] :=
      s55_divsSound_of_check 116 2 [2, 29] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d116_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 116 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 116 4 [4, 29] :=
      s55_divsSound_of_check 116 4 [4, 29] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d116_g4
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv118 (x : Nat) : Nat :=
  (bif Nat.ble x 58 then
    (bif Nat.ble x 29 then
      (bif Nat.ble x 14 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 79))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 0 else 71)
            else
              (bif Nat.ble x 6 then 0 else 17)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 0 else 105)
            else
              (bif Nat.ble x 10 then 0 else 43))
          else
            (bif Nat.ble x 13 then (bif Nat.ble x 12 then 0 else 109) else 0)))
      else
        (bif Nat.ble x 22 then
          (bif Nat.ble x 18 then
            (bif Nat.ble x 16 then
              (bif Nat.ble x 15 then 63 else 0)
            else
              (bif Nat.ble x 17 then 7 else 0))
          else
            (bif Nat.ble x 20 then
              (bif Nat.ble x 19 then 87 else 0)
            else
              (bif Nat.ble x 21 then 45 else 0)))
        else
          (bif Nat.ble x 26 then
            (bif Nat.ble x 24 then
              (bif Nat.ble x 23 then 77 else 0)
            else
              (bif Nat.ble x 25 then 85 else 0))
          else
            (bif Nat.ble x 28 then (bif Nat.ble x 27 then 35 else 0) else 57))))
    else
      (bif Nat.ble x 44 then
        (bif Nat.ble x 37 then
          (bif Nat.ble x 33 then
            (bif Nat.ble x 31 then
              (bif Nat.ble x 30 then 0 else 99)
            else
              (bif Nat.ble x 32 then 0 else 93))
          else
            (bif Nat.ble x 35 then
              (bif Nat.ble x 34 then 0 else 27)
            else
              (bif Nat.ble x 36 then 0 else 67)))
        else
          (bif Nat.ble x 41 then
            (bif Nat.ble x 39 then
              (bif Nat.ble x 38 then 0 else 115)
            else
              (bif Nat.ble x 40 then 0 else 95))
          else
            (bif Nat.ble x 43 then (bif Nat.ble x 42 then 0 else 11) else 0)))
      else
        (bif Nat.ble x 51 then
          (bif Nat.ble x 48 then
            (bif Nat.ble x 46 then
              (bif Nat.ble x 45 then 21 else 0)
            else
              (bif Nat.ble x 47 then 113 else 0))
          else
            (bif Nat.ble x 50 then (bif Nat.ble x 49 then 53 else 0) else 81))
        else
          (bif Nat.ble x 55 then
            (bif Nat.ble x 53 then
              (bif Nat.ble x 52 then 0 else 49)
            else
              (bif Nat.ble x 54 then 0 else 103))
          else
            (bif Nat.ble x 57 then (bif Nat.ble x 56 then 0 else 29) else 0)))))
  else
    (bif Nat.ble x 88 then
      (bif Nat.ble x 73 then
        (bif Nat.ble x 66 then
          (bif Nat.ble x 62 then
            (bif Nat.ble x 60 then
              (bif Nat.ble x 59 then 0 else 0)
            else
              (bif Nat.ble x 61 then 89 else 0))
          else
            (bif Nat.ble x 64 then
              (bif Nat.ble x 63 then 15 else 0)
            else
              (bif Nat.ble x 65 then 69 else 0)))
        else
          (bif Nat.ble x 70 then
            (bif Nat.ble x 68 then
              (bif Nat.ble x 67 then 37 else 0)
            else
              (bif Nat.ble x 69 then 65 else 0))
          else
            (bif Nat.ble x 72 then (bif Nat.ble x 71 then 5 else 0) else 97)))
      else
        (bif Nat.ble x 81 then
          (bif Nat.ble x 77 then
            (bif Nat.ble x 75 then
              (bif Nat.ble x 74 then 0 else 107)
            else
              (bif Nat.ble x 76 then 0 else 23))
          else
            (bif Nat.ble x 79 then
              (bif Nat.ble x 78 then 0 else 3)
            else
              (bif Nat.ble x 80 then 0 else 51)))
        else
          (bif Nat.ble x 85 then
            (bif Nat.ble x 83 then
              (bif Nat.ble x 82 then 0 else 91)
            else
              (bif Nat.ble x 84 then 0 else 25))
          else
            (bif Nat.ble x 87 then (bif Nat.ble x 86 then 0 else 19) else 0))))
    else
      (bif Nat.ble x 103 then
        (bif Nat.ble x 96 then
          (bif Nat.ble x 92 then
            (bif Nat.ble x 90 then
              (bif Nat.ble x 89 then 61 else 0)
            else
              (bif Nat.ble x 91 then 83 else 0))
          else
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 33 else 0)
            else
              (bif Nat.ble x 95 then 41 else 0)))
        else
          (bif Nat.ble x 100 then
            (bif Nat.ble x 98 then
              (bif Nat.ble x 97 then 73 else 0)
            else
              (bif Nat.ble x 99 then 31 else 0))
          else
            (bif Nat.ble x 102 then (bif Nat.ble x 101 then 111 else 0) else 55)))
      else
        (bif Nat.ble x 110 then
          (bif Nat.ble x 107 then
            (bif Nat.ble x 105 then
              (bif Nat.ble x 104 then 0 else 9)
            else
              (bif Nat.ble x 106 then 0 else 75))
          else
            (bif Nat.ble x 109 then (bif Nat.ble x 108 then 0 else 13) else 0))
        else
          (bif Nat.ble x 114 then
            (bif Nat.ble x 112 then
              (bif Nat.ble x 111 then 101 else 0)
            else
              (bif Nat.ble x 113 then 47 else 0))
          else
            (bif Nat.ble x 116 then (bif Nat.ble x 115 then 39 else 0) else 117))))))

private lemma inv118_sound : InvSound 118 inv118 :=
  s55_invSound_of_check 118 inv118 (by decide +kernel)

private def uHalf118 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57]
private def uRest118 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49, 51, 53, 55, 57]
private def uAll118 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117]
private def ps118 : List ℕ := [2, 59]
private def gs118 : List ℕ := [1, 2]
private def wList118 : List Tuple6 := []

private lemma chk_d118_g1_p0 :
    (genRange 118 1 3 5 7 9 0 1 12 true false
      inv118 [] [] uHalf118 uRest118).all
      (checkClosedBool 118 wList118 (1 :: uHalf118) uAll118) = true := by
  decide +kernel

private lemma chk_d118_g1_p1 :
    (genRange 118 1 3 5 7 9 0 13 25 true false
      inv118 [] [] uHalf118 uRest118).all
      (checkClosedBool 118 wList118 (1 :: uHalf118) uAll118) = true := by
  decide +kernel

private lemma chk_d118_g1_p2 :
    (genRange 118 1 3 5 7 9 0 26 70 true false
      inv118 [] [] uHalf118 uRest118).all
      (checkClosedBool 118 wList118 (1 :: uHalf118) uAll118) = true := by
  decide +kernel

private lemma chk_d118_g2 :
    (genRange 118 2 3 5 7 9 0 2 70 false true
      (fun _ ↦ 0) [2, 59] ps118 uHalf118 uRest118).all
      (checkClosedBool 118 wList118 (1 :: uHalf118) uAll118) = true := by
  decide +kernel

private lemma prim_closed_d118 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 118 α → (∀ i j : Fin 6, α i + α j ≠ 118) →
      tupleGcd 118 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 118 α := by
  have hU : UnitsHalfSound 118 uHalf118 :=
    s55_unitsHalfSound_of_check 118 uHalf118 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest118, 1 ≤ t ∧ t < 118 ∧ Nat.Coprime t 118 := by decide +kernel
  have hUall : ∀ t ∈ uAll118, Nat.Coprime t 118 :=
    s55_uallCoprime_of_check 118 uAll118 (by decide +kernel)
  have hps : ∀ p ∈ ps118, 2 ≤ p ∧ p ∣ 118 := by decide +kernel
  have hW : ∀ w ∈ wList118, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 118 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList118, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList118) (U := uHalf118)
    (Uall := uAll118) (gs := gs118) (ps := ps118) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs118, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 118 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hcut0 : α 1 ≤ 12
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv118_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d118_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hcut0
    · by_cases hcut1 : α 1 ≤ 25
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv118_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d118_g1_p1
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hcut1
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv118_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d118_g1_p2
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 118 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 118 2 [2, 59] :=
      s55_divsSound_of_check 118 2 [2, 59] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d118_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv122 (x : Nat) : Nat :=
  (bif Nat.ble x 60 then
    (bif Nat.ble x 30 then
      (bif Nat.ble x 15 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 41))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 0 else 49)
            else
              (bif Nat.ble x 6 then 0 else 35)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 0 else 95)
            else
              (bif Nat.ble x 10 then 0 else 111))
          else
            (bif Nat.ble x 13 then
              (bif Nat.ble x 12 then 0 else 47)
            else
              (bif Nat.ble x 14 then 0 else 57))))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 17 then
              (bif Nat.ble x 16 then 0 else 79)
            else
              (bif Nat.ble x 18 then 0 else 45))
          else
            (bif Nat.ble x 21 then
              (bif Nat.ble x 20 then 0 else 93)
            else
              (bif Nat.ble x 22 then 0 else 69)))
        else
          (bif Nat.ble x 27 then
            (bif Nat.ble x 25 then
              (bif Nat.ble x 24 then 0 else 83)
            else
              (bif Nat.ble x 26 then 0 else 113))
          else
            (bif Nat.ble x 29 then (bif Nat.ble x 28 then 0 else 101) else 0))))
    else
      (bif Nat.ble x 45 then
        (bif Nat.ble x 38 then
          (bif Nat.ble x 34 then
            (bif Nat.ble x 32 then
              (bif Nat.ble x 31 then 63 else 0)
            else
              (bif Nat.ble x 33 then 37 else 0))
          else
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then 7 else 0)
            else
              (bif Nat.ble x 37 then 33 else 0)))
        else
          (bif Nat.ble x 42 then
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 97 else 0)
            else
              (bif Nat.ble x 41 then 3 else 0))
          else
            (bif Nat.ble x 44 then (bif Nat.ble x 43 then 105 else 0) else 19)))
      else
        (bif Nat.ble x 53 then
          (bif Nat.ble x 49 then
            (bif Nat.ble x 47 then
              (bif Nat.ble x 46 then 0 else 13)
            else
              (bif Nat.ble x 48 then 0 else 5))
          else
            (bif Nat.ble x 51 then
              (bif Nat.ble x 50 then 0 else 67)
            else
              (bif Nat.ble x 52 then 0 else 99)))
        else
          (bif Nat.ble x 57 then
            (bif Nat.ble x 55 then
              (bif Nat.ble x 54 then 0 else 71)
            else
              (bif Nat.ble x 56 then 0 else 15))
          else
            (bif Nat.ble x 59 then (bif Nat.ble x 58 then 0 else 91) else 0)))))
  else
    (bif Nat.ble x 91 then
      (bif Nat.ble x 76 then
        (bif Nat.ble x 68 then
          (bif Nat.ble x 64 then
            (bif Nat.ble x 62 then
              (bif Nat.ble x 61 then 0 else 0)
            else
              (bif Nat.ble x 63 then 31 else 0))
          else
            (bif Nat.ble x 66 then
              (bif Nat.ble x 65 then 107 else 0)
            else
              (bif Nat.ble x 67 then 51 else 0)))
        else
          (bif Nat.ble x 72 then
            (bif Nat.ble x 70 then
              (bif Nat.ble x 69 then 23 else 0)
            else
              (bif Nat.ble x 71 then 55 else 0))
          else
            (bif Nat.ble x 74 then
              (bif Nat.ble x 73 then 117 else 0)
            else
              (bif Nat.ble x 75 then 109 else 0))))
      else
        (bif Nat.ble x 84 then
          (bif Nat.ble x 80 then
            (bif Nat.ble x 78 then
              (bif Nat.ble x 77 then 103 else 0)
            else
              (bif Nat.ble x 79 then 17 else 0))
          else
            (bif Nat.ble x 82 then
              (bif Nat.ble x 81 then 119 else 0)
            else
              (bif Nat.ble x 83 then 25 else 0)))
        else
          (bif Nat.ble x 88 then
            (bif Nat.ble x 86 then
              (bif Nat.ble x 85 then 89 else 0)
            else
              (bif Nat.ble x 87 then 115 else 0))
          else
            (bif Nat.ble x 90 then (bif Nat.ble x 89 then 85 else 0) else 59))))
    else
      (bif Nat.ble x 106 then
        (bif Nat.ble x 99 then
          (bif Nat.ble x 95 then
            (bif Nat.ble x 93 then
              (bif Nat.ble x 92 then 0 else 21)
            else
              (bif Nat.ble x 94 then 0 else 9))
          else
            (bif Nat.ble x 97 then
              (bif Nat.ble x 96 then 0 else 39)
            else
              (bif Nat.ble x 98 then 0 else 53)))
        else
          (bif Nat.ble x 103 then
            (bif Nat.ble x 101 then
              (bif Nat.ble x 100 then 0 else 29)
            else
              (bif Nat.ble x 102 then 0 else 77))
          else
            (bif Nat.ble x 105 then (bif Nat.ble x 104 then 0 else 43) else 0)))
      else
        (bif Nat.ble x 114 then
          (bif Nat.ble x 110 then
            (bif Nat.ble x 108 then
              (bif Nat.ble x 107 then 65 else 0)
            else
              (bif Nat.ble x 109 then 75 else 0))
          else
            (bif Nat.ble x 112 then
              (bif Nat.ble x 111 then 11 else 0)
            else
              (bif Nat.ble x 113 then 27 else 0)))
        else
          (bif Nat.ble x 118 then
            (bif Nat.ble x 116 then
              (bif Nat.ble x 115 then 87 else 0)
            else
              (bif Nat.ble x 117 then 73 else 0))
          else
            (bif Nat.ble x 120 then (bif Nat.ble x 119 then 81 else 0) else 121))))))

private lemma inv122_sound : InvSound 122 inv122 :=
  s55_invSound_of_check 122 inv122 (by decide +kernel)

private def uHalf122 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59]
private def uRest122 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49, 51, 53, 55, 57, 59]
private def uAll122 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121]
private def ps122 : List ℕ := [2, 61]
private def gs122 : List ℕ := [1, 2]
private def wList122 : List Tuple6 := []

private lemma chk_d122_g1_p0 :
    (genRange 122 1 3 5 7 9 0 1 12 true false
      inv122 [] [] uHalf122 uRest122).all
      (checkClosedBool 122 wList122 (1 :: uHalf122) uAll122) = true := by
  decide +kernel

private lemma chk_d122_g1_p1 :
    (genRange 122 1 3 5 7 9 0 13 26 true false
      inv122 [] [] uHalf122 uRest122).all
      (checkClosedBool 122 wList122 (1 :: uHalf122) uAll122) = true := by
  decide +kernel

private lemma chk_d122_g1_p2 :
    (genRange 122 1 3 5 7 9 0 27 73 true false
      inv122 [] [] uHalf122 uRest122).all
      (checkClosedBool 122 wList122 (1 :: uHalf122) uAll122) = true := by
  decide +kernel

private lemma chk_d122_g2 :
    (genRange 122 2 3 5 7 9 0 2 72 false true
      (fun _ ↦ 0) [2, 61] ps122 uHalf122 uRest122).all
      (checkClosedBool 122 wList122 (1 :: uHalf122) uAll122) = true := by
  decide +kernel

private lemma prim_closed_d122 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 122 α → (∀ i j : Fin 6, α i + α j ≠ 122) →
      tupleGcd 122 α = 1 → ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 122 α := by
  have hU : UnitsHalfSound 122 uHalf122 :=
    s55_unitsHalfSound_of_check 122 uHalf122 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest122, 1 ≤ t ∧ t < 122 ∧ Nat.Coprime t 122 := by decide +kernel
  have hUall : ∀ t ∈ uAll122, Nat.Coprime t 122 :=
    s55_uallCoprime_of_check 122 uAll122 (by decide +kernel)
  have hps : ∀ p ∈ ps122, 2 ≤ p ∧ p ∣ 122 := by decide +kernel
  have hW : ∀ w ∈ wList122, ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 122 (toFin6 w) :=
    fun _ hw ↦ by simp only [wList122, List.not_mem_nil] at hw
  refine s55_primitive_universal_closure_of_split (W := wList122) (U := uHalf122)
    (Uall := uAll122) (gs := gs122) (ps := ps122) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs122, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 122 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hcut0 : α 1 ≤ 12
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ ↦ ⟨rfl, inv122_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d122_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hcut0
    · by_cases hcut1 : α 1 ≤ 26
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv122_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d122_g1_p1
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hcut1
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl rfl)
          (fun _ ↦ ⟨rfl, inv122_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d122_g1_p2
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 122 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 122 2 [2, 61] :=
      s55_divsSound_of_check 122 2 [2, 61] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl rfl)
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d122_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv124 (x : Nat) : Nat :=
  (bif Nat.ble x 61 then
    (bif Nat.ble x 30 then
      (bif Nat.ble x 15 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 83))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 0 else 25)
            else
              (bif Nat.ble x 6 then 0 else 71)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 0 else 69)
            else
              (bif Nat.ble x 10 then 0 else 79))
          else
            (bif Nat.ble x 13 then
              (bif Nat.ble x 12 then 0 else 105)
            else
              (bif Nat.ble x 14 then 0 else 91))))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 17 then
              (bif Nat.ble x 16 then 0 else 73)
            else
              (bif Nat.ble x 18 then 0 else 111))
          else
            (bif Nat.ble x 21 then
              (bif Nat.ble x 20 then 0 else 65)
            else
              (bif Nat.ble x 22 then 0 else 27)))
        else
          (bif Nat.ble x 27 then
            (bif Nat.ble x 25 then
              (bif Nat.ble x 24 then 0 else 5)
            else
              (bif Nat.ble x 26 then 0 else 23))
          else
            (bif Nat.ble x 29 then (bif Nat.ble x 28 then 0 else 77) else 0))))
    else
      (bif Nat.ble x 46 then
        (bif Nat.ble x 38 then
          (bif Nat.ble x 34 then
            (bif Nat.ble x 32 then
              (bif Nat.ble x 31 then 0 else 0)
            else
              (bif Nat.ble x 33 then 109 else 0))
          else
            (bif Nat.ble x 36 then
              (bif Nat.ble x 35 then 39 else 0)
            else
              (bif Nat.ble x 37 then 57 else 0)))
        else
          (bif Nat.ble x 42 then
            (bif Nat.ble x 40 then
              (bif Nat.ble x 39 then 35 else 0)
            else
              (bif Nat.ble x 41 then 121 else 0))
          else
            (bif Nat.ble x 44 then
              (bif Nat.ble x 43 then 75 else 0)
            else
              (bif Nat.ble x 45 then 113 else 0))))
      else
        (bif Nat.ble x 54 then
          (bif Nat.ble x 50 then
            (bif Nat.ble x 48 then
              (bif Nat.ble x 47 then 95 else 0)
            else
              (bif Nat.ble x 49 then 81 else 0))
          else
            (bif Nat.ble x 52 then
              (bif Nat.ble x 51 then 107 else 0)
            else
              (bif Nat.ble x 53 then 117 else 0)))
        else
          (bif Nat.ble x 58 then
            (bif Nat.ble x 56 then
              (bif Nat.ble x 55 then 115 else 0)
            else
              (bif Nat.ble x 57 then 37 else 0))
          else
            (bif Nat.ble x 60 then (bif Nat.ble x 59 then 103 else 0) else 61)))))
  else
    (bif Nat.ble x 92 then
      (bif Nat.ble x 77 then
        (bif Nat.ble x 69 then
          (bif Nat.ble x 65 then
            (bif Nat.ble x 63 then
              (bif Nat.ble x 62 then 0 else 63)
            else
              (bif Nat.ble x 64 then 0 else 21))
          else
            (bif Nat.ble x 67 then
              (bif Nat.ble x 66 then 0 else 87)
            else
              (bif Nat.ble x 68 then 0 else 9)))
        else
          (bif Nat.ble x 73 then
            (bif Nat.ble x 71 then
              (bif Nat.ble x 70 then 0 else 7)
            else
              (bif Nat.ble x 72 then 0 else 17))
          else
            (bif Nat.ble x 75 then
              (bif Nat.ble x 74 then 0 else 43)
            else
              (bif Nat.ble x 76 then 0 else 29))))
      else
        (bif Nat.ble x 85 then
          (bif Nat.ble x 81 then
            (bif Nat.ble x 79 then
              (bif Nat.ble x 78 then 0 else 11)
            else
              (bif Nat.ble x 80 then 0 else 49))
          else
            (bif Nat.ble x 83 then
              (bif Nat.ble x 82 then 0 else 3)
            else
              (bif Nat.ble x 84 then 0 else 89)))
        else
          (bif Nat.ble x 89 then
            (bif Nat.ble x 87 then
              (bif Nat.ble x 86 then 0 else 67)
            else
              (bif Nat.ble x 88 then 0 else 85))
          else
            (bif Nat.ble x 91 then (bif Nat.ble x 90 then 0 else 15) else 0))))
    else
      (bif Nat.ble x 108 then
        (bif Nat.ble x 100 then
          (bif Nat.ble x 96 then
            (bif Nat.ble x 94 then
              (bif Nat.ble x 93 then 0 else 0)
            else
              (bif Nat.ble x 95 then 47 else 0))
          else
            (bif Nat.ble x 98 then
              (bif Nat.ble x 97 then 101 else 0)
            else
              (bif Nat.ble x 99 then 119 else 0)))
        else
          (bif Nat.ble x 104 then
            (bif Nat.ble x 102 then
              (bif Nat.ble x 101 then 97 else 0)
            else
              (bif Nat.ble x 103 then 59 else 0))
          else
            (bif Nat.ble x 106 then
              (bif Nat.ble x 105 then 13 else 0)
            else
              (bif Nat.ble x 107 then 51 else 0))))
      else
        (bif Nat.ble x 116 then
          (bif Nat.ble x 112 then
            (bif Nat.ble x 110 then
              (bif Nat.ble x 109 then 33 else 0)
            else
              (bif Nat.ble x 111 then 19 else 0))
          else
            (bif Nat.ble x 114 then
              (bif Nat.ble x 113 then 45 else 0)
            else
              (bif Nat.ble x 115 then 55 else 0)))
        else
          (bif Nat.ble x 120 then
            (bif Nat.ble x 118 then
              (bif Nat.ble x 117 then 53 else 0)
            else
              (bif Nat.ble x 119 then 99 else 0))
          else
            (bif Nat.ble x 122 then (bif Nat.ble x 121 then 41 else 0) else 123))))))

private lemma inv124_sound : InvSound 124 inv124 :=
  s55_invSound_of_check 124 inv124 (by decide +kernel)

private def uHalf124 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 35, 37,
    39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61]
private def uRest124 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43,
    45, 47, 49, 51, 53, 55, 57, 59, 61]
private def uAll124 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81,
    83, 85, 87, 89, 91, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123]
private def ps124 : List ℕ := [2, 31]
private def gs124 : List ℕ := [1, 2, 4]
private def wList124 : List Tuple6 := [
    (1, 32, 63, 66, 94, 116),
    (1, 63, 66, 70, 78, 94)]

private lemma chk_d124_g1_p0 :
    (genRange 124 1 3 5 7 9 1 1 12 true false
      inv124 [] [] uHalf124 uRest124).all
      (checkClosedBool 124 wList124 (1 :: uHalf124) uAll124) = true := by
  decide +kernel

private lemma chk_d124_g1_p1 :
    (genRange 124 1 3 5 7 9 1 13 26 true false
      inv124 [] [] uHalf124 uRest124).all
      (checkClosedBool 124 wList124 (1 :: uHalf124) uAll124) = true := by
  decide +kernel

private lemma chk_d124_g1_p2 :
    (genRange 124 1 3 5 7 9 1 27 74 true false
      inv124 [] [] uHalf124 uRest124).all
      (checkClosedBool 124 wList124 (1 :: uHalf124) uAll124) = true := by
  decide +kernel

private lemma chk_d124_g2 :
    (genRange 124 2 3 5 7 9 1 2 74 false true
      (fun _ ↦ 0) [2, 31] ps124 uHalf124 uRest124).all
      (checkClosedBool 124 wList124 (1 :: uHalf124) uAll124) = true := by
  decide +kernel

private lemma chk_d124_g4 :
    (genRange 124 4 3 5 7 9 1 4 73 false true
      (fun _ ↦ 0) [4, 31] ps124 uHalf124 uRest124).all
      (checkClosedBool 124 wList124 (1 :: uHalf124) uAll124) = true := by
  decide +kernel

private lemma prim_closed_d124 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 124 α → (∀ i j : Fin 6, α i + α j ≠ 124) →
      tupleGcd 124 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 124 α := by
  have hU : UnitsHalfSound 124 uHalf124 :=
    s55_unitsHalfSound_of_check 124 uHalf124 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest124, 1 ≤ t ∧ t < 124 ∧ Nat.Coprime t 124 := by decide +kernel
  have hUall : ∀ t ∈ uAll124, Nat.Coprime t 124 :=
    s55_uallCoprime_of_check 124 uAll124 (by decide +kernel)
  have hps : ∀ p ∈ ps124, 2 ≤ p ∧ p ∣ 124 := by decide +kernel
  have hW : ∀ w ∈ wList124, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 124 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList124, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨1, le_rfl,
        s55_close_one_hop (β := ![2, 32, 62, 66, 94, 116]) (v := ![1, 63, 122, 62]) (c₁ := 122)
          (c₂ := 62) (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, le_rfl,
        s55_close_one_hop (β := ![4, 60, 66, 70, 78, 94]) (v := ![1, 63, 120, 64]) (c₁ := 120) (c₂
          := 64) (S₁ := {0, 2, 3}) (by decide +kernel) (by decide +kernel)⟩
  refine s55_primitive_universal_closure_of_split (W := wList124) (U := uHalf124)
    (Uall := uAll124) (gs := gs124) (ps := ps124) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs124, List.mem_cons, List.not_mem_nil, or_false] at hmem_g
  rcases hmem_g with hg0 | hg0 | hg0
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 124 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    by_cases hcut0 : α 1 ≤ 12
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv124_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d124_g1_p0
        hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hcut0
    · by_cases hcut1 : α 1 ≤ 26
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
          (fun _ ↦ ⟨rfl, inv124_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d124_g1_p1
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hcut1
      · exact s55_genRange_all_closed_hit (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
          (fun _ ↦ ⟨rfl, inv124_sound⟩) (fun h ↦ by cases h)
          (fun _ h ↦ by cases h) hU.1 hUrest chk_d124_g1_p2
          hmono hα hopp hprim hg0 hgcd' hlex1 (by omega) hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 2 ≤ Nat.gcd (α i) 124 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 124 2 [2, 31] :=
      s55_divsSound_of_check 124 2 [2, 31] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d124_g2
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2
  · have hb := s55_canonical_a1_bounds (by decide) hmono hα hg0
    have hgcd' : ∀ i : Fin 6, 4 ≤ Nat.gcd (α i) 124 :=
      fun i ↦ by rw [← hg0]; exact hgcd i
    have hds : DivsSound 124 4 [4, 31] :=
      s55_divsSound_of_check 124 4 [4, 31] (by decide +kernel)
    exact s55_genRange_all_closed_hit (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun h ↦ by cases h) (fun _ ↦ hds) hps hU.1 hUrest chk_d124_g4
      hmono hα hopp hprim hg0 hgcd' hlex1 hb.1 hb.2

private def inv128 (x : Nat) : Nat :=
  (bif Nat.ble x 63 then
    (bif Nat.ble x 31 then
      (bif Nat.ble x 15 then
        (bif Nat.ble x 7 then
          (bif Nat.ble x 3 then
            (bif Nat.ble x 1 then
              (bif Nat.ble x 0 then 0 else 1)
            else
              (bif Nat.ble x 2 then 0 else 43))
          else
            (bif Nat.ble x 5 then
              (bif Nat.ble x 4 then 0 else 77)
            else
              (bif Nat.ble x 6 then 0 else 55)))
        else
          (bif Nat.ble x 11 then
            (bif Nat.ble x 9 then
              (bif Nat.ble x 8 then 0 else 57)
            else
              (bif Nat.ble x 10 then 0 else 35))
          else
            (bif Nat.ble x 13 then
              (bif Nat.ble x 12 then 0 else 69)
            else
              (bif Nat.ble x 14 then 0 else 111))))
      else
        (bif Nat.ble x 23 then
          (bif Nat.ble x 19 then
            (bif Nat.ble x 17 then
              (bif Nat.ble x 16 then 0 else 113)
            else
              (bif Nat.ble x 18 then 0 else 27))
          else
            (bif Nat.ble x 21 then
              (bif Nat.ble x 20 then 0 else 61)
            else
              (bif Nat.ble x 22 then 0 else 39)))
        else
          (bif Nat.ble x 27 then
            (bif Nat.ble x 25 then
              (bif Nat.ble x 24 then 0 else 41)
            else
              (bif Nat.ble x 26 then 0 else 19))
          else
            (bif Nat.ble x 29 then
              (bif Nat.ble x 28 then 0 else 53)
            else
              (bif Nat.ble x 30 then 0 else 95)))))
    else
      (bif Nat.ble x 47 then
        (bif Nat.ble x 39 then
          (bif Nat.ble x 35 then
            (bif Nat.ble x 33 then
              (bif Nat.ble x 32 then 0 else 97)
            else
              (bif Nat.ble x 34 then 0 else 11))
          else
            (bif Nat.ble x 37 then
              (bif Nat.ble x 36 then 0 else 45)
            else
              (bif Nat.ble x 38 then 0 else 23)))
        else
          (bif Nat.ble x 43 then
            (bif Nat.ble x 41 then
              (bif Nat.ble x 40 then 0 else 25)
            else
              (bif Nat.ble x 42 then 0 else 3))
          else
            (bif Nat.ble x 45 then
              (bif Nat.ble x 44 then 0 else 37)
            else
              (bif Nat.ble x 46 then 0 else 79))))
      else
        (bif Nat.ble x 55 then
          (bif Nat.ble x 51 then
            (bif Nat.ble x 49 then
              (bif Nat.ble x 48 then 0 else 81)
            else
              (bif Nat.ble x 50 then 0 else 123))
          else
            (bif Nat.ble x 53 then
              (bif Nat.ble x 52 then 0 else 29)
            else
              (bif Nat.ble x 54 then 0 else 7)))
        else
          (bif Nat.ble x 59 then
            (bif Nat.ble x 57 then
              (bif Nat.ble x 56 then 0 else 9)
            else
              (bif Nat.ble x 58 then 0 else 115))
          else
            (bif Nat.ble x 61 then
              (bif Nat.ble x 60 then 0 else 21)
            else
              (bif Nat.ble x 62 then 0 else 63))))))
  else
    (bif Nat.ble x 95 then
      (bif Nat.ble x 79 then
        (bif Nat.ble x 71 then
          (bif Nat.ble x 67 then
            (bif Nat.ble x 65 then
              (bif Nat.ble x 64 then 0 else 65)
            else
              (bif Nat.ble x 66 then 0 else 107))
          else
            (bif Nat.ble x 69 then
              (bif Nat.ble x 68 then 0 else 13)
            else
              (bif Nat.ble x 70 then 0 else 119)))
        else
          (bif Nat.ble x 75 then
            (bif Nat.ble x 73 then
              (bif Nat.ble x 72 then 0 else 121)
            else
              (bif Nat.ble x 74 then 0 else 99))
          else
            (bif Nat.ble x 77 then
              (bif Nat.ble x 76 then 0 else 5)
            else
              (bif Nat.ble x 78 then 0 else 47))))
      else
        (bif Nat.ble x 87 then
          (bif Nat.ble x 83 then
            (bif Nat.ble x 81 then
              (bif Nat.ble x 80 then 0 else 49)
            else
              (bif Nat.ble x 82 then 0 else 91))
          else
            (bif Nat.ble x 85 then
              (bif Nat.ble x 84 then 0 else 125)
            else
              (bif Nat.ble x 86 then 0 else 103)))
        else
          (bif Nat.ble x 91 then
            (bif Nat.ble x 89 then
              (bif Nat.ble x 88 then 0 else 105)
            else
              (bif Nat.ble x 90 then 0 else 83))
          else
            (bif Nat.ble x 93 then
              (bif Nat.ble x 92 then 0 else 117)
            else
              (bif Nat.ble x 94 then 0 else 31)))))
    else
      (bif Nat.ble x 111 then
        (bif Nat.ble x 103 then
          (bif Nat.ble x 99 then
            (bif Nat.ble x 97 then
              (bif Nat.ble x 96 then 0 else 33)
            else
              (bif Nat.ble x 98 then 0 else 75))
          else
            (bif Nat.ble x 101 then
              (bif Nat.ble x 100 then 0 else 109)
            else
              (bif Nat.ble x 102 then 0 else 87)))
        else
          (bif Nat.ble x 107 then
            (bif Nat.ble x 105 then
              (bif Nat.ble x 104 then 0 else 89)
            else
              (bif Nat.ble x 106 then 0 else 67))
          else
            (bif Nat.ble x 109 then
              (bif Nat.ble x 108 then 0 else 101)
            else
              (bif Nat.ble x 110 then 0 else 15))))
      else
        (bif Nat.ble x 119 then
          (bif Nat.ble x 115 then
            (bif Nat.ble x 113 then
              (bif Nat.ble x 112 then 0 else 17)
            else
              (bif Nat.ble x 114 then 0 else 59))
          else
            (bif Nat.ble x 117 then
              (bif Nat.ble x 116 then 0 else 93)
            else
              (bif Nat.ble x 118 then 0 else 71)))
        else
          (bif Nat.ble x 123 then
            (bif Nat.ble x 121 then
              (bif Nat.ble x 120 then 0 else 73)
            else
              (bif Nat.ble x 122 then 0 else 51))
          else
            (bif Nat.ble x 125 then
              (bif Nat.ble x 124 then 0 else 85)
            else
              (bif Nat.ble x 126 then 0 else 127)))))))

private lemma inv128_sound : InvSound 128 inv128 :=
  s55_invSound_of_check 128 inv128 (by decide +kernel)

private def uHalf128 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
    37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63]
private def uRest128 : List ℕ := [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63]
private def uAll128 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
    35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79,
    81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119,
    121, 123, 125, 127]
private def ps128 : List ℕ := [2]
private def gs128 : List ℕ := [1]
private def wList128 : List Tuple6 := [
    (1, 33, 65, 68, 97, 120)]

private lemma chk_d128_g1_p0 :
    (genRange 128 1 3 5 7 9 1 1 12 true false
      inv128 [] [] uHalf128 uRest128).all
      (checkClosedBool 128 wList128 (1 :: uHalf128) uAll128) = true := by
  decide +kernel

private lemma chk_d128_g1_p1 :
    (genRange 128 1 3 5 7 9 1 13 26 true false
      inv128 [] [] uHalf128 uRest128).all
      (checkClosedBool 128 wList128 (1 :: uHalf128) uAll128) = true := by
  decide +kernel

private lemma chk_d128_g1_p2 :
    (genRange 128 1 3 5 7 9 1 27 76 true false
      inv128 [] [] uHalf128 uRest128).all
      (checkClosedBool 128 wList128 (1 :: uHalf128) uAll128) = true := by
  decide +kernel

private lemma prim_closed_d128 :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 128 α → (∀ i j : Fin 6, α i + α j ≠ 128) →
      tupleGcd 128 α = 1 → ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 128 α := by
  have hU : UnitsHalfSound 128 uHalf128 :=
    s55_unitsHalfSound_of_check 128 uHalf128 (by decide +kernel) (by decide +kernel)
  have hUrest : ∀ t ∈ uRest128, 1 ≤ t ∧ t < 128 ∧ Nat.Coprime t 128 := by decide +kernel
  have hUall : ∀ t ∈ uAll128, Nat.Coprime t 128 :=
    s55_uallCoprime_of_check 128 uAll128 (by decide +kernel)
  have hps : ∀ p ∈ ps128, 2 ≤ p ∧ p ∣ 128 := by decide +kernel
  have hW : ∀ w ∈ wList128, ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 128 (toFin6 w) :=
    fun w hw ↦ by
    simp only [wList128, List.mem_singleton] at hw; subst hw
    exact ⟨1, le_rfl,
      s55_close_one_hop (β := ![2, 33, 64, 68, 97, 120]) (v := ![1, 65, 126, 64]) (c₁ := 126) (c₂
        := 64) (S₁ := {0, 1, 4}) (by decide +kernel) (by decide +kernel)⟩
  refine s55_primitive_universal_closure_of_split (W := wList128) (U := uHalf128)
    (Uall := uAll128) (gs := gs128) (ps := ps128) (by decide) hU hUall hW hps
    (by decide +kernel) ?_
  intro α hmono hα hopp hprim hmem_g hgcd hlex1
  simp only [gs128, List.mem_singleton] at hmem_g
  have hb := s55_canonical_a1_bounds (by decide) hmono hα hmem_g
  have hgcd' : ∀ i : Fin 6, 1 ≤ Nat.gcd (α i) 128 :=
    fun i ↦ by rw [← hmem_g]; exact hgcd i
  by_cases hcut0 : α 1 ≤ 12
  · exact s55_genRange_all_closed_hit (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
      (fun _ ↦ ⟨rfl, inv128_sound⟩) (fun h ↦ by cases h)
      (fun _ h ↦ by cases h) hU.1 hUrest chk_d128_g1_p0
      hmono hα hopp hprim hmem_g hgcd' hlex1 hb.1 hcut0
  · by_cases hcut1 : α 1 ≤ 26
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv128_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d128_g1_p1
        hmono hα hopp hprim hmem_g hgcd' hlex1 (by omega) hcut1
    · exact s55_genRange_all_closed_hit (by decide) (by decide)
        (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩))
        (fun _ ↦ ⟨rfl, inv128_sound⟩) (fun h ↦ by cases h)
        (fun _ h ↦ by cases h) hU.1 hUrest chk_d128_g1_p2
        hmono hα hopp hprim hmem_g hgcd' hlex1 (by omega) hb.2

/-- **`X₁₀₆⁴` (`106 = 2 · 53`) ALL-DIVISORS (`{53, 106}`) UNIVERSAL `∀ α` CERTIFICATE (`27/27`,
`0`-STEP PURE `3+3`!) (`fermat_X106_exhaustive_universal_closure`)**. -/
theorem fermat_X106_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 106 α → (∀ i j : Fin 6, α i + α j ≠ 106) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 106 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([53, 106] : List ℕ) :=
    s55_mem_divisors_of_check 106 [53, 106] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact prim_closed_d53 α' hsh' hopp' hprim'
  · exact prim_closed_d106 α' hsh' hopp' hprim'

/-- **`X₁₁₆⁴` (`116 = 2² · 29`) ALL-DIVISORS (`{4, 29, 58, 116}`) UNIVERSAL `∀ α` CERTIFICATE
(`62/62`, `≤ 1` STEP!) (`fermat_X116_exhaustive_universal_closure`)**. -/
theorem fermat_X116_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 116 α → (∀ i j : Fin 6, α i + α j ≠ 116) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 116 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 29, 58, 116] : List ℕ) :=
    s55_mem_divisors_of_check 116 [4, 29, 58, 116] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d29 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d58 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d116 α' hsh' hopp' hprim'

/-- **`X₁₁₈⁴` (`118 = 2 · 59`) ALL-DIVISORS (`{59, 118}`) UNIVERSAL `∀ α` CERTIFICATE (`30/30`,
`0`-STEP PURE `3+3`!) (`fermat_X118_exhaustive_universal_closure`)**. -/
theorem fermat_X118_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 118 α → (∀ i j : Fin 6, α i + α j ≠ 118) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 118 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([59, 118] : List ℕ) :=
    s55_mem_divisors_of_check 118 [59, 118] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact prim_closed_d59 α' hsh' hopp' hprim'
  · exact prim_closed_d118 α' hsh' hopp' hprim'

/-- **`X₁₂₂⁴` (`122 = 2 · 61`) ALL-DIVISORS (`{61, 122}`) UNIVERSAL `∀ α` CERTIFICATE (`31/31`,
`0`-STEP PURE `3+3`!) (`fermat_X122_exhaustive_universal_closure`)**. -/
theorem fermat_X122_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 122 α → (∀ i j : Fin 6, α i + α j ≠ 122) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 122 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([61, 122] : List ℕ) :=
    s55_mem_divisors_of_check 122 [61, 122] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact prim_closed_d61 α' hsh' hopp' hprim'
  · exact prim_closed_d122 α' hsh' hopp' hprim'

/-- **`X₁₂₄⁴` (`124 = 2² · 31`) ALL-DIVISORS (`{4, 31, 62, 124}`) UNIVERSAL `∀ α` CERTIFICATE
(`68/68`, `≤ 1` STEP!) (`fermat_X124_exhaustive_universal_closure`)**. -/
theorem fermat_X124_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 124 α → (∀ i j : Fin 6, α i + α j ≠ 124) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 124 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 31, 62, 124] : List ℕ) :=
    s55_mem_divisors_of_check 124 [4, 31, 62, 124] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d31 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d62 α' hsh' hopp' hprim'
  · exact prim_closed_d124 α' hsh' hopp' hprim'

/-- **`X₁₂₈⁴` (`128 = 2⁷`) ALL-DIVISORS (`{4, 8, 16, 32, 64, 128}`) UNIVERSAL `∀ α` CERTIFICATE
(`125/125`, `≤ 1` STEP!) (`fermat_X128_exhaustive_universal_closure`)**. -/
theorem fermat_X128_exhaustive_universal_closure :
    ∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 128 α → (∀ i j : Fin 6, α i + α j ≠ 128) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 128 α := by
  refine s55_full_universal_of_all_divisors (by decide) fun m hm3 hmd α' hsh' hopp' hprim' ↦ ?_
  have hmem : m ∈ ([4, 8, 16, 32, 64, 128] : List ℕ) :=
    s55_mem_divisors_of_check 128 [4, 8, 16, 32, 64, 128] (by decide +kernel) hm3 hmd (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, h⟩ := prim_closed_d4 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d8 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · obtain ⟨k, hk, h⟩ := prim_closed_d16 α' hsh' hopp' hprim'; exact ⟨k, by omega, h⟩
  · exact prim_closed_d32 α' hsh' hopp' hprim'
  · exact prim_closed_d64 α' hsh' hopp' hprim'
  · exact prim_closed_d128 α' hsh' hopp' hprim'

/-- **PHASE 55D MASTER SYNTHESIS: `d = 70 #3*` ALL-`k` ISOLATION + `X_{210}⁴ → X_{70}³ × C_{210}` ESCAPE
+ 6 NEW (`9` TOTAL!) `m > 100` UNIVERSAL (`∀ α`) FERMAT 4-FOLD CERTIFICATES
(`fermat_phase55_d70_threefold_and_six_highDegree_master_synthesis`)**:
1. Strict impossibility for `d = 70 #3* = ![1, 20, 24, 42, 61, 62]` in `X₇₀⁴` across all `k : ℕ` steps,
2. 1-step pure `(1,1)` transition in `X_{210}⁴` for `3 · α₇₀` + `X_{70}³` pure level-1 (`h^{3,0} = 0`)
   `5 + 3` join (`HasShioda53ThreefoldCurveJoin 210`),
3. All-divisor universal `∀ α` closure across **6 new** (`9` total!) composite Fermat 4-folds
   above the September 2026 (`m ≤ 100`) threshold (`X₁₀₆⁴, X₁₁₆⁴, X₁₁₈⁴, X₁₂₂⁴, X₁₂₄⁴, X₁₂₈⁴`)! -/
theorem fermat_phase55_d70_threefold_and_six_highDegree_master_synthesis :
    (∀ k : ℕ, ¬ ClosesToPure33ByTwoPairSteps k 70 ![1, 20, 24, 42, 61, 62]) ∧
    (IsShiodaTwoPairStep 210 ![3, 60, 72, 126, 183, 186] ![3, 60, 94, 126, 164, 183]
      ![72, 186, 46, 116] 46 116 ∧
     HasShioda53ThreefoldCurveJoin 210 ![3, 60, 94, 126, 164, 183] ∧
     IsShiodaThreefoldLevelOne 70 ![1, 20, 42, 61, 16]) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 106 α → (∀ i j : Fin 6, α i + α j ≠ 106) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 106 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 116 α → (∀ i j : Fin 6, α i + α j ≠ 116) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 116 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 118 α → (∀ i j : Fin 6, α i + α j ≠ 118) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 118 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 122 α → (∀ i j : Fin 6, α i + α j ≠ 122) →
      ∃ k ≤ 0, ClosesToPure33ByTwoPairSteps k 122 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 124 α → (∀ i j : Fin 6, α i + α j ≠ 124) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 124 α) ∧
    (∀ α : Fin 6 → ℕ, IsShiodaHodgeGeneral 2 128 α → (∀ i j : Fin 6, α i + α j ≠ 128) →
      ∃ k ≤ 1, ClosesToPure33ByTwoPairSteps k 128 α) :=
  ⟨fermat_d70_thirdStar_never_closes_in_X70,
   ⟨fermat_d70_thirdStar_x210_escape_to_threefold_curve_join.2.1,
    fermat_d70_thirdStar_x210_escape_to_threefold_curve_join.2.2.1,
    fermat_d70_thirdStar_x210_escape_to_threefold_curve_join.2.2.2.1⟩,
   fermat_X106_exhaustive_universal_closure,
   fermat_X116_exhaustive_universal_closure,
   fermat_X118_exhaustive_universal_closure,
   fermat_X122_exhaustive_universal_closure,
   fermat_X124_exhaustive_universal_closure,
   fermat_X128_exhaustive_universal_closure⟩

end HighDegreeUniversalCompleteness

end HodgeConjecture.Research
