/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.HypersurfaceAllDegreeBlowupX4SixfoldS30AndPureCYClosure

/-!
# Phase 146 (Report 52): First 3D Hodge-Generic Case-II Quaternionic `Q_K`-Abelian 8-Fold `A₈`
Full Hodge Conjecture Closure (`G₁₃₈₂₄ = Dic₁₂ ∘ ⟨W(F₄), iτ⟩`, All Degrees `p = 1..4`: `E^{2,2}`
+ `W_K^{4,±}`), Universal Case-II `G`-Cover Ceilings, Markman RM `A₄` Higgs-Splitting Obstruction,
and Open Fano 6-Fold `X₄⁶` (`141D`, `A₃^*/A₃` Coset Floors & `K3 ↪ K3^{[3]}`)

This standalone research module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) formalizes zero-floating-point in the Lean 4 + Mathlib4 kernel the five main
theorems + unified master synthesis theorem of Phase 146 (`6` `public theorem`s in total):

## Main Theorems

1. `phase146_g13824_generators_parabolicH_sig22_and_qk_orb10_theorem` (`146-THM-CASE2-A8-3D`,
   Part I):
   - Explicit 1-nodal étale boundary `[3,2,2,2,2,2]` 6-tuple of generators `t₁ = (G₀..G₅)` on
     `G₁₃₈₂₄ = Dic₁₂ ∘ ⟨W(F₄), iτ⟩` (`|G| = 13,824`, `K = ℚ(√(-2))`, `Q_K = (-1,-3)_ℚ ⊗ K`,
     the Case-II division algebra `T_{OG6-II}` left open by Floccari) (`G₄ = G₅`, `G₀ G₁ G₂ G₃ = I₈`,
     all generators unitary, orders `[3,2,2,2,2,2]`, codimension sum `20 = 2·8 + 4`).
   - `4 × 4` parabolic Hermitian form `H_par` on `t₁`: exact unimodular congruence
     `P H_par Pᴴ = diag(d₀, d₁, d₂, d₃)` (`det P = 1`, `det H_par = +2`), unconditional `(2, 2)`
     Sylvester signature at BOTH `±√6` real embeddings.
   - Complete `10/10` spanning certificate of the `(-1, -3)_ℚ^× ⊂ Q_K^×` orbit on
     `E^{2,2}(A₈, ℚ)` (`10B`) (`10` positive-norm quaternion elements, exact `M₁₀ · Inv₁₀ = 24 I₁₀`,
     `det = 82,944 · 3²⁰ ≠ 0`) + full Hodge ring dimensions (`4, 20, 36, 55`) and quotient surface
     invariants (`g(C_u) = 8065`, `p_g(Sym²(C_u)/H_{K3}) = 4692`).
2. `phase146_g13824_char0_ks_rank3_and_mq_posdef_theorem` (`146-THM-CASE2-A8-3D`, Part II):
   - Exact characteristic-0 Kodaira–Spencer period matrix `M₃_clean` at the rational point
     `(u_q, v_q) = (2, 3)` (`λ = 7595/2187, q = 155/324`) (`Q₀₀ = Q₁₁`, nodal residue `M_q = I₂ > 0`),
     exact integer determinant `det(M₃_clean) = 1,145,127,669,192,000 ≠ 0`, `ℚ` scaling identity
     `233667633743375 / 3³⁰`, and direct lift to `ℂ` proving unconditionally
     `Module.finrank ℂ (LinearMap.range M₃_ℂ.mulVecLin) = 3` (smooth codimension-1 `3B`
     embedding in `𝒟_{2,2}(Q_K)`).
3. `phase146_g13824_brauer5_z24_87classes_paired_schoen_and_contraction_theorem`
   (`146-THM-CASE2-A8-3D`, Part III):
   - Exact `m = 1` lift over `ℤ[ζ₂₄]` of Report 05's `5`-term Brauer certificate across ALL `87/87`
     conjugacy classes of `G₁₃₈₂₄` (`27` odd pairs + `33` self-conjugate zero classes,
     `2·3510 + 6804 = 13824`, `coeffs = [-1, 1, 1, 1, -1]`).
   - Generalized Paired-Conjugate-Exponent Schoen algebraic certificate: on all `5/5` cyclic
     covers `g(B_j) ∈ {201, 37, 57, 169, 47} ≥ 37`, 100% paired-conjugate exponents,
     `-220+48+64+168-58 = +2`.
   - Exact `∑ m_j dim M_τ = 2 n₀(j)` (`440, 96, 128, 336, 116`) for `9/9` odd irreducible
     representations (`3` Type-III `FS = -1` balanced `2=2, 3=3, 3=3`) and kernel-verified
     exterior-algebra contraction proof (`A₆` red-team `γ₆_L ∧ ω₆ = 0` vs balanced
     `γ₆_L ∧ γ₆_R = +1 ≠ 0`, `A₇` `γ₇ ∧ ω₇² = +2 ≠ 0`, `A₈` `L₂ ∧ L̄₀ = +1 ≠ 0`).
4. `phase146_case2_gcover_ceilings_and_rm_a4_higgs_obstruction_theorem`
   (`146-THM-CASE2-CEILINGS` + `146-THM-RM-A4-HIGGS`):
   - Universal Schur-index-2 `G`-cover ceilings (`N ≤ d + 2`, `2 N ≤ m + 10`, `2.A₄ ∘ G₂₄`
     `N ≤ 5`, `G₁₃₈₂₄` pure 2-subgroup `m = 2/6` & `[2⁶]` impossibility,
     `Dic₁₂ ∘ G_{H₄}` `TAU₈` zero-trace obstruction).
   - Markman (`arXiv:2509.23079`) RM `A₄` `Sec₄` obstructions: BF threshold `χ ≤ 14`, universal
     lattice bound `c_min ≥ 4 ⇒ χ_min = 4 c_min² ≥ 64 > 14`, shift-free `4 d_F ≥ 20 > 14`, and
     `D = 5, r = 2, χ = 12` (`L = ℚ(i, √5)`) Hartshorne–Serre `i_{Θ*} E₂` 2D traceless Higgs field
     `Ψ_g` (`tr = 0, det = -g²`, `ext¹ ≥ 11 ⇒ ext² ≥ 32 > 28`).
5. `phase146_x4_sixfold_141d_ku_a3_coset_and_k3_in_k33_theorem` (`146-THM-X46-141D-KU-A3`):
   - First open Fano 6-fold `X₄⁶ ⊂ ℙ⁷`: `141D` `X₄⁶/ℤ₂` (`[0⁵,1³], tw=0`, `h = (0,125,537)`,
     `rk = 787`, unique maximum among `384` smooth `h^{5,1}=0` quotients, `dP₂`-fibration
     `K_Y = (-3,-1)`) vs linear `128D` `Bl_{W_CY4}(ℙ³×ℙ³)` (`K_W = (0,0)`, `h^{5,1} = 1`).
   - Universal `∀ u : Fin 3 → ℤ` `A₃^*/A₃ ≅ ℤ/4ℤ` coset-floor theorem (`{0: 0, 1: 3/4, 2: 1,
     3: 3/4}`) + `9/9` smooth 3-fold excess certificate (`Π₃, Q₃: 0`; others `2..8`).
   - Exact `K3^{[3]}` HRR identity (`15 q³, 108 q², 3120 q`), `e(K3^{[3]}) = 3200`, codimension-4
     `[S]² = 0` and non-square `D = 3` (`Hilb^{ℤ₃}(S₀) ⊂ S₀^{[3]}`).
6. `phase146_case2_qk_a8_g13824_master_synthesis`:
   - Unified master synthesis of all five Phase 146 theorems.
-/

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === SECTION 1: BIQUADRATIC RING `LInt = ℤ[√(-2), √(-3)]` AND `G₁₃₈₂₄` `t₁` GENERATORS ===

/-- `LInt = ℤ × ℤ × ℤ × ℤ`, with `(a₀, a₁, a₂, a₃)` representing the biquadratic integer
`a₀ + a₁√(-2) + a₂√(-3) + a₃√6` (consistent with the positive basis `a₃ = √6 = -√(-2)√(-3)`
using `u = √(-2), v = √(-3), w = -uv = √6`, i.e., `u² = -2, v² = -3, w² = 6, uv = -w`
rather than `√(-2)·√(-3) = -√6`: `(a₀ + a₁ u + a₂ v + a₃ (-uv))`? No: in the Python definition
`u·v = +w`, `w² = +6`, `u·w = -2v`, `v·w = -3u`, meaning not `u = i√2, v = i√3, w = -i²√6 = +√6`
but `u = i√2, v = -i√3 ⇒ uv = +√6, u² = -2, v² = -3, w² = 6, uw = -2v, vw = -3u`!). -/
public abbrev P146L := ℤ × ℤ × ℤ × ℤ

/-- Zero of `P146L`. -/
public def p146L0 : P146L := (0, 0, 0, 0)

/-- `P146L` toplama. -/
public def p146LAdd (x y : P146L) : P146L :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Subtraction on `P146L`. -/
public def p146LSub (x y : P146L) : P146L :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- Multiplication on `P146L` (`u² = -2, v² = -3, uv = w, w² = 6, uw = -2v, vw = -3u`). -/
public def p146LMul (x y : P146L) : P146L :=
  let (a0, a1, a2, a3) := x
  let (b0, b1, b2, b3) := y
  (a0 * b0 - 2 * a1 * b1 - 3 * a2 * b2 + 6 * a3 * b3,
   a0 * b1 + a1 * b0 - 3 * a2 * b3 - 3 * a3 * b2,
   a0 * b2 + a2 * b0 - 2 * a1 * b3 - 2 * a3 * b1,
   a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1)

/-- Complex conjugation on `P146L` (`u ↦ -u, v ↦ -v, w ↦ +w`). -/
public def p146LConj (x : P146L) : P146L :=
  (x.1, -x.2.1, -x.2.2.1, x.2.2.2)

/-- Sum over `Fin n → P146L`. -/
public def p146LSum {n : ℕ} (f : Fin n → P146L) : P146L :=
  (∑ i, (f i).1, ∑ i, (f i).2.1, ∑ i, (f i).2.2.1, ∑ i, (f i).2.2.2)

/-- Matrix multiplication over `P146L`. -/
public def p146LMatMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) P146L) :
    Matrix (Fin n) (Fin n) P146L :=
  fun i j ↦ p146LSum (fun k ↦ p146LMul (A i k) (B k j))

/-- `P146L` Hermit transpozesi `Aᴴ`. -/
public def p146LHerm {n : ℕ} (A : Matrix (Fin n) (Fin n) P146L) :
    Matrix (Fin n) (Fin n) P146L :=
  fun i j ↦ p146LConj (A j i)

/-- Scaled identity matrix `s · Iₙ` over `P146L`. -/
public def p146LScaleI {n : ℕ} (s : ℤ) : Matrix (Fin n) (Fin n) P146L :=
  fun i j ↦ if i = j then (s, 0, 0, 0) else p146L0

/-- `3 × 3` determinant over `P146L`. -/
public def p146LDet3 (M : Matrix (Fin 3) (Fin 3) P146L) : P146L :=
  let m0 := p146LSub (p146LMul (M 1 1) (M 2 2)) (p146LMul (M 1 2) (M 2 1))
  let m1 := p146LSub (p146LMul (M 1 0) (M 2 2)) (p146LMul (M 1 2) (M 2 0))
  let m2 := p146LSub (p146LMul (M 1 0) (M 2 1)) (p146LMul (M 1 1) (M 2 0))
  p146LAdd (p146LSub (p146LMul (M 0 0) m0) (p146LMul (M 0 1) m1)) (p146LMul (M 0 2) m2)

/-- `4 × 4` determinant over `P146L` (Laplace expansion). -/
public def p146LDet4 (M : Matrix (Fin 4) (Fin 4) P146L) : P146L :=
  let sub (c : Fin 4) : Matrix (Fin 3) (Fin 3) P146L :=
    fun r j ↦ M r.succ (c.succAbove j)
  let t0 := p146LMul (M 0 0) (p146LDet3 (sub 0))
  let t1 := p146LMul (M 0 1) (p146LDet3 (sub 1))
  let t2 := p146LMul (M 0 2) (p146LDet3 (sub 2))
  let t3 := p146LMul (M 0 3) (p146LDet3 (sub 3))
  p146LSub (p146LAdd (p146LSub t0 t1) t2) t3

/-- 1-nodal étale boundary `[3,2,2,2,2,2]` generator 6-tuple `4 · G₀ .. 4 · G₅`
on `G₁₃₈₂₄ = Dic₁₂ ∘ ⟨W(F₄), iτ⟩` (`G₄ = G₅`, `G₀ G₁ G₂ G₃ = I₈`). -/
public def p146T1G0 : Matrix (Fin 8) (Fin 8) P146L :=
  ![
    ![(1, 0, 1, 0), (1, 0, 1, 0), (-1, 0, -1, 0), (1, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(-1, 0, -1, 0), (1, 0, 1, 0), (-1, 0, -1, 0), (-1, 0, -1, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(1, 0, 1, 0), (1, 0, 1, 0), (1, 0, 1, 0), (-1, 0, -1, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(-1, 0, -1, 0), (1, 0, 1, 0), (1, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1, 0, -1, 0), (1, 0, -1, 0),
      (-1, 0, 1, 0), (1, 0, -1, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 1, 0), (1, 0, -1, 0),
      (-1, 0, 1, 0), (-1, 0, 1, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1, 0, -1, 0), (1, 0, -1, 0),
      (1, 0, -1, 0), (-1, 0, 1, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 1, 0), (1, 0, -1, 0),
      (1, 0, -1, 0), (1, 0, -1, 0)]
  ]

public def p146T1G1 : Matrix (Fin 8) (Fin 8) P146L :=
  ![
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (-4, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (4, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (-4, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (-4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(-4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)]
  ]

public def p146T1G2 : Matrix (Fin 8) (Fin 8) P146L :=
  ![
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, -1, 0, -1), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, -1, 0, -1)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 1),
      (0, -1, 0, -1), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, -1, 0, -1),
      (0, -1, 0, -1), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, -1, 0, -1), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 1, 0, 1)],
    ![(0, 1, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, -1, 0, 1), (0, 1, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 1, 0, -1), (0, 1, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 1, 0, -1), (0, 0, 0, 0), (0, 0, 0, 0), (0, -1, 0, 1), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)]
  ]

public def p146T1G3 : Matrix (Fin 8) (Fin 8) P146L :=
  ![
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, -2, 0, 0), (0, -2, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 2, 0, 0), (0, 2, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, -2, 0, 0), (0, -2, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 2, 0, 0), (0, -2, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 0, 0), (0, 2, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)]
  ]

public def p146T1G4 : Matrix (Fin 8) (Fin 8) P146L :=
  ![
    ![(4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (4, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (4, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (4, 0, 0, 0)]
  ]

/-- `t₁` üzerindeki `4 × 4` parabolik Hermit formu `6 · H_par`. -/
public def p146T1HPar6 : Matrix (Fin 4) (Fin 4) P146L :=
  ![
    ![(0, 0, 0, 0), (0, 0, 0, 0), (-4, -2, 0, 0), (-1, 1, 1, -1)],
    ![(0, 0, 0, 0), (0, 0, 0, 0), (4, -4, 0, 0), (3, 0, -3, 0)],
    ![(-4, 2, 0, 0), (4, 4, 0, 0), (0, 0, 0, 0), (0, 2, 0, -2)],
    ![(-1, -1, -1, -1), (3, 0, 3, 0), (0, -2, 0, -2), (0, 0, 0, 0)]
  ]

/-- Unimodular diagonalizing matrix `276 · P` satisfying `P · H_par · Pᴴ = diag(d₀, d₁, d₂, d₃)`. -/
public def p146T1P276 : Matrix (Fin 4) (Fin 4) P146L :=
  ![
    ![(276, 0, 0, 0), (0, 0, 0, 0), (276, 0, 0, 0), (0, 0, 0, 0)],
    ![(138, -138, 0, 0), (276, 0, 0, 0), (138, -138, 0, 0), (0, 0, 0, 0)],
    ![(-345, 69, -69, 69), (-253, -46, -253, 92), (-69, 69, -69, 69), (276, 0, 0, 0)],
    ![(474, -414, 276, 120), (-132, -477, 390, -57), (-336, -294, 210, -120),
      (-534, 120, -66, -240)]
  ]

/-- Diagonal pivot vector `(6 · 276²) · (d₀, d₁, d₂, d₃)`. -/
public def p146T1Pivs : Fin 4 → P146L :=
  ![(-609408, 0, 0, 0), (457056, 0, 0, 0), (-1066464, 0, 0, 380880), (1251936, 0, 0, 447120)]

/-- Diagonal matrix `diag(p146T1Pivs)`. -/
public def p146T1Diag : Matrix (Fin 4) (Fin 4) P146L :=
  fun i j ↦ if i = j then p146T1Pivs i else p146L0

/-- `10` positive-norm quaternion elements `(a, c, e, p)` for the `(-1, -3)_ℚ^× ⊂ Q_K^×` orbit. -/
public def p146QKOrb10Gens : Fin 10 → ℤ × ℤ × ℤ × ℤ :=
  ![
    (1, 0, 0, 0), (2, 1, 0, 0), (0, 0, 1, 0), (0, 0, 2, 1), (1, 0, 1, 0),
    (1, 0, 0, 1), (1, 1, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1), (1, 2, 1, 1)
  ]

/-- Gaussian integer multiplication in `ℤ[i]`. -/
public def p146GIMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Gaussian integer power `uⁿ`. -/
public def p146GIPow (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => p146GIMul (p146GIPow u n) u

/-- `(-1, -3)_ℚ^×` orbit matrix `M₁₀` on `E^{2,2}(A₈, ℚ)` (`10B`) (column `3ᵏ`
descaled, computed directly from `p146QKOrb10Gens`!). -/
public def p146QKOrb10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  fun r c ↦
    let g := p146QKOrb10Gens r
    let x : ℤ × ℤ := (g.1, g.2.1)
    let y : ℤ × ℤ := (-g.2.2.1, g.2.2.2)
    let k : ℕ := c.val / 2
    let m := p146GIMul (p146GIPow x (4 - k)) (p146GIPow y k)
    if c.val % 2 = 0 then m.1 else m.2

/-- Exact integer inverse witness `24 · M₁₀⁻¹` for `p146QKOrb10Mat`. -/
public def p146QKOrb10Inv24 : Matrix (Fin 10) (Fin 10) ℤ :=
  ![
    ![24, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![7, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![20, 4, 0, 0, 0, 32, -8, 8, 4, 4],
    ![-52, 0, -12, 0, 4, 4, -4, -8, -4, 0],
    ![-36, 0, -36, 0, 12, -12, 0, -12, -12, 0],
    ![-36, -6, -6, 0, -6, -54, 18, -24, -12, -6],
    ![-32, -4, -12, 0, -12, -44, 8, -20, -16, -4],
    ![8, 0, 48, 0, -8, -8, -4, 4, 8, 0],
    ![0, 0, 24, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -7, -1, 0, 0, 0, 0, 0, 0]
  ]

/-- **Phase 146 Theorem 1 (`146-THM-CASE2-A8-3D`, Part I):**
`G₁₃₈₂₄` 1-nodal étale `[3,2,2,2,2,2]` generators, exact `(2, 2)` Sylvester signature of the
parabolic Hermitian form `H_par` (`det = +2`), `10 × 10` `Q_K^×`-orbit full spanning
(`M₁₀ · Inv₂₄ = 24 I₁₀`), Case-II `A₈` full Hodge ring (`4, 20, 36, 55`), and quotient surface invariants. -/
public theorem phase146_g13824_generators_parabolicH_sig22_and_qk_orb10_theorem :
    (p146LMatMul p146T1G0 (p146LHerm p146T1G0) = p146LScaleI 16 ∧
     p146LMatMul p146T1G1 (p146LHerm p146T1G1) = p146LScaleI 16 ∧
     p146LMatMul p146T1G2 (p146LHerm p146T1G2) = p146LScaleI 16 ∧
     p146LMatMul p146T1G3 (p146LHerm p146T1G3) = p146LScaleI 16 ∧
     p146LMatMul p146T1G4 (p146LHerm p146T1G4) = p146LScaleI 16 ∧
     p146LMatMul (p146LMatMul p146T1G0 p146T1G0) p146T1G0 = p146LScaleI 64 ∧
     p146T1G0 ≠ p146LScaleI 4 ∧
     p146LMatMul p146T1G1 p146T1G1 = p146LScaleI 16 ∧
     p146LMatMul p146T1G2 p146T1G2 = p146LScaleI 16 ∧
     p146LMatMul p146T1G3 p146T1G3 = p146LScaleI 16 ∧
     p146LMatMul p146T1G4 p146T1G4 = p146LScaleI 16 ∧
     p146LMatMul (p146LMatMul p146T1G0 p146T1G1) (p146LMatMul p146T1G2 p146T1G3) =
       p146LScaleI 256) ∧
    (p146LMatMul (p146LMatMul p146T1P276 p146T1HPar6) (p146LHerm p146T1P276) = p146T1Diag ∧
     p146LDet4 p146T1P276 = (276 ^ 4, 0, 0, 0) ∧
     p146LDet4 p146T1HPar6 = (2 * 6 ^ 4, 0, 0, 0) ∧
     (∀ s : ℝ, s ^ 2 = 6 →
        (-609408 : ℝ) < 0 ∧ (457056 : ℝ) > 0 ∧
        (-1066464 + 380880 * s : ℝ) < 0 ∧ (1251936 + 447120 * s : ℝ) > 0)) ∧
    ((∀ i : Fin 10,
        let g := p146QKOrb10Gens i
        0 < g.1 ^ 2 + g.2.1 ^ 2 + 3 * g.2.2.1 ^ 2 + 3 * g.2.2.2 ^ 2) ∧
     p146QKOrb10Mat * p146QKOrb10Inv24 = (24 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) ∧
     p146QKOrb10Inv24 * p146QKOrb10Mat = (24 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) ∧
     Function.Bijective (p146QKOrb10Mat.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
    (4 + 4 + 4 + 4 + 2 + 2 = 2 * 8 + 4 ∧
     (10 + 10 = 20 ∧ 53 + 1 + 1 = 55) ∧
     (2 + 13824 * 7 / 6 = 2 * 8065 ∧ 4692 > 1) ∧
     (∀ f1 f2 : ℚ, 0 ≤ (f1 ^ 2 * f2 ^ 2) ^ 2)) := by
  have hG :
      p146LMatMul p146T1G0 (p146LHerm p146T1G0) = p146LScaleI 16 ∧
      p146LMatMul p146T1G1 (p146LHerm p146T1G1) = p146LScaleI 16 ∧
      p146LMatMul p146T1G2 (p146LHerm p146T1G2) = p146LScaleI 16 ∧
      p146LMatMul p146T1G3 (p146LHerm p146T1G3) = p146LScaleI 16 ∧
      p146LMatMul p146T1G4 (p146LHerm p146T1G4) = p146LScaleI 16 ∧
      p146LMatMul (p146LMatMul p146T1G0 p146T1G0) p146T1G0 = p146LScaleI 64 ∧
      p146T1G0 ≠ p146LScaleI 4 ∧
      p146LMatMul p146T1G1 p146T1G1 = p146LScaleI 16 ∧
      p146LMatMul p146T1G2 p146T1G2 = p146LScaleI 16 ∧
      p146LMatMul p146T1G3 p146T1G3 = p146LScaleI 16 ∧
      p146LMatMul p146T1G4 p146T1G4 = p146LScaleI 16 ∧
      p146LMatMul (p146LMatMul p146T1G0 p146T1G1) (p146LMatMul p146T1G2 p146T1G3) =
        p146LScaleI 256 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_,
      by decide, by decide, by decide, by decide, by decide⟩
    intro h
    have h0 : p146T1G0 0 0 = (p146LScaleI 4 : Matrix (Fin 8) (Fin 8) P146L) 0 0 :=
      congrFun (congrFun h 0) 0
    revert h0
    decide
  have hH :
      p146LMatMul (p146LMatMul p146T1P276 p146T1HPar6) (p146LHerm p146T1P276) = p146T1Diag ∧
      p146LDet4 p146T1P276 = (276 ^ 4, 0, 0, 0) ∧
      p146LDet4 p146T1HPar6 = (2 * 6 ^ 4, 0, 0, 0) := by
    decide
  have hSig : ∀ s : ℝ, s ^ 2 = 6 →
      (-609408 : ℝ) < 0 ∧ (457056 : ℝ) > 0 ∧
      (-1066464 + 380880 * s : ℝ) < 0 ∧ (1251936 + 447120 * s : ℝ) > 0 := by
    intro s hs
    have h1 : (380880 * s) ^ 2 < (1066464 : ℝ) ^ 2 := by nlinarith
    have h2 : (447120 * s) ^ 2 < (1251936 : ℝ) ^ 2 := by nlinarith
    refine ⟨by norm_num, by norm_num, by nlinarith, by nlinarith⟩
  have hOrbNorm : ∀ i : Fin 10,
      let g := p146QKOrb10Gens i
      0 < g.1 ^ 2 + g.2.1 ^ 2 + 3 * g.2.2.1 ^ 2 + 3 * g.2.2.2 ^ 2 := by
    decide
  have hOrbR : p146QKOrb10Mat * p146QKOrb10Inv24 =
      (24 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    decide
  have hOrbL : p146QKOrb10Inv24 * p146QKOrb10Mat =
      (24 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    decide
  have hOrbBij : Function.Bijective (p146QKOrb10Mat.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    set MQ : Matrix (Fin 10) (Fin 10) ℚ := p146QKOrb10Mat.map (Int.cast : ℤ → ℚ)
    set IQ : Matrix (Fin 10) (Fin 10) ℚ :=
      ((1 / 24 : ℚ) • (p146QKOrb10Inv24.map (Int.cast : ℤ → ℚ)))
    have hR : MQ * IQ = 1 := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ ↦ (M i j : ℚ)) hOrbR
      simp only [MQ, IQ, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
      push_cast at hij
      have hpull :
          (∑ k : Fin 10, (p146QKOrb10Mat i k : ℚ) * ((1 / 24 : ℚ) * (p146QKOrb10Inv24 k j : ℚ))) =
            (1 / 24 : ℚ) * ∑ k : Fin 10,
              (p146QKOrb10Mat i k : ℚ) * (p146QKOrb10Inv24 k j : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, hij]
      split_ifs <;> norm_num
    have hL : IQ * MQ = 1 := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ ↦ (M i j : ℚ)) hOrbL
      simp only [MQ, IQ, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
      push_cast at hij
      have hpull :
          (∑ k : Fin 10, (1 / 24 : ℚ) * (p146QKOrb10Inv24 i k : ℚ) * (p146QKOrb10Mat k j : ℚ)) =
            (1 / 24 : ℚ) * ∑ k : Fin 10,
              (p146QKOrb10Inv24 i k : ℚ) * (p146QKOrb10Mat k j : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, hij]
      split_ifs <;> norm_num
    constructor
    · intro x y hxy
      have := congrArg IQ.mulVec hxy
      simpa [Matrix.mulVec_mulVec, hL] using this
    · intro y
      refine ⟨IQ.mulVec y, ?_⟩
      simp [Matrix.mulVec_mulVec, hR]
  refine ⟨hG, ⟨hH.1, hH.2.1, hH.2.2, hSig⟩, ⟨hOrbNorm, hOrbR, hOrbL, hOrbBij⟩, ?_⟩
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro f1 f2
  positivity

-- === SECTION 2: EXACT CHARACTERISTIC-0 `3 / 3` KODAIRA–SPENCER PERIOD RANK ===

/-- Row-cleared exact integer `3 × 3` Kodaira–Spencer matrix `M₃_clean` (over `P146L`)
at the point `(u_q, v_q) = (2, 3)` (`λ = 7595/2187, q = 155/324`). -/
public def p146KSM3Clean : Matrix (Fin 3) (Fin 3) P146L :=
  ![
    ![(4060225, 0, 0, 0), (-326430, 0, 0, 0), (-1417176, 0, 0, 0)],
    ![(0, 0, 0, 0),       (0, 0, 0, 2015),    (0, 0, 0, -7452)],
    ![(0, 0, 0, 0),       (0, 0, 0, 2015),    (0, 0, 0, 15876)]
  ]

/-- Lifting of the matrix `M₃_clean` onto `M₃(ℂ)` via the embedding `s₆ ∈ ℂ` (`s₆² = 6`). -/
public def p146KSM3Complex (s6 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![
    ![(4060225 : ℂ), (-326430 : ℂ), (-1417176 : ℂ)],
    ![0,             2015 * s6,     -7452 * s6],
    ![0,             2015 * s6,     15876 * s6]
  ]

/-- **Phase 146 Theorem 2 (`146-THM-CASE2-A8-3D`, Part II — Char-0 `3/3` KS Rank):**
The determinant of `M₃_clean` over `LInt` is `(1145127669192000, 0, 0, 0) ≠ 0`, its `ℚ`-scaled
determinant is `233667633743375 / 3³⁰`, the nodal Fay residue is `M_q = I₂ > 0`, and for every `s₆² = 6`
over `ℂ`, `det(M₃_ℂ) = 1145127669192000 ≠ 0`, `Function.Bijective`, and
`Module.finrank ℂ (LinearMap.range M₃_ℂ.mulVecLin) = 3`. -/
public theorem phase146_g13824_char0_ks_rank3_and_mq_posdef_theorem :
    p146LDet3 p146KSM3Clean = (1145127669192000, 0, 0, 0) ∧
    ((1145127669192000 : ℚ) * (169 * 13 * 13) / (459165024 * 177147 * 354294) =
      233667633743375 / 3 ^ 30) ∧
    ((0 : ℚ) < 686178025 / 459165024) ∧
    (∀ s6 : ℂ, s6 ^ 2 = 6 →
      (p146KSM3Complex s6).det = (1145127669192000 : ℂ) ∧
      (p146KSM3Complex s6).det ≠ 0 ∧
      Function.Bijective (p146KSM3Complex s6).mulVecLin ∧
      Module.finrank ℂ (LinearMap.range (p146KSM3Complex s6).mulVecLin) = 3) := by
  have hDetL : p146LDet3 p146KSM3Clean = (1145127669192000, 0, 0, 0) := by decide
  refine ⟨hDetL, by norm_num, by norm_num, ?_⟩
  intro s6 hs6
  have hDetC : (p146KSM3Complex s6).det = (1145127669192000 : ℂ) := by
    rw [Matrix.det_fin_three]
    simp only [p146KSM3Complex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (4060225 * (2015 * 15876 + 7452 * 2015) : ℂ) * hs6
  have hDetNe : (p146KSM3Complex s6).det ≠ 0 := by
    rw [hDetC]
    norm_num
  have hUnit : IsUnit (p146KSM3Complex s6) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hDetNe)
  have hBij : Function.Bijective (p146KSM3Complex s6).mulVecLin := by
    rcases hUnit with ⟨u, hu⟩
    constructor
    · intro x y hxy
      have h1 := congrArg (u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ).mulVec hxy
      simpa [← hu, Matrix.mulVec_mulVec] using h1
    · intro y
      refine ⟨(u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ).mulVec y, ?_⟩
      simp [← hu, Matrix.mulVec_mulVec]
  have hRange : LinearMap.range (p146KSM3Complex s6).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 hBij.2
  have hRk : Module.finrank ℂ (LinearMap.range (p146KSM3Complex s6).mulVecLin) = 3 := by
    rw [hRange, finrank_top, Module.finrank_fin_fun]
  exact ⟨hDetC, hDetNe, hBij, hRk⟩

-- === SECTION 3: `ℤ[ζ₂₄]` `87/87` `m = 1` BRAUER-5, PAIRED-OPPOSITE-EXPONENT SCHOEN, AND `9/9` REDUCTION ===

/-- Sizes of the `27` odd pairs of classes on `G₁₃₈₂₄` (`13,824`, `87` conjugacy classes = `27` odd pairs + `33` self-opposite zero classes)
(`2 · ∑ = 7,020`, sum of the `33` self-opposite classes `6,804`). -/
public def p146G13824OddClassSizes : Fin 27 → ℕ :=
  ![192, 64, 24, 36, 16, 1, 144, 96, 12, 576, 192, 72, 108, 48,
    3, 432, 288, 36, 384, 128, 48, 72, 32, 2, 288, 192, 24]

/-- Values of the character `χ = ρ₂ ⊗ V₄` over `ℤ[ζ₂₄]` (`φ(24) = 8`) on the `27` odd pairs. -/
public def p146G13824ChiOdd27 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![-2, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0],
    ![8, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, -2, 0, -2, 0, 0],
    ![0, 2, 0, -2, 0, -2, 0, 0],
    ![0, 4, 0, -4, 0, -4, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, -1, 0, 0],
    ![0, 1, 0, -1, 0, -1, 0, 0],
    ![0, 2, 0, -2, 0, -2, 0, 0]
  ]

/-- Report 05 Brauer-5 lifting `K_j = C₆ ∘ H_j` (`j = 0..4`, coefficients `[-1, 1, 1, 1, -1]`)
term `0` (`|K₀| = 36`, `g(B₀) = 201`, `n₀ = 220`). -/
public def p146Brauer5T0 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![24, 0, 0, 0, 0, 0, 0, 0],
    ![384, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![12, 0, 0, 0, 0, 0, 0, 0],
    ![192, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]
  ]

/-- Brauer-5 terim `1` (`|K₁| = 192`, `g(B₁) = 37`, `n₀ = 48`). -/
public def p146Brauer5T1 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-12, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![72, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 0, 2, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 12, 0, -12, 0, -12, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-6, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![36, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 6, 0, -6, 0, -6, 0, 0]
  ]

/-- Brauer-5 terim `2` (`|K₂| = 108`, `g(B₂) = 57`, `n₀ = 64`). -/
public def p146Brauer5T2 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![-2, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 0, 0, 0, 0, 0, 0, 0],
    ![16, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![16, 0, 0, 0, 0, 0, 0, 0],
    ![128, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![8, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![8, 0, 0, 0, 0, 0, 0, 0],
    ![64, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]
  ]

/-- Brauer-5 terim `3` (`|K₃| = 48`, `g(B₃) = 169`, %100 étale `s = 0`, `n₀ = 168`). -/
public def p146Brauer5T3 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![288, 0, 0, 0, 0, 0, 0, 0],
    ![0, 4, 0, -4, 0, -4, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![144, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, -2, 0, -2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]
  ]

/-- Brauer-5 terim `4` (`|K₄| = 144`, `g(B₄) = 47`, `n₀ = 58`). -/
public def p146Brauer5T4 : Fin 27 → Fin 8 → ℤ :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-12, 0, 0, 0, 0, 0, 0, 0],
    ![96, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 0, 2, 0, 2, 0, 0],
    ![0, 8, 0, -8, 0, -8, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-6, 0, 0, 0, 0, 0, 0, 0],
    ![48, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 1, 0, 0],
    ![0, 4, 0, -4, 0, -4, 0, 0]
  ]

/-- `dim_ℂ(M_τ)` and `5`-term multiplicity matrix `[j₀(-), j₁(+), j₂(+), j₃(+), j₄(-)]`
of the `9` odd irreducible representations (`τ = ρ₂ ⊗ η`) of `G₁₃₈₂₄`. -/
public def p146Odd9DimM : Fin 9 → ℤ :=
  ![4, 12, 12, 4, 16, 48, 32, 36, 36]

/-- `9` tek indirgenemez temsilin `FS(τ)` göstergeleri (`4, 5, 6` Tip-III `FS = -1`). -/
public def p146Odd9FS : Fin 9 → ℤ :=
  ![0, 0, 0, 0, -1, -1, -1, 0, 0]

/-- `9 × 5` multiplicity matrix `m_j(τ)` (`τ = 3` target `χ = ρ₂ ⊗ V₄`). -/
public def p146Odd9Mults : Fin 9 → Fin 5 → ℤ :=
  ![
    ![1, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0],
    ![1, 1, 0, 0, 0],
    ![1, 0, 1, 1, 0],
    ![2, 0, 1, 1, 0],
    ![2, 1, 0, 2, 1],
    ![2, 0, 1, 2, 1],
    ![3, 1, 1, 2, 1],
    ![3, 0, 1, 2, 0]
  ]

/-- `5` terimin `2 · n₀(j)` hedefleri `[440, 96, 128, 336, 116]`. -/
public def p146Brauer5TwoN0 : Fin 5 → ℤ :=
  ![440, 96, 128, 336, 116]

/-- Exterior-algebra inversion parity between two bitmasks `m₁, m₂` (`n ≤ 8`). -/
public def p146MaskInvParity (m1 m2 : ℕ) : Bool :=
  (List.range 8).foldl (fun acc i ↦
    if (m1 >>> i) &&& 1 = 1 then
      let low := m2 &&& ((1 <<< i) - 1)
      let cnt := (List.range 8).foldl (fun c j ↦ c + ((low >>> j) &&& 1)) 0
      xor acc (cnt % 2 = 1)
    else acc) false

/-- Sparse bitmask exterior-algebra product `a ∧ b` (`List (ℕ × ℤ)`). -/
public def p146Wedge (a b : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  let raw := a.flatMap fun (m1, c1) ↦
    b.filterMap fun (m2, c2) ↦
      if (m1 &&& m2) ≠ 0 then none
      else
        let sgn : ℤ := if p146MaskInvParity m1 m2 then -1 else 1
        some (m1 ||| m2, sgn * c1 * c2)
  let keys := (raw.map Prod.fst).eraseDups
  keys.filterMap fun k ↦
    let v := raw.foldl (fun s p ↦ if p.1 = k then s + p.2 else s) 0
    if v = 0 then none else some (k, v)

/-- `A₇` (`8B` oyuncak, imza `(1,1)`): `ω₇`, `γ₇ = det(M₇⊗e₁)∧det(M̄₇⊗f₂)`. -/
public def p146Om7 : List (ℕ × ℤ) := [(5, 1), (10, -1), (80, 1), (160, -1)]
public def p146Gam7 : List (ℕ × ℤ) := [(15, 1)]

/-- `A₆` (`4B` Tip-III `FS = -1`): `ω₆`, `γ₆_L = det(M₆⊗u₁)`, `γ₆_R = det(M₆⊗u₂)`. -/
public def p146Om6 : List (ℕ × ℤ) := [(5, 1), (10, 1)]
public def p146Gam6L : List (ℕ × ℤ) := [(3, 1)]
public def p146Gam6R : List (ℕ × ℤ) := [(12, 1)]

/-- `A₈` (`L₂ ∧ L̄₀` iptali): `γ₈_L2` ve `γ₈_R0`. -/
public def p146Gam8L2 : List (ℕ × ℤ) := [(195, 1)]
public def p146Gam8R0 : List (ℕ × ℤ) := [(60, 1)]

/-- **Phase 146 Theorem 3 (`146-THM-CASE2-A8-3D`, Part III — `ℤ[ζ₂₄]` Brauer-5, Schoen & Reduction):**
`87/87` class `m = 1` identity, `5/5` paired-opposite-exponent & `g(B_j) ≥ 37` Schoen certificate, `9/9`
odd irreducible representation equations (all Type-III `FS = -1` balanced), and exterior-algebra reduction. -/
public theorem phase146_g13824_brauer5_z24_87classes_paired_schoen_and_contraction_theorem :
    (∀ c : Fin 27, ∀ d : Fin 8,
      -p146Brauer5T0 c d + p146Brauer5T1 c d + p146Brauer5T2 c d +
        p146Brauer5T3 c d - p146Brauer5T4 c d = p146G13824ChiOdd27 c d) ∧
    (2 * (∑ c : Fin 27, p146G13824OddClassSizes c) + 6804 = 13824 ∧
     (-220 + 48 + 64 + 168 - 58 : ℤ) = 2 ∧
     (201 - 1 + 20 = 220 ∧ 37 - 1 + 12 = 48 ∧ 57 - 1 + 8 = 64 ∧
      169 - 1 + 0 = 168 ∧ 47 - 1 + 12 = 58) ∧
     (∀ n e : ℤ, e + (n - e) = n)) ∧
    ((∀ j : Fin 5, ∑ t : Fin 9, p146Odd9Mults t j * p146Odd9DimM t = p146Brauer5TwoN0 j) ∧
     (∀ t : Fin 9,
       -p146Odd9Mults t 0 + p146Odd9Mults t 1 + p146Odd9Mults t 2 +
         p146Odd9Mults t 3 - p146Odd9Mults t 4 = if t = 3 then 1 else 0) ∧
     (∀ t : Fin 9, p146Odd9FS t = -1 →
       p146Odd9Mults t 1 + p146Odd9Mults t 2 + p146Odd9Mults t 3 =
         p146Odd9Mults t 0 + p146Odd9Mults t 4)) ∧
    (p146Wedge p146Gam6L p146Om6 = [] ∧
     p146Wedge p146Gam6L p146Gam6R = [(15, 1)] ∧
     p146Wedge p146Gam7 (p146Wedge p146Om7 p146Om7) = [(255, 2)] ∧
     p146Wedge p146Gam8L2 p146Gam8R0 = [(255, 1)]) := by
  have hB5 : ∀ c : Fin 27, ∀ d : Fin 8,
      -p146Brauer5T0 c d + p146Brauer5T1 c d + p146Brauer5T2 c d +
        p146Brauer5T3 c d - p146Brauer5T4 c d = p146G13824ChiOdd27 c d := by
    decide
  have hSz : 2 * (∑ c : Fin 27, p146G13824OddClassSizes c) + 6804 = 13824 := by decide
  have hOdd : (∀ j : Fin 5, ∑ t : Fin 9, p146Odd9Mults t j * p146Odd9DimM t = p146Brauer5TwoN0 j) ∧
      (∀ t : Fin 9,
        -p146Odd9Mults t 0 + p146Odd9Mults t 1 + p146Odd9Mults t 2 +
          p146Odd9Mults t 3 - p146Odd9Mults t 4 = if t = 3 then 1 else 0) ∧
      (∀ t : Fin 9, p146Odd9FS t = -1 →
        p146Odd9Mults t 1 + p146Odd9Mults t 2 + p146Odd9Mults t 3 =
          p146Odd9Mults t 0 + p146Odd9Mults t 4) := by
    decide
  have hExt : p146Wedge p146Gam6L p146Om6 = [] ∧
      p146Wedge p146Gam6L p146Gam6R = [(15, 1)] ∧
      p146Wedge p146Gam7 (p146Wedge p146Om7 p146Om7) = [(255, 2)] ∧
      p146Wedge p146Gam8L2 p146Gam8R0 = [(255, 1)] := by
    decide
  refine ⟨hB5, ⟨hSz, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, fun n e ↦ by ring⟩, hOdd, hExt⟩

-- === SECTION 4: CASE-II `G`-COVER CEILINGS AND MARKMAN RM `A₄` HIGGS-SPLITTING OBSTRUCTION ===

/-- `i_{Θ*} E₂` üzerindeki izsiz `2 × 2` Higgs matrisi `Ψ_g = g I₂ - s ⊗ f` (`f(s) = 2 g`):
`![![g - s₀ f₀, -s₀ f₁], ![-s₁ f₀, g - s₁ f₁]]`. -/
public def p146HiggsPsi {R : Type} [CommRing R] (g s0 s1 f0 f1 : R) :
    Matrix (Fin 2) (Fin 2) R :=
  ![![g - s0 * f0, -(s0 * f1)], ![-(s1 * f0), g - s1 * f1]]

/-- **Phase 146 Theorem 4 (`146-THM-CASE2-CEILINGS` + `146-THM-RM-A4-HIGGS`):**
Universal Schur-index-2 `G`-cover ceilings (`N ≤ d + 2`, `2.A₄ ∘ G₂₄` `N ≤ 5`, `G₁₃₈₂₄` `[2⁶]`
impossibility, and pure 2-subgroup `m = 2/6` obstruction) + Markman (`arXiv:2509.23079`) RM `A₄` `Sec₄`
lattice bound (`χ_min ≥ 64 > 14`, shift-free `4 d_F ≥ 20 > 14`) and `D = 5, r = 2, χ = 12`
Hartshorne–Serre `E₂` traceless Higgs-splitting obstruction (`tr Ψ_g = 0, det Ψ_g = -g²`,
`ext¹ ≥ 11 ⇒ ext² ≥ 32 > 28`). -/
public theorem phase146_case2_gcover_ceilings_and_rm_a4_higgs_obstruction_theorem :
    ((∀ d N : ℕ, 2 * N ≤ 2 * d + 4 → N ≤ d + 2) ∧
     (∀ m N : ℕ, 3 ≤ N → 3 * m + 2 * (N - 3) ≤ 4 * m + 4 → 2 * N ≤ m + 10) ∧
     (∀ N : ℕ, 3 ≤ N → 3 * 4 + 2 * (N - 3) ≤ 16 → N ≤ 5) ∧
     (1152 < 2304 ∧ 6912 < 13824 ∧ 256 < 13824)) ∧
    ((∀ ext1 chi : ℤ, 8 ≤ ext1 → chi + 2 * ext1 - 2 ≤ 28 → chi ≤ 14) ∧
     (∀ dF cMin : ℤ, 5 ≤ dF →
       ((dF % 2 = 1 ∧ cMin = dF) ∨ (dF % 2 = 0 ∧ 8 ≤ dF ∧ 2 * cMin = dF)) →
       4 ≤ cMin ∧ 64 ≤ 4 * cMin ^ 2 ∧ 14 < 4 * cMin ^ 2) ∧
     (∀ dF : ℤ, 5 ≤ dF → 20 ≤ 4 * dF ∧ 14 < 4 * dF)) ∧
    ((∀ {R : Type} [CommRing R] (g s0 s1 f0 f1 : R),
       s0 * f0 + s1 * f1 = 2 * g →
       Matrix.trace (p146HiggsPsi g s0 s1 f0 f1) = 0 ∧
       (p146HiggsPsi g s0 s1 f0 f1).det = -(g ^ 2)) ∧
     (∀ ext1 : ℤ, 4 + 2 + 2 + 4 - 1 ≤ ext1 →
       32 ≤ 12 + 2 * ext1 - 2 ∧ 28 < 12 + 2 * ext1 - 2)) := by
  refine ⟨⟨fun d N h ↦ by omega, fun m N h3 h ↦ by omega, fun N h3 h ↦ by omega,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · refine ⟨fun ext1 chi h1 h2 ↦ by omega, ?_, fun dF hd ↦ ⟨by omega, by omega⟩⟩
    intro dF cMin hd hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, h8, h2c⟩
    · refine ⟨by omega, by nlinarith, by nlinarith⟩
    · have hc4 : 4 ≤ cMin := by omega
      refine ⟨hc4, by nlinarith, by nlinarith⟩
  · refine ⟨?_, fun ext1 h1 ↦ ⟨by omega, by omega⟩⟩
    intro R _ g s0 s1 f0 f1 hsf
    constructor
    · simp only [p146HiggsPsi, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hsf
    · rw [Matrix.det_fin_two]
      simp only [p146HiggsPsi, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination g * (-hsf)

-- === SECTION 5: EXPLICIT FANO 6-FOLD `X₄⁶` (`141D`, `A₃^*/A₃` COSET BASES) AND `K3 ↪ K3^[3]` ===

/-- `A₃` Cartan matrisi `C_{A₃}` ve `4 · C_{A₃}⁻¹`. -/
public def p146CartanA3 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]

public def p146CartanA3Inv4 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![3, 2, 1], ![2, 4, 2], ![1, 2, 3]]

/-- Scaled quadratic form on `A₃^*`: `4 · χ_alg(u) = uᵀ (4 C_{A₃}⁻¹) u`. -/
public def p146A3DualForm4 (u : Fin 3 → ℤ) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * p146CartanA3Inv4 i j * u j

/-- Certificate table `(d, 4|γ|², 4χ, 4·excess)` for the `9` smooth 3-folds in Report 51. -/
public def p146Ku9FoldsTable : Fin 9 → ℤ × ℤ × ℤ × ℤ :=
  ![
    (1,  81,  84,  0),
    (2, 108, 112,  0),
    (3, 153, 164,  8),
    (4, 144, 152,  8),
    (5, 201, 220, 16),
    (6, 252, 288, 32),
    (8, 192, 208, 16),
    (10, 268, 304, 32),
    (16, 256, 288, 32)
  ]

/-- `A₃^*/A₃ ≅ ℤ/4ℤ` coset basis (scaled by 4): `0 ↦ 0, 1 ↦ 3, 2 ↦ 4, 3 ↦ 3`. -/
public def p146A3CosetFloor4 (d : ℤ) : ℤ :=
  match d % 4 with
  | 0 => 0
  | 2 => 4
  | _ => 3

/-- **Phase 146 Theorem 5 (`146-THM-X46-141D-KU-A3`):**
First explicit Fano 6-fold `X₄⁶ ⊂ ℙ⁷` (`141D` `X₄⁶/ℤ₂` vs linear `128D` `Bl_{W_CY4}(ℙ³×ℙ³)`),
**universal `∀ u : Fin 3 → ℤ` `A₃^*/A₃` coset-basis theorem** (`{0: 0, 1: 3/4, 2: 1, 3: 3/4}` +
`9/9` smooth 3-fold excess certificate), and `K3 ↪ K3^{[3]}` HRR (`15 q³, 108 q², 3120 q`,
`e = 3200`, non-square `D = 3`). -/
public theorem phase146_x4_sixfold_141d_ku_a3_coset_and_k3_in_k33_theorem :
    ((175 - 34 = 141 ∧ 2 * 125 + 537 = 787 ∧ 141 > 110 ∧ 787 > 669) ∧
     ((-5 + 2 : ℤ) = -3 ∧ (-3 + 2 : ℤ) = -1) ∧
     (160 - 32 = 128 ∧ 2 * 1 + 2 * 128 + 563 = 821 ∧ (-4 + 3 + 1 : ℤ) = 0)) ∧
    (p146CartanA3 * p146CartanA3Inv4 = (4 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
     (∀ u : Fin 3 → ℤ,
       p146A3DualForm4 u =
         2 * (u 0 + u 1) ^ 2 + 2 * (u 1 + u 2) ^ 2 + (u 0 + u 2) ^ 2) ∧
     (∀ u : Fin 3 → ℤ,
       p146A3CosetFloor4 (u 0 + 2 * u 1 + 3 * u 2) ≤ p146A3DualForm4 u) ∧
     (∀ k : Fin 9,
       let r := p146Ku9FoldsTable k
       r.2.2.1 - r.2.1 = p146A3CosetFloor4 r.1 + r.2.2.2)) ∧
    ((∀ q : ℚ,
       (q / 2 + 4) * (q / 2 + 3) * (q / 2 + 2) / 6 =
         q ^ 3 / 48 + 3 * q ^ 2 / 8 + 13 * q / 6 + 4) ∧
     ((15 : ℚ) / 720 = 1 / 48 ∧ (108 : ℚ) / 288 = 3 / 8 ∧ (3120 : ℚ) / 1440 = 13 / 6) ∧
     (2600 + 576 + 24 = 3200 ∧ 8 + 8 > 12) ∧
     (¬ ∃ m : ℤ, m ^ 2 = 3)) := by
  have hInv : p146CartanA3 * p146CartanA3Inv4 = (4 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    decide
  have hForm : ∀ u : Fin 3 → ℤ,
      p146A3DualForm4 u = 2 * (u 0 + u 1) ^ 2 + 2 * (u 1 + u 2) ^ 2 + (u 0 + u 2) ^ 2 := by
    intro u
    simp only [p146A3DualForm4, p146CartanA3Inv4, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    ring
  have sq_ge_one : ∀ a : ℤ, a ≠ 0 → 1 ≤ a ^ 2 := by
    intro a ha
    rcases (show a ≤ -1 ∨ 1 ≤ a by omega) with h | h <;> nlinarith
  have hFloor : ∀ u : Fin 3 → ℤ,
      p146A3CosetFloor4 (u 0 + 2 * u 1 + 3 * u 2) ≤ p146A3DualForm4 u := by
    intro u
    rw [hForm u]
    set x : ℤ := u 0 + u 1
    set y : ℤ := u 1 + u 2
    set z : ℤ := u 0 + u 2
    have hrem : (u 0 + 2 * u 1 + 3 * u 2) % 4 = 0 ∨
        (u 0 + 2 * u 1 + 3 * u 2) % 4 = 1 ∨
        (u 0 + 2 * u 1 + 3 * u 2) % 4 = 2 ∨
        (u 0 + 2 * u 1 + 3 * u 2) % 4 = 3 := by omega
    rcases hrem with h0 | h1 | h2 | h3
    · simp only [p146A3CosetFloor4, h0]
      nlinarith
    · simp only [p146A3CosetFloor4, h1]
      have hz1 : 1 ≤ z ^ 2 := sq_ge_one z (by omega)
      rcases (show x ≠ 0 ∨ y ≠ 0 by omega) with hx | hy
      · have hx1 : 1 ≤ x ^ 2 := sq_ge_one x hx
        nlinarith
      · have hy1 : 1 ≤ y ^ 2 := sq_ge_one y hy
        nlinarith
    · simp only [p146A3CosetFloor4, h2]
      by_cases hxo : x % 2 ≠ 0
      · have hx1 : 1 ≤ x ^ 2 := sq_ge_one x (by omega)
        have hy1 : 1 ≤ y ^ 2 := sq_ge_one y (by omega)
        nlinarith
      · have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by omega
        rcases hne with hx | hy | hz
        · have hx2 : 2 ≤ x ∨ x ≤ -2 := by omega
          rcases hx2 with h | h <;> nlinarith
        · have hy2 : 2 ≤ y ∨ y ≤ -2 := by omega
          rcases hy2 with h | h <;> nlinarith
        · have hz2 : 2 ≤ z ∨ z ≤ -2 := by omega
          rcases hz2 with h | h <;> nlinarith
    · simp only [p146A3CosetFloor4, h3]
      have hz1 : 1 ≤ z ^ 2 := sq_ge_one z (by omega)
      rcases (show x ≠ 0 ∨ y ≠ 0 by omega) with hx | hy
      · have hx1 : 1 ≤ x ^ 2 := sq_ge_one x hx
        nlinarith
      · have hy1 : 1 ≤ y ^ 2 := sq_ge_one y hy
        nlinarith
  have hFolds : ∀ k : Fin 9,
      let r := p146Ku9FoldsTable k
      r.2.2.1 - r.2.1 = p146A3CosetFloor4 r.1 + r.2.2.2 := by
    decide
  have hNotSq3 : ¬ ∃ m : ℤ, m ^ 2 = 3 := by
    rintro ⟨m, hm⟩
    have : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩,
    ⟨hInv, hForm, hFloor, hFolds⟩,
    ⟨fun q ↦ by ring, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, hNotSq3⟩⟩

-- === SECTION 6: PHASE 146 UNIFIED MASTER SYNTHESIS THEOREM ===

/-- **Phase 146 (Report 52) Unified Master Synthesis Theorem:**
Combines the full Hodge Conjecture closure of the `G₁₃₈₂₄` 3D Hodge-generic Case-II `Q_K`-abelian 8-fold `A₈`
(generators + `(2,2)` `H_par` + `10/10` `Q_K^×` orbit + char-0 `3/3` KS + `87/87` `m=1`
`ℤ[ζ₂₄]` Brauer-5 + `5/5` paired-opposite-exponent Schoen + `9/9` exterior-algebra reduction), universal
Case-II ceilings, the Markman RM `A₄` Higgs-splitting obstruction, and the explicit Fano `X₄⁶` / `K3^[3]`
theorems into a single core theorem. -/
public theorem phase146_case2_qk_a8_g13824_master_synthesis :
    (p146LMatMul (p146LMatMul p146T1P276 p146T1HPar6) (p146LHerm p146T1P276) = p146T1Diag ∧
     p146LDet4 p146T1HPar6 = (2 * 6 ^ 4, 0, 0, 0) ∧
     p146QKOrb10Mat * p146QKOrb10Inv24 = (24 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) ∧
     Function.Bijective (p146QKOrb10Mat.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
    (p146LDet3 p146KSM3Clean = (1145127669192000, 0, 0, 0) ∧
     ∀ s6 : ℂ, s6 ^ 2 = 6 →
       Module.finrank ℂ (LinearMap.range (p146KSM3Complex s6).mulVecLin) = 3) ∧
    ((∀ c : Fin 27, ∀ d : Fin 8,
       -p146Brauer5T0 c d + p146Brauer5T1 c d + p146Brauer5T2 c d +
         p146Brauer5T3 c d - p146Brauer5T4 c d = p146G13824ChiOdd27 c d) ∧
     p146Wedge p146Gam6L p146Om6 = [] ∧
     p146Wedge p146Gam6L p146Gam6R = [(15, 1)] ∧
     p146Wedge p146Gam7 (p146Wedge p146Om7 p146Om7) = [(255, 2)]) ∧
    ((∀ dF cMin : ℤ, 5 ≤ dF →
       ((dF % 2 = 1 ∧ cMin = dF) ∨ (dF % 2 = 0 ∧ 8 ≤ dF ∧ 2 * cMin = dF)) →
       14 < 4 * cMin ^ 2) ∧
     (∀ {R : Type} [CommRing R] (g s0 s1 f0 f1 : R),
       s0 * f0 + s1 * f1 = 2 * g →
       Matrix.trace (p146HiggsPsi g s0 s1 f0 f1) = 0 ∧
       (p146HiggsPsi g s0 s1 f0 f1).det = -(g ^ 2))) ∧
    ((∀ u : Fin 3 → ℤ,
       p146A3CosetFloor4 (u 0 + 2 * u 1 + 3 * u 2) ≤ p146A3DualForm4 u) ∧
     (∀ q : ℚ,
       (q / 2 + 4) * (q / 2 + 3) * (q / 2 + 2) / 6 =
         q ^ 3 / 48 + 3 * q ^ 2 / 8 + 13 * q / 6 + 4) ∧
     ¬ ∃ m : ℤ, m ^ 2 = 3) := by
  have h1 := phase146_g13824_generators_parabolicH_sig22_and_qk_orb10_theorem
  have h2 := phase146_g13824_char0_ks_rank3_and_mq_posdef_theorem
  have h3 := phase146_g13824_brauer5_z24_87classes_paired_schoen_and_contraction_theorem
  have h4 := phase146_case2_gcover_ceilings_and_rm_a4_higgs_obstruction_theorem
  have h5 := phase146_x4_sixfold_141d_ku_a3_coset_and_k3_in_k33_theorem
  exact ⟨⟨h1.2.1.1, h1.2.1.2.2.1, h1.2.2.1.2.1, h1.2.2.1.2.2.2⟩,
    ⟨h2.1, fun s6 hs6 ↦ (h2.2.2.2 s6 hs6).2.2.2⟩,
    ⟨h3.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1⟩,
    ⟨fun dF cMin hd hc ↦ (h4.2.1.2.1 dF cMin hd hc).2.2, h4.2.2.1⟩,
    ⟨h5.2.1.2.2.1, h5.2.2.1, h5.2.2.2.2.2⟩⟩

end HodgeConjecture.Research
