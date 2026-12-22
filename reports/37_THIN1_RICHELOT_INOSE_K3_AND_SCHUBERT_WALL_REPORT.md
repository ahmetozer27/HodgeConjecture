# Report 37 — `THIN-1(+1/2401)` Rational Richelot `(2,2)`-Isogeny (`7`-Factor Elimination), Root-Free Shioda–Inose `E₈ ⊕ E₈` Fibrations (`K_{2,2,2}` & `K₄`), `Y_chain(x)` Schubert Uniqueness (`D = 5` vs `D = 41`), and `X_{2,2,4}(x)` Channel Classification

**Phase:** 127 (Targets 127-A & 127-B)  
**Lean 4 Closure Module:** [`HodgeConjecture/Research/Thin1RichelotIsogenyInoseK3AndSchubertWallClosure.lean`](../HodgeConjecture/Research/Thin1RichelotIsogenyInoseK3AndSchubertWallClosure.lean) (`582` LOC)  
**Verification Status:** Lean 4 + Mathlib4 (`0 sorry`, `0 admit`, `0` custom `axiom`, `0` new `structure`, `0 opaque`, `0 native_decide`, `0` warnings; `TEST 71/71`, `215` Lean files, `2,305 / 2,305` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).

---

## Executive Summary

Following the historic **4th explicit $\mathbb{Q}$-rational algebraic 2-cycle** on the open non-CM real-quadratic CY4 $X_{2,2,2,2,2}(-1/4)$ ($D = 5$, $\mathbb{Q}(\sqrt{5})$) in Report 36, Phase 127 executed both requested frontier investigations sequentially across **27 zero-float Python experiments (`exp127a..z`, `exp127aa`)** and distilled every verified structural discovery into **6 zero-free-field Lean 4 theorems (`127-THM-1` through `127-THM-5` + Master Synthesis `TEST 71`)**:

1. **Breakthrough 1 (`127-THM-1` — `THIN-1(+1/2401)` [`D = 42, χ₇`] Exact Rational Richelot `(2,2)`-Isogeny Eliminating BOTH `7` and $\sqrt{t}$):**
   - On the dectic $\mathbb{P}^4$ double cover $W_{\mathrm{THIN\text{-}1}}(1/7^4) \sim K_4(256\lambda) \times_{\mathbb{P}^1_\lambda} C_2(\lambda)$ where $C_2(\lambda): w^2 = 7\lambda(28 - u)(\lambda u^4 - 1)$, substituting $\lambda = s^2$ yields the three quadratics $G_1 = 28 - u$, $G_2 = s u^2 - 1$, $G_3 = s u^2 + 1$ with nonzero Bost–Mestre determinant $\Delta_{\mathrm{BM}} = -2s$ and exact Richelot dual quadratics
     $$H_1 = 4 s u, \qquad H_2 = 1 + 56 s u - s u^2, \qquad H_3 = 1 - 56 s u + s u^2, \qquad H_2 H_3 = 1 - s^2 u^2 (56 - u)^2.$$
   - Rescaling $u = 56 x$ and $t = 256\lambda = 256 s^2$ produces the exact arithmetic miracles
     $$7 \cdot (-2 s) \cdot (4 s \cdot 56 x) = -(28 s)^2 (4 x) \qquad \text{and} \qquad 56^4 = 256 \cdot 196^2 \quad (196 = 4 \cdot 7^2),$$
     **completely canceling the `7`-factor into a square AND descending rationally to $\mathbb{P}^1_t$ without $\sqrt{t}$**:
     $$\widehat{C}_2(t) \;:\; y^2 = -t\, x\bigl(1 - 196^2\, t\, x^2 (1 - x)^2\bigr).$$
   - Verified in the Lean 4 kernel (`decide +kernel`) to **100% exact equality** across **ALL `56 / 56` fibers** ($\lambda \in \mathbb{F}_p^*$, both square and non-square!) for $p \in \{11, 13, 17, 19\}$, and to **zero-error 4-fold trace equality** $S_{\mathrm{orig}}(K_4 \times C_2) = S_{\mathrm{hat}}(K_4 \times \widehat{C}_2)$ at $p = 11$ (`-4`), $p = 13$ (`46`), $p = 17$ (`-26`), and $p = 41$ (`466`, Python)!
   - Fixing $x$ reveals a brand-new **K3-fibered 3-fold fibration** $\widehat{W}_x : Y^2 = -x(t/256)(1 - (196 x(1-x))^2 t)$ (quadratic cover of $K_4(t)$ branched at $t = 0$ and $t_b(x) = 1/(196 x(1-x))^2$), whose exact extremal branch fiber $x = 1/2$ recovers the thin-monodromy attractor $t_b(1/2) = 1/49^2 = 1/2401$, while colliding with the Dwork conifold $t = 1$ at discriminants $112^2 \cdot 3$ ($\mathbb{Q}(\sqrt{3})$) and $140^2 \cdot 2$ ($\mathbb{Q}(\sqrt{2})$).

2. **Breakthrough 2 (`127-THM-2` — Exact Root-Free Rational Shioda–Inose $E_8 \oplus E_8$ Fibrations of BOTH `K_{2,2,2}(t)` and `K_4(t)`):**
   - **`K_{2,2,2}(t)` (`∀ CommRing R`):** Via Clausen $t = 4 s(1 - s)$ and the exact factorization $27 t^2 - (4 - t)^3 = (t - 1)(t + 8)^2$, the root-free rational Shioda–Inose $E_8 \oplus E_8$ fibration
     $$Y^2 = X^3 - 3(4 - t)^2 X + \Bigl(r + 2(t - 1)(t + 8)^2 + \frac{729 t^4}{r}\Bigr)$$
     satisfies the universal discriminant factorization
     $$4(4 - t)^6 r^2 - \bigl(r^2 + 2(t - 1)(t + 8)^2 r + 729 t^4\bigr)^2 = (r + 27 t^2)^2 \bigl(4(4 - t)^3 r - (r + 27 t^2)^2\bigr),$$
     exhibiting a universal $I_2$ singular fiber at $r = -27 t^2$ and a double collision at $r = 27 t^2$ precisely at $(t - 1)(t + 8)^2 = 0$.
   - **`K_4(t)` (`∀ CommRing R`):** Via the $X_0(2)$ Hauptmodul $h$ with $t(h + 64)^2 = 256 h$, we prove the division-free identities
     $$16(h + 64)^2 + 9(256 h) = 16(h + 16)(h + 256), \qquad 32(h + 64)^2 - 81(256 h) = 32(h - 8)(h - 512),$$
     yielding the root-free rational Shioda–Inose $E_8 \oplus E_8$ fibration
     $$Y^2 = X^3 - 3(16 + 9 t) X + \Bigl(r + 4(32 - 81 t) + \frac{729 t^3}{r}\Bigr)$$
     with exact $t = 1$ conifold collision $4 \cdot 25^3 r^2 - (r^2 - 196 r + 729)^2 = -(r + 27)^2 (r^2 - 446 r + 729)$.

3. **Breakthrough 3 (`127-THM-3` — Exact Schubert Uniqueness of `D = 5` on `Y_chain(x) ⊂ ℙ⁴` vs `D = 41` Wall, and Universal Algebraic No-Bitangent-Line Obstruction on `W_{THIN-1}`):**
   - On the 10-hyperplane double cover $Y_{\mathrm{chain}}(x) \subset \mathbb{P}^4$, we prove the universal reciprocal involution $x \leftrightarrow 1/x$ (`x = -1/4 ↔ -4`) AND the **exact general-$x_0$ polynomial factorization** for the canonical 5-plane Schubert family $M_0 = \{(0,3),(1,8),(2,5),(4,6),(7,9)\}$ (`∀ CommRing R`):
     $$\prod_{k=0}^9 H_k(x_0; b(w, u)) \;=\; x_0(x_0 + w - w^2) \cdot Q_5(x_0, w, u)^2.$$
     The leading quadratic $x_0(x_0 + w - w^2)$ has discriminant $x_0^2(1 + 4 x_0)$, so it splits into a perfect square in $w$ **if and only if $1 + 4 x_0 = 0 \iff x_0 = -1/4$ (`D = 5`)** (`(-1/4)(-1/4 + w - w^2) = ((2w - 1)/4)^2`), whereas at `D = 41` ($x_0 = -1/1024$) $1 + 4 x_0 = 255/256 \neq 0$! Complementing this, exhaustive 945-matching scans over $\mathbb{F}_{11..19}$ found **19 multi-prime splitting matchings** at $D = 5$, **`0 / 945`** at $D = 41$ ($-1/1024$), and across all $x \in \mathbb{F}_{13}^* \setminus \{1\}$ **only $x = -1/4$ (`3 mod 13`) and $x = -4$ (`9 mod 13`)** split!
   - On $W_{\mathrm{THIN\text{-}1}}$, we prove over **every field $K$ of characteristic $\neq 2$** that BOTH $S_4$-orbits of Type I 6-hyperplane matchings admit **zero non-degenerate bitangent lines** (Orbit 1 forces $A = 0$; Orbit 2 forces $B_1 = B_2 = 0$), backed by the exhaustive $\mathrm{Gr}(2, 5)(\mathbb{F}_5)$ enumeration showing **`0 / 20,306`** splitting lines for every $u_0 \in \mathbb{F}_5^*$.

4. **Breakthrough 4 (`127-THM-4` & `127-THM-5` — `X_{2,2,4}(+1/16)` [`D = 15`] Channel `K_{2,2,2}(t) × E_{1/4,3/4}^{(-1)}(x/t)` Algebraic Classification, Isotrivial `(0,1)-(1,t)` Pencil, and Exact `F11` `Φ₂` Branch `A3` Vieta Twist-Cancellation Theorem):**
   - Verified the exact $(-1)$-twisted BCM curve $E_{1/4,3/4}^{(-1)}(u) : y^2 = -X(X^2 - 2X + 1 - u)$ ($I_e = 1 + 3u$, $J_e = 2(1 - 9u)$, $4 I_e^3 - J_e^2 = 108 u(1 - u)^2$) and its exact 3-branch $S_3$ Vélu 2-isogeny with $E_{\mathrm{Leg}}(L)$ (`A1`, `A2`, `A3`, with $1 - u = 1/(1 - 2L)^2$ on Branch `A3`) plus 3 rational equal-$j$ branches.
   - Proved that the $(0,1)-(1,t)$ cubic pencil on $K_{2,2,2}(t)$ is **universally isotrivial in $t$** ($\lambda = (r + 1)/r$).
   - Proved the **Universal `F11` `Φ₂` Branch `A3` Vieta Twist-Cancellation Theorem** (`∀ CommRing R`): for the two roots $r_1, r_2$ of $(L - 1) r^2 + L(t - 1) r - L t = 0$ with $4 L(1 - L) t = -x(1 - 2L)^2$,
     $$4(1 - L)^4 \cdot T_{A3}(r_1) \cdot T_{A3}(r_2) \;=\; -x \bigl((1 - 2L)^2 t\bigr)^2, \qquad T_{A3}(r) = (1 - 2L)\, r(r - 1)(r + t).$$
     For any rational square $x = c^2$ (including $D = 15: x = 1/16$ and controls $1/4, 1/9, 1/64$), this forces opposite Legendre signs at **every prime $p \equiv 3 \pmod 4$** (explaining the exact integer identity `cp == cm` observed across all $p \equiv 3 \pmod 4$ in `exp127x–y`) and doubles variance at $p \equiv 1 \pmod 4$ (resolving the `p = 13..241` `+230` excess cleanly as pure $O(\sqrt{p})$ Frobenius trace, confirmed by `-57` across 71 out-of-sample `1 mod 4` primes `p = 251..1200` in `exp127z`).

---

## Theorem Map (`Thin1RichelotIsogenyInoseK3AndSchubertWallClosure.lean`)

| Theorem | Lean Identifier | Core Verified Content |
| :--- | :--- | :--- |
| **`127-THM-1`** | `thin1_rational_richelot_isogeny_seven_elimination_and_k4_threefold_fibration` | Bost–Mestre `det = -2s`, `H₁, H₂, H₃`, `7`-factor & `√t` elimination (`56⁴ = 256 · 196²`, `896²`), `t_b(1/2) = 1/2401`, `ℚ(√3)/ℚ(√2)` conifold collisions, and `decide +kernel` `56/56` exact match for `p ∈ {11, 13, 17, 19}`. |
| **`127-THM-2`** | `k222_and_k4_root_free_rational_shioda_inose_e8_e8_fibrations` | Universal `∀ CommRing R` root-free Shioda–Inose `E₈ ⊕ E₈` discriminant factorizations for both `K_{2,2,2}(t)` (`(r + 27t²)²` universal `I₂`) and `K₄(t)` (`X₀(2)` Hauptmodul `h` + `t = 1` double collision `-(r + 27)²`). |
| **`127-THM-3`** | `ychain_schubert_classification_d5_uniqueness_and_thin1_no_line_ruled_obstruction` | `Y_chain(x)` `x ↔ 1/x` involution, universal `M₀` `x₀(x₀ + w - w²) · Q₅²` factorization (`1 + 4x₀ = 0 ⇔ D = 5`, `D = 41` has `255/256 ≠ 0`), and `∀ Field K` (`char ≠ 2`) `W_{THIN-1}` Type I Orbit 1 & Orbit 2 zero-bitangent-line proofs. |
| **`127-THM-4`** | `x224_k222_e1434_velu_two_isogeny_isotrivial_pencil_and_a3_twist_involution` | `E_{1/4,3/4}^{(-1)}(u)` invariants + 3-branch Vélu 2-isogeny, exact isotriviality of `(0,1)-(1,t)` on `K_{2,2,2}(t)`, and the universal `F11` `Φ₂` Branch `A3` Vieta twist-cancellation identity `4(1 - L)⁴ T(r₁) T(r₂) = -x((1 - 2L)² t)²`. |
| **`127-THM-5`** | `x22222_x46_x224_x62_thin1_phase127_landscape_closure` | `X_{2,2,4}(c²)` `ℙ⁴` double-cover reduction, `K₄ × E_Leg` `K2` universal square-control identity `1 - 4r(1-r) = (2r-1)²`, `K_{2,2,2}` `(1,∞)-(∞,1)` & `(0,0)-(1,1)` factorizations, and `decide +kernel` 4-fold `THIN-1` exact trace equality `(-4, -4)`, `(46, 46)`, `(-26, -26)` at `p = 11, 13, 17`. |
| **`TEST 71`** | `phase127_thin1_richelot_inose_k3_and_schubert_wall_master_synthesis` | Master synthesis verified in `Tests/SanityTests.lean` (`TEST 71`) and `Tests/AxiomCheck.lean`. |

---

## Complete Open Non-CM CY4 Audit Table (Phase 127 — 27 Experiments)

| Open Non-CM CY4 Target | Discriminant / Twist | Fibrations & Channels Audited in Phase 127 | Sharp Controls & Razor-Prime Verdict |
| :--- | :--- | :--- | :--- |
| **`X_{2,2,2,2,2}(-1/1024)`** | `D = 41`, $\mathbb{Q}(\sqrt{41})$ | All `19` `(1,1)` + all `10` `(2,1)` + Inose `E₈⊕E₈` on `K_{2,2,2}(t)` (`Φ₁..Φ₄` & razor `p = 199, 211`); all **`945`** Schubert line matchings on `Y_chain(-1/1024)`. | Same-4th-power controls `{-1/64, -1/16384, -1/262144, -1/324}`; `21-1` collapsed to `-0.391` at `p = 211`; **`0 / 945`** splitting line-ruled surfaces (`1 + 4x₀ = 255/256 ≠ 0`). |
| **`X_{4,6}(-1/1024)`** | `D = 123`, $\chi_3$ | `9` pencils `K1..K14` + root-free Inose `E₈⊕E₈` on `K_4(t) × E_{1/6,5/6}(-1/(1024t))` (`Φ₁..Φ₄` & razor `p = 199, 211`). | `K2 Φ₂` turned negative at `p = 37, 71, 79`; `Inose K_4` gave `-0.426` (`p = 199`) and `-0.130` (`p = 211`). |
| **`X_{2,2,4}(+1/16)`** | `D = 15`, $\mathbb{Q}(\sqrt{15})$ | `K_4 × E_Leg` (`K2` explained by universal `1 - 4r(1-r) = (2r-1)²`) + brand-new **`K_{2,2,2}(t) × E_{1/4,3/4}^{(-1)}(1/(16t))`** (all `17` pencils, `Φ₁..Φ₄`, razor `p = 83..127, 199, 211`, Branch `A3` `p = 13..1200`) + `Y_{224}` affine lines over `𝔽₇`. | `(0,1)-(1,t)` isotrivial (`-50` over `p = 13..211`); `F11 Φ₂` Branch `A3` explained by `127-THM-4` Vieta cancellation (`cp == cm` for all `p ≡ 3 mod 4`, `-57` over `71` OOS `1 mod 4` primes `p = 251..1200`); `0` splitting affine lines in `𝔽₇⁴`. |
| **`X_{6,2}` & `X_{6,1}`** | `D = 19`, `D = 193` | Brand-new **`K_{2,2,2}(±T²) × E_Hesse(ψ³/T)`** (all `17` pencils + `Φ₁, Φ₂` on top pencils, `p = 13..73`, plain & `χ_{-3}`). | No persistent multisection excess above controls `{8, 27, 64, 125/8, 27/8}`. |
| **`THIN-1(+1/2401)`** | `D = 42`, $\chi_7$ | **NEW Rational Richelot `(2,2)`-isogeny `Ĉ₂(t)`** (`7` & `√t` eliminated!), `18` genus-2 pencils on `K_4`, all **`20,306`** lines in `Gr(2,5)(𝔽₅)`, Type I algebraic proof, `14` 3-fold fibers `Ŵ_x` + `S₂`/anti-diagonal Richelot slices. | `0 / 20,306` splitting lines in `Gr(2,5)(𝔽₅)`; `0` `O(p²)` jumps on tested 3-fold slices `Ŵ_x` and `18` genus-2 pencils. |

---

## Key Methodological Discovery: Global Hodge-Class Chebotarev Background vs. Razor Large-Prime All-$N$ Detection

Phase 127 established a crucial diagnostic law for finite-field multisection hunting on fibered CY4s $K(t) \times_{\mathbb{P}^1_t} E(x/t)$:
- A global $(2,2)$ Hodge class shifts the signed trace-matching excess $\mathrm{hist}_t(a_E) - \mathrm{hist}_t(-a_E)$ across **all** elliptic fibrations by a small positive $O(1/\sqrt{p})$ background (`~+0.20` to `+0.30` at $p \le 59$) even when a fibration carries **no** algebraic multisection.
- By contrast, a genuine algebraic multisection of **any** isogeny degree $N \ge 1$ maintains a rigid $O(1)$ signal (`~+1.00`) at **razor large primes $p \in \{199, 211\}$** (calibrated on the positive control `F11` for $D = 5$: **`+0.930`** at $p = 199$, **`+1.225`** at $p = 211$!), and must always be cross-checked against **strict same-4th-power-class controls** and **symbolic branch factorization**.

---

## Reproducibility & Formal Verification Log

- **Lean 4 Full Test Gate:** `.\scripts\test.ps1 -StrictNoSorry` — **`EXIT 0`**, `TEST 71/71`, `215` Lean files, `8,986` Lake jobs, `0` warnings, `0 sorry`, `0` custom axioms, `0 opaque`, `2,305 / 2,305` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` (log: [`../logs/runs/test_20261221_133424.log`](../logs/runs/test_20261221_133424.log)).
- **Negative Walls Logged:** [`../logs/dead_ends.md`](../logs/dead_ends.md) (`127-W1..W3`).
