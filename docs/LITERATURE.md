# Core Literature, 2025–2026 Frontier Status & Project Closed-Wall Reference Guide

> **Mandatory Agent & Researcher Check (`AGENTS.md` §1.8):** Before proposing any new target, proof strategy, or computational experiment, cross-check **(1) Solved Literature**, **(2) Proved Project Milestones (Reports 04–45)**, and **(3) Closed Core Walls (Phases 57–136)** below. Never re-target an already-solved problem as "open" and never re-propose a closed wall.

---

## 1. Official Problem Statement & Surveys

1. **P. Deligne**, *The Hodge Conjecture*, Clay Mathematics Institute Millennium Prize Problems (2000).
   - Canonical formulation of the conjecture, historical context, and why integral/Kähler versions fail.
2. **J. D. Lewis**, *A Survey of the Hodge Conjecture*, 2nd ed., CRM Monograph Series Vol. 10, AMS (1999).
3. **C. Voisin**, *Hodge Theory and Complex Algebraic Geometry I & II*, Cambridge University Press (2002–2003).
   - Standard modern reference covering Kähler identities, Hodge decomposition, Lefschetz `(1,1)`, IVHS, Bloch–Srinivas, and algebraic cycles.
4. **P. Griffiths & J. Harris**, *Principles of Algebraic Geometry*, Wiley (1978).

---

## 2. Foundational Positive Results

5. **S. Lefschetz** (1924), *L'analysis situs et la géométrie algébrique* — Proof of the `(1,1)` theorem.
6. **J.-P. Serre** (1956), *Géométrie algébrique et géométrie analytique (GAGA)*, Ann. Inst. Fourier 6.
7. **P. Deligne** (1982), *Hodge cycles on abelian varieties* (notes by J. S. Milne), LNM 900 — Every Hodge class on an abelian variety is absolute Hodge.
8. **E. Cattani, P. Deligne, A. Kaplan** (1995), *On the locus of Hodge classes*, J. Amer. Math. Soc. 8 — Algebraicity of Hodge loci in variations of Hodge structure.
9. **B. Bakker, Y. Brunebarbe, J. Tsimerman** (2020), *o-minimal GAGA and a conjecture of Griffiths*, Invent. Math. — Modern o-minimal proof of CDK and algebraicity of period images.
10. **S. Bando & Y.-T. Siu** (1994), *Stable sheaves and Einstein–Hermitian metrics*, Geometry and Analysis on Complex Manifolds — Admissible HYM metrics on slope-polystable reflexive sheaves (key input to our `121-W2` curvature No-Go).
11. **S. Boucksom, J.-P. Demailly, M. Păun, T. Peternell** (2013), *The pseudo-effective cone of a compact Kähler manifold and varieties of negative Kodaira dimension* (BDPP), J. Algebraic Geom. 22 — Uniruledness criterion from non-pseudoeffective $K_X$ (used in our Fermat Reports 06 & 14).
12. **A. Bayer, E. Macrì, P. Stellari** (2016), *The space of stability conditions on abelian threefolds, and on some Calabi–Yau threefolds*, Invent. Math. 206 — Unconditional Bogomolov–Gieseker type inequality on abelian 3-folds.
13. **S. Bloch, H. Esnault, M. Kerz** (2014), *p-adic deformation of algebraic cycle classes*, Invent. Math. 195 — Formal $p$-adic lifting in $\varprojlim_n K_0(\mathcal{A}_n)_\mathbb{Q}$ (see obstruction `115-W2`).

---

## 3. Counterexamples to Strengthenings (Critical Guardrails)

14. **M. F. Atiyah & F. Hirzebruch** (1962), *Analytic cycles on complex manifolds*, Topology 1 — Torsion counterexamples to the Integral Hodge Conjecture.
15. **J. Kollár** (1992), *Trento examples* — Non-torsion counterexamples to the Integral Hodge Conjecture on smooth projective 3-folds.
16. **C. Voisin** (2002), *A counterexample to the Hodge conjecture extended to Kähler varieties*, IMRN — Even Chern classes of coherent sheaves fail to span rational Hodge classes on general compact Kähler manifolds.
17. **A. Grothendieck** (1969), *Hodge's general conjecture is false for trivial reasons*, Topology 8 — Corrected formulation of the Generalized Hodge Conjecture (GHC).

---

## 4. 2019–2026 Frontier Literature (Abelian Varieties, K3/HK, Fermat, High-Coniveau)

### Abelian Varieties of Weil Type & Semi-Regularity
18. **A. Weil** (1977), *Abelian varieties and the Hodge ring* — Introduction of Weil classes on abelian $2m$-folds.
19. **C. Schoen** (1988, 1998), *Hodge classes on self-products of a variety with an automorphism*, Compositio Math. — Proved Weil classes algebraic for **all** $\mathbb{Q}(\sqrt{-3})$-Weil fourfolds (arbitrary discriminant) and $\mathbb{Q}(i)$ ($\delta = 1$); degeneration descent $A_{2n+2} \leadsto A_{2n} \times A_2$.
20. **B. Moonen & Yu. Zarhin** (1999), *Hodge classes on abelian varieties of low dimension*, Math. Ann. 315 — Reduced the Hodge Conjecture for all abelian fourfolds (and fivefolds) to Weil-type fourfolds.
21. **J. P. Pridham** (2024), *Semi-regularity and obstructions for algebraic cycles* — Higher Buchweitz–Flenner semi-regularity controlling formal deformations of cycles/sheaves.
22. **E. Markman** (Feb/Jun 2025), *Cycles on abelian $2n$-folds of Weil type from secant sheaves on abelian $n$-folds*, [arXiv:2502.03415](https://arxiv.org/abs/2502.03415) — **SOLVES** Weil classes for **all split ($\delta = -1$) abelian sixfolds of Weil type** (all imaginary quadratic fields) via secant sheaves on abelian 3-folds + Orlov derived equivalence + Buchweitz–Flenner semi-regularity, and by Schoen degeneration **SOLVES the full Hodge Conjecture for ALL abelian fourfolds and fivefolds (all fields, all discriminants)**. *(Do NOT treat abelian 4-folds as an open problem!)*
23. **E. Markman** (Sep 2025), *Secant sheaves on abelian $n$-folds with real multiplication and Weil classes on abelian $2n$-folds with complex multiplication*, [arXiv:2509.23079](https://arxiv.org/abs/2509.23079), and *Secant sheaves and Weil classes on abelian varieties*, [arXiv:2509.23403](https://arxiv.org/abs/2509.23403) — Extends the secant-sheaf framework to $n = 4$ / CM abelian 8-folds, leaving the search for semi-regular $\mathcal{E}$ open *(see our Closed Wall `121-W1..W3` in Report 32!)*.
24. **S. Floccari & L. Fu** (2025/2026), *On the Hodge conjecture for Weil fourfolds via O'Grady's sixfolds (OG6)*, [arXiv:2504.13607](https://arxiv.org/abs/2504.13607) — Geometric proof for discriminant-1 Weil fourfolds and all their powers via crepant resolutions of singular OG6 varieties.
25. **B. van Geemen & A. Rapagnetta** (2026), [arXiv:2607.18341](https://arxiv.org/abs/2607.18341) — Hyperkähler/moduli proof for split Weil fourfolds.
26. **A. Patel & Y. Zhang** (2025), [arXiv:2506.13729](https://arxiv.org/abs/2506.13729) — Étale cyclic transfer and Prym–Weil cycles.
27. **Severn** (Oct 2026 preprint) — Non-split $\mathbb{Q}(i), \det = -3$ Weil sixfold approach via single curve cover + Milne (1999) *(our Report 04 already proved ALL discriminants for $K = \mathbb{Q}(i)$ Weil sixfolds zero-sheaf without Milne 1999)*.

### K3 Surfaces, Real Multiplication (RM), Hodge Similarities & Hyperkähler Manifolds
28. **N. Buskin** (2019), *Every rational Hodge isometry between two K3 surfaces is algebraic*, J. Reine Angew. Math. 755 — **SOLVES** all rational Hodge isometries ($q = 1$) between projective K3 surfaces.
29. **D. Huybrechts** (2019), *Motives of isogenous K3 surfaces*, Comment. Math. Helv. 94 — Derived/Brauer-twisted proof of Buskin's theorem for all K3 Hodge isometries.
30. **B. Wieneck** (2016), *On polarization types of Lagrangian fibrations* — Proves every Lagrangian fibration on a $K3^{[n]}$-type hyperkähler manifold has principal polarization type `(1, ..., 1)` (only $\mathrm{Kum}_n$-type allows non-principal types).
31. **M. Varesco** (2023/2024), *Hodge similarities, algebraic classes, and Kuga–Satake varieties*, Math. Z. ([arXiv:2304.02519](https://arxiv.org/abs/2304.02519)) & *The Hodge conjecture for powers of K3 surfaces of Picard number 16* — Proves algebraicity of Hodge similarities via symplectic automorphisms ($\operatorname{rank} T \le 13$ for $d = 2$, $\le 9$ for $d = 3$, $\le 5$ for $d = 5$) and first 4D degree-2 RM families ($\rho = 16$).
32. **B. van Geemen & M. Schütt** (2025), *K3 surfaces with real multiplication*, Forum of Mathematics, Sigma 13, e2 ([arXiv:2310.05196](https://arxiv.org/abs/2310.05196)) — Constructed 4D $\rho = 10$ $\mathbb{Q}(\sqrt{2})$ RM K3 families and posed §5.9 as an open problem (explicit maximal 8D $\rho = 2$ $\mathbb{Q}(\sqrt{5})$ RM K3 family) — **EXPLICITLY SOLVED in our Reports 29–30!**

### Fermat Varieties & High-Coniveau Complete Intersections
33. **T. Shioda** (1979), *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 — Inductive character/join framework for Fermat hypersurfaces.
34. **N. Aoki** (1983) — Inductive structure of Fermat Hodge modules (`ξ₃₅`, etc.).
35. **I. Shimada** (2004), *On the generalized Hodge conjecture for complete intersections*, [arXiv:math/0311180](https://arxiv.org/abs/math/0311180) — Tables 8.1 & 8.2 cover non-ELV high-coniveau Fano complete intersections for $n \le 20$ *(our Report 12 proves all 9 new cases beyond Shimada at $n = 21, 22$)*.
36. **Rinaldi** (Sep 2026, `hal-05756263`) — Left $X_{70}^4$ (`α₇₀`) open *(closed 3 independent ways in our Report 06)*.
37. **Martelotte, Miranda, Movasati, Villaflor Loyola** (Sep 2026, [arXiv:2609.27301](https://arxiv.org/abs/2609.27301)) — Left $d \in \{44, 51, 52\}$ open for $d < 65$ Fermat varieties *(all 3 closed across ALL dimensions $2p \ge 2$ in our Reports 06 & 14, giving 100% all-dimension Fermat closure for all $d \le 64$)*.

---

## 5. Master Index of Proved Project Milestones (Reports 01–45, 2,357/2,357 Kernel Axioms)

*(Never re-discover or forget what this repository has already machine-verified with zero `sorry` and zero custom axioms; see [`reports/README.md`](../reports/README.md) for full details.)*

| Domain | What This Repository Has Already Proved (Lean 4 Verified) | Reports |
| :--- | :--- | :--- |
| **Clay Infrastructure** | Official zero-free-field `ClayMillenniumHodgeConjecture`, elliptic Hodge, de Rham–singular ring iso, Poincaré duality, resolution-free Thom $\mathrm{cl}_p$, Hard Lefschetz, Coniveau-1 / Phantom-Class duality, $\mathbb{P}^N_{\mathbb{C}}$, Fermat K3 non-collapse. | Reports 01–03 |
| **Zero-Sheaf Weil 4/6/8-Folds** | **ALL** discriminants for $K = \mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-3})$ Weil 6-folds; split 6-folds + all-discriminant 4-folds for $\mathbb{Q}(\sqrt{-2}), \mathbb{Q}(\sqrt{-7})$; Twisted Scalar Restriction reaching **18 Weil 6-fold fields & 13 Weil 4-fold fields across $h_K \in \{1,2,3,4\}$**; **first 5 Hodge-generic non-split Weil 8-folds** (`D ∈ {6,5,2,15,3}`, `63/63` $\mathfrak{su}(4,4)_{\mathrm{NS}}$). | Reports 04, 05, 08, 09, 10, 13, 15, 17, 22, 31 |
| **RM K3 Surfaces & Smooth CY4 RM** | **5D $\rho = 6$ $\mathbb{Q}(\sqrt{2})$ RM K3** (beating Varesco & van Geemen–Schütt); **maximal 8D $\rho = 2$ $\mathbb{Q}(\sqrt{5})$ RM K3** (solving van Geemen–Schütt 2025 §5.9 + `HC(S × S)`); **5D 100%-smooth quartic $X_4 \subset \mathbb{P}^3$** ($\rho = 8$, $\mathbb{Q}(\sqrt{2})$); maximal 4D cubic $\mathbb{Q}(\cos 2\pi/7)$ RM K3; **first 100%-smooth (`Aut={1}`) CY4 RM families** ($X_6$ 204D/96D, $X_{2,5}$ maximal 200D, $X_5, X_7, X_{10}, \widetilde{X}_9$). | Reports 07, 29, 30, 31 |
| **Fermat Varieties** | Universal $(n+1)$-Homogeneous BDPP & Twisted `5+5` BDPP: closes Rinaldi $X_{70}^4$, Aoki $\xi_{35}$, all $d \in \{44,51,52\}$ (`arXiv:2609.27301`) $\implies$ **100% all-dimension Fermat closure for all $d \le 64$**, plus `X_{70}^{2p}` + 12 composite degrees $d > 64$ and 17 universal `m > 100` certificates. | Reports 06, 14 |
| **Explicit Non-CM CY4 2-Cycles & CICY4** | 100% very-general closure across all **7/7 CICY4 types** + **all 6/6 smooth product CY4 hypersurfaces**; **4 explicit $\mathbb{Q}$-rational algebraic 2-cycles** with zero-coboundary proofs on open real-quadratic non-CM CY4s (`X_{3,4}` `D=3, 43`; `X_{2,2,2,3}` `D=7`; `X_{2,2,2,2,2}` `D=5`); `THIN-1(+1/2401)` rational Richelot `(2,2)`-isogeny $\widehat{C}_2(t)$; all **9/9 Beyond-Shimada ($n = 21, 22$) GHC theorems**. | Reports 11, 12, 16, 18, 19, 21, 34, 35, 36, 37 |
| **Universal Section-2 Core & Obstruction Theorems** | Universal de Rham $\Phi_1$/Piola/Cramer/Galois-norm core (zero scaffolding); `18` Weil-6 sheaf walls; Markman `n = 4` & non-split `n = 3` structural No-Go walls; `n = 5` $\mathfrak{su}(2)$ / Torelli / Bochner–Clifford / monad / DAG / global Stokes–HKR `s = 0` / finite-ball quiver walls; Deligne de Rham $\alpha_1$ & global $\mathbb{F}_p$ non-Shimura audits. | Reports 20, 23–28, 32–35, 38–45 |

---

## 6. Master Index of CLOSED Core Attack Walls (Phases 57–136 — DO NOT RE-PROPOSE!)

Full technical details live in [`logs/dead_ends.md`](../logs/dead_ends.md). Never waste tokens re-opening any of the following closed walls unless a genuinely new mathematical bypass is proved first:

| Closed Wall ID | Target | Exact Proven Obstruction | Reference |
| :--- | :--- | :--- | :--- |
| **`57-1..12`**, **`65..68`** | Direct Weil 4/6-fold sheaves, monads, liaison, Hilbert–Burch, curve/3-fold $G$-covers beyond `{1,2,3,7,11}`, `B_0` 3-folds, $p$-adic BEK/RZ | Atiyah node-locking, Rank-$\le 3$ Pfaffian & mod-$r^2$ $K_{\mathrm{top}}$ walls, Tits–Brauer division algebras, $I_4$/$2\|D_K\|$ wall, $W_{40}$ $\Delta^*$-blindness, BMT/BMS `[-92,+188]` pincer. | `logs/dead_ends.md` §57–68 |
| **`101–102`**, **`115-W1..W3`** | $X_6$ CY4 bundles, fixed-degree $\mathcal{V}_{\mathrm{dR}}$ / Artin lifting, BEK $\mathcal{K}_2$, Bost/Arakelov | $W_{\mathrm{obs}}$ radical / mod-$2r$ parity; order-$t^3$ degree jump even on algebraic 19D Buskin $\gamma_0$; $\mathcal{K}_2$ differential-form shadow; Shioda mod-$p$ degree blowup $m(p) \sim p$. | Reports 27–28, `dead_ends.md` §115 |
| **`116-W1..W4`**, **`68-B`**, **`118B-W1`** | General 19D $\rho = 1$ norm-$D$ RM $K3 \times K3$ | Even $\chi(\mathcal{E},\mathcal{E}) \equiv 0 \pmod 2$ vs odd $c_{\mathrm{NL}} = 21$ for all $D^b(S_1\times S_2,\alpha)$ (`116-W1`); **odd $b_2(K3^{[n]}) = 23 \implies D \in (\mathbb{Q}^\times)^2$** ruling out all non-square degree-$D^n$ rational maps for all $\rho \in \{1..20\}$ (`116-W2`); $\mathrm{Bl}_k(S_2) \hookrightarrow K3^{[2]}$ (`116-W3`); modular/BKR hyperholomorphic bundles (`68-B`); CM-density Chow degree blowup (`118B-W1`). | `logs/dead_ends.md` §68-B, §116, §118B |
| **`117-W1..W2`**, **`118A-W1`** | Donaldson–Bogoliubov $1/m$ quantization, $A^{2m}$ ($m \ge 3$) hyperholomorphic bundles, $A^8$ derived Yoneda cycles | $1/m$ fails Voisin non-projective $T^8$ filter (`117-W1`); $\Delta(E) = \delta H^2$ ($\delta > 0$) forces $(H^2)^{(4,0)_J} \neq 0$ for all $m \ge 3$ (`117-W2`); degree-2 Yoneda cycles collapse to $\dim W_- \le 2$ (`118A-W1`). | `logs/dead_ends.md` §117–118A |
| **`121-W1..W4`**, **`122-B1..B2`** | **Markman `n = 4` (8-fold `arXiv:2509.23079`)** & **non-split `n = 3` (6-fold)** secant sheaves | Serre collapse $\mathrm{ext}^2 = 12, \chi < 0$ kills `(4,0)` & `(2,2)` (`121-W1`); universal Bando–Siu HYM `(3,1)` No-Go (`121-W2`); Bridgeland phase-parity wall (`121-W3`); quaternion Brauer $w(q) - w(U^{2n}) = [((-1)^n\delta, -d)_\mathbb{Q}] \neq 0$ (`121-W4`); Cartan real-rank $\mathfrak{su}(n,n) \not\subset \mathfrak{so}(2,m)$ ($n \ge 3$) (`122-B1`); $Q$-spinor $\mathrm{Sec}_2$ collapse (`122-B2`). | Reports 32–33 |
| **`122-A1`**, **`124–125`**, **`128–133`** | Markman `n = 5` (generic 15D $A_5$) smooth subvarieties, monads, Clifford/Bochner, DAG extensions, Stokes–HKR | `16/16` $J(C_5)$ Torelli wall (`125-THM-1A`); Prym $V^2$ & $\mathrm{Sym}^3(\widetilde{C}_6)$ (`124-W2`, `132-THM-2/3`); $\mathfrak{su}(2)$ $n \ge 5$ (`124-THM-1`); rank-3 topological No-Go (`129-THM-3`); all-$M$ monads (`128–130`); all $p_5$-monotone DAG extensions (`132-THM-2`); Clifford/simplex zero-HKR & universal all-rank global Stokes–HKR `s = 0` (`128, 131, 132`); RM-twisted non-projective calibrated $T^4$ (`128-THM-6`). | Reports 33–35, 38–43 |
| **`135-W1`**, **Phase 136** | Finite-ball line-bundle quivers (`U = 112`, `Pf = 1`, `Pf ∈ {1,2}`, `+ X_{aa}`, `m = 1..3`, doubled `k·M_a`) | Verified nonlinear $O(t^2)$ theta-Kuranishi failure (`0.28..0.56` vs `3.5e-13` benchmark `2·U=6`); exact $k$-scaling obstruction $N_{\mathrm{eq}}/N_{\mathrm{var}} \propto k^2 \to \infty$ from rank-4 `(2,2,0)` equations; `Pf2_deg(Orb 1,2) = 0`. | Report 45 (erratum) & `dead_ends.md` §135 |
| **`120-W1`**, **`123`**, **`130`**, **`132–133`** | Computational rational counterexample search (Deligne de Rham $\alpha_1$, Tate/Frobenius, 130-digit LLL) | `0 / 8` Deligne violations across 15 hypergeometric CY4s; `0` counterexamples across `42,369` `X_5/G_M` pts & `33,212` `X_4/G` pts; LLL transcendence horizon (`120-W1`). | Reports 33, 38–40, 42–43 |

---

## 7. Remaining Unclosed Cracks (As of Phase 136)

1. **Positive Core (`n = 5`, Generic 15D $A_5$):** Smooth 4-fold divisor $D \in |2\Theta| \subset \widehat{A}_5$ (zero Torelli wall, $r_F = 6 \implies c_4(F_0) = 0$ exact, `132-THM-3`) and non-quiver bidirectional ($d_1, d_2 \ge 4$) vector-bundle/determinantal-surface extensions (`133-THM-1`, `135-THM-4`).
2. **Concrete Open Non-CM Real-Quadratic CY4 Points (Non-Core Concrete 2-Cycles):** `THIN-1(+1/2401)` (`D = 42`, thin monodromy, after Report 37 Richelot $\widehat{C}_2(t)$ reduction), `X_{2,2,4}` (`D = 15`), `X_{6,2}` (`D = 19`), `X_{6,1}` (`D = 193`), and `X_{4,6}` (`D = 123`).
3. **General Clay Core (Arbitrary Smooth Projective Fourfolds / 19D $\rho = 1$ Norm-$D$ $K3 \times K3$ / Rational Obstruction Invariant):** Requires a genuinely new theoretical mechanism outside all closed walls in Section 6.
