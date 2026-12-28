# Report 56 — Existence of an Isolated, Reduced Maximal-Codimension (`c_NL = 426`, `ker = 0`) Algebraic Noether–Lefschetz Locus on Smooth Sextic Fourfolds `X_6^4 ⊂ ℙ^5`

> **Status:** **Independently Audited Computer-Assisted Proof Over `ℚ̄ ⊂ ℂ` (Archived Strictly in `reports/` by User Decision — Zero Lean 4 Formalization, Zero Changes to `HodgeConjecture/` or `Tests/SolutionHarness.lean`).**
> - **Main Theorem:** There exists an unconditionally smooth sextic fourfold $X_6^4 \subset \mathbb{P}^5$ defined over $\overline{\mathbb{Q}} \subset \mathbb{C}$ carrying an integral algebraic Hodge class $\gamma \in H^{2,2}(X_{\mathbb{C}}, \mathbb{Z})$ whose Noether–Lefschetz locus $\mathrm{NL}(\gamma) \subset \mathcal{M}_6$ is an **isolated, reduced point of maximal codimension $c_{\mathrm{NL}} = 426 = h^{3,1}(X_6^4)$** ($\ker(\cdot \gamma_{\mathrm{prim}} : R^6 \to R^{18}) = 0$, $\mathrm{Ob}_2 = 0$).
> - **Independent Primary Witnesses:** Two independent primes $p = 53$ (`426_p53_1`) and $p = 59$ (`426_p59_3`) — plus a third smooth witness `426_p59_1` whose accidental mod-$59$ coincidences resolve mod $59^2$ — certified end-to-end across all smoothness, Jacobian-ring, 4D node-transversality, and multivariate Hensel lifting gates ($p > 24$).
> - **Scope Honesty:** This is a definitive closure of the maximal-codimension algebraic Noether–Lefschetz existence problem on smooth sextic fourfolds $X_6^4 \subset \mathbb{P}^5$ (and closes the question of whether algebraic cycles could be obstructed from reaching $c_{\mathrm{NL}} = 426$ on smooth $X_6^4$). It is **not** a proof or refutation of the Clay Millennium Hodge Conjecture, because $\gamma$ is built from explicit algebraic surfaces on $X_6^4$.
> - **Reproducibility Suite (Repo-Internal):** [`scripts/verification/sextic_426/`](../scripts/verification/sextic_426/README.md) — self-contained witnesses ([`sextic_426_p53_1.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p53_1.txt), [`sextic_426_p59_3.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p59_3.txt), [`sextic_426_p59_1.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p59_1.txt)) and clean portable verifier sources ([`verify_hensel_and_gate45.py`](../scripts/verification/sextic_426/src/verify_hensel_and_gate45.py), [`cert_nl_wf_omp.cpp`](../scripts/verification/sextic_426/src/cert_nl_wf_omp.cpp), [`r24_wiedemann_cuda.cu`](../scripts/verification/sextic_426/src/r24_wiedemann_cuda.cu)).

---

## 1. Executive Summary & Progression to `c_NL = 426`

The moduli space $\mathcal{M}_6$ of smooth sextic fourfolds $X_6^4 \subset \mathbb{P}^5$ has dimension $h^{3,1}(X_6^4) = 426$, so $c_{\mathrm{NL}} \le 426$ is the absolute theoretical ceiling for the codimension of any Noether–Lefschetz component $\mathrm{NL}(\gamma) \subset \mathcal{M}_6$. Reaching equality $c_{\mathrm{NL}} = 426$ with $\ker(\cdot \gamma_{\mathrm{prim}} : R^6 \to R^{18}) = 0$ on a **smooth** sextic fourfold means that $X_6^4$ is a **reduced, isolated 0-dimensional point** of $\mathrm{NL}(\gamma)$ with zero remaining Hodge-preserving first-order deformations (and hence vacuously vanishing second-order obstruction $\mathrm{Ob}_2 = 0$).

Previous smooth algebraic cycle constructions on $X_6^4$ hit progressively tighter walls well below $426$:
- Smooth complete intersections & Pfaffian/Ulrich bundles: $c_{\mathrm{NL}} \le 209$ (Half-Moduli BKU Barrier, Report 55).
- Smooth Jozefiak symmetric determinantal surfaces ($\mathrm{Sym}\,5\times 5$, $6\times 6$, $7\times 7$): $c_{\mathrm{NL}} = 216, 281, 315$ (with $\mathrm{Sym}\,7\times 7$ breaking the single-surface ball at $[S]^2_{\mathrm{prim}} = 1204/3 = 401.33 > 343.5$).
- Smooth non-ACM Veronese blowups ($v_4(\mathbb{P}^2), \mathrm{Bl}_1, \mathrm{Bl}_2$): $c_{\mathrm{NL}} = 244, 317, 345$.
- Disjoint multi-component configurations with $\mathbb{Z}_N$ / $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry: $377$ (`Disj_P2_Abelian112`) $\to$ $390$ (`PtTrans_Ab112_Q2_N21_Z3`) $\to$ $409$ (`EXACT12`, $\mathbb{Z}_2$) $\to$ $417$ (`Z2xZ2_417`, $\mathbb{Z}_2^2$, 12-nodal abelian surface $f(A)$ plus $4\mathbb{P}^2$ plus $Q_\infty$).
- Breaking the remaining 9 moduli of `Z2xZ2_417` purely inside weight $(0,1)$ of $\mathbb{Z}_2 \times \mathbb{Z}_2$ (after disproving an earlier claimed 3D $\sigma_1$-breaking barrier):
  $$417 \xrightarrow{+Q^{(T_1)}} 420 \xrightarrow{+Q^{(T_2)}} 422 \text{ (4D family } \mathrm{BT2}) \xrightarrow{+\mathrm{Orb}(P_0)} 426 \text{ (isolated 0D locus } V_{426},\ \ker = 0).$$

**Main Theorem (Isolated Maximal-Codimension Algebraic Noether–Lefschetz Point on Smooth $X_6^4$).**
*There exists a smooth sextic fourfold $X_6^4 \subset \mathbb{P}^5$ defined over $\overline{\mathbb{Q}} \subset \mathbb{C}$ with $\mathrm{Aut}(X_6^4) \supset \mathbb{Z}_2 \times \mathbb{Z}_2$ (and no extra $\mathbb{Z}_3$ or $\tau$ symmetry), containing a 9-component configuration of algebraic surfaces*
$$S = A \;\cup\; \mathbb{P}^2_A \;\cup\; \mathbb{P}^2_B \;\cup\; \mathbb{P}^2_C \;\cup\; \mathbb{P}^2_D \;\cup\; Q_\infty \;\cup\; Q^{(T_1)} \;\cup\; Q^{(T_2)} \;\cup\; \mathrm{Orb}(P_0),$$
*and an integral algebraic Hodge class $\gamma = \sum_{i=0}^8 n_i [S_i] \in H^{2,2}(X_{\mathbb{C}}, \mathbb{Z})$ such that:*
1. *$X_6^4$ is unconditionally smooth over $\mathbb{C}$ (certified by $R^{24}[w] = 0$ for all non-socle weights $w \in (\mathbb{Z}_2 \times \mathbb{Z}_2) \setminus \{(0,0)\}$ and zero fixed-locus singularities over $\overline{\mathbb{F}}_p$ at both $p = 53$ and $p = 59$);*
2. *the primitive cohomology classes $[S_0]_{\mathrm{prim}}, \dots, [S_8]_{\mathrm{prim}} \in H^{2,2}_{\mathrm{prim}}(X_{\mathbb{C}}, \mathbb{Q})$ are nonzero and linearly independent ($\mathrm{rk}_A = 9$, $\dim K_i = 1$ for every $i = 0, \dots, 8$);*
3. *the infinitesimal Noether–Lefschetz multiplication map $\cdot\,\gamma_{\mathrm{prim}} : R^6(X_{\mathbb{C}}) \to R^{18}(X_{\mathbb{C}})$ is an isomorphism ($\mathrm{rank} = 426$, $\ker = 0$), so $X_{\mathbb{C}}$ is an isolated, reduced point of $\mathrm{NL}(\gamma) \subset \mathcal{M}_6$ of codimension $426$ with $\mathrm{Ob}_2 = 0$.*

---

## 2. The $\mathbb{Z}_2 \times \mathbb{Z}_2$-Equivariant 9-Component Geometry & Exact Dimension Chain

### 2.1 Group Action and Coordinate Weights
Let $G = \mathbb{Z}_2 \times \mathbb{Z}_2 = \langle \sigma_1, \sigma_2 \rangle$ act diagonally on $\mathbb{P}^5_{[x_0:\dots:x_5]}$ with coordinate character weights
$$w(x_0) = w(x_1) = (0,0), \qquad w(x_2) = w(x_3) = (0,1), \qquad w(x_4) = (1,0), \qquad w(x_5) = (1,1).$$
We take $F_6 \in S^6[(0,1)]$, which has dimension $\dim S^6[(0,1)] = 118$ (out of $\binom{11}{5} = 462$ degree-6 monomials). Notice that the socle degree of the Jacobian ring $R^\bullet(F_6)$ is $24 = 6(6 - 2)$ with socle character weight
$$W_{\mathrm{soc}} = 6\,W_F - 2\sum_{i=0}^5 w(x_i) = 6(0,1) - 2(0,0) = (0,0),$$
and the Hodge-class weight in $R^{12}$ is $W_A = 3\,W_F - \sum_{i=0}^5 w(x_i) = (0,0)$.

### 2.2 The 9 Algebraic Surface Components
Let $E_1 : u_2^2 = (u_1 - r_1 u_0)(u_1 - r_2 u_0)(u_1 - r_3 u_0)$ (with $r_1 + r_2 + r_3 = 0$) and $E_2 : \{z_2^2 = c_0 z_0^2 + c_1 z_1^2,\; z_3^2 = d_0 z_0^2 + d_1 z_1^2\} \subset \mathbb{P}^3$ be smooth elliptic curves with generic distinct $j$-invariants ($j(E_1), j(E_2) \notin \{0, 1728\}$, $j(E_1) \neq j(E_2)$). Define the $\mathbb{Z}_2 \times \mathbb{Z}_2$-equivariant morphism $f : E_1 \times E_2 \to \mathbb{P}^5$ sending $(u, z)$ to
$$x_0 = \alpha u_0 z_0 + u_2 z_2, \quad x_1 = (u_1 - u_a u_0) z_0, \quad x_2 = \beta u_0 z_1 + u_2 z_3, \quad x_3 = (u_1 - u_b u_0) z_1,$$
$$x_4 = (k_4 u_0 + m_4 u_1) z_2 + u_2 z_0, \quad x_5 = (k_5 u_0 + m_5 u_1) z_3 + u_2 z_1.$$
For generic parameters, $A = f(E_1 \times E_2)$ is a degree-24 abelian surface image with **12 transverse ordinary double points** in $\mathbb{P}^5$ (giving exact postulation defect $\mathrm{DEFICIT}(d) = 12$ at $d = 6, 7, 8$, distributed across weights $(1,0)$ and $(1,1)$ as $\mathrm{rk}(d=6) = [108, 108, 102, 102]$, total $420/432$).

The remaining 8 components are:
1. **Four Coordinate Planes ($4\mathbb{P}^2$):** $\mathbb{P}^2_A = \{x_2 = x_3 = x_4 = 0\}$, $\mathbb{P}^2_B = \{x_2 = x_3 = x_5 = 0\}$, $\mathbb{P}^2_C = \{x_0 = x_1 = x_4 = 0\}$, $\mathbb{P}^2_D = \{x_0 = x_1 = x_5 = 0\}$. By $(0,1)$-weight parity, every $F_6 \in S^6[(0,1)]$ vanishes identically on all four planes at zero linear cost.
2. **Smooth Quadric $Q_\infty \subset \{x_1 = x_3 = 0\}$:** Cut out by $x_0^2 + \lambda_0 x_2^2 - A_\ell x_4^2 - B_\ell x_5^2 = 0$, where $A_\ell = c_0 + \lambda_0 d_0$, $B_\ell = c_1 + \lambda_0 d_1$, tuned so $Q_\infty$ meets $A$ along the curve $E_\infty$ plus 4 extra $\mathbb{Z}_2 \times \mathbb{Z}_2$ orbits (forcing linear alignment of $L_4(u_1) = k_4 + m_4 u_1$ and $L_5(u_1) = k_5 + m_5 u_1$ at $u_a, u_b$).
3. **Smooth Torsion Quadric $Q^{(T_1)}$:** Supported in the $\mathbb{P}^3$ slice associated to the 2-torsion point $T_1 = (1 : r_1 : 0) \in E_1[2]$, tuned via a conjugate pair over $\mathbb{Q}(\sqrt{\Delta})$ (`gal = 1`) so that $Q^{(T_1)}$ picks up $E_{T_1}$, `Pair-1`, and 2 extra Galois-conjugate orbits of $A$.
4. **Smooth Torsion Quadric $Q^{(T_2)}$:** Supported in the $\mathbb{P}^3$ slice associated to $T_2 = (1 : r_2 : 0) \in E_1[2]$, containing $E_{T_2}$ and `Pair-1`.
5. **Plane Orbit $\mathrm{Orb}(P_0)$:** The $\mathbb{Z}_2 \times \mathbb{Z}_2$-orbit of 4 distinct projective planes generated by
   $$P_0 = \big\{\,[u_2 : 0 : \beta u_0 + u_2 : u_1 - u_b u_0 : k_4 u_0 + m_4 u_1 : k_5 u_0 + m_5 u_1 + u_2]\;\big|\;[u_0 : u_1 : u_2] \in \mathbb{P}^2\,\big\}.$$
   All $\binom{4}{2} = 6$ pairwise intersections of the 4 planes in $\mathrm{Orb}(P_0)$ are **6 distinct projective points** (zero triple intersections), so $\mathrm{Orb}(P_0)$ imposes $4 \cdot 28 - 6 = 106$ conditions on $S^6$ ($\dim I(\mathrm{Orb}(P_0))_6 = 462 - 106 = 356$).

### 2.3 Exact Dimension Reduction Chain ($118 \to 10 \to 8 \to 5 \to 1 \to 0$) and the `L_∞ ⊂ Q_∞ ∩ P_0` Theorem

Inside the 118-dimensional space $S^6[(0,1)]$, imposing the 9 components produces the exact filtration:

| Step | Imposed Components | Linear Equations in $S^6[(0,1)]$ | Remaining $\dim V$ | Ambient Moduli Space |
| :---: | :--- | :---: | :---: | :--- |
| 0 | $4\mathbb{P}^2$ (automatic by weight $(0,1)$) | $0$ | $118$ | — |
| 1 | $+ A = f(E_1 \times E_2)$ | $108$ | $10$ | 9D family (`Z2xZ2_417`, $c_{\mathrm{NL}} = 417$) |
| 2 | $+ Q_\infty$ ($\dim W_{Q_\infty} = 12 - 6 - 4 = 2$) | $2$ | $8$ | 8D family |
| 3 | $+ Q^{(T_1)}$ ($\dim W_{Q^{(T_1)}} = 12 - 6 - 1 - 2 = 3$) | $3$ | $5$ | 5D family (`BT1`) |
| 4 | $+ \mathrm{Orb}(P_0)$ (**exact theorem below:** $\dim W_{P_0} = 4$) | $4$ | **$1$ (unique $F_6$!)** | 5D parameter space $x = (r_2, d_0, \lambda_0, t_a, u_t)$ |
| 5 | $+ Q^{(T_2)}$ ($\dim W_{Q^{(T_2)}} = 12 - 6 - 1 = 5$) | $5$ nonlinear eqs in $x$ | **$0$ (isolated point!)** | **0D locus $V_{426}$ ($c_{\mathrm{NL}} = 426, \ker = 0$)** |

**Theorem (Automatic Line Containment $L_\infty \subset Q_\infty \cap P_0$ on All of `BT1`).**
*For every parameter point in the 5-dimensional family `BT1` (with normalization $c_1 = d_1 = 1$, hence $B_\ell = 1 + \lambda_0$), the line $L_\infty = \{u_1 = u_b u_0\} \subset P_0$ is contained identically in $Q_\infty$. Consequently, every $F \in I(A \cup 4\mathbb{P}^2 \cup Q_\infty)[(0,1)]$ restricts on $P_0$ to $E_1 \cdot (u_1 - u_b u_0) \cdot Q_2$ with $Q_2(q_B) = Q_2(q_D) = 0$ ($q_B = P_0 \cap \mathbb{P}^2_B$, $q_D = P_0 \cap \mathbb{P}^2_D$), lying in the 4-dimensional space $W_{P_0} = H^0(P_0, \mathcal{O}(2) \otimes I_{\{q_B, q_D\}})$ ($\dim = 6 - 2 = 4$) identically on all of `BT1`.*

*Proof (3 lines).* Restricting the parametrization of $P_0$ to $u_1 = u_b u_0$ sets $x_1 = x_3 = 0$, $x_0 = u_2$, $x_2 = \beta u_0 + u_2$, $x_4 = L_4(u_b) u_0$, and $x_5 = L_5(u_b) u_0 + u_2$. Substituting into $Q_\infty = x_0^2 + \lambda_0 x_2^2 - A_\ell x_4^2 - B_\ell x_5^2$ and using the `BT1` alignment relations $L_5(u_b) = \lambda_0 \beta / B_\ell$ and $L_4(u_b)^2 = (B_\ell / (\lambda_0 A_\ell)) L_5(u_b)^2$:
- coefficient of $u_2^2$: $1 + \lambda_0 - B_\ell = 0$;
- coefficient of $u_0 u_2$: $2\lambda_0 \beta - 2 B_\ell (\lambda_0 \beta / B_\ell) = 0$;
- coefficient of $u_0^2$: $\lambda_0 \beta^2 - \left(\frac{B_\ell}{\lambda_0} + B_\ell\right)\frac{\lambda_0^2 \beta^2}{B_\ell^2} = \lambda_0 \beta^2 - \lambda_0 \beta^2 = 0$.
Thus $Q_\infty|_{L_\infty} \equiv 0$, so $F|_{P_0}$ automatically factors out both the cubic $E_1$ (from $A \cap P_0$) and the line $L_\infty$ (from $Q_\infty \cap P_0$), leaving a conic $Q_2$ vanishing at $q_B, q_D$. $\square$

---

## 3. Complete Characteristic-0 Existence Proof via Independent-Prime Certification & Multivariate Hensel Lifting

To prove unconditionally that a smooth, isolated $c_{\mathrm{NL}} = 426$ sextic fourfold exists over $\overline{\mathbb{Q}} \subset \mathbb{C}$ — without relying on finite-field heuristics — six independent gates must hold simultaneously:

1. **Deterministic Smoothness Over $\overline{\mathbb{F}}_p$ ([`r24_wiedemann_cuda.cu`](../scripts/verification/sextic_426/src/r24_wiedemann_cuda.cu)):**
   - **Fixed-locus gate (`allSub_fixS = 0[0,0,0]`):** Checks exact vanishing of the singular locus on every nontrivial stabilizer subspace of $\mathbb{Z}_2 \times \mathbb{Z}_2$ over $\overline{\mathbb{F}}_p$ (exact univariate GCD on $\mathbb{P}^1$, degree-13 Macaulay Nullstellensatz on the four $\mathbb{P}^2$s, degree-17 Nullstellensatz on $\mathbb{P}^3$).
   - **Free-orbit gate (`R^{24}[w] = 0` for $w \in \{(0,1), (1,0), (1,1)\}$):** Any singular point with trivial stabilizer generates a free 4-point $G$-orbit giving a surjective $G$-equivariant evaluation map $S^{24} \to \overline{\mathbb{F}}_p[G]$, forcing $\dim R^{24}[w] \ge 1$ in all 4 weights. On GPU, the Berlekamp–Massey recurrence on the Krylov sequence $s_k = u^T A^k v$ ($k = 0, \dots, 2n + 15$) with degree $L = n$ and nonzero constant term $c_L \neq 0$ **deterministically proves** $\det(A) \neq 0$ (zero false positives even for small primes $p = 53, 59$), certifying $R^{24}[w] = 0$ identically ($n = 29{,}848$ for $w = (0,1)$, $n = 29{,}484$ for $w = (1,0), (1,1)$).
2. **Exact Noether–Lefschetz Isolation Over $\mathbb{F}_p$ ([`cert_nl_wf_omp.cpp`](../scripts/verification/sextic_426/src/cert_nl_wf_omp.cpp)):**
   Computes exact Jacobian ring dimensions ($R^6 = 426, R^{12} = 1751, R^{18} = 426$), verifies every ideal basis generator in the witness file is $\mathbb{Z}_2 \times \mathbb{Z}_2$-homogeneous, extracts all 9 1-dimensional kernels $K_i = \ker(R^{12}[(0,0)] \to \mathrm{Hom}(I(S_i)_6, R^{18}))$ ($\dim K_i = 1, \mathrm{rk}_A = 9$), and proves $\mathrm{rank}(\cdot \gamma : R^6 \to R^{18}) = 426$ (`ker_wt = [0, 0, 0, 0]`, `Ob_2 = 0`).
3. **Corrected First-Principles 4D Node-Transversality & Gate 4/5 Audit ([`verify_hensel_and_gate45.py`](../scripts/verification/sextic_426/src/verify_hensel_and_gate45.py)):**
   During independent adversarial review, a genuine bug was uncovered in earlier prototype Gate 4 scripts, which computed the even tangent row $r_{e1}$ by differentiating $p_{\mathrm{even}}[0] = \alpha - E_1(u_1)/L_4(u_1)$ as if $z_2 = -u_2/L_4(u_1)$ varied with $u_1$, introducing a spurious $m_4 E_1$ term and dropping a factor of $1/2$.
   Along $v_1 = \partial/\partial u_1$ on $E_1 \times \{z\}$, $z$ is held fixed, so $\partial x_0 / \partial u_1 = (\partial u_2/\partial u_1) z_2 = -E_1' / (2 L_4)$. Scaling column $0$ by $L_4$ and column $2$ by $L_5$, the **exact first-principles even tangent rows** $[p, 2 v_1, z_1 v_2]$ are
   $$t_p = [\alpha L_4 - E_1,\; u_1 - u_a,\; \beta L_5 - E_1,\; u_1 - u_b], \qquad t_{v_1} = [-E_1',\; 2,\; -E_1',\; 2],$$
   $$t_{v_2} = [-(E_1 - c_0 L_4^2),\; 0,\; (\beta - d_1 L_5) L_5,\; u_1 - u_b].$$
   Using this exact matrix together with exact $D_{\mathrm{odd}}$ and $H_{45}(u_1)$, all primary champions pass $\deg H_{45} = 6$, squarefree `sqf = True`, $\gcd(H_{45}, E_1, L_4, L_5, u_1 - u_a, u_1 - u_b) = (0,0,0,0,0)$, and `TRUE g_odd = 0`, `TRUE g_ev = 0`.
4. **Multivariate Hensel Lifting, Zero-Sampling Symbolic Verification mod $p^4$, and $\mathbb{Q}$-Algebraicity:**
   On the 5-dimensional parameter space $x = (r_2, d_0, \lambda_0, t_a, u_t) \in \mathrm{BT1}$, the 117 smooth point evaluations (`108 A + 2 Q_∞ + 3 Q^(T_1) + 4 Orb(P_0)`) span the full restriction spaces `(108, 2, 3, 4)` over $\mathbb{Z}_p$ by Section 2.3 (independently confirmed in all 5 coordinate perturbations $x_0 + p e_j \pmod{p^2}$ with zero failures). Thus $F_6(x) \in S^6[(0,1)]$ is uniquely determined up to scale over $\mathbb{Z}_p$ near $x_0$ and vanishes identically on $A \cup 4\mathbb{P}^2 \cup Q_\infty \cup Q^{(T_1)} \cup \mathrm{Orb}(P_0)$.
   Imposing 5 evaluation equations $G_1(x) = \dots = G_5(x) = 0$ on $Q^{(T_2)}$ yields a $5 \times 5$ Jacobian $J$ with $\det(J) \not\equiv 0 \pmod p$ (`det(J) = 5` at $p = 53$; `det(J) = 30` at $p = 59$). Because $\Phi(x_0) := F_6(x_0)|_{Q^{(T_2)}} = 0$ and $\dim W_{Q^{(T_2)}} = 5$, any linear dependence among the 5 functionals $\lambda_i \in W_{Q^{(T_2)}}^*$ at $x_0$ would imply $\sum c_i dG_i(x_0) = (\sum c_i \lambda_i) d\Phi(x_0) = 0$, contradicting $\det(J) \neq 0$. Therefore:
   - the 5 point functionals form a basis of $W_{Q^{(T_2)}}^*$ over $\mathbb{Z}_p$;
   - by multivariate Hensel's Lemma, there is a unique lifted zero $\hat{x} \in \mathbb{Z}_p^5$ where $F_6(\hat{x})|_{Q^{(T_2)}} \equiv 0$ identically;
   - exact zero-sampling symbolic polynomial reduction in the coordinate rings of all 9 components confirms $F_4 \equiv 0 \pmod{p^4}$ identically on $A, 4\mathbb{P}^2, Q_\infty, Q^{(T_1)}, Q^{(T_2)}, \mathrm{Orb}(P_0)$ for both $p = 53$ and $p = 59$;
   - separating the $1$ and $\sqrt{2}$ components in $\mathbb{Z}_p[\sqrt{2}]$ for the `gal = 1` equations is algebraically equivalent to the Galois-conjugate system $(W_a, v_a), (W_b, v_b)$ over $\overline{\mathbb{Q}}$ (independent of the choice of non-square $G = 2$), so the isolated simple zero $\hat{x}$ lies in $\mathbb{Z}_p \cap \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$.
5. **Flat Ideal Lifting & Non-Vanishing Primitive Classes:**
   Since $\mathrm{rank}_{\mathbb{F}_p} I(A)_6 = 42 = 462 - (432 - 12)$, $\mathrm{rank}_{\mathbb{F}_p} I(\mathrm{Orb}(P_0))_6 = 356 = 462 - (4\cdot 28 - 6)$ (using the 6 verified distinct pairwise intersections), and similarly for $4\mathbb{P}^2$ (`434`) and $3Q$ (`413`), all 9 degree-6 ideals lift flatly over $\mathbb{Z}_p$. Self-intersections on smooth $X_6^4$ ($[\mathbb{P}^2]^2 = 21 \neq 1/6$, $[Q]^2 = 34 \neq 2/3$, $[\mathrm{Orb}(P_0)]^2 = 96 \neq 8/3$, $[A]^2 = 384 \neq 96$) prove $[S_i]_{\mathrm{prim}} \neq 0 \in K_i(\mathbb{Q}_p)$, and lower semicontinuity with $\dim K_i(\mathbb{F}_p) = 1$ pins $K_i(\mathbb{Q}_p) = \mathbb{Q}_p \cdot [S_i]_{\mathrm{prim}}$ for every $i = 0, \dots, 8$.
6. **Integral Algebraic Hodge Class Over $\mathbb{C}$:**
   Lifting the certified mod-$p$ combination $c_{\mathrm{comb}} = 426$ via $\mathbb{Z}_p$-unit rescalings exhibits a $\mathbb{C}$-linear combination $\hat{\gamma} \in \mathrm{span}_{\mathbb{C}}([S_0]_{\mathrm{prim}}, \dots, [S_8]_{\mathrm{prim}})$ with $\det(\cdot\,\hat{\gamma} : R^6_{\mathbb{C}} \to R^{18}_{\mathbb{C}}) \neq 0$. Because $\det(\cdot \sum_{i=0}^8 t_i [S_i]_{\mathrm{prim}})$ is therefore a non-identically-zero polynomial on $\mathbb{C}^9$, Zariski-almost every **integer** vector $(n_0, \dots, n_8) \in \mathbb{Z}^9$ defines an integral algebraic Hodge class $\gamma = \sum_{i=0}^8 n_i [S_i] \in H^{2,2}(X_{\mathbb{C}}, \mathbb{Z})$ with $\ker(\cdot\,\gamma_{\mathrm{prim}}) = 0$, proving $X_{\mathbb{C}}$ is an isolated reduced point of $\mathrm{NL}(\gamma)$ of codimension $426$. $\square$

---

## 4. Audited Master Verification Table & Exact Witness Parameters

All primary `c_NL = 426` witnesses (`426_p53_1`, `426_p59_3`, and bonus `426_p59_1`) were independently re-executed end-to-end across CUDA $R^{24}$, `cert_wf_omp`, exact corrected 4D node-transversality, and zero-sampling symbolic `mod p^4` Hensel verification:

| Witness | Prime $p$ | Witness Artifact | `allSub_fixS` | CUDA $R^{24}$ (`w=1,2,3`) | `c_comb` / `c_inter` / `ker_wt` | `Ob_2` | Corrected Gate 4/5 & 4D Transversality | Hensel $\det(J)$ & Symbolic $\bmod p^4$ |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `422_p10009_clean` | `10009` | 4D ambient `BT2` | `0[0,0,0]` | `0` | `[422,422,422]` / `422` / `[0,4,0,0]` | `cons=1` | **PASS** (`DEFICIT=12` $d=6,7,8$, TRUE `g_odd=g_ev=0`) | 4D ambient `BT2` |
| `422_p10039` | `10039` | 4D ambient `BT2` | `0[0,0,0]` | `0` | `[422,422,422]` / `422` / `[0,4,0,0]` | `cons=1` | **PASS** (`DEFICIT=12` $d=6,7,8$, TRUE `g_odd=g_ev=0`) | 4D ambient `BT2` |
| `425_p37_6` | `37` | 1D intermediate | `0[0,0,0]` | `0` | `[425,425,423]` / `425` / `[0,1,0,0]` | `cons=1, rkM=1` | **PASS** (`DEFICIT=12` $d=6,7$, TRUE `g_odd=g_ev=0`) | 1D intermediate |
| **`426_p53_1`** | **`53`** | [`sextic_426_p53_1.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p53_1.txt) | **`0[0,0,0]`** | **`0` (`c_L=32,5,39`)** | **`[426,426,426]` / `426` / `[0,0,0,0]`** | **`cons=1, ker=0`** | **PASS** (`DEFICIT=12` $d=6,7,8$, TRUE `g_odd=g_ev=0`, 6 distinct `Orb(P_0)` pts, `tau_ratios=47`) | **`det(J)=5 != 0`, exact symbolic `F_4=0 mod 53^4` on all 9 comps** |
| **`426_p59_3`** | **`59`** | [`sextic_426_p59_3.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p59_3.txt) | **`0[0,0,0]`** | **`0` (`c_L=47,37,56`)** | **`[423,426,426]` / `426` / `[0,0,0,0]`** | **`cons=1, ker=0`** | **PASS** (`DEFICIT=12` $d=6,7,8$, TRUE `g_odd=g_ev=0`, 6 distinct `Orb(P_0)` pts, `tau_ratios=51`) | **`det(J)=30 != 0`, exact symbolic `F_4=0 mod 59^4` on all 9 comps** |
| `426_p59_1` *(bonus)* | `59` | [`sextic_426_p59_1.txt`](../scripts/verification/sextic_426/witnesses/sextic_426_p59_1.txt) | `0[0,0,0]` | `0` (`c_L=1,15,52`) | `[426,426,426]` / `426` / `[0,0,0,0]` | `cons=1, ker=0` | Mod-59 $A_3$ tacnode (`sqf=False`, $j_1 \equiv j_2 \equiv 7$); resolves $\bmod 59^2$ (`disc=1770 != 0`, $j_1 \neq j_2$) | `det(J)=15 != 0`, lifts $\bmod 59^4$ |

### Exact Reproducible Parameter Coordinates of the Two Primary Champions

1. **Champion 1 — `426_p53_1` ($p = 53$, $G_{\mathrm{nonsq}} = 2$, $r_1 = 1$, $c_0 = 2$, $c_1 = 1$, $d_1 = 1$, `gal = 1`):**
   - Mod-$53$ point: $x_0 = (r_2, d_0, \lambda_0, t_a, u_t) = (6, 51, 21, 3, 8)$, yielding $u_a = 41, u_b = 38, \lambda_1 = 30, \lambda_2 = 22$, `nzF = 117`, individual codimensions $c = [358, 19, 19, 19, 19, 32, 32, 32, 76]$.
   - Exact Hensel lift mod $53^4 = 7{,}890{,}481$:
     $$\hat{x} \equiv [1{,}676{,}025,\; 1{,}668{,}968,\; 923{,}970,\; 3{,}583{,}015,\; 2{,}241{,}325] \pmod{53^4},$$
     with lifted char-0 $j$-invariants $j(E_1) \equiv 6{,}786{,}112$, $j(E_2) \equiv 2{,}271{,}400 \pmod{53^4}$ (both $\notin \{0, 1728\}$, $j(E_1) \neq j(E_2)$; note $j(E_2) \equiv 1728 \pmod{53^2}$ splits cleanly at $53^3$: $j(E_2) - 1728 \equiv 2{,}269{,}672 \not\equiv 0 \pmod{53^3}$).
2. **Champion 2 — `426_p59_3` ($p = 59$, $G_{\mathrm{nonsq}} = 2$, $r_1 = 1$, $c_0 = 1$, $c_1 = 1$, $d_1 = 1$, `gal = 1`):**
   - Mod-$59$ point: $x_0 = (r_2, d_0, \lambda_0, t_a, u_t) = (17, 42, 12, 27, 19)$, yielding $u_a = 5, u_b = 24, \lambda_1 = 3, \lambda_2 = 46$, `nzF = 115`, individual codimensions $c = [358, 19, 19, 19, 19, 32, 32, 32, 76]$.
   - Exact Hensel lift mod $59^4 = 12{,}117{,}361$:
     $$\hat{x} \equiv [5{,}421{,}999,\; 8{,}953{,}882,\; 1{,}034{,}282,\; 11{,}155{,}098,\; 41{,}201] \pmod{59^4},$$
     with lifted char-0 $j$-invariants $j(E_1) \equiv 1{,}052{,}403$, $j(E_2) \equiv 8{,}403{,}385 \pmod{59^4}$ (both $\notin \{0, 1728\}$, $j(E_1) \neq j(E_2)$).

---

## 5. Skeptical-Audit Catches, Rejected Candidates & Permanent Closure Status

1. **Bug Caught and Resolved in 4D Transversality (`r_e1`):** As documented in Section 3.3, earlier prototype Gate 4 scripts differentiated $z_2 = -u_2/L_4(u_1)$ w.r.t. $u_1$ along $v_1 = \partial/\partial u_1$. The corrected first-principles rows $t_p, t_{v_1}, t_{v_2}$ are built directly into [`verify_hensel_and_gate45.py`](../scripts/verification/sextic_426/src/verify_hensel_and_gate45.py), confirming zero false passes across all primary champions.
2. **Smoothness Gate Rejections Properly Caught:** Across 13 candidate isolated `c_NL = 426` configurations scanned up to $p = 61$, 7 failed the fixed-locus gate (`p31_1: 2`, `p41_1: 2`, `p43_1: 2`, `p43_3: 2`, `p47_1: 6`, `p53_2: 6`, `p59_6: 2`) and the remaining singular off-fixed-locus candidates (including all 6 `Pi56` 10-component candidates such as `426_p59_4` with `DEFECT >= 1` in $R^{24}$) were cleanly rejected by CUDA `R^{24}` — demonstrating that the smoothness filter actively discriminates smooth from singular points.
3. **Permanent Closure:** With isolated maximal-codimension $c_{\mathrm{NL}} = 426$ ($\ker = 0$) unconditionally proved over $\overline{\mathbb{Q}} \subset \mathbb{C}$ via two independent primes ($p = 53, 59$), no further surface-codimension chasing on $X_6^4$ is warranted. All active research focus remains strictly on the general Clay Millennium Core.
