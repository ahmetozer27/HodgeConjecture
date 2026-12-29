# Exact Algebraic-Geometric Barriers ($DT_4$ Mod-2 / Orlov $\mathrm{HMF}^{\mathrm{gr}}$) & $G_{162}$ 0D Calibration Verification Suite

This directory provides the self-contained, cross-platform executable verification suite accompanying [Report 59](../../../reports/59_EXACT_ALGEBRAIC_GEOMETRIC_BARRIERS_DT4_MOD2_VANISHING_AND_G162_0D_CALIBRATION_REPORT.md), covering the audited exact algebraic-geometric positive barriers on smooth fourfolds $X_d^4 \subset \mathbb{P}^5$ ($d \ge 6$), the true K3 transcendental lattice Borcherds calibration of `HIT#105`, the bad-prime $p = 3$ weight-6 Siegel–Weil scaling on the full 12D $\mathrm{SO}(4, 8)$ lattice $L_{\mathrm{van}}^*$, and the Bottleneck 1C Catch-22 audit.

## Directory Layout

```text
scripts/verification/dt4_hmf_and_g162_0d/
├── README.md
├── data/
│   ├── A_minus_exact.txt                     # Exact 6x6 Gauss-Manin connection A_-(t2) on V_-^{(6)}
│   └── Ldual_12_basis.txt                    # Exact 12x12 integer basis (36 * B_dual) of L_van^*
└── src/
    ├── verify_dt4_and_orlov_hmf.py           # Unconditional mod-2 DT_4 parity + live F_101 c_NL=51 witness,
    │                                         #   PT pair crossings, Wall K1, Orlov PV Z/6Z-HRR on 12 Pfaffians
    │                                         #   & simple counterexamples, Gorenstein compression & NL overdet
    └── verify_g162_k3_and_siegel_weil.py     # Exact y=t2^3 gauge & algebraic Type-II proof, L_K3 det=12 &
                                              #   Borcherds degrees (240/64/80), p=3 weight-6 Siegel-Weil ratios
                                              #   (14641/61, 33825/244, 4202/61), w_36 algebraicity & G_162 irreps
```

## Quick Verification Commands

Run both scripts from `scripts/verification/dt4_hmf_and_g162_0d/` (requires Python 3.10+, `sympy`, `numpy`, `mpmath`):

```bash
python src/verify_dt4_and_orlov_hmf.py
python src/verify_g162_k3_and_siegel_weil.py
```

Expected runtime: ~8–10 seconds total across macOS, Linux, and Windows.

### Summary of Verified Claims

1. **`verify_dt4_and_orlov_hmf.py` (4 checks):**
   - **Unconditional All-$(r, c_1, c_3, c_4)$ Mod-2 Parity Vanishing Theorem on Smooth $X_6^4$:** Exact symbolic HRR proving $c_3(E)\cdot H \equiv (a+1)(c_2(E)\cdot H^2) \pmod 2$ and $\chi_{X_6}(E, E) \equiv c_2(E)^2 \equiv c_2(E)\cdot H^2 \pmod 2$ for every $E \in D^b_{\mathrm{coh}}(X_6^4)$, paired with the live $\mathbb{F}_{101}$ 2-primitive witness $\gamma = [Q] + 2[\Pi_1]$ ($\gamma \cdot H^2 = 4$, $\gamma \cdot \eta$ odd for $\eta = [\Pi_0] - [\Pi_2]$, exact $c_{\mathrm{NL}}(\gamma) = 51$ sandwiched over $\mathbb{C}$ by $51 \le c_{\mathrm{NL},\mathbb{C}}(\gamma) \le 32 + 19 = 51$).
   - **PT Stable Pair Crossings, Rank-1 Semiregularity Kernel & Wall K1:** Exact crossings for `Porteous S_2` ($m = 11 \to +895$; rank-1 $\dim \ker(\mathrm{sr}_2) \ge 254$ on $I_{S_2}$), `12-nodal A` ($m = 2 \to +23$), and `Orb(P_0)` ($m = 2 \to +8$), plus Wall K1 $\operatorname{ext}^4(I_\Pi, I_\Pi) = h^{4,0} = 1, 6, 21$ on $X_6^4, X_7^4, X_8^4$.
   - **Orlov $\mathrm{HMF}^{\mathrm{gr}}(S, F_6)$ True Polishchuk–Vaintrob $\mathbb{Z}/6\mathbb{Z}$-HRR:** Exact cyclotomic formula $\chi_{\mathrm{HMF}^{\mathrm{gr}}}(Q, Q) = \frac{1}{3}|s_1|^2 - \frac{1}{81}|s_2|^2 + \frac{1}{384}|s_3|^2 + \gamma_{\mathrm{prim}}^2$, proving $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} = 0$ for all `12/12` smooth sextic Pfaffians (including Pfaffian `#2` outside the grade-restriction window $\max(b) - \min(a) \le 5$: $\chi_{X_6} = 85$ vs $\chi_{\mathrm{HMF}^{\mathrm{gr}}} = 73 = 2 + 71$), plus explicit realizable simple counterexamples $\Phi_0(I_{\mathrm{CI}(4,4,4)})$ ($\chi = -30, \chi_{\mathrm{PV}}^{\mathrm{tw}} = -346/3$), $\Phi_0(I_{S_{1,4}})$ ($\chi = -123, \chi_{\mathrm{PV}}^{\mathrm{tw}} = -863/6$), and balanced staircases ($\chi_{\mathrm{PV}}^{\mathrm{tw}} \equiv 0$).
   - **Artinian–Gorenstein Compression & NL Overdetermination:** Live $\mathbb{F}_{101}$ Hilbert function `[1,6,21,56,126,246,426,246,126,56,21,6,1]` for a random non-Hodge $\alpha \in R^{12}(F_6)$, and exact $h^{3,1}(X_d^4) - \dim\mathcal{M}_d = 0, +405, +1416, +3466, +7149$ for $d = 6..10$.
2. **`verify_g162_k3_and_siegel_weil.py` (4 checks):**
   - **Exact $y = t_2^3$ Gauge Reduction & Algebraic Type-II Proof:** Gauge $g = [0, 0, 2, 1, 0, 0]$ reduces `A_minus(t)` identically to $\mathbb{Q}(y)^{6\times 6}$ with exact $y = \infty$ cyclic indicial polynomial $P_0(\rho) = \frac{1}{162}(\rho-1)(2\rho-1)(3\rho-5)(3\rho-2)(3\rho-1)^2$, proving $(M_{\infty,t}^2 - I)^2 = 0$ (Type II, zero MUM) and $\deg_{\mathbb{P}^1_y}(\mathcal{L}_{\mathrm{Hodge}}) = 1/3$.
   - **True K3 Transcendental Lattice $L_{\mathrm{K3}}$ & Borcherds Calibration:** Verifies $L_{\mathrm{K3}} = P_-(L_{\mathrm{van}}^*)(-2)$ ($\det = 12$, $\mathrm{SNF} = [1,1,1,1,2,6]$, $\dim M_3(\rho_{L_{\mathrm{K3}}}^*) = 3$, $\dim S_3 = 2$) and exact Borcherds Eisenstein-part $y$-degrees `64` ($Q_d = 10$), `80` ($Q_d = 12$), and `240` (primitive `HIT#105`).
   - **Bad-Prime $p = 3$ Weight-6 Siegel–Weil Scaling on 12D $L_{\mathrm{van}}^*$:** Proves $\alpha_3(1, 0) = 244/243$, $\alpha_3(3, 0) = 58564/59049$, $\alpha_3(n, \gamma \neq 0) \equiv 1$, and exact ratios vs $C_{18}$: `NEW#2` ($14641/61 \approx 240.02\times$), `HIT#36` ($33825/244 \approx 138.63\times$), and `Q = 42` ($4202/61 \approx 68.89\times$).
   - **Bottleneck 1C Catch-22 Audit:** Certifies $(i\pi^3)^{-1} U_0 v_{36} \in \mathbb{Q}(2^{1/3}, \sqrt{3})^{12}$ to $< 10^{-48}$, verifies Fermat $W_{\mathrm{Tate},0}$ dimensions across $p \equiv 1 \pmod 6$ (including $p = 109$), and proves $G_{162} = D_{27} \rtimes \langle\sigma\rangle$ has `0/13` pure-$(2,2)$ irreps across all $2605$ dimensions of $H^4_{\mathrm{prim}}(X_6^4)$.
