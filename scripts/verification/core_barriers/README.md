# Symmetry-Free Clay Millennium Core Obstructions & Bottlenecks Verification Suite

This directory provides the self-contained, independently executable verification scripts accompanying [Report 58](../../../reports/58_GLOBAL_OBSTRUCTIONS_AND_BOTTLENECKS_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md), covering the global positive-direction and negative-direction obstructions audited across the symmetry-free / non-Fano / BDPP-immune Clay Millennium Core ($X_d^4 \subset \mathbb{P}^5$, $d \ge 6$).

## Directory Layout

```text
scripts/verification/core_barriers/
├── README.md
└── src/
    ├── verify_positive_barriers.py   # Baire-Category Liouville Wall K2, Landau 4*pi*m gap,
    │                                 #   Donaldson-Auroux HRR, all-m BFNP, Clemens-Schmid
    └── verify_negative_barriers.py   # Beyond-AH AHSS/Chow-Kunneth audit, exact 6+6 K3-type
                                      #   correspondence C_q (HIT#105 algebraic), smoothness
                                      #   rho < 1 & HIT#36 curve avoidance
```

## Quick Verification Commands

Run all commands from `scripts/verification/core_barriers/` (requires Python 3.10+, `sympy`, `numpy`):

```bash
python src/verify_positive_barriers.py
python src/verify_negative_barriers.py
```

Expected runtime: ~5 seconds total.

### Summary of Verified Claims

1. **`verify_positive_barriers.py` (5 checks):**
   - **Baire-Category Liouville Wall K2:** exact full rank $8/8$ of $d_J(\pi_{0,2}(\omega_K))$ on $\mathcal{M}_{\mathrm{Weil}}$, proving projective $\phi$-polarized Weil 4-folds are dense and Liouville Voisin tori defeat *arbitrary* asymptotic holomorphicity rates $\varepsilon(m) \to 0$ (even $O(e^{-e^m})$), plus unclamped Diophantine LLL rescaled slope $O(m^{-7/3})$.
   - **Twisted Superconnections:** explicit false-positive demonstration of `[J_MC; J_gauge^*]` overdetermination on trivial holomorphic $\mathcal{O} \oplus \mathcal{O}$ + curved Landau-level BKN gap $4\pi m \to +\infty$ decoupling $\beta_{01}$ from $F_{E^0}^{0,2}$.
   - **Donaldson–Auroux $Z_m$ HRR:** exact HRR and Serre duality across Fano $X_3^4$, CY4 $X_6^4$, and General Type $X_7^4$ ($h^1(N) = 0$ on CI even for $d = 7$).
   - **All-$m$ BFNP:** exact symbolic Hilbert–Burch defect $\operatorname{coker}(\Phi_\Sigma) \equiv 1$, live SVD $\delta = 1$ on 31-node $Y_{6,2}$, Katz Plücker $\deg(\Delta_m) = 30m^4 + 270m^2 + 840m + 2610$, $b_3(Y_{6,m}) = 6m^4 + 90m^2 + 420m + 4$, and ambient $R^{12+m}(F_6) = 0$ for $m \ge 13$.
   - **Clemens–Schmid 6-Hyperplane Limit of $X_6^4$:** exact Hodge–Deligne decomposition showing $\dim(\ker N \cap \mathrm{Gr}_4)^{2,2} = 1276$ out of $h^{2,2}(X_6^4) = 1752$ ($476$ outside).
2. **`verify_negative_barriers.py` (3 checks):**
   - **Beyond-AH Realization Blindness:** exact Hodge numbers of $X_6^4, X_7^4, X_8^4$, AHSS odd-prime degree bound ($\ge 9 > 8$ for all $\ell \ge 3$), and exact Chow–Künneth projector orthogonality.
   - **Exact $6 \oplus 6$ K3-Type Correspondence $C_q$ on $\{t_1 = 0\}$:** exact $\mathbb{Q}$-identity $P_{G_{162}} g^* P_{G_{162}} = \frac{1}{3} I_{12} - \frac{2}{3} C_q$ with $C_q^2 = I$, $\operatorname{charpoly}(C_q) = (\lambda - 1)^6 (\lambda + 1)^6$, proving `HIT#105` is unconditionally Absolute Hodge, motivated, and algebraic ($t_2^* \in \overline{\mathbb{Q}}$).
   - **Unconditional Smoothness $\rho < 1$ & `HIT#36` Curve Avoidance:** proves $|\partial_k F| \ge 6(1 - \rho) > 0$ for $\rho = |t_1| + \frac{1}{2}|t_2| < 1$ (`HIT#36` has $\rho \approx 0.7194 < 1$), confirms `HIT#36` lies off both $C_{18}$ (`0.4532`) and $C_{\mathrm{hidden}}$ (`0.4734`), and confirms `HIT#174` lies on $C_{\mathrm{hidden}}$ (`7.48e-12`).
