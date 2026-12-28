# $G_{162}$-Invariant Sextic Fourfold Atypical Hodge Curves Verification Suite ($C_{\mathrm{hidden}}$ and $C_{18}$)

This directory provides the self-contained, independently executable verification artifacts accompanying [Report 57](../../../reports/57_G162_ATYPICAL_HODGE_CURVES_CHIDDEN_C18_AND_MECHANISM_C_REPORT.md), covering the two 1-dimensional atypical Hodge curves discovered on the 2-parameter $G_{162}$-invariant sextic fourfold family
$$X_{t_1, t_2} : \sum_{i=0}^5 x_i^6 + t_1 \sum_{i=0}^5 x_i^3 x_{i+1}^3 + t_2 (u_0^2 u_1 + u_1^2 u_2 + u_2^2 u_0) = 0 \subset \mathbb{P}^5 \qquad (u_k = x_k x_{k+3}):$$
1. **$C_{\mathrm{hidden}}$ ($Q = 12$, 106 integer terms, $\deg_{t_1} = 36$, $\deg_{t_2^3} = 10$):** passes through the Fermat point $(0, 0)$ along 6 smooth branches carrying the Shioda Join algebraic 2-cycle $Z_0$, passes Mechanism C at $p = 7, 13, 31$, while explicit algebraic cycle deformation away from Fermat remains open.
2. **$C_{18}$ ($Q = 18$, 34 integer terms, $\deg_{t_1} = 18$, $\deg_{t_2^3} = 6$):** avoids Fermat on every monodromy sheet, passes Mechanism C across $p = 7, 19, 31, 37, 43$ and $\mathbb{F}_{7^3}$, and is **unconditionally proved 100% algebraic** via two $\mathbb{P}^1$-pencils of smooth complete intersection $\mathrm{CI}(2, 3, 3)$ surfaces defined over the quadratic ruling extension $K(s)(\sqrt{\Delta_{\mathrm{rul}}})$.

## Directory Layout

```text
scripts/verification/g162_atypical_curves/
├── README.md
├── data/
│   ├── P_hidden_exact_Z.txt           # Exact 106-term defining polynomial of C_hidden in Z[t1, y] (y = t2^3)
│   └── P18_exact_Z.txt                # Exact 34-term defining polynomial of C_18 in Z[t1, y] (y = t2^3)
└── src/
    ├── verify_c18_algebraic_proof.py  # Full audited proof of algebraicity for C_18 + chi(Delta_rul) signs
    ├── verify_chidden_structure.py    # Exact Z[t1, y] invariants, Shioda Join Z_0, and all-strata smoothness
    └── verify_smoothness_r25.cpp      # Deterministic F_p Jacobian ring R^{25} = 0 certifier (all 27 D_27 chars)
```

## Quick Verification Commands

Run all commands from `scripts/verification/g162_atypical_curves/`.

### 1. Complete Audited Algebraic Proof of $C_{18}$ ($Q = 18$)

Requires Python 3.10+, `sympy`, and `numpy`:

```bash
python src/verify_c18_algebraic_proof.py
```

Expected output (~5 seconds): all 7 checks pass (`Resultant_s = const * y^15 * (3t1^2-4)^15 * P_18^3`, absolute irreducibility of $P_{18}(t_1, t_2^3)$ over $\mathbb{C}$, $t_1 = 0$ $A_5$-flex & smooth $\mathrm{CI}(1,2,3)$ fibers & $\mathrm{Norm}(\Delta_{\mathrm{rul}}) = -2^{12}$, exhaustive smoothness of generic $S_\lambda$ & 162-point transverse base locus $B$, $S_\lambda^{(0)} \cdot S_{\lambda'}^{(1)} = 54$ with empty $u = 0$ locus and both $z$-roots transverse, $R_1$/$\Delta_3$ node counts certifying $Q_{\mathrm{mat}} = 1/18$, and 100% $\chi(\Delta_{\mathrm{rul}})$ agreement with Mechanism C across $p = 7, 19, 31, 37, 43$).

### 2. Structural, Shioda-Join, and All-Strata Smoothness Verification of $C_{\mathrm{hidden}}$ ($Q = 12$)

Requires Python 3.10+, `sympy`, and `mpmath`:

```bash
python src/verify_chidden_structure.py
```

Expected output (~5 seconds): all 5 checks pass (`P_hidden_exact_Z.txt` invariants, 2-line absolute irreducibility over $\mathbb{C}$, exact Fermat Shioda Join $E_A \cong E_B : Y^2 = X^3 - 4$ with $\phi_A^*(dX/Y) = -2\eta_A$ and $O_4|_{Z_0} \neq 0$, exhaustive all-strata smoothness discriminants on $\{t_1 = 0\}$ and $\{t_2 = 0\}$, and mod-13 Hensel-lift gradients for $(1, 2)$ and $(1, 7)$).

### 3. Deterministic Unconditional $\overline{\mathbb{F}}_p$ Smoothness (`dim R^{25} = 0` Across All 27 $D_{27}$-Characters)

Compile with GCC/Clang + OpenMP (Linux/Windows) or Apple Clang (macOS, single-threaded without `libomp`):

```bash
# Linux / Windows (GCC with OpenMP)
g++ -O3 -std=c++17 -fopenmp src/verify_smoothness_r25.cpp -o verify_smoothness_r25
# macOS (Apple Clang out-of-the-box)
clang++ -O3 -std=c++17 src/verify_smoothness_r25.cpp -o verify_smoothness_r25

./verify_smoothness_r25
```

Expected output (~3 seconds): `15/15 checks passed`, certifying `dim R^{25} = 108` on the singular negative-control fiber $X_{0,1} \bmod 7$ (catching the 108 $A_1$-nodes missed by $G_{162}$-invariant GM checks) and `dim R^{25} = 0` on every smooth $C_{\mathrm{hidden}}$, $C_{18}$, and off-curve calibration point across $p = 7, 13, 19, 31, 37, 43$.
