# Verification Suite 6 — $G_{162}$ Enriques Fibration Motive & Universal Core Obstructions (Report 61)

This self-contained, zero-`scipy`, cross-platform verification suite reproduces every symbolic, arithmetic, $p$-adic, and numerical theorem in [Report 61](../../../reports/61_G162_ENRIQUES_FIBRATION_MOTIVE_AND_UNIVERSAL_CORE_OBSTRUCTIONS_REPORT.md) (total runtime ~15 seconds on any modern CPU with Python 3.10+, `sympy`, `numpy`, and `mpmath`).

## Contents

| File | Verified Theorems & Checks |
| :--- | :--- |
| [`src/verify_g162_enriques_fibration_and_14_primes.py`](src/verify_g162_enriques_fibration_and_14_primes.py) | Degree-27 birational quotient $X_{t_1,t_2}^4 / D_{27} \simeq_{\mathrm{bir}} K_{t_1,t_2}$, constant $a_1^3$ coefficient `2` in $P_3, R_3$ proving universal smooth Enriques generic fiber $E_a$ for every smooth $(t_1, t_2)$, orthogonal Gram $\mathrm{diag}(+4, -4^9)$, exact strata discriminant $\mathrm{disc}_X(\Gamma_{t_1}) = -2097152\, t_1^{12}(3t_1-4)^2(3t_1+4)^2(t_1^2-2)^3$ (identically singular $t_1 \in \{\pm 2, \pm\sqrt{2}\}$, ramified $\mathbb{P}^1 \to \mathbb{P}^1$ at $t_1 = \pm 4/3$, $t_1 = 0$ collapse), 6 index-1 Kodaira $\mathrm{IV}^*$ ($E_6$) fibers matching $R_1$, and **14/14** exact zero-parameter Frobenius traces across all six Report 57 primes $p \in \{7, 13, 19, 31, 37, 43\}$. |
| [`src/verify_g162_symmetries_modular_and_padic_isotropy.py`](src/verify_g162_symmetries_modular_and_padic_isotropy.py) | Characteristic $D_{27} \subset G_{162}$ (`6/6` distinct projective characters) proving $N_{\mathrm{PGL}_6(\mathbb{C})}(G_{162})$ is 100% monomial (order `972`, coarse moduli $\mathbb{Z}/6\mathbb{Z}$) + `56×56` `(3,3)`-catalecticant proof; constructive $M_6(\rho_{L_{\mathrm{van}}^*})$ via $L_1 = E_8 \oplus A_2^2$ & $L_2 = E_6^2$ matching `9/9` exact Siegel–Weil ratios; and live pure-GM mod-$19^5$ certification (`240 eqs × 59 vars`, ZERO pivot loss) of both exact $\mathbb{Q}_{19}$-isotropic syntomic 0D lifts (`lam = 706512`, `lift = (706445, 360964)`, `detJ = 12`; and `(245258, 1353543)`, `detJ = 1`) on ordinary `(19, 6, 2)` using [`data/phi1_p19_6_2.txt`](data/phi1_p19_6_2.txt). |
| [`src/verify_universal_cdt_and_beyond_tannakian_24.py`](src/verify_universal_cdt_and_beyond_tannakian_24.py) | Universal Pólya–Carlson / Bost–Charles / CDT self-defeating obstruction across all `8/8` hypergeometric CY4s + `4/4` non-hypergeometric CY4 MUMs (with exact `mpmath` `|q(z_c)|` and Hecke calibrations `1728, 256, 108, 64`), 2D Griffiths–Schmid / Ahlfors–Schwarz curvature ceiling (`2.3482 < 3.0342` Fermat $p \in \{2,3\}$) + Product Formula multi-place identity, and complete `24/24` beyond-Tannakian Gate N-II closure (all `16/16` open-complement Massey partition shapes & repaired Poincaré-sign $(-1)^{\binom{|J^c|}{2}}$ SYZ T-duality on Weil $A_d$ for $d \in \{1, 2, 3, 5\}$). |
| [`src/verify_positive_core_walls_k1_markman_pell.py`](src/verify_positive_core_walls_k1_markman_pell.py) | Explicit global pole-order-1 flat Maurer–Cartan counterexample $A_d(x) \in \mathrm{SL}_6(\mathcal{O}_{\mathrm{alg}}(U))$ ($d = 2, 3, 6$) + Chern–Simons rigidity & Bass–Vaserstein $N = 6$ Dual Complexity Divergence, Markman 2025 Buchweitz–Flenner semiregularity overflow across $d = 6, 7, 8$, sharpened $O(k^{-3/4})$ Pell integral-current wall on $T^8_{\mathrm{RM}}$ (`1.147e-13` at $k_7 = 8.52 \times 10^{19}$), and $\overline{\mathbb{F}}_p$-smooth non-supersingular `F_chain` + exotic Hermitian $\mathbb{P}^2 \subset X_6^4 / \mathbb{F}_5$. |
| [`data/phi1_p19_6_2.txt`](data/phi1_p19_6_2.txt) | Certified mod-$19^7$ crystalline Frobenius matrix $\Phi_1$ on $V_{12}$ at ordinary `(19, 6, 2)` ($m_+ = 2, m_- = 0, \mathrm{Tr} = -76$). |

## Running the Suite

From this directory (`scripts/verification/g162_enriques_motive_and_core_walls/`):

```bash
python3 src/verify_g162_enriques_fibration_and_14_primes.py
python3 src/verify_g162_symmetries_modular_and_padic_isotropy.py
python3 src/verify_universal_cdt_and_beyond_tannakian_24.py
python3 src/verify_positive_core_walls_k1_markman_pell.py
```

Or run all six repository verification suites together from the repository root:

```bash
python3 scripts/verify_all.py --mode verify
```
