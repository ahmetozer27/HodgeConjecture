# Isolated Maximal-Codimension (`c_NL = 426`, `ker = 0`) Sextic Fourfold Verification Suite

This directory provides the self-contained, independently executable verification artifacts accompanying [Report 56](../../../reports/56_ISOLATED_CODIMENSION_426_NOETHER_LEFSCHETZ_ON_SMOOTH_SEXTIC_FOURFOLDS_REPORT.md), proving the existence of an unconditionally smooth sextic fourfold $X_6^4 \subset \mathbb{P}^5$ over $\overline{\mathbb{Q}} \subset \mathbb{C}$ carrying an integral algebraic Hodge class $\gamma \in H^{2,2}(X_{\mathbb{C}}, \mathbb{Z})$ whose Noether–Lefschetz locus is an isolated, reduced point of maximal codimension $c_{\mathrm{NL}} = 426 = h^{3,1}(X_6^4)$ ($\ker = 0$, $\mathrm{Ob}_2 = 0$).

## Directory Layout

```text
scripts/verification/sextic_426/
├── README.md
├── witnesses/
│   ├── sextic_426_p53_1.txt          # Primary witness at p = 53 (9 components, nzF = 117)
│   ├── sextic_426_p59_3.txt          # Primary witness at p = 59 (9 components, nzF = 115)
│   └── sextic_426_p59_1.txt          # Secondary witness at p = 59 (mod-59 tacnode splits mod 59^2)
└── src/
    ├── verify_hensel_and_gate45.py   # Gate 4/5, exact 4D transversality, symmetry & mod p^4 Hensel lift
    ├── cert_nl_wf_omp.cpp            # Exact F_p Jacobian ring R^6/R^12/R^18, c_NL, ker_wt & Ob_2 certifier
    └── r24_wiedemann_cuda.cu         # Deterministic GPU CUDA R^{24}[w]=0 + all-subgroup fixS smoothness
```

## Quick Verification Commands

Run all commands from `scripts/verification/sextic_426/`.

### 1. Gate 4/5, Corrected 4D Node-Transversality, Pure $\mathbb{Z}_2 \times \mathbb{Z}_2$ Symmetry & Multivariate Hensel Lift ($\bmod p^4$)

Requires Python 3.10+ and `sympy`:

```bash
python src/verify_hensel_and_gate45.py
```

Expected output (~15 seconds total):
- `sextic_426_p53_1`: `DEFICIT(d=6,7,8) = 12`, `deg(H_45) = 6, sqf = True, TRUE g_odd = 0, TRUE g_ev = 0`, 6 distinct `Orb(P_0)` pairwise intersections, pure $\mathbb{Z}_2 \times \mathbb{Z}_2$ (`tau_ratios = 47`), exact $5 \times 5$ $\det(J) \equiv 5 \not\equiv 0 \pmod{53}$, unique Hensel lift mod $53^4$ with exact $20/20$ vanishing on $Q^{(T_2)}$ and $\mathrm{Orb}(P_0)$ and generic char-0 $j$-invariants.
- `sextic_426_p59_3`: `DEFICIT(d=6,7,8) = 12`, `deg(H_45) = 6, sqf = True, TRUE g_odd = 0, TRUE g_ev = 0`, 6 distinct `Orb(P_0)` pairwise intersections, pure $\mathbb{Z}_2 \times \mathbb{Z}_2$ (`tau_ratios = 51`), exact $5 \times 5$ $\det(J) \equiv 30 \not\equiv 0 \pmod{59}$, unique Hensel lift mod $59^4$ with exact $20/20$ vanishing on $Q^{(T_2)}$ and $\mathrm{Orb}(P_0)$ and generic char-0 $j$-invariants.

### 2. Exact $\mathbb{F}_p$ Noether–Lefschetz Isolation (`c_NL = 426`, `ker_wt = [0,0,0,0]`, `Ob_2 = 0`)

Compile with GCC/Clang + OpenMP (`g++ -O3 -std=c++17 -fopenmp src/cert_nl_wf_omp.cpp -o cert_nl_wf_omp`) or on macOS Apple Clang without Homebrew `libomp` (`clang++ -O3 -std=c++17 src/cert_nl_wf_omp.cpp -o cert_nl_wf_omp`):

```bash
./cert_nl_wf_omp 426_p53_1 witnesses/sextic_426_p53_1.txt 22 mcomp 0 1
./cert_nl_wf_omp 426_p59_3 witnesses/sextic_426_p59_3.txt 22 mcomp 0 1
```

Expected output: `fixS=0[0,0,0]`, `R6=426 R12=1751 R18=426`, `dimK=[1,...,1] rkA=9`, `c_inter=426`, `ker_wt=[0,0,0,0]`, `Ob2(ker=0,dimW=0,rkM=0,cons=1,vfail=0,lfail=0)`.

### 3. Deterministic Unconditional $\overline{\mathbb{F}}_p$ Smoothness (`allSub_fixS = 0` & CUDA `R^{24}[w] = 0`)

Compile with NVIDIA CUDA (`nvcc -O3 src/r24_wiedemann_cuda.cu -o r24_wiedemann_cuda`):

```bash
./r24_wiedemann_cuda 426_p53_1 witnesses/sextic_426_p53_1.txt 22 mcomp
./r24_wiedemann_cuda 426_p59_3 witnesses/sextic_426_p59_3.txt 22 mcomp
```

Expected output: `PROVED dim=0: YES (EXACT!)` across all three non-socle character weights `w = 1, 2, 3` (`n = 29848, 29484, 29484`) and `100% UNCONDITIONALLY SMOOTH OVER F_p-bar!!` for both primes.
