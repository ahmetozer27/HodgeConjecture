# Verification Suite 7: General-Type κ = 4 SO(4,6)/SO(4,8) Benchmarks & All-Even-Degree Pole-Order-1 K₁ᵃˡᵍ Theorem

Self-contained, zero-`scipy`, cross-platform verification suite accompanying
[Report 62](../../../reports/62_GENERAL_TYPE_KAPPA4_SO46_SO48_BENCHMARKS_AND_POLE_ORDER_ONE_K1_THEOREM_REPORT.md).

## Scripts

1. [`src/verify_pole1_k1_and_ym_gerbe_walls.py`](src/verify_pole1_k1_and_ym_gerbe_walls.py)
   - Certifies the **All-Even-Degree ($`d = 2k \in \{2, 4, 6, 8\}`$) Pole-Order-1 Flat $`K_1^{\mathrm{alg}}(U_{2k})`$ Theorem**: $`A_{2k} = \mathrm{Sym}^2(X(L, G)) / F_{2k} \in \mathrm{SL}_{10}(\mathcal{O}_{\mathrm{alg}}(U_{2k}))`$ produces a strict pole-order-1 flat Maurer–Cartan form $`\theta_{2k} = A_{2k}^{-1} dA_{2k}`$ with nonzero class $`[\mathrm{Tr}(\theta_{2k}^{\wedge 5})] = \frac{480}{k}\det J(L,G;x)\,\Omega_{\mathbb{P}^5}/F_{2k}^3 \neq 0 \in H^5_{\mathrm{dR}}(U_{2k})`$ (symbolic $`\det J = \pm 8k^6 (x_0\cdots x_5)^{k-1} \neq 0 \in R^{6(k-1)}(F_{2k})`$) and semisimple normal residue $`R_1 = \{-1^3, 0^4, +1^3\}`$.
   - Proves the **Universal Associative-Algebra Pole-Order Drop ($5 \to 3$)** ($`R^{\wedge 3} \equiv 0`$).
   - Verifies Higher-Gerbe GAGA failure ($`\dim_{\mathbb{Q}} H^3(X_{\mathrm{an}}, \mathcal{O}^*) \in \{2604, 6655, 14666\}`$ vs Zariski/étale $0$), Kuranishi rigidity, foliation canonical bounds, 15D RM-Bogomolov–Lübke spectrum $`\{0^6, 1^8, 2^1\}`$, Jacobi witness $G$ across $`\mathfrak{su}(2), \mathfrak{su}(3), \mathfrak{su}(4)`$, exact **topologically integral $`SU(3)`$** bundle $`O(1/m^2)`$ / $`O(1/m^4)`$ non-Hodge $(3,1)$ Yang–Mills excess-energy decay, and Sheridan (2015) CY4 mirror Hodge accounting.
2. [`src/verify_kappa4_so46_so48_benchmarks.py`](src/verify_kappa4_so46_so48_benchmarks.py)
   - Certifies **first-principles Reid–Tai canonicality** (`sing = 0`, `qrefl = 0`, `bad_age = 0`, `minAge = 1.000000`) and $\kappa = 4$ (immune to all Enriques/K3/abelian/rational surface fibrations by Viehweg–Kawamata $`C_{4,2}`$) for both $`X_8^4 / H_{512}`$ ($`\lvert G\rvert = 512`$, `lcm(ord(det)) = 4`) and $`X_7^4 / G_{882}`$ ($`\lvert G\rvert = 882`$, `lcm(ord(det)) = 14`).
   - Verifies the exact $`C_4`$-bi-invariant Chow-motive $\mathbb{Q}$-idempotent `proj_V10` ($`e^2 = 64 e`$) in $`\mathbb{Q}[P_{48}]`$ and the symbolic 21-plane $`G_{882}`$-orbit of $`\Pi = \{x_0+x_3 = x_1+x_4 = x_2+x_5 = 0\} \subset X_7^4(t_1, t_2)`$.
   - Certifies full irreducible Mumford–Tate Lie algebras **`45/45 = so(4, 6)`** ($`V_{10}`$) and **`66/66 = so(4, 8)`** ($`V_{12}^{(A)}`$), isolated smooth real 0D Hodge points `V_10 HIT#1` (Gershgorin $\rho = 0.6216 < 1$) and `HIT_A#1` (Gershgorin $\rho = 0.1839 < 1$), exact Legendre $p$-adic Pochhammer growth beating 2D Ahlfors–Schwarz ceilings ($`4\log 2 = 2.7726 > 2.3340`$ and $`\frac{7}{6}\log 7 = 2.2702 > 1.8175`$), and the `CI(4,4)`/`CI(3,3,3)` 0D-rigidity census.

## Usage

```bash
python3 src/verify_pole1_k1_and_ym_gerbe_walls.py
python3 src/verify_kappa4_so46_so48_benchmarks.py
```

Or run the full repository verification driver from the repository root:

```bash
python3 scripts/verify_all.py --mode verify
```
