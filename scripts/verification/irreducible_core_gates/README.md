# Irreducible Positive and Negative Gates on the Symmetry-Free Hodge Core Verification Suite

This directory provides the self-contained, cross-platform executable verification suite accompanying [Report 60](../../../reports/60_IRREDUCIBLE_POSITIVE_AND_NEGATIVE_GATES_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md), covering analytic/current, non-Abelian Hodge, motivic, Grauert–Oka, exact syntomic, Delsarte-loop Route C2, irreducible positive (`P1`–`P4`), and irreducible negative (`N1`–`N3`) barriers on smooth projective hypersurface fourfolds $`X_d^4 \subset \mathbb{P}^5`$ ($`d \ge 6`$).

## Directory Layout

```text
scripts/verification/irreducible_core_gates/
├── README.md
├── data/
│   ├── A_minus_exact.txt                          # Exact 6x6 Gauss-Manin connection A_-(t2) on V_-^{(6)}
│   ├── g162_sparse_ops.txt                        # Exact integer Griffiths-Dwork reduction tables on G_{162}
│   └── hit36_380d.txt                             # High-precision real coordinates of HIT#36
└── src/
    ├── verify_analytic_motivic_syntomic_gates.py  # Cone gap SP^2 < PSD^2 < WP^2, Double-Torus Wall K2
    │                                              #   (T^8_Voisin, simple T^8_RM, projective A = S x S),
    │                                              #   Spin levels, kernel-free Gysin, Grauert-Oka deg-0 kill,
    │                                              #   affine-cone 60*Omega/F^3, Exact Syntomic Sandwich,
    │                                              #   and Theorem N-C2a Delsarte-loop 24/24 + d=6 Koszul
    ├── verify_p1_p2_positive_gates.py             # P1 Zariski-density (X_6^4 1751/1751, X_8^4 2580/2580),
    │                                              #   F_337 compressed Betti/syzygy match (X_6^4, X_7^4),
    │                                              #   P2 Schubert F_1(X_6^4)/F_1(X_7^4), branched covers, Hilb^2
    ├── verify_p3_p4_positive_gates.py             # P3 unbounded D_min^Q (X_{7,t}^4 G_{21}-join pairing -7,
    │                                              #   X_{8,t}^4 Dwork K3), corrected Branden-Huh ([Q] sig (2,0)),
    │                                              #   P4 cobordism, Theorem P4.2 NC rigidity + F_101 h^0(X_3)=20,
    │                                              #   Langlands wall, and K3 x K3 eigenvalue (9+4*sqrt(5))^2
    └── verify_n1_n2_n3_negative_gates.py          # N1 row-0 slopes (8.48, 9.16), HIT#36-ray deficit, direct Q_p
                                                   #   Schur-complement bad-prime proofs (t_b1, t_b2 incl. p=13
                                                   #   apparent-pole cancellation), Weak Approx 2^107;
                                                   #   N2 Voisin Sec. 5.3.1 + (1,1,k,1,1) double kill, SO(2b,c),
                                                   #   smooth h^{1,1}=2 CY4 mirrors; N3 Bloch-Kato, Repaired N3a.3,
                                                   #   Airtight N3c.1 (V^q_rel, wt >= 8 / >= 6), Theorem N3d.1
```

## Quick Verification Commands

Run all four scripts from `scripts/verification/irreducible_core_gates/` (requires Python 3.10+, `sympy`, `numpy`, `mpmath`; zero `scipy` dependency):

```bash
python src/verify_analytic_motivic_syntomic_gates.py
python src/verify_p1_p2_positive_gates.py
python src/verify_p3_p4_positive_gates.py
python src/verify_n1_n2_n3_negative_gates.py
```

Expected runtime: ~30–35 seconds (< 45s) total across macOS, Linux, and Windows.

### Summary of Verified Claims

1. **`verify_analytic_motivic_syntomic_gates.py` (6 checks):**
   - **Klein-Quadric Cone Gap & Double-Torus Wall K2:** Algebraic von Neumann proof of $`\max_{v \in \mathrm{Gr}(2,4), \|v\|=1} |\langle u_0, v\rangle|^2 = 1/2`$, full rank `36/36` of $`SP^2`$, sharp $`M_0 = 1`$ on $`T^8_{\mathrm{Voisin}}`$ ($`H^{2,2}(T^8_{\mathrm{Voisin}}, \mathbb{Q}) \cap WP^2 = \{0\}`$), non-projective simple $`T^8_{\mathrm{RM}}`$ ($`\mathrm{NS} = 0`$, $`\mathrm{End}_{\mathbb{Q}} = \mathbb{Q}(\sqrt{2})`$, $`\dim H^{2,2} = 2`$, exact integral $`[T] \in SP^2`$ with Wirtinger calibration gap `< 1e-13`), projective RM $`A = S \times S`$ exact identity $`[T] = 2(p_1^* E_S \wedge p_2^* E_S + 2 p_1^* \alpha_2 \wedge p_2^* \alpha_2) = -(p_1^* E_S - p_2^* E_S)^2 - 2(p_1^* \alpha_2 - p_2^* \alpha_2)^2 = c_2(E_0)`$ with diffuse calibrated mass $`M(T) = 32`$, and 0D Lelong spike radial mass $`R^4/4`$.
   - **NAHT / Spin Levels:** Exact minimum fundamental-weight levels (`1` iff $`(h^{4,0}, h^{3,1}) = (0, 1)`$, `2` on 12D $`G_{162}`$ & `HIT#36`, `4` on all $`X_d^4`$, $`d \ge 6`$, with $`\mathrm{lvl}(\mathrm{Spin}) = 428, 1173, 2709`$).
   - **Motivic Kernel-Free Gysin:** Exact PBF + projection-formula surjectivity proving the kernel-free isomorphism $`\mathrm{CH}^3(U, 1)_{\mathbb{Q}} \xrightarrow{\sim} \mathrm{CH}^2_{\mathrm{prim}}(X_d^4)_{\mathbb{Q}}`$ and unconditionally smooth $`X_6^4, X_7^4`$ witnesses.
   - **Grauert–Oka $`K_1(U)`$ & Maurer–Cartan 5-Form:** Global degree-0 $`A_{\mathrm{proj}} \in \mathrm{SL}_4(\mathcal{O}_{\mathrm{alg}}(U))`$ from opposite-orientation cubic Koszul factorizations on $`X_6^4`$ (genuinely nonzero $`|\mathrm{Tr}(\theta^{\wedge 5})| \approx 220.91`$) with globally regular degree-0 essential-singularity lifts $`A_{\mathrm{block}}`$ and $`A_{\mathrm{tri}}`$ ($`g = P_6 / F_6`$) preserving $`\det \equiv 1`$ and pointwise $`\mathrm{Tr}(\theta^{\wedge 5})`$ to true relative error `< 1e-14`; exact universal $`\mathbb{Z}`$-identity $`\mathrm{Tr}((A^{-1} dA)^{\wedge 5}) = 60\,\Omega_{L,G}/F^3`$ on $`\mathbb{C}^6 \setminus \{F = 0\}`$ matching $`\frac{120}{d}[\det(J)\,\Omega_{\mathbb{P}^5}/F_d^3]`$ in $`H^5_{\mathrm{dR}}(U)`$; Bridgeland $`\partial Z/\partial\gamma = 0`$; GW vanishing for $`d \ge 7`$.
   - **Exact Syntomic Sandwich Theorem:** Direct $`\mathbb{F}_p`$ point counts (`#X_6^4(F_5) = 806, Tr = +25`; `#X_7^4(F_13) = 30941, Tr = 0`; `#X_8^4(F_7) = 2752, Tr = -49`), exact $`\mathbb{F}_{p^2}`$ Gauss-sum verification of $`\varphi_{p^2} = +p^4 I`$, and exact Grassmann + Colmez–Fontaine weak-admissibility sandwich giving $`\dim H^4_{\mathrm{Syn}}(W(\mathbb{F}_{p^2})) = (1752, 4333, 9332)`$ and $`\dim H^4_{\mathrm{Syn}}(\mathbb{Z}_p) = (877, 2167, 4666)`$ on every smooth lift.
   - **Theorem `N-C2a` (Delsarte Loop):** All `24/24` cases ($`d \in \{3..8\}, m \in \{1, 2, 3, 6\}`$) global rank-1 shift $`\widetilde{B} = B_0 + c\mathbf{1} \ge 0`$, $`\det(\widetilde{B}) > 0`$, plus exact $`d = 6`$ Koszul $`G_{\mathrm{loop}}`$ character decomposition (`m=1`: 2605 1D; `m=2`: 2304 chars, `max_dim = 8`, `217` pure-$`(2,2)`$ dim $`\ge 2`$; `m=3`: 2605 1D; `m=6`: 2604 chars, unique 2D trivial `0 mod 15624`).
2. **`verify_p1_p2_positive_gates.py` (2 checks):**
   - **`P1`:** Full `1751/1751` Zariski-density on Fermat $`X_6^4`$ (`1001` linear planes over $`\mathbb{F}_{337}`$ + `750/750` Shioda joins), Fermat $`X_8^4`$ `2580/2580` Shioda joins, exact compressed Betti/syzygy indistinguishability on $`X_6^4`$ ($`\beta_{1,5..9} = [6, 0, 420, 0, 0]`$, $`\beta_{2,8} = 1695`$) and $`X_7^4`$ ($`\beta_{1,6..9} = [6, 0, 405, 0]`$, $`\beta_{2,9} = 1220`$ even inside the proper `1860/4332` Shioda subspace), and Chow-form Weyl dimensions + $`\mathfrak{m}^{3d-5}`$ erasure.
   - **`P2`:** Ambient $`\mathrm{Gr}(k, 6)`$ base-change vanishing, $`F_1(X_6^4)`$ (`deg = 60,480`, `g = 453,601`), $`F_1(X_7^4)`$ (`698,005` lines), $`F_1(X_8^4) = \emptyset`$, Esnault–Viehweg finite branched-cover Hodge blowup ($`h^{4,0}: 1 \to 7, 22, 28`$ on $`X_6^4`$; Spin ratios `2.45x–5.72x` across $`d \in \{6, 7, 8\}`$: `2.70x–5.72x` on $`X_6^4`$, `2.55x–5.01x` on $`X_7^4`$, `2.45x–4.59x` on $`X_8^4`$) cross-checked against $`\mathrm{CI}(d, 2) \subset \mathbb{P}^6`$, and $`\mathrm{Sym}^k / \mathrm{Hilb}^2(X_d^4)`$.
3. **`verify_p3_p4_positive_gates.py` (2 checks):**
   - **`P3`:** Proved-injective $`G_{21}`$-join $`X_{7,t}^4`$ (exact $`j(E_t)`$ with $`j(E_0) = -3375`$, live $`\mathbb{F}_{29}`$ smoothness, live $`\mathbb{F}_{43}`$ 3-to-1 morphism & CM traces, normal-bundle pairing `-7`), non-isotrivial Dwork $`(\mathbb{Z}/2)^2`$-K3 $`X_{8,t}^4`$ ($`\rho_{\mathrm{gen}} = 19`$, varying `(1,1,1)` $`T(S_t)`$, live $`\mathbb{F}_{17}`$ smoothness), finite-$`m`$ determinantal collapse, and **corrected Brändén–Huh refutation** ($`\Phi_{[\Pi_0]}`$ IS Lorentzian; quadric $`[Q]`$ fails with $`2\times 2`$ Hessian signature `(2, 0)` + strongly indefinite $`426\times 426`$ $`B_\gamma`$).
   - **`P4`:** Levine–Morel $`\Omega^2`$, Theorem `P4.2` Total $`\mathbb{Z}`$-Graded NC Rigidity ($`HH^1 = 0`$, $`\mathrm{Br} = 0`$, $`HH^2 = H^1(T)`$ for $`d \ge 6`$, live $`\mathbb{F}_{101}`$ direct proof of $`h^0(X_3^4, \Lambda^2 T) = 20`$, $`\mathbb{Z}/2`$-graded $`\dim HH^4(X_6^4) = 1756`$), corrected Langlands wall ($`\mathrm{SO}(1753,852)`$ vs $`\mathrm{Sp}_{2604}/\mathrm{SO}_{6666}/\mathrm{Sp}_{14706}`$ with HT non-regularity mult `1751, 4332, 9331`), and projective K3$`\times`$K3 exact Nikulin eigenvalue $`\lambda_1 = (9 + 4\sqrt{5})^2 = 161 + 72\sqrt{5} \approx 321.996894`$.
4. **`verify_n1_n2_n3_negative_gates.py` (3 checks):**
   - **`N1`:** True-discriminant row-0 slopes `8.48, 9.16` ($`\approx \deg\Delta_{\mathrm{true}} = 9`$), exact `HIT#36`-ray order-30 Cauchy bound $`\log(R_{30}/1.0) \approx 0.7751`$ (`47.9x–60.8x` at $`D = 10`$, `1148x–1458x` at $`D = 240`$) and exact nearest branch point $`|s_*| \approx 2.2760`$ ($`\log|s_*| \approx 0.8224`$, Picard–Lefschetz residue $`-3/2`$, still `45.1x–57.3x` / `1082x–1375x`), **direct $`\mathbb{Q}_p`$ Schur-complement bad-prime proofs** at $`t_{b1} = (-2/5, 3/5)`$ (`p = 5, 13 (R=13^-1), 23 (R=23^-1)` bad; `p = 7, 19` GOOD) and $`t_{b2} = (-21/50, 3/5)`$ (`p = 5, 11 (R=11^-2=1/121)` bad; `p = 7, 13` GOOD with `p = 13` apparent-pole cancellation!), Fermat supersingular $`p \equiv 5 \pmod 6`$, and Weak Approximation witness $`t_0 = (p_1/2^{107}, p_2/2^{107})`$ within `2.4e-11` of `HIT#36`.
   - **`N2`:** Voisin Vol. II §5.3.1 ODE + general-$`k`$ Griffiths integrability double kill of `(1,1,k,1,1)`, Dwork CY4 $`L_5`$, standardized `SO(2b,c)` Lie algebras (`SO(4,2)` dim 15, `SO(4,3)` dim 21), and exact orbifold $`h^{1,1}`$ for smooth $`h^{1,1} = 2`$ Batyrev CY4 mirrors $`X_{10}(1,1,2,2,2,2)`$, $`X_{12}(1,1,1,3,3,3)`$, $`X_{18}(1,1,1,3,3,9)`$ vs $`X_{12}(1,1,1,1,2,6)`$ ($`h^{1,1} = 1`$ + terminal $`\mathbb{Z}_2`$) and $`X_{18}(1,1,1,3,6,6)`$ ($`h^{1,1} = 5`$).
   - **`N3`:** Bloch–Kato degrees 2 & 3, Repaired Theorem `N3a.3`, Deligne–Beilinson & Leray $`E_2^{1,3} = 0`$, Airtight Generalized Theorem `N3c.1` (including $`V^q_{\mathrm{rel}}`$, strict Massey weight $`\ge 8 > 4`$, full indeterminacy weight $`\ge 6 > 4`$, codim $`\ge 2`$ zero Massey products), and Theorem `N3d.1` `13/13` partition into `[RF]/[K1]/[FW]/[NC]`.
