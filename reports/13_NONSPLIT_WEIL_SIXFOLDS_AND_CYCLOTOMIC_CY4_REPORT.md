# Report 13 — Four Non-Split Weil Sixfold Families ($D \in \{5, 2, 6, 15\}$), Universal Cyclotomic Galois Vanishing (Mechanism A+), Four Strictly Smooth 100%-Every-Fiber CY4 Families, $X_{(3,4)}^{S_8}$ Signature-$(5,2)$ Polarization & Three Positive-Square Surface Lattices

- **Date:** 2026-12-13 (Phases 71-A & 71-C Positive Closure)
- **Lean 4 Formalization:** [`HodgeConjecture/Research/NonSplitWeilSixfoldsAndCyclotomicCY4Closure.lean`](../HodgeConjecture/Research/NonSplitWeilSixfoldsAndCyclotomicCY4Closure.lean) (`1,542` LOC, `0` new `structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`, `0 native_decide`, `0` warnings, `23s` compile)
- **Strict Verification Log:** [`logs/runs/test_20261213_123356.log`](../logs/runs/test_20261213_123356.log) (`.\scripts\test.ps1 -StrictNoSorry`, `EXIT 0`, **`2,107 + 5 = 2,112`** kernel `#print axioms`, `TEST 47`, `8,938` Lake jobs, strictly `[propext, Classical.choice, Quot.sound]`)
- **Policy Compliance:** Zero dead-end / No-Go theorems in Lean 4 or this report (Phase 57 Constitution). All killed candidates (`2.A_7` over $D=7$, terminal $\frac{1}{2}(1,1,1,1)$ weighted CY4s, $\mathrm{GL}(n)$ Grassmannian reflection wall, higher-symmetry surface-lattice singularities, and Phase 72 Round 1 universal doors) are logged strictly in [`logs/dead_ends.md`](../logs/dead_ends.md).

---

## 1. Executive Summary

This report archives the Lean 4–verified positive breakthroughs from **Phase 71-A** (Non-Split Weil Abelian Sixfolds) and **Phase 71-C** (Non-Abelian / Weighted / Product / Grassmannian Calabi–Yau Fourfolds and Special Noether–Lefschetz Fibers), together with an explicit **Kronecker-GMP base-$2^{24}$ matrix right-inverse lifting theorem** (`det_ne_zero_of_kronecker`) that certifies exact characteristic-$0$ full rank of four $35 \times 35$ $\mathfrak{su}(3,3)_{\mathrm{NS}}$ Lie-algebra matrices purely in the Lean 4 kernel (`rfl`, zero `native_decide`).

### Headline Verified Results

1. **Four 6/6 Exact Non-Split Weil Abelian Sixfold Families ($D \in \{5, 2, 6, 15\}$):**
   - **`C_{20} \rtimes C_4`** ($D = 5$, $K = \mathbb{Q}(\sqrt{-5})$, $h_K = 2$, $\mathrm{RAM} = [2, 5]$, $N = 5$, $\dim = 2$ — *brand-new family*): $-\det(H_{\mathrm{par}}) = 2^{39}\cdot 5^{11} = 10 \cdot (2^{19}\cdot 5^5)^2 \notin \mathrm{Nm}(K^\times)$, exact commuting unipotent Dehn-twist logs $N_1, N_2$ (**Schmid boundary corner rank `2 / 2`**), exact $\mathfrak{su}(3,3)_{\mathrm{NS}}$ **`finrank ℚ = 35 / 35`**, and a **zero-auxiliary pure cyclic $C_{20}$-cover** ($g(C/C_{20}) = 2$, balanced $\{5, 5, 15, 15\}$, $C_5$-part 100% étale).
   - **`2.S_5^-`** ($D = 2$, $K = \mathbb{Q}(\sqrt{-2})$, $h_K = 1$, $\mathrm{RAM} = [2, 5]$, $N = 5$, $\dim = 2$ — *brand-new Hilbert-90 descent family*): $-\det(H_{\mathrm{par}}) = \frac{520083158203125}{16384} = 511885 \cdot \left(\frac{31875}{128}\right)^2 \notin \mathrm{Nm}(K^\times)$, exact commuting unipotent logs $N_1, N_2$ (**Schmid boundary corner rank `2 / 2`**), exact $\mathfrak{su}(3,3)_{\mathrm{NS}}$ **`finrank ℚ = 35 / 35`**, and **zero-auxiliary 100%-étale $H_{40} = C_5 \rtimes C_8$** ($[2.S_5^- : H_{40}] = 6 = \dim V_6$, zero $\mathrm{FS}=-1$).
   - **`G_{96} = C_{24} \rtimes C_2^2`** ($D = 6$, $h_K = 2$, $\mathrm{RAM} = [2, 3]$, $N = 6$): $-\det(H_{\mathrm{par}}) = 12490596679680 = 5 \cdot 1580544^2 \notin \mathrm{Nm}(K^\times)$, rank-2 unipotent $N_1$, **true non-torsion infinite-order Carlson translations** ($L_1 = I_2, \mathrm{Bl} = I_2$, $\mathbb{Q}$-rank `4 / 4` certified in Lean, `6 / 8` full lattice $\implies$ **honest period-map rank $\ge 2$**), exact $\mathfrak{su}(3,3)_{\mathrm{NS}}$ **`finrank ℚ = 35 / 35`**, and zero-auxiliary balanced $\{8, 16\}$ $C_{24}$-cover.
   - **`G_{720}`** ($D = 15$, $h_K = 2$, $\mathrm{RAM} = [3, 5]$, $N = 6$): $-\det(H_{\mathrm{par}}) = 101250000 = 5 \cdot 4500^2 \notin \mathrm{Nm}(K^\times)$ (paired 6-tuple; and unpaired $750000 = 3 \cdot 500^2 \notin \mathrm{Nm}(K^\times)$), rank-2 unipotent $N_1$, **true non-torsion infinite-order Carlson translations** ($L_1 = I_2, \mathrm{Bl} = I_2$, $\mathbb{Q}$-rank `2 / 2` $\implies$ **honest period-map rank $\ge 2$**), exact $\mathfrak{su}(3,3)_{\mathrm{NS}}$ **`finrank ℚ = 35 / 35`**, and balanced $C_{30}$-cover.

2. **Mechanism A+ — Universal Cyclotomic Galois Vanishing Theorem (`cyclotomic_galois_vanishing_hodge_eq_bot`):**
   - Pure abstract linear-algebra proof on `PureHodgeStructure (2 * p)`: for **any** smooth projective variety (including **every** special Noether–Lefschetz / CM fiber!), if a $\mathbb{Q}$-endomorphism $g$ preserves $H^{p,p}$ under base change to $\mathbb{C}$ and acts on a $g$-stable subspace $W \le V_{\mathbb{Q}}$ annihilated by an irreducible $P \in \mathbb{Q}[X]$ (e.g., $\Phi_m$) with a root $\zeta \in \mathbb{C}$ whose $\zeta$-eigenspace satisfies $W_\zeta \cap H^{p,p} = \bot$, then **$W \cap \mathrm{Hdg}^p(V) = \bot$ unconditionally** (zero BDPP, zero K3-join).

3. **Four Brand-New Strictly Smooth 100%-Every-Smooth-Fiber CY4 Families (Including All Special NL / CM Fibers):**
   - **7D $X_{(2,5)} \subset \mathbb{P}^1 \times \mathbb{P}^4$** ($\mu_5^5$, $H^4_{\mathrm{prim}} = [1, 350, 1450, 350, 1]$, `KLRY`: $1452 = 44 + 8 + 1400$): all 15 coord/pair quotients literally rational ($\sim \mathbb{P}^4$, `1440/1450`), residual $\mathbb{Q}(\zeta_5)$ orbit `[1, 10, 10, 10, 1]` splits with $\min h^{2,2} = 0 \implies \mathrm{Hdg}^2 = 0$ on **every** smooth fiber (**zero BDPP, zero K3-join, zero singularities**).
   - **7D $X_{10} \subset \mathbb{P}(1^5, 5)$** (unique strictly smooth weighted CY4 hypersurface besides $X_6$, $H^4_{\mathrm{prim}} = [1, 976, 3951, 976, 1]$): `3651` smooth Fano coord reflections + `216` rational pair quotients + `24` age-$\frac{4}{10}$ quotients + `60` Galois-vanishing $\mathbb{Q}(\zeta_{10})$ orbits ($\min h^{2,2} = 0$).
   - **4D $X_{(6,6)} \subset \mathbb{P}(1^4, 2, 3, 3)$** ($H^4_{\mathrm{prim}} = [1, 280, 1167, 280, 1]$): `1143` smooth Fano coord reflections + `24` conic-bundle pair quotients, residual Orbit 0 = `[1, 4, 0, 4, 1]` ($h^{2,2}_{\mathrm{uncov}} = 0$, **zero BDPP, zero singularities**).
   - **4D $X_{(4,4)} \subset \mathbb{P}(1^6, 2)$** ($H^4_{\mathrm{prim}} = [1, 235, 987, 235, 1]$): `897` smooth Fano coord reflections + `90` quartic-double-solid fibration pair quotients, residual Orbit 0 = `[1, 4, 0, 4, 1]` ($h^{2,2}_{\mathrm{uncov}} = 0$, **zero BDPP, zero singularities**).
   - Plus exact KLRY verification across all **6 smooth product CY4s** and all **7 smooth Grassmannian CY4 complete intersections**, and 241/720 crepant-resolved weighted CY4s ($d \le 42$) audited in Python.

4. **1D $X_{(3,4)}^{S_8}(\lambda) \subset \mathbb{P}^6$ Unique $\mathrm{O}(7, \mathbb{Q})$ Polarization $Q$ (`x34_s8_unique_polarization_Q_ldlt_det_and_signature_5_2`):**
   - Exact $7 \times 7$ symmetric integer polarization $Q$ invariant under all 10/10 rational monodromy generators ($\dim(\mathrm{Sym}^2)^G = 1$, all local monodromies 100% semisimple with zero MUM points), explicit unit lower-triangular congruence $Q_{\mathbb{Q}} = L \cdot \mathrm{diag}(D) \cdot L^T$ with $\det(L) = 1$,
     $$\det(Q) = 7{,}142{,}567{,}040{,}000{,}000 = 2^{13} \cdot 3^{13} \cdot 5^7 \cdot 7 \neq 0,$$
     and exact Sylvester signature **$(5, 2)$** (`5` positive, `2` negative pivots: `[1, -3480, 4635/29, -454320/103, 507465/631, 144288/1253, 5250/167]`), matching Hodge–Riemann on `[1, 1, 3, 1, 1]` identically.

5. **Three Brand-New Positive-Square Primitive Algebraic Surface Lattices (`phase71C_three_new_positive_square_surface_lattices`):**
   - **$X_{(2,5)} \subset \mathbb{P}^6$** ($\mathbb{Z}_2^3$, 8 smooth planes): $Z_{\mathrm{all}}^2 = 64$, **$Z_{\mathrm{alt}}^2 = +256 > 0$**, $Z_{\mathrm{alt}} \cdot H^2 = 0$, **`finrank ℚ = 8 / 8`**.
   - **$X_{(2,3,3)} \subset \mathbb{P}^7$** ($\mathbb{Z}_2^4$, 16 smooth cubics): $Z_{\mathrm{all}}^2 = 144$, **$Z_{\mathrm{alt}}^2 = +912 > 0$**, $Z_{\mathrm{alt}} \cdot H^2 = 0$, **`finrank ℚ = 16 / 16`**.
   - **$X_{(2,2,2,3)} \subset \mathbb{P}^8$** ($\mathbb{Z}_2^4 + z$, 16 smooth cubics): $Z_{\mathrm{all}}^2 = 96$, **$Z_{\mathrm{alt}}^2 = +864 > 0$**, $Z_{\mathrm{alt}} \cdot H^2 = 0$, **`finrank ℚ = 12 / 16`**.
   - Complemented by exact char-0 $F^1$-saturation certificates verified in Python (`X_{(2,5)}` 8D $32/32$ at order $\le 3$; `X_{(2,3,3)}` 4D $25/25$ at order $\le 4$; `X_{(2,2,2,3)}` 19D $85/85$ at order $\le 3$).

---

## 2. Lean 4 Theorem Map & Kernel Axiom Audit

All 10 public theorems in [`NonSplitWeilSixfoldsAndCyclotomicCY4Closure.lean`](../HodgeConjecture/Research/NonSplitWeilSixfoldsAndCyclotomicCY4Closure.lean) are verified in [`Tests/AxiomCheck.lean`](../Tests/AxiomCheck.lean) and wired into `TEST 47` of [`Tests/SanityTests.lean`](../Tests/SanityTests.lean):

| Theorem | Mathematical Content | Axioms |
| :--- | :--- | :--- |
| `nonsplit_weil_sixfold_four_fields_not_quadNorm` | Infinite descent: $-\det(H_{\mathrm{par}}) \notin \mathrm{Nm}(K^\times)$ for all 4 non-split Weil sixfold families ($D \in \{5, 2, 6, 15\}$) | `[propext, Classical.choice, Quot.sound]` |
| `det_ne_zero_of_kronecker` | Base-$2^{24}$ carry-free Kronecker-GMP universal right-inverse $\implies \det \neq 0$, bijectivity & `finrank ℚ = n` | `[propext, Classical.choice, Quot.sound]` |
| `c20_c4_d5_schmid_corner_and_zero_aux_c20_closure` | $C_{20}\rtimes C_4$ ($D=5$): commuting $N_1, N_2$ (`rk 2/2`), zero-aux $C_{20}$ ($g=2$), $\mathfrak{su}(3,3)_{\mathrm{NS}}$ `35/35` | `[propext, Classical.choice, Quot.sound]` |
| `s5m_d2_schmid_corner_and_etale_h40_closure` | $2.S_5^-$ ($D=2$): commuting $N_1, N_2$ (`rk 2/2`), 100%-étale $H_{40}=C_5\rtimes C_8$, $\mathfrak{su}(3,3)_{\mathrm{NS}}$ `35/35` | `[propext, Classical.choice, Quot.sound]` |
| `g96_d6_and_g720_d15_sixfold_su33_and_carlson_rank_two_closure` | $G_{96}$ ($D=6$) & $G_{720}$ ($D=15$): $N_1^2=0$, non-torsion Carlson translations (`4/4` & `2/2`), $\mathfrak{su}(3,3)_{\mathrm{NS}}$ `35/35` | `[propext, Classical.choice, Quot.sound]` |
| `cyclotomic_galois_vanishing_hodge_eq_bot` | Abstract Mechanism A+: irreducible $P \in \mathbb{Q}[X]$ + $W_\zeta \cap H^{p,p} = \bot \implies W \cap \mathrm{Hdg}^p(V) = \bot$ on **every** fiber | `[propext, Classical.choice, Quot.sound]` |
| `phase71C_four_strictly_smooth_every_fiber_cy4_families` | KLRY, moduli dims, quotient sums & Galois $\min h^{2,2}=0$ for 4 smooth CY4s + 6 product + 7 Grassmannian CY4s | *(none — pure kernel)* |
| `x34_s8_unique_polarization_Q_ldlt_det_and_signature_5_2` | Exact $7\times 7$ $Q = L \cdot \mathrm{diag}(D) \cdot L^T$, $\det(L)=1$, $\det(Q) = 2^{13}\cdot 3^{13}\cdot 5^7\cdot 7$, signature $(5,2)$ | `[propext, Classical.choice, Quot.sound]` |
| `phase71C_three_new_positive_square_surface_lattices` | Walsh–Hadamard spectral closures: $X_{(2,5)}$ (`+256`, `rk 8`), $X_{(2,3,3)}$ (`+912`, `rk 16`), $X_{(2,2,2,3)}$ (`+864`, `rk 12`) | `[propext, Classical.choice, Quot.sound]` |
| `phase71_nonsplit_weil_sixfolds_and_cyclotomic_cy4_master_synthesis` | Master synthesis bundling all Phase 71-A & 71-C closures (`TEST 47`) | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Referee Transparency — Formalized Core vs. Classical External Bridges

- **100% Formally Proved in Lean 4 Kernel:** All five non-norm infinite descents, Kronecker-GMP carry-free right-inverse lifting, all four $35\times 35$ $\mathfrak{su}(3,3)_{\mathrm{NS}}$ rank certificates, commuting unipotent nilpotency and linear independence of $N_1, N_2$, non-torsion Carlson translation rank (`4/4` on $G_{96}$, `2/2` on $G_{720}$), the abstract Cyclotomic Galois Vanishing theorem `cyclotomic_galois_vanishing_hodge_eq_bot` on `PureHodgeStructure (2 * p)`, all KLRY & Galois-orbit tables, the exact $7\times 7$ $LDL^T$ congruence and Sylvester signature $(5,2)$ of $Q$ on $X_{(3,4)}^{S_8}$, and all three Walsh–Hadamard surface-lattice intersection/rank theorems.
- **Classical External Bridges (Cited, Not Re-Formalized):**
  1. **Weil Sixfolds:** Moonen–Zarhin / Schoen cycle-product non-vanishing on balanced cyclic/étale covers, Schmid Several-Variable Nilpotent Orbit Theorem (relating commuting unipotent logs / Carlson extensions to period-map rank), and André/Deligne monodromy-to-Mumford–Tate density for $\mathfrak{su}(3,3)_{\mathrm{NS}}$ (yielding Hodge-generic non-split Weil sixfold families of dimension $2$ for $C_{20}\rtimes C_4$ and $2.S_5^-$, and honestly $\ge 2$ for $G_{96}$ and $G_{720}$).
  2. **CY4 Families:** Conte–Murre (1978), Kollár–Miyaoka–Mori (1992), Graber–Harris–Starr (2003) for rational / conic-bundle / Fano-fibration uniruled quotients (**zero BDPP** on $X_{(2,5)} \subset \mathbb{P}^1\times\mathbb{P}^4$, $X_{(6,6)} \subset \mathbb{P}(1^4,2,3,3)$, and $X_{(4,4)} \subset \mathbb{P}(1^6,2)$); Nakayama (2004) Negativity Lemma + BDPP (2013) only for the 3 codim-2 age-$\frac{4}{10}$ quotients (`24/3951`) on $X_{10} \subset \mathbb{P}(1^5,5)$.
  3. **Special NL Fibers on $X_{(3,4)}^{S_8}$:** Exact order-7 Picard–Fuchs reconstruction (`5+1` 60-bit primes CRT) and 75-digit analytic continuation of all 10 monodromy matrices in Python; finiteness of 0-dimensional atypical NL points on $\mathbb{P}^1_\lambda$ remains conditional on Zilber–Pink/Klingler (Baldi–Klingler–Ullmo 2024 is unconditional only for positive-dimensional atypical Hodge loci).
