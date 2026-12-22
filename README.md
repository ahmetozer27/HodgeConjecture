# HodgeConjecture — A Machine-Checked Lean 4 Formalization of the Clay Millennium Hodge Conjecture

![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.0--rc1-blue)
![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.37.0--rc1%20(unmodified)-informational)
![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Custom Axioms](https://img.shields.io/badge/custom%20axioms-0-brightgreen)
![Verified Files](https://img.shields.io/badge/Lean%20files-86%20(147%2C432%20LOC)-teal)
![License](https://img.shields.io/badge/License-Apache--2.0-orange)

> **Scope & Epistemic Notice:** This repository is **not** a proof (nor a disproof) of the Clay
> Mathematics Institute Millennium Prize Hodge Conjecture. It is a complete, machine-checked
> **Lean 4 + Mathlib4** formalization of the **official zero-free-field Clay statement**
> (`ClayMillenniumHodgeConjecture`) together with the full complex-analytic, Kähler harmonic,
> Fourier–Sobolev elliptic Hodge, multiplicative de Rham–singular, rational Poincaré duality,
> resolution-free local-cohomology Thom cycle-class, unconditional Hard Lefschetz & Hodge–Riemann
> polarization, functorial Gysin pushforward, and global Coniveau-1 / Phantom-Hodge-Class duality
> infrastructure required to state and investigate it from first principles—verified across
> **86 Lean 4 source files (147,432 lines of code, 2,809 proved theorems and lemmas)** with
> **zero `sorry`**, **zero custom axioms**, **zero legacy wrappers**, and **zero local patches to
> Mathlib4**.

---

## Table of Contents

1. [What Is the Hodge Conjecture? (The Clay Millennium Prize Problem)](#1-what-is-the-hodge-conjecture-the-clay-millennium-prize-problem)
2. [Official Zero-Free-Field Statement (`ClayMillenniumHodgeConjecture`)](#2-official-zero-free-field-statement-claymillenniumhodgeconjecture)
3. [Formalization Pipeline & Repository Architecture](#3-formalization-pipeline--repository-architecture)
4. [Formalized Mathematical Milestones & Key Theorems](#4-formalized-mathematical-milestones--key-theorems)
5. [Technical Reports & Academic Documentation (`reports/`)](#5-technical-reports--academic-documentation-reports)
6. [Verification, Anti-Vacuity, and Red-Team Audit (`AUDIT_REPORT.md`)](#6-verification-anti-vacuity-and-red-team-audit-audit_reportmd)
7. [Installation, Build, and Audit Commands](#7-installation-build-and-audit-commands)
8. [Author, Architecture, Citation & License](#8-author-architecture-citation--license)

---

## 1. What Is the Hodge Conjecture? (The Clay Millennium Prize Problem)

<p align="center">
  <img src="assets/hodge_torus_3d.gif" alt="Animated 3D Complex Torus Visualizing the Hodge Conjecture" width="860" />
</p>

<p align="center">
  <em>Animated 3D visualization of a complex torus $X(\mathbb{C})$ with topological basis cycles ($\gamma_1, \gamma_2$), a closed rational $(2,3)$ algebraic cycle $Z \subset X$, and an elliptic harmonic $(p, p)$-form wave.</em><br/>
  <strong>Interactive 3D Explorer</strong> (drag to rotate, scroll to zoom, adjust $(m, n)$ winding, or toggle the non-projective Kähler $\sqrt{2}$ obstruction): open <a href="docs/hodge_torus_3d.html"><code>docs/hodge_torus_3d.html</code></a> in any modern browser (zero external dependencies).
</p>

Named by the **Clay Mathematics Institute (2000)** as one of the seven **Millennium Prize Problems** (each carrying a \$1,000,000 prize), the **Hodge Conjecture** (W. V. D. Hodge, 1950; P. Deligne, 2000) sits at the intersection of **algebraic geometry**, **differential topology**, and **complex harmonic analysis**.

### Intuitive Picture: Building Topological Shapes from Polynomials

A **smooth complex projective algebraic variety** $X \subset \mathbb{CP}^N$ is a geometric shape defined as the common zero set of homogeneous polynomial equations with no singular points (no cusps, sharp corners, or self-intersections).

- **The Torus Intuition ($d = 1$):** Even in complex dimension $1$, a smooth cubic polynomial equation in $\mathbb{CP}^2$ (an elliptic curve $E(\mathbb{C}) \cong \mathbb{C}/\Lambda$) is topologically a **2-dimensional torus (donut)**, as illustrated above. Its global topology is captured by its fundamental "holes"—the meridian loop $\gamma_1$ and longitude loop $\gamma_2$—while algebraic subvarieties (and rational-slope curves on higher complex tori / abelian varieties) trace closed rational cycles inside it.
- **Higher Dimensions ($d \ge 2$):** In higher dimensions, topology tracks multi-dimensional "holes" via rational singular cohomology groups $H^{2p}(X(\mathbb{C}), \mathbb{Q})$. Because $X(\mathbb{C})$ is a compact Kähler manifold, **Hodge's Theorem** decomposes its complexified cohomology into harmonic $(r, s)$-bidegree pieces:

$$H^{2p}(X(\mathbb{C}), \mathbb{C}) = \bigoplus_{r + s = 2p} H^{r, s}(X), \qquad \overline{H^{r, s}(X)} = H^{s, r}(X).$$

- **Algebraic Cycles and Their Shadows:** Every irreducible closed algebraic subvariety $Z \subseteq X$ of complex codimension $p$ (cut out locally by $p$ polynomial equations) determines a cohomology class $[Z] = \mathrm{cl}_p([Z]) \in H^{2p}(X(\mathbb{C}), \mathbb{Q})$. By complex geometry, this class always lands inside the central $(p, p)$-piece $H^{p, p}(X)$. Extending linearly to formal $\mathbb{Q}$-linear combinations of codimension-$p$ subvarieties $Z^p(X)_{\mathbb{Q}}$ produces the **cycle class map**:

$$\mathrm{cl}_p : Z^p(X)_{\mathbb{Q}} \longrightarrow \mathrm{Hdg}^p(X) := H^{2p}(X(\mathbb{C}), \mathbb{Q}) \cap H^{p, p}(X).$$

### The Open Conjecture and Its Sharp Mathematical Boundaries

> **The Hodge Conjecture:** For every smooth complex projective algebraic variety $X$ and every integer $p \ge 0$, the cycle class map $\mathrm{cl}_p : Z^p(X)_{\mathbb{Q}} \to \mathrm{Hdg}^p(X)$ is **surjective**—every rational Hodge class is a rational linear combination of classes of algebraic subvarieties.

Why has this question resisted proof (or disproof) for over 75 years?

1. **Known Low-Dimensional Cases:** The conjecture holds unconditionally for $p = d$ and connected $p = 0$ (proved in `ConiveauReductionEquiv.lean`), for $p = 1$ by the **Lefschetz $(1,1)$ Theorem** (1924), and for $p = d - 1$ via Hard Lefschetz—hence for **all smooth projective varieties of dimension $d \le 3$**. The frontier begins at **fourfolds ($d \ge 4$) and intermediate codimension $2 \le p \le d - 2$** (formally proved in `clay_counterexample_must_have_dim_ge_four`).
2. **Rational Coefficients ($\mathbb{Q}$) Are Essential:** Replacing $\mathbb{Q}$ by $\mathbb{Z}$ makes the statement **false**—both for torsion classes (Atiyah–Hirzebruch, 1962) and non-torsion classes on smooth projective threefolds (Kollár, 1992).
3. **Projectivity Is Essential:** Dropping projectivity to allow general compact Kähler manifolds makes the statement **false**—on generic non-projective complex tori (analogous to the non-closing irrational $\sqrt{2}$-slope mode in [`docs/hodge_torus_3d.html`](docs/hodge_torus_3d.html)), Hodge classes exist that cannot even be generated by Chern classes of coherent analytic sheaves (Zucker, 1977; Voisin, 2002).

---

## 2. Official Zero-Free-Field Statement (`ClayMillenniumHodgeConjecture`)

The **sole official Millennium Prize target** of this repository is defined in
[`HodgeConjecture/Statement/ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean).
It quantifies **solely** over an arbitrary smooth complex projective algebraic scheme
$X \to \mathrm{Spec}\,\mathbb{C}$ of complex dimension $d$ (`[SmoothOfRelativeDimension d toSpecC]`,
`[IsProjectiveOverSpecC toSpecC]`), with **zero free structure fields**:

```lean
def SatisfiesClayHodgeConjectureAt {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Prop :=
  ∀ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
      p).hodgeClasses,
    ∃ z : RationalCodimCycle X p,
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z = α

def SatisfiesClayHodgeConjecture {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] : Prop :=
  ∀ p : ℕ, SatisfiesClayHodgeConjectureAt d toSpecC p

def ClayMillenniumHodgeConjecture : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
    SatisfiesClayHodgeConjecture d toSpecC
```

### Mathematical Translation & Elimination of Interface Traps

In faithful correspondence with Deligne's (2000) Clay Mathematics Institute problem formulation,
neither the analytic topology on $X(\mathbb{C})$, nor the pure $\mathbb{Q}$-Hodge decomposition
$H^{2p}_{\mathrm{sing}}(X(\mathbb{C}), \mathbb{C}) = \bigoplus_{r+s=2p} H^{r,s}(X)$, nor the
rational cycle class map $\mathrm{cl}_p : Z^p(X)_{\mathbb{Q}} \to H^{2p}_{\mathrm{sing}}(X(\mathbb{C}), \mathbb{Q})$
is supplied as a user-chosen structure field. Every piece is constructed unconditionally from first
principles:

- **Genuine Projectivity & Canonical Analytic Topology:** `IsProjectiveOverSpecC toSpecC` requires
  a closed immersion $X \hookrightarrow \mathbb{P}^N_{\mathbb{C}} = \mathrm{Proj}(\mathbb{C}[X_0, \dots, X_N])$
  over $\mathrm{Spec}\,\mathbb{C}$. The analytic topology on `ComplexPoints toSpecC` is induced from
  $\mathbb{C}\mathbb{P}^N$, proved independent of the projective embedding
  (`canonicalAnalyticTopology_eq`), and proved never discrete for $d \ge 1$
  (`not_discreteTopology_of_smooth_projective`).
- **Canonical Pure & Polarized $\mathbb{Q}$-Hodge Structure:**
  `smoothProjective_canonicalPureHodgeStructureEven` and
  `smoothProjective_canonicalPolarizedHodgeStructure` are constructed from the holomorphic complex
  manifold atlas extracted via `SmoothOfRelativeDimension`, the induced Fubini–Study Kähler metric,
  global $C^\infty$ Kähler identities ($\Delta_d = 2\Delta_{\bar{\partial}}$), Fourier–Sobolev
  elliptic regularity and Fredholm Hodge decomposition (`CompactEllipticHodge.lean`), universal
  Hessian convex-ball good-cover de Rham–singular isomorphism (`ProjectiveGoodCover.lean`),
  Kähler-metric independence (`DeRhamCupProduct.lean`), and global Hard Lefschetz / Weil primitive
  $\star$-formula / Hodge–Riemann polarization (`CanonicalHardLefschetz.lean`).
- **Resolution-Free Canonical Cycle Class Map (`smoothProjective_canonicalCycleClassMap`):**
  Constructed directly over $\mathbb{Q}$ without assuming Hironaka's resolution of singularities:
  holomorphic submanifold charts on $Z_{\mathrm{reg}}(\mathbb{C})$ (`SubvarietySmoothLocus.lean`),
  glued local-cohomology $\mathbb{Q}$-Thom classes and singular-locus excision of $Z_{\mathrm{sing}}(\mathbb{C})$
  of complex codimension $\ge p + 1$ (`LocalCohomologyThomClass.lean`), compactly supported Thom
  pairing (`FiniteUnionPoincareDuality.lean`, `CompactSupportThomPairing.lean`), Wirtinger volume
  finiteness and smooth tubular Lelong–Stokes cutoffs (`SubvarietyVolumeAndCutoff.lean`), and global
  Hodge $(p, p)$-type, universal non-vanishing $\mathrm{cl}_p([Z]) \neq 0$, exact top-degree
  calibration with Mathlib's `AlgebraicCycle.degree` (`CanonicalCycleClassMap.lean`), and closed-immersion
  Gysin pushforward compatibility $\mathrm{cl}_p(i_* z) = i_*(\mathrm{cl}_{p-c}(z))$
  (`ConiveauReductionEquiv.lean`).

---

## 3. Formalization Pipeline & Repository Architecture

### End-to-End Dependency Pipeline

```mermaid
flowchart TD
    F["Foundations/<br/>Pure & Polarized ℚ-Hodge Structures · Semisimplicity · Linear Kähler 𝔰𝔩₂<br/>(5 files · 1,838 LOC)"]
    C["Cycles/<br/>Codim-p Cycles · Proj Projectivity · Canonical X(ℂ) · Singular Base<br/>(4 files · 3,909 LOC)"]
    M["Cohomology/ (Manifold, Kähler & Elliptic PDEs)<br/>Complex Atlas · C^∞ Forms · Stokes · Δ_d = 2Δ_{∂̄} · Sobolev H^s · Elliptic Hodge"]
    D["Cohomology/ (Comparison, Duality & Hard Lefschetz)<br/>Alexander–Whitney Cup · Hopf–Chern c₁(𝒪(1)) · Good Covers · ℚ-PD · Hard Lefschetz & Polarization"]
    T["Cohomology/ (Thom Classes, cl_p & Coniveau)<br/>Z_reg Charts · Singular Excision · Compact Thom Pairing · Wirtinger Cutoff · cl_p · Gysin & Coniveau-1"]
    S["Statement/ClayHodgeConjecture.lean<br/>SOLE OFFICIAL TARGET: ClayMillenniumHodgeConjecture<br/>Unconditional Spec ℂ & ∀ N ℙ^N_ℂ (635 LOC)"]
    V["Anti-Vacuity, Red-Team & Verification<br/>CanonicalExamples (ℙ¹, ℙ²) · FermatQuarticNonCollapse (K3) · Tests/ (806 #print axioms)"]
    R["Research/<br/>Zero-Free-Field Research Lab: Phantom-Class Duality · Obstructions · Weil 4/6-folds · K3×K3 / Kuga–Satake · IVHS<br/>(38 files · 11,645 LOC)"]

    F --> C
    C --> M
    C --> D
    M --> D
    M --> T
    D --> T
    T --> S
    S --> V
    F --> R
    S --> R
    D --> R
```

### Directory Overview & Verified Codebase Metrics

| Directory | Files | Lines of Lean 4 | Role |
| :--- | ---: | ---: | :--- |
| [`HodgeConjecture/Foundations/`](HodgeConjecture/Foundations/) | 5 | 1,838 | Pure $\mathbb{Q}$-Hodge structures (`PureHodgeStructure`), Hodge filtration $F^p$, $\mathrm{Hdg}^p(V)$, Tate structures $\mathbb{Q}(-p)$, polarizations & semisimplicity (`exists_hodge_complement`), `HodgeOperations`, `AlmostComplexStructure`, and linear Kähler $\mathfrak{sl}_2$ triples bridged to Mathlib's `IsSl2Triple`. |
| [`HodgeConjecture/Cycles/`](HodgeConjecture/Cycles/) | 4 | 3,909 | Arbitrary-codimension rational algebraic cycles $Z^p(X)_{\mathbb{Q}}$, projective embeddings into $\mathbb{P}^N_{\mathbb{C}} = \mathrm{Proj}(\mathbb{C}[X_0,\dots,X_N])$, embedding-independent canonical analytic space $X(\mathbb{C})$, Mathlib `singularHomologyFunctor` base, and `AlgebraicCycle.degree` / $\mathrm{Spec}\,\mathbb{C}$ basepoint utilities. |
| [`HodgeConjecture/Cohomology/`](HodgeConjecture/Cohomology/) | 33 | 126,495 | Holomorphic complex manifold atlas on every smooth projective $X(\mathbb{C})$, global $C^\infty$ forms, $(p,q)$-bidegree & Dolbeault operators (`DolbeaultKahlerPackage`), Stokes integration, Hodge star $\star$ (bridged to Mathlib `exteriorPower.hodgeStar`), global Kähler identities ($\Delta_d = 2\Delta_{\bar{\partial}}$), Fourier–Sobolev elliptic regularity & Fredholm Hodge decomposition, Alexander–Whitney cup product & Hopf–Chern $c_1(\mathcal{O}(1))$, Hessian convex-ball good covers, multiplicative de Rham–singular ring isomorphism, rational fundamental class $[X(\mathbb{C})]$ & Poincaré duality, resolution-free local-cohomology Thom classes & canonical $\mathrm{cl}_p$, unconditional Hard Lefschetz & Hodge–Riemann polarization (`CanonicalHardLefschetz`), functorial Gysin pushforward & Coniveau-1 equivalence (`ConiveauReductionEquiv`), $\mathbb{P}^1/\mathbb{P}^2$ vacuity checks, and Fermat quartic K3 non-collapse. |
| [`HodgeConjecture/Statement/`](HodgeConjecture/Statement/) | 1 | 635 | **Sole official Millennium Prize statement:** [`ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean) (`ClayMillenniumHodgeConjecture`, `SatisfiesClayHodgeConjecture`, zero-free-field conditional Lefschetz $(1,1)$ & $\dim \le 3$ / $d \ge 4$ narrowing, and unconditional proofs for $\mathrm{Spec}\,\mathbb{C}$ and all $\mathbb{P}^N_{\mathbb{C}}$). |
| [`HodgeConjecture/Research/`](HodgeConjecture/Research/) | 38 | 11,645 | Zero-free-field research laboratory: Phantom-Hodge-Class Poincaré duality equivalence (`ConiveauVanishingDuality.lean`), classical obstructions (Kollár integral failure, non-projective Kähler torus `CompactKahlerModel`, Grothendieck / Griffiths normal functions), Weil-type abelian fourfolds & sixfolds (norm-1 symplectic Cayley isometry), K3×K3 & doubled Kuga–Satake Cayley–Spin algebra, fourfold IVHS & Hodge locus codimension bounds, and `ClayHodgeDefect` quotients. |
| [`Tests/`](Tests/) | 3 | 2,794 | Zero-free-field regression suite (`SanityTests.lean`), official verification gate (`SolutionHarness.lean`), and exhaustive 806-entry kernel `#print axioms` verification (`AxiomCheck.lean`). |
| Root (`HodgeConjecture.lean`, `Tests.lean`) | 2 | 116 | Public library and test entry points. |
| [`reports/`](reports/README.md) | 4 MD | — | Long-form academic technical reports, formal-verification audit studies, research program synthesis, and archive for future manuscripts/proof drafts. |
| [`docs/`](docs/ARCHITECTURE.md) | 2 MD + 1 HTML | — | Full module dependency DAG ([`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)), core bibliography ([`docs/LITERATURE.md`](docs/LITERATURE.md)), and interactive 3D torus explorer ([`docs/hodge_torus_3d.html`](docs/hodge_torus_3d.html)). |
| [`assets/`](assets/) | 1 GIF | — | 3D animated complex torus visualization ([`assets/hodge_torus_3d.gif`](assets/hodge_torus_3d.gif)) rendered for README exposition. |
| **Total Audited Lean Baseline** | **86** | **147,432** | **1,051 `theorem` · 1,758 `lemma` · 1,126 `def`/`abbrev` · 85 `structure`/`class` · 91 `instance` (4,111 decls)** |

---

## 4. Formalized Mathematical Milestones & Key Theorems

| Mathematical Milestone | Key Lean 4 Declarations | Source Module |
| :--- | :--- | :--- |
| **Polarized Hodge Semisimplicity** | `PolarizedHodgeStructure.exists_hodge_complement` | [`Foundations/PolarizedHodge.lean`](HodgeConjecture/Foundations/PolarizedHodge.lean) |
| **Canonical Analytification & Non-Discreteness** | `canonicalAnalyticTopology_eq`, `not_discreteTopology_of_smooth_projective` | [`Cycles/ProjectiveAnalytification.lean`](HodgeConjecture/Cycles/ProjectiveAnalytification.lean) |
| **Universal Smooth Projective Complex Atlas** | `smoothProjectiveIsManifold`, `complexPoints_holomorphicMap_of_hom` | [`Cohomology/SmoothProjectiveManifold.lean`](HodgeConjecture/Cohomology/SmoothProjectiveManifold.lean) |
| **Hodge Star Bridge & Global Stokes Adjoints** | `altHodgeStar_eq_mathlib_exteriorPower_hodgeStar`, `formL2Inner_extDeriv_left` | [`Cohomology/HodgeStarAndHarmonics.lean`](HodgeConjecture/Cohomology/HodgeStarAndHarmonics.lean) |
| **Global $C^\infty$ Kähler Identities ($\Delta_d = 2\Delta_{\bar{\partial}}$)** | `cinf_kahler_identity_dbar_succ`, `cinfLaplacianDeRham_eq_two_dbar`, `isInternal_cinfHarmonicBidegree` | [`Cohomology/CInfKahlerHarmonics.lean`](HodgeConjecture/Cohomology/CInfKahlerHarmonics.lean) |
| **Euclidean Fourier–Sobolev Elliptic Regularity** | `sobolev_embedding_contDiff`, `rellich_kondrachov_compact`, `local_garding_inequality`, `interior_elliptic_regularity_infty` | [`Cohomology/EuclideanSobolevElliptic.lean`](HodgeConjecture/Cohomology/EuclideanSobolevElliptic.lean) |
| **Compact Elliptic Hodge Decomposition & Canonical Pure $\mathbb{Q}$-Hodge Structure** | `cinfHodge_orthogonal_decomposition`, `cinfHarmonicDeRhamEquiv`, `smoothProjective_canonicalPureHodgeStructure` | [`Cohomology/CompactEllipticHodge.lean`](HodgeConjecture/Cohomology/CompactEllipticHodge.lean) |
| **Hessian Good Covers & Universal de Rham Iso** | `exists_goodCover_smoothProjective`, `smoothProjective_deRhamIso`, `smoothProjective_rationalSingularCohomology_finite` | [`Cohomology/ProjectiveGoodCover.lean`](HodgeConjecture/Cohomology/ProjectiveGoodCover.lean), [`FiniteCohomologyAndPoincare.lean`](HodgeConjecture/Cohomology/FiniteCohomologyAndPoincare.lean) |
| **Multiplicative Ring Iso, $[\omega_{\mathrm{FS}}] = \pi c_1(\mathcal{O}(1))$, Metric Independence** | `smoothProjective_deRhamIso_wedge_eq_cup`, `projSpace_deRham_fubiniStudy_eq_pi_mul_chern`, `canonicalHodgePieceOfCInfHarmonics_eq_of_metrics` | [`Cohomology/DeRhamCupProduct.lean`](HodgeConjecture/Cohomology/DeRhamCupProduct.lean) |
| **Rational Fundamental Class & Full Poincaré Duality** | `smoothProjective_canonicalTraceTop`, `smoothProjective_fundamentalClass`, `smoothProjective_rationalPoincareDuality`, `smoothProjective_betti_symmetry` | [`Cohomology/RationalFundamentalClass.lean`](HodgeConjecture/Cohomology/RationalFundamentalClass.lean) |
| **Resolution-Free Canonical Cycle Class Map $\mathrm{cl}_p$** | `irreducibleCycleClass_pairing_eq_integral`, `smoothProjective_canonicalCycleClassMap_mem_hodgeClasses`, `irreducibleCycleClass_ne_zero`, `smoothProjective_canonicalTraceTop_cycleClassMap` | [`Cohomology/CanonicalCycleClassMap.lean`](HodgeConjecture/Cohomology/CanonicalCycleClassMap.lean) |
| **Unconditional Hard Lefschetz, Hodge–Riemann Polarization & Semisimplicity** | `smoothProjective_hardLefschetz_bijective`, `cinfHodgeStar_primitive`, `smoothProjective_canonicalPolarizedHodgeStructure`, `smoothProjective_hodgeStructure_semisimple` | [`Cohomology/CanonicalHardLefschetz.lean`](HodgeConjecture/Cohomology/CanonicalHardLefschetz.lean) |
| **Gysin Pushforward, Boundary Codimensions ($p = 0, d$) & Global Coniveau-1 Reduction** | `smoothProjective_gysinPushforward_irreducibleCycleClass`, `satisfiesClayHodgeConjectureAt_dim`, `satisfiesClayHodgeConjectureAt_zero_of_connected`, `clayMillennium_iff_zariskiConiveauOne_and_base` | [`Cohomology/ConiveauReductionEquiv.lean`](HodgeConjecture/Cohomology/ConiveauReductionEquiv.lean) |
| **Phantom-Hodge-Class Duality Equivalence** | `hodgeClasses_poincarePairing_nondegenerate`, `mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses`, `smoothGysinConiveauOne_iff_no_phantom_hodgeClasses`, `clayMillennium_of_no_phantom_hodgeClasses` | [`Research/ConiveauVanishingDuality.lean`](HodgeConjecture/Research/ConiveauVanishingDuality.lean) |
| **Unconditional Clay Hodge for $\mathrm{Spec}\,\mathbb{C}$ & All $\mathbb{P}^N_{\mathbb{C}}$** | `satisfiesClayHodgeConjecture_specComplex`, `satisfiesClayHodgeConjecture_projSpace`, `projSpace_rationalSingularCohomology_finrank` | [`Statement/ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean) |
| **Fermat Quartic K3 Hodge Non-Collapse** | `instSmoothFermatQuartic`, `fermatHolomorphicTwoForm_mem_harmonic`, `fermatQuartic_hodgePiece_2_0_ne_bot`, `canonicalHodgePieceEven_not_collapsed_to_diagonal` | [`Cohomology/FermatQuarticNonCollapse.lean`](HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean) |
| **Zero-Free-Field Lefschetz $(1,1)$ & $d \ge 4$ Narrowing** | `clay_lefschetz_one_one_of_exponential_sequence`, `clayHodgeConjecture_of_dim_le_three`, `clay_counterexample_must_have_dim_ge_four` | [`Statement/ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean) |

---

## 5. Technical Reports & Academic Documentation (`reports/`)

Extended technical reports, verification studies, and future mathematical papers or proof/counterexample drafts are maintained in **[`reports/`](reports/README.md)**:

| Report | Description |
| :--- | :--- |
| **[`reports/01_FORMALIZATION_ARCHITECTURE_REPORT.md`](reports/01_FORMALIZATION_ARCHITECTURE_REPORT.md)** | Monograph-style architectural and mathematical report detailing all eight layers of the 147,432-line zero-free-field formalization pipeline (including Hard Lefschetz / Hodge–Riemann polarization and Gysin / Coniveau-1 reduction) and exact boundaries between proved infrastructure and open problems. |
| **[`reports/02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md`](reports/02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md)** | Formal-verification and anti-vacuity study addressing a 6-class formalization threat model, 806-entry kernel axiom audit, $\mathbb{P}^1_{\mathbb{C}}/\mathbb{P}^2_{\mathbb{C}}$ calibrations, Fermat quartic K3 non-collapse proofs, and referee reproducibility protocol. |
| **[`reports/03_RESEARCH_PROGRAM_AND_OBSTRUCTIONS.md`](reports/03_RESEARCH_PROGRAM_AND_OBSTRUCTIONS.md)** | Comprehensive synthesis of the 38 zero-free-field research modules (`HodgeConjecture/Research/`), classical obstruction walls, Phantom-Hodge-Class Poincaré duality, Weil 4/6-folds, K3×K3 / doubled Kuga–Satake Cayley–Spin algebra, and active Phase 26+ directions. |
| **[`AUDIT_REPORT.md`](AUDIT_REPORT.md)** | Raw verbatim audit transcript: exact zero-free-field Lean source excerpts, `scripts/audit_sorries.ps1` logs, `#print axioms` outputs, Mathlib4 git hash verification, and build transcripts. |

Additional reference documentation: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) and
[`docs/LITERATURE.md`](docs/LITERATURE.md).

---

## 6. Verification, Anti-Vacuity, and Red-Team Audit (`AUDIT_REPORT.md`)

Full raw source excerpts, build logs, Mathlib integrity checks, and kernel `#print axioms` traces
are archived verbatim in **[`AUDIT_REPORT.md`](AUDIT_REPORT.md)** and analyzed in
[`reports/02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md`](reports/02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md).

Summary of verified guarantees across the 86-file zero-free-field baseline:

- **Zero `sorry` / Zero Custom Axioms / Zero `opaque`:** `scripts/audit_sorries.ps1` scans all
  **86 Lean 4 files** and reports **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, and
  **0 `opaque`** declarations. Strict `weak.linter.mathlibStandardSet = true` and
  `relaxedAutoImplicit = false` are enforced project-wide in [`lakefile.toml`](lakefile.toml).
- **Minimal Standard Lean Kernel Footprint:** All **806** `#print axioms` checks in
  [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) depend exclusively on Lean 4's three standard
  axioms: `[propext, Classical.choice, Quot.sound]` (802 declarations, plus 4 pure kernel
  computations depending on no axioms).
- **Unmodified Upstream Mathlib4:** Verified against stock `leanprover-community/mathlib4`
  `v4.37.0-rc1` (commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`) with clean `git status` and
  zero local patches.
- **Anti-Vacuity Calibrations ($\mathbb{P}^1_{\mathbb{C}}$ & $\mathbb{P}^2_{\mathbb{C}}$):**
  Verified directly on the zero-free-field canonical API in
  [`HodgeConjecture/Cohomology/CanonicalExamples.lean`](HodgeConjecture/Cohomology/CanonicalExamples.lean):
  - `projSpace1_finrank_H2`: $\dim_{\mathbb{Q}} H^2_{\mathrm{sing}}(\mathbb{CP}^1, \mathbb{Q}) = 1$.
  - `projSpace1_pointCycle_traceTop` & `projSpace1_pointCycle_cycleClassMap_ne_zero`: the point
    cycle $[\mathrm{pt}] \in Z^1(\mathbb{P}^1_{\mathbb{C}})_{\mathbb{Q}}$ satisfies
    $\operatorname{traceTop}(\mathrm{cl}_1([\mathrm{pt}])) = 1$ and $\mathrm{cl}_1([\mathrm{pt}]) \neq 0$
    (and `projSpace1_anyPoint_cycleClassMap_ne_zero` holds for every point $x \in \mathbb{P}^1_{\mathbb{C}}(\mathbb{C})$).
  - `projSpace2_finrank_even` & `projSpace2_cycleClassMap_ne_zero`: $\dim_{\mathbb{Q}} H^{2p}(\mathbb{CP}^2, \mathbb{Q}) = 1$
    and $\mathrm{cl}_p \neq 0$ for all $p \in \{0, 1, 2\}$.
  - `satisfiesClayHodgeConjecture_projSpace`: unconditional proof of `SatisfiesClayHodgeConjecture`
    for every complex projective space $\mathbb{P}^N_{\mathbb{C}}$ ($N \in \mathbb{N}$).
- **Red-Team Non-Collapse Verification (Fermat Quartic K3 Surface):** Verified in
  [`HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean`](HodgeConjecture/Cohomology/FermatQuarticNonCollapse.lean):
  - `exists_canonicalCycleClassMap_ne_zero`: $\exists X, d, p,\ \mathrm{cl}_p \neq 0$ on the
    zero-free-field canonical cycle class map.
  - On the smooth projective Fermat quartic K3 surface
    $S = V(X_0^4 + X_1^4 + X_2^4 + X_3^4) \subset \mathbb{P}^3_{\mathbb{C}}$ (`instSmoothFermatQuartic`),
    constructs the explicit Poincaré residue holomorphic $(2,0)$-form $\Omega_S$, proves it is
    harmonic (`fermatHolomorphicTwoForm_mem_harmonic`) and nonzero at $[1 : e^{i\pi/4} : 0 : 0]$,
    and establishes:
    - `fermatQuartic_hodgePiece_2_0_ne_bot`: $H^{2,0}(S) \neq \bot$,
    - `fermatQuartic_hodgePiece_1_1_ne_bot`: $H^{1,1}(S) \neq \bot$,
    - `fermatQuartic_hodgePiece_0_2_ne_bot`: $H^{0,2}(S) \neq \bot$,
    - `canonicalHodgePieceEven_not_collapsed_to_diagonal`: proves the canonical Hodge decomposition
      does **not** degenerate onto the $(p, p)$-diagonal.
- **Official Verification Gate (`Tests/SolutionHarness.lean`):** Any future proof or
  counterexample must pass `verifyClayMillenniumSolution` or `not_clayMillennium_of_counterexample`
  directly on `ClayMillenniumHodgeConjecture`.

---

## 7. Installation, Build, and Audit Commands

### Prerequisites

- [Elan](https://github.com/leanprover/elan) managing the pinned Lean 4 toolchain
  `leanprover/lean4:v4.37.0-rc1` (specified in [`lean-toolchain`](lean-toolchain)).
- Prebuilt Mathlib4 `.olean` cache (strongly recommended before compiling):

```bash
lake exe cache get
```

### Building the Project

Several elliptic-PDE, Mayer–Vietoris, Hard Lefschetz, and local-cohomology Thom-pairing modules
exceed 5,000–12,000 lines of Lean 4. Use standard `lake build` (or target individual modules
incrementally on 16–32 GB workstations to minimize peak RAM usage):

```bash
lake build
```

To build a specific target or module incrementally:

```bash
lake build HodgeConjecture.Statement.ClayHodgeConjecture
lake build HodgeConjecture.Cohomology.FermatQuarticNonCollapse
lake build HodgeConjecture.Cohomology.CanonicalHardLefschetz
lake build HodgeConjecture.Research.ConiveauVanishingDuality
```

### Reproducible Verification & Kernel Axiom Audit

**Cross-platform (Linux / macOS / Windows):**

```bash
# Build main library and test suite
lake build HodgeConjecture Tests

# Verify all 806 kernel #print axioms reports against [propext, Classical.choice, Quot.sound]
lake env lean Tests/AxiomCheck.lean

# Confirm stock Mathlib4 integrity (expected commit: 31ce06eaadf4a200c0e1407c5f10953cf606b8f8)
git -C .lake/packages/mathlib rev-parse HEAD
git -C .lake/packages/mathlib status --short
```

**Windows (PowerShell automation scripts):**

```powershell
# Scan all Lean source files for sorry / admit / custom axiom / opaque
.\scripts\audit_sorries.ps1

# Full strict verification gate: build library + Tests + sorry/axiom scan + #print axioms check
# (Note: scripts/test.ps1 configures local Windows toolchain paths; adjust env vars if needed.)
.\scripts\check.ps1
```

---

## 8. Author, Architecture, Citation & License

### Author & Architecture

The formalization architecture, zero-free-field design, verification methodology, technical reports,
and ongoing development of **HodgeConjecture** are authored and directed by:

- **Ahmet Özer** — "Idiot, pauper, loner, misanthrope."

### Citation

If you reference this formalization, its elliptic Hodge / Hard Lefschetz / Thom cycle-class
infrastructure, or its verification reports in academic work, you may cite it as:

```bibtex
@software{ozer2026hodgeconjecture,
  author       = {{\"O}zer, Ahmet},
  title        = {{HodgeConjecture: A Machine-Checked Lean 4 Formalization of the Clay Millennium Hodge Conjecture}},
  year         = {2026},
  version      = {0.2.0},
  license      = {Apache-2.0},
  note         = {Lean 4 (v4.37.0-rc1) and Mathlib4 formalization of the official zero-free-field Clay Millennium statement (ClayMillenniumHodgeConjecture), elliptic Hodge decomposition, rational Poincare duality, resolution-free Thom cycle-class map, unconditional Hard Lefschetz and Hodge-Riemann polarization, and Coniveau-1 / Phantom-Hodge-Class duality; 86 files, 147,432 LOC, 0 sorry, 0 custom axioms}
}
```

### License

Released under the **Apache License 2.0** (`Copyright 2026 Ahmet Özer`). See [`LICENSE`](LICENSE)
for the complete license text.
