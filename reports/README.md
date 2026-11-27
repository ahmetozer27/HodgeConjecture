# Technical Reports, Verification Studies, and Research Manuscripts

This directory archives long-form technical reports, formal-verification studies, obstruction syntheses, and future mathematical manuscripts or proof/counterexample drafts produced as part of the **HodgeConjecture** Lean 4 formalization and research program.

---

## Published Technical Reports

| Document | Focus & Contents |
| :--- | :--- |
| **[`01_FORMALIZATION_ARCHITECTURE_REPORT.md`](01_FORMALIZATION_ARCHITECTURE_REPORT.md)** | End-to-end architectural and mathematical monograph documenting the 8-layer, 147,432-line zero-free-field Lean 4 pipeline from Mathlib schemes (`SmoothOfRelativeDimension`, `IsProjectiveOverSpecC`) through global $C^\infty$ Kähler identities, Fourier–Sobolev elliptic Hodge theory, Hessian convex-ball good covers, rational Poincaré duality, resolution-free local-cohomology Thom cycle classes $\mathrm{cl}_p$, unconditional Hard Lefschetz & Hodge–Riemann polarization, and Gysin / Coniveau-1 reduction to `ClayMillenniumHodgeConjecture`. |
| **[`02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md`](02_AUDIT_AND_RED_TEAM_VERIFICATION_REPORT.md)** | Formal-verification and anti-vacuity study detailing the 6-class formalization threat model, 86-file / 806-entry kernel `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only), stock Mathlib4 integrity, $\mathbb{P}^1_{\mathbb{C}}/\mathbb{P}^2_{\mathbb{C}}$ vacuity calibrations, Fermat quartic K3 surface non-collapse ($H^{2,0}, H^{1,1}, H^{0,2} \neq \bot$), and independent referee reproducibility protocol. |
| **[`03_RESEARCH_PROGRAM_AND_OBSTRUCTIONS.md`](03_RESEARCH_PROGRAM_AND_OBSTRUCTIONS.md)** | Research synthesis of all 38 zero-free-field modules in `HodgeConjecture/Research/` (11,645 LOC): the Four-Wall Scientific Filter, Phantom-Hodge-Class Poincaré duality equivalence (`ConiveauVanishingDuality.lean`), Weil-type abelian fourfolds & sixfolds, K3×K3 & doubled Kuga–Satake Cayley–Spin algebra, fourfold IVHS & Hodge locus codimension bounds, `ClayHodgeDefect` invariants, and the active Phase 26+ roadmap. |

---

## Companion Primary Artifacts

- **Raw Verbatim Audit Transcript:** [`../AUDIT_REPORT.md`](../AUDIT_REPORT.md) — raw zero-free-field Lean source excerpts, `scripts/audit_sorries.ps1` output, `#print axioms` logs, Mathlib4 git hash (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`), and concrete build traces.
- **Module Dependency DAG & Mathlib Mapping:** [`../docs/ARCHITECTURE.md`](../docs/ARCHITECTURE.md)
- **Classical & Frontier Literature Bibliography:** [`../docs/LITERATURE.md`](../docs/LITERATURE.md)

---

## Future Manuscripts & Proof / Counterexample Drafts

Standalone LaTeX or Markdown manuscripts, formal-verification papers (e.g., ITP / CPP / JFR submissions), and any future proof or counterexample drafts targeting `ClayMillenniumHodgeConjecture` will be archived in this directory alongside their corresponding Lean 4 verification checkpoints.
