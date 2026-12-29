# Contributing to HodgeConjecture

Thank you for your interest in contributing to **HodgeConjecture** — a machine-checked Lean 4 +
Mathlib4 formalization and computational research suite for the Clay Millennium Hodge Conjecture.

Because this repository maintains strict formal-verification, mathematical-rigor, and
supply-chain security standards, all pull requests must adhere to the guidelines below.

---

## Core Invariants (Non-Negotiable)

1. **Zero `sorry`, Zero Custom Axioms, Zero `opaque`:**
   Every Lean 4 declaration merged into `main` must compile without `sorry`, `admit`, custom
   `axiom`, `opaque`, `native_decide`, `unsafe`, `@[extern]`, or `@[implemented_by]`.
   All theorems verified by [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) must depend
   **exclusively** on Lean 4's three standard axioms:
   `[propext, Classical.choice, Quot.sound]`.
2. **Unmodified Upstream Mathlib4:**
   Do not patch or vendor modified Mathlib4 files. Dependencies remain pinned via
   [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
3. **Zero-Free-Field Official Statement Integrity:**
   [`HodgeConjecture/Statement/ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean)
   and [`Tests/SolutionHarness.lean`](Tests/SolutionHarness.lean) are soundness-critical and
   protected by [`CODEOWNERS`](.github/CODEOWNERS). Changes require detailed mathematical
   justification and maintainer approval.
4. **Reproducible Cross-Platform Verification:**
   Computational proofs and obstruction reports under `reports/` and `scripts/verification/`
   must be 100% self-contained, portable across macOS / Linux / Windows (no hardcoded local
   drive paths or external scratch directories), and pass `python3 scripts/verify_all.py`.
5. **Security & Supply-Chain Hygiene:**
   - Never commit compiled binaries (`.exe`, `.dll`, `.so`, `.dylib`, `.pyc`, etc.).
   - Never introduce hidden BiDi Unicode characters, obfuscated scripts, or network calls
     inside verification suites.
   - Keep code, reports, and commit messages clear and reproducible.

---

## Local Development & Verification Workflow

```bash
# 1. Fetch prebuilt Mathlib4 .olean cache
lake exe cache get

# 2. Install lightweight Python dependencies for scripts/verification/
pip install -r requirements.txt

# 3. Run the fast source, security & link hygiene audit (runs in ~2s)
python3 scripts/verify_all.py --mode audit --strict-no-sorry

# 4. Run cross-platform Python + C++ verification suites
python3 scripts/verify_all.py --mode verify

# 5. Build affected Lean 4 modules (or the full library + axiom gate)
lake build HodgeConjecture.Statement.ClayHodgeConjecture
lake build HodgeConjecture Tests
lake env lean Tests/AxiomCheck.lean
```

---

## Submitting a Pull Request

1. Fork the repository and create a focused feature branch (`git checkout -b fix/...` or
   `git checkout -b feat/...`).
2. Keep PRs scoped to a single coherent mathematical improvement, bug fix, or documentation
   update.
3. Fill out every item in the [Pull Request Template](.github/PULL_REQUEST_TEMPLATE.md).
4. Ensure all CI checks (`Cross-Platform Verification & Hygiene CI` and `CodeQL Security Analysis`)
   pass cleanly before requesting review.

---

## License & Attribution

All contributions are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and
[`NOTICE`](NOTICE)). By submitting a pull request, you confirm that you have the right to
license your contribution under Apache-2.0.
