# Security & Formal-Soundness Policy

## Scope

In a machine-checked formal verification repository targeting a Clay Mathematics Institute
Millennium Prize problem, **security** covers two equally critical surfaces:

1. **Software & Supply-Chain Security:** Malicious code, Trojan Source / BiDi Unicode attacks
   (CVE-2021-42574), unauthorized executable binaries, Lean 4 metaprogramming / FFI code
   execution (`@[extern]`, `@[implemented_by]`, `unsafe`, `IO.Process`, `native_decide`),
   compromised Python/C++ verification scripts, Docker build tampering, or GitHub Actions
   workflow injection.
2. **Mathematical & Kernel Soundness Integrity:** Any flaw, vacuity, hidden hypothesis,
   non-standard axiom, or unsound bridge in:
   - [`HodgeConjecture/Statement/ClayHodgeConjecture.lean`](HodgeConjecture/Statement/ClayHodgeConjecture.lean)
   - [`Tests/SolutionHarness.lean`](Tests/SolutionHarness.lean)
   - [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean)
   - Any theorem in `HodgeConjecture/` that inadvertently weakens a definition or allows a
     vacuous proof.

## Automated Defenses Enforced on Every PR

- **Zero-Trust CI Permissions:** All GitHub Actions workflows enforce least-privilege
  `permissions` (`contents: read` for PR verification) and `persist-credentials: false` on
  checkout, with no `pull_request_target` execution of untrusted PR code.
- **Static Vulnerability Analysis:** GitHub **CodeQL** scans Python, C++, and GitHub Actions
  workflows on every push, PR, and weekly schedule.
- **Automated Source & Trojan-Source Audit (`scripts/verify_all.py --mode audit`):**
  Every PR is automatically checked for:
  - `0 sorry`, `0 admit`, `0 custom axiom`, `0 opaque` across all Lean 4 files;
  - `0` Lean 4 code-execution/soundness escapes (`native_decide`, `unsafe`, `@[extern]`,
    `@[implemented_by]`, `@[csimp]`, `IO.Process`);
  - `0` Trojan Source Unicode BiDi override control characters across all source, script,
    and workflow files;
  - `0` committed binary executables (`.exe`, `.dll`, `.so`, `.dylib`, `.bat`, `.jar`, etc.);
  - `0` local-machine path leaks and `100%` valid relative documentation links.
- **Mandatory Maintainer Review (`CODEOWNERS`):** Changes to the statement, test harness,
  toolchain, scripts, Dockerfiles, and `.github/` workflows require explicit maintainer approval.

## Reporting a Vulnerability or Soundness Issue

- **Security / Supply-Chain Issues:** Please use **GitHub Private Vulnerability Reporting**
  (*Security -> Advisories -> Report a vulnerability*) on
  `https://github.com/ahmetozer27/HodgeConjecture` rather than opening a public issue.
- **Mathematical Soundness / Anti-Vacuity Findings:** Open a structured issue using the
  **Mathematical / Formalization Audit Finding** template, including the exact file, line
  numbers, and minimal Lean 4 reproducer.

We aim to acknowledge reports within 72 hours and verify fixes transparently in the git history.
