#!/usr/bin/env python3
"""
Cross-platform (macOS / Linux / Windows) verification, source-audit, and Lean 4 build driver
for the HodgeConjecture repository.

Modes:
  --mode verify   Run all portable Python + C++ mathematical verification suites under scripts/verification/
                  (sextic_426, g162_atypical_curves, core_barriers, dt4_hmf_and_g162_0d, irreducible_core_gates, g162_enriques_motive_and_core_walls, kappa4_benchmarks_and_pole1_k1). Auto-detects OpenMP on Linux/Windows/macOS
                  and falls back cleanly to single-threaded Apple Clang on macOS without Homebrew libomp.
  --mode audit    Run the Lean 4 sorry / admit / custom-axiom / opaque source scanner (exact cross-platform
                  equivalent of scripts/audit_sorries.ps1) plus report link and path-hygiene checks.
  --mode lean     Build `HodgeConjecture` and `Tests` with Lake, run the source audit, and execute
                  `lake env lean Tests/AxiomCheck.lean` verifying every theorem depends strictly on
                  `[propext, Classical.choice, Quot.sound]`.
  --mode all      Run `verify` + `audit` + `lean`.

Examples:
  python3 scripts/verify_all.py --mode verify
  python3 scripts/verify_all.py --mode audit --strict-no-sorry
  python3 scripts/verify_all.py --mode lean --strict-no-sorry
  python3 scripts/verify_all.py --mode all --strict-no-sorry
"""

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run_cmd(cmd, cwd=ROOT, capture=False):
    print(f"  $ {' '.join(str(c) for c in cmd)}", flush=True)
    if capture:
        res = subprocess.run(cmd, cwd=str(cwd), text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return res.returncode, res.stdout
    res = subprocess.run(cmd, cwd=str(cwd))
    return res.returncode, ""


def detect_cxx_compiler():
    """Return (compiler_path, extra_flags) working on macOS (Apple Clang or Homebrew GCC), Linux, and Windows."""
    system = platform.system()
    candidates = ["g++", "clang++", "c++"]
    if system == "Darwin":
        # Prefer Homebrew GCC if present (native -fopenmp), otherwise Apple clang++
        for ver in ("14", "13", "12"):
            candidates.insert(0, f"g++-{ver}")

    cxx = None
    for cand in candidates:
        found = shutil.which(cand)
        if found:
            cxx = found
            break
    if cxx is None:
        raise RuntimeError("No C++17 compiler (g++ / clang++) found on PATH.")

    # Probe OpenMP support cleanly on a tiny temporary snippet
    probe_src = "#ifdef _OPENMP\n#include <omp.h>\n#endif\nint main(){return 0;}\n"
    with tempfile.TemporaryDirectory(prefix="hodge_cxx_probe_") as td:
        src = Path(td) / "probe.cpp"
        out = Path(td) / ("probe.exe" if system == "Windows" else "probe")
        src.write_text(probe_src, encoding="utf-8")

        # 1. Standard -fopenmp (GCC on Linux/Windows/Homebrew macOS, Clang with libomp)
        r = subprocess.run([cxx, "-O3", "-std=c++17", "-fopenmp", str(src), "-o", str(out)],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if r.returncode == 0:
            return cxx, ["-O3", "-std=c++17", "-fopenmp"]

        # 2. macOS Apple Clang + Homebrew libomp (Apple Silicon /opt/homebrew or Intel /usr/local)
        if system == "Darwin":
            for prefix in ("/opt/homebrew/opt/libomp", "/usr/local/opt/libomp"):
                if Path(prefix).is_dir():
                    flags = ["-O3", "-std=c++17", "-Xpreprocessor", "-fopenmp",
                             f"-I{prefix}/include", f"-L{prefix}/lib", "-lomp"]
                    r2 = subprocess.run([cxx, *flags, str(src), "-o", str(out)],
                                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    if r2.returncode == 0:
                        return cxx, flags

        # 3. Clean single-threaded fallback (works out-of-the-box on macOS Apple Clang with zero Homebrew deps!)
        r3 = subprocess.run([cxx, "-O3", "-std=c++17", str(src), "-o", str(out)],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if r3.returncode == 0:
            print("  [note] OpenMP unavailable on this compiler; compiling C++ certifiers single-threaded.", flush=True)
            return cxx, ["-O3", "-std=c++17"]

    raise RuntimeError(f"Found C++ compiler {cxx}, but failed to compile a C++17 test program.")


def run_verify_suites(include_heavy_cpp=True):
    print("=" * 78)
    print(f"=== [VERIFY] Cross-Platform Mathematical Verification Suites ({platform.system()} / {platform.machine()}) ===")
    print("=" * 78, flush=True)
    t0 = time.time()
    py = sys.executable

    # 1. Python suites across all 7 verification folders
    py_jobs = [
        (ROOT / "scripts/verification/sextic_426", "src/verify_hensel_and_gate45.py"),
        (ROOT / "scripts/verification/g162_atypical_curves", "src/verify_c18_algebraic_proof.py"),
        (ROOT / "scripts/verification/g162_atypical_curves", "src/verify_chidden_structure.py"),
        (ROOT / "scripts/verification/core_barriers", "src/verify_positive_barriers.py"),
        (ROOT / "scripts/verification/core_barriers", "src/verify_negative_barriers.py"),
        (ROOT / "scripts/verification/dt4_hmf_and_g162_0d", "src/verify_dt4_and_orlov_hmf.py"),
        (ROOT / "scripts/verification/dt4_hmf_and_g162_0d", "src/verify_g162_k3_and_siegel_weil.py"),
        (ROOT / "scripts/verification/irreducible_core_gates", "src/verify_analytic_motivic_syntomic_gates.py"),
        (ROOT / "scripts/verification/irreducible_core_gates", "src/verify_p1_p2_positive_gates.py"),
        (ROOT / "scripts/verification/irreducible_core_gates", "src/verify_p3_p4_positive_gates.py"),
        (ROOT / "scripts/verification/irreducible_core_gates", "src/verify_n1_n2_n3_negative_gates.py"),
        (ROOT / "scripts/verification/g162_enriques_motive_and_core_walls", "src/verify_g162_enriques_fibration_and_14_primes.py"),
        (ROOT / "scripts/verification/g162_enriques_motive_and_core_walls", "src/verify_g162_symmetries_modular_and_padic_isotropy.py"),
        (ROOT / "scripts/verification/g162_enriques_motive_and_core_walls", "src/verify_universal_cdt_and_beyond_tannakian_24.py"),
        (ROOT / "scripts/verification/g162_enriques_motive_and_core_walls", "src/verify_positive_core_walls_k1_markman_pell.py"),
        (ROOT / "scripts/verification/kappa4_benchmarks_and_pole1_k1", "src/verify_pole1_k1_and_ym_gerbe_walls.py"),
        (ROOT / "scripts/verification/kappa4_benchmarks_and_pole1_k1", "src/verify_kappa4_so46_so48_benchmarks.py"),
    ]
    for cwd, script in py_jobs:
        print(f"\n--- Running {cwd.name}/{script} ---", flush=True)
        code, _ = run_cmd([py, script], cwd=cwd)
        if code != 0:
            raise RuntimeError(f"Verification script failed ({code}): {cwd / script}")

    # 2. C++ certifiers (compiled into a temporary directory so the repo stays clean)
    cxx, flags = detect_cxx_compiler()
    print(f"\n--- Detected C++ compiler: {cxx} {' '.join(flags)} ---", flush=True)
    ext = ".exe" if platform.system() == "Windows" else ""

    with tempfile.TemporaryDirectory(prefix="hodge_verify_bin_") as td:
        # 2a. G_{162} R^{25} smoothness certifier across all 27 D_{27}-characters
        r25_src = ROOT / "scripts/verification/g162_atypical_curves/src/verify_smoothness_r25.cpp"
        r25_bin = Path(td) / f"verify_smoothness_r25{ext}"
        print("\n--- Compiling & running g162_atypical_curves/src/verify_smoothness_r25.cpp ---", flush=True)
        code, _ = run_cmd([cxx, *flags, str(r25_src), "-o", str(r25_bin)])
        if code != 0:
            raise RuntimeError("Failed to compile verify_smoothness_r25.cpp")
        code, _ = run_cmd([str(r25_bin)], cwd=ROOT / "scripts/verification/g162_atypical_curves")
        if code != 0:
            raise RuntimeError("verify_smoothness_r25 failed")

        # 2b. Sextic c_NL = 426 exact F_p certifier (p = 53 and p = 59)
        if include_heavy_cpp:
            nl_src = ROOT / "scripts/verification/sextic_426/src/cert_nl_wf_omp.cpp"
            nl_bin = Path(td) / f"cert_nl_wf_omp{ext}"
            s426_dir = ROOT / "scripts/verification/sextic_426"
            print("\n--- Compiling & running sextic_426/src/cert_nl_wf_omp.cpp (p=53 & p=59) ---", flush=True)
            code, _ = run_cmd([cxx, *flags, str(nl_src), "-o", str(nl_bin)])
            if code != 0:
                raise RuntimeError("Failed to compile cert_nl_wf_omp.cpp")
            for tag, wit in [("426_p53_1", "witnesses/sextic_426_p53_1.txt"),
                             ("426_p59_3", "witnesses/sextic_426_p59_3.txt")]:
                code, out = run_cmd([str(nl_bin), tag, wit, "22", "mcomp", "0", "1"], cwd=s426_dir, capture=True)
                print(out.rstrip(), flush=True)
                if code != 0:
                    raise RuntimeError(f"cert_nl_wf_omp failed on {tag}")
                if "c_inter=426" not in out or "ker_wt=[0,0,0,0]" not in out or "Ob2(ker=0" not in out:
                    raise RuntimeError(f"cert_nl_wf_omp did not confirm c_inter=426 / ker_wt=[0,0,0,0] / Ob2=0 on {tag}")

    print(f"\n>>> [VERIFY] ALL VERIFICATION SUITES PASSED IN {time.time() - t0:.1f}s! <<<\n", flush=True)


def run_source_and_hygiene_audit(strict_no_sorry=True):
    print("=" * 78)
    print("=== [AUDIT] Lean 4 Source (sorry/axiom/opaque) & Repository Hygiene Audit ===")
    print("=" * 78, flush=True)

    lean_files = []
    for sub in ("HodgeConjecture", "Tests"):
        p = ROOT / sub
        if p.is_dir():
            lean_files.extend(sorted(p.rglob("*.lean")))
    for root_f in ("HodgeConjecture.lean", "Tests.lean"):
        p = ROOT / root_f
        if p.is_file():
            lean_files.append(p)

    sorry_re = re.compile(r"\b(sorry|admit)\b")
    decl_prefix = r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|local|scoped|noncomputable|unsafe|meta)\s+)*"
    axiom_re = re.compile(decl_prefix + r"axiom\b")
    opaque_re = re.compile(decl_prefix + r"opaque\b")
    escape_re = re.compile(r"\b(native_decide|unsafe)\b|@\[(?:extern|implemented_by|csimp)\b|IO\.Process")

    sorries, axioms, opaques, escapes = [], [], [], []
    for lf in lean_files:
        lines = lf.read_text(encoding="utf-8", errors="replace").splitlines()
        block_depth = 0
        for lineno, raw in enumerate(lines, 1):
            code_chars = []
            idx = 0
            n = len(raw)
            while idx < n:
                if block_depth == 0 and idx + 1 < n and raw[idx:idx + 2] == "--":
                    break
                if idx + 1 < n and raw[idx:idx + 2] == "/-":
                    block_depth += 1
                    idx += 2
                    continue
                if block_depth > 0 and idx + 1 < n and raw[idx:idx + 2] == "-/":
                    block_depth -= 1
                    idx += 2
                    continue
                if block_depth == 0:
                    code_chars.append(raw[idx])
                idx += 1
            code = "".join(code_chars)
            if not code.strip():
                continue
            rel = lf.relative_to(ROOT)
            if sorry_re.search(code):
                sorries.append(f"{rel}:{lineno}: {code.strip()}")
            if axiom_re.search(code):
                axioms.append(f"{rel}:{lineno}: {code.strip()}")
            if opaque_re.search(code):
                opaques.append(f"{rel}:{lineno}: {code.strip()}")
            if escape_re.search(code):
                escapes.append(f"{rel}:{lineno}: {code.strip()}")

    print(f"  Lean files scanned:       {len(lean_files)}")
    print(f"  Custom axioms found:      {len(axioms)}")
    print(f"  Opaque declarations:      {len(opaques)}")
    print(f"  Lean escapes/FFI found:   {len(escapes)}")
    print(f"  Sorries / admits found:   {len(sorries)}")
    for hit in axioms + opaques + escapes + sorries:
        print(f"    [HIT] {hit}")

    if axioms:
        raise RuntimeError("Audit failed: custom axioms are forbidden!")
    if opaques:
        raise RuntimeError("Audit failed: opaque declarations are forbidden!")
    if escapes:
        raise RuntimeError("Audit failed: native_decide / unsafe / @[extern] / @[implemented_by] / IO.Process are forbidden!")
    if strict_no_sorry and sorries:
        raise RuntimeError("Audit failed (--strict-no-sorry): sorry/admit detected!")

    # Supply-chain & Trojan Source (CVE-2021-42574 BiDi) + unexpected executable binary scan
    bidi_re = re.compile(r"[\u202a-\u202e\u2066-\u2069\u200e\u200f\u061c]")
    skip_dirs = {".git", ".lake", "__pycache__", ".pytest_cache", ".vscode", "build", "logs", "runs", "scratch", "python_tests"}
    text_exts = {".lean", ".py", ".cpp", ".hpp", ".h", ".c", ".yml", ".yaml", ".sh", ".ps1", ".toml", ".json", ".md", ".cff", ".txt", ".svg", ".html"}
    text_names = {"Makefile", "Dockerfile", "CODEOWNERS", "LICENSE", "NOTICE", ".gitattributes", ".gitignore", ".dockerignore"}
    banned_bin_exts = {".exe", ".dll", ".so", ".dylib", ".msi", ".bat", ".com", ".jar", ".pyc", ".whl"}
    bidi_hits, binary_hits = [], []
    scanned_sec_files = 0
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [d for d in dirnames if d not in skip_dirs]
        for fname in filenames:
            fp = Path(dirpath) / fname
            rel_s = str(fp.relative_to(ROOT))
            ext_l = fp.suffix.lower()
            if ext_l in banned_bin_exts:
                binary_hits.append(rel_s)
            if ext_l in text_exts or fname in text_names:
                scanned_sec_files += 1
                if bidi_re.search(fp.read_text(encoding="utf-8", errors="replace")):
                    bidi_hits.append(rel_s)

    print(f"  Security files scanned:   {scanned_sec_files}")
    print(f"  Trojan-Source BiDi hits:  {len(bidi_hits)}")
    print(f"  Banned binary hits:       {len(binary_hits)}")
    if bidi_hits:
        raise RuntimeError(f"Trojan-Source Unicode BiDi control characters detected in: {bidi_hits[:10]}")
    if binary_hits:
        raise RuntimeError(f"Unexpected executable/binary files detected in: {binary_hits[:10]}")

    # Report, README, and verification doc link + local-PC/scratch path leak audit
    leak_re = re.compile(r"(C:\\Users|C:/Users|D:\\Programlar|D:/Programlar|/scratch/|\\scratch\\)", re.I)
    # Match genuine markdown file links (containing '/' or a file extension), ignoring math like `A[x](w)`
    link_re = re.compile(r"(?<![A-Za-z0-9_\\])\[[^\]]+\]\(([^)\s]+)\)")
    img_re = re.compile(r'src="([^"]+)"')
    path_like_re = re.compile(r"(/|\.(md|lean|py|cpp|cu|txt|toml|json|yml|yaml|png|gif|svg|html|sh|ps1|cff)$)", re.I)
    md_files = (
        [p for p in (ROOT / "README.md", ROOT / "AUDIT_REPORT.md", ROOT / "CONTRIBUTING.md", ROOT / "SECURITY.md") if p.is_file()]
        + sorted((ROOT / "docs").glob("*.md"))
        + sorted((ROOT / "reports").glob("*.md"))
        + sorted((ROOT / "scripts/verification").rglob("README.md"))
    )
    # If inside a git repo, also require relative links to resolve to git-tracked files/dirs
    # so gitignored local files (e.g. logs/) can never mask broken links on GitHub or fresh clones.
    tracked_paths = None
    if (ROOT / ".git").exists() and shutil.which("git"):
        r_git = subprocess.run(["git", "-C", str(ROOT), "ls-files"], text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        if r_git.returncode == 0 and r_git.stdout.strip():
            tracked_paths = set()
            for rel_t in r_git.stdout.splitlines():
                tp = (ROOT / rel_t).resolve()
                tracked_paths.add(tp)
                for par in tp.parents:
                    if par == ROOT.parent:
                        break
                    tracked_paths.add(par)

    leaks = []
    bad_links = []
    total_links = 0
    for md in md_files:
        txt = md.read_text(encoding="utf-8", errors="replace")
        if leak_re.search(txt):
            leaks.append(str(md.relative_to(ROOT)))
        # Ensure no raw LaTeX $ appears inside HTML <p> blocks (breaks GFM/VS Code math rendering)
        for hb in re.findall(r"<p\b[^>]*>.*?</p>", txt, re.S):
            if "$" in hb:
                raise RuntimeError(f"Raw LaTeX inside HTML <p> block in {md.relative_to(ROOT)}")
        # Ensure no GitHub-banned MathJax macros like \operatorname appear in docs
        if re.search(r"\\operatorname\b", txt):
            raise RuntimeError(f"GitHub-disallowed \\operatorname macro found in {md.relative_to(ROOT)} (use \\mathrm instead)")
        # Strip math blocks/spans so formulas like `[Z](w)` are not parsed as markdown links
        txt_no_math = re.sub(r"\$\$.*?\$\$", "", txt, flags=re.S)
        txt_no_math = re.sub(r"\$[^$\n]+\$", "", txt_no_math)
        hrefs = link_re.findall(txt_no_math) + img_re.findall(txt_no_math)
        for href in hrefs:
            if href.startswith(("http://", "https://", "mailto:", "#")):
                continue
            target_part = href.split("#")[0]
            if not target_part or not path_like_re.search(target_part):
                continue
            total_links += 1
            dest = (md.parent / target_part).resolve()
            if not dest.exists() or (tracked_paths is not None and dest not in tracked_paths):
                bad_links.append(f"{md.relative_to(ROOT)} -> {href}")

    # Validate XML well-formedness of any SVG assets
    import xml.etree.ElementTree as ET
    for svg_f in sorted((ROOT / "assets").glob("*.svg")):
        ET.parse(svg_f)

    print(f"  Markdown docs checked:    {len(md_files)}")
    print(f"  Local-path leaks:         {len(leaks)}")
    print(f"  Relative links valid:     {total_links - len(bad_links)}/{total_links}")
    if leaks:
        raise RuntimeError(f"Local PC / scratch path leak detected in: {leaks}")
    if bad_links:
        raise RuntimeError(f"Broken relative markdown links detected: {bad_links[:10]}")

    print("\n>>> [AUDIT] SOURCE & REPOSITORY HYGIENE AUDIT PASSED 100%! <<<\n", flush=True)


def run_lean_kernel_check(strict_no_sorry=True):
    print("=" * 78)
    print("=== [LEAN] Full Lean 4 Build & Kernel Axiom Verification ===")
    print("=" * 78, flush=True)
    if shutil.which("lake") is None:
        raise RuntimeError("`lake` executable not found on PATH. Install elan / Lean 4 first.")

    for target in ("HodgeConjecture", "Tests"):
        print(f"\n--- Building Lean target: {target} ---", flush=True)
        code, _ = run_cmd(["lake", "build", target], cwd=ROOT)
        if code != 0:
            raise RuntimeError(f"lake build {target} failed (exit {code})")

    run_source_and_hygiene_audit(strict_no_sorry=strict_no_sorry)

    print("--- Verifying kernel axioms via Tests/AxiomCheck.lean ---", flush=True)
    code, out = run_cmd(["lake", "env", "lean", str(ROOT / "Tests/AxiomCheck.lean")], cwd=ROOT, capture=True)
    if code != 0:
        print(out, flush=True)
        raise RuntimeError(f"Tests/AxiomCheck.lean failed (exit {code})")

    matches = list(re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S))
    forbidden = []
    for m in matches:
        thm = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for ax in ax_list:
            if ax not in ALLOWED_AXIOMS:
                forbidden.append(f"{thm} -> disallowed axiom: {ax}")

    print(f"  Verified theorem axiom reports: {len(matches)}")
    if len(matches) == 0:
        raise RuntimeError("No `#print axioms` reports parsed from Tests/AxiomCheck.lean!")
    if forbidden:
        for hit in forbidden[:20]:
            print(f"  [FAIL] {hit}")
        raise RuntimeError(f"Kernel axiom check failed: {len(forbidden)} disallowed axiom(s)!")

    print(f"\n>>> [LEAN] ALL {len(matches)} KERNEL AXIOM CHECKS PASSED STRICTLY ON [propext, Classical.choice, Quot.sound]! <<<\n", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Cross-platform HodgeConjecture verification driver")
    parser.add_argument("--mode", choices=["verify", "audit", "lean", "all"], default="verify")
    parser.add_argument("--strict-no-sorry", action="store_true", default=True)
    parser.add_argument("--skip-heavy-cpp", action="store_true", help="Skip sextic_426 C++ certifier (~25s)")
    args = parser.parse_args()

    if args.mode in ("verify", "all"):
        run_verify_suites(include_heavy_cpp=not args.skip_heavy_cpp)
    if args.mode == "audit":
        run_source_and_hygiene_audit(strict_no_sorry=args.strict_no_sorry)
    if args.mode in ("lean", "all"):
        run_lean_kernel_check(strict_no_sorry=args.strict_no_sorry)


if __name__ == "__main__":
    main()
