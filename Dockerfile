# Multi-stage reproducible verification Dockerfile (Linux / macOS Apple Silicon & Intel / Windows)
#
# Target 1 (lightweight, ~350 MB): Python + C++ verification suites + Lean source/hygiene audit
#   docker build --target verify -t hodge-conjecture:verify .
#   docker run --rm hodge-conjecture:verify
#
# Target 2 (full Lean 4 kernel build & axiom check): installs elan + Mathlib cache + verifies all theorems
#   docker build --target lean -t hodge-conjecture:lean .
#   docker run --rm hodge-conjecture:lean

# ==============================================================================
# Stage 1: Lightweight Mathematical Verification & Source-Audit Environment
# ==============================================================================
FROM python:3.12-slim AS verify

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1

RUN apt-get update && apt-get install -y --no-install-recommends \
      g++ \
      make \
      ca-certificates \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /workspace

COPY requirements.txt ./
RUN pip install --no-cache-dir -r requirements.txt

COPY README.md AUDIT_REPORT.md CONTRIBUTING.md SECURITY.md CITATION.cff LICENSE NOTICE ./
COPY HodgeConjecture.lean Tests.lean lean-toolchain lakefile.toml lake-manifest.json Makefile ./
COPY HodgeConjecture ./HodgeConjecture
COPY Tests ./Tests
COPY assets ./assets
COPY docs ./docs
COPY reports ./reports
COPY scripts ./scripts

CMD ["sh", "-c", "python3 scripts/verify_all.py --mode verify && python3 scripts/verify_all.py --mode audit --strict-no-sorry"]

# ==============================================================================
# Stage 2: Full Lean 4 + Mathlib4 Kernel Verification Environment
# ==============================================================================
FROM ubuntu:24.04 AS lean

ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

RUN apt-get update && apt-get install -y --no-install-recommends \
      curl \
      git \
      ca-certificates \
      python3 \
      python3-pip \
      g++ \
      make \
      zstd \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /workspace

COPY lean-toolchain ./
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain "$(cat lean-toolchain)" \
    && lean --version \
    && lake --version

COPY README.md AUDIT_REPORT.md CONTRIBUTING.md SECURITY.md CITATION.cff LICENSE NOTICE ./
COPY lakefile.toml lake-manifest.json HodgeConjecture.lean Tests.lean Makefile requirements.txt ./
COPY HodgeConjecture ./HodgeConjecture
COPY Tests ./Tests
COPY assets ./assets
COPY docs ./docs
COPY reports ./reports
COPY scripts ./scripts

RUN lake exe cache get

CMD ["python3", "scripts/verify_all.py", "--mode", "lean", "--strict-no-sorry"]
