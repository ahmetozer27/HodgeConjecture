# Cross-platform Makefile (macOS / Linux / WSL / Git Bash)
PYTHON ?= python3

.PHONY: help verify verify-fast audit lean all docker-verify docker-lean

help:
	@echo "HodgeConjecture Cross-Platform Targets:"
	@echo "  make verify         Run all Python + C++ verification suites (sextic_426, g162, core_barriers)"
	@echo "  make verify-fast    Run Python suites + G162 R^{25} smoothness certifier (skips heavy C++ sextic_426)"
	@echo "  make audit          Run Lean 0-sorry/0-axiom/0-opaque source scan + report link/hygiene audit"
	@echo "  make lean           Build Lean 4 library & Tests + verify all kernel axioms (Tests/AxiomCheck.lean)"
	@echo "  make all            Run verify + audit + lean end-to-end"
	@echo "  make docker-verify  Build and run the lightweight Docker verification container"
	@echo "  make docker-lean    Build and run the full Lean 4 Docker verification container"

verify:
	$(PYTHON) scripts/verify_all.py --mode verify

verify-fast:
	$(PYTHON) scripts/verify_all.py --mode verify --skip-heavy-cpp

audit:
	$(PYTHON) scripts/verify_all.py --mode audit --strict-no-sorry

lean:
	$(PYTHON) scripts/verify_all.py --mode lean --strict-no-sorry

all:
	$(PYTHON) scripts/verify_all.py --mode all --strict-no-sorry

docker-verify:
	docker build --target verify -t hodge-conjecture:verify .
	docker run --rm hodge-conjecture:verify

docker-lean:
	docker build --target lean -t hodge-conjecture:lean .
	docker run --rm hodge-conjecture:lean
