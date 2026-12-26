# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the
[Apache License 2.0](LICENSE), “AS IS”, without warranty.

A cross-margin perpetuals engine written in Lean 4 and compiled to sBPF v3 with
[`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned at `21e3ec1997f6435fc78e1168d34cbedd9d8fc94d`).

**To audit the program and its promises, read [AUDIT.md](AUDIT.md).**

---

## Programs and bytes

The promises are proved about the Lean programs. `scripts/build-and-test.sh` compiles 11 programs with
`lean-svm build --certify`: for each compile the pinned compiler checks a certificate for what it emits. They are the 9
programs of [`programs.json`](programs.json), the test program `TestMatcher` and `noop.so`. `programs.json` pins the
size and SHA-256 of each of the 9, the compile reproduces them, and the script fails if one differs.

**There is at the moment no theorem in this repository that ties a promise to the bytes.** That is
[lean-svm#173](https://github.com/aeyakovenko/lean-svm/issues/173).

**Outside the model:** Agave's loader, interpreter and JIT, that the deployed bytes are these programs, that upgrade
authorities are removed, and what the issuer of a collateral mint may do.

---

## Quickstart

Uses the Lean toolchain in [`lean-toolchain`](lean-toolchain) and Rust/Cargo in [`svm-runner`](svm-runner). Run from
the repository root:

```bash
# Build all Lean programs & proofs
lake build --wfail Percolator

# The axioms of every declaration, and a proof for every sentence of the pages
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean

# Fresh independent kernel check of Percolator.Core.Proofs.Program via leanchecker
./scripts/check-kernel.sh

# Check module reachability, the lean-svm pin, and doc anchors
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py --no-build-dir
python3 -B scripts/check_docs.py

# Compile and --certify the 11 programs, then run the stories on LiteSVM
./scripts/build-and-test.sh

# Compare the compiled programs with programs.json
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

