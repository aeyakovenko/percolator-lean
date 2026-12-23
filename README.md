# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the
[Apache License 2.0](LICENSE), “AS IS”, without warranty.

A cross-margin perpetuals engine written in Lean 4 and compiled to sBPF v3 with
[`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned at `778d153400fc5831834402c8cf8d5abaf2f356be`).

**To audit the program and its promises, read [AUDIT.md](AUDIT.md).**

The other programs have their own guides: [Matchers](Percolator/Matchers/AUDIT.md),
[Insurance](Percolator/Insurance/AUDIT.md), [Governance](Percolator/Governance/AUDIT.md),
[Incentives](Percolator/Incentives/AUDIT.md), [Reward](Percolator/Reward/AUDIT.md),
[Oracles](Percolator/Oracles/AUDIT.md), [Vault](Percolator/Vault/AUDIT.md).

---

## Certification & TCB Boundary

Full detail: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary).

`scripts/build-and-test.sh` compiles all 13 ELF targets with `lean-svm build --certify`, and
[`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) pins the byte size and FIPS 180-4 SHA-256 digest
for all 12 certified targets (`Core`, `PercolatorVault`, `InsuranceModule`, `RewardModule`, `GovernanceModule`,
`IncentivesModule`, `OracleAdapter`, `OracleAmmMatcher`, `EwmaOracle`, `Matcher`, `LimitMatcher`, `EvilMatcher`),
checked by [`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L148) and
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L164).

- **What Layer 1 proves:** Given a `CheckedArtifact expectedElfSize expectedSha256Hex` (the environment-independent
  successor to `StrictElfArtifact`, or a `FullCursorReplayCertificate` / `FullReplayCertificate` plus source, input,
  and runtime obligations), every successful Lean `dispatch` run is matched by a non-trapping `ProgramMachine` run
  halting with code `0` in an agreeing state, unknown opcodes reject, and committed chain state matches Lean semantics.
- **What stays conditional (G6):** No concrete `CheckedArtifact` or replay certificate for a Percolator binary is
  constructed inside the Lean kernel — all 12 ELF bridges remain universally quantified over the artifact and runtime
  obligations.
- **Outside the model:** Agave's loader/JIT/syscalls, verifying deployed bytecode matches the pinned digests, removing
  upgrade authorities, and quote-mint issuer policies.

---

## Quickstart

Uses the Lean toolchain in [`lean-toolchain`](lean-toolchain) and Rust/Cargo in [`svm-runner`](svm-runner). Run from
the repository root:

```bash
# Build all Lean programs & proofs and run the hygiene / axiom audit
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Fresh independent kernel check of Percolator.Core.Check via leanchecker
./scripts/check-kernel.sh

# Check module reachability, certified ELF pins, and doc anchors
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py --no-build-dir
python3 -B scripts/check_docs.py

# Compile & --certify all 13 ELFs, run LiteSVM suites + Rust tests
./scripts/build-and-test.sh

# Verify built ELF digests against TypedCertifiedIndex pins
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

