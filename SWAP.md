# Swapping a module to its declared handlers

The order that worked for Incentives. Do it on its own branch, on top of the branch that has the new handlers.

1. Make `<Module>.lean` a thin `dispatch` and `entrypoint` over the new table, in the same namespace.
2. Certify it before anything else: the module's `build` line in `scripts/build-and-test.sh`, run alone. Note the ELF
   size and SHA-256, and compare the compute units of the main operations with the old program.
3. `TypedCertified<Module>`: rows, `reject_from`, fallback error, size, SHA. The same size and SHA in
   `TypedCertifiedIndex`; the error and the row count in `PromiseCertifiedForward`. A certified theorem must speak of
   the run, not be a closed sentence.
4. Protected spec files keep their names, as corollaries of the new sentences. Diff the declared names, `story_theorem`
   included. A name goes only with the sentence that says the same of the real program; the others go to the lead.
   Arithmetic over functions that nothing runs gets "arithmetic only", and no `INVARIANTS.md` row rests on it.
5. Read every opcode literal again (`CompanionNonCpiOp`, per-op `CoreRely`, the `Prog` tables). Old numbers still
   type-check.
6. Keep a Lean witness: one reached history in which the main operation is allowed and succeeds.
7. Delete the old handlers, layouts, helpers and proofs in the same push. Then search for what only the old program
   used, and delete it, until the list is empty apart from names that protected files keep:

   ```bash
   python3 -I scripts/swap_leftovers.py origin/main   # declarations that only the deleted files used
   python3 -I scripts/check_orphans.py                # files nothing imports, and imports of deleted files
   grep -rnwi 'old program\|old handler\|hand-written\|changed on purpose' Percolator svm-runner/src *.md
   ```

   What the grep finds is rewritten to say what the program does, not how it differs from the one before. Then build the
   direct dependents and `PromiseMasterIndex`.
8. Port the `svm-runner` tests. Each old assertion is the same behaviour, an intended difference, or an operation that
   is gone. Anything else is a finding. A script that uses the old Abi suite loses it: say so.
9. Docs: sizes and rows in `README.md`, `PROOFS.md`, `INVARIANTS.md`, the module's `AUDIT.md`, `OPS.md`, and the "not
   deployed" docstrings.
10. After every pin move, certify again: the size and SHA change.
