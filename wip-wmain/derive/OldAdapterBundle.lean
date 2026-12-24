import Percolator.Oracles.Proofs.AdapterCrankReal
import Percolator.Oracles.Proofs.AdapterHistory
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterRecordWorks
import Percolator.Oracles.Proofs.AdapterRuns

/-!
`OracleAdapterPromises` (old `Oracles/Audit/OracleAdapter`), the bundle. Its parts:

- `AdapterInitAuthAndPin`, `AdapterInitRejectsBadAuthOrParams`: `OldRows.lean` of wsteps.
- the two crank rows: `OldAdapterCrank.lean`. `AdapterCrankGuardAndClamp` is weaker in one point (account 2 of
  the call may also have signed the transaction itself): `OldAdapterSigner.lean`.
- `AdapterUnknownOpRejects`: `old_unknown_op` below. Op 2 is `Record` now, so the refused bytes start at 3.
- the examples (`*NV`): `old_examples` below (the hybrid example uses a custom feed).
- that the instructions succeed, which the adapter pages did not say: `old_succeeds` below.
-/
set_option autoImplicit false

namespace WmainOldAdapterBundle
open LeanSVM LeanSVM.Verify Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Oracles.Audit

theorem old_unknown_op (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix) (unknown : ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) :
    ¬ RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls := by
  intro ran
  obtain ⟨some_, row⟩ :=
    Percolator.Oracles.Proofs.AdapterHistory.onlyThreeInstructions c c' ms sg ix pid calls bounds ran
  rcases unknown with empty | high
  · omega
  rcases row with ⟨is, -⟩ | ⟨is, -⟩ | ⟨is, -⟩
  all_goals
    rw [is] at high
    exact absurd high (by decide)

theorem old_examples : AdapterInit.Example ∧ AdapterCrankProgram.Example ∧ AdapterRecordProgram.Example ∧
    AdapterCrankProgram.RealExample :=
  ⟨Percolator.Oracles.Proofs.AdapterRuns.initExample, Percolator.Oracles.Proofs.AdapterRuns.crankExample,
    Percolator.Oracles.Proofs.AdapterRuns.recordExample,
    Percolator.Oracles.Proofs.AdapterCrankReal.realExample⟩

theorem old_succeeds : AdapterInit.Works ∧ AdapterRecordProgram.RecordWorks ∧ AdapterCrankProgram.Works ∧
    AdapterCrankProgram.SucceedsWithTheRealCore :=
  ⟨Percolator.Oracles.Proofs.AdapterInit.works, Percolator.Oracles.Proofs.AdapterRecordProgram.recordWorks,
    Percolator.Oracles.Proofs.AdapterCrankProgram.works,
    Percolator.Oracles.Proofs.AdapterCrankReal.succeedsWithTheRealCore⟩

end WmainOldAdapterBundle
