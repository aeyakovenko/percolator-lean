import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceStart

/-! What a failed call does, and the list of all promises about the opcodes that call Core. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

/-- A failed call, to any opcode, changes no account. -/
def FailedCallChangesNothing : Prop :=
  ∀ c pid ms sg ix cpi, insCpiOk c pid ms sg ix cpi = false → (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-- Every proved promise about the opcodes that call Core, and about a failed call to any opcode. -/
@[irreducible] def InsuranceCpiPromises : Prop :=
  Deposit.Promises ∧ Request.Promises ∧ Cancel.Promises ∧ Forfeit.Promises ∧ FailedCallChangesNothing ∧
  WithdrawCashOnlyAndBounds ∧ WithdrawRejectsInvalidCall ∧ WithdrawLive ∧ DelayedExitLive ∧
  DispatchRejectsUnknownOpcode ∧ InsOwnedTypedGenesis ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧
  EarningStartsNow ∧
  WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧ WithdrawLiveNV ∧ DelayedExitLiveNV ∧
  DispatchRejectsUnknownOpcodeNV ∧ InsOwnedTypedGenesisNV ∧ ShareLedgerGenesisNV ∧ OwnerOnlyReceiptFrameNV ∧
  EarningStartsNowNV

end Percolator.Insurance.Audit
