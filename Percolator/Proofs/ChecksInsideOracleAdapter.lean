import Percolator.Audit.ChecksInside
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterRecordHandler
import Percolator.Oracles.Proofs.AdapterCrankPromises

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.Oracle Percolator.OracleAdapter
  Percolator.Oracles.Proofs.AdapterRecordHandler

private theorem adapterInit : ChecksInside Oracle.Adapter.init := by
  have shape : Oracle.Adapter.init = bySecondByte [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)]
      Err.invalidInstructionData Err.invalidInstructionData := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [Oracles.Proofs.AdapterInit.plain_eq]
    exact .exactly _ _ (.signed _ _ _ _ fun signer _ => Oracles.Proofs.AdapterInit.plainBounded signer)
  · rw [Oracles.Proofs.AdapterInit.quote_eq]
    exact .exactly _ _ (.signed _ _ _ _ fun signer _ => Oracles.Proofs.AdapterInit.quoteBounded signer)

private theorem adapterCrank : ChecksInside Oracle.crankAdapter := by
  have shape : Oracle.crankAdapter = Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [shape]
  exact .timed _ _ fun now => Oracles.Proofs.AdapterCrankPromises.bounded now.unixTime

private theorem record (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading)
    (bounded : ∀ time now, (recordHandler quote format read time now).toUpdateN.Bounded)
    (run : Ptr → SolanaM Unit)
    (shape : run = Handler.entryTimed (fun now => recordHandler quote format read now.unixTime now.slot)
      Handler.getClockNow PErr.aliasedAccounts) : ChecksInside run := by
  rw [shape]
  exact .timed _ _ fun now => bounded _ _

private theorem adapterRecord : ChecksInside Oracle.Adapter.record := by
  have shape : Oracle.Adapter.record = bySecondByte
      [((0 : UInt8), recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase), (3, recordSwitchboardBase),
       (4, recordCustomQuote), (5, recordPythQuote), (6, recordChainlinkQuote), (7, recordSwitchboardQuote)]
      Err.invalidInstructionData OErr.badFeedFormat := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact record _ _ _ customBase_bounded recordCustomBase (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ pythBase_bounded recordPythBase (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ chainlinkBase_bounded recordChainlinkBase (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ switchboardBase_bounded recordSwitchboardBase (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ customQuote_bounded recordCustomQuote (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ pythQuote_bounded recordPythQuote (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ chainlinkQuote_bounded recordChainlinkQuote (funext fun _ => DslEvent.verifiedBody_eq _ _)
  · exact record _ _ _ switchboardQuote_bounded recordSwitchboardQuote (funext fun _ => DslEvent.verifiedBody_eq _ _)

theorem oracleAdapterChecksInside : OracleAdapterChecksInside := by
  have table : Oracle.Adapter.dispatch = CheckedDispatch.dispatchRows
      [((0 : UInt8), Oracle.Adapter.init), (1, Oracle.crankAdapter), (2, Oracle.Adapter.record)]
      PErr.invalidInstruction := rfl
  unfold OracleAdapterChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact adapterInit
  · exact adapterCrank
  · exact adapterRecord

end Percolator
