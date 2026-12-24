import Percolator.Audit.ChecksInside
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaCrankHandler
import Percolator.Oracles.Proofs.EwmaSettleHandler

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.EwmaOracle Percolator.Oracle Percolator.OracleAdapter

private theorem ewmaInit : ChecksInside EwmaOracle.init := by
  have shape : EwmaOracle.init = bySecondByte [((0 : UInt8), initOraclePlain), (1, initOracleSettle)]
      Err.invalidInstructionData Err.invalidInstructionData := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [Oracles.Proofs.EwmaInit.plain_eq]
    exact .exactly _ _ (.signed _ _ _ _ fun signer _ => Oracles.Proofs.EwmaInit.plainBounded signer)
  · rw [Oracles.Proofs.EwmaInit.settle_eq]
    exact .exactly _ _ (.signed _ _ _ _ fun signer _ => Oracles.Proofs.EwmaInit.settleBounded signer)

private theorem ewmaCrank : ChecksInside handleCrank := by
  open Oracles.Proofs.EwmaCrankHandler in
  have shape : handleCrank = bySecondByte
      [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
       (FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)]
      Err.invalidInstructionData OErr.badFeedFormat := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · have run : crankCustom = Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.custom_bounded now
  · have run : crankPyth = Handler.entryTimed (fun now => crank (pythRead now.unixTime) now.slot)
        Handler.getClockNow PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .timed _ _ fun now => Oracles.Proofs.EwmaCrankHandler.pyth_bounded _ _
  · have run : crankChainlink = Handler.entry (crank chainlinkRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.chainlink_bounded now
  · have run : crankSwitchboard = Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.switchboard_bounded now
  · have run : crankSettling = Handler.entry (crank settlingRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.settling_bounded now

private theorem ewmaSettle : ChecksInside handleTriggerSettle := by
  have shape : handleTriggerSettle = bySecondByte
      [(FEED_CUSTOM, settleCustom), (FEED_PYTH_V2, settlePyth), (FEED_CHAINLINK, settleChainlink),
       (FEED_SWITCHBOARD, settleSwitchboard)] Err.invalidInstructionData OErr.badFeedFormat := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have run : settleCustom = Handler.entry (settle settleCustomRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaSettleHandler.custom_bounded now
  · have run : settlePyth = Handler.entryTimed (fun now => settle (settlePythRead now.unixTime) now.slot)
        Handler.getClockNow PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .timed _ _ fun now => Oracles.Proofs.EwmaSettleHandler.pyth_bounded _ _
  · have run : settleChainlink = Handler.entry (settle settleChainlinkRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaSettleHandler.chainlink_bounded now
  · have run : settleSwitchboard = Handler.entry (settle settleSwitchboardRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaSettleHandler.switchboard_bounded now

theorem ewmaOracleChecksInside : EwmaOracleChecksInside := by
  have table : EwmaOracle.dispatch = CheckedDispatch.dispatchRows
      [((0 : UInt8), EwmaOracle.init), (1, handleCrank), (2, handleTriggerSettle)] PErr.invalidInstruction := rfl
  unfold EwmaOracleChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ewmaInit
  · exact ewmaCrank
  · exact ewmaSettle

end Percolator
