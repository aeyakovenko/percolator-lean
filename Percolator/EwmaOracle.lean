/-
  Percolator.EwmaOracle
  Zero-Key Standalone Feed-Agnostic EWMA & Terminal-Resolution Oracle (`ewma_oracle.so`)
  for `percolator-lean` v2.

  Zero core ABI changes (`Percolator.Program` and `Percolator.OracleAdapter` are 100% untouched!).
  Zero persistent admin/owner/pause/upgrade keys from birth.
  Feed-agnostic: supports all standard feed kinds pinned at birth via `feedKind` / `settleFeedKind`
  (`0 = Custom`, `1 = Pyth PriceUpdateV2`, `2 = Chainlink OCR2`, `3 = Switchboard 128b`).

  Two birth-immutable modes (`EwoOff.mode`):
    - `MODE_AFTER_HOURS (0)`:
        * Live birth-pinned feed drives `markPrice` whenever fresh & within `maxConfBps`.
        * Whenever the live feed is stale or wide-conf (after-hours / weekend / outage),
          the EV≤0 `Market.premiumEwma` EWMA seamlessly takes over:
          `Δmark = floor(floor(curMark * premClamped / 10^6) * min(dt, decaySlots) / markHorizonSlots)`
          clamped inside `maxAllowed`, and hands back smoothly when the live feed resumes.
        * Never terminates (`Op 2 TriggerSettle` unconditionally fails `EErr.notTerminalMode`).
    - `MODE_TERMINAL (1)`:
        * Same EV≤0 `premiumEwma` EWMA runs in `STATE_LIVE (0)` (tracking live feed when fresh &
          tight-conf, or pure EWMA pre-settlement when the live feed is stale / not yet live).
        * Once `curSlot >= expirySlot` AND the birth-pinned terminating feed (`Pyth`, `Chainlink`,
          `Switchboard`, or `Custom`) publishes a fresh, tight-conf final price inside
          `[minSettlePrice, maxSettlePrice]`, permissionless `Op 2 TriggerSettle` irreversibly
          latches `settledPrice` (`STATE_LIVE → STATE_SETTLING`, or directly `STATE_TERMINATED`
          if `curMark == settledPrice`).
        * In `STATE_SETTLING (1)`, `Op 1 Crank` ignores both live feed and `premiumEwma`, steps
          `curMark` monotonically toward `settledPrice` within `maxAllowed` (guaranteed ≥ 1 since
          a market with a price has `curMark ≥ BPS_DEN` & `rawMaxMove ≥ 2`), CPIs `UpdateOracle`, and transitions irreversibly
          to `STATE_TERMINATED (2)` once `nextMark == settledPrice`.
        * In `STATE_TERMINATED (2)`, `Op 1 Crank` and `Op 2 TriggerSettle` unconditionally fail
          (`EErr.terminated`), emitting ZERO further `UpdateOracle` CPIs so Percolator's permissionless
          `StartWindDown → ForceClosePair → ResolveMarket` settles all positions at `settledPrice`
          after `mkt.maxStaleness + 1` slots.

  Implementation: the three opcode handlers, layout and constants are in
  `Percolator.Oracle.Impl.EwmaDsl` (`LeanSVM.Svm` declarative DSL). This module is the dispatcher.
-/
import Percolator.Oracle.Impl.EwmaDsl
import Percolator.Oracle.Impl.EwmaInitDsl

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Input
open Percolator

def init (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [LeanSVM.Verify.CheckedDispatch.selectOp] (LeanSVM.Verify.CheckedDispatch.selectOp
    [((0 : UInt8), initOraclePlain), (1, initOracleSettle)] Err.invalidInstructionData kind input)

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (LeanSVM.Verify.CheckedDispatch.dispatchRows
      [(0, init), (1, handleCrank), (2, handleTriggerSettle)]
      PErr.invalidInstruction input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.EwmaOracle
