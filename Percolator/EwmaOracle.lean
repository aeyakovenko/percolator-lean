/-
  Percolator.EwmaOracle
  Zero-Key Standalone Feed-Agnostic EWMA Oracle (`ewma_oracle.so`).

  Zero persistent admin/owner/pause/upgrade keys from birth.
  Feed-agnostic: supports all standard feed kinds pinned at birth via `feedKind`
  (`0 = Custom`, `1 = Pyth PriceUpdateV2`, `2 = Chainlink OCR2`, `3 = Switchboard 128b`).

  The birth-pinned live feed drives `markPrice` whenever fresh and within `maxConfBps`. Whenever it is stale or
  wide-conf (after-hours, weekend, outage), the EV≤0 `Market.premiumEwma` EWMA takes over, clamped inside the step
  limit and the band around the last live price, and hands back when the live feed resumes.

  Implementation: the opcode handlers, layout and constants are in `Percolator.Oracle.Impl.Ewma` (`LeanSVM.Svm`
  declarative DSL). This module is the dispatcher.
-/
import Percolator.Oracle.Impl.Ewma
import Percolator.Oracle.Impl.EwmaInit

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Input
open Percolator

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (LeanSVM.Verify.CheckedDispatch.dispatchRows
      [(0, initOracle), (1, handleCrank)]
      PErr.invalidInstruction input)

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.EwmaOracle
