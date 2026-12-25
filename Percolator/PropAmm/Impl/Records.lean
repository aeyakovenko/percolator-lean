import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The PropAMM's account

A context is 776 bytes: a `Context`, with the eight quote answers at `16 + 16 * j`, and after it, for each of the
eight places of the market list, its adapter's address (from 328), the noted price (from 584), the publication's own
time of that price (from 648) and which clock that time counts on (from 712: 1 for a Pyth feed, in seconds; 0 for the
other feeds, in slots).
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify Percolator

def contextSize : UInt64 := 776

/-- A liquidity provider's quoting settings. The reply header comes first, so the account is also the answer. -/
svm_struct Context marker "MRET" error Percolator.PErr.invalidMagic where
  | status        : u32    @ 4
  | seq           : u64    @ 8
  | owner         : pubkey @ 144
  | halfSpreadBps : u64    @ 176
  | impactBps     : u64    @ 184
  | maxFillQty    : u64    @ 192
  | paused        : u8     @ 200
  | allowedCount  : u8     @ 201
  | unused1       : u8     @ 202
  | unused2       : u8     @ 203
  | unused3       : u32    @ 204
  | market0       : u64    @ 208
  | market1       : u64    @ 216
  | market2       : u64    @ 224
  | market3       : u64    @ 232
  | market4       : u64    @ 240
  | market5       : u64    @ 248
  | market6       : u64    @ 256
  | market7       : u64    @ 264
  | maxAge        : u64    @ 272
  | maxConfBps    : u64    @ 280
  | staleCentiBps : u64    @ 288
  | adapterProg   : pubkey @ 296

end Percolator.PropAmm
