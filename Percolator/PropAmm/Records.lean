import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The PropAMM's account (`percolator-lean#278`)

A context is 272 bytes: a `Context`, with the eight quote answers at `16 + 16 * j`.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify Percolator

def contextSize : UInt64 := 272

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

end Percolator.PropAmm
