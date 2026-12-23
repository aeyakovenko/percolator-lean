import LeanSVM.Verify.TransactionHandler
import Percolator.Matcher

/-!
# Percolator.Matchers.Audit.PropAmmInit

What one successful `InitPropAmm` did. Accounts: `0: ctx`, `1: owner`. Instruction, 92 bytes:
`[0, paused, n, pad, halfSpreadBps, impactBps, maxFillQty, market_0 .. market_7]`, the numbers as
`u64` from byte 4 on.

The prices a context quotes are its owner's. Whoever binds a context to their portfolio accepts
them, including later parameter changes: the context itself names no portfolio.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Audit.PropAmmInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Matcher

/-- Market slot `i` of the instruction. -/
def market (ix : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 ix (28 + 8 * i)

/-- Everything written into the context. The header and the quotes (bytes 8 to 143) are zero. -/
def contextWords (ix : ByteArray) (owner : Pubkey) : HandlerContract.Contract.Words :=
  (LeanSVM.Writes.nil
    |>.put 0 MAGIC_MRET.toUInt64
    |>.put 8 0 |>.put 16 0 |>.put 24 0 |>.put 32 0 |>.put 40 0 |>.put 48 0 |>.put 56 0 |>.put 64 0
    |>.put 72 0 |>.put 80 0 |>.put 88 0 |>.put 96 0 |>.put 104 0 |>.put 112 0 |>.put 120 0
    |>.put 128 0 |>.put 136 0
    |>.put 144 owner.w0 |>.put 152 owner.w1 |>.put 160 owner.w2 |>.put 168 owner.w3
    |>.put PropOff.halfSpreadBps (byteArrayReadU64 ix 4)
    |>.put PropOff.impactBps (byteArrayReadU64 ix 12)
    |>.put PropOff.maxFillQty (byteArrayReadU64 ix 20)
    |>.put PropOff.paused
      ((byteArrayRead ix 1).toUInt64 ||| ((byteArrayRead ix 2).toUInt64 <<< 8))
    |>.put 208 (market ix 0) |>.put 216 (market ix 1) |>.put 224 (market ix 2)
    |>.put 232 (market ix 3) |>.put 240 (market ix 4) |>.put 248 (market ix 5)
    |>.put 256 (market ix 6) |>.put 264 (market ix 7)).words

/-- **The only way to set a context up.** A successful instruction with first byte 0:
* was signed by both the context and the account that became its owner, two different accounts;
* had the context writable;
* found the context fresh: this program's, 272 bytes, funded, never initialized;
* accepted only: paused 0 or 1, 1 to 8 markets, spread and impact at most 10000 basis points,
  a positive fill limit, and exactly the first `n` market ids not zero;
* wrote `contextWords` into the context, changed no other account and called no program. -/
def Created : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 0 →
    ∃ (ctx owner : Pubkey),
      (ms.map TxAccMeta.key).take 2 = [ctx, owner] ∧ ctx ∈ sg ∧ owner ∈ sg ∧
      ctx ≠ owner ∧ metaIsWritable ms ctx = true ∧
      (c.acctOrEmpty ctx).owner = pid ∧ (c.acctOrEmpty ctx).data.size = 272 ∧
      (c.acctOrEmpty ctx).lamports ≠ 0 ∧ byteArrayReadU32 (c.acctOrEmpty ctx).data 0 = 0 ∧
      92 ≤ ix.size ∧ byteArrayRead ix 1 ≤ 1 ∧
      1 ≤ byteArrayRead ix 2 ∧ byteArrayRead ix 2 ≤ 8 ∧
      byteArrayReadU64 ix 4 ≤ BPS_DEN ∧ byteArrayReadU64 ix 12 ≤ BPS_DEN ∧
      0 < byteArrayReadU64 ix 20 ∧
      (∀ i < 8, i < (byteArrayRead ix 2).toNat ↔ market ix i ≠ 0) ∧
      Wrote c c' pid [(ctx, contextWords ix owner)] ∧ calls = []

structure InitPromises : Prop where
  created : Created

end Percolator.Matchers.Audit.PropAmmInit
