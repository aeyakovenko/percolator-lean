import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.Oracle.Impl.AdapterRecordDsl
import Percolator.Oracles.Audit.AdapterRecord

/-!
# Percolator.Oracles.Audit.AdapterRecordProgram

What one successful `OracleAdapter` record did to the chain. Accounts: `0: adapter`, `1: feed`.
There is one entry per feed format and side.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterRecordProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

def wordAt (d : ByteArray) (off : UInt64) : UInt64 := byteArrayReadU64 d off.toNat

/-- Where the side starts in the adapter account. -/
def sideAt (quote : Bool) : UInt64 := if quote then AdrOff.quote else AdrOff.base

/-- A recorded side as the adapter account holds it. -/
def sideOf (d : ByteArray) (at_ : UInt64) : Side :=
  ⟨wordAt d (at_ + AdrOff.seen), wordAt d (at_ + AdrOff.live) != 0, wordAt d (at_ + AdrOff.id),
   wordAt d (at_ + AdrOff.price), wordAt d (at_ + AdrOff.conf), wordAt d (at_ + AdrOff.time),
   wordAt d (at_ + AdrOff.lookedAt)⟩

/-- **What a record changes:** the seven words of one side, which become `record` of the old side and
the reading (see `AdapterRecord`), and the average with the slot it last moved, which only a base
publication that `moves` changes. No other byte of the adapter. -/
def written (quote : Bool) (d : ByteArray) (r : Reading) (slot : UInt64) : Writes :=
  let old := sideOf d (sideAt quote)
  let s := record old r slot
  let moved := !quote && moves old r
  Writes.nil
    |>.put AdrOff.average (if moved then
        ewmaBlendU64 (wordAt d AdrOff.average)
          (limitDeviation (wordAt d AdrOff.average) r.price (wordAt d AdpOff.ewmaMaxDevBps))
          (wordAt d AdpOff.ewmaAlphaBps)
      else wordAt d AdrOff.average)
    |>.put AdrOff.movedAt (if moved then slot else wordAt d AdrOff.movedAt)
    |>.put (sideAt quote + AdrOff.seen) s.seen
    |>.put (sideAt quote + AdrOff.live) (if s.live then 1 else 0)
    |>.put (sideAt quote + AdrOff.id) s.id
    |>.put (sideAt quote + AdrOff.price) s.price
    |>.put (sideAt quote + AdrOff.conf) s.conf
    |>.put (sideAt quote + AdrOff.time) s.time
    |>.put (sideAt quote + AdrOff.lookedAt) s.lookedAt

/-- **When a record of this side and format is allowed.** The adapter is this program's and writable,
the feed is the account and owner fixed at Init, in the format fixed at Init, and the feed account is
long enough for the format to be read (`read`). Nothing about the price: stale, wide, broken and old
publications are all accepted, and `record` says what they do. -/
def Allowed (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading)
    (x : Query.Inputs (Fin 2)) (now : Handler.ClockNow) (r : Reading) : Prop :=
  let d := (x.acct 0).data
  x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ UInt64.ofNat d.size = AdrOff.size ∧
  byteArrayReadU32 d AdpOff.magic.toNat = MAGIC_ADAPTER ∧
  (quote = true → byteArrayRead d AdpOff.flags.toNat &&& FLAG_HAS_QUOTE ≠ 0) ∧
  byteArrayRead d (if quote then AdpOff.quoteFeedType else AdpOff.feedType).toNat = format ∧
  x.key 1 = (Key.field 0 (if quote then AdpOff.quoteFeed else AdpOff.feedAccount)).get x ∧
  (x.acct 1).owner = (Key.field 0 (if quote then AdpOff.quoteFeedOwner else AdpOff.feedOwner)).get x ∧
  (read ⟨⟨now.slot, now.unixTime⟩, wordAt d AdpOff.maxFeedAge, wordAt d AdpOff.maxConfBps⟩).eval x = .ok r

/-- **Accepted means allowed,** no call is made, and only the adapter changes, as `written` says. -/
def Recorded (entry : Ptr → SolanaM Unit) (quote : Bool) (format : UInt8)
    (read : Limits → Query (Fin 2) 2 Reading) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    ∃ x r, Saw x c ms sg ix pid ∧ Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧ calls = [] ∧
      Wrote c c' pid [(x.key 0, (written quote (x.acct 0).data r c.slot).words)]

structure RecordProgram : Prop where
  customBase       : Recorded recordCustomBase false FEED_CUSTOM customReading
  customQuote      : Recorded recordCustomQuote true FEED_CUSTOM customReading
  pythBase         : Recorded recordPythBase false FEED_PYTH_V2 (fun lim => pythReading lim false)
  pythQuote        : Recorded recordPythQuote true FEED_PYTH_V2 (fun lim => pythReading lim true)
  chainlinkBase    : Recorded recordChainlinkBase false FEED_CHAINLINK chainlinkReading
  chainlinkQuote   : Recorded recordChainlinkQuote true FEED_CHAINLINK chainlinkReading
  switchboardBase  : Recorded recordSwitchboardBase false FEED_SWITCHBOARD switchboardReading
  switchboardQuote : Recorded recordSwitchboardQuote true FEED_SWITCHBOARD switchboardReading

end Percolator.Oracles.Audit.AdapterRecordProgram
