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
def sideAt (quote : Bool) : UInt64 := if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff

/-- A recorded side as the adapter account holds it. -/
def sideOf (d : ByteArray) (at_ : UInt64) : Side :=
  ⟨wordAt d (at_ + SideOff.seen), wordAt d (at_ + SideOff.live) != 0, wordAt d (at_ + SideOff.id),
   wordAt d (at_ + SideOff.price), wordAt d (at_ + SideOff.conf), wordAt d (at_ + SideOff.time),
   wordAt d (at_ + SideOff.lookedAt)⟩

/-- **What a record changes:** the seven words of one side, which become `record` of the old side and
the reading (see `AdapterRecord`), and the average with the slot it last moved, which only a base
publication that `moves` changes. No other byte of the adapter. -/
def written (quote : Bool) (d : ByteArray) (r : Reading) (slot : UInt64) : Writes :=
  let old := sideOf d (sideAt quote)
  let s := record old r slot
  let moved := !quote && moves old r
  Writes.nil
    |>.put Rec.Adapter.averageOff (if moved then
        ewmaBlendU64 (wordAt d Rec.Adapter.averageOff)
          (limitDeviation (wordAt d Rec.Adapter.averageOff) r.price (wordAt d Rec.Adapter.ewmaMaxDevBpsOff))
          (wordAt d Rec.Adapter.ewmaAlphaBpsOff)
      else wordAt d Rec.Adapter.averageOff)
    |>.put Rec.Adapter.movedAtOff (if moved then slot else wordAt d Rec.Adapter.movedAtOff)
    |>.put (sideAt quote + SideOff.seen) s.seen
    |>.put (sideAt quote + SideOff.live) (if s.live then 1 else 0)
    |>.put (sideAt quote + SideOff.id) s.id
    |>.put (sideAt quote + SideOff.price) s.price
    |>.put (sideAt quote + SideOff.conf) s.conf
    |>.put (sideAt quote + SideOff.time) s.time
    |>.put (sideAt quote + SideOff.lookedAt) s.lookedAt

/-- **When a record of this side and format is allowed.** The adapter is this program's and writable,
the feed is the account and owner fixed at Init, in the format fixed at Init, and the feed account is
long enough for the format to be read (`read`). Nothing about the price: stale, wide, broken and old
publications are all accepted, and `record` says what they do. -/
def Allowed (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading)
    (x : Query.Inputs (Fin 2)) (now : Handler.ClockNow) (r : Reading) : Prop :=
  let d := (x.acct 0).data
  x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ UInt64.ofNat d.size = Rec.Adapter.size ∧
  byteArrayReadU32 d (0 : UInt64).toNat = MAGIC_ADAPTER ∧
  (quote = true → byteArrayRead d Rec.Adapter.flagsOff.toNat &&& FLAG_HAS_QUOTE ≠ 0) ∧
  byteArrayRead d (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat = format ∧
  x.key 1 = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff)).get x ∧
  (x.acct 1).owner = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff)).get x ∧
  (read ⟨⟨now.slot, now.unixTime⟩, wordAt d Rec.Adapter.maxFeedAgeOff,
      wordAt d Rec.Adapter.maxConfBpsOff⟩).eval x = .ok r

/-- **Accepted means allowed,** no call is made, and only the adapter changes, as `written` says. -/
def Recorded (entry : Ptr → SolanaM Unit) (quote : Bool) (format : UInt8)
    (read : Limits → Query (Fin 2) 2 Reading) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    ∃ x r, Saw x c ms sg ix pid ∧ Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧ calls = [] ∧
      Wrote c c' pid [(x.key 0, (written quote (x.acct 0).data r c.slot).words)]

structure RecordProgram : Prop where
  customBase       : Recorded recordCustomBase false FEED_CUSTOM (judged false (seeCustom 1))
  customQuote      : Recorded recordCustomQuote true FEED_CUSTOM (judged false (seeCustom 1))
  pythBase         : Recorded recordPythBase false FEED_PYTH_V2 (fun lim => pythReading lim false)
  pythQuote        : Recorded recordPythQuote true FEED_PYTH_V2 (fun lim => pythReading lim true)
  chainlinkBase    : Recorded recordChainlinkBase false FEED_CHAINLINK (judged false (seeChainlink 1))
  chainlinkQuote   : Recorded recordChainlinkQuote true FEED_CHAINLINK (judged false (seeChainlink 1))
  switchboardBase  : Recorded recordSwitchboardBase false FEED_SWITCHBOARD (judged false (seeSwitchboard 1))
  switchboardQuote : Recorded recordSwitchboardQuote true FEED_SWITCHBOARD (judged false (seeSwitchboard 1))

end Percolator.Oracles.Audit.AdapterRecordProgram
