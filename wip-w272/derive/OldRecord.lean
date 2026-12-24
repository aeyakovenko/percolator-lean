import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Oracle.Impl.Adapter

/-! The old sentences about a record of the oracle adapter, with their text at 6db8a040: the pages `AdapterRecord` and
`AdapterRecordProgram`, and two sentences of `AdapterCrank`. -/
set_option autoImplicit false

namespace OldRecord
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

/-- What every side satisfies from the empty one on. -/
def Sound (s : Side) : Prop :=
  s.id ≤ s.seen ∧ (s.live = true → s.id = s.seen ∧ s.price ≠ 0)

def empty : Side := ⟨0, false, 0, 0, 0, 0, 0⟩

/-- A reading that is usable has a price. -/
def Priced (r : Reading) : Prop := r.usable = true → r.price ≠ 0

/-- **Every side stays sound**, so a live price is always the newest publication ever seen. -/
def StaysSound : Prop :=
  Sound empty ∧ ∀ s r slot, Priced r → Sound s → Sound (record s r slot)

/-- **An older publication changes nothing** but the slot of the last look. So nobody can bring back
a price that a newer publication replaced, not even one that could not be used. -/
def OlderChangesNothing : Prop :=
  ∀ s r slot, r.ok = true → r.id < s.seen → record s r slot = { s with lookedAt := slot }

/-- **The newest publication decides.** A publication at least as new as every one before it is
stored, live, with exactly its price, confidence, time and number, if it can be used. If it cannot,
its number is noted, the side is not live, and the stored publication stays. -/
def NewestDecides : Prop :=
  ∀ s r slot, r.ok = true → s.seen ≤ r.id →
    record s r slot =
      if r.usable = true then ⟨r.id, true, r.id, r.price, r.conf, r.time, slot⟩
      else { s with seen := r.id, live := false, lookedAt := slot }

/-- **A broken feed is not live,** and does not count as a publication. -/
def BrokenIsNotLive : Prop :=
  ∀ s r slot, r.ok = false → record s r slot = { s with live := false, lookedAt := slot }

/-- **Which looks move the average:** a readable publication at least as new as every one before,
usable, with a larger number than the stored one (or the first one stored). -/
def MovesWhen : Prop :=
  ∀ s r, moves s r = true ↔
    r.ok = true ∧ s.seen ≤ r.id ∧ r.usable = true ∧ (s.price = 0 ∨ s.id < r.id)

/-- **Each publication moves the average at most once.** A look that moves the average stores its
publication's number, which is larger than the stored one before. -/
def MovesOnce : Prop :=
  ∀ s r slot, moves s r = true →
    (record s r slot).id = r.id ∧ (s.price = 0 ∨ s.id < r.id)

/-- **The stored number never goes back** once something is stored. -/
def NeverBack : Prop :=
  ∀ s r slot, Sound s → s.id ≤ (record s r slot).id

/-- Every look is noted. -/
def Looked : Prop := ∀ s r slot, (record s r slot).lookedAt = slot

structure RecordPromises : Prop where
  staysSound   : StaysSound
  older        : OlderChangesNothing
  newest       : NewestDecides
  broken       : BrokenIsNotLive
  movesWhen    : MovesWhen
  movesOnce    : MovesOnce
  neverBack    : NeverBack
  looked       : Looked

/-- The publication's price, at most `dev` basis points (rounded up) from the average `a`. No limit
with `dev = 0` or before the first average. -/
def capped (a p dev : Nat) : Nat :=
  if dev = 0 ∨ a = 0 then p
  else max (a - (a * dev + 9999) / 10000) (min p (a + (a * dev + 9999) / 10000))

/-- The average moved from `a` towards `c` by `alpha` basis points of the gap, rounded up. It takes
`c` itself for the first publication, and with `alpha = 0` (an after-hours market without smoothing:
the carried price is the last publication's, limited by `dev`) or `alpha` at 100% or more. -/
def blended (a c alpha : Nat) : Nat :=
  if a = 0 ∨ alpha = 0 ∨ 10000 ≤ alpha then c
  else if a ≤ c then a + ((c - a) * alpha + 9999) / 10000
  else a - ((a - c) * alpha + 9999) / 10000

/-- **Only a publication not stored before moves the average.** -/
def AverageOnlyMovesOnce : Prop :=
  ∀ s r a alpha dev slot, moves s r = false → average s r a alpha dev slot = a

/-- **The average after a publication not stored before**, and the slot is noted. -/
def AverageRule : Prop :=
  ∀ s r a alpha dev slot, moves s r = true → a.value ≤ MAX_PRICE → r.price ≤ MAX_PRICE →
    dev ≤ BPS_DEN →
    (average s r a alpha dev slot).value.toNat =
      blended a.value.toNat (capped a.value.toNat r.price.toNat dev.toNat) alpha.toNat ∧
    (average s r a alpha dev slot).movedAt = slot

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

/-- **An allowed record succeeds,** for any signer set: the instruction `[2, format + 4 * side]` of the program,
with an adapter that holds lamports and a different feed account that are `Allowed`, is a step of the chain and makes
no call. `Allowed` asks nothing about the price or its age: any publication can be recorded, at any time and by
anybody, and the crank decides about its age (`AdapterCrank`). That a large enough feed account can always be read is
said by `AdapterRead`. -/
def Works (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading) : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = format + (if quote then 4 else 0) → 2 ≤ ix.size →
    2 ≤ ms.length → ((ms.take 2).map TxAccMeta.key).Nodup →
    (∀ x : Query.Inputs (Fin 2), Saw x c ms sg ix d.progId →
      (x.acct 0).lamports ≠ 0 ∧ ∃ r, Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r) →
    ∃ c', EntryStep d c (.ours ms sg ix []) c'

structure RecordWorks : Prop where
  customBase       : Works false FEED_CUSTOM (judged false (seeCustom 1))
  customQuote      : Works true FEED_CUSTOM (judged false (seeCustom 1))
  pythBase         : Works false FEED_PYTH_V2 (fun lim => pythReading lim false)
  pythQuote        : Works true FEED_PYTH_V2 (fun lim => pythReading lim true)
  chainlinkBase    : Works false FEED_CHAINLINK (judged false (seeChainlink 1))
  chainlinkQuote   : Works true FEED_CHAINLINK (judged false (seeChainlink 1))
  switchboardBase  : Works false FEED_SWITCHBOARD (judged false (seeSwitchboard 1))
  switchboardQuote : Works true FEED_SWITCHBOARD (judged false (seeSwitchboard 1))

/-- A Record succeeds, for every feed format. -/
def Example : Prop := ∀ (quote : Bool) (format : UInt8), format ≤ FEED_SWITCHBOARD →
  ∃ (d : Deployment) (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    d.entrypoint = Oracle.Adapter.dispatch ∧ byteArrayRead ix 0 = 2 ∧
    byteArrayRead ix 1 = format + (if quote then 4 else 0) ∧ EntryStep d c (.ours ms sg ix []) c'

end OldRecord
