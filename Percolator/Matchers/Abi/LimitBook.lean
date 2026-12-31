import Percolator.Matchers.Audit.LimitBook
import Percolator.LimitBook.Impl.Errors
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Matchers.Abi.LimitBook

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.LimitBook.entry` on serialized Solana transactions across Ops 0..5
and unknown opcodes.
-/
namespace Percolator.Matchers.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook
open Percolator.LimitBook.Audit (view instructionsAccount)

abbrev lPid      : Pubkey := ⟨210, 0, 0, 0⟩
abbrev lCtxKey   : Pubkey := ⟨211, 0, 0, 0⟩
abbrev lOwnerKey : Pubkey := ⟨212, 0, 0, 0⟩
abbrev lPercKey  : Pubkey := ⟨213, 0, 0, 0⟩
abbrev lDexKey   : Pubkey := ⟨214, 0, 0, 0⟩
abbrev lPflKey   : Pubkey := ⟨215, 0, 0, 0⟩
abbrev lMktKey   : Pubkey := ⟨216, 0, 0, 0⟩
abbrev lOtherKey : Pubkey := ⟨217, 0, 0, 0⟩

def patchBytes (buf : List UInt8) (off : Nat) (val : List UInt8) : List UInt8 :=
  buf.take off ++ val ++ buf.drop (off + val.length)

private def bookLen : Nat := 896
private def ordersBase : Nat := 256
private def orderStride : Nat := 80

/-- The book data of an account. -/
private def bookOf (a : ChainAcct) := view a.data

def mkFreshLimitCtx : ChainAcct :=
  ⟨lCtxKey, lPid, 1, ⟨⟨List.replicate bookLen 0⟩⟩, false⟩

def mkInitLimitCtx : ChainAcct :=
  let b0 := List.replicate bookLen 0
  let b1 := patchBytes b0 0 (u32ToLeBytes MAGIC_MRET)
  let b2 := patchBytes b1 144 (pubkeyToBytes lOwnerKey)
  let b3 := patchBytes b2 176 (pubkeyToBytes lPercKey)
  let b4 := patchBytes b3 208 (pubkeyToBytes lDexKey)
  ⟨lCtxKey, lPid, 1, ⟨⟨b4⟩⟩, false⟩

def mkLimitCtxWithSlot (slot : Nat) (otype makerIsBuy flags oco : UInt8)
    (mid limP trigP remQ expiry paramA : UInt64) : ChainAcct :=
  let base := ordersBase + slot * orderStride
  let b0 := mkInitLimitCtx.data.data.toList
  let b1 := patchBytes b0 (base + 0) [1, otype, makerIsBuy, flags, oco]
  let b2 := patchBytes b1 (base + 8) (u64ToLeBytes mid)
  let b3 := patchBytes b2 (base + 16) (u64ToLeBytes limP)
  let b4 := patchBytes b3 (base + 24) (u64ToLeBytes trigP)
  let b5 := patchBytes b4 (base + 32) (u64ToLeBytes remQ)
  let b6 := patchBytes b5 (base + 40) (u64ToLeBytes expiry)
  let b7 := patchBytes b6 (base + 48) (u64ToLeBytes paramA)
  ⟨lCtxKey, lPid, 1, ⟨⟨b7⟩⟩, false⟩

def mkLimitDexAcct : ChainAcct :=
  let b0 := List.replicate Rec.Dex.size.toNat 0
  let b1 := patchBytes b0 0 (u32ToLeBytes Rec.Dex.marker)
  ⟨lDexKey, lPercKey, 1, ⟨⟨b1⟩⟩, false⟩

def mkLimitPflAcct : ChainAcct :=
  let b0 := List.replicate Rec.Portfolio.accountSize.toNat 0
  let b1 := patchBytes b0 0 (u32ToLeBytes Rec.Portfolio.marker)
  let b2 := patchBytes b1 Rec.Portfolio.dexOff.toNat (pubkeyToBytes lDexKey)
  let b3 := patchBytes b2 Rec.Portfolio.ownerOff.toNat (pubkeyToBytes lOwnerKey)
  let b4 := patchBytes b3 Rec.Portfolio.matcherCtxOff.toNat (pubkeyToBytes lCtxKey)
  ⟨lPflKey, lPercKey, 1, ⟨⟨b4⟩⟩, false⟩

def mkLimitMktAcct (status : UInt8 := STATUS_ACTIVE) (mid markP lastOrac maxStale : UInt64 := 1) :
    ChainAcct :=
  let b0 := List.replicate Rec.Market.size.toNat 0
  let b1 := patchBytes b0 0 (u32ToLeBytes Rec.Market.marker)
  let b2 := patchBytes b1 Rec.Market.statusOff.toNat [status]
  let b3 := patchBytes b2 Rec.Market.dexOff.toNat (pubkeyToBytes lDexKey)
  let b4 := patchBytes b3 Rec.Market.marketIdOff.toNat (u64ToLeBytes mid)
  let b5 := patchBytes b4 Rec.Market.lastOracleSlotOff.toNat (u64ToLeBytes lastOrac)
  let b6 := patchBytes b5 Rec.Market.markPriceOff.toNat (u64ToLeBytes markP)
  let b7 := patchBytes b6 Rec.Market.maxStalenessOff.toNat (u64ToLeBytes maxStale)
  ⟨lMktKey, lPercKey, 1, ⟨⟨b7⟩⟩, false⟩

/-- Canonical `Sysvar1nstructions` account authorizing top-level `Percolator::TradeWithMatcher`
    targeting `(lDexKey, lPflKey, lCtxKey)` under `lPercKey`. -/
def mkLimitSysvarIxAcct : ChainAcct :=
  let b0 := List.replicate 330 0
  let b1 := patchBytes b0 0 [1, 0, 4, 0]       -- numIxs = 1, ixStart[0] = 4
  let b2 := patchBytes b1 4 [8, 0]             -- numAccs = 8 (accBytes = 264)
  let b3 := patchBytes b2 (4 + 3) (pubkeyToBytes lDexKey)
  let b4 := patchBytes b3 (4 + 102) (pubkeyToBytes lPflKey)
  let b5 := patchBytes b4 (4 + 168) (pubkeyToBytes lCtxKey)
  let b6 := patchBytes b5 (4 + 2 + 264) (pubkeyToBytes lPercKey)
  let b7 := patchBytes b6 (4 + 34 + 264) [19, 0, IxOp.tradeWithMatcher]
  ⟨instructionsAccount, ⟨0, 0, 0, 0⟩, 1, ⟨⟨b7⟩⟩, false⟩

def placeOrderIx (slot otype makerIsBuy flags oco : UInt8)
    (mid limP trigP remQ expiry paramA : UInt64) : ByteArray :=
  ⟨#[1, slot, otype, makerIsBuy, flags, oco] ++
    (u64ToLeBytes mid).toArray ++ (u64ToLeBytes limP).toArray ++
    (u64ToLeBytes trigP).toArray ++ (u64ToLeBytes remQ).toArray ++
    (u64ToLeBytes expiry).toArray ++ (u64ToLeBytes paramA).toArray⟩

/-- One request with one row: the taker buys (`takerBuys = 1`) up to `qty` in market 1. -/
def quoteIx1 (number qty mark band : UInt64) : ByteArray :=
  ⟨#[2, 1, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes number).toArray ++ #[1, 0, 0, 0, 0, 0, 0, 0] ++
    (u64ToLeBytes 1).toArray ++ (u64ToLeBytes qty).toArray ++ (u64ToLeBytes mark).toArray ++
    (u64ToLeBytes band).toArray ++ (u64ToLeBytes 0).toArray⟩

def lInitMetas : List TxAccMeta :=
  [⟨lCtxKey, true⟩, ⟨lOwnerKey, false⟩, ⟨lPercKey, false⟩, ⟨lDexKey, false⟩]
def lOwnMetas : List TxAccMeta := [⟨lCtxKey, true⟩, ⟨lOwnerKey, false⟩]
def lQuoteMetas : List TxAccMeta :=
  [⟨lCtxKey, true⟩, ⟨lPflKey, false⟩, ⟨instructionsAccount, false⟩]
def lCrankMetas : List TxAccMeta := [⟨lCtxKey, true⟩, ⟨lMktKey, false⟩]

private def runLEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  match LimitBook.entry ACC_MEM_LO (serializeTx c ms sg ix lPid) with
  | .ok _ post => (0, commitTx c ms sg post)
  | .err code _ => (code, c)

-- Op 0 happy: InitBook co-signed pins owner, percolatorProg, dex.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshLimitCtx, mkLimitDexAcct]
  let (rc, c') := runLEntry c lInitMetas [lCtxKey, lOwnerKey] ⟨#[0]⟩
  match c'.accts lCtxKey with
  | some a =>
    let h := (bookOf a).head
    rc == 0 && byteArrayReadU32 a.data 0 == MAGIC_MRET && h.owner == lOwnerKey &&
      h.percolatorProg == lPercKey && h.dex == lDexKey && ((bookOf a).order 0).active == 0
  | none => false

-- Op 0 rejects missing ctx signer.
#guard
  let c := WitnessAuto.mkChain 10 [mkFreshLimitCtx, mkLimitDexAcct]
  (runLEntry c lInitMetas [lOwnerKey] ⟨#[0]⟩).1 == Err.missingRequiredSignature

-- Op 1 happy: PlaceOrder writes slot 0 active and masks off internal triggered bit (0x20).
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  let ix := placeOrderIx 0 LIMIT 0 0x20 NONE 1 1_000_000 0 500 0 0
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ix
  match c'.accts lCtxKey with
  | some a =>
    let s := (bookOf a).order 0
    rc == 0 && s.active == 1 && s.kind == LIMIT && (s.flags &&& FIRED) == 0 && s.market == 1 &&
      s.limit == 1_000_000 && s.remaining == 500
  | none => false

-- Op 1 rejects unsigned.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  (runLEntry c lOwnMetas [] (placeOrderIx 0 LIMIT 0 0 NONE 1 1_000_000 0 500 0 0)).1 ==
    Err.missingRequiredSignature

-- Op 2 happy: Quote authenticates the instructions account and the portfolio, and takes from a resting sell order.
#guard
  let ctxA := mkLimitCtxWithSlot 0 LIMIT 0 0 NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA, mkLimitPflAcct, mkLimitSysvarIxAcct]
  let (rc, c') := runLEntry c lQuoteMetas [] (quoteIx1 77 300 1_000_000 500)
  match c'.accts lCtxKey with
  | some a =>
    let b := bookOf a
    rc == 0 && byteArrayReadU32 a.data 0 == MAGIC_MRET && b.head.status == 0 && b.head.seq == 77 &&
      (b.quote 0).price == 1_000_000 && (b.quote 0).qty == 300 && (b.order 0).remaining == 200
  | none => false

-- Op 2 does not take an expired order: the clock is at second 10, in slot 3.
#guard
  let ctxA := mkLimitCtxWithSlot 0 LIMIT 0 0 NONE 1 1_000_000 0 500 5 0
  let c := WitnessAuto.mkChain 3 [ctxA, mkLimitPflAcct, mkLimitSysvarIxAcct] (unixTimestamp := 10)
  (runLEntry c lQuoteMetas [] (quoteIx1 77 300 1_000_000 500)).1 == noMatchingOrder

-- Op 2 rejects wrong sysvar key.
#guard
  let ctxA := mkLimitCtxWithSlot 0 LIMIT 0 0 NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA, mkLimitPflAcct]
  (runLEntry c [⟨lCtxKey, true⟩, ⟨lPflKey, false⟩, ⟨lOtherKey, false⟩] [] (quoteIx1 77 300 1_000_000 500)).1 ==
    LErr.badSysvar

-- Op 3 & Op 4 happy: CancelOrder and CancelAll clear active slots.
#guard
  let ctxA := mkLimitCtxWithSlot 2 LIMIT 0 0 NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ⟨#[3, 2]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && ((bookOf a).order 2).active == 0
  | none => false

#guard
  let ctxA := mkLimitCtxWithSlot 2 LIMIT 0 0 NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let (rc, c') := runLEntry c lOwnMetas [lOwnerKey] ⟨#[4]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && ((bookOf a).order 2).active == 0
  | none => false

-- Op 5 happy: CrankTrailing ratchets Sell trailing-stop watermark upward on fresh active market.
#guard
  let ctxA := mkLimitCtxWithSlot 0 TRAILING 0 0 NONE 1 0 1_000_000 500 0 500
  let mktA := mkLimitMktAcct STATUS_ACTIVE 1 1_200_000 9 10
  let c := WitnessAuto.mkChain 10 [ctxA, mktA]
  let (rc, c') := runLEntry c lCrankMetas [] ⟨#[5, 0]⟩
  match c'.accts lCtxKey with
  | some a => rc == 0 && ((bookOf a).order 0).trigger == 1_200_000
  | none => false

-- Op 5 rejects non-active market.
#guard
  let ctxA := mkLimitCtxWithSlot 0 TRAILING 0 0 NONE 1 0 1_000_000 500 0 500
  let mktA := mkLimitMktAcct STATUS_WINDDOWN 1 1_200_000 9 10
  let c := WitnessAuto.mkChain 10 [ctxA, mktA]
  (runLEntry c lCrankMetas [] ⟨#[5, 0]⟩).1 == PErr.invalidStatus

-- Unknown opcode >= 6 rejected.
#guard
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  (runLEntry c lOwnMetas [lOwnerKey] ⟨#[6]⟩).1 == PErr.invalidInstruction

end Percolator.Matchers.Abi
