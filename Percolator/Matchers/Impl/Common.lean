import LeanSVM.Svm.Decl
import Percolator.Layout
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher

/-!
# Percolator.Matchers.Impl.Common

Shared execution wrappers and byte-level readback views over the REAL compiled companion
matcher programs (`Percolator.Matcher`, `Percolator.LimitMatcher`, `Percolator.OracleAmmMatcher`).

All three companion matchers are zero-custody, zero-CPI programs: they never invoke external
programs and only mutate their own program-owned context account (`ctx`).
Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator

/-! ### Direct Execution Wrappers on REAL Compiled Matcher Dispatchers -/

abbrev runMatcher (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.Matcher.dispatch ms sg ix

abbrev matcherOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Matcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev runLimitMatcher (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.LimitMatcher.dispatch ms sg ix

abbrev limitMatcherOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev runOracleAmm (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.OracleAmmMatcher.dispatch ms sg ix

abbrev oracleAmmOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.OracleAmmMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

/-- All writable transaction accounts are rent-funded (non-zero lamports) so `commitTx`
    preserves live accounts rather than garbage-collecting zero-lamport accounts. -/
abbrev Live (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Shared `MatcherReturn` Header & Quote-Slot Views -/

structure MatcherReturnView where
  magic  : UInt32
  status : UInt32
  seq    : UInt64
  deriving DecidableEq, Repr

def readMatcherReturn (b : ByteArray) : MatcherReturnView where
  magic  := byteArrayReadU32 b 0
  status := byteArrayReadU32 b 4
  seq    := byteArrayReadU64 b 8

def readQuotePrice (b : ByteArray) (j : Nat) : UInt64 :=
  byteArrayReadU64 b (16 + j * 16)

def readQuoteQty (b : ByteArray) (j : Nat) : UInt64 :=
  byteArrayReadU64 b (16 + j * 16 + 8)

/-! ### `Percolator.Matcher` (`PropCtx`, 272 B) View -/

structure PropCtxView where
  ret           : MatcherReturnView
  owner         : Pubkey
  halfSpreadBps : UInt64
  impactBps     : UInt64
  maxFillQty    : UInt64
  paused        : UInt8
  allowedCount  : UInt8
  deriving DecidableEq, Repr

def readPropCtx (b : ByteArray) : PropCtxView where
  ret           := readMatcherReturn b
  owner         := byteArrayReadPubkey b Matcher.PropOff.owner.toNat
  halfSpreadBps := byteArrayReadU64 b Matcher.PropOff.halfSpreadBps.toNat
  impactBps     := byteArrayReadU64 b Matcher.PropOff.impactBps.toNat
  maxFillQty    := byteArrayReadU64 b Matcher.PropOff.maxFillQty.toNat
  paused        := byteArrayRead b Matcher.PropOff.paused.toNat
  allowedCount  := byteArrayRead b Matcher.PropOff.allowedCount.toNat

def readPropAllowed (b : ByteArray) (i : Nat) : UInt64 :=
  byteArrayReadU64 b (Matcher.PropOff.allowedMarkets.toNat + i * 8)

/-! ### `Percolator.LimitMatcher` (`LimitBookCtx`, 896 B) Views -/

structure LimitBookView where
  ret            : MatcherReturnView
  owner          : Pubkey
  percolatorProg : Pubkey
  dex            : Pubkey
  paused         : UInt8
  deriving DecidableEq, Repr

def readLimitBook (b : ByteArray) : LimitBookView where
  ret            := readMatcherReturn b
  owner          := byteArrayReadPubkey b LimitMatcher.BookOff.owner.toNat
  percolatorProg := byteArrayReadPubkey b LimitMatcher.BookOff.percolatorProg.toNat
  dex            := byteArrayReadPubkey b LimitMatcher.BookOff.dex.toNat
  paused         := byteArrayRead b LimitMatcher.BookOff.paused.toNat

structure OrderSlotView where
  active       : UInt8
  orderType    : UInt8
  makerIsBuy   : UInt8
  flags        : UInt8
  ocoLink      : UInt8
  marketId     : UInt64
  limitPrice   : UInt64
  triggerPrice : UInt64
  remainingQty : UInt64
  expirySlot   : UInt64
  paramA       : UInt64
  lastFillSlot : UInt64
  deriving DecidableEq, Repr

def readOrderSlot (b : ByteArray) (slot : Nat) : OrderSlotView :=
  let base := LimitMatcher.BookOff.ordersBase.toNat + slot * LimitMatcher.BookOff.orderStride.toNat
  { active       := byteArrayRead b (base + LimitMatcher.OrdOff.active.toNat)
    orderType    := byteArrayRead b (base + LimitMatcher.OrdOff.orderType.toNat)
    makerIsBuy   := byteArrayRead b (base + LimitMatcher.OrdOff.makerIsBuy.toNat)
    flags        := byteArrayRead b (base + LimitMatcher.OrdOff.flags.toNat)
    ocoLink      := byteArrayRead b (base + LimitMatcher.OrdOff.ocoLink.toNat)
    marketId     := byteArrayReadU64 b (base + LimitMatcher.OrdOff.marketId.toNat)
    limitPrice   := byteArrayReadU64 b (base + LimitMatcher.OrdOff.limitPrice.toNat)
    triggerPrice := byteArrayReadU64 b (base + LimitMatcher.OrdOff.triggerPrice.toNat)
    remainingQty := byteArrayReadU64 b (base + LimitMatcher.OrdOff.remainingQty.toNat)
    expirySlot   := byteArrayReadU64 b (base + LimitMatcher.OrdOff.expirySlot.toNat)
    paramA       := byteArrayReadU64 b (base + LimitMatcher.OrdOff.paramA.toNat)
    lastFillSlot := byteArrayReadU64 b (base + LimitMatcher.OrdOff.lastFillSlot.toNat) }

def sysvarIxPubkey : Pubkey :=
  ⟨LimitMatcher.SYSVAR_IX_W0, LimitMatcher.SYSVAR_IX_W1,
   LimitMatcher.SYSVAR_IX_W2, LimitMatcher.SYSVAR_IX_W3⟩

/-! ### `Percolator.OracleAmmMatcher` (`OracleAmmCtx`, 1856 B) Views -/

structure AmmCtxView where
  ret             : MatcherReturnView
  lpPfl           : Pubkey
  dex             : Pubkey
  baseSpreadBps   : UInt64
  reduceSpreadBps : UInt64
  maxSkewBps      : UInt64
  paused          : UInt8
  allowedCount    : UInt8
  crossBetaBps    : UInt16
  percolatorProg  : Pubkey
  cooldownSlots   : UInt64
  startSlot       : UInt64
  exitRequestSlot : UInt64
  exitUnlockSlot  : UInt64
  cumActiveSlots  : UInt64
  lastRewardSlot  : UInt64
  deriving DecidableEq, Repr

def readAmmCtx (b : ByteArray) : AmmCtxView where
  ret             := readMatcherReturn b
  lpPfl           := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.lpPfl.toNat
  dex             := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.dex.toNat
  baseSpreadBps   := byteArrayReadU64 b OracleAmmMatcher.AmmOff.baseSpreadBps.toNat
  reduceSpreadBps := byteArrayReadU64 b OracleAmmMatcher.AmmOff.reduceSpreadBps.toNat
  maxSkewBps      := byteArrayReadU64 b OracleAmmMatcher.AmmOff.maxSkewBps.toNat
  paused          := byteArrayRead b OracleAmmMatcher.AmmOff.paused.toNat
  allowedCount    := byteArrayRead b OracleAmmMatcher.AmmOff.allowedCount.toNat
  crossBetaBps    := byteArrayReadU16 b OracleAmmMatcher.AmmOff.crossBetaBps.toNat
  percolatorProg  := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.percolatorProg.toNat
  cooldownSlots   := byteArrayReadU64 b OracleAmmMatcher.AmmOff.cooldownSlots.toNat
  startSlot       := byteArrayReadU64 b OracleAmmMatcher.AmmOff.startSlot.toNat
  exitRequestSlot := byteArrayReadU64 b OracleAmmMatcher.AmmOff.exitRequestSlot.toNat
  exitUnlockSlot  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.exitUnlockSlot.toNat
  cumActiveSlots  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.cumActiveSlots.toNat
  lastRewardSlot  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.lastRewardSlot.toNat

def readAmmAllowed (b : ByteArray) (i : Nat) : UInt64 :=
  byteArrayReadU64 b (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + i * 8)

def readAmmSlotMaxFill (b : ByteArray) (slot : Nat) : UInt64 :=
  let base := OracleAmmMatcher.AmmOff.slotsBase.toNat + slot * OracleAmmMatcher.AmmOff.slotStride.toNat
  byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.maxFillQty.toNat)

def readAmmSlotFeedAccount (b : ByteArray) (slot : Nat) : Pubkey :=
  let base := OracleAmmMatcher.AmmOff.slotsBase.toNat + slot * OracleAmmMatcher.AmmOff.slotStride.toNat
  byteArrayReadPubkey b (base + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat)

def readAmmSlotFeedOwner (b : ByteArray) (slot : Nat) : Pubkey :=
  let base := OracleAmmMatcher.AmmOff.slotsBase.toNat + slot * OracleAmmMatcher.AmmOff.slotStride.toNat
  byteArrayReadPubkey b (base + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat)

end Percolator.Matchers.Impl
