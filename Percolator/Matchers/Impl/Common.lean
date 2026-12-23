import LeanSVM.Svm.Decl
import Percolator.Layout
import Percolator.Matcher

/-!
# Percolator.Matchers.Impl.Common

Shared execution wrappers and byte-level readback views over the REAL compiled quote
matcher program (`Percolator.Matcher`).

It is a zero-custody, zero-CPI program: it never invokes external programs and only
mutates its own program-owned context account (`ctx`).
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

end Percolator.Matchers.Impl
