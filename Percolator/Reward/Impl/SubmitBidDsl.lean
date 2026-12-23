import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import Percolator.Reward.Impl.Layout

/-!
# Percolator.Reward.Impl.SubmitBidDsl

Op 2 `SubmitBid`, as one declared handler. The receipt and the epoch are counted up, then SPL Token moves the tokens.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.RewardModule
open LeanSVM.Verify (Query Pubkey)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPubkeyQuery

accounts Bid := config, epoch, receipt, bidder, source, escrow, mint, token

structure BidRead where
  amount : UInt64
  unused : Bool
  /-- The first word of the receipt, which holds its magic. -/
  head : UInt64
  counted : UInt64
  total : UInt64
  virtBids : UInt64
  endSlot : UInt64
  epochId : UInt64
  decimals : UInt8
  configKey : Pubkey
  epochKey : Pubkey
  bidderKey : Pubkey

structure BidPlan where
  total : UInt64
  counted : UInt64

open Bid LeanSVM.Verify.Query in
@[inline] def bidRead : Query (Fin 8) 9 BidRead := do
  check (← same (.account epoch) (.field config RewOff.activeEpochAcc)) RErr.epochMismatch
  check (← same (.field epoch EpochOff.cfg) (.account config)) RErr.epochMismatch
  check ((← byte epoch EpochOff.settled) == 0) RErr.epochClosed
  check (← same (.account escrow) (.field config RewOff.targetEscrow)) RErr.vaultMismatch
  check (← same (.account mint) (.field config RewOff.targetMint)) RErr.mintMismatch
  check (← same (.account token) (.field config RewOff.targetTokProg)) Err.incorrectProgramId
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  let magic ← tag receipt BidOff.magic
  branch (magic == 0)
    (do check (← signer receipt) Err.missingRequiredSignature)
    (do
      check (magic == MAGIC_BID) PErr.invalidMagic
      check (← same (.field receipt BidOff.cfg) (.account config)) RErr.epochMismatch
      check (← same (.field receipt BidOff.epochAcc) (.account epoch)) RErr.epochMismatch
      check (← same (.field receipt BidOff.bidder) (.account bidder)) PErr.unauthorized
      check ((← word receipt BidOff.epochId) == (← word epoch EpochOff.epochId)) RErr.epochMismatch)
  return { amount, unused := magic == 0
           head := ← word receipt BidOff.magic
           counted := ← word receipt BidOff.amount
           total := ← word epoch EpochOff.totalBids
           virtBids := ← word epoch EpochOff.virtBids
           endSlot := ← word epoch EpochOff.endSlot
           epochId := ← word epoch EpochOff.epochId
           decimals := ← byte config RewOff.targetDecimals
           configKey := ← readKey config
           epochKey := ← readKey epoch
           bidderKey := ← readKey bidder }

open LeanSVM.Verify.Query in
/-- `total + virtBids` must stay below `2 ^ 64`, since settlement adds them. -/
@[inline] def bidCount (a : BidRead) (slot : UInt64) : Scalar BidPlan := do
  Scalar.require (slot < a.endSlot) RErr.epochClosed
  let total ← Scalar.add a.total a.amount
  let _ ← Scalar.add total a.virtBids
  let counted ← Scalar.add (if a.unused then 0 else a.counted) a.amount
  return { total, counted }

open Bid in
/-- The bidder signs a transfer of `amount` target tokens into the escrow. Only SPL Token is accepted: this is the
    one place that says so. -/
@[inline] def bidTransfer : SplTransferCall (Fin 8) BidRead BidPlan :=
  { tokProg := token, src := source, mint := mint, dst := escrow, auth := .signer bidder,
    amount := fun a _ => a.amount, decimals := fun a => a.decimals, programs := .classic }

@[inline] def bidEpochWrites (b : BidPlan) : Writes := .put EpochOff.totalBids b.total .nil

/-- One list of writes for a first and a later bid: the certifier refuses two. A later bid writes back what the checks
    found there. -/
@[inline] def bidReceiptWrites (a : BidRead) (b : BidPlan) : Writes :=
  .put BidOff.magic (if a.unused then MAGIC_BID.toUInt64 else a.head) <| .putPubkey BidOff.cfg a.configKey <|
  .putPubkey BidOff.epochAcc a.epochKey <| .putPubkey BidOff.bidder a.bidderKey <|
  .put BidOff.epochId a.epochId <| .put BidOff.amount b.counted .nil

open Bid in
/-- Op 2 (`SubmitBid`): put `amount` target tokens into the escrow of the current epoch. No bid can be taken back.
    Ix data: `[2, amount:u64]`. An unused receipt also signs. -/
@[inline] def submitBid : LeanSVM.Verify.Handler 2 (Fin 8) 9 BidRead BidPlan where
  targets := fun i => if i = 0 then epoch else receipt
  specs := [
    (config, { owner := .program, minSize := RewOff.size, exactSize := some RewOff.size,
               tag := some (RewOff.magic, MAGIC_REWARD), errTag := PErr.invalidMagic }),
    (epoch, { writable := true, owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
              tag := some (EpochOff.magic, MAGIC_EPOCH), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := BidOff.size, exactSize := some BidOff.size }),
    (bidder, { signer := true }),
    (escrow, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(epoch, receipt)]
  errAlias := PErr.aliasedAccounts
  read := bidRead
  compute := bidCount
  fields := fun i a _ b => if i = 0 then bidEpochWrites b else bidReceiptWrites a b
  event := fun a _ b => ⟨EVT_SUBMIT_BID, a.epochId, a.amount, b.counted, b.total⟩
  after := fun a _ b p => bidTransfer.run a b p

def handleSubmitBid (input : Ptr) : SolanaM Unit :=
  LeanSVM.Verify.CheckedDispatch.exactly Bid.count (fun input => do
    dsl_entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts input) (input := input)

end Percolator.Reward.Handlers
