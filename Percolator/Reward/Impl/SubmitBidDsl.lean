import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import Percolator.Reward.Impl.Layout
import Percolator.Reward.Records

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
  check ((← word config Rec.Reward.activeQuoteOff) > 0) RErr.epochClosed
  check (← same (.account epoch) (.field config Rec.Reward.activeEpochAccOff)) RErr.epochMismatch
  check (← same (.field epoch Rec.Epoch.cfgOff) (.account config)) RErr.epochMismatch
  check ((← byte epoch Rec.Epoch.settledOff) == 0) RErr.epochClosed
  check (← same (.account escrow) (.field config Rec.Reward.targetEscrowOff)) RErr.vaultMismatch
  check (← same (.account mint) (.field config Rec.Reward.targetMintOff)) RErr.mintMismatch
  check (← same (.account token) (.field config Rec.Reward.targetTokProgOff)) Err.incorrectProgramId
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  let magic ← tag receipt 0
  branch (magic == 0)
    (do check (← signer receipt) Err.missingRequiredSignature)
    (do
      check (magic == Rec.Bid.marker) PErr.invalidMagic
      check (← same (.field receipt Rec.Bid.cfgOff) (.account config)) RErr.epochMismatch
      check (← same (.field receipt Rec.Bid.epochAccOff) (.account epoch)) RErr.epochMismatch
      check (← same (.field receipt Rec.Bid.bidderOff) (.account bidder)) PErr.unauthorized
      check ((← word receipt Rec.Bid.epochIdOff) == (← word epoch Rec.Epoch.epochIdOff)) RErr.epochMismatch)
  return { amount, unused := magic == 0
           head := ← word receipt 0
           counted := ← word receipt Rec.Bid.amountOff
           total := ← word epoch Rec.Epoch.totalBidsOff
           virtBids := ← word epoch Rec.Epoch.virtBidsOff
           endSlot := ← word epoch Rec.Epoch.endSlotOff
           epochId := ← word epoch Rec.Epoch.epochIdOff
           decimals := ← byte config Rec.Reward.targetDecimalsOff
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

@[inline] def bidEpochWrites (b : BidPlan) : Writes := .put Rec.Epoch.totalBidsOff b.total .nil

/-- One list of writes for a first and a later bid: the certifier refuses two. A later bid writes back what the checks
    found there. -/
@[inline] def bidReceiptWrites (a : BidRead) (b : BidPlan) : Writes :=
  .put 0 (if a.unused then Rec.Bid.marker.toUInt64 else a.head) <| .putPubkey Rec.Bid.cfgOff a.configKey <|
  .putPubkey Rec.Bid.epochAccOff a.epochKey <| .putPubkey Rec.Bid.bidderOff a.bidderKey <|
  .put Rec.Bid.epochIdOff a.epochId <| .put Rec.Bid.amountOff b.counted .nil

open Bid in
/-- Op 2 (`SubmitBid`): put `amount` target tokens into the escrow of the current epoch. No bid can be taken back.
    Ix data: `[2, amount:u64]`. An unused receipt also signs. -/
@[inline] def submitBid : LeanSVM.Verify.Handler 2 (Fin 8) 9 BidRead BidPlan where
  targets := fun i => if i = 0 then epoch else receipt
  specs := [
    (config, { owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
               tag := some (0, Rec.Reward.marker), errTag := PErr.invalidMagic }),
    (epoch, { writable := true, owner := .program, minSize := Rec.Epoch.size, exactSize := some Rec.Epoch.size,
              tag := some (0, Rec.Epoch.marker), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := Rec.Bid.size, exactSize := some Rec.Bid.size }),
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
