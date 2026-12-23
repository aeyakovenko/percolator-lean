import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import Percolator.Reward.Impl.Layout

/-!
# Percolator.Reward.Impl.ClaimQuoteDsl

Op 4 `ClaimQuote`, as one declared handler. The receipt is marked closed and SPL Token pays the bidder.
NOT YET DONE: moving the receipt's lamports to the bidder, which needs the declared close of lean-svm #199.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.RewardModule
open LeanSVM.Verify (Query Pubkey)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPubkeyQuery

accounts Claim := config, epoch, receipt, bidder, authority, vault, bidderTok, quoteMint, token

structure ClaimRead where
  pot : UInt64
  virtBids : UInt64
  total : UInt64
  bid : UInt64
  pending : UInt64
  epochId : UInt64
  decimals : UInt8
  bump : UInt8

structure ClaimPlan where
  pay : UInt64
  pending : UInt64

open Claim LeanSVM.Verify.Query in
@[inline] def claimRead : Query (Fin 9) 1 ClaimRead := do
  check (← same (.field epoch EpochOff.cfg) (.account config)) RErr.epochMismatch
  check ((← byte epoch EpochOff.settled) == 1) RErr.epochNotEnded
  check (← same (.field receipt BidOff.cfg) (.account config)) RErr.epochMismatch
  check (← same (.field receipt BidOff.epochAcc) (.account epoch)) RErr.epochMismatch
  check (← same (.field receipt BidOff.bidder) (.account bidder)) PErr.unauthorized
  check ((← word receipt BidOff.epochId) == (← word epoch EpochOff.epochId)) RErr.epochMismatch
  check (← same (.account vault) (.field config RewOff.quoteVault)) RErr.vaultMismatch
  check (← same (.account quoteMint) (.field config RewOff.quoteMint)) RErr.mintMismatch
  check (!(← same (.account vault) (.account bidderTok))) PErr.aliasedAccounts
  return { pot := ← word epoch EpochOff.quotePot
           virtBids := ← word epoch EpochOff.virtBids
           total := ← word epoch EpochOff.totalBids
           bid := ← word receipt BidOff.amount
           pending := ← word config RewOff.pendingClaims
           epochId := ← word epoch EpochOff.epochId
           decimals := ← byte config RewOff.quoteDecimals
           bump := ← byte config RewOff.pdaBump }

open LeanSVM.Verify.Query in
/-- The receipt's share of the pot at the epoch's price, rounded down. -/
@[inline] def claimPlan (a : ClaimRead) (_slot : UInt64) : Scalar ClaimPlan := do
  let bids ← Scalar.add a.total a.virtBids
  let pay ← Scalar.ite (a.total == 0) (Scalar.pure 0) (Scalar.mulDiv a.pot a.bid bids)
  let pending ← Scalar.sub a.pending pay
  return { pay, pending }

open Claim in
/-- The reward authority signs a transfer from the quote vault to the bidder's token account. -/
@[inline] def claimTransfer : SplTransferCall (Fin 9) ClaimRead ClaimPlan :=
  { tokProg := token, src := vault, mint := quoteMint, dst := bidderTok,
    auth := .pda authority TAG_REW_AUTH config (fun a => a.bump),
    amount := fun _ b => b.pay, decimals := fun a => a.decimals, programs := .classic }

@[inline] def claimConfigWrites (b : ClaimPlan) : Writes := .put RewOff.pendingClaims b.pending .nil

/-- All 120 bytes of the receipt: the closed mark, then zeros. -/
@[inline] def claimReceiptWrites : Writes :=
  .put 0 MAGIC_CLOSED.toUInt64 <| .put 8 0 <| .put 16 0 <| .put 24 0 <| .put 32 0 <| .put 40 0 <| .put 48 0 <|
  .put 56 0 <| .put 64 0 <| .put 72 0 <| .put 80 0 <| .put 88 0 <| .put 96 0 <| .put 104 0 <| .put 112 0 .nil

open Claim in
/-- Op 4 (`ClaimQuote`): the bidder takes the quote their bid bought in a settled epoch. Ix data: `[4]`. -/
@[inline] def claimQuote (_now : UInt64) : LeanSVM.Verify.Handler 2 (Fin 9) 1 ClaimRead ClaimPlan where
  targets := fun i => if i = 0 then config else receipt
  specs := [
    (config, { writable := true, owner := .program, minSize := RewOff.size, exactSize := some RewOff.size,
               tag := some (RewOff.magic, MAGIC_REWARD), errTag := PErr.invalidMagic }),
    (epoch, { owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
              tag := some (EpochOff.magic, MAGIC_EPOCH), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := BidOff.size, exactSize := some BidOff.size,
                tag := some (BidOff.magic, MAGIC_BID), errTag := PErr.invalidMagic }),
    (bidder, { signer := true, writable := true }),
    (vault, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(config, receipt)]
  errAlias := PErr.aliasedAccounts
  read := claimRead
  compute := claimPlan
  fields := fun i _ _ b => if i = 0 then claimConfigWrites b else claimReceiptWrites
  event := fun a _ b => ⟨EVT_CLAIM_QUOTE, a.epochId, a.bid, b.pay, 0⟩
  after := fun a _ b p => if b.pay != 0 then claimTransfer.run a b p else Pure.pure ()

def handleClaimQuote (input : Ptr) : SolanaM Unit := do
  dsl_entry claimQuote LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.Reward.Handlers
