import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DispatchRows
import Percolator.Reward.Impl.Layout
import Percolator.Reward.Records

/-!
# Percolator.Reward.Impl.ClaimQuoteDsl

Op 4 `ClaimQuote`, as one declared handler. SPL Token pays the bidder, then the receipt is closed and its lamports go
to the bidder.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.RewardModule
open LeanSVM.Verify (Query Pubkey splTokenProgId)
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
  check (← same (.field epoch Rec.Epoch.cfgOff) (.account config)) RErr.epochMismatch
  check ((← byte epoch Rec.Epoch.settledOff) == 1) RErr.epochNotEnded
  check (← same (.field receipt Rec.Bid.cfgOff) (.account config)) RErr.epochMismatch
  check (← same (.field receipt Rec.Bid.epochAccOff) (.account epoch)) RErr.epochMismatch
  check (← same (.field receipt Rec.Bid.bidderOff) (.account bidder)) PErr.unauthorized
  check ((← word receipt Rec.Bid.epochIdOff) == (← word epoch Rec.Epoch.epochIdOff)) RErr.epochMismatch
  check (← same (.account vault) (.field config Rec.Reward.quoteVaultOff)) RErr.vaultMismatch
  check (← same (.account quoteMint) (.field config Rec.Reward.quoteMintOff)) RErr.mintMismatch
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  return { pot := ← word epoch Rec.Epoch.potOff
           virtBids := ← word epoch Rec.Epoch.virtBidsOff
           total := ← word epoch Rec.Epoch.totalBidsOff
           bid := ← word receipt Rec.Bid.amountOff
           pending := ← word config Rec.Reward.pendingClaimsOff
           epochId := ← word epoch Rec.Epoch.epochIdOff
           decimals := ← byte config Rec.Reward.quoteDecimalsOff
           bump := ← byte config Rec.Reward.pdaBumpOff }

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

@[inline] def claimConfigWrites (b : ClaimPlan) : Writes := .put Rec.Reward.pendingClaimsOff b.pending .nil

open Claim in
/-- Op 4 (`ClaimQuote`): the bidder takes the quote their bid bought in a settled epoch. Ix data: `[4]`. -/
@[inline] def claimQuote (_now : UInt64) : LeanSVM.Verify.Handler 2 (Fin 9) 1 ClaimRead ClaimPlan where
  targets := fun i => if i = 0 then config else receipt
  specs := [
    (config, { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
               tag := some (0, Rec.Reward.marker), errTag := PErr.invalidMagic }),
    (epoch, { owner := .program, minSize := Rec.Epoch.size, exactSize := some Rec.Epoch.size,
              tag := some (0, Rec.Epoch.marker), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := Rec.Bid.size, exactSize := some Rec.Bid.size,
                tag := some (0, Rec.Bid.marker), errTag := PErr.invalidMagic }),
    (bidder, { signer := true, writable := true }),
    (vault, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(config, receipt)]
  errAlias := PErr.aliasedAccounts
  read := claimRead
  compute := claimPlan
  fields := fun i _ _ b => if i = 0 then claimConfigWrites b else .nil
  event := fun a _ b => ⟨EVT_CLAIM_QUOTE, a.epochId, a.bid, b.pay, 0⟩
  after := fun a _ b p => if b.pay != 0 then claimTransfer.run a b p else Pure.pure ()

/-- `claimQuote`, then the receipt is closed: the bidder gets its lamports. -/
@[inline] def claimAndClose (now : UInt64) : LeanSVM.Verify.Handler 2 (Fin 9) 1 ClaimRead ClaimPlan :=
  (claimQuote now).closes 1 Claim.bidder

def handleClaimQuote (input : Ptr) : SolanaM Unit := do
  dsl_entry claimAndClose LeanSVM.getClockSlot PErr.aliasedAccounts input

/-- Op 4 takes exactly its nine accounts. -/
def claimQuoteEntry : Ptr → SolanaM Unit := LeanSVM.Verify.CheckedDispatch.exactly Claim.count handleClaimQuote

end Percolator.Reward.Handlers
