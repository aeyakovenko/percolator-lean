import Percolator.Reward.Impl.InitReward
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.TransactionHandler
import Percolator.Reward.Records

/-!
# Percolator.Reward.Impl.SettleEpoch

Op 3 `SettleEpoch`, as one declared handler. The price is booked and then SPL Token burns all the tokens bid.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.Reward
open LeanSVM.Verify (Query Pubkey splTokenProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite

accounts Settle := config, epoch, authority, escrow, burnTo, token

structure SettleRead where
  pot : UInt64
  virtBids : UInt64
  total : UInt64
  endSlot : UInt64
  rate : UInt64
  minRate : UInt64
  rollover : UInt64
  pending : UInt64
  epochId : UInt64
  sol : Bool

structure SettlePlan where
  paid : UInt64
  rollover : UInt64
  pending : UInt64
  rate : UInt64
  first : UInt8
  word : UInt64
  last : UInt8

/-- The 10 bytes that destroy `total` tokens: `UnwrapLamports` `[45, 1, total]` for wrapped SOL, else `Burn`
    `[8, total, 0]`, whose last byte the token program ignores. So one call site sends both. -/
@[inline] def destroyData (sol : Bool) (total : UInt64) : UInt8 × UInt64 × UInt8 :=
  (if sol then 45 else 8, if sol then total <<< 8 ||| 1 else total, if sol then (total >>> 56).toUInt8 else 0)

open Settle LeanSVM.Verify.Query in
@[inline] def settleRead : Query (Fin 6) 1 SettleRead := do
  check ((← word config Rec.Reward.activeQuoteOff) > 0) RErr.epochClosed
  check (← same (.account epoch) (.field config Rec.Reward.activeEpochAccOff)) RErr.epochMismatch
  check (← same (.field epoch Rec.Epoch.cfgOff) (.account config)) RErr.epochMismatch
  check ((← byte epoch Rec.Epoch.settledOff) == 0) RErr.epochClosed
  check (← same (.account escrow) (.field config Rec.Reward.targetEscrowOff)) RErr.vaultMismatch
  let sol ← keyEqConst (.field config Rec.Reward.targetMintOff) wrappedSol
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  let total ← word epoch Rec.Epoch.totalBidsOff
  -- The burn account: for wrapped SOL the incinerator, else the target mint, alive if something was bid.
  let isMint ← same (.account burnTo) (.field config Rec.Reward.targetMintOff)
  let burnsAt ← keyEqConst (.account burnTo) incinerator
  check (sol || total == 0 || (← lamports burnTo) != 0) Err.accountNotRentExempt
  check (sol || isMint) RErr.mintMismatch
  check (!sol || burnsAt) RErr.mintMismatch
  return { pot := ← word epoch Rec.Epoch.potOff
           virtBids := ← word epoch Rec.Epoch.virtBidsOff
           total
           endSlot := ← word epoch Rec.Epoch.endSlotOff
           rate := ← word config Rec.Reward.rateOff
           minRate := ← word config Rec.Reward.minRateOff
           rollover := ← word config Rec.Reward.rolloverOff
           pending := ← word config Rec.Reward.pendingClaimsOff
           epochId := ← word epoch Rec.Epoch.epochIdOff
           sol }

open LeanSVM.Verify.Query in
/-- The rate for the next epoch: what this one cleared at, never more than twice the old rate, and never below the
    lowest rate. With too few bids the old rate stays, and with less than a quarter of the reserve it is halved. -/
@[inline] def nextRate (a : SettleRead) : Scalar UInt64 := do
  let cap := if a.rate ≥ MAX_RATE_E6 / 2 then MAX_RATE_E6 else a.rate * 2
  Scalar.ite (a.total ≥ a.virtBids && a.total > 0 && a.pot > 0)
    (Scalar.ite (a.total / a.pot ≥ 1000000) (Scalar.pure cap) (do
      let cleared ← Scalar.mulDiv a.total 1000000 a.pot
      Scalar.min cap (if cleared < a.minRate then a.minRate else cleared)))
    (Scalar.pure (if a.total > 0 && a.total ≥ a.virtBids / 4 + (a.virtBids % 4 + 3) / 4 then
        if a.rate < a.minRate then a.minRate else if a.rate > MAX_RATE_E6 then MAX_RATE_E6 else a.rate
      else if a.rate / 2 < a.minRate then a.minRate else a.rate / 2))

open LeanSVM.Verify.Query in
@[inline] def settlePlan (a : SettleRead) (slot : UInt64) : Scalar SettlePlan := do
  Scalar.require (slot ≥ a.endSlot) RErr.epochNotEnded
  let bids ← Scalar.add a.total a.virtBids
  let paid ← Scalar.ite (a.total == 0) (Scalar.pure 0) (Scalar.mulDiv a.pot a.total bids)
  let rest ← Scalar.sub a.pot paid
  let rollover ← Scalar.add a.rollover rest
  let pending ← Scalar.add a.pending paid
  let rate ← nextRate a
  let (first, word, last) := destroyData a.sol a.total
  return { paid, rollover, pending, rate, first, word, last }

/-- The reward authority `["rewm", config]`, at the bump the config stores. It owns the escrow. -/
def settleAuthority : PdaCheck (Fin 6) :=
  { tag := TAG_REW_AUTH, seed1 := .account Settle.config, account := Settle.authority }

open Settle in
/-- Destroys all the tokens bid, from the escrow, signed by the reward authority: SPL Token `Burn` with the target mint,
    or for wrapped SOL, which cannot be burned, `UnwrapLamports` to the incinerator. Both take the same accounts. -/
@[inline] def burnCall : BoundCpiSpecExt (Fin 6) SettleRead SettlePlan :=
  .unsigned (.account token) token 256 16
    (fun _ _ b => IxBytes.u8 b.first (IxBytes.u64 b.word (IxBytes.u8 b.last IxBytes.nil)))
    (fun _ _ _ => BoundEntries.cons escrow true false <| BoundEntries.cons burnTo true false <|
      BoundEntries.cons authority false true BoundEntries.nil)

@[inline] def settleConfigWrites (b : SettlePlan) : Writes :=
  .put Rec.Reward.rateOff b.rate <| .put Rec.Reward.activeQuoteOff 0 <| .put Rec.Reward.rolloverOff b.rollover <|
  .put Rec.Reward.pendingClaimsOff b.pending .nil

/-- The first word of the epoch record holds the magic and the settled flag. -/
@[inline] def settleEpochWrites (b : SettlePlan) : Writes :=
  .put 0 (Rec.Epoch.marker.toUInt64 + 0x100000000) <| .put Rec.Epoch.quotePaidOff b.paid .nil

open Settle in
/-- Op 3 (`SettleEpoch`), open to anyone once the epoch is over. Ix data: `[3]`. After the writes it destroys the
    tokens, if anything was bid. -/
@[inline] def settleEpoch (signer : PdaSigner (Fin 6)) (_now : UInt64) :
    LeanSVM.Verify.Handler 2 (Fin 6) 1 SettleRead SettlePlan where
  targets := fun i => if i = 0 then config else epoch
  specs := [
    (config, { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
               tag := some (0, Rec.Reward.marker), errTag := PErr.invalidMagic }),
    (epoch, { writable := true, owner := .program, minSize := Rec.Epoch.size, exactSize := some Rec.Epoch.size,
              tag := some (0, Rec.Epoch.marker), errTag := PErr.invalidMagic }),
    (escrow, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(config, epoch)]
  errAlias := PErr.aliasedAccounts
  read := settleRead
  compute := settlePlan
  fields := fun i _ _ b => if i = 0 then settleConfigWrites b else settleEpochWrites b
  after := fun a slot b p => do
    if a.total != 0 then burnCall.toAfterSigned signer a slot b p
  event := fun a _ b => ⟨EVT_SETTLE_EPOCH, a.epochId, b.paid, a.total, b.rate⟩

def handleSettleEpoch (input : Ptr) : SolanaM Unit := do
  unroll_entry (LeanSVM.Verify.Handler.entryPda (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff)
    settleEpoch PErr.aliasedAccounts (input := input))

/-- Op 3 takes exactly its six accounts. -/
def settleEpochEntry : Ptr → SolanaM Unit := LeanSVM.Verify.CheckedDispatch.exactly Settle.count handleSettleEpoch

end Percolator.Reward.Handlers
