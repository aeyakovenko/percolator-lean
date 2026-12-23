import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import Percolator.Reward.Impl.Layout

/-!
# Percolator.Reward.Impl.SettleEpochDsl

Op 3 `SettleEpoch`, as one declared handler. The price is booked and then SPL Token burns all the tokens bid. Only
burn mode 0 is accepted.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.RewardModule
open LeanSVM.Verify (Query Pubkey splTokenProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt

accounts Settle := config, epoch, authority, escrow, mint, token

structure SettleRead where
  pot : UInt64
  virtBids : UInt64
  total : UInt64
  endSlot : UInt64
  rate : UInt64
  rollover : UInt64
  pending : UInt64
  epochId : UInt64
  bump : UInt8

structure SettlePlan where
  paid : UInt64
  rollover : UInt64
  pending : UInt64
  rate : UInt64

open Settle LeanSVM.Verify.Query in
@[inline] def settleRead : Query (Fin 6) 1 SettleRead := do
  check ((← byte config RewOff.burnMode) == 0) RErr.badBurnMode
  check ((← word config RewOff.activeQuote) > 0) RErr.epochClosed
  check (← same (.account epoch) (.field config RewOff.activeEpochAcc)) RErr.epochMismatch
  check (← same (.field epoch EpochOff.cfg) (.account config)) RErr.epochMismatch
  check ((← byte epoch EpochOff.settled) == 0) RErr.epochClosed
  check (← same (.account escrow) (.field config RewOff.targetEscrow)) RErr.vaultMismatch
  check (← same (.account mint) (.field config RewOff.targetMint)) RErr.mintMismatch
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  return { pot := ← word epoch EpochOff.quotePot
           virtBids := ← word epoch EpochOff.virtBids
           total := ← word epoch EpochOff.totalBids
           endSlot := ← word epoch EpochOff.endSlot
           rate := ← word config RewOff.reserveRateE6
           rollover := ← word config RewOff.rolloverQuote
           pending := ← word config RewOff.pendingClaims
           epochId := ← word epoch EpochOff.epochId
           bump := ← byte config RewOff.pdaBump }

open LeanSVM.Verify.Query in
/-- The rate for the next epoch: what this one cleared at, never more than twice the old rate. With too few bids the
    old rate stays, and with less than a quarter of the reserve it is halved. -/
@[inline] def nextRate (a : SettleRead) : Scalar UInt64 := do
  let cap := if a.rate ≥ MAX_RATE_E6 / 2 then MAX_RATE_E6 else a.rate * 2
  Scalar.ite (a.total ≥ a.virtBids && a.total > 0 && a.pot > 0)
    (Scalar.ite (a.total / a.pot ≥ 1000000) (Scalar.pure cap) (do
      let cleared ← Scalar.mulDiv a.total 1000000 a.pot
      Scalar.min cap (if cleared < MIN_RATE_E6 then MIN_RATE_E6 else cleared)))
    (Scalar.pure (if a.total > 0 && a.total ≥ a.virtBids / 4 + (a.virtBids % 4 + 3) / 4 then
        if a.rate < MIN_RATE_E6 then MIN_RATE_E6 else if a.rate > MAX_RATE_E6 then MAX_RATE_E6 else a.rate
      else if a.rate / 2 < MIN_RATE_E6 then MIN_RATE_E6 else a.rate / 2))

open LeanSVM.Verify.Query in
@[inline] def settlePlan (a : SettleRead) (slot : UInt64) : Scalar SettlePlan := do
  Scalar.require (slot ≥ a.endSlot) RErr.epochNotEnded
  let bids ← Scalar.add a.total a.virtBids
  let paid ← Scalar.ite (a.total == 0) (Scalar.pure 0) (Scalar.mulDiv a.pot a.total bids)
  let rest ← Scalar.sub a.pot paid
  let rollover ← Scalar.add a.rollover rest
  let pending ← Scalar.add a.pending paid
  let rate ← nextRate a
  return { paid, rollover, pending, rate }

open Settle in
/-- SPL Token `Burn` of all the tokens bid, from the escrow, signed by the reward authority. -/
@[inline] def burnCall : BoundCpiSpecExt (Fin 6) SettleRead SettlePlan :=
  .signed (.account token) token 256 16
    (fun a _ _ => IxBytes.u8 8 (IxBytes.u64 a.total IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons escrow true false <| BoundEntries.cons mint true false <|
      BoundEntries.cons authority false true BoundEntries.nil)
    (fun a _ _ => { tag := TAG_REW_AUTH, seed1 := some (.account config), bump := a.bump })

@[inline] def settleConfigWrites (b : SettlePlan) : Writes :=
  .put RewOff.reserveRateE6 b.rate <| .put RewOff.activeQuote 0 <| .put RewOff.rolloverQuote b.rollover <|
  .put RewOff.pendingClaims b.pending .nil

/-- The first word of the epoch record holds the magic and the settled flag. -/
@[inline] def settleEpochWrites (b : SettlePlan) : Writes :=
  .put EpochOff.magic (MAGIC_EPOCH.toUInt64 + 0x100000000) <| .put EpochOff.quotePaid b.paid .nil

open Settle in
/-- Op 3 (`SettleEpoch`), open to anyone once the epoch is over. Ix data: `[3]`. -/
@[inline] def settleEpoch (_now : UInt64) : LeanSVM.Verify.Handler 2 (Fin 6) 1 SettleRead SettlePlan where
  targets := fun i => if i = 0 then config else epoch
  specs := [
    (config, { writable := true, owner := .program, minSize := RewOff.size, exactSize := some RewOff.size,
               tag := some (RewOff.magic, MAGIC_REWARD), errTag := PErr.invalidMagic }),
    (epoch, { writable := true, owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
              tag := some (EpochOff.magic, MAGIC_EPOCH), errTag := PErr.invalidMagic }),
    (escrow, { writable := true, owner := .account token, minSize := 165 })]
  distinct := [(config, epoch)]
  errAlias := PErr.aliasedAccounts
  read := settleRead
  compute := settlePlan
  fields := fun i _ _ b => if i = 0 then settleConfigWrites b else settleEpochWrites b
  event := fun a _ b => ⟨EVT_SETTLE_EPOCH, a.epochId, b.paid, a.total, b.rate⟩
  after := fun a slot b p => if a.total != 0 then burnCall.toAfter a slot b p else Pure.pure ()

def handleSettleEpoch (input : Ptr) : SolanaM Unit := do
  unroll_entry [BoundCpiSpecExt.signed, BoundCpiSpecExt.toAfter, invokeBoundExt, PdaSpecN.write, IxBytes.u8,
      IxBytes.u64, IxBytes.nil, BoundEntries.cons, BoundEntries.nil]
    (LeanSVM.Verify.Handler.entry settleEpoch LeanSVM.getClockSlot PErr.aliasedAccounts input)

end Percolator.Reward.Handlers
