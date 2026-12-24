-- The statements of the old `Reward/Audit/{Reward,RewardInitBid,RewardLiveness}` and `CrossAudit`, from the new
-- texts. One block per old name. Scratch: run with `lake env lean`.
-- Old name: deriving theorem (in this file, `old_<name>`, from the new promise theorems named).
-- MarketPaysThisReward: InitReward.marketPaysThisReward (the same sentence; records renamed)
-- InitRewardBindsConfigAndPda: old_InitRewardBindsConfigAndPda
-- InitRewardRejectsBadAuthPdaOrReinit: old_InitRewardRejectsBadAuthPdaOrReinit
-- RewardInitBidPromises: the bundle of the two above and the two SubmitBid ones
-- SubmitBidTransfersEscrowAndCreditsReceipt: old_SubmitBidTransfersEscrowAndCreditsReceipt
-- SubmitBidRejectsBadAuthClosedOrAliased: old_SubmitBidRejectsBadAuthClosedOrAliased
-- StartEpochConservesPotAndClearsTerminal: old_StartEpochConservesPotAndClearsTerminal (reserve bid of a small last
--   pot: DeriveReward)
-- StartEpochRejectsActiveEpoch: old_StartEpochRejectsActiveEpoch
-- SettleEpochClearingAndConservation: old_SettleEpochClearingAndConservation, old_settle_arithmetic_parts,
--   old_settle_arithmetic_reserve
-- SettleEpochRejectsEarlyOrSettled: old_SettleEpochRejectsEarlyOrSettled
-- ClaimQuotePayoutAndReceiptClose: old_ClaimQuotePayoutAndReceiptClose; replaced by decision: the claimed-so-far
--   counts and the dust carried over are gone (percolator-lean#409)
-- ClaimQuoteRejectsUnauthorizedOrUnsettled: old_ClaimQuoteRejectsUnauthorizedOrUnsettled
-- SettleEpochForwardLiveness: old_SettleEpochForwardLiveness
-- ClaimQuoteForwardLiveness: old_ClaimQuoteForwardLiveness
-- RewardLedgerReachable: old_RewardLedgerReachable
-- ReachableClaimQuoteForwardLiveness: old_ReachableClaimQuoteForwardLiveness
-- RewardLivenessPromises: the bundle of the four liveness and ledger names above
-- FeeFundedStartEpochViaCore: old_FeeFundedStartEpochViaCore (Reward's part; the other is about Core alone)
-- RewardPromises: the bundle of all the names above
-- RewardCrossPromises: FeeFundedStartEpochViaCore (above) and two examples
-- "A refused call changes nothing" is `Attempt.refused`.
import Percolator.Reward.Proofs.HistoryVault
import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.SubmitBidWorks
import Percolator.Reward.Proofs.SettleEpochPromises

set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Reward
open Percolator.Reward.Records

/-! `InitRewardBindsConfigAndPda`. -/
section
open Percolator.Reward.Audit.InitReward Percolator.Reward.Proofs.InitReward

theorem old_InitRewardBindsConfigAndPda (d : Call) (ok : d.ok) :
    25 ≤ d.ix.size ∧ d.config.signed ∧ rewMagic d.config.before = 0 ∧ d.config.old.owner = d.pid ∧
    d.dex.old.owner = d.core.key ∧ d.market.old.owner = d.core.key ∧
    d.market.before.dex = d.dex.key ∧ d.dex.before.quoteMint = d.quoteMint.key ∧
    d.market.before.rewardRecipient = d.authority.key ∧ AtCanonical d.seeds d.pid d.authority.key ∧
    d.quoteVault.key ≠ d.targetEscrow.key ∧ EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
    EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key ∧ LimitsOk d.epochSlots d.minBatch d.rate ∧
    (∃ bump, CanonicalBump d.seeds d.pid d.authority.key bump ∧
      d.config.after.data.toList = record bump (decimals d.quoteMint.old) (decimals d.targetMint.old)
        d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key
        d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId) ∧
    d.OnlyChanges [d.config.key] := by
  have once := setUpOnce d ok
  have market := marketPaysThisReward d ok
  have vaults := vaultsAreEmpty d ok
  exact ⟨(nothingLeftOut.1 d ok).2, once.1, once.2.2.2.2, once.2.2.1, market.1, market.2.2.2.1,
    market.2.2.2.2.2.2.1, market.2.2.2.2.2.2.2.1, market.2.2.2.2.2.2.2.2.1, market.2.2.2.2.2.2.2.2.2,
    vaults.2.1, vaults.2.2.1, vaults.2.2.2, numbersInRange d ok, configRecords d ok, (nothingElseChanges d ok).2.1⟩

/-! `InitRewardRejectsBadAuthPdaOrReinit`: without the signature, on a used config, with another authority than the
    program's address, short data or numbers out of range, it is refused; a refused call changes nothing. -/
theorem old_InitRewardRejectsBadAuthPdaOrReinit (d : Call)
    (bad : ¬ d.config.signed ∨ rewMagic d.config.before ≠ 0 ∨ ¬ AtCanonical d.seeds d.pid d.authority.key ∨
      d.ix.size < 25 ∨ ¬ LimitsOk d.epochSlots d.minBatch d.rate) : ¬ d.ok ∧ d.committed = d.c := by
  have refused : ¬ d.ok := fun ok => by
    rcases bad with h | h | h | h | h
    · exact h (setUpOnce d ok).1
    · exact h (setUpOnce d ok).2.2.2.2
    · exact h (marketPaysThisReward d ok).2.2.2.2.2.2.2.2.2
    · exact Nat.not_le_of_lt h (nothingLeftOut.1 d ok).2
    · exact h (numbersInRange d ok)
  refine ⟨refused, ?_⟩
  unfold Attempt.committed
  split
  next ran => exact absurd ⟨_, ran⟩ refused
  next => rfl
end

/-! `StartEpochConservesPotAndClearsTerminal`: pinned accounts, the funding gate and the conservation. The reserve bid
    of a last epoch is in the `rewardModule_startEpoch_*` blocks of `DeriveReward`. -/
section
open Percolator.Reward.Audit.StartEpoch Percolator.Reward.Proofs.StartEpoch

theorem old_StartEpochConservesPotAndClearsTerminal (d : Call) (ok : d.ok) :
    d.config.before.activeQuote = 0 ∧ d.core.key = d.config.before.percProg ∧ d.dex.key = d.config.before.dex ∧
    d.market.key = d.config.before.market ∧ d.quoteMint.key = d.config.before.quoteMint ∧
    d.quoteVault.key = d.config.before.quoteVault ∧ d.quoteVault.old.splOwner = d.authority.key ∧
    (d.config.before.minBatch.toNat ≤ d.total ∨ d.over) ∧ 0 < d.total ∧
    d.config.after.activeQuote.toNat = d.pot ∧ d.config.after.rollover.toNat + d.pot = d.total ∧
    d.epoch.after.pot = UInt64.ofNat d.pot := by
  have A := onlyIf.1 d ok
  have shared := potIsConserved d ok
  have opened := (opensTheNextEpoch d ok).1
  exact ⟨A.config.2, A.accounts.1, A.accounts.2.1, A.accounts.2.2.1, A.accounts.2.2.2.1, A.accounts.2.2.2.2.1,
    A.vault.2.2.2, A.pot.2.2.1, A.pot.2.1, shared.1, shared.2, by rw [opened]⟩

/-! `StartEpochRejectsActiveEpoch`. -/
theorem old_StartEpochRejectsActiveEpoch (d : Call) (active : d.config.before.activeQuote ≠ 0) : ¬ d.ok :=
  fun ok => active (onlyIf.1 d ok).config.2
end

/-! `SubmitBidTransfersEscrowAndCreditsReceipt`. -/
section
open Percolator.Reward.Audit.SubmitBid Percolator.Reward.Proofs.SubmitBid

theorem old_SubmitBidTransfersEscrowAndCreditsReceipt (d : Call) (ok : d.ok) :
    9 ≤ d.ix.size ∧ 0 < d.amount ∧ d.bidder.signed ∧ d.epoch.before.settled = 0 ∧
    d.c.slot.toNat < d.epoch.before.endSlot.toNat ∧ d.OwnReceipt ∧
    d.escrow.key = d.config.before.targetEscrow ∧ d.mint.key = d.config.before.targetMint ∧
    d.token.key = splTokenProgId ∧
    Transferred d.c d.committed d.mint.key d.source.key d.escrow.key d.bidder.key d.sent ∧
    d.epoch.after = { d.epoch.before with totalBids := UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount) } ∧
    d.OnlyChanges [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] := by
  have A := onlyIf.1 d ok
  exact ⟨A.data.1, A.data.2, A.signed, A.epoch.2.2.1, A.epoch.2.2.2, A.receipt, A.accounts.1, A.accounts.2.1,
    A.accounts.2.2.2, tokensArrive d ok, (countsTheBid d ok).2.2.2.1, nothingElseChanges d ok⟩

/-! `SubmitBidRejectsBadAuthClosedOrAliased`: the source is never the escrow, since no account is passed twice. -/
theorem old_SubmitBidRejectsBadAuthClosedOrAliased (d : Call)
    (bad : d.ix.size < 9 ∨ d.amount = 0 ∨ ¬ d.bidder.signed ∨ d.epoch.before.settled ≠ 0 ∨
      d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat ∨ ¬ d.OwnReceipt ∨ ¬ d.Distinct) : ¬ d.ok := fun ok => by
  have A := onlyIf.1 d ok
  rcases bad with h | h | h | h | h | h | h
  · exact Nat.not_le_of_lt h A.data.1
  · exact absurd A.data.2 (by rw [h]; exact Nat.lt_irrefl 0)
  · exact h A.signed
  · exact h A.epoch.2.2.1
  · exact Nat.not_le_of_lt A.epoch.2.2.2 h
  · exact h A.receipt
  · exact h A.distinct
end

/-! `SettleEpochClearingAndConservation`, and `SettleEpochRejectsEarlyOrSettled`. -/
section
open Percolator.Reward.Audit.SettleEpoch Percolator.Reward.Proofs.SettleEpoch

theorem old_SettleEpochClearingAndConservation (d : Call) (ok : d.ok) :
    d.epoch.after.settled = 1 ∧ d.config.after.activeQuote = 0 ∧
    d.epoch.after.quotePaid.toNat = d.paid ∧ d.paid ≤ d.epoch.before.pot.toNat ∧
    d.config.after.pendingClaims.toNat = d.config.before.pendingClaims.toNat + d.paid ∧
    d.config.after.rollover.toNat + d.paid = d.config.before.rollover.toNat + d.epoch.before.pot.toNat ∧
    (d.config.before.activeQuote = d.epoch.before.pot →
      d.config.after.activeQuote.toNat + d.config.after.rollover.toNat + d.config.after.pendingClaims.toNat =
      d.config.before.activeQuote.toNat + d.config.before.rollover.toNat +
        d.config.before.pendingClaims.toNat) ∧
    (d.epoch.before.totalBids = 0 → d.paid = 0) ∧
    (MIN_RATE_E6.toNat ≤ d.config.before.rate.toNat → d.config.before.rate.toNat ≤ MAX_RATE_E6.toNat →
      MIN_RATE_E6.toNat ≤ d.config.after.rate.toNat ∧ d.config.after.rate.toNat ≤ MAX_RATE_E6.toNat) := by
  have shared := potIsShared d ok
  have settled := (settlesTheEpoch d ok).1
  have only := (nothingElseChanges d ok).1
  have rate := setsTheNextRate d ok
  have zero : d.config.after.activeQuote = 0 := by rw [only]
  have most : d.paid ≤ d.epoch.before.pot.toNat := by
    unfold Call.paid
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (_ + _)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  refine ⟨by rw [settled], zero, shared.1, most, shared.2.1, shared.2.2, fun same => ?_, fun none => ?_,
    fun low high => ?_⟩
  · rw [zero, same, UInt64.toNat_zero]
    omega
  · unfold Call.paid
    rw [none, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div]
  · rw [rate.1]
    exact ⟨(rate.2 low high).1, (rate.2 low high).2.1⟩

theorem old_SettleEpochRejectsEarlyOrSettled (d : Call)
    (bad : d.config.before.activeQuote = 0 ∨ d.epoch.before.settled ≠ 0 ∨
      d.c.slot.toNat < d.epoch.before.endSlot.toNat) : ¬ d.ok := fun ok => by
  have A := onlyIf d ok
  rcases bad with h | h | h
  · exact absurd A.config.2.2.1 (by rw [h]; exact Nat.lt_irrefl 0)
  · exact h A.epoch.2.2.1
  · exact Nat.not_le_of_lt h A.epoch.2.2.2

/-! The same, its two sentences of arithmetic: the bidders' parts add up to no more than what is owed them, which is no
    more than the pot; and the reserve bid keeps its part of the pot. -/
theorem old_settle_arithmetic_parts (pot virtual : Nat) (bids : List Nat) :
    (bids.map fun b => pot * b / (bids.sum + virtual)).sum ≤ pot * bids.sum / (bids.sum + virtual) ∧
    pot * bids.sum / (bids.sum + virtual) ≤ pot := by
  have parts (total : Nat) : ∀ l : List Nat, (l.map fun b => pot * b / total).sum ≤ pot * l.sum / total := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons b l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
      rcases Nat.eq_zero_or_pos total with zero | positive
      · simp [zero]
      refine (Nat.le_div_iff_mul_le positive).mpr ?_
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  refine ⟨parts _ bids, Nat.div_le_of_le_mul ?_⟩
  rw [Nat.mul_comm (_ + _)]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem old_settle_arithmetic_reserve (pot bids virtual : Nat) :
    virtual * pot ≤ (virtual + bids) * (pot - pot * bids / (bids + virtual)) := by
  have most : pot * bids / (bids + virtual) ≤ pot := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (bids + virtual)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have floor := Nat.div_mul_le_self (pot * bids) (bids + virtual)
  rw [Nat.add_comm virtual, Nat.mul_sub, Nat.mul_comm (bids + virtual) (pot * bids / (bids + virtual))]
  have all : (bids + virtual) * pot = pot * bids + virtual * pot := by
    rw [Nat.add_mul, Nat.mul_comm bids]
  omega
end

/-! `ClaimQuotePayoutAndReceiptClose` without the claimed-so-far counts and the dust carried over (both gone), and
    `ClaimQuoteRejectsUnauthorizedOrUnsettled`. -/
section
open Percolator.Reward.Audit.ClaimQuote Percolator.Reward.Proofs.ClaimQuote

theorem old_ClaimQuotePayoutAndReceiptClose (d : Call) (ok : d.ok) :
    d.receipt.Closed ∧
    d.bidder.new.lamports.toNat = d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat ∧
    d.config.after = { d.config.before with pendingClaims := d.config.before.pendingClaims - UInt64.ofNat d.pay } ∧
    (d.pay ≠ 0 → Transferred d.c d.committed d.quoteMint.key d.vault.key d.bidderTok.key d.authority.key
      (UInt64.ofNat d.pay)) ∧
    d.OnlyChanges ([d.config.key, d.receipt.key, d.bidder.key] ++
      if d.pay = 0 then [] else [d.vault.key, d.bidderTok.key]) :=
  ⟨(closesTheReceipt d ok).1, (closesTheReceipt d ok).2.1, (owesLess d ok).1, tokensArrive d ok,
    nothingElseChanges d ok⟩

theorem old_ClaimQuoteRejectsUnauthorizedOrUnsettled (d : Call)
    (bad : ¬ d.bidder.signed ∨ d.epoch.before.settled ≠ 1 ∨
      byteArrayReadU32 d.receipt.old.data 0 ≠ Percolator.Reward.Rec.Bid.marker ∨
      d.receipt.before.bidder ≠ d.bidder.key ∨
      ¬ d.Distinct) : ¬ d.ok := fun ok => by
  have A := onlyIf.1 d ok
  rcases bad with h | h | h | h | h
  · exact h A.signed
  · exact h A.epoch.2.2
  · exact h A.receipt.1.2.2.2
  · exact h A.receipt.2.2.2.1
  · exact h A.distinct
end

/-! `SettleEpochForwardLiveness` and `ClaimQuoteForwardLiveness`: in burn mode, which is the only one. -/
theorem old_SettleEpochForwardLiveness (d : Percolator.Reward.Audit.SettleEpoch.Call) (allowed : d.Allowed)
    (grants : d.Grants) (ready : d.TokensReady) : d.ok :=
  Percolator.Reward.Proofs.SettleEpoch.works d allowed grants ready

theorem old_ClaimQuoteForwardLiveness (d : Percolator.Reward.Audit.ClaimQuote.Call) (allowed : d.Allowed)
    (grants : d.Grants) (ready : d.TokensReady) : d.ok :=
  Percolator.Reward.Proofs.ClaimQuote.works d allowed grants ready

/-! `RewardLedgerReachable`: the invariant over histories. -/
section
open Percolator.Reward.Audit.History

theorem old_RewardLedgerReachable : VaultCoversDebts ∧ BidsCounted ∧ SharesCovered ∧ EscrowHoldsBids :=
  ⟨Percolator.Reward.Proofs.History.vaultCoversDebts, Percolator.Reward.Proofs.History.bidsCounted,
    Percolator.Reward.Proofs.History.sharesCovered, Percolator.Reward.Proofs.History.escrowHoldsBids⟩

/-! `ReachableClaimQuoteForwardLiveness`. -/
theorem old_ReachableClaimQuoteForwardLiveness : ClaimNeverStuck := Percolator.Reward.Proofs.History.claimNeverStuck
end

/-! `FeeFundedStartEpochViaCore`, part 2, as far as Reward goes: what the claim brings into the quote vault. Part 1 is
    a sentence about Core's `ClaimReward` alone. -/
theorem old_FeeFundedStartEpochViaCore : Percolator.Reward.Audit.StartEpoch.ClaimArrives :=
  Percolator.Reward.Proofs.StartEpoch.claimArrives
