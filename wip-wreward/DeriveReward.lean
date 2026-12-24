-- Old protected Reward promises, derived from the new texts. Scratch: run with `lake env lean`.
-- Old protected name: deriving theorem (in this file).
-- rewardModule_deposit_claim_conserved: old_deposit_conserved, old_claim_conserved; of the other clauses: only
--   instructions 0 to 4 are accepted: `certified_rewardModule_unknown_opcode_rejects` (from 5, of the certified
--   program); the pot is split without loss: `SettleEpoch.PotIsShared`; the claims of an epoch stay within its pot:
--   `History.ClaimsWithinPot`, and within what the settle owes the bidders: old_claims_within_paid, claims_within_settle;
--   the rest was about the old record layout
-- the recreated rows also: old_startEpoch_recreated_works, old_startEpoch_recreated_epoch
-- rewardModule_startEpoch_requires_vault_owner: old_startEpoch_requires_vault_owner
-- startEpochTail_terminal_dust_succeeds: old_startEpoch_small_last_pot (a small last pot is taken, not refused) with
--   old_startEpoch_recreated_succeeds
-- startEpochTail_*_dust_succeeds, rewardModule_startEpoch_resolved_submin_clears: old_startEpoch_small_last_pot
-- rewardModule_startEpoch_recreated_clears: old_startEpoch_recreated_clears
-- rewardModule_startEpoch_recreated_submin_clears: old_startEpoch_recreated_submin_clears,
--   old_startEpoch_recreated_succeeds
-- rewardModule_virtBids_rejects_overcap: old_virtBids_and_maxEpochPot
-- rewardModule_maxEpochPot_at_maxRate: helper (old_virtBids_and_maxEpochPot bounds the same)
-- rewardModule_nextReserveRate_virtZero_ok: old_nextReserveRate_virtZero
-- reward_resolved_submin_zero_virt_clears: old_resolved_submin_zero_virt_clears
-- rewardModule_init_pins_authorities: old_init_pins_authorities
-- rewardModule_token2022_rejects_unsafe_extensions: old_token2022_rejected (stronger)
-- rewardModule_startEpoch_excess_rollover_conserved, rewardModule_startEpoch_never_belowMinBatch_at_maxRate:
--   old_startEpoch_excess_rollover_and_never_belowMinBatch
-- claim_reaches_transfer, paying_claim (PromiseRewardClaimFwd): old_claim_reaches_transfer
-- RewardResolvedDrain: old_resolved_drain
import Percolator.Reward.Proofs.SettleEpochWorks
import Percolator.Reward.Proofs.ClaimQuoteWorks
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Reward.Proofs.InitRewardPromises
import Percolator.Reward.Proofs.SubmitBidPromises

set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Reward
open Percolator.Reward.Records

/-! `rewardModule_deposit_claim_conserved`, bid: signed by the bidder, a running, unsettled, current epoch. -/
section
open Percolator.Reward.Audit.SubmitBid Percolator.Reward.Proofs.SubmitBid

theorem old_deposit_conserved (d : Call) (ok : d.ok) : d.bidder.signed ∧ 0 < d.config.before.activeQuote.toNat ∧
    d.epoch.before.settled = 0 ∧ d.config.before.activeEpochAcc = d.epoch.key := by
  have A := onlyIf.1 d ok
  exact ⟨A.signed, A.config.2.1, A.epoch.2.2.1, A.config.2.2⟩
end

/-! The same, claim: settled epoch, receipt of this reward, epoch, bidder and epoch number, pinned vault. -/
section
open Percolator.Reward.Audit.ClaimQuote Percolator.Reward.Proofs.ClaimQuote

theorem old_claim_conserved (d : Call) (ok : d.ok) : d.bidder.signed ∧ d.epoch.before.settled = 1 ∧
    d.receipt.old.owner = d.pid ∧
    d.receipt.before.cfg = d.config.key ∧ d.receipt.before.epochAcc = d.epoch.key ∧
    d.receipt.before.bidder = d.bidder.key ∧ d.receipt.before.epochId = d.epoch.before.epochId ∧
    d.vault.key = d.config.before.quoteVault := by
  have A := onlyIf.1 d ok
  exact ⟨A.signed, A.epoch.2.2, A.receipt.1.2.1, A.receipt.2.1, A.receipt.2.2.1, A.receipt.2.2.2.1,
    A.receipt.2.2.2.2, A.accounts.1⟩
end

/-! `rewardModule_startEpoch_requires_vault_owner`. -/
section
open Percolator.Reward.Audit.StartEpoch Percolator.Reward.Proofs.StartEpoch

theorem old_startEpoch_requires_vault_owner (d : Call) (ok : d.ok) : 165 ≤ d.quoteVault.old.data.size ∧
    d.quoteVault.old.splOwner = d.authority.key := by
  have A := onlyIf.1 d ok
  exact ⟨A.vault.2.2.1, A.vault.2.2.2⟩

/-! `startEpochTail_*_dust_succeeds` and `rewardModule_startEpoch_resolved_submin_clears`: a small last pot is taken
    whole, with no reserve bid and nothing rolled over. -/
theorem old_startEpoch_small_last_pot (d : Call) (ok : d.ok) (dust : d.dust) : d.epoch.after.virtBids = 0 ∧
    d.epoch.after.pot.toNat = d.total ∧
    d.config.after.activeQuote.toNat = d.total ∧ d.config.after.rollover.toNat = 0 := by
  have A := onlyIf.1 d ok
  have pot : d.pot = d.total := by
    unfold Call.pot
    exact ite_eq_left (Or.inl dust)
  have virt : d.virtBids = 0 := by
    unfold Call.virtBids
    exact ite_eq_left dust
  have kept := potIsConserved d ok
  have opened := (opensTheNextEpoch d ok).1
  rw [opened]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [virt]
    rfl
  · change (UInt64.ofNat d.pot).toNat = d.total
    rw [pot, UInt64.toNat_ofNat', Nat.mod_eq_of_lt A.pot.1]
  · rw [kept.1, pot]
  · have := kept.2
    omega

/-! `rewardModule_startEpoch_recreated_clears`: a market that was replaced is not claimed from. -/
theorem old_startEpoch_recreated_clears (d : Call) (ok : d.ok) (replaced : ¬ d.live) : d.calls = [] := by
  have claim : d.claim = 0 := by
    unfold Call.claim
    exact ite_eq_right replaced
  have made := claimsWhatAccrued d ok
  rw [ite_eq_left claim] at made
  exact made

/-! `rewardModule_startEpoch_recreated_submin_clears`: the market was replaced and less than a batch is rolled over:
    nothing is claimed, the call succeeds, and the next epoch takes all of it with no reserve bid. -/
theorem old_startEpoch_recreated_submin_clears (d : Call) (ok : d.ok) (replaced : ¬ d.live)
    (small : d.config.before.rollover.toNat < d.config.before.minBatch.toNat) :
    d.calls = [] ∧ d.epoch.after.virtBids = 0 ∧ d.epoch.after.pot.toNat = d.config.before.rollover.toNat ∧
    d.config.after.activeQuote.toNat = d.config.before.rollover.toNat ∧ d.config.after.rollover.toNat = 0 := by
  have A := onlyIf.1 d ok
  have claim : d.claim = 0 := by
    unfold Call.claim
    exact ite_eq_right replaced
  have total : d.total = d.config.before.rollover.toNat := by
    unfold Call.total
    rw [claim, UInt64.toNat_zero, Nat.add_zero]
  have dust : d.dust := ⟨Or.inl replaced, Or.inl (by omega)⟩
  have pot : d.pot = d.total := by
    unfold Call.pot
    exact ite_eq_left (Or.inl dust)
  have virt : d.virtBids = 0 := by
    unfold Call.virtBids
    exact ite_eq_left dust
  have made := claimsWhatAccrued d ok
  rw [ite_eq_left claim] at made
  have kept := potIsConserved d ok
  have opened := (opensTheNextEpoch d ok).1
  refine ⟨made, by rw [opened, virt]; rfl, ?_, by rw [kept.1, pot, total], by have := kept.2; omega⟩
  rw [opened]
  change (UInt64.ofNat d.pot).toNat = _
  rw [pot, UInt64.toNat_ofNat', Nat.mod_eq_of_lt A.pot.1, total]

theorem old_startEpoch_recreated_succeeds (d : Call) (allowed : d.Allowed) (grants : d.Grants) (core : d.CoreAccepts)
    : d.ok :=
  works d allowed grants core

/-! `rewardModule_virtBids_rejects_overcap` and `rewardModule_maxEpochPot_at_maxRate`: the reserve bid stays below
    `2^62`. -/
theorem old_virtBids_and_maxEpochPot (d : Call) (ok : d.ok) : d.virtBids ≤ MAX_VIRT_BIDS.toNat := by
  have A := onlyIf.1 d ok
  have small := A.pot.1
  have most : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
  rw [most]
  unfold Call.virtBids
  split
  · omega
  next usual =>
    unfold Call.pot
    simp only [usual, false_or]
    split
    next low =>
      have := Nat.mul_le_mul (Nat.le_of_lt_succ (show d.total < (2 ^ 64 - 1) + 1 by omega))
        (Nat.le_of_lt_succ (show d.config.before.rate.toNat < 249999 + 1 by omega))
      omega
    next high =>
      have cap := Nat.mul_le_mul_right d.config.before.rate.toNat
        (Nat.min_le_right d.total (MAX_VIRT_BIDS.toNat * 1000000 / d.config.before.rate.toNat))
      have back := Nat.div_mul_le_self (MAX_VIRT_BIDS.toNat * 1000000) d.config.before.rate.toNat
      have := Nat.le_trans cap back
      rw [most] at this
      omega
end

/-! `rewardModule_nextReserveRate_virtZero_ok`: from a rate within its bounds the next one is within them. -/
section
open Percolator.Reward.Audit.SettleEpoch Percolator.Reward.Proofs.SettleEpoch

theorem old_nextReserveRate_virtZero (d : Call) (ok : d.ok) (low : MIN_RATE_E6.toNat ≤ d.config.before.rate.toNat)
    (high : d.config.before.rate.toNat ≤ MAX_RATE_E6.toNat) :
    MIN_RATE_E6.toNat ≤ d.config.after.rate.toNat ∧ d.config.after.rate.toNat ≤ MAX_RATE_E6.toNat := by
  have next := setsTheNextRate d ok
  rw [next.1]
  exact ⟨(next.2 low high).1, (next.2 low high).2.1⟩

/-! `reward_resolved_submin_zero_virt_clears`: with no reserve bid, any bid takes the whole pot. -/
theorem old_resolved_submin_zero_virt_clears (d : Call) (ok : d.ok) (bid : d.epoch.before.totalBids ≠ 0) (none :
    d.epoch.before.virtBids = 0) :
    d.paid = d.epoch.before.pot.toNat ∧ d.config.after.rollover = d.config.before.rollover := by
  have positive : 0 < d.epoch.before.totalBids.toNat := Nat.pos_of_ne_zero fun h => bid (UInt64.toNat_inj.mp h)
  have paid : d.paid = d.epoch.before.pot.toNat := by
    unfold Call.paid
    rw [none, UInt64.toNat_zero, Nat.add_zero, Nat.mul_div_cancel _ positive]
  have shared := (potIsShared d ok).2.2
  rw [paid] at shared
  exact ⟨paid, UInt64.toNat_inj.mp (by omega)⟩
end

/-! `rewardModule_init_pins_authorities`: the config signed and was unused; the record holds the accounts that were
    checked. -/
section
open Percolator.Reward.Audit.InitReward Percolator.Reward.Proofs.InitReward

theorem old_init_pins_authorities (d : Call) (ok : d.ok) : d.config.signed ∧ d.config.old.owner = d.pid ∧ rewMagic
    d.config.before = 0 ∧
    (∃ bump, CanonicalBump d.seeds d.pid d.authority.key bump ∧
      d.config.after.data.toList = record bump (decimals d.quoteMint.old) (decimals d.targetMint.old)
        d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key
        d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId) := by
  have once := setUpOnce d ok
  exact ⟨once.1, once.2.2.1, once.2.2.2.2, configRecords d ok⟩

/-! `rewardModule_token2022_rejects_unsafe_extensions`: stronger. No Token-2022 mint or account is accepted at all. -/
theorem old_token2022_rejected (d : Call) (ok : d.ok) : d.token.key = splTokenProgId ∧ d.quoteMint.old.owner =
    splTokenProgId ∧
    d.targetMint.old.owner = splTokenProgId := by
  have vaults := vaultsAreEmpty d ok
  have mints := mintsAreUsable d ok
  exact ⟨vaults.1, mints.1.1, mints.2.1.1⟩
end

/-! `rewardModule_startEpoch_excess_rollover_conserved` and `rewardModule_startEpoch_never_belowMinBatch_at_maxRate`:
    at the highest rate
    the pot is capped, the rest rolls over, and a batch that setup allows still fits in the pot. -/
section
open Percolator.Reward.Audit.StartEpoch Percolator.Reward.Proofs.StartEpoch

theorem old_startEpoch_excess_rollover_and_never_belowMinBatch (d : Call) (ok : d.ok) (rate : d.config.before.rate =
    1000000000000) (usual : ¬ d.dust) :
    d.config.after.activeQuote.toNat = min d.total 4611686018427 ∧
    d.config.after.rollover.toNat + min d.total 4611686018427 = d.total ∧
    (d.config.before.minBatch.toNat ≤ 4611686018427 → d.config.before.minBatch.toNat ≤ d.total →
      d.config.before.minBatch.toNat ≤ d.config.after.activeQuote.toNat) := by
  have pot : d.pot = min d.total 4611686018427 := by
    unfold Call.pot
    have high : ¬ d.config.before.rate.toNat < 250000 := by
      rw [rate]
      decide
    simp only [usual, high, or_self, ite_false]
    rw [rate]
    have cap : MAX_VIRT_BIDS.toNat * 1000000 / (1000000000000 : UInt64).toNat = 4611686018427 := by decide
    rw [cap]
  have kept := potIsConserved d ok
  rw [pot] at kept
  refine ⟨kept.1, kept.2, fun small enough => ?_⟩
  rw [kept.1]
  omega
end

/-! `PromiseRewardClaimFwd` (`claim_reaches_transfer`, `paying_claim`): a ready claim goes through, transfer included.
    The internal state at the transfer is a helper of the old proof. -/
theorem old_claim_reaches_transfer (d : Percolator.Reward.Audit.ClaimQuote.Call) (allowed : d.Allowed) (grants :
    d.Grants)
    (ready : d.TokensReady) : d.ok :=
  Percolator.Reward.Proofs.ClaimQuote.works d allowed grants ready

/-! `RewardResolvedDrain`: with no reserve bid a positive bid takes all of the pot. -/
theorem old_resolved_drain (d : Percolator.Reward.Audit.SettleEpoch.Call) (bid : d.epoch.before.totalBids ≠ 0)
    (none : d.epoch.before.virtBids = 0) : d.paid = d.epoch.before.pot.toNat := by
  have positive : 0 < d.epoch.before.totalBids.toNat := Nat.pos_of_ne_zero fun h => bid (UInt64.toNat_inj.mp h)
  unfold Percolator.Reward.Audit.SettleEpoch.Call.paid
  rw [none, UInt64.toNat_zero, Nat.add_zero, Nat.mul_div_cancel _ positive]

/-! The two "recreated market" rows, the success half without any assumption about the Core: nothing is claimed. -/
section
open Percolator.Reward.Audit.StartEpoch Percolator.Reward.Proofs.StartEpoch

theorem old_startEpoch_recreated_works (d : Call) (allowed : d.Allowed) (replaced : ¬ d.live) : d.ok := by
  have claim : d.claim = 0 := by
    unfold Call.claim
    exact ite_eq_right replaced
  exact works d allowed (fun some => absurd claim some) (fun some => absurd claim some)

/-- What the next epoch holds: the pot and the reserve bid of the page, of the rolled over amount alone. -/
theorem old_startEpoch_recreated_epoch (d : Call) (ok : d.ok) (replaced : ¬ d.live) :
    d.total = d.config.before.rollover.toNat ∧ d.config.after.activeQuote.toNat = d.pot ∧
    d.config.after.rollover.toNat + d.pot = d.config.before.rollover.toNat ∧
    d.epoch.after.pot = UInt64.ofNat d.pot ∧ d.epoch.after.virtBids = UInt64.ofNat d.virtBids := by
  have claim : d.claim = 0 := by
    unfold Call.claim
    exact ite_eq_right replaced
  have total : d.total = d.config.before.rollover.toNat := by
    unfold Call.total
    rw [claim, UInt64.toNat_zero, Nat.add_zero]
  have kept := potIsConserved d ok
  refine ⟨total, kept.1, by omega, ?_⟩
  rw [(opensTheNextEpoch d ok).1]
  exact ⟨rfl, rfl⟩
end

/-! `rewardModule_deposit_claim_conserved`, the arithmetic: the shares of any bids of an epoch add up to at most what
`SettleEpoch` owes the bidders (`SettleEpoch.PotIsShared`: that is `quotePaid`, and it is at most the pot). -/
section
open Percolator.Reward.Audit

/-- Rounding each share down never pays more than rounding down once. -/
theorem old_claims_within_paid (pot total reserve : Nat) (bids : List Nat) (within : bids.sum ≤ total) :
    (bids.map fun bid => pot * bid / (total + reserve)).sum ≤ pot * total / (total + reserve) := by
  have parts : ∀ l : List Nat, (l.map fun bid => pot * bid / (total + reserve)).sum ≤
      pot * l.sum / (total + reserve) := by
    intro l
    induction l with
    | nil => simp
    | cons bid rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
      rcases Nat.eq_zero_or_pos (total + reserve) with zero | positive
      · simp [zero]
      rw [Nat.le_div_iff_mul_le positive, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  exact Nat.le_trans (parts bids) (Nat.div_le_div_right (Nat.mul_le_mul_left _ within))

/-- The same for the calls: claims on the epoch as a settle left it, whose receipts say no more than the epoch counted
(`History.BidsCounted`), are together within what that settle owes. -/
theorem claims_within_settle (settle : SettleEpoch.Call) (ran : settle.ok) (claims : List ClaimQuote.Call)
    (settled : ∀ d ∈ claims, d.epoch.before = settle.epoch.after)
    (counted : (claims.map fun d => d.receipt.before.amount.toNat).sum ≤ settle.epoch.before.totalBids.toNat) :
    (claims.map ClaimQuote.Call.pay).sum ≤ settle.paid := by
  have record := (Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch settle ran).1
  have each : ∀ d ∈ claims, d.pay ≤ settle.epoch.before.pot.toNat * d.receipt.before.amount.toNat /
      (settle.epoch.before.totalBids.toNat + settle.epoch.before.virtBids.toNat) := by
    intro d member
    have share : d.share = settle.epoch.before.pot.toNat * d.receipt.before.amount.toNat /
        (settle.epoch.before.totalBids.toNat + settle.epoch.before.virtBids.toNat) := by
      unfold ClaimQuote.Call.share
      rw [settled d member, record]
    unfold ClaimQuote.Call.pay
    split <;> omega
  have summed : (claims.map ClaimQuote.Call.pay).sum ≤ ((claims.map fun d => d.receipt.before.amount.toNat).map
      fun bid => settle.epoch.before.pot.toNat * bid /
        (settle.epoch.before.totalBids.toNat + settle.epoch.before.virtBids.toNat)).sum := by
    clear counted settled
    induction claims with
    | nil => simp
    | cons d rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (each d (List.mem_cons_self ..))
        (ih fun x member => each x (List.mem_cons_of_mem _ member))
  unfold SettleEpoch.Call.paid
  exact Nat.le_trans summed (old_claims_within_paid _ _ _ _ counted)
end
