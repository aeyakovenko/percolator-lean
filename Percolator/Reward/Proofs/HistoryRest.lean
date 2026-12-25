import Percolator.Reward.Proofs.HistoryInit
import Percolator.Reward.Proofs.SubmitBidPromises
import Percolator.Reward.Proofs.SettleEpochDestination
import Percolator.Reward.Proofs.ClaimQuotePromises

/-!
# Percolator.Reward.Proofs.HistoryRest

`SubmitBid`, `SettleEpoch` and `ClaimQuote` in a history. Besides their records they change only token accounts, a
mint and the bidder's lamports, so their promises are all that is needed.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Reward

/-- An account of SPL Token is not one of the program's. -/
theorem not_token {pid k : Pubkey} {c : Chain} (program : pid ≠ splTokenProgId) (own : (c.acctOrEmpty k).owner = pid)
    (token : (c.acctOrEmpty k).owner = splTokenProgId) : False :=
  program (own.symm.trans token)

theorem bid_rest (d : Audit.SubmitBid.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) (isEpoch : k ≠ d.epoch.key) (isReceipt : k ≠ d.receipt.key) :
    Only d.c d.committed k := by
  have moved := SubmitBid.tokensArrive d ok
  refine .same (SubmitBid.nothingElseChanges d ok k fun listed => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with h | h | h | h
  · exact isEpoch h
  · exact isReceipt h
  · exact not_token program own (h ▸ moved.source.1)
  · exact not_token program own (h ▸ moved.destination.1)

theorem bid_fine (d : Audit.SubmitBid.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) : Fine d.pid d.c d.committed k := by
  have allowed := SubmitBid.onlyIf.1 d ok
  have counts := SubmitBid.countsTheBid d ok
  by_cases isEpoch : k = d.epoch.key
  · subst isEpoch
    have new := counts.2.2.2.2.2
    have now : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok new.1).symm
    refine fine_other ?_ ?_ fun _ => ?_
    · rw [show (d.c.acctOrEmpty d.epoch.key).data.size = Reward.Rec.Epoch.size.toNat from allowed.epoch.1.2.2.1]
      decide
    · rw [now, new.2.2.1]
      decide
    · rw [now, new.2.2.2]
      decide
  by_cases isReceipt : k = d.receipt.key
  · subst isReceipt
    have new := counts.2.2.1
    have now : d.committed.acctOrEmpty d.receipt.key = d.receipt.new := (d.after_survivor ok new.1).symm
    have before : (d.c.acctOrEmpty d.receipt.key).data.size = Reward.Rec.Bid.size.toNat := by
      rcases allowed.receipt with h | h
      · exact h.1.2.2.1
      · exact h.1.2.2.1
    refine fine_other ?_ ?_ fun _ => ?_
    · rw [before]
      decide
    · rw [now, new.2.2.1]
      decide
    · rw [now, new.2.2.2]
      decide
  exact (bid_rest d ok program k own isEpoch isReceipt).fine

theorem settle_rest (d : Audit.SettleEpoch.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) (isConfig : k ≠ d.config.key) (isEpoch : k ≠ d.epoch.key) :
    Only d.c d.committed k := by
  have changes := SettleEpoch.nothingElseChanges d ok
  by_cases paid : d.sol ∧ d.epoch.before.totalBids ≠ 0 ∧ k = d.burnTo.key
  · obtain ⟨sol, bids, rfl⟩ := paid
    obtain ⟨l, more, now⟩ := SettleEpoch.incinerator_kept d ok sol bids
    exact ⟨l, more, now⟩
  refine .same (changes.2.2.2 k fun listed => ?_)
  rcases List.mem_append.mp listed with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact isConfig h
    · exact isEpoch h
  split at h
  · exact nomatch h
  next bids =>
    have burned := SettleEpoch.tokensAreBurned d ok bids
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    by_cases sol : d.sol
    · rw [ite_eq_left sol] at burned
      rcases h with h | h
      · exact not_token program own (h ▸ burned.source.1)
      · exact paid ⟨sol, bids, h⟩
    · rw [ite_eq_right sol] at burned
      rcases h with h | h
      · exact not_token program own (h ▸ burned.source.1)
      · exact not_token program own (h ▸ burned.mintAccount.1)

theorem settle_fine (d : Audit.SettleEpoch.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) : Fine d.pid d.c d.committed k := by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have settles := SettleEpoch.settlesTheEpoch d ok
  by_cases isConfig : k = d.config.key
  · subst isConfig
    have new := changes.2.2.1
    have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok new.1).symm
    refine fine_config allowed.config.1 (by
      unfold IsReward
      rw [now]
      exact new) ?_ ?_
    all_goals
      have after : rewardAt d.committed d.config.key = d.config.after := by
        unfold rewardAt
        rw [now]
        rfl
      have before : rewardAt d.c d.config.key = d.config.before := rfl
      rw [after, before]
    · rw [changes.1]
      rfl
    · intro within
      have next := SettleEpoch.setsTheNextRate d ok
      unfold RateOk at within ⊢
      rw [next.1]
      have kept := next.2 within.1 within.2
      have same : d.config.after.minRate = d.config.before.minRate := by rw [changes.1]
      rw [same]
      exact ⟨kept.1, kept.2.1⟩
  by_cases isEpoch : k = d.epoch.key
  · subst isEpoch
    have new := settles.2.2
    have now : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok new.1).symm
    refine fine_other ?_ ?_ fun _ => ?_
    · rw [show (d.c.acctOrEmpty d.epoch.key).data.size = Reward.Rec.Epoch.size.toNat from allowed.epoch.1.2.2.1]
      decide
    · rw [now, new.2.2.1]
      decide
    · rw [now, new.2.2.2]
      decide
  exact (settle_rest d ok program k own isConfig isEpoch).fine

theorem claim_rest (d : Audit.ClaimQuote.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) (isConfig : k ≠ d.config.key) (isReceipt : k ≠ d.receipt.key) :
    Only d.c d.committed k := by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  by_cases isBidder : k = d.bidder.key
  · subst isBidder
    have more := closes.2.1
    have funded : d.receipt.old.lamports ≠ 0 := allowed.receipt.1.1
    have positive : d.receipt.old.lamports.toNat ≠ 0 := fun zero => funded (UInt64.toNat_inj.mp zero)
    have alive : d.bidder.new.lamports ≠ 0 := fun zero => by
      rw [zero] at more
      change 0 = _ at more
      omega
    have now : d.committed.acctOrEmpty d.bidder.key = d.bidder.new := (d.after_survivor ok alive).symm
    refine ⟨d.bidder.new.lamports, ?_, now.trans closes.2.2⟩
    change d.bidder.old.lamports.toNat ≤ _
    omega
  refine .same (ClaimQuote.nothingElseChanges d ok k fun listed => ?_)
  rcases List.mem_append.mp listed with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact isConfig h
    · exact isReceipt h
    · exact isBidder h
  split at h
  · exact nomatch h
  next some_ =>
    have moved := ClaimQuote.tokensArrive d ok some_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact not_token program own (h ▸ moved.source.1)
    · exact not_token program own (h ▸ moved.destination.1)

theorem claim_fine (d : Audit.ClaimQuote.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (notSystem : d.pid ≠ systemProgId) (k : Pubkey) (own : (d.c.acctOrEmpty k).owner = d.pid) :
    Fine d.pid d.c d.committed k := by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have owes := ClaimQuote.owesLess d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  by_cases isConfig : k = d.config.key
  · subst isConfig
    have new := owes.2.2
    have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok new.1).symm
    refine fine_config allowed.config (by
      unfold IsReward
      rw [now]
      exact new) ?_ ?_
    all_goals
      have after : rewardAt d.committed d.config.key = d.config.after := by
        unfold rewardAt
        rw [now]
        rfl
      have before : rewardAt d.c d.config.key = d.config.before := rfl
      rw [after, before, owes.1]
    · rfl
    · exact id
  by_cases isReceipt : k = d.receipt.key
  · subst isReceipt
    have closed := closes.1
    refine fine_other ?_ ?_ fun still => ?_
    · rw [show (d.c.acctOrEmpty d.receipt.key).data.size = Reward.Rec.Bid.size.toNat from allowed.receipt.1.2.2.1]
      decide
    · rw [show (d.committed.acctOrEmpty d.receipt.key).data.size = 0 from closed.2.1]
      decide
    · exact absurd (still.symm.trans closed.2.2) notSystem
  exact (claim_rest d ok program k own isConfig isReceipt).fine

end Percolator.Reward.Proofs.History
