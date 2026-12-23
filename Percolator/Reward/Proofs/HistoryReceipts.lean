import Percolator.Reward.Proofs.HistoryCounts

/-!
# Percolator.Reward.Proofs.HistoryReceipts

`SubmitBid` and `ClaimQuote` keep the books.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {pid : Pubkey}

/-- `SubmitBid`: one receipt and the running epoch grow by the same amount. -/
theorem books_bid (d : Audit.SubmitBid.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (books : Books d.pid d.c) (zeroed : AssignsZeroed d.pid d.c d.committed) : Books d.pid d.committed := by
  have allowed := SubmitBid.onlyIf.1 d ok
  have counts := SubmitBid.countsTheBid d ok
  obtain ⟨receiptAfter, -, receiptRec, epochAfter, -, epochRec⟩ := counts
  have receiptNow : d.committed.acctOrEmpty d.receipt.key = d.receipt.new :=
    (d.after_survivor ok receiptRec.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok epochRec.1).symm
  have receiptNew : IsBid d.committed d.pid d.receipt.key := by
    unfold IsBid
    rw [receiptNow]
    exact receiptRec
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact epochRec
  have epochIs : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have receiptIs : bidAt d.committed d.receipt.key = d.receipt.after := by
    unfold bidAt
    rw [receiptNow]
    rfl
  have epochOld : IsEpoch d.c d.pid d.epoch.key := allowed.epoch.1
  have before : epochAt d.c d.epoch.key = d.epoch.before := rfl
  have receiptOld : bidAt d.c d.receipt.key = d.receipt.before := rfl
  -- the receipt was blank, or this bidder's for this epoch
  have receiptWas : ∀ (size : UInt64) (tag : UInt32), tag ≠ 0 → tag ≠ Rec.Bid.marker →
      ¬ IsRecord (d.c.acctOrEmpty d.receipt.key) d.pid size tag := fun _ _ blank bid is => by
    rcases allowed.receipt with h | h
    · exact other_kind h.1 blank.symm is
    · exact other_kind h.1 bid.symm is
  have out : Outside d.pid d.c d.committed [d.epoch.key, d.receipt.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact bid_rest d ok program k own free.1 free.2
  have free : ∀ k, k ≠ d.epoch.key → k ≠ d.receipt.key → k ∉ [d.epoch.key, d.receipt.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have bids : ∀ r, r ≠ d.receipt.key → (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r) ∧
      (IsBid d.c d.pid r → bidAt d.committed r = bidAt d.c r) := fun r isReceipt => by
    by_cases isEpoch : r = d.epoch.key
    · subst isEpoch
      exact ⟨⟨fun is => absurd is (other_kind epochNew (by decide)),
        fun is => absurd is (other_kind epochOld (by decide))⟩, fun is => absurd is (other_kind epochOld (by decide))⟩
    exact out.bid (free r isEpoch isReceipt)
  have epochs : ∀ e, e ≠ d.epoch.key → (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e isEpoch => by
    by_cases isReceipt : e = d.receipt.key
    · subst isReceipt
      exact ⟨⟨fun is => absurd is (other_kind receiptNew (by decide)),
        fun is => absurd is (receiptWas _ _ (by decide) (by decide))⟩,
        fun is => absurd is (receiptWas _ _ (by decide) (by decide))⟩
    exact out.epoch (free e isEpoch isReceipt)
  have epochsAll : ∀ e, IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e := fun e => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      exact ⟨fun _ => epochOld, fun _ => epochNew⟩
    exact (epochs e isEpoch).1
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧ rewardAt d.committed g = rewardAt d.c g :=
    fun g is => by
    have isEpoch : g ≠ d.epoch.key := fun h => other_kind epochOld (by decide) (h ▸ is)
    have isReceipt : g ≠ d.receipt.key := fun h => receiptWas _ _ (by decide) (by decide) (h ▸ is)
    have at_ := out.reward (free g isEpoch isReceipt)
    exact ⟨at_.1.mpr is, at_.2 is⟩
  have cfgSame : ∀ e, IsEpoch d.c d.pid e → (epochAt d.committed e).cfg = (epochAt d.c e).cfg := fun e is => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochIs, epochAfter, before]
    rw [(epochs e isEpoch).2 is]
  -- what the two records say now
  have here : (bidAt d.committed d.receipt.key).epochAcc = d.epoch.key ∧
      (bidAt d.committed d.receipt.key).cfg = d.config.key ∧
      (bidAt d.committed d.receipt.key).amount.toNat = d.bidSoFar + d.amount := by
    rw [receiptIs, receiptAfter]
    refine ⟨rfl, rfl, ?_⟩
    change (UInt64.ofNat (d.bidSoFar + d.amount)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt allowed.room.2]
  have total : (epochAt d.committed d.epoch.key).totalBids.toNat = d.epoch.before.totalBids.toNat + d.amount ∧
      (epochAt d.committed d.epoch.key).virtBids = d.epoch.before.virtBids := by
    rw [epochIs, epochAfter]
    refine ⟨?_, rfl⟩
    change (UInt64.ofNat _).toNat = _
    have := allowed.room.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have blank : ¬ IsBid d.c d.pid d.receipt.key → d.bidSoFar = 0 := fun not => by
    unfold Audit.SubmitBid.Call.bidSoFar
    rcases allowed.receipt with h | h
    · exact ite_eq_left h.1.2.2.2
    · exact absurd h.1 not
  have own : IsBid d.c d.pid d.receipt.key →
      (bidAt d.c d.receipt.key).epochAcc = d.epoch.key ∧ d.bidSoFar = (bidAt d.c d.receipt.key).amount.toNat :=
    fun is => by
    rcases allowed.receipt with h | h
    · exact absurd is (other_kind h.1 (by decide))
    refine ⟨h.2.2.1, ?_⟩
    unfold Audit.SubmitBid.Call.bidSoFar
    exact ite_eq_right fun zero => absurd (h.1.2.2.2.symm.trans zero) (by decide)
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun g is => ?_, fun e is open_ => ?_,
    fun g is running => ?_, fun e is => ?_, fun r is => ?_⟩
  · by_cases isEpoch : k = d.epoch.key
    · subst isEpoch
      exact epochNew.1
    by_cases isReceipt : k = d.receipt.key
    · subst isReceipt
      exact receiptNew.1
    have calm := out.calm k (free k isEpoch isReceipt)
    exact (calm.stays (calm.back is)).2.2
  · by_cases isReceipt : r = d.receipt.key
    · subst isReceipt
      rw [here.1, here.2.1, cfgSame _ epochOld]
      exact ⟨epochNew, allowed.epoch.2.1⟩
    have was := (bids r isReceipt).1.mp is
    obtain ⟨home, same⟩ := books.home r was
    rw [(bids r isReceipt).2 was, cfgSame _ home]
    exact ⟨(epochsAll _).mpr home, same⟩
  · have was := (epochsAll e).mp is
    rw [cfgSame e was]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochsAll e).mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have others : ∀ r ∈ rs, r ≠ d.receipt.key → bidAt d.committed r = bidAt d.c r := fun r member ne =>
      (bids r ne).2 ((exact_ r).mp member).1
    by_cases isEpoch : e = d.epoch.key
    case neg =>
      have out_ : d.receipt.key ∉ rs := fun member => isEpoch (by
        obtain ⟨is, at_⟩ := (exact_ _).mp member
        exact at_.symm.trans (own is).1)
      have same : said d.committed rs = said d.c rs :=
        said_congr fun r member => others r member fun h => out_ (h ▸ member)
      refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, ?_⟩
      · have ne : r ≠ d.receipt.key := fun h => out_ (h ▸ member)
        obtain ⟨bid, at_⟩ := (exact_ r).mp member
        exact ⟨(bids r ne).1.mpr bid, by rw [(bids r ne).2 bid]; exact at_⟩
      · have ne : r ≠ d.receipt.key := fun same_ => isEpoch (by
          rw [same_] at h
          exact h.2.symm.trans here.1)
        have bid := (bids r ne).1.mp h.1
        exact (exact_ r).mpr ⟨bid, ((bids r ne).2 bid) ▸ h.2⟩
      · rw [(epochs e isEpoch).2 was, same]
        exact most
      · rw [(epochs e isEpoch).2 was, same]
        exact all
    subst isEpoch
    have open_ : (epochAt d.c d.epoch.key).settled = 0 := allowed.epoch.2.2.1
    have old := all open_
    -- the receipts of the epoch, with this one first
    obtain ⟨others_, nodup_, out_, member_, sum⟩ : ∃ tail : List Pubkey, tail.Nodup ∧ d.receipt.key ∉ tail ∧
        (∀ r, r ≠ d.receipt.key → (r ∈ tail ↔ r ∈ rs)) ∧ said d.c rs = d.bidSoFar + said d.c tail := by
      by_cases listed : d.receipt.key ∈ rs
      · refine ⟨rs.erase d.receipt.key, nodup.erase _, nodup.not_mem_erase,
          fun r ne => List.mem_erase_of_ne ne, ?_⟩
        rw [said_erase listed, (own ((exact_ _).mp listed).1).2]
      · refine ⟨rs, nodup, listed, fun _ _ => Iff.rfl, ?_⟩
        rw [blank fun is => listed ((exact_ _).mpr ⟨is, (own is).1⟩), Nat.zero_add]
    have sameTail : said d.committed others_ = said d.c others_ := said_congr fun r member => by
      have ne : r ≠ d.receipt.key := fun h => out_ (h ▸ member)
      exact others r ((member_ r ne).mp member) ne
    have now : said d.committed (d.receipt.key :: others_) = (epochAt d.committed d.epoch.key).totalBids.toNat := by
      change (bidAt d.committed d.receipt.key).amount.toNat + said d.committed others_ = _
      rw [here.2.2, sameTail, total.1]
      rw [before] at old
      omega
    refine ⟨d.receipt.key :: others_, List.nodup_cons.mpr ⟨out_, nodup_⟩, fun r => ?_, Nat.le_of_eq now,
      fun _ => now⟩
    by_cases isReceipt : r = d.receipt.key
    · subst isReceipt
      exact ⟨fun _ => ⟨receiptNew, here.1⟩, fun _ => List.mem_cons_self ..⟩
    rw [List.mem_cons]
    constructor
    · intro member
      have listed := (member_ r isReceipt).mp (member.resolve_left isReceipt)
      obtain ⟨bid, at_⟩ := (exact_ r).mp listed
      exact ⟨(bids r isReceipt).1.mpr bid, by rw [(bids r isReceipt).2 bid]; exact at_⟩
    · intro h
      have bid := (bids r isReceipt).1.mp h.1
      exact .inr ((member_ r isReceipt).mpr ((exact_ r).mpr ⟨bid, ((bids r isReceipt).2 bid) ▸ h.2⟩))
  · have was : IsReward d.c d.pid g := by
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      by_cases isReceipt : g = d.receipt.key
      · exact absurd (isReceipt ▸ is) (other_kind receiptNew (by decide))
      exact (out.reward (free g isEpoch isReceipt)).1.mp is
    refine owed_same books was (by rw [(rewards g was).2]) fun r h => ?_
    have running : (epochAt d.committed d.epoch.key).settled ≠ 1 := by
      have open_ : d.epoch.before.settled = 0 := allowed.epoch.2.2.1
      rw [epochIs, epochAfter]
      change d.epoch.before.settled ≠ 1
      rw [open_]
      decide
    have isReceipt : r ≠ d.receipt.key := fun same => running (by
      have settled_ := h.2.2.2
      rwa [same, here.1] at settled_)
    have bidBefore := (bids r isReceipt).1.mp h.1
    have sameBid := (bids r isReceipt).2 bidBefore
    have home := (books.home r bidBefore).1
    have isEpoch : (bidAt d.c r).epochAcc ≠ d.epoch.key := fun same => running (by
      have settled_ := h.2.2.2
      rwa [sameBid, same] at settled_)
    have sameEpoch := (epochs _ isEpoch).2 home
    refine ⟨⟨bidBefore, sameBid ▸ h.2.1, home, ?_⟩, share_same sameBid sameEpoch⟩
    have settled_ := h.2.2.2
    rwa [sameBid, sameEpoch] at settled_
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      have was : (epochAt d.c d.epoch.key).settled = 0 := allowed.epoch.2.2.1
      obtain ⟨current, quote, -⟩ := books.running _ epochOld was
      rw [cfgSame _ epochOld, (rewards _ (books.reward _ epochOld)).2]
      refine ⟨current, quote, ?_⟩
      rw [total.1, total.2]
      exact allowed.room.1
    have was := (epochsAll e).mp is
    rw [(epochs e isEpoch).2 was] at open_ ⊢
    rw [(rewards _ (books.reward e was)).2]
    exact books.running e was open_
  · have was : IsReward d.c d.pid g := by
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      by_cases isReceipt : g = d.receipt.key
      · exact absurd (isReceipt ▸ is) (other_kind receiptNew (by decide))
      exact (out.reward (free g isEpoch isReceipt)).1.mp is
    rw [(rewards g was).2] at running ⊢
    obtain ⟨isE, cfg, open_⟩ := books.current g was running
    by_cases isEpoch : (rewardAt d.c g).activeEpochAcc = d.epoch.key
    · rw [isEpoch] at cfg open_ ⊢
      refine ⟨epochNew, (cfgSame _ epochOld).trans cfg, ?_⟩
      rw [epochIs, epochAfter]
      exact allowed.epoch.2.2.1
    rw [(epochs _ isEpoch).2 isE]
    exact ⟨(epochs _ isEpoch).1.mpr isE, cfg, open_⟩
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [total.1, total.2]
      exact allowed.room.1
    have was := (epochsAll e).mp is
    rw [(epochs e isEpoch).2 was]
    exact books.fits e was
  · by_cases isReceipt : r = d.receipt.key
    · subst isReceipt
      rw [here.1, epochIs, receiptIs, receiptAfter, epochAfter]
    have was := (bids r isReceipt).1.mp is
    have stamped := books.stamped r was
    rw [(bids r isReceipt).2 was]
    by_cases isEpoch : (bidAt d.c r).epochAcc = d.epoch.key
    · rw [isEpoch] at stamped ⊢
      rw [epochIs, epochAfter]
      exact stamped
    rw [(epochs _ isEpoch).2 (books.home r was).1]
    exact stamped

/-- `ClaimQuote`: a receipt of a settled epoch is closed. -/
theorem books_claim (d : Audit.ClaimQuote.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (notSystem : d.pid ≠ systemProgId) (books : Books d.pid d.c) (zeroed : AssignsZeroed d.pid d.c d.committed) :
    Books d.pid d.committed := by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have owes := ClaimQuote.owesLess d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok owes.2.2.1).symm
  have configNew : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [configNow]
    exact owes.2.2
  have configIs : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have configOld : IsReward d.c d.pid d.config.key := allowed.config
  have receiptOld : IsBid d.c d.pid d.receipt.key := allowed.receipt.1
  have gone : ¬ Tagged d.committed d.pid d.receipt.key := fun is =>
    notSystem (is.1.symm.trans closes.1.2.2)
  have noKind : ∀ (size : UInt64) (tag : UInt32), tag ∈ marks →
      ¬ IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid size tag := fun _ _ mark is =>
    gone ⟨is.2.1, is.2.2.2 ▸ mark⟩
  have out : Outside d.pid d.c d.committed [d.config.key, d.receipt.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact claim_rest d ok program k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.receipt.key → k ∉ [d.config.key, d.receipt.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have bids : ∀ r, (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r ∧ r ≠ d.receipt.key) ∧
      (IsBid d.c d.pid r → r ≠ d.receipt.key → bidAt d.committed r = bidAt d.c r) := fun r => by
    by_cases isReceipt : r = d.receipt.key
    · subst isReceipt
      exact ⟨⟨fun is => absurd is (noKind _ _ (by decide)), fun h => absurd rfl h.2⟩, fun _ h => absurd rfl h⟩
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun h => absurd h.1 (other_kind configOld (by decide))⟩,
        fun is => absurd is (other_kind configOld (by decide))⟩
    have at_ := out.bid (free r isConfig isReceipt)
    exact ⟨⟨fun is => ⟨at_.1.mp is, isReceipt⟩, fun h => at_.1.mpr h.1⟩, fun is _ => at_.2 is⟩
  have epochs : ∀ e, (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e => by
    by_cases isReceipt : e = d.receipt.key
    · subst isReceipt
      exact ⟨⟨fun is => absurd is (noKind _ _ (by decide)),
        fun is => absurd is (other_kind receiptOld (by decide))⟩,
        fun is => absurd is (other_kind receiptOld (by decide))⟩
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun is => absurd is (other_kind configOld (by decide))⟩, fun is => absurd is (other_kind configOld (by decide))⟩
    exact out.epoch (free e isConfig isReceipt)
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧
      (rewardAt d.committed g).activeEpochAcc = (rewardAt d.c g).activeEpochAcc ∧
      (rewardAt d.committed g).activeQuote = (rewardAt d.c g).activeQuote := fun g is => by
    by_cases isConfig : g = d.config.key
    · subst isConfig
      refine ⟨configNew, ?_, ?_⟩ <;> rw [configIs, owes.1] <;> rfl
    have isReceipt : g ≠ d.receipt.key := fun h => other_kind receiptOld (by decide) (h ▸ is)
    have at_ := out.reward (free g isConfig isReceipt)
    refine ⟨at_.1.mpr is, ?_, ?_⟩ <;> rw [at_.2 is]
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun g is => ?_, fun e is open_ => ?_,
    fun g is running => ?_, fun e is => ?_, fun r is => ?_⟩
  · by_cases isReceipt : k = d.receipt.key
    · subst isReceipt
      exact absurd is gone
    by_cases isConfig : k = d.config.key
    · subst isConfig
      exact configNew.1
    have calm := out.calm k (free k isConfig isReceipt)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).1.mp is
    obtain ⟨home, same⟩ := books.home r was.1
    rw [(bids r).2 was.1 was.2, (epochs _).2 home]
    exact ⟨(epochs _).1.mpr home, same⟩
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochs e).1.mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed (rs.erase d.receipt.key) = said d.c (rs.erase d.receipt.key) :=
      said_congr fun r member => by
      have listed := (nodup.mem_erase_iff.mp member)
      exact (bids r).2 ((exact_ r).mp listed.2).1 listed.1
    have smaller : said d.c (rs.erase d.receipt.key) ≤ said d.c rs := by
      by_cases listed : d.receipt.key ∈ rs
      · rw [said_erase listed]
        exact Nat.le_add_left ..
      · rw [List.erase_of_not_mem listed]
        exact Nat.le_refl _
    refine ⟨rs.erase d.receipt.key, nodup.erase _, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, fun open_ => ?_⟩
    · have listed := nodup.mem_erase_iff.mp member
      obtain ⟨bid, at_⟩ := (exact_ r).mp listed.2
      exact ⟨(bids r).1.mpr ⟨bid, listed.1⟩, by rw [(bids r).2 bid listed.1]; exact at_⟩
    · have bid := (bids r).1.mp h.1
      exact nodup.mem_erase_iff.mpr ⟨bid.2, (exact_ r).mpr ⟨bid.1, ((bids r).2 bid.1 bid.2) ▸ h.2⟩⟩
    · rw [(epochs e).2 was, same]
      exact Nat.le_trans smaller most
    · rw [(epochs e).2 was] at open_ ⊢
      have out_ : d.receipt.key ∉ rs := fun listed => by
        have at_ : d.receipt.before.epochAcc = e := ((exact_ _).mp listed).2
        have settled : (epochAt d.c d.epoch.key).settled = 1 := allowed.epoch.2.2
        rw [← at_, allowed.receipt.2.2.1, settled] at open_
        exact absurd open_ (by decide)
      rw [same, List.erase_of_not_mem out_]
      exact all open_
  · have was : IsReward d.c d.pid g := by
      by_cases isConfig : g = d.config.key
      · exact isConfig ▸ configOld
      by_cases isReceipt : g = d.receipt.key
      · exact absurd is (isReceipt ▸ noKind _ _ (by decide))
      exact (out.reward (free g isConfig isReceipt)).1.mp is
    intro rs each
    have older : ∀ r, Payable d.committed d.pid g r →
        Payable d.c d.pid g r ∧ share d.committed r = share d.c r ∧ r ≠ d.receipt.key := fun r h => by
      obtain ⟨bidBefore, ne⟩ := (bids r).1.mp h.1
      have sameBid := (bids r).2 bidBefore ne
      have home := (books.home r bidBefore).1
      have sameEpoch := (epochs _).2 home
      refine ⟨⟨bidBefore, sameBid ▸ h.2.1, home, ?_⟩, share_same sameBid sameEpoch, ne⟩
      have settled_ := h.2.2.2
      rwa [sameBid, sameEpoch] at settled_
    have shares : owedTo d.committed rs = owedTo d.c rs := by
      unfold owedTo
      rw [List.map_congr_left fun r member => (older r (each.2 r member)).2.1]
    rw [shares]
    by_cases isConfig : g = d.config.key
    case neg =>
      have isReceipt : g ≠ d.receipt.key := fun h => other_kind receiptOld (by decide) (h ▸ was)
      rw [(out.reward (free g isConfig isReceipt)).2 was]
      exact books.owed g was rs ⟨each.1, fun r member => (older r (each.2 r member)).1⟩
    subst isConfig
    have mine : Payable d.c d.pid d.config.key d.receipt.key := by
      have at_ : d.receipt.before.epochAcc = d.epoch.key := allowed.receipt.2.2.1
      refine ⟨receiptOld, allowed.receipt.2.1, ?_, ?_⟩
      · change IsEpoch d.c d.pid d.receipt.before.epochAcc
        rw [at_]
        exact allowed.epoch.1
      · change (epochAt d.c d.receipt.before.epochAcc).settled = 1
        rw [at_]
        exact allowed.epoch.2.2
    have with_ := books.owed _ was (d.receipt.key :: rs) ⟨List.nodup_cons.mpr
      ⟨fun member => (older _ (each.2 _ member)).2.2 rfl, each.1⟩, fun r member => by
        rcases List.mem_cons.mp member with rfl | listed
        · exact mine
        · exact (older r (each.2 r listed)).1⟩
    have part : d.pay ≤ share d.c d.receipt.key := by
      have is : share d.c d.receipt.key = d.share := by
        unfold share Audit.ClaimQuote.Call.share
        dsimp only
        rw [show (bidAt d.c d.receipt.key).epochAcc = d.epoch.key from allowed.receipt.2.2.1]
        rfl
      unfold Audit.ClaimQuote.Call.pay
      rw [is]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have enough : d.pay ≤ d.config.before.pendingClaims.toNat := allowed.owed.2
    have small : (UInt64.ofNat d.pay).toNat = d.pay :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough (UInt64.toNat_lt _))
    have pending : (rewardAt d.committed d.config.key).pendingClaims.toNat =
        d.config.before.pendingClaims.toNat - d.pay := by
      rw [configIs, owes.1]
      change (d.config.before.pendingClaims - UInt64.ofNat d.pay).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [small]; exact enough)), small]
    change share d.c d.receipt.key + owedTo d.c rs ≤ d.config.before.pendingClaims.toNat at with_
    rw [pending]
    omega
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was] at open_ ⊢
    obtain ⟨current, quote, room⟩ := books.running e was open_
    obtain ⟨-, acc, amount⟩ := rewards _ (books.reward e was)
    rw [acc, amount]
    exact ⟨current, quote, room⟩
  · have was : IsReward d.c d.pid g := by
      by_cases isReceipt : g = d.receipt.key
      · exact absurd (isReceipt ▸ is) (noKind _ _ (by decide))
      by_cases isConfig : g = d.config.key
      · exact isConfig ▸ configOld
      exact (out.reward (free g isConfig isReceipt)).1.mp is
    obtain ⟨-, acc, amount⟩ := rewards g was
    rw [amount] at running
    rw [acc]
    obtain ⟨isE, cfg, open_⟩ := books.current g was running
    rw [(epochs _).2 isE]
    exact ⟨(epochs _).1.mpr isE, cfg, open_⟩
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was]
    exact books.fits e was
  · have was := (bids r).1.mp is
    rw [(bids r).2 was.1 was.2, (epochs _).2 (books.home r was.1).1]
    exact books.stamped r was.1

end Percolator.Reward.Proofs.History
