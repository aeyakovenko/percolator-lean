import Percolator.Reward.Proofs.HistoryBooks

/-!
# Percolator.Reward.Proofs.HistoryCounts

`InitReward`, `StartEpoch` and `SettleEpoch` keep the books.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {pid : Pubkey}

/-- A record of one kind is none of another. -/
theorem other_kind {a : ChainAcct} {s s' : UInt64} {t t' : UInt32} (is : IsRecord a pid s t) (ne : t ≠ t') :
    ¬ IsRecord a pid s' t' := fun also => ne (one_kind is also)

/-- Every account that is not written is calm: a foreign one by the zero rule, one of the program by what the op leaves.
-/
theorem outside {c c' : Chain} {written : List Pubkey} (books : Books pid c) (zeroed : AssignsZeroed pid c c')
    (rest : ∀ k, k ∉ written → (c.acctOrEmpty k).owner = pid → Only c c' k) : Outside pid c c' written := by
  refine ⟨fun k free => ?_, books.live⟩
  by_cases own : (c.acctOrEmpty k).owner = pid
  · exact (rest k free own).calm (books.live k)
  · exact calm_foreign own zeroed

/-- `InitReward`: one blank account becomes a config. -/
theorem books_init (d : Audit.InitReward.Call) (ok : d.ok) (books : Books d.pid d.c)
    (zeroed : AssignsZeroed d.pid d.c d.committed) : Books d.pid d.committed := by
  have only := InitReward.nothingElseChanges d ok
  have once := InitReward.setUpOnce d ok
  obtain ⟨bump, -, bytes⟩ := InitReward.configRecords d ok
  have new := (init_record d ok bump bytes).1
  have blank : byteArrayReadU32 (d.c.acctOrEmpty d.config.key).data 0 = 0 := once.2.2.2.2
  have noKind : ∀ (size : UInt64) (tag : UInt32), tag ≠ 0 →
      ¬ IsRecord (d.c.acctOrEmpty d.config.key) d.pid size tag := fun _ _ ne is => ne (is.2.2.2.symm.trans blank)
  have out : Outside d.pid d.c d.committed [d.config.key] := outside books zeroed fun k free _ =>
    .same (only.2.1 k free)
  have free : ∀ k, k ≠ d.config.key → k ∉ [d.config.key] := fun k ne h => ne (List.mem_singleton.mp h)
  have bids : ∀ r, (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r) ∧
      (IsBid d.c d.pid r → r ≠ d.config.key ∧ bidAt d.committed r = bidAt d.c r) := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind new (by decide)), fun is => absurd is (noKind _ _ (by decide))⟩,
        fun is => absurd is (noKind _ _ (by decide))⟩
    have at_ := out.bid (free r isConfig)
    exact ⟨at_.1, fun is => ⟨isConfig, at_.2 is⟩⟩
  have epochs : ∀ e, (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind new (by decide)), fun is => absurd is (noKind _ _ (by decide))⟩,
        fun is => absurd is (noKind _ _ (by decide))⟩
    exact out.epoch (free e isConfig)
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧ rewardAt d.committed g = rewardAt d.c g :=
    fun g is => by
    have at_ := out.reward (free g fun h => noKind _ _ (by decide) (h ▸ is))
    exact ⟨at_.1.mpr is, at_.2 is⟩
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun e is open_ => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      exact new.1
    have calm := out.calm k (free k isConfig)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).1.mp is
    obtain ⟨home, cfg⟩ := books.home r was
    rw [((bids r).2 was).2, (epochs _).2 home]
    exact ⟨(epochs _).1.mpr home, cfg⟩
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochs e).1.mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs :=
      said_congr fun r member => ((bids r).2 ((exact_ r).mp member).1).2
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).1.mpr bid, by rw [((bids r).2 bid).2]; exact at_⟩
    · have bid := (bids r).1.mp h.1
      exact (exact_ r).mpr ⟨bid, (((bids r).2 bid).2) ▸ h.2⟩
    · rw [(epochs e).2 was, same]
      exact most
    · rw [(epochs e).2 was, same]
      exact all
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was] at open_ ⊢
    rw [(rewards _ (books.reward e was)).2]
    exact books.running e was open_

/-- `StartEpoch`: a new epoch without bids for a reward that has no epoch running. -/
theorem books_start (d : Audit.StartEpoch.Call) (ok : d.ok) (inv : Inv d.pid d.c) (books : Books d.pid d.c)
    (zeroed : AssignsZeroed d.pid d.c d.committed) : Books d.pid d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have conserved := StartEpoch.potIsConserved d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok opened.2.1).symm
  have configNew : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [configNow]
    exact changes.2.2.1
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact opened.2
  have epochIs : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have configIs : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have configOld : IsReward d.c d.pid d.config.key := allowed.config.1
  have blank : IsRecord (d.c.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size 0 := allowed.blank
  have noEpoch : ¬ IsEpoch d.c d.pid d.epoch.key := fun is => absurd (one_kind blank is) (by decide)
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact start_rest d ok inv k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  -- the bids are those of before
  have bids : ∀ r, IsBid d.committed d.pid r ↔ IsBid d.c d.pid r := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨fun is => absurd (one_kind configNew is) (by decide),
        fun is => absurd (one_kind configOld is) (by decide)⟩
    by_cases isEpoch : r = d.epoch.key
    · subst isEpoch
      exact ⟨fun is => absurd (one_kind epochNew is) (by decide),
        fun is => absurd (one_kind blank is) (by decide)⟩
    exact (out.bid (free r isConfig isEpoch)).1
  have bidSame : ∀ r, IsBid d.c d.pid r → bidAt d.committed r = bidAt d.c r := fun r is =>
    (out.bid (free r (fun h => absurd (one_kind configOld (h ▸ is)) (by decide))
      (fun h => absurd (one_kind blank (h ▸ is)) (by decide)))).2 is
  -- the epochs are those of before and the new one
  have epochs : ∀ e, e ≠ d.epoch.key → (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e isEpoch => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd (one_kind configNew is) (by decide),
        fun is => absurd (one_kind configOld is) (by decide)⟩,
        fun is => absurd (one_kind configOld is) (by decide)⟩
    exact out.epoch (free e isConfig isEpoch)
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧
      (g ≠ d.config.key → rewardAt d.committed g = rewardAt d.c g) := fun g is => by
    by_cases isConfig : g = d.config.key
    · subst isConfig
      exact ⟨configNew, fun h => absurd rfl h⟩
    have isEpoch : g ≠ d.epoch.key := fun h => absurd (one_kind blank (h ▸ is)) (by decide)
    have at_ := out.reward (free g isConfig isEpoch)
    exact ⟨at_.1.mpr is, fun _ => at_.2 is⟩
  have noBids : ∀ r, IsBid d.c d.pid r → (bidAt d.c r).epochAcc ≠ d.epoch.key := fun r is same =>
    noEpoch (same ▸ (books.home r is).1)
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun e is open_ => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      rw [configNow]
      exact changes.2.2.1.1
    by_cases isEpoch : k = d.epoch.key
    · subst isEpoch
      rw [epochNow]
      exact opened.2.1
    have calm := out.calm k (free k isConfig isEpoch)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).mp is
    obtain ⟨home, cfg⟩ := books.home r was
    have other : (bidAt d.c r).epochAcc ≠ d.epoch.key := noBids r was
    rw [bidSame r was, (epochs _ other).2 home]
    exact ⟨(epochs _ other).1.mpr home, cfg⟩
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochIs, opened.1]
      exact configNew
    have was := (epochs e isEpoch).1.mp is
    rw [(epochs e isEpoch).2 was]
    exact (rewards _ (books.reward e was)).1
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      refine ⟨[], List.nodup_nil, fun r => ⟨fun h => (nomatch h), fun h => ?_⟩, Nat.zero_le _, fun _ => ?_⟩
      · have was := (bids r).mp h.1
        exact absurd ((bidSame r was) ▸ h.2) (noBids r was)
      · rw [epochIs, opened.1]
        rfl
    have was := (epochs e isEpoch).1.mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs := said_congr fun r member => bidSame r ((exact_ r).mp member).1
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).mpr bid, by rw [bidSame r bid]; exact at_⟩
    · have bid := (bids r).mp h.1
      exact (exact_ r).mpr ⟨bid, (bidSame r bid) ▸ h.2⟩
    · rw [(epochs e isEpoch).2 was, same]
      exact most
    · rw [(epochs e isEpoch).2 was, same]
      exact all
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      have cfg : (epochAt d.committed d.epoch.key).cfg = d.config.key := by rw [epochIs, opened.1]
      rw [cfg, configIs]
      refine ⟨by rw [changes.1], fun zero => ?_, ?_⟩
      · have pot := conserved.1
        rw [zero] at pot
        have := allowed.pot.2.2.2.1
        change 0 = d.pot at pot
        omega
      · rw [epochIs, opened.1]
        change 0 + (UInt64.ofNat d.virtBids).toNat < 2 ^ 64
        rw [Nat.zero_add]
        exact UInt64.toNat_lt _
    have was := (epochs e isEpoch).1.mp is
    rw [(epochs e isEpoch).2 was] at open_ ⊢
    obtain ⟨current, quote, room⟩ := books.running e was open_
    have other : (epochAt d.c e).cfg ≠ d.config.key := fun h => by
      rw [h] at quote
      exact quote allowed.config.2
    rw [(rewards _ (books.reward e was)).2 other]
    exact ⟨current, quote, room⟩

/-- `SettleEpoch`: the running epoch is settled, and its reward has none running. -/
theorem books_settle (d : Audit.SettleEpoch.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (books : Books d.pid d.c) (zeroed : AssignsZeroed d.pid d.c d.committed) : Books d.pid d.committed := by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have settles := SettleEpoch.settlesTheEpoch d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new :=
    (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok settles.2.2.1).symm
  have configNew : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [configNow]
    exact changes.2.2.1
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact settles.2.2
  have epochIs : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have configOld : IsReward d.c d.pid d.config.key := allowed.config.1
  have epochOld : IsEpoch d.c d.pid d.epoch.key := allowed.epoch.1
  have before : epochAt d.c d.epoch.key = d.epoch.before := rfl
  have settled : (epochAt d.committed d.epoch.key).settled = 1 := by rw [epochIs, settles.1]
  have counted : (epochAt d.committed d.epoch.key).totalBids = (epochAt d.c d.epoch.key).totalBids := by
    rw [epochIs, settles.1, before]
  have cfg : (epochAt d.committed d.epoch.key).cfg = (epochAt d.c d.epoch.key).cfg := by
    rw [epochIs, settles.1, before]
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact settle_rest d ok program k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have bids : ∀ r, (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r) ∧
      (IsBid d.c d.pid r → bidAt d.committed r = bidAt d.c r) := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun is => absurd is (other_kind configOld (by decide))⟩, fun is => absurd is (other_kind configOld (by decide))⟩
    by_cases isEpoch : r = d.epoch.key
    · subst isEpoch
      exact ⟨⟨fun is => absurd is (other_kind epochNew (by decide)),
        fun is => absurd is (other_kind epochOld (by decide))⟩, fun is => absurd is (other_kind epochOld (by decide))⟩
    exact out.bid (free r isConfig isEpoch)
  have epochs : ∀ e, e ≠ d.epoch.key → (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e isEpoch => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun is => absurd is (other_kind configOld (by decide))⟩, fun is => absurd is (other_kind configOld (by decide))⟩
    exact out.epoch (free e isConfig isEpoch)
  have epochsAll : ∀ e, IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e := fun e => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      exact ⟨fun _ => epochOld, fun _ => epochNew⟩
    exact (epochs e isEpoch).1
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧
      (g ≠ d.config.key → rewardAt d.committed g = rewardAt d.c g) := fun g is => by
    by_cases isConfig : g = d.config.key
    · subst isConfig
      exact ⟨configNew, fun h => absurd rfl h⟩
    have isEpoch : g ≠ d.epoch.key := fun h => other_kind epochOld (by decide) (h ▸ is)
    have at_ := out.reward (free g isConfig isEpoch)
    exact ⟨at_.1.mpr is, fun _ => at_.2 is⟩
  have homeSame : ∀ e, IsEpoch d.c d.pid e → (epochAt d.committed e).cfg = (epochAt d.c e).cfg ∧
      (epochAt d.committed e).totalBids = (epochAt d.c e).totalBids := fun e is => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      exact ⟨cfg, counted⟩
    rw [(epochs e isEpoch).2 is]
    exact ⟨rfl, rfl⟩
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun e is open_ => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      exact configNew.1
    by_cases isEpoch : k = d.epoch.key
    · subst isEpoch
      exact epochNew.1
    have calm := out.calm k (free k isConfig isEpoch)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).1.mp is
    obtain ⟨home, same⟩ := books.home r was
    rw [(bids r).2 was, (homeSame _ home).1]
    exact ⟨(epochsAll _).mpr home, same⟩
  · have was := (epochsAll e).mp is
    rw [(homeSame e was).1]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochsAll e).mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs :=
      said_congr fun r member => (bids r).2 ((exact_ r).mp member).1
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, fun open_ => ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).1.mpr bid, by rw [(bids r).2 bid]; exact at_⟩
    · have bid := (bids r).1.mp h.1
      exact (exact_ r).mpr ⟨bid, ((bids r).2 bid) ▸ h.2⟩
    · rw [(homeSame e was).2, same]
      exact most
    · by_cases isEpoch : e = d.epoch.key
      · subst isEpoch
        rw [settled] at open_
        exact absurd open_ (by decide)
      rw [(epochs e isEpoch).2 was] at open_
      rw [(homeSame e was).2, same]
      exact all open_
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [settled] at open_
      exact absurd open_ (by decide)
    have was := (epochsAll e).mp is
    rw [(epochs e isEpoch).2 was] at open_ ⊢
    obtain ⟨current, quote, room⟩ := books.running e was open_
    have other : (epochAt d.c e).cfg ≠ d.config.key := fun h => by
      rw [h] at current
      exact isEpoch (current.symm.trans allowed.config.2.2.2)
    rw [(rewards _ (books.reward e was)).2 other]
    exact ⟨current, quote, room⟩

end Percolator.Reward.Proofs.History
