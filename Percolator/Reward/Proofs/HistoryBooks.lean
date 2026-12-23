import Percolator.Reward.Proofs.HistoryStart
import Percolator.Reward.Proofs.HistoryRest

/-!
# Percolator.Reward.Proofs.HistoryBooks

The books of the program: every open receipt belongs to an epoch record, and an epoch counted at least what its open
receipts say, exactly that while it is not settled.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

abbrev IsEpoch (c : Chain) (pid e : Pubkey) : Prop := IsRecord (c.acctOrEmpty e) pid Rec.Epoch.size Rec.Epoch.marker
abbrev IsBid (c : Chain) (pid r : Pubkey) : Prop := IsRecord (c.acctOrEmpty r) pid Rec.Bid.size Rec.Bid.marker

def marks : List UInt32 := [Rec.Reward.marker, Rec.Epoch.marker, Rec.Bid.marker]

/-- The account is of the program and starts like one of its records. -/
def Tagged (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ byteArrayReadU32 (c.acctOrEmpty k).data 0 ∈ marks

/-- Nothing happened to the account that a record could show. -/
structure Calm (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop where
  stays : Tagged c pid k → Tagged c' pid k ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
    (c'.acctOrEmpty k).lamports ≠ 0
  back : Tagged c' pid k → Tagged c pid k

structure Books (pid : Pubkey) (c : Chain) : Prop where
  live : ∀ k, Tagged c pid k → (c.acctOrEmpty k).lamports ≠ 0
  home : ∀ r, IsBid c pid r → IsEpoch c pid (bidAt c r).epochAcc ∧
    (epochAt c (bidAt c r).epochAcc).cfg = (bidAt c r).cfg
  reward : ∀ e, IsEpoch c pid e → IsReward c pid (epochAt c e).cfg
  counted : ∀ e, IsEpoch c pid e → ∃ rs : List Pubkey, rs.Nodup ∧
    (∀ r, r ∈ rs ↔ IsBid c pid r ∧ (bidAt c r).epochAcc = e) ∧ said c rs ≤ (epochAt c e).totalBids.toNat ∧
    ((epochAt c e).settled = 0 → said c rs = (epochAt c e).totalBids.toNat)
  running : ∀ e, IsEpoch c pid e → (epochAt c e).settled = 0 →
    (rewardAt c (epochAt c e).cfg).activeEpochAcc = e ∧ (rewardAt c (epochAt c e).cfg).activeQuote ≠ 0 ∧
    (epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat < 2 ^ 64

variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

/-- A calm account is the same record before and after. -/
theorem Calm.record (calm : Calm pid c c' k) (live : Tagged c pid k → (c.acctOrEmpty k).lamports ≠ 0)
    {size : UInt64} {tag : UInt32} (mark : tag ∈ marks) :
    (IsRecord (c'.acctOrEmpty k) pid size tag ↔ IsRecord (c.acctOrEmpty k) pid size tag) ∧
    (IsRecord (c.acctOrEmpty k) pid size tag → (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  have tagged : ∀ d : Chain, IsRecord (d.acctOrEmpty k) pid size tag → Tagged d pid k := fun _ is =>
    ⟨is.2.1, is.2.2.2 ▸ mark⟩
  refine ⟨⟨fun is => ?_, fun is => ?_⟩, fun is => (calm.stays (tagged c is)).2.1⟩
  · have before := calm.back (tagged c' is)
    have data := (calm.stays before).2.1
    exact ⟨live before, before.1, data ▸ is.2.2.1, data ▸ is.2.2.2⟩
  · obtain ⟨after, data, alive⟩ := calm.stays (tagged c is)
    exact ⟨alive, after.1, data ▸ is.2.2.1, data ▸ is.2.2.2⟩

theorem Only.calm (only : Only c c' k) (live : Tagged c pid k → (c.acctOrEmpty k).lamports ≠ 0) : Calm pid c c' k := by
  obtain ⟨l, more, same⟩ := only
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [same]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [same]
  have lamports : (c'.acctOrEmpty k).lamports = l := by rw [same]
  have tagged : Tagged c' pid k ↔ Tagged c pid k := by
    unfold Tagged
    rw [data, owner]
  refine ⟨fun is => ⟨tagged.mpr is, data, ?_⟩, tagged.mp⟩
  rw [lamports]
  intro zero
  apply live is
  apply UInt64.toNat_inj.mp
  rw [zero] at more
  exact Nat.le_zero.mp more

theorem calm_foreign (before : (c.acctOrEmpty k).owner ≠ pid) (zeroed : AssignsZeroed pid c c') : Calm pid c c' k := by
  refine ⟨fun is => absurd is.1 before, fun is => ?_⟩
  have zero : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = 0 := by
    unfold byteArrayReadU32
    simp only [zeroed k before is.1]
    rfl
  exact absurd (zero ▸ is.2) (by decide)

/-- What stays of the books where every account is calm but those of `written`. -/
structure Outside (pid : Pubkey) (c c' : Chain) (written : List Pubkey) : Prop where
  calm : ∀ k, k ∉ written → Calm pid c c' k
  live : ∀ k, Tagged c pid k → (c.acctOrEmpty k).lamports ≠ 0

variable {written : List Pubkey}

theorem Outside.record (out : Outside pid c c' written) (free : k ∉ written) {size : UInt64} {tag : UInt32}
    (mark : tag ∈ marks) :
    (IsRecord (c'.acctOrEmpty k) pid size tag ↔ IsRecord (c.acctOrEmpty k) pid size tag) ∧
    (IsRecord (c.acctOrEmpty k) pid size tag → (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :=
  (out.calm k free).record (out.live k) mark

theorem Outside.epoch (out : Outside pid c c' written) (free : k ∉ written) :
    (IsEpoch c' pid k ↔ IsEpoch c pid k) ∧ (IsEpoch c pid k → epochAt c' k = epochAt c k) := by
  have at_ := out.record free (size := Rec.Epoch.size) (tag := Rec.Epoch.marker) (by decide)
  refine ⟨at_.1, fun is => ?_⟩
  unfold epochAt
  rw [at_.2 is]

theorem Outside.bid (out : Outside pid c c' written) (free : k ∉ written) :
    (IsBid c' pid k ↔ IsBid c pid k) ∧ (IsBid c pid k → bidAt c' k = bidAt c k) := by
  have at_ := out.record free (size := Rec.Bid.size) (tag := Rec.Bid.marker) (by decide)
  refine ⟨at_.1, fun is => ?_⟩
  unfold bidAt
  rw [at_.2 is]

theorem Outside.reward (out : Outside pid c c' written) (free : k ∉ written) :
    (IsReward c' pid k ↔ IsReward c pid k) ∧ (IsReward c pid k → rewardAt c' k = rewardAt c k) := by
  have at_ := out.record free (size := Rec.Reward.size) (tag := Rec.Reward.marker) (by decide)
  refine ⟨at_.1, fun is => ?_⟩
  unfold rewardAt
  rw [at_.2 is]

/-- An account has one kind of record. -/
theorem one_kind {a : ChainAcct} {s s' : UInt64} {t t' : UInt32} (is : IsRecord a pid s t)
    (also : IsRecord a pid s' t') : t = t' :=
  is.2.2.2.symm.trans also.2.2.2

theorem said_perm {rs rs' : List Pubkey} (perm : rs.Perm rs') : said c rs = said c rs' :=
  (perm.map _).sum_nat

theorem said_erase {rs : List Pubkey} {r : Pubkey} (member : r ∈ rs) :
    said c rs = (bidAt c r).amount.toNat + said c (rs.erase r) := by
  rw [said_perm (List.perm_cons_erase member)]
  rfl

theorem said_congr {rs : List Pubkey} (same : ∀ r ∈ rs, bidAt c' r = bidAt c r) : said c' rs = said c rs := by
  unfold said
  rw [List.map_congr_left fun r member => by rw [same r member]]

theorem books_calm (books : Books pid c) (calm : ∀ k, Calm pid c c' k) : Books pid c' := by
  have out : Outside pid c c' [] := ⟨fun k _ => calm k, books.live⟩
  have bid : ∀ r, IsBid c' pid r → IsBid c pid r ∧ bidAt c' r = bidAt c r := fun r is => by
    have at_ := out.record (k := r) (List.not_mem_nil) (size := Rec.Bid.size) (tag := Rec.Bid.marker) (by decide)
    have before := at_.1.mp is
    exact ⟨before, by
      unfold bidAt
      rw [at_.2 before]⟩
  have epoch : ∀ e, IsEpoch c pid e → IsEpoch c' pid e ∧ epochAt c' e = epochAt c e := fun e is => by
    have at_ := out.record (k := e) (List.not_mem_nil) (size := Rec.Epoch.size) (tag := Rec.Epoch.marker) (by decide)
    exact ⟨at_.1.mpr is, by
      unfold epochAt
      rw [at_.2 is]⟩
  have epochBack : ∀ e, IsEpoch c' pid e → IsEpoch c pid e := fun e is =>
    (out.record (k := e) (List.not_mem_nil) (by decide)).1.mp is
  have reward : ∀ g, IsReward c pid g → IsReward c' pid g ∧ rewardAt c' g = rewardAt c g := fun g is => by
    have at_ := out.record (k := g) (List.not_mem_nil) (size := Rec.Reward.size) (tag := Rec.Reward.marker)
      (by decide)
    exact ⟨at_.1.mpr is, by
      unfold rewardAt
      rw [at_.2 is]⟩
  refine ⟨fun k is => ((calm k).stays ((calm k).back is)).2.2, fun r is => ?_, fun e is => ?_, fun e is => ?_,
    fun e is open_ => ?_⟩
  · obtain ⟨before, same⟩ := bid r is
    obtain ⟨home, cfg⟩ := books.home r before
    rw [same, (epoch _ home).2]
    exact ⟨(epoch _ home).1, cfg⟩
  · have before := epochBack e is
    rw [(epoch e before).2]
    exact (reward _ (books.reward e before)).1
  · have before := epochBack e is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e before
    have same : said c' rs = said c rs := said_congr fun r member => by
      have is := ((exact_ r).mp member).1
      have at_ := out.record (k := r) (List.not_mem_nil) (size := Rec.Bid.size) (tag := Rec.Bid.marker) (by decide)
      unfold bidAt
      rw [at_.2 is]
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun is => ?_⟩, ?_, ?_⟩
    · obtain ⟨was, at_⟩ := (exact_ r).mp member
      have now := out.record (k := r) (List.not_mem_nil) (size := Rec.Bid.size) (tag := Rec.Bid.marker) (by decide)
      refine ⟨now.1.mpr was, ?_⟩
      unfold bidAt at at_ ⊢
      rw [now.2 was]
      exact at_
    · obtain ⟨was, same_⟩ := bid r is.1
      exact (exact_ r).mpr ⟨was, same_ ▸ is.2⟩
    · rw [(epoch e before).2, same]
      exact most
    · rw [(epoch e before).2, same]
      exact all
  · have before := epochBack e is
    rw [(epoch e before).2] at open_ ⊢
    rw [(reward _ (books.reward e before)).2]
    exact books.running e before open_

end Percolator.Reward.Proofs.History
