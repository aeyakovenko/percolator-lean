import Percolator.Core.Impl.TakeoverProgram
import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.TakeoverSigned
import LeanSVM.Verify.OfferCallModel

/-!
# An accepted `TakeoverProgram.call` is a takeover

What `call.before`, `call.after` and the runtime's writes give, in the words of `TakeoverDone.Done` and `Signed`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverRan

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TakeoverProgram

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What the handler reads. -/
abbrev inp (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (count : 4 ≤ ms.length) : Query.Inputs (Fin 4) :=
  trailingInputs c ms sg ix pid (prefixIndex 4 count) 4

variable (count : 4 ≤ ms.length)

theorem read_eval {a : Read} (h : call.reads.read.eval (inp c ms sg ix pid count) = .ok a) :
    let x := inp c ms sg ix pid count
    x.signer 3 = true ∧ byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.ownerOff.toNat = x.key 3 ∧
      a.capT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.capitalOff.toNat ∧
      a.lockT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalLockedMmOff.toNat ∧
      a.mmT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalMmOff.toNat ∧
      a.imT = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.totalImOff.toNat ∧
      a.capL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat ∧
      a.lockL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalLockedMmOff.toNat ∧
      a.mmL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalMmOff.toNat ∧
      a.imL = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalImOff.toNat ∧
      a.len = UInt64.ofNat x.ix.size := by
  intro x
  change _ = Except.ok a at h
  simp only [call, reads, query_bind, query_pure, Query.signer, Query.same, Query.check, Query.word, Query.ixLen,
    Key.get, Except.ok.injEq, exists_eq_left', succeeds_test] at h
  obtain ⟨_, ⟨h1, -⟩, _, ⟨h2, -⟩, _, ⟨h3, -⟩, _, ⟨h4, -⟩, rfl⟩ := h
  exact ⟨h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- A passed market: what `admit` asks of it. -/
theorem entry_ok (bounds : AgaveTxBounds c ms sg ix) {e : TrailEntry} (mem : e ∈ (inp c ms sg ix pid count).rest)
    (ok : call.admit (inp c ms sg ix pid count) e = .ok ()) :
    e.acct = c.acctOrEmpty e.key ∧ (∃ m ∈ ms, m.key = e.key) ∧
      MarketOf c pid ((inp c ms sg ix pid count).key 0) e.key := by
  have bound := bounds.2.1
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries mem
  unfold OfferCall.admit at ok
  simp only [call, reads] at ok
  split at ok
  · cases ok
  obtain ⟨⟨⟩, checked, ok⟩ := Join.bind_ok.mp ok
  have sat := (VerifiedHandler.AccountSpec.check_eval_ok_iff _ _ _).mp checked
  simp only [List.forIn_cons, List.forIn_nil] at ok
  split at ok
  · cases ok
  rename_i dex
  rw [Bool.not_eq_true, bne_eq_false_iff_eq] at dex
  have owner : (c.acctOrEmpty (ms[j].key)).owner = pid := sat.owner
  have size : UInt64.ofNat (c.acctOrEmpty (ms[j].key)).data.size = Rec.Market.size := sat.exactSize _ rfl
  have tag : byteArrayReadU32 (c.acctOrEmpty (ms[j].key)).data 0 = Rec.Market.marker := sat.tag 0 _ rfl
  refine ⟨rfl, ⟨ms[j], List.getElem_mem .., rfl⟩, owner, ?_, tag, dex⟩
  have := congrArg UInt64.toNat size
  have small : (c.acctOrEmpty (ms[j].key)).data.size < 2 ^ 64 := by
    have := bound ms[j] (List.getElem_mem ..)
    omega
  rwa [UInt64.toNat_ofNat_of_lt' small] at this

/-- One of the two portfolio accounts. -/
theorem portfolio_ok (bounds : AgaveTxBounds c ms sg ix) (i : Fin 4)
    (sat : VerifiedHandler.AccountSpec.Sat (inp c ms sg ix pid count) i Impl.TradeRecords.portfolioSpec)
    (dex : byteArrayReadPubkey ((inp c ms sg ix pid count).acct i).data Rec.Portfolio.dexOff.toNat =
      (inp c ms sg ix pid count).key 0) :
    PortfolioOf c pid ((inp c ms sg ix pid count).key 0) ((inp c ms sg ix pid count).key i) := by
  have owner : (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).owner = pid := sat.owner
  have size : UInt64.ofNat (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data.size = Rec.Portfolio.accountSize :=
    sat.exactSize _ rfl
  have tag : byteArrayReadU32 (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data 0 = Rec.Portfolio.marker :=
    sat.tag 0 _ rfl
  refine ⟨owner, ?_, tag, dex⟩
  have small : (c.acctOrEmpty ((inp c ms sg ix pid count).key i)).data.size < 2 ^ 64 := by
    have := bounds.2.1 ms[(prefixIndex 4 count i).val] (List.getElem_mem ..)
    change (c.acctOrEmpty ms[(prefixIndex 4 count i).val].key).data.size < 2 ^ 64
    omega
  have := congrArg UInt64.toNat size
  rwa [UInt64.toNat_ofNat_of_lt' small] at this

theorem all_in : ∀ (l u : List Nat), l.Nodup → l ⊆ u → u.length ≤ l.length → ∀ x ∈ u, x ∈ l
  | [], u, _, _, le, x, mx => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp le)] at mx
    exact nomatch mx
  | y :: l, u, nd, sub, le, x, mx => by
    by_cases same : x = y
    · exact same ▸ List.mem_cons_self
    rw [List.nodup_cons] at nd
    have yu : y ∈ u := sub List.mem_cons_self
    refine List.mem_cons_of_mem _ (all_in l (u.erase y) nd.2 (fun z mz => ?_) ?_ x ((List.mem_erase_of_ne same).mpr mx))
    · exact (List.mem_erase_of_ne fun h : z = y => nd.1 (h ▸ mz)).mpr (sub (List.mem_cons_of_mem _ mz))
    · rw [List.length_erase_of_mem yu]
      rw [List.length_cons] at le
      omega

/-- **Covered**: every used record of a table belongs to one of the passed markets. -/
theorem all_found (a : Fin 4) (x : Query.Inputs (Fin 4))
    (l : List TrailEntry) (nodup : (l.map call.idOf).Nodup)
    (count_ : l.countP (Join.recorded call x (Impl.TradeRecords.holdings a)) =
      Join.usedIn x (Impl.TradeRecords.holdings a)) (j : Nat) (lt : j < 8)
    (used : (positionIn (x.acct a).data j).active ≠ 0) :
    ∃ e ∈ l, call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key = .ok (some j) := by
  let found : TrailEntry → Option Nat := fun e =>
    match call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key with
    | .ok r => r
    | .error _ => none
  have finds : ∀ e i, found e = some i →
      call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key = .ok (some i) := by
    intro e i h
    simp only [found] at h
    split at h
    · rename_i r eq
      rw [eq, h]
    · cases h
  have len : (l.filterMap found).length = l.countP (Join.recorded call x (Impl.TradeRecords.holdings a)) := by
    rw [List.length_filterMap_eq_countP]
    refine List.countP_congr fun e _ => ?_
    change (found e).isSome = true ↔
      Join.isFound (call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key) = true
    simp only [found]
    rcases call.find (Impl.TradeRecords.holdings a) (x.acct a).data (call.idOf e) e.key with _ | _ | _
    all_goals exact Iff.rfl
  have once : (l.filterMap found).Nodup := by
    have apart : l.Pairwise fun e f => call.idOf e ≠ call.idOf f := List.pairwise_map.mp nodup
    refine List.pairwise_filterMap.mpr (apart.imp fun ne i hi k hk same => ne ?_)
    subst same
    exact (TradeTable.find_some (finds _ _ hi)).2.2.1.symm.trans (TradeTable.find_some (finds _ _ hk)).2.2.1
  have sub : l.filterMap found ⊆ (List.range 8).filter (OfferCall.OfferCall.inUse (Impl.TradeRecords.holdings a) (x.acct a).data) := by
    intro i mem
    obtain ⟨e, -, h⟩ := List.mem_filterMap.mp mem
    have f := TradeTable.find_some (finds _ _ h)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr f.1, TradeTable.inUse_iff.mpr f.2.1⟩
  have mem : j ∈ l.filterMap found :=
    all_in _ _ once sub (Nat.le_of_eq (by
        rw [len, count_, ← List.countP_eq_length_filter]
        rfl)) j
      (List.mem_filter.mpr ⟨List.mem_range.mpr lt, TradeTable.inUse_iff.mpr used⟩)
  obtain ⟨e, at_, h⟩ := List.mem_filterMap.mp mem
  exact ⟨e, at_, finds _ _ h⟩

/-- The id that the program takes from a passed market is the market's number. -/
theorem id_is {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) : call.idOf e = (marketAt c e.key).marketId := by
  unfold OfferCall.idOf
  rw [acct]
  rfl

/-- The record that the program finds for a passed market is the position that the promises read. -/
theorem read_is {pid' dex p : Pubkey} (sane : Positions.Sane c pid' dex) (is : PortfolioOf c pid' dex p)
    {e : TrailEntry} (acct : e.acct = c.acctOrEmpty e.key) (a : Fin 4) {r : Option Nat}
    (found : call.find (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data (call.idOf e) e.key = .ok r) :
    call.positionAt (Impl.TradeRecords.holdings a) (c.acctOrEmpty p).data r = TradeDone.read c p e.key ∧
      (∀ j, r = some j → j < 8 ∧ TradeText.legsIn c p e.key = [positionIn (c.acctOrEmpty p).data j]) ∧
      (r = none → TradeText.legsIn c p e.key = []) := by
  have held : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
      positionIn (c.acctOrEmpty p).data j ∈ Positions.positions c p := fun j lt used =>
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩, decide_eq_true used⟩
  have one := TradeDone.one_record (k := e.key) sane is
  cases r with
  | some j =>
    have f := TradeTable.find_some found
    have legs : TradeText.legsIn c p e.key = [positionIn (c.acctOrEmpty p).data j] := by
      have mem : positionIn (c.acctOrEmpty p).data j ∈ TradeText.legsIn c p e.key :=
        List.mem_filter.mpr ⟨held j f.1 f.2.1, decide_eq_true f.2.2.2⟩
      rcases one with h | ⟨l, h, -, -⟩
      · rw [h] at mem
        cases mem
      · rw [h] at mem ⊢
        rw [List.mem_singleton.mp mem]
    refine ⟨?_, fun i h => by cases h; exact ⟨f.1, legs⟩, nofun⟩
    unfold OfferCall.positionAt TradeDone.read
    rw [legs]
    exact TradeViews.position_eval a _ j
  | none =>
    have legs : TradeText.legsIn c p e.key = [] := by
      rcases one with h | ⟨l, h, mem, of⟩
      · exact h
      exfalso
      obtain ⟨mapped, used⟩ := List.mem_filter.mp mem
      obtain ⟨j, lt, rfl⟩ := List.mem_map.mp mapped
      have number := ((sane.2.1 p is).2.2.2 _ mem).2.1
      rw [of, ← id_is acct] at number
      exact TradeTable.find_none found j (List.mem_range.mp lt) (of_decide_eq_true used) number
    refine ⟨?_, nofun, fun _ => legs⟩
    unfold OfferCall.positionAt TradeDone.read
    rw [legs]
    exact TradeViews.position_zeros

end Percolator.Core.Proofs.TakeoverRan
