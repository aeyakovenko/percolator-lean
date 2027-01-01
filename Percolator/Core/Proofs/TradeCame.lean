import LeanSVM.Verify.OfferCallWorks
import Percolator.Core.Proofs.TradeCamePut
import Percolator.Core.Proofs.TradeBridge
import Percolator.Core.Proofs.TradeDone

/-!
# What Op 11 and Op 23 write, in the words of `Done`

`written`: from the tables and markets that the calculation left (`TradeAfter.Came`) and the writes after the call
(`OfferCall.Replied`), the records after are `Written`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeCame

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.OfferCall.OfferCall (put Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeRecords (bookWords)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Proofs.TradeRows Percolator.Core.Proofs.TradeTops Percolator.Core.Proofs.TradeCamePut
open Percolator.Core.Proofs.TradeFolds (One idAt)
open Percolator.Core.Proofs.TradeAfter (SumsOf)
open Percolator.Core.Proofs.TradeDone (Written Trader Holds Stored SameAccount marketWith)

/-! ### One portfolio -/

theorem sumOf_eq {d : ByteArray} (good : Good d) {f : Rec.Leg → UInt64} (zero : f noPosition = 0) :
    sumOf f d = sumRec f d := by
  refine congrArg List.sum (List.map_congr_left fun j mem => ?_)
  have lt : j < 8 := List.mem_range.mp mem
  dsimp only
  split
  · next free => rw [good.free j lt free, zero]; rfl
  · rfl

/-- A record with nothing that needs margin. -/
def Idle (l : Rec.Leg) : Prop := (l.active = 0 ∨ l.side = SIDE_FLAT) → l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0

theorem recordOf_idle (key : Pubkey) (id : UInt64) {y : Position} (fine : Fine y) (factor : UInt64) :
    Idle (recordOf key id y factor) := by
  intro idle
  have flat : y.long = 0 ∧ y.short = 0 := by
    rcases idle with none | side
    · exact absurd none (recordOf_used key id y factor)
    · change TradeTable.sideByte y = SIDE_FLAT at side
      unfold TradeTable.sideByte at side
      split at side
      · cases side
      · next l =>
        split at side
        · cases side
        · next s => exact ⟨Decidable.not_not.mp l, Decidable.not_not.mp s⟩
  have none := fine.flat flat.1 flat.2
  have lock : y.lock = 0 := UInt64.le_zero_iff.mp (none.1 ▸ fine.short)
  exact ⟨lock, none.1, none.2⟩

variable {T T' : ByteArray} {rows : List Row}

/-- The table of one side after the trade, under the header that is written over it. -/
theorem side_sound (rs : Rows T T' rows) (_good : Good T) (before : ∀ j < 8, Idle (positionIn T j))
    (new : ∀ r ∈ rows, ∀ y, r.now = some y → Fine y) : ∀ j < 8, Idle (positionIn T' j) := by
  intro j lt idle
  by_cases used : (positionIn T' j).active = 0
  · rw [rs.free j lt used]
    exact ⟨rfl, rfl, rfl⟩
  by_cases traded : (positionIn T' j).marketId ∈ rows.map (·.id)
  · obtain ⟨r, mem, is⟩ := List.mem_map.mp traded
    have at_ := rs.each r mem
    unfold Row.In at at_
    split at at_
    · next y now =>
      obtain ⟨k, small, factor_, held⟩ := at_
      have same : k = j := rs.once k small j lt (by rw [held]; exact recordOf_used _ _ _ _) used (by rw [held, ← is]; rfl)
      subst same
      rw [held] at idle ⊢
      exact recordOf_idle _ _ (new r mem y now) factor_ idle
    · exact absurd is.symm (at_ j lt used)
  · rw [← rs.rest j lt used traded] at idle ⊢
    exact before j lt idle

/-! ### The accounts -/

theorem filter_one {P : Nat → Bool} {j : Nat} : ∀ {n : Nat}, j < n → (∀ k < n, (P k = true ↔ k = j)) →
    (List.range n).filter P = [j]
  | 0, lt, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, lt, only => by
    rw [List.range_succ, List.filter_append]
    by_cases e : j = n
    · subst e
      rw [List.filter_eq_nil_iff.mpr fun k mk h => ?_, List.nil_append,
        List.filter_cons_of_pos ((only j (Nat.lt_succ_self _)).mpr rfl), List.filter_nil]
      have small := List.mem_range.mp mk
      have := (only k (Nat.lt_succ_of_lt small)).mp h
      omega
    · rw [filter_one (by omega) fun k h => only k (Nat.lt_succ_of_lt h),
        List.filter_cons_of_neg fun h => e ((only n (Nat.lt_succ_self _)).mp h).symm, List.filter_nil, List.append_nil]

theorem pos_after {c' : Chain} {p : Pubkey} {a : ChainAcct} {d : ByteArray} {ws : LeanSVM.Writes}
    (now : c'.acctOrEmpty p = { a with data := put d 0 ws })
    (ws_from : ∀ x ∈ ws.words.map (fun w => w.1.toNat), 136 ≥ x + 8) :
    ∀ j, positionIn (c'.acctOrEmpty p).data j = positionIn d j := by
  intro j
  rw [now, put_zero, Words.positionIn_eq, Words.positionIn_eq]
  refine Words.leg_other (clear rfl _ _ fun x m => .inr ?_) d
  have := ws_from x m
  omega

/-- One side: what stands under `p` after the trade. -/
structure Side (d : Deal) (p : Pubkey) (w : Purse) (ys : List Position) (done : List One) (T' : ByteArray) : Prop where
  portfolio : PortfolioOf d.before d.pid d.dex p
  length : ys.length = done.length
  rows : Rows (d.before.acctOrEmpty p).data T' (rowsTop done ys)
  sums : SumsOf w T'
  fine : ∀ y ∈ ys, Fine y
  now : d.after.acctOrEmpty p = { d.before.acctOrEmpty p with data := put T' 0 (headWords w) }

/-- The traded markets: passed ones of this DEX, one number each, and every record is in a passed market. -/
structure Markets (d : Deal) (passed : List Pubkey) (done : List One) : Prop where
  fills : d.fills.map (·.market) = done.map (·.e.key)
  seen : ∀ z ∈ done, z.e.key ∈ passed ∧ z.e.acct = d.before.acctOrEmpty z.e.key ∧
    idAt z.e = (marketAt d.before z.e.key).marketId
  of : ∀ m ∈ passed, MarketOf d.before d.pid d.dex m
  apart : ∀ m ∈ passed, ∀ m' ∈ passed,
    (marketAt d.before m).marketId = (marketAt d.before m').marketId → m = m'

attribute [local irreducible] Percolator.Core.Audit.positionIn
variable {d : Deal} {p : Pubkey} {w : Purse} {ys : List Position} {done : List One} {passed : List Pubkey}

theorem trader (sane : Sane d.before d.pid d.dex) (ms : Markets d passed done)
    (side : Side d p w ys done T') (all : ∀ l ∈ positions d.before p, l.market ∈ passed) : Trader d p w ys := by
  have good : Good (d.before.acctOrEmpty p).data := TradeBridge.good_of sane side.portfolio
  have rs := side.rows
  have size : T'.size = 968 := rs.size
  have legs : ∀ j, positionIn (d.after.acctOrEmpty p).data j = positionIn T' j :=
    pos_after side.now (by rw [headOffs]; decide)
  have data : (d.after.acctOrEmpty p).data = put T' 0 (headWords w) := by rw [side.now]
  have header : portfolioAt d.after p = { portfolioAt d.before p with
      capital := w.free, totalLockedMm := w.locked, totalMm := w.allMm, totalIm := w.allIm } := by
    unfold portfolioAt
    rw [data, portfolio_put _ size, header_same rs.head]
  have ids : (rowsTop done ys).map (·.id) = done.map (idAt ·.e) := rowsTop_ids side.length
  have named : ∀ l ∈ positions d.before p, l.marketId = (marketAt d.before l.market).marketId := fun l hl =>
    ((sane.2.1 p side.portfolio).2.2.2 l hl).2.1
  -- a record after the trade in market `k` has its number
  have after : ∀ k ∈ passed, ∀ j < 8, (positionIn T' j).active ≠ 0 →
      ((positionIn T' j).market = k ↔ (positionIn T' j).marketId = (marketAt d.before k).marketId) := by
    intro k mem j lt used
    by_cases traded : (positionIn T' j).marketId ∈ (rowsTop done ys).map (·.id)
    · obtain ⟨z, zm, is⟩ := List.mem_map.mp (ids ▸ traded)
      obtain ⟨r, rm, rid⟩ := List.mem_map.mp traded
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem rm
      have long : i < done.length ∧ i < ys.length := by
        unfold rowsTop at hi
        rw [List.length_zipWith] at hi
        omega
      have row : (rowsTop done ys)[i] = ⟨done[i].e.key, idAt done[i].e, keep ys[i]⟩ := List.getElem_zipWith ..
      have at_ := rs.each _ (List.getElem_mem hi)
      rw [row] at at_ rid
      have zseen := ms.seen _ (List.getElem_mem long.1)
      unfold Row.In at at_
      split at at_
      · next y now =>
        obtain ⟨j', small, factor_, held⟩ := at_
        have same : j' = j := rs.once j' small j lt (by rw [held]; exact recordOf_used _ _ _ _) used
          (by rw [held, ← rid]; rfl)
        subst same
        have key : (positionIn T' j').market = done[i].e.key := by rw [held]; rfl
        have number : (positionIn T' j').marketId = (marketAt d.before done[i].e.key).marketId :=
          rid.symm.trans zseen.2.2
        constructor
        · intro is_
          rw [number, ← is_, key]
        · intro is_
          rw [key]
          exact ms.apart _ zseen.1 _ mem (number.symm.trans is_)
      · exact absurd rid.symm (at_ j lt used)
    · have same := rs.rest j lt used traded
      have hl : positionIn (d.before.acctOrEmpty p).data j ∈ positions d.before p :=
        TradeBridge.mem_positions.mpr ⟨j, lt, rfl, by rw [same]; exact used⟩
      have nm := named _ hl
      rw [same] at hl nm
      constructor
      · intro is
        rw [nm, is]
      · intro is
        exact ms.apart _ (all _ hl) _ mem (nm.symm.trans is)
  have legsAfter : ∀ k, legsIn d.after p k =
      ((List.range 8).map (positionIn T')).filter (fun l => decide (l.market = k) && decide (l.active ≠ 0)) := by
    intro k
    unfold legsIn positions
    rw [List.filter_filter, List.map_congr_left fun j _ => legs j]
  have legsBefore : ∀ k, legsIn d.before p k = ((List.range 8).map (positionIn (d.before.acctOrEmpty p).data)).filter
      (fun l => decide (l.market = k) && decide (l.active ≠ 0)) := by
    intro k
    unfold legsIn positions
    rw [List.filter_filter]
  refine ⟨?_, header, ?_, ?_, ?_, ?_⟩
  · unfold SameAccount
    rw [side.now]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change (put T' 0 (headWords w)).size = (d.before.acctOrEmpty p).data.size
      rw [put_zero, Words.put_size, size, side.portfolio.2.1]
      rfl
    · change byteArrayReadU32 (put T' 0 (headWords w)) 0 = _
      rw [put_zero, half (headOffs w) 0 (by decide)]
      unfold byteArrayReadU32
      rw [rs.head 0 (by decide), rs.head (0 + 1) (by decide), rs.head (0 + 2) (by decide),
        rs.head (0 + 3) (by decide)]
  · intro x mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    rw [List.length_zip] at hi
    have long : i < done.length := by
      have := side.length
      omega
    rw [List.getElem_zip]
    dsimp only
    have market : (d.fills[i]'(by omega)).market = done[i].e.key := by
      have := congrArg (·[i]?) ms.fills
      simp only [List.getElem?_map, List.getElem?_eq_getElem long,
        List.getElem?_eq_getElem (show i < d.fills.length by omega), Option.map_some, Option.some.injEq] at this
      exact this
    have zseen := ms.seen _ (List.getElem_mem long)
    have number : ((d.fills[i]'(by omega)).m d.before).marketId = idAt done[i].e := by
      rw [zseen.2.2, ← market]
      rfl
    rw [market, number]
    have lt' : i < (rowsTop done ys).length := by
      unfold rowsTop
      rw [List.length_zipWith]
      omega
    have row : (rowsTop done ys)[i] = ⟨done[i].e.key, idAt done[i].e, keep (ys[i]'(by omega))⟩ :=
      List.getElem_zipWith ..
    have at_ := rs.each _ (List.getElem_mem lt')
    rw [row] at at_
    unfold keep Row.In at at_
    unfold Stored
    rw [legsAfter]
    split
    · next empty =>
      rw [ite_eq_left empty] at at_
      dsimp only at at_
      refine List.filter_eq_nil_iff.mpr fun l ml h => ?_
      obtain ⟨j, mj, rfl⟩ := List.mem_map.mp ml
      have lt := List.mem_range.mp mj
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact at_ j lt h.2 (((after _ zseen.1 j lt h.2).mp h.1).trans zseen.2.2.symm)
    · next full =>
      rw [ite_eq_right full] at at_
      obtain ⟨j, lt, factor_, held⟩ := at_
      have used : (positionIn T' j).active ≠ 0 := by rw [held]; exact recordOf_used _ _ _ _
      have only : ∀ j' < 8, (decide ((positionIn T' j').market = done[i].e.key) &&
          decide ((positionIn T' j').active ≠ 0)) = true ↔ j' = j := by
        intro j' small
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro h
          refine rs.once j' small j lt h.2 used ?_
          rw [(after _ zseen.1 j' small h.2).mp h.1, held, ← zseen.2.2]
          rfl
        · rintro rfl
          exact ⟨by rw [held]; rfl, used⟩
      refine ⟨positionIn T' j, ?_, ?_⟩
      · have one : (List.range 8).filter ((fun l : Rec.Leg => decide (l.market = done[i].e.key) &&
            decide (l.active ≠ 0)) ∘ positionIn T') = [j] := filter_one lt fun j' small => only j' small
        rw [List.filter_map, one]
        rfl
      · rw [held]
        exact ⟨⟨recordOf_used _ _ _ _, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k other
    rw [legsAfter, legsBefore]
    rw [List.filter_map, List.filter_map]
    have key : ∀ z ∈ done, z.e.key ≠ k := fun z hz e =>
      other (by rw [ms.fills]; exact List.mem_map.mpr ⟨z, hz, e⟩)
    -- a record of `k` is in a place that no fill wrote
    have untouchedAfter : ∀ j < 8, (positionIn T' j).market = k → (positionIn T' j).active ≠ 0 →
        positionIn T' j = positionIn (d.before.acctOrEmpty p).data j := by
      intro j lt is used
      refine (rs.rest j lt used fun traded => ?_).symm
      obtain ⟨r, rm, rid⟩ := List.mem_map.mp traded
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem rm
      have long : i < done.length := by
        unfold rowsTop at hi
        rw [List.length_zipWith] at hi
        omega
      have row : (rowsTop done ys)[i] = ⟨done[i].e.key, idAt done[i].e, keep (ys[i]'(by
        have := side.length
        omega))⟩ := List.getElem_zipWith ..
      have at_ := rs.each _ (List.getElem_mem hi)
      rw [row] at at_ rid
      unfold Row.In at at_
      split at at_
      · obtain ⟨j', small, factor_, held⟩ := at_
        have same : j' = j := rs.once j' small j lt (by rw [held]; exact recordOf_used _ _ _ _) used
          (by rw [held, ← rid]; rfl)
        subst same
        exact key _ (List.getElem_mem long) (by rw [← is, held]; rfl)
      · exact absurd rid.symm (at_ j lt used)
    have untouchedBefore : ∀ j < 8, (positionIn (d.before.acctOrEmpty p).data j).market = k →
        (positionIn (d.before.acctOrEmpty p).data j).active ≠ 0 →
        positionIn T' j = positionIn (d.before.acctOrEmpty p).data j := by
      intro j lt is used
      refine rs.kept j lt used fun traded => ?_
      obtain ⟨z, zm, zid⟩ := List.mem_map.mp (ids ▸ traded)
      have hl : positionIn (d.before.acctOrEmpty p).data j ∈ positions d.before p :=
        TradeBridge.mem_positions.mpr ⟨j, lt, rfl, used⟩
      have zseen := ms.seen z zm
      have := ms.apart _ (all _ hl) _ zseen.1 ((named _ hl).symm.trans (zid.symm.trans zseen.2.2))
      exact key z zm (this.symm.trans is)
    have same : ∀ j ∈ List.range 8, ((fun l : Rec.Leg => decide (l.market = k) && decide (l.active ≠ 0)) ∘
        positionIn T') j = ((fun l : Rec.Leg => decide (l.market = k) && decide (l.active ≠ 0)) ∘
        positionIn (d.before.acctOrEmpty p).data) j := by
      intro j mj
      have lt := List.mem_range.mp mj
      rw [Bool.eq_iff_iff]
      simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        rwa [← untouchedAfter j lt h.1 h.2]
      · intro h
        rwa [untouchedBefore j lt h.1 h.2]
    rw [List.filter_congr same]
    refine List.map_congr_left fun j mj => ?_
    obtain ⟨mj, h⟩ := List.mem_filter.mp mj
    simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact untouchedBefore j (List.mem_range.mp mj) h.1 h.2
  · intro j lt free
    rw [legs] at free ⊢
    exact rs.free j lt free
  · have idleBefore : ∀ j < 8, Idle (positionIn (d.before.acctOrEmpty p).data j) :=
      (sane.2.1 p side.portfolio).1.2.2.2
    have idle : ∀ j < 8, Idle (positionIn T' j) := side_sound rs good idleBefore fun r mem y now => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      have long : i < done.length ∧ i < ys.length := by
        unfold rowsTop at hi
        rw [List.length_zipWith] at hi
        omega
      have row : (rowsTop done ys)[i] = ⟨done[i].e.key, idAt done[i].e, keep ys[i]⟩ := List.getElem_zipWith ..
      rw [row] at now
      unfold keep at now
      split at now
      · cases now
      · cases now
        exact side.fine _ (List.getElem_mem long.2)
    have good' : Good (d.after.acctOrEmpty p).data := by
      refine ⟨?_, fun j lt free => ?_, fun i hi j hj ui uj e => ?_⟩
      · rw [data, put_zero, Words.put_size, size]
      · rw [legs] at free ⊢
        exact rs.free j lt free
      · rw [legs] at ui uj e
        rw [legs] at e
        exact rs.once i hi j hj ui uj e
    have sum (f : Rec.Leg → UInt64) (zero : f noPosition = 0) : sumOf f (d.after.acctOrEmpty p).data = sumRec f T' := by
      rw [sumOf_eq good' zero]
      exact congrArg List.sum (List.map_congr_left fun j _ => by rw [legs])
    have h := header
    unfold portfolioAt at h
    refine ⟨?_, ?_, ?_, fun j lt => ?_⟩
    · rw [h, sum _ rfl]
      exact side.sums.locked
    · rw [h, sum _ rfl]
      exact side.sums.mm
    · rw [h, sum _ rfl]
      exact side.sums.im
    · dsimp only
      rw [legs]
      exact idle j lt

/-! ### All of it -/

/-- The accounts after the trade, as the writes after the call left them. `x` is `p.1`, the markets are `done`. -/
structure Wrote (d : Deal) (matcher : List Pubkey) (done : List One) (c₂ : Chain)
    (out : List (Pubkey × ByteArray)) (a b : Purse) (TA TB : ByteArray) : Prop where
  replied : Replied d.before c₂ d.after d.pid out
  out : out = (done.map fun z => (z.e.key, put z.e.acct.data 0 (bookWords z.v.book))) ++
    [(d.a, put TA 0 (headWords a)), (d.b, put TB 0 (headWords b))]
  quiet : ∀ k, k ∉ matcher → c₂.acctOrEmpty k = d.before.acctOrEmpty k

variable {matcher : List Pubkey} {done : List One} {passed : List Pubkey} {d : Deal} {c₂ : Chain}
  {out : List (Pubkey × ByteArray)} {a b : Purse} {TA TB : ByteArray}

theorem wrote_at (w : Wrote d matcher done c₂ out a b TA TB) {k : Pubkey} {data : ByteArray} (mem : (k, data) ∈ out)
    (out_ : k ∉ matcher) (there : (d.before.acctOrEmpty k).data.size ≠ 0) :
    d.after.acctOrEmpty k = { d.before.acctOrEmpty k with data := data } := by
  have same := w.quiet k out_
  have found : ∃ acct, c₂.accts k = some acct := by
    cases h : c₂.accts k with
    | none =>
      refine absurd ?_ there
      rw [← same]
      unfold Chain.acctOrEmpty
      rw [h]
      rfl
    | some acct => exact ⟨acct, rfl⟩
  obtain ⟨acct, found⟩ := found
  have is : acct = d.before.acctOrEmpty k := by
    rw [← same]
    unfold Chain.acctOrEmpty
    rw [found]
  have now := w.replied.written (k, data) mem acct found
  unfold Chain.acctOrEmpty
  rw [now, is]
  rfl

/-- What the calculation left in one side's table. -/
structure Left (d : Deal) (p : Pubkey) (w : Purse) (ys : List Position) (done : List One) (T : ByteArray) : Prop where
  portfolio : PortfolioOf d.before d.pid d.dex p
  length : ys.length = done.length
  rows : Rows (d.before.acctOrEmpty p).data T (rowsTop done ys)
  sums : SumsOf w T
  fine : ∀ y ∈ ys, Fine y

theorem written (sane : Sane d.before d.pid d.dex) (ms : Markets d passed done)
    (_two : d.a ≠ d.b) {X Y : Purse × List Position} {TA TB : ByteArray}
    (sa : Left d d.a X.1 X.2 done TA) (sb : Left d d.b Y.1 Y.2 done TB)
    (allA : ∀ l ∈ positions d.before d.a, l.market ∈ passed) (allB : ∀ l ∈ positions d.before d.b, l.market ∈ passed)
    {rs : List (TradeBatch.Offer × TradeBatch.Result)} (books : rs.map (·.2.book) = done.map (·.v.book))
    (quietM : ∀ k ∈ matcher, k ∉ passed ∧ k ≠ d.a ∧ k ≠ d.b)
    (stranger : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ d.pid ∧
      byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = MAGIC_MRET)
    (w : Wrote d matcher done c₂ out X.1 Y.1 TA TB) : Written d matcher rs X Y := by
  have notMatcher : ∀ p, PortfolioOf d.before d.pid d.dex p → p = d.a ∨ p = d.b → p ∉ matcher := by
    intro p _ is mem
    have := quietM p mem
    rcases is with rfl | rfl
    · exact this.2.1 rfl
    · exact this.2.2 rfl
  have side (p : Pubkey) (q : Purse) (ys : List Position) (T : ByteArray) (l : Left d p q ys done T)
      (mem : (p, put T 0 (headWords q)) ∈ out) (no : p ∉ matcher) : Side d p q ys done T :=
    ⟨l.portfolio, l.length, l.rows, l.sums, l.fine, wrote_at w mem no (by
      rw [l.portfolio.2.1]
      decide)⟩
  have firstSide := side d.a X.1 X.2 TA sa (by rw [w.out]; simp) (notMatcher _ sa.portfolio (.inl rfl))
  have secondSide := side d.b Y.1 Y.2 TB sb (by rw [w.out]; simp) (notMatcher _ sb.portfolio (.inr rfl))
  refine ⟨fun x mem => ?_, trader sane ms firstSide allA, trader sane ms secondSide allB, fun k other => ?_,
    stranger⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    rw [List.length_zip] at hi
    have lengths : rs.length = done.length := by
      have := congrArg List.length books
      simpa only [List.length_map] using this
    have long : i < done.length := by omega
    rw [List.getElem_zip]
    dsimp only
    have market : (d.fills[i]'(by omega)).market = done[i].e.key := by
      have := congrArg (·[i]?) ms.fills
      simp only [List.getElem?_map, List.getElem?_eq_getElem long,
        List.getElem?_eq_getElem (show i < d.fills.length by omega), Option.map_some, Option.some.injEq] at this
      exact this
    have book : (rs[i]'(by omega)).2.book = done[i].v.book := by
      have := congrArg (·[i]?) books
      simp only [List.getElem?_map, List.getElem?_eq_getElem long,
        List.getElem?_eq_getElem (show i < rs.length by omega), Option.map_some, Option.some.injEq] at this
      exact this
    have zseen := ms.seen _ (List.getElem_mem long)
    have is := ms.of _ zseen.1
    have now := wrote_at w (k := done[i].e.key) (data := put done[i].e.acct.data 0 (bookWords done[i].v.book))
      (by
        rw [w.out]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem long)))
      (fun m => (quietM _ m).1 zseen.1)
      (by
        rw [is.2.1]
        decide)
    have size : (d.before.acctOrEmpty done[i].e.key).data.size = Rec.Market.size.toNat := is.2.1
    refine ⟨?_, ?_⟩
    · rw [market]
      unfold SameAccount
      rw [now, zseen.2.1]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · change (put (d.before.acctOrEmpty done[i].e.key).data 0 (bookWords done[i].v.book)).size = _
        rw [put_zero, Words.put_size]
      · change byteArrayReadU32 (put (d.before.acctOrEmpty done[i].e.key).data 0 (bookWords done[i].v.book)) 0 = _
        rw [put_zero, half (bookOffs _) 0 (by decide)]
    · unfold Fill.m marketAt
      rw [market, book, now, zseen.2.1]
      exact market_put _ size _
  · have no : k ∉ out.map Prod.fst := by
      intro mem
      rw [w.out, List.map_append, List.map_map, List.mem_append] at mem
      rcases mem with mem | mem
      · obtain ⟨z, zm, rfl⟩ := List.mem_map.mp mem
        refine other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)))
        rw [ms.fills]
        exact List.mem_map_of_mem zm
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact other List.mem_cons_self
        · exact other (List.mem_cons_of_mem _ List.mem_cons_self)
    have quiet := w.quiet k fun m =>
      other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
    rw [w.replied.others k no (by rw [quiet]; omega), quiet]

end Percolator.Core.Proofs.TradeCame
