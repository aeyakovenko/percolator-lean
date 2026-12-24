import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeStays
import Percolator.Core.Proofs.TradeOp11Example
import Percolator.Core.Proofs.TradeSignedDone

/-! The old promises about trades, from the sentences of the pages of Ops 11 and 23 alone. Every sentence that is used
is a hypothesis, except `Stays`, which is taken from the program's proof. Sentences 5, 7 and 11b say all of it but one
point: that the portfolios and the traded markets keep their record marker.

* `PromiseCoreTradeFwd.core_dispatch_bilateral_reduce_close_exists`: `reduce_at_mark`, `reduce_works`,
  `payer_closes`; the state afterwards (`Reduced`, `bilatMkt`): `call_reduced`, with `Stays` added;
  both together: `at_mark_reduced`, `works_reduced`.
* `AbstractTradeAndLiqSpecs`, the trade half: who may ask, the quotes, the margins and the credit.

Not repeated: `both_signed` (`handleTrade_spec`), `opened_both` and `handed_over` for Op 11 are in `wip-w143/derive/BackwardSafety.lean`. -/
set_option autoImplicit false

namespace OldFromNewTrade
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.PortfolioText (resultOf)

/-! ### Op 23: who may ask, and which answers count -/
section Matcher
open Percolator.Core.Audit.TradeOp23

/-- `tradeWithMatcherEntry_auth_spec`: the taker signed for their own portfolio; the maker's portfolio names this
matcher account, the matcher program owns it and is not Core; and that program was called once, about these orders.
Two parts of the old sentence do not follow: that the matcher is executable, and that at least one market is traded. -/
theorem matcher_auth (onlyIf : OnlyIf) (once : AskedOnce) (t : Call) (h : t.Happened) :
    t.takerOwner.signed ∧ t.taker.before.owner = t.takerOwner.key ∧ PortfolioOf t.c t.pid t.dex.key t.taker.key ∧
    PortfolioOf t.c t.pid t.dex.key t.maker.key ∧ t.taker.key ≠ t.maker.key ∧
    t.maker.before.matcherCtx = t.ctx.key ∧ t.maker.before.matcherCtx ≠ Pubkey.zero ∧
    t.ctx.old.owner = t.matcher.key ∧ t.matcher.key ≠ t.pid ∧ t.orders.length ≤ 8 ∧
    CalledOnce t.c t.calls t.matcher.key t.ctx.key t.maker.key t.instructions.key t.orders := by
  obtain ⟨⟨two, -, -, -, -, -, -, -, taker, maker, signs, owns, -, chose, some, own, -, -, other, -⟩, eight, -⟩ :=
    onlyIf t h
  exact ⟨signs, owns, taker, maker, two, chose, chose ▸ some, own, other, eight, once t h⟩

/-- `matcherHeader_valid`, `matcherLeg_valid`, `tradeStage_qty`, `settleOffersLoopDsl_spec`: only a good answer to this
very call is used, and every fill is within what the taker asked. -/
theorem only_valid_quotes (does : WhatItDoes) (good : OnlyGoodAnswers) (t : Call) (h : t.Happened) :
    Answered t.c t.maker.key t.ctx.key t.orders t.ctx.new.data ∧ WithinLimits t.orders t.ctx.new.data ∧
    Asked t.deal (asked t.orders) :=
  ⟨(good t h).1, (good t h).2, (does t h).2.1⟩

end Matcher

/-! ### Margins, for both operations -/

/-- `tradeCore_openImChecks`, `requireTradeIm_header`, `checkAllLegsFreshLoop_snapshot`: if a call opens anything, both
have the initial margin afterwards, their prices are young and their positions settled. -/
theorem opened (d : Deal) (more : MoreNeedsAll d) (hidden : NoHiddenLoss d) (f : Fill) (mem : f ∈ d.fills)
    (opens : 0 < f.bothOpen d.before) : ∀ p ∈ [d.a, d.b],
    (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p ∧ Priced d.after p ∧ Settled d.after p := by
  intro p mine
  have needs : NeedsInitial d.before p d.fills := ⟨f, mem, .inl (by
    unfold Fill.adds
    omega)⟩
  exact ⟨(more p mine).2 needs, ((more p mine).1 (.inl needs)).2.1, (hidden p mine).2.1⟩

/-- `tradeCore_handOffImCheck`: whoever takes contracts over from the other has the initial margin afterwards. -/
theorem took_over (d : Deal) (more : MoreNeedsAll d) (hidden : NoHiddenLoss d) (f : Fill) (mem : f ∈ d.fills)
    (p : Pubkey) (mine : p ∈ [d.a, d.b]) (adds : 0 < f.adds d.before p) :
    (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p ∧ Priced d.after p ∧ Settled d.after p := by
  have needs : NeedsInitial d.before p d.fills := ⟨f, mem, .inl adds⟩
  exact ⟨(more p mine).2 needs, ((more p mine).1 (.inl needs)).2.1, (hidden p mine).2.1⟩

/-- Somebody takes over what is handed over. -/
theorem handed_to_one (f : Fill) (c : Chain) (two : f.buyer ≠ f.seller) (over : 0 < f.handedOver c) :
    ∃ p ∈ [f.buyer, f.seller], 0 < f.adds c p := by
  by_cases h : f.bothClose c < (position c f.seller f.market).toNat
  · refine ⟨f.buyer, List.mem_cons_self, ?_⟩
    unfold Fill.adds
    rw [ite_eq_left (by simp [h])]
    omega
  · refine ⟨f.seller, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    unfold Fill.adds
    rw [ite_eq_left (by simp [h, Ne.symm two])]
    omega

/-! ### Credit -/

/-- `creditedLegPnl_le`, `fundedLegPnl_le`: a gain never counts for more than it is. -/
theorem share_le_gain (m : Rec.Market) (gain owed : Nat) : share m gain owed ≤ gain := by
  unfold share
  split
  · rcases Nat.eq_zero_or_pos owed with h | h
    · simp [h]
    · exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left gain (Nat.min_le_right _ _))
        (Nat.le_of_eq (Nat.mul_comm _ _)))
  · exact Nat.zero_le _

/-- `fundedLegPnl_le_pool`, with one change: the old bound was the pool that losers paid; `funds` adds the insurance
that the market may still lend. -/
theorem share_le_funds (m : Rec.Market) (gain owed : Nat) (part : gain ≤ owed) : share m gain owed ≤ funds m := by
  unfold share
  split
  · rcases Nat.eq_zero_or_pos owed with h | h
    · simp [h]
    · refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul part (Nat.min_le_left _ _)) (Nat.le_refl _))
  · exact Nat.zero_le _

/-- `creditedLegPnl_stale`, the first half: a market that is not active credits nothing. The second half, that a market
with an old price credits nothing, is given up on purpose (`TradeText.credit`). -/
theorem share_stopped (m : Rec.Market) (gain owed : Nat) (stopped : m.status ≠ STATUS_ACTIVE) :
    share m gain owed = 0 := by
  unfold share
  exact ite_eq_right stopped

/-! ### Two owners who reduce -/

theorem closes_all {f : Fill} {c : Chain} (long : (f.qty : Int) ≤ -position c f.buyer f.market)
    (short : (f.qty : Int) ≤ position c f.seller f.market) :
    f.bothClose c = f.qty ∧ f.handedOver c = 0 ∧ f.bothOpen c = 0 ∧ ∀ p, f.adds c p = 0 := by
  have all : f.bothClose c = f.qty := by
    unfold Fill.bothClose
    omega
  have over : f.handedOver c = 0 := by
    unfold Fill.handedOver
    omega
  have opened : f.bothOpen c = 0 := by
    unfold Fill.bothOpen
    omega
  refine ⟨all, over, opened, fun p => ?_⟩
  unfold Fill.adds
  rw [over, opened]
  split
  all_goals rfl

theorem no_fee {f : Fill} {c : Chain} {p : Pubkey} (adds : f.adds c p = 0) : f.fee c p = 0 := by
  unfold Fill.fee
  rw [adds, Nat.zero_mul]
  simp [divUp]

theorem sum_zero {α : Type} (xs : List α) (f : α → Int) (all : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, all x List.mem_cons_self, ih fun y h => all y (List.mem_cons_of_mem _ h)]
    rfl

/-- `ReduceHyps.settled`: the positions in the traded market are settled and have no unpaid gain. -/
def SettledHere (c : Chain) (p k : Pubkey) : Prop :=
  ∀ l ∈ legsIn c p k, l.posPnl = 0 ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (marketAt c k) l.side)

theorem result_settled {m : Rec.Market} {owed : Nat} {l : Rec.Leg}
    (at_index : l.side ≠ SIDE_FLAT → l.entryK = index m l.side) : resultOf m owed l = 0 := by
  unfold resultOf
  split
  · rfl
  · rename_i h
    rw [at_index h]
    simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
    have : (0 : Int) ≤ ((most - max owed l.posPnl.toNat : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem nothing_unpaid {c : Chain} {p k : Pubkey} (here : SettledHere c p k) : unpaid c p k = 0 := by
  unfold unpaid
  exact sum_zero _ _ fun l mem => by
    rw [(here l mem).1]
    rfl

theorem no_result {f : Fill} {c : Chain} (here : ∀ q ∈ [f.buyer, f.seller], SettledHere c q f.market) (p : Pubkey)
    (mine : p ∈ [f.buyer, f.seller]) : f.result c p = 0 := by
  have booked : ∀ owed : Nat, ((legsIn c p f.market).map (resultOf (f.m c) owed)).sum = 0 := fun owed =>
    sum_zero _ _ fun l hl => result_settled (here p mine l hl).2
  unfold Fill.result
  dsimp only
  split
  · exact booked _
  · exact booked _

theorem no_loss {f : Fill} {c : Chain} (here : ∀ q ∈ [f.buyer, f.seller], SettledHere c q f.market) (p : Pubkey)
    (mine : p ∈ [f.buyer, f.seller]) : f.gain c p = 0 ∧ f.loss c p = 0 ∧ f.debt c p = 0 := by
  have loss : f.loss c p = 0 := by
    unfold Fill.loss
    rw [no_result here p mine, nothing_unpaid (here p mine)]
    rfl
  refine ⟨?_, loss, ?_⟩
  · unfold Fill.gain
    rw [no_result here p mine, nothing_unpaid (here p mine)]
    rfl
  · unfold Fill.debt
    rw [loss, Nat.zero_sub]

/-- Who has contracts in a market has a position there. -/
theorem holds {c : Chain} {p k : Pubkey} (some : position c p k ≠ 0) :
    ∃ l ∈ positions c p, l.market = k ∧ l.side ≠ SIDE_FLAT := by
  apply Classical.byContradiction
  intro none
  apply some
  unfold position
  refine sum_zero _ _ fun l mem => ?_
  obtain ⟨here, at_⟩ := List.mem_filter.mp mem
  have flat : l.side = SIDE_FLAT := Classical.byContradiction fun n => none ⟨l, here, of_decide_eq_true at_, n⟩
  rw [flat]
  rfl

theorem at_most_eight (c : Chain) (p : Pubkey) : (positions c p).length ≤ 8 := by
  unfold positions
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp

theorem distinct_le {α : Type} [BEq α] : ∀ (n : Nat) (xs : List α), xs.length ≤ n → xs.eraseDups.length ≤ xs.length
  | _, [], _ => by simp
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, x :: xs, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have fewer : (xs.filter fun b => !b == x).length ≤ xs.length := List.length_filter_le _ _
    rw [List.length_cons] at h
    have := distinct_le n (xs.filter fun b => !b == x) (by omega)
    omega

theorem eight_places {c : Chain} {p k : Pubkey} (some : position c p k ≠ 0) : EightPlaces c p [k] := by
  obtain ⟨l, mem, at_, -⟩ := holds some
  unfold EightPlaces
  have inside : k ∈ (positions c p).map (·.market) := List.mem_map.mpr ⟨l, mem, at_⟩
  rw [List.eraseDups_append]
  have none : [k].removeAll ((positions c p).map (·.market)) = [] := by
    simp only [List.removeAll, List.filter_cons, List.filter_nil, List.elem_eq_mem, inside]
    rfl
  rw [none, List.eraseDups_nil, List.append_nil]
  refine Nat.le_trans (distinct_le _ _ (Nat.le_refl _)) ?_
  rw [List.length_map]
  exact at_most_eight c p

/-- A market where somebody has a position has had its first price. -/
theorem has_price {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (mine : PortfolioOf c pid dex p)
    (some : position c p k ≠ 0) : 0 < (marketAt c k).markPrice := by
  obtain ⟨l, mem, rfl, side⟩ := holds some
  have real := ((sane.2.1 p mine).2.2.2 l mem).1
  apply Classical.byContradiction
  intro none
  have zero : (marketAt c l.market).markPrice = 0 := by
    apply UInt64.toNat_inj.mp
    have := mt UInt64.lt_iff_toNat_lt.mpr none
    simpa using this
  have counted := (sane.1 [p] (by simp) (by simpa using mine) l.market real).2.2.2
  have empty : (marketAt c l.market).activeLegs = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, first, -⟩ := sane.2.2.1 l.market real
    exact (first zero).2.2.2.2.1
  rw [empty] at counted
  unfold heldIn at counted
  have one : 1 ≤ (((positions c p).filter (·.market = l.market)).map
      fun l => if l.side = SIDE_FLAT then 0 else 1).sum := by
    have here : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨mem, by simp⟩
    obtain ⟨before, after, split⟩ := List.append_of_mem here
    rw [split]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ite_eq_right side]
    omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UInt64.toNat_zero] at counted
  omega

section Signed
open Percolator.Core.Audit.TradeOp11

/-- The premises of the old call for one market: both reduce by `f.qty` and are settled there. New: both are up to date
in every other market. The old call did not look at the other markets when the trade was at the mark. -/
structure Reduces (t : Call) (f : Fill) : Prop where
  accounts : t.Accounts
  one : t.fills = [f]
  qty : 0 < f.qty
  price : f.price ≤ MAX_PRICE.toNat
  status : (marketAt t.c f.market).status = STATUS_ACTIVE ∨ (marketAt t.c f.market).status = STATUS_WINDDOWN
  long : (f.qty : Int) ≤ -position t.c t.buyer.key f.market
  short : (f.qty : Int) ≤ position t.c t.seller.key f.market
  here : ∀ p ∈ [t.buyer.key, t.seller.key], SettledHere t.c p f.market
  others : ∀ p ∈ [t.buyer.key, t.seller.key], Fresh t.c p [f.market]

theorem sides {t : Call} {f : Fill} (one : t.fills = [f]) : f.buyer = t.buyer.key ∧ f.seller = t.seller.key := by
  have mem : f ∈ t.fills := one ▸ List.mem_cons_self
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl, rfl⟩

/-- What `Fill.Fits` asks holds for who only closes. -/
theorem reduce_fits {f : Fill} {c : Chain} (qty : 0 < f.qty) (price : f.price ≤ MAX_PRICE.toNat)
    (first : 0 < (f.m c).markPrice) (status : (f.m c).status = STATUS_ACTIVE ∨ (f.m c).status = STATUS_WINDDOWN)
    (long : (f.qty : Int) ≤ -position c f.buyer f.market) (short : (f.qty : Int) ≤ position c f.seller f.market) :
    f.Fits c := by
  obtain ⟨all, -, opened, -⟩ := closes_all long short
  have closes : ¬ f.bothClose c < f.qty := all ▸ Nat.lt_irrefl _
  have opens : ¬ 0 < f.bothOpen c := opened ▸ Nat.lt_irrefl _
  exact ⟨qty, price, first, status, fun _ => by omega, fun _ => short, fun h => absurd h opens,
    fun h => absurd h opens, fun h => absurd h closes, fun _ h => absurd h closes, fun h => absurd h opens⟩

/-- Such a call passes every check that is made before the trade. Who pays a price difference needs young prices. -/
theorem reduce_allowed {t : Call} {f : Fill} (r : Reduces t f) (sane : Sane t.c t.pid t.dex.key)
    (young : ∀ p ∈ [t.buyer.key, t.seller.key], 0 < f.cost t.c p → Priced t.c p) : t.Allowed := by
  obtain ⟨buyer, seller⟩ := sides r.one
  have long := buyer.symm ▸ r.long
  have short := seller.symm ▸ r.short
  obtain ⟨all, over, opened, adds⟩ := closes_all long short
  have here : ∀ q ∈ [f.buyer, f.seller], SettledHere t.c q f.market := by
    rw [buyer, seller]
    exact r.here
  have qty := r.qty
  obtain ⟨-, -, -, -, -, -, -, -, real, -⟩ := r.accounts
  refine ⟨r.accounts, by simp [r.one], fun g mem => ?_, fun p mine => ⟨⟨?_, ?_⟩, ?_, fun pays => ?_⟩⟩
  · obtain rfl := List.mem_singleton.mp (r.one ▸ mem)
    have held : position t.c t.buyer.key g.market ≠ 0 := by
      have := r.long
      omega
    exact reduce_fits qty r.price (has_price sane real held) r.status long short
  · rw [r.one]
    exact r.others p mine
  · rw [r.one]
    simp [(no_loss here p (by rwa [buyer, seller])).2.2]
  · rw [r.one]
    refine eight_places (k := f.market) ?_
    rcases List.mem_cons.mp mine with rfl | mine
    · have := r.long
      omega
    · obtain rfl := List.mem_singleton.mp mine
      have := r.short
      omega
  · refine young p mine ?_
    rw [r.one] at pays
    rcases pays with ⟨g, mem, add | out⟩ | cost
    · obtain rfl := List.mem_singleton.mp mem
      exact absurd (adds p) (by omega)
    · obtain rfl := List.mem_singleton.mp mem
      exact out.2
    · simpa using cost

/-- The old promise at the mark. -/
theorem reduce_at_mark (works : ReducingAtTheMarkWorks) {t : Call} {f : Fill} (r : Reduces t f) (vault : Pubkey)
    (sane : Sane t.c t.pid t.dex.key) (backed : VaultCovers t.c t.pid t.dex.key vault)
    (usual : ConstructiveChainAuto.LocalTxSetup t.c t.metas t.sg t.ix t.pid) (mark : f.price = 0) : t.ok := by
  obtain ⟨buyer, seller⟩ := sides r.one
  have long := buyer.symm ▸ r.long
  have short := seller.symm ▸ r.short
  have free (p : Pubkey) : f.cost t.c p = 0 := by
    unfold Fill.cost Fill.priceDiff
    rw [no_fee ((closes_all long short).2.2.2 p), ite_eq_left mark]
    split
    all_goals rfl
  refine works t vault (reduce_allowed r sane fun p _ pays => ?_) sane backed usual fun g mem => ?_
  · rw [free p] at pays
    exact absurd pays (Int.lt_irrefl 0)
  · obtain rfl := List.mem_singleton.mp (r.one ▸ mem)
    exact ⟨mark, long, short⟩

/-- The old promise at any price. `pays`: what the new page asks of the one who pays the price difference. -/
theorem reduce_works (works : TradingWorks) {t : Call} {f : Fill} (r : Reduces t f) (vault : Pubkey)
    (sane : Sane t.c t.pid t.dex.key) (backed : VaultCovers t.c t.pid t.dex.key vault)
    (usual : ConstructiveChainAuto.LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (fits : cash t.c t.buyer.key + cash t.c t.seller.key + ((f.m t.c).realizedPool.toNat + (f.m t.c).insurance.toNat +
      (f.m t.c).rewardAccrued.toNat + (f.priceDiff t.c).natAbs : Int) < 2 ^ 64)
    (count : (f.m t.c).activeLegs.toNat ≤ 2 ^ 62)
    (pays : ∀ p ∈ [t.buyer.key, t.seller.key], 0 < f.cost t.c p →
      Priced t.c p ∧ Affords t.c t.buyer.key t.seller.key p [f]) : t.ok := by
  obtain ⟨buyer, seller⟩ := sides r.one
  obtain ⟨-, -, -, adds⟩ := closes_all (buyer.symm ▸ r.long) (seller.symm ▸ r.short)
  have allowed := reduce_allowed r sane fun p mine cost => (pays p mine cost).1
  refine works t vault allowed sane backed usual ⟨allowed.2.2.1, ?_, ?_, fun p mine => ?_⟩
  · rw [r.one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, no_fee (adds _)]
    omega
  · rw [r.one]
    simpa using count
  · refine ⟨(allowed.2.2.2 p mine).1, ?_, (allowed.2.2.2 p mine).2.1⟩
    rw [r.one]
    by_cases cost : 0 < f.cost t.c p
    · exact (pays p mine cost).2
    · intro needs
      refine absurd needs ?_
      rintro (⟨g, mem, add | out⟩ | sum)
      · obtain rfl := List.mem_singleton.mp mem
        exact absurd (adds p) (by omega)
      · obtain rfl := List.mem_singleton.mp mem
        exact cost out.2
      · exact cost (by simpa using sum)

theorem locks_sum (data : ByteArray) (f : Rec.Leg → UInt64) : ∀ js : List Nat,
    (js.map fun j => if (positionIn data j).active = 0 then 0 else (f (positionIn data j)).toNat).sum =
      (((js.map (positionIn data)).filter (·.active ≠ 0)).map fun l => (f l).toNat).sum
  | [] => rfl
  | j :: js => by
    rw [List.map_cons, List.sum_cons, locks_sum data f js, List.map_cons]
    by_cases free : (positionIn data j).active = 0
    · rw [ite_eq_left free, List.filter_cons_of_neg (by simp [free]), Nat.zero_add]
    · rw [ite_eq_right free, List.filter_cons_of_pos (by simp [free]), List.map_cons, List.sum_cons]

/-- `PayerOk`: the payer closes in full and has no other position. Then money for the price difference is enough, and
no initial margin is asked, also outside the band. New: an active market needs a young price. -/
theorem payer_closes {t : Call} {f : Fill} (r : Reduces t f) (sane : Sane t.c t.pid t.dex.key) (p : Pubkey)
    (mine : p ∈ [t.buyer.key, t.seller.key]) (real : PortfolioOf t.c t.pid t.dex.key p)
    (full : (position t.c p f.market).natAbs = f.qty) (only : ∀ l ∈ positions t.c p, l.market = f.market)
    (young : (f.m t.c).status = STATUS_ACTIVE → Young t.c (f.m t.c))
    (money : f.cost t.c p ≤
      (portfolioAt t.c p).capital.toNat + ((legsIn t.c p f.market).map (·.lockedMm.toNat)).sum) :
    Priced t.c p ∧ Affords t.c t.buyer.key t.seller.key p [f] := by
  obtain ⟨buyer, seller⟩ := sides r.one
  have long := buyer.symm ▸ r.long
  have short := seller.symm ▸ r.short
  have mine' : p ∈ [f.buyer, f.seller] := by rwa [buyer, seller]
  have here : ∀ q ∈ [f.buyer, f.seller], SettledHere t.c q f.market := by
    rw [buyer, seller]
    exact r.here
  have qty := r.qty
  have two : f.buyer ≠ f.seller := by
    rw [buyer, seller]
    exact r.accounts.1
  have priced : Priced t.c p := fun l mem _ => by
    rw [only l mem]
    exact young
  have others : (positions t.c p).filter (fun l => l.market ∉ [f].map (·.market)) = [] :=
    List.filter_eq_nil_iff.mpr fun l mem => by simp [only l mem]
  have all : (positions t.c p).filter (fun l => l.market ∈ [f].map (·.market)) = legsIn t.c p f.market := by
    unfold legsIn
    exact List.filter_congr fun l _ => by simp
  have every : legsIn t.c p f.market = positions t.c p := List.filter_eq_self.mpr fun l mem => by simp [only l mem]
  have locks : ((legsIn t.c p f.market).map (·.lockedMm.toNat)).sum = (portfolioAt t.c p).totalLockedMm.toNat := by
    rw [every]
    exact ((sane.2.1 p real).1.1.trans (locks_sum _ Rec.Leg.lockedMm _)).symm
  have gone : f.sizeAfter t.c p = 0 := by
    unfold Fill.sizeAfter
    rcases List.mem_cons.mp mine' with rfl | other
    · rw [ite_eq_left rfl]
      omega
    · obtain rfl := List.mem_singleton.mp other
      rw [ite_eq_right (Ne.symm two)]
      omega
  have none (bps : UInt64) : marginOf (f.m t.c) (f.sizeAfter t.c p) bps = 0 := by
    rw [gone]
    rfl
  have loss := (no_loss here p mine').2.1
  refine ⟨priced, fun _ => ⟨priced, ?_, fun _ => ?_, ?_⟩⟩
  · rw [others]
    exact fun _ h => absurd h List.not_mem_nil
  · rw [others]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, none, loss]
    unfold cash
    omega
  · rw [all]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, none, loss]
    omega

end Signed
/-! ### The state after two owners reduced -/

/-- On the page by now, in its sentences 5, 7 and 11b, except for the record marker: the two portfolios and the traded
markets stay accounts of this DEX and keep their SOL; the locks in the traded markets are full, or no free money is
left; and a market that no liquidation has cut is not cut by a trade. -/
structure Stays (d : Deal) : Prop where
  portfolios : ∀ p ∈ [d.a, d.b], PortfolioOf d.after d.pid d.dex p ∧
    (d.after.acctOrEmpty p).lamports = (d.before.acctOrEmpty p).lamports
  markets : ∀ f ∈ d.fills, MarketOf d.after d.pid d.dex f.market ∧
    (d.after.acctOrEmpty f.market).lamports = (d.before.acctOrEmpty f.market).lamports
  locks : ∀ p ∈ [d.a, d.b], ∀ l ∈ positions d.after p, l.market ∈ d.fills.map (·.market) →
    l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt d.after p).capital = 0 ∨ l.lockedMm = l.cachedMm)
  uncut : ∀ f ∈ d.fills, f.Uncut d.before → f.Uncut d.after

/-- The program does all of it: it follows from what its proof shows of every accepted trade (`Proofs/TradeStays`). -/
theorem stays {d : Deal} {matcher : List Pubkey} (done : Proofs.TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) : Stays d :=
  have same := Proofs.TradeDone.kinds_after done
  { portfolios := fun p mine => by
      have was : PortfolioOf d.before d.pid d.dex p := by
        rcases List.mem_cons.mp mine with rfl | mine
        · exact done.records.1
        · obtain rfl := List.mem_singleton.mp mine
          exact done.records.2
      exact ⟨(same p).2.1.mpr was, (same p).2.2.1 (.inr was)⟩
    markets := fun f mem =>
      have was := (done.markets f mem).1
      ⟨(same f.market).1.mpr was, (same f.market).2.2.1 (.inl was)⟩
    locks := Proofs.TradeDone.locks_filled done
    uncut := Proofs.TradeDone.stays_uncut done sane }

/-- Who has no contracts and no unpaid gain in an uncut market has a free place there. -/
theorem place_free {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (real : PortfolioOf c pid dex p)
    (uncut : (marketAt c k).oiLong = (marketAt c k).rawBasisLong ∧
      (marketAt c k).oiShort = (marketAt c k).rawBasisShort)
    (none : position c p k = 0) (paid : unpaid c p k = 0) : legsIn c p k = [] := by
  rcases Proofs.TradeDone.one_record (k := k) sane real with empty | ⟨l, one, mem, at_⟩
  · exact empty
  · exfalso
    obtain ⟨-, -, some, side, flat, -⟩ := (sane.2.1 p real).2.2.2 l mem
    unfold unpaid at paid
    unfold position at none
    rw [one] at paid none
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at paid none
    have all : contracts l (marketAt c k) = l.rawBasis.toNat := by
      unfold contracts sideUnits sideContracts
      rw [uncut.1, uncut.2]
      exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    have zero : l.rawBasis = 0 → False := fun h => by
      rcases some with s | gain
      · exact s (flat.mpr h)
      · have := UInt64.lt_iff_toNat_lt.mp gain
        rw [UInt64.toNat_zero] at this
        omega
    have more : l.rawBasis.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
    rw [all] at none
    have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    rcases side with h | h | h
    · exact zero (flat.mp h)
    · rw [ite_eq_left h] at none
      omega
    · rw [h, ite_eq_right ne, ite_eq_left rfl] at none
      omega

/-! ### Money of one account -/

theorem portfolio_owes {c : Chain} {pid dex p : Pubkey} (real : PortfolioOf c pid dex p) :
    (owedBy c pid dex p : Int) = cash c p := by
  have other : ¬ MarketOf c pid dex p := fun h =>
    absurd (real.2.1.symm.trans h.2.1) (by decide)
  unfold owedBy cash
  dsimp only
  rw [ite_eq_right other, ite_eq_left real]
  omega

theorem market_owes {c : Chain} {pid dex k : Pubkey} (real : MarketOf c pid dex k) : owedBy c pid dex k =
    (marketAt c k).realizedPool.toNat + (marketAt c k).insurance.toNat + (marketAt c k).rewardAccrued.toNat +
      (marketAt c k).buffer.toNat := by
  unfold owedBy
  dsimp only
  rw [ite_eq_left real]

/-! ### Unpaid gains in the other markets -/

theorem sum_split (ls : List Rec.Leg) (k : Pubkey) (f : Rec.Leg → Nat) : (ls.map f).sum =
    ((ls.filter (·.market = k)).map f).sum + ((ls.filter (·.market ≠ k)).map f).sum := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    by_cases h : l.market = k
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h])]
      simp only [List.map_cons, List.sum_cons, ih]
      omega
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]
      simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem others_same {c c' : Chain} {p k : Pubkey} (once : ((positions c p).map (·.marketId)).Nodup)
    (once' : ((positions c' p).map (·.marketId)).Nodup)
    (same : ∀ l, l.market ≠ k → (l ∈ positions c p ↔ l ∈ positions c' p)) (f : Rec.Leg → Nat) :
    (((positions c p).filter (·.market ≠ k)).map f).sum = (((positions c' p).filter (·.market ≠ k)).map f).sum := by
  have nodup {ls : List Rec.Leg} (h : (ls.map (·.marketId)).Nodup) : ls.Nodup :=
    (List.pairwise_map.mp h).imp fun ne e => ne (congrArg _ e)
  refine ((List.perm_ext_iff_of_nodup ((nodup once).filter _) ((nodup once').filter _)).mpr fun l => ?_).map f
    |>.sum_nat
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨(same l h.2).mp h.1, h.2⟩, fun h => ⟨(same l h.2).mpr h.1, h.2⟩⟩

theorem equity_split (c : Chain) (p k : Pubkey) : equity c p =
    cash c p + unpaid c p k + ((((positions c p).filter (·.market ≠ k)).map (·.posPnl.toNat)).sum : Nat) := by
  have cast : ∀ ls : List Rec.Leg, (ls.map fun l => (l.posPnl.toNat : Int)).sum =
      ((ls.map (·.posPnl.toNat)).sum : Nat) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega
  unfold equity unpaid legsIn
  rw [cast, sum_split (positions c p) k]
  omega

/-! ### The state afterwards -/

/-- One fill, in which the buyer and the seller only close, both without an unpaid gain or loss in that market. -/
structure BothReduce (d : Deal) (f : Fill) : Prop where
  one : d.fills = [f]
  who : f.buyer = d.a ∧ f.seller = d.b ∧ d.a ≠ d.b
  records : PortfolioOf d.before d.pid d.dex d.a ∧ PortfolioOf d.before d.pid d.dex d.b ∧
    MarketOf d.before d.pid d.dex f.market ∧ DexOf d.before d.pid d.dex
  closes : f.bothClose d.before = f.qty ∧ f.bothOpen d.before = 0 ∧ ∀ p, f.adds d.before p = 0
  nothing : ∀ p ∈ [d.a, d.b], f.result d.before p = 0 ∧ f.gain d.before p = 0 ∧ unpaid d.before p f.market = 0
  uncut : f.Uncut d.before
  sane : Sane d.before d.pid d.dex

/-- `Reduced`. Each position is smaller by exactly the quantity; the price difference goes from one's cash to the
other's and nothing else is paid; the market keeps every other number: pool, insurance, what is lent, fees, buffer,
the premium average, what it owes, its price and its rules. Its units and its count of positions change by what the
two traders' change. The
lock in the market is full, or no free money is left, so the margin that became free is free money; and a position that
is closed in full leaves its place free. -/
theorem reduced {d : Deal} {f : Fill} (r : BothReduce d f) (moves : PositionsMove d) (cost : ExactCost d)
    (gains : BothGainsOrNone d) (interest : OpenInterest d) (premium : PremiumMoves d) (money : MoneyIsThere d)
    (nothing : NothingElseChanges d []) (stay : Stays d) :
    let m := marketAt d.before f.market
    let m' := marketAt d.after f.market
    position d.after d.a f.market = position d.before d.a f.market + f.qty ∧
    position d.after d.b f.market = position d.before d.b f.market - f.qty ∧
    cash d.after d.a = cash d.before d.a - f.priceDiff d.before ∧
    cash d.after d.b = cash d.before d.b + f.priceDiff d.before ∧
    unpaid d.after d.a f.market = 0 ∧ unpaid d.after d.b f.market = 0 ∧
    m'.oiLong.toNat + f.qty = m.oiLong.toNat ∧ m'.oiShort.toNat + f.qty = m.oiShort.toNat ∧
    m'.rawBasisLong.toNat + onSide d.before SIDE_LONG f.market d.a + onSide d.before SIDE_LONG f.market d.b =
      m.rawBasisLong.toNat + onSide d.after SIDE_LONG f.market d.a + onSide d.after SIDE_LONG f.market d.b ∧
    m'.rawBasisShort.toNat + onSide d.before SIDE_SHORT f.market d.a + onSide d.before SIDE_SHORT f.market d.b =
      m.rawBasisShort.toNat + onSide d.after SIDE_SHORT f.market d.a + onSide d.after SIDE_SHORT f.market d.b ∧
    m'.activeLegs.toNat + openIn d.before d.a f.market + openIn d.before d.b f.market =
      m.activeLegs.toNat + openIn d.after d.a f.market + openIn d.after d.b f.market ∧
    m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                  rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs } ∧
    (∀ p ∈ [d.a, d.b], ∀ l ∈ legsIn d.after p f.market,
      l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt d.after p).capital = 0 ∨ l.lockedMm = l.cachedMm)) ∧
    (∀ p ∈ [d.a, d.b], position d.after p f.market = 0 → legsIn d.after p f.market = []) ∧
    ∀ k, k ∉ [d.a, d.b, f.market] → d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  have mem : f ∈ d.fills := r.one ▸ List.mem_cons_self
  obtain ⟨buyer, seller, two⟩ := r.who
  obtain ⟨portA, portB, isMarket, isDex⟩ := r.records
  obtain ⟨all, opened, adds⟩ := r.closes
  have fee (p : Pubkey) : f.fee d.before p = 0 := by
    unfold Fill.fee
    rw [adds, Nat.zero_mul]
    simp [divUp]
  obtain ⟨resultA, gainA, unpaidA⟩ := r.nothing d.a List.mem_cons_self
  obtain ⟨resultB, gainB, unpaidB⟩ := r.nothing d.b (List.mem_cons_of_mem _ List.mem_cons_self)
  -- positions
  obtain ⟨slackB, slackS, moveB, moveS, -, -, exact_⟩ := moves f mem
  obtain ⟨rfl, rfl⟩ := exact_ r.uncut
  rw [buyer] at moveB
  rw [seller] at moveS
  -- gains
  obtain ⟨paid, owes⟩ := gains f mem
  rw [buyer, seller, gainA, gainB] at paid
  have afterAB : unpaid d.after d.a f.market = 0 ∧ unpaid d.after d.b f.market = 0 := paid.elim id id
  obtain ⟨afterA, afterB⟩ := afterAB
  rw [buyer, seller, unpaidA, unpaidB, afterA, afterB] at owes
  -- the other markets
  obtain ⟨untouched, sane', only, market⟩ := nothing
  obtain ⟨open_, unitsL, unitsS, sameRecord, insured, -⟩ := market f mem
  have elsewhere (p : Pubkey) (mine : p ∈ [d.a, d.b]) (was : PortfolioOf d.before d.pid d.dex p) :
      (((positions d.before p).filter (·.market ≠ f.market)).map (·.posPnl.toNat)).sum =
        (((positions d.after p).filter (·.market ≠ f.market)).map (·.posPnl.toNat)).sum :=
    others_same (r.sane.2.1 p was).2.2.1 (sane'.2.1 p (stay.portfolios p mine).1).2.2.1
      (fun l out => (only p mine).2 l (by simpa [r.one] using out)) _
  have elseA := elsewhere d.a List.mem_cons_self portA
  have elseB := elsewhere d.b (List.mem_cons_of_mem _ List.mem_cons_self) portB
  -- cash
  have costA := cost.1 d.a List.mem_cons_self
  have costB := cost.1 d.b (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [r.one] at costA costB
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, resultA, resultB] at costA costB
  have paysA : f.cost d.before d.a = f.priceDiff d.before := by
    unfold Fill.cost
    rw [ite_eq_left buyer.symm, fee]
    omega
  have paysB : f.cost d.before d.b = -f.priceDiff d.before := by
    unfold Fill.cost
    rw [ite_eq_right (buyer ▸ two.symm), fee]
    omega
  rw [equity_split _ _ f.market, equity_split _ _ f.market] at costA costB
  have cashA : cash d.after d.a = cash d.before d.a - f.priceDiff d.before := by omega
  have cashB : cash d.after d.b = cash d.before d.b + f.priceDiff d.before := by omega
  -- the market's money
  have reward := cost.2 f mem
  rw [fee, fee] at reward
  have dexOut : d.dex ∉ d.a :: d.b :: [] ++ d.fills.map (·.market) := by
    rw [r.one]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (isDex.2.1.symm.trans (e ▸ portA.2.1)) (by decide)
    · exact absurd (isDex.2.1.symm.trans (e ▸ portB.2.1)) (by decide)
    · exact absurd (isDex.2.1.symm.trans (e ▸ isMarket.2.1)) (by decide)
  have still : tokens d.after d.dex = tokens d.before d.dex := by
    unfold tokens
    rw [untouched _ dexOut]
  have booked := ((money d.dex d.dex).2 still).1
  rw [still, r.one] at booked
  unfold owedByAll at booked
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at booked
  have isMarket' := (stay.markets f mem).1
  have oweA := portfolio_owes portA
  have oweB := portfolio_owes portB
  have oweA' := portfolio_owes (stay.portfolios d.a List.mem_cons_self).1
  have oweB' := portfolio_owes (stay.portfolios d.b (List.mem_cons_of_mem _ List.mem_cons_self)).1
  rw [market_owes isMarket, market_owes isMarket'] at booked
  have buffer : (f.m d.after).buffer = (f.m d.before).buffer := by rw [sameRecord]
  have premiumSame : (f.m d.after).premiumEwma = (f.m d.before).premiumEwma := by
    have none : f.handedOver d.before + f.bothOpen d.before = 0 := by
      have := opened
      unfold Fill.handedOver
      omega
    have now := premium f mem
    dsimp only at now
    rw [none, Nat.zero_mul, Nat.zero_div, Nat.zero_min, Int.ofNat_zero, Int.mul_zero, Int.zero_tdiv, Int.add_zero,
      ite_self] at now
    exact UInt64.toNat_inj.mp (Int.ofNat.inj now)
  have lending : Lending (f.m d.before) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l⟩ := r.sane.2.2.1 _ isMarket
    exact l.2
  have lending' : Lending (f.m d.after) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l⟩ := sane'.2.2.1 _ isMarket'
    exact l.2
  have zero {x : UInt64} (h : x = 0) : x.toNat = 0 := h ▸ rfl
  have either := lending.1.imp zero zero
  have either' := lending'.1.imp zero zero
  unfold Fill.m at *
  rw [buffer] at booked
  have total : (marketAt d.after f.market).realizedPool.toNat + (marketAt d.after f.market).insurance.toNat =
      (marketAt d.before f.market).realizedPool.toNat + (marketAt d.before f.market).insurance.toNat := by omega
  have pool : (marketAt d.after f.market).realizedPool = (marketAt d.before f.market).realizedPool :=
    UInt64.toNat_inj.mp (by omega)
  have insurance : (marketAt d.after f.market).insurance = (marketAt d.before f.market).insurance :=
    UInt64.toNat_inj.mp (by omega)
  have lent : (marketAt d.after f.market).insFronted = (marketAt d.before f.market).insFronted :=
    UInt64.toNat_inj.mp (by omega)
  have rewardSame : (marketAt d.after f.market).rewardAccrued = (marketAt d.before f.market).rewardAccrued :=
    UInt64.toNat_inj.mp (by omega)
  have owed : (marketAt d.after f.market).totalPosPnl = (marketAt d.before f.market).totalPosPnl :=
    UInt64.toNat_inj.mp (by omega)
  obtain ⟨interestL, interestS, -⟩ := interest f mem
  unfold Fill.m at interestL interestS
  rw [all, opened, Nat.add_zero] at interestL interestS
  refine ⟨by omega, by omega, cashA, cashB, afterA, afterB, interestL, interestS, unitsL, unitsS, open_, ?_,
    fun p mine l here => ?_, fun p mine none => ?_, fun k out => ?_⟩
  · rw [premiumSame, pool, insurance, lent, rewardSame, owed] at sameRecord
    exact sameRecord
  · obtain ⟨held, at_⟩ := List.mem_filter.mp here
    exact stay.locks p mine l held (by
      rw [r.one, of_decide_eq_true at_]
      exact List.mem_cons_self)
  · refine place_free sane' (stay.portfolios p mine).1 (stay.uncut f mem r.uncut) none ?_
    rcases List.mem_cons.mp mine with rfl | mine
    · exact afterA
    · obtain rfl := List.mem_singleton.mp mine
      exact afterB
  · refine untouched k ?_
    rw [r.one]
    simpa using out

section Signed
open Percolator.Core.Audit.TradeOp11

/-- The whole old promise about the state, for a call that reduces in market `f.market`. -/
def ReducedState (t : Call) (f : Fill) : Prop :=
  let m := marketAt t.c f.market
  let m' := marketAt t.after f.market
  position t.after t.buyer.key f.market = position t.c t.buyer.key f.market + f.qty ∧
  position t.after t.seller.key f.market = position t.c t.seller.key f.market - f.qty ∧
  cash t.after t.buyer.key = cash t.c t.buyer.key - f.priceDiff t.c ∧
  cash t.after t.seller.key = cash t.c t.seller.key + f.priceDiff t.c ∧
  unpaid t.after t.buyer.key f.market = 0 ∧ unpaid t.after t.seller.key f.market = 0 ∧
  m'.oiLong.toNat + f.qty = m.oiLong.toNat ∧ m'.oiShort.toNat + f.qty = m.oiShort.toNat ∧
  m'.rawBasisLong.toNat + onSide t.c SIDE_LONG f.market t.buyer.key + onSide t.c SIDE_LONG f.market t.seller.key =
    m.rawBasisLong.toNat + onSide t.after SIDE_LONG f.market t.buyer.key +
      onSide t.after SIDE_LONG f.market t.seller.key ∧
  m'.rawBasisShort.toNat + onSide t.c SIDE_SHORT f.market t.buyer.key + onSide t.c SIDE_SHORT f.market t.seller.key =
    m.rawBasisShort.toNat + onSide t.after SIDE_SHORT f.market t.buyer.key +
      onSide t.after SIDE_SHORT f.market t.seller.key ∧
  m'.activeLegs.toNat + openIn t.c t.buyer.key f.market + openIn t.c t.seller.key f.market =
    m.activeLegs.toNat + openIn t.after t.buyer.key f.market + openIn t.after t.seller.key f.market ∧
  m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs } ∧
  (∀ p ∈ [t.buyer.key, t.seller.key], ∀ l ∈ legsIn t.after p f.market,
    l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt t.after p).capital = 0 ∨ l.lockedMm = l.cachedMm)) ∧
  (∀ p ∈ [t.buyer.key, t.seller.key], position t.after p f.market = 0 → legsIn t.after p f.market = []) ∧
  ∀ k, k ∉ [t.buyer.key, t.seller.key, f.market] → t.after.acctOrEmpty k = t.c.acctOrEmpty k

/-- `Reduced` follows from what the page says every successful call did, and `Stays`. -/
theorem call_reduced (does : WhatItDoes) {t : Call} {f : Fill} (h : t.Happened) (r : Reduces t f)
    (uncut : f.Uncut t.c) (stay : Stays t.deal) : ReducedState t f := by
  obtain ⟨buyer, seller⟩ := sides r.one
  obtain ⟨⟨-, moves, cost, -, -, gains, interest, premium, money, -, -, nothing, -⟩, -⟩ := does t h
  obtain ⟨all, -, opened, adds⟩ := closes_all (buyer.symm ▸ r.long) (seller.symm ▸ r.short)
  have here : ∀ q ∈ [f.buyer, f.seller], SettledHere t.c q f.market := by
    rw [buyer, seller]
    exact r.here
  obtain ⟨two, -, -, -, -, -, -, dex, real, real', -, -, -, -, listed⟩ := r.accounts
  have held : f.market ∈ t.keys := by
    have qty := r.qty
    have some : position t.c t.buyer.key f.market ≠ 0 := by
      have := r.long
      omega
    obtain ⟨l, mem, at_, -⟩ := holds some
    exact at_ ▸ listed.2.2.2 _ List.mem_cons_self l mem
  exact reduced (d := t.deal) (f := f) ⟨r.one, ⟨buyer, seller, two⟩, ⟨real, real', (listed.2.1 _ held).1, dex⟩,
    ⟨all, opened, adds⟩, fun p mine => by
      have mine' : p ∈ [f.buyer, f.seller] := by rwa [buyer, seller]
      exact ⟨no_result here p mine', (no_loss here p mine').1, nothing_unpaid (r.here p mine)⟩, uncut, h.2.1⟩
    moves cost gains interest premium money nothing stay

end Signed

section Joined
open Percolator.Core.Audit.TradeOp11

/-- After a reduce that succeeds, the state is the promised one. `Stays` comes from the program's proof. -/
theorem then_reduced (does : WhatItDoes) {t : Call} {f : Fill} (r : Reduces t f) (sane : Sane t.c t.pid t.dex.key)
    (notToken : NotATokenProgram t.pid) (uncut : f.Uncut t.c) (ok : t.ok) : ReducedState t f :=
  call_reduced does ⟨ok, sane, notToken⟩ r uncut (stays (Proofs.TradeSignedDone.done t ok sane).1 sane)

/-- **The old promise in one sentence, at the mark**: the reduce succeeds, and this is the state after it. -/
theorem at_mark_reduced (works : ReducingAtTheMarkWorks) (does : WhatItDoes) {t : Call} {f : Fill} (r : Reduces t f)
    (vault : Pubkey) (sane : Sane t.c t.pid t.dex.key) (backed : VaultCovers t.c t.pid t.dex.key vault)
    (notToken : NotATokenProgram t.pid) (usual : ConstructiveChainAuto.LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (uncut : f.Uncut t.c) (mark : f.price = 0) : t.ok ∧ ReducedState t f :=
  have ok := reduce_at_mark works r vault sane backed usual mark
  ⟨ok, then_reduced does r sane notToken uncut ok⟩

/-- **The old promise in one sentence, at any price**: who pays can afford it, by `payer_closes` if they close in
full. -/
theorem works_reduced (works : TradingWorks) (does : WhatItDoes) {t : Call} {f : Fill} (r : Reduces t f)
    (vault : Pubkey) (sane : Sane t.c t.pid t.dex.key) (backed : VaultCovers t.c t.pid t.dex.key vault)
    (notToken : NotATokenProgram t.pid) (usual : ConstructiveChainAuto.LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (uncut : f.Uncut t.c)
    (fits : cash t.c t.buyer.key + cash t.c t.seller.key + ((f.m t.c).realizedPool.toNat + (f.m t.c).insurance.toNat +
      (f.m t.c).rewardAccrued.toNat + (f.priceDiff t.c).natAbs : Int) < 2 ^ 64)
    (count : (f.m t.c).activeLegs.toNat ≤ 2 ^ 62)
    (pays : ∀ p ∈ [t.buyer.key, t.seller.key], 0 < f.cost t.c p →
      Priced t.c p ∧ Affords t.c t.buyer.key t.seller.key p [f]) : t.ok ∧ ReducedState t f :=
  have ok := reduce_works works r vault sane backed usual fits count pays
  ⟨ok, then_reduced does r sane notToken uncut ok⟩

end Joined

/-! ### The premises hold of real calls (`partial_witness`) -/

section Witness
open Percolator.Core.Audit.TradeOp11 Percolator.Core.Audit.TradeOp11.Example
open Percolator.Core.Proofs.TradeExamples hiding dex market buyer seller

/-- On the chain of the Op 11 example the buyer, who is short 1 in market A, buys 1 from the seller, who is long 1. -/
def onlyA (price : UInt64) : ByteArray := ⟨⟨[IxOp.trade] ++ order 0 1000000 price ++ order 0 0 0 ++ order 0 0 0⟩⟩

/-- At the mark. -/
def atMark : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := onlyA 0
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- At 99, one dollar below the mark: the seller pays, and has no other position. -/
def offMark : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := onlyA 99000000
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def closed (price : Nat) : Fill := ⟨key 11, key 20, key 21, 1000000, price, false, false⟩

theorem here : ∀ p ∈ [key 20, key 21], SettledHere chain p (key 11) := by
  unfold SettledHere
  decide +kernel

theorem elsewhere : ∀ p ∈ [key 20, key 21], Fresh chain p [key 11] := by
  unfold Fresh
  decide +kernel

deriving instance DecidableEq for Fill

theorem keys_are (t : Call) : t.keys = (t.metas.drop 5).map (·.key) := List.map_map

/-- A call with the accounts of another call, and data that is long enough, meets `Accounts` as that one does. -/
theorem same_accounts {u : Call} (is : u.Accounts) (t : Call) (chain_ : t.c = u.c) (program : t.pid = u.pid)
    (signs : t.sg = u.sg) (passed : t.metas = u.metas) (size : 1 + 18 * t.markets.length ≤ t.ix.size) :
    t.Accounts := by
  obtain ⟨a, b, c, d, e, f, -, real, first, second, s1, o1, s2, o2, listed⟩ := is
  rw [keys_are] at c listed
  change (portfolioAt u.c u.buyer.key).owner = _ at o1
  change (portfolioAt u.c u.seller.key).owner = _ at o2
  have writes : ∀ m ∈ u.metas.drop 5, metaIsWritable u.metas m.key = true := fun m mem =>
    f _ (List.mem_map_of_mem mem)
  cases t
  cases u
  dsimp only at chain_ program signs passed
  subst chain_ program signs passed
  refine ⟨a, b, (keys_are _).symm ▸ c, d, e, fun m mem => ?_, size, real, first, second, s1, ?_, s2, ?_,
    (keys_are _).symm ▸ listed⟩
  rotate_left
  · change (portfolioAt _ _).owner = _
    exact o1
  · change (portfolioAt _ _).owner = _
    exact o2
  obtain ⟨x, held, rfl⟩ := List.mem_map.mp mem
  exact writes x held

theorem at_mark : Reduces atMark (closed 0) :=
  ⟨same_accounts (Proofs.TradeSignedDone.onlyIf trade happened).1 atMark rfl rfl rfl rfl (by decide +kernel),
    by decide +kernel, by decide, by decide, .inl (by decide +kernel), by decide +kernel, by decide +kernel, here,
    elsewhere⟩

theorem off_mark : Reduces offMark (closed 99000000) :=
  ⟨same_accounts (Proofs.TradeSignedDone.onlyIf trade happened).1 offMark rfl rfl rfl rfl (by decide +kernel),
    by decide +kernel, by decide, by decide, .inl (by decide +kernel), by decide +kernel, by decide +kernel, here,
    elsewhere⟩

/-- Every premise of `at_mark_reduced` holds of `atMark`. -/
theorem mark_witness (works : ReducingAtTheMarkWorks) (does : WhatItDoes) :
    atMark.ok ∧ ReducedState atMark (closed 0) :=
  at_mark_reduced works does at_mark (key 14) sane covered happened.2.2
    ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩ (by
      unfold Fill.Uncut
      decide +kernel) rfl

/-- Every premise of `payer_closes` holds of the seller in `offMark`, who pays a dollar. -/
theorem payer_witness : 0 < (closed 99000000).cost chain (key 21) ∧ Priced chain (key 21) ∧
    Affords chain (key 20) (key 21) (key 21) [closed 99000000] :=
  ⟨by decide +kernel, payer_closes off_mark sane (key 21) (List.mem_cons_of_mem _ List.mem_cons_self)
    (Proofs.TradeSignedDone.onlyIf trade happened).1.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    (fun _ => by
      unfold Young
      decide +kernel) (by decide +kernel)⟩

end Witness

end OldFromNewTrade

#print axioms OldFromNewTrade.matcher_auth
#print axioms OldFromNewTrade.only_valid_quotes
#print axioms OldFromNewTrade.opened
#print axioms OldFromNewTrade.took_over
#print axioms OldFromNewTrade.handed_to_one
#print axioms OldFromNewTrade.share_le_gain
#print axioms OldFromNewTrade.share_le_funds
#print axioms OldFromNewTrade.share_stopped
#print axioms OldFromNewTrade.reduce_at_mark
#print axioms OldFromNewTrade.reduce_works
#print axioms OldFromNewTrade.payer_closes
#print axioms OldFromNewTrade.stays
#print axioms OldFromNewTrade.call_reduced
#print axioms OldFromNewTrade.at_mark_reduced
#print axioms OldFromNewTrade.works_reduced
#print axioms OldFromNewTrade.mark_witness
#print axioms OldFromNewTrade.payer_witness
