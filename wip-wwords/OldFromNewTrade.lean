import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.TradeText

/-! Old sentences about Ops 11 and 23 (`AbstractTradeAndLiqSpecs`, `PromiseCoreTradeFwd`, `PromiseCoreBackwardSafety`,
`PromiseCoreLiqAndAdl`), from the sentences of ``wip-wmain/trade_promises_v10.lean` (core-386-wmain b32e610b)` alone. To build: copy `TradeText.lean`
(v10 plus a stand-in for `AfterCall`) to `Percolator/Core/Audit/TradeText.lean`. Text built on `core-landing`
06bff382. -/
set_option autoImplicit false

namespace OldFromNewTrade
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.PortfolioText (resultOf)

/-! ### Who may ask (`handleTrade_spec`, `tradeWithMatcher_auth_spec`) -/

theorem trade_both_signed (signed : BothSigned) (t : Pair) (ok : t.ok) :
    t.buyerOwner.signed ∧ t.sellerOwner.signed ∧ t.buyer.before.owner = t.buyerOwner.key ∧
    t.seller.before.owner = t.sellerOwner.key ∧ t.Distinct := by
  obtain ⟨-, distinct, -, -, -, -, -, -, -, bo, bs, so, ss, -⟩ := signed t ok
  exact ⟨bs, ss, bo, so, distinct⟩

theorem offer_auth (chose : TakerSignedMakerChose) (t : Offer) (ok : t.ok) :
    t.takerOwner.signed ∧ t.taker.before.owner = t.takerOwner.key ∧ t.maker.before.matcherCtx = t.ctx.key ∧
    t.ctx.old.owner = t.matcher.key ∧ t.matcher.old.executable ∧ t.matcher.key ≠ t.pid ∧ 1 ≤ t.traded.length ∧ t.traded.length ≤ 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, to, ts, mc, -, own, ex, np, -, one, eight, -⟩ := chose t ok
  exact ⟨ts, to, mc, own, ex, np, one, eight⟩

/-- `matcherHeader_valid`, `matcherLeg_valid`: only a valid quote is used. -/
theorem offer_quotes_valid (good : OnlyGoodAnswers) (t : Offer) (ok : t.ok) :
    ∀ o ∈ t.traded.zipIdx,
      matcherQuoteValid o.1.qty o.1.limit (if o.1.buys then 1 else 0) (matcherLegQuoteAt t.ctx.new.data o.2) :=
  (good t ok).2.2.2.2

/-! ### Initial margin on opening, turning around and taking over (`…_bothIm`, `…openImChecks`) -/

theorem opens_adds (f : Fill) (c : Chain) (opens : 0 < f.bothOpen c) (p : Pubkey) : 0 < f.adds c p := by
  unfold Fill.adds; omega

theorem handOff_adds (f : Fill) (c : Chain) (two : f.buyer ≠ f.seller) (over : 0 < f.handedOver c) :
    ∃ p ∈ [f.buyer, f.seller], 0 < f.adds c p := by
  by_cases h : f.bothClose c < (position c f.seller f.market).toNat
  · refine ⟨f.buyer, List.mem_cons_self, ?_⟩
    unfold Fill.adds
    rw [if_pos (by simp [h])]; omega
  · refine ⟨f.seller, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    unfold Fill.adds
    rw [if_pos (by simp [h, Ne.symm two])]; omega

/-- Whoever adds contracts passes the initial margin check, with the credit for unpaid gains. -/
theorem adds_needs_im (needs : MoreNeedsAll) (d : Deal) (happened : Happened d) (p : Pubkey) (mine : p ∈ [d.a, d.b])
    (f : Fill) (hf : f ∈ d.fills) (adds : 0 < f.adds d.before p) :
    (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p :=
  (needs d happened p mine).2 ⟨f, hf, .inl adds⟩

/-! ### Who only closes (the old reduce) -/

theorem close_adds_nothing (f : Fill) (c : Chain) (long : (f.qty : Int) ≤ -position c f.buyer f.market)
    (short : (f.qty : Int) ≤ position c f.seller f.market) (p : Pubkey) : f.adds c p = 0 := by
  have all : f.bothClose c = f.qty := by unfold Fill.bothClose; omega
  have over : f.handedOver c = 0 := by unfold Fill.handedOver; omega
  have opened : f.bothOpen c = 0 := by unfold Fill.bothOpen; omega
  unfold Fill.adds
  rw [over, opened]; split <;> rfl

/-- Closing at a price inside the band needs no initial margin. -/
theorem close_needs_no_initial (f : Fill) (c : Chain) (long : (f.qty : Int) ≤ -position c f.buyer f.market)
    (short : (f.qty : Int) ≤ position c f.seller f.market) (inside : ¬ f.Outside c) (p : Pubkey) :
    ¬ NeedsInitial c p [f] := by
  rintro ⟨g, hg, h⟩
  rw [List.mem_singleton.mp hg] at h
  rcases h with h | h
  · rw [close_adds_nothing f c long short p] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact inside h.1

/-! ### Credit (`creditedLegPnl_le`, `fundedLegPnl_le`, `creditedLegPnl_stale`) -/

theorem share_le_gain (m : Rec.Market) (gain owed : Nat) : share m gain owed ≤ gain := by
  unfold share
  split
  · rcases Nat.eq_zero_or_pos owed with h | h
    · simp [h]
    · exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left gain (Nat.min_le_right _ _))
        (Nat.le_of_eq (Nat.mul_comm _ _)))
  · exact Nat.zero_le _

/-- A market that is not active (wind-down, resolved) credits nothing. An old price alone does not stop the credit. -/
theorem share_stopped (m : Rec.Market) (gain owed : Nat) (stopped : m.status ≠ STATUS_ACTIVE) :
    share m gain owed = 0 := by
  unfold share; exact if_neg stopped

/-! ### Reducing (`reduce_only_never_increases_risk`, `compiled_close_strictly_reduces_position`) -/

theorem buyer_only_reduces (fits : OnlyWhatFits) (moves : PositionsMove) (d : Deal) (happened : Happened d)
    (f : Fill) (hf : f ∈ d.fills) (only : f.buyerOnlyReduces) :
    position d.before f.buyer f.market ≤ -f.qty ∧ position d.after f.buyer f.market ≤ 0 ∧
    (f.Uncut d.before → position d.after f.buyer f.market = position d.before f.buyer f.market + f.qty) ∧
    (position d.after f.buyer f.market - (position d.before f.buyer f.market + f.qty)).natAbs ≤ 1 := by
  obtain ⟨⟨-, -, -, -, reduces, -⟩, after, -⟩ := fits d happened f hf
  obtain ⟨slack, other, moved, -, small, -, exact_⟩ := moves d happened f hf
  refine ⟨reduces only, after only, fun uncut => ?_, ?_⟩
  · rw [moved, (exact_ uncut).1, Int.add_zero]
  · rw [moved]; omega

theorem seller_only_reduces (fits : OnlyWhatFits) (moves : PositionsMove) (d : Deal) (happened : Happened d)
    (f : Fill) (hf : f ∈ d.fills) (only : f.sellerOnlyReduces) :
    (f.qty : Int) ≤ position d.before f.seller f.market ∧ 0 ≤ position d.after f.seller f.market ∧
    (f.Uncut d.before → position d.after f.seller f.market = position d.before f.seller f.market - f.qty) ∧
    (position d.after f.seller f.market - (position d.before f.seller f.market - f.qty)).natAbs ≤ 1 := by
  obtain ⟨⟨-, -, -, -, -, reduces, -⟩, -, after⟩ := fits d happened f hf
  obtain ⟨other, slack, -, moved, -, small, exact_⟩ := moves d happened f hf
  refine ⟨reduces only, after only, fun uncut => ?_, ?_⟩
  · rw [moved, (exact_ uncut).2, Int.add_zero]
  · rw [moved]; omega

/-! ### Two signers can always close (`core_dispatch_bilateral_reduce_close_exists`) -/

theorem result_settled (m : Rec.Market) (owed : Nat) (l : Rec.Leg)
    (at_index : l.side ≠ SIDE_FLAT → l.entryK = index m l.side) : resultOf m owed l = 0 := by
  unfold resultOf
  split
  · rfl
  · rename_i h
    rw [at_index h]
    simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
    have : (0 : Int) ≤ ((most - max owed l.posPnl.toNat : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem sum_zero {α : Type} (xs : List α) (f : α → Int) (all : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, all x List.mem_cons_self,
      ih fun y h => all y (List.mem_cons_of_mem _ h)]
    rfl

/-- A side whose positions in the traded market are settled, with no unpaid gain, owes nothing. -/
theorem debt_settled (f : Fill) (c : Chain) (p : Pubkey)
    (settled : ∀ q ∈ [f.buyer, f.seller], ∀ l ∈ legsIn c q f.market,
      l.posPnl = 0 ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (f.m c) l.side))
    (mine : p ∈ [f.buyer, f.seller]) : f.debt c p = 0 := by
  have booked : ∀ (owed : Nat), ∀ q ∈ [f.buyer, f.seller],
      ((legsIn c q f.market).map (resultOf (f.m c) owed)).sum = 0 := fun owed q hq =>
    sum_zero _ _ fun l hl => result_settled _ _ _ (settled q hq l hl).2
  have result : f.result c p = 0 := by
    unfold Fill.result
    dsimp only
    split
    · exact booked _ _ mine
    · exact booked _ _ mine
  have gain : unpaid c p f.market = 0 := by
    refine sum_zero' _ ?_
    intro l hl
    rw [(settled p mine l hl).1]; rfl
  unfold Fill.debt Fill.loss
  rw [result, gain]
  simp
where
  sum_zero' (xs : List Rec.Leg) (all : ∀ l ∈ xs, l.posPnl.toNat = 0) :
      ((xs.map (·.posPnl.toNat)).sum : Int) = 0 := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.map_cons, List.sum_cons, all x List.mem_cons_self, ih fun y h => all y (List.mem_cons_of_mem _ h)]
      rfl

/-- Old close, at the mark. New premises: `Sane`, `VaultCovers`, and both portfolios up to date in every OTHER market
(`Fresh`). The old call also took any price up to `MAX_PRICE`; that is `TradingWorks`, which asks the payer for
more. -/
theorem bilateral_close (works : ReducingAtTheMarkWorks) (t : Pair) (vault : Pubkey) (allowed : t.Allowed)
    (sane : Sane t.c t.pid t.dex.key) (backed : VaultCovers t.c t.pid t.dex.key vault)
    (usual : LeanSVM.Verify.ConstructiveChainAuto.LocalTxSetup t.c t.metas t.sg t.ix t.pid)
    (mark : t.fill.price = 0) (qty : 0 < t.fill.qty) (priced : 0 < t.market.before.markPrice)
    (status : t.market.before.status = STATUS_ACTIVE ∨ t.market.before.status = STATUS_WINDDOWN)
    (long : (t.fill.qty : Int) ≤ -position t.c t.fill.buyer t.fill.market)
    (short : (t.fill.qty : Int) ≤ position t.c t.fill.seller t.fill.market)
    (settled : ∀ q ∈ [t.fill.buyer, t.fill.seller], ∀ l ∈ legsIn t.c q t.fill.market,
      l.posPnl = 0 ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (t.fill.m t.c) l.side))
    (others : ∀ q ∈ [t.fill.buyer, t.fill.seller], Fresh t.c q [t.fill.market]) : t.ok := by
  have ready : ∀ q ∈ [t.fill.buyer, t.fill.seller], Ready t.c q [t.fill] := fun q hq => by
    refine ⟨others q hq, ?_⟩
    simp [debt_settled t.fill t.c q settled hq]
  exact works t vault allowed sane backed usual mark qty priced status long short
    (ready _ List.mem_cons_self) (ready _ (List.mem_cons_of_mem _ List.mem_cons_self))

end OldFromNewTrade
