import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Never

/-!
The old promises of `PromiseCoreWaveHandlersTradeCore` (`trade_both`, `trade_auth_spec`) and of
`PromiseCoreWaveHandlersTradeMatcher` (`tradeWithMatcher_both`, `tradeWithMatcher_auth_spec`), restated over the new
calls of Ops 11 and 23 and proved from the new promises alone.

The other theorems of those files are lemmas about the old records, the old serialized accounts and the steps of the
old handlers. They go with that code.

Changed or weaker than before (marked "waiting": not decided by the lead or the user yet):
- Accepted (protected-files.md, question 2): `MatcherAuth` also said that the matcher program is executable. A plain
  line on the page says it instead of a sentence.
- Accepted (protected-files.md, question 3): a call may pass a resolved market that it only looks at. The old call
  took one market and refused a resolved one. Nothing of it changes.
- The dex record has no bucket totals, so `DexBucketsRel` has no restatement. The dex account does not change
  (`dex_same_*`); the money is `MoneyBooked` (sentence 9, `MoneyIsThere`). Known to the user: no exchange-wide totals
  are on chain; what counts is that the vault covers everything, which the money and headline pages say.
- The counter `cumBadDebtPaid` is gone from the market record. Decided by the user: it is no longer stored.
- Waiting. The calls must also not be a token program's (`Happened` has `NotATokenProgram`).
- Waiting. The page does not say that the listed accounts keep their SOL, owner and size
  (`OldTrade.lean`, `AccountsStay`).
- The sentences assume `Sane`, where the old ones assumed the invariant of the old records. Fine: every real state is
  one of a history.
- Waiting. "A market stays a market" is `market_stays`: for a step of a history (`Never.Next`), not for any chain.

The sentences taken as hypotheses are proved in `Percolator/Core/Proofs`: `TradeSignedDone` (Op 11) and
`TradeWithMatcherPage` (Op 23).
-/
set_option autoImplicit false

namespace OldTradeHandlers
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-- Old `InsRel`, field for field. -/
structure InsRel (M M' : Rec.Market) : Prop where
  st : M'.status = STATUS_RESOLVED ↔ M.status = STATUS_RESOLVED
  keys : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth)
  live : M.status ≠ STATUS_RESOLVED →
    M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat ∧
    ((M.insurance.toNat ≤ M'.insurance.toNat ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨
      M'.insFronted.toNat * BPS_DEN.toNat ≤
        (M'.insurance.toNat + M'.insFronted.toNat) * M.maxFrontBps.toNat)
  res : M.status = STATUS_RESOLVED → (M.insFronted.toNat = 0 → M'.insFronted.toNat = 0) ∧
    (M.insuranceAuth ≠ Pubkey.zero → M.insurance.toNat ≤ M'.insurance.toNat)

/-- Old `BufRel` without the counter `cumBadDebtPaid`. Its second case in a resolved market, the sweep, is one no
trade takes. -/
structure BufRel (M M' : Rec.Market) : Prop where
  st : M.status = STATUS_RESOLVED → M'.status = STATUS_RESOLVED
  mono : M'.status = M.status
  auth : M'.bufferAuth = M.bufferAuth
  live : M'.status ≠ STATUS_RESOLVED → M'.buffer.toNat ≤ M.buffer.toNat
  res : M'.status = STATUS_RESOLVED → M'.buffer = M.buffer ∧ M'.insFronted.toNat ≤ M.insFronted.toNat

/-- The old kept fields: the status, the buffer and the price stay. -/
structure Kept (M M' : Rec.Market) : Prop where
  status : M'.status = M.status
  bufferAuth : M'.bufferAuth = M.bufferAuth
  buffer : M'.buffer = M.buffer
  price : (M'.markPrice, M'.lastOracleSlot, M'.kLong, M'.kShort) = (M.markPrice, M.lastOracleSlot, M.kLong, M.kShort)

theorem BufRel.of {M M' : Rec.Market} (status : M'.status = M.status) (auth : M'.bufferAuth = M.bufferAuth)
    (buffer : M'.buffer = M.buffer)
    (fronted : M'.status = STATUS_RESOLVED → M'.insFronted.toNat ≤ M.insFronted.toNat) : BufRel M M' :=
  ⟨fun a => status.trans a, status, auth, fun _ => Nat.le_of_eq (congrArg UInt64.toNat buffer),
    fun now => ⟨buffer, fronted now⟩⟩

theorem InsRel.refl (M : Rec.Market) : InsRel M M :=
  ⟨Iff.rfl, rfl, fun _ => ⟨rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, fun _ => ⟨id, fun _ => Nat.le_refl _⟩⟩

/-- Old `tradeCore_live`, `tradeNettedCore_live`: no trade in a resolved market. -/
theorem traded_live {d : Deal} (fits : OnlyWhatFits d) {f : Fill} (mem : f ∈ d.fills) :
    (marketAt d.before f.market).status ≠ STATUS_RESOLVED := by
  have status : (marketAt d.before f.market).status = STATUS_ACTIVE ∨
      (marketAt d.before f.market).status = STATUS_WINDDOWN := (fits f mem).1.2.2.2.1
  rcases status with s | s
  all_goals
    rw [s]
    decide

/-- A traded market keeps its rules, keys, price, status and buffer: only the counters and the money move. -/
theorem rules_kept {d : Deal} {written : List Pubkey} (only : NothingElseChanges d written) :
    ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after
    m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                  rawBasisShort := m'.rawBasisShort, activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued,
                  premiumEwma := m'.premiumEwma, realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl,
                  insurance := m'.insurance, insFronted := m'.insFronted } :=
  fun f mem => (only.2.2.2 f mem).2.2.2.1

/-- **Every account but the two portfolios and what the call may write besides, read as a market.** -/
theorem markets {d : Deal} {written : List Pubkey} (fits : OnlyWhatFits d) (only : NothingElseChanges d written)
    {k : Pubkey} (no : k ∉ d.a :: d.b :: written) :
    InsRel (marketAt d.before k) (marketAt d.after k) ∧ BufRel (marketAt d.before k) (marketAt d.after k) ∧
    Kept (marketAt d.before k) (marketAt d.after k) := by
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have open_ := traded_live fits mem
    obtain ⟨-, -, -, same, sum, limit⟩ := only.2.2.2 f mem
    change (marketAt d.after f.market).insurance.toNat + (marketAt d.after f.market).insFronted.toNat =
      (marketAt d.before f.market).insurance.toNat + (marketAt d.before f.market).insFronted.toNat at sum
    change (marketAt d.after f.market).insFronted.toNat ≤ max (marketAt d.before f.market).insFronted.toNat
      (((marketAt d.before f.market).insurance.toNat + (marketAt d.before f.market).insFronted.toNat) *
        (marketAt d.before f.market).maxFrontBps.toNat / BPS_DEN.toNat) at limit
    unfold Fill.m at same
    generalize marketAt d.before f.market = M at *
    generalize marketAt d.after f.market = M' at *
    have status : M'.status = M.status := by rw [same]
    have front : M'.maxFrontBps = M.maxFrontBps := by rw [same]
    have key : M'.insuranceAuth = M.insuranceAuth := by rw [same]
    refine ⟨⟨by rw [status], by rw [front, key], fun _ => ⟨sum, ?_⟩, fun resolved => absurd resolved open_⟩,
      .of status (by rw [same]) (by rw [same]) fun now => absurd (status.symm.trans now) open_,
      ⟨status, by rw [same], by rw [same], by rw [same]⟩⟩
    by_cases lent : M'.insFronted.toNat ≤ M.insFronted.toNat
    · exact .inl ⟨by omega, lent⟩
    refine .inr ?_
    rw [sum]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (show M'.insFronted.toNat ≤
      (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat / BPS_DEN.toNat by omega)) ?_
    exact Nat.div_mul_le_self _ _
  have unchanged : d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
    refine only.1 k fun listed => ?_
    simp only [List.mem_cons, List.mem_append] at listed no
    rcases listed with (a | b | w) | t
    · exact no (.inl a)
    · exact no (.inr (.inl b))
    · exact no (.inr (.inr w))
    · exact traded t
  have market : marketAt d.after k = marketAt d.before k := by simp only [marketAt, unchanged]
  rw [market]
  exact ⟨InsRel.refl _, .of rfl rfl rfl fun _ => Nat.le_refl _, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Old `MktKept`, `canRetire` false: a market that is not resolved stays a market with its rules and keys. -/
theorem market_stays (stays : Never.AMarketStaysUntilItHasEnded) {dep : Deployment} {dex k : Pubkey} {c c' : Chain}
    {e : TxEntry} (next : Never.Next dep dex c e c') (market : MarketOf c dep.progId dex k)
    (open_ : (marketAt c k).status ≠ STATUS_RESOLVED) :
    MarketOf c' dep.progId dex k ∧ Never.OnlyMarketCounters (marketAt c k) (marketAt c' k) := by
  obtain ⟨there, only, -⟩ | ⟨ended, -⟩ := stays dep dex k c c' e next market
  · exact ⟨there, only⟩
  exact absurd ended.1 open_

/-- A traded market is one of the passed ones. -/
theorem passed {ms : List Pubkey} {ix : ByteArray} {o : OrderLine} (mem : o ∈ traded ms ix) : o.market ∈ ms := by
  obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact List.fst_mem_of_mem_zipIdx listed

/-- The dex is neither one of the two portfolios nor a market. -/
theorem dex_apart {c : Chain} {pid dex a b : Pubkey} {ks fs : List Pubkey} (isDex : DexOf c pid dex)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b) (all : Passed c pid dex a b ks)
    (sub : ∀ k ∈ fs, k ∈ ks) : dex ≠ a ∧ dex ≠ b ∧ dex ∉ fs := by
  refine ⟨?_, ?_, fun inside => ?_⟩
  · rintro rfl
    exact absurd (isDex.2.1.symm.trans first.2.1) (by decide)
  · rintro rfl
    exact absurd (isDex.2.1.symm.trans second.2.1) (by decide)
  · exact absurd (isDex.2.1.symm.trans (all.2.1 dex (sub dex inside)).1.2.1) (by decide)

/-! ### Op 11 -/

section Trade
open Percolator.Core.Audit.TradeOp11

variable (does : TradeOp11.WhatItDoes) (t : TradeOp11.Call) (h : t.Happened)
include does h

/-- Old `trade_both`. No token account loses, and what the sentences assume is true again. -/
theorem trade_both : (∀ k, k ∉ [t.buyer.key, t.seller.key] →
      InsRel (marketAt t.c k) (marketAt t.after k) ∧ BufRel (marketAt t.c k) (marketAt t.after k) ∧
      Kept (marketAt t.c k) (marketAt t.after k)) ∧
    Sane t.after t.pid t.dex.key ∧ (∀ vault, tokens t.c vault ≤ tokens t.after vault ∧
      (tokens t.after vault = tokens t.c vault → MoneyBooked t.pid t.dex.key vault
        (t.buyer.key :: t.seller.key :: t.fills.map (·.market)) t.c t.after)) ∧
    (∀ k, k ∉ t.buyer.key :: t.seller.key :: t.fills.map (·.market) → t.after.acctOrEmpty k = t.c.acctOrEmpty k) := by
  obtain ⟨⟨fits, -, -, -, -, -, -, -, money, -, -, only, -⟩, -⟩ := does t h
  refine ⟨fun k no => markets fits only no, only.2.1, fun vault => money t.dex.key vault, fun k no => ?_⟩
  exact only.1 k no

theorem dex_same_trade (onlyIf : TradeOp11.OnlyIf) : t.after.acctOrEmpty t.dex.key = t.c.acctOrEmpty t.dex.key := by
  obtain ⟨-, -, -, -, -, -, -, isDex, first, second, -, -, -, -, all⟩ := (onlyIf t h).1
  obtain ⟨a, b, f⟩ := dex_apart (fs := t.fills.map (·.market)) isDex first second all (fun k mem => by
    obtain ⟨fill, listed, rfl⟩ := List.mem_map.mp mem
    obtain ⟨o, order, rfl⟩ := List.mem_map.mp listed
    exact passed order)
  refine (trade_both does t h).2.2.2 _ ?_
  simp only [List.mem_cons, not_or]
  exact ⟨a, b, f⟩

omit does in
/-- Old `trade_auth_spec`: two portfolios, each signed for by its owner. -/
theorem trade_auth (onlyIf : TradeOp11.OnlyIf) : t.buyer.key ≠ t.seller.key ∧
    (PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧ t.buyer.before.owner = t.buyerOwner.key ∧ t.buyerOwner.signed) ∧
    (PortfolioOf t.c t.pid t.dex.key t.seller.key ∧ t.seller.before.owner = t.sellerOwner.key ∧
      t.sellerOwner.signed) := by
  obtain ⟨two, -, -, -, -, -, -, -, first, second, signs, owns, signs', owns', -⟩ := (onlyIf t h).1
  exact ⟨two, ⟨first, owns, signs⟩, ⟨second, owns', signs'⟩⟩

end Trade

/-! ### Op 23 -/

section Matcher
open Percolator.Core.Audit.TradeOp23

variable (does : TradeOp23.WhatItDoes) (t : TradeOp23.Call) (h : t.Happened)
include does h

/-- Old `tradeWithMatcher_both`. The matcher's account is the one thing the call may write besides. -/
theorem tradeWithMatcher_both : (∀ k, k ∉ [t.taker.key, t.maker.key, t.ctx.key] →
      InsRel (marketAt t.c k) (marketAt t.after k) ∧ BufRel (marketAt t.c k) (marketAt t.after k) ∧
      Kept (marketAt t.c k) (marketAt t.after k)) ∧
    Sane t.after t.pid t.dex.key ∧ (∀ vault, tokens t.c vault ≤ tokens t.after vault ∧
      (tokens t.after vault = tokens t.c vault → MoneyBooked t.pid t.dex.key vault
        (t.taker.key :: t.maker.key :: t.fills.map (·.market)) t.c t.after)) ∧
    (∀ k, k ∉ t.taker.key :: t.maker.key :: [t.ctx.key] ++ t.fills.map (·.market) →
      t.after.acctOrEmpty k = t.c.acctOrEmpty k) := by
  obtain ⟨⟨fits, -, -, -, -, -, -, -, money, -, -, only, -⟩, -⟩ := does t h
  exact ⟨fun k no => markets fits only no, only.2.1, fun vault => money t.dex.key vault, only.1⟩

omit does in
/-- Old `tradeWithMatcher_auth_spec`, but for "the matcher is executable". -/
theorem tradeWithMatcher_auth (onlyIf : TradeOp23.OnlyIf) : t.takerOwner.signed ∧
    (PortfolioOf t.c t.pid t.dex.key t.taker.key ∧ t.taker.before.owner = t.takerOwner.key) ∧
    (PortfolioOf t.c t.pid t.dex.key t.maker.key ∧ t.maker.before.matcherCtx = t.ctx.key ∧
      t.maker.before.matcherCtx ≠ Pubkey.zero) ∧
    t.matcher.key ≠ t.pid ∧ t.matcher.key ≠ splTokenProgId ∧ t.ctx.old.owner = t.matcher.key := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, first, second, signs, owns, -, chose, some, own, -, -, other, token, -⟩, -⟩ :=
    onlyIf t h
  exact ⟨signs, ⟨first, owns⟩, ⟨second, chose, chose ▸ some⟩, other, token, own⟩

theorem dex_same_matcher (onlyIf : TradeOp23.OnlyIf) :
    t.after.acctOrEmpty t.dex.key = t.c.acctOrEmpty t.dex.key := by
  obtain ⟨⟨-, -, -, -, -, -, -, isDex, first, second, -, -, -, -, -, own, -, -, other, -, -, -, all⟩, -⟩ := onlyIf t h
  obtain ⟨a, b, f⟩ := dex_apart (fs := t.fills.map (·.market)) isDex first second all (fun k mem => by
    obtain ⟨fill, listed, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨o, j⟩, order, rfl⟩ := List.mem_map.mp listed
    exact passed (List.fst_mem_of_mem_zipIdx order))
  have notCtx : t.dex.key ≠ t.ctx.key := fun same => other (own.symm.trans (by
    have owner := isDex.1
    rw [same] at owner
    exact owner))
  refine (tradeWithMatcher_both does t h).2.2.2 _ ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
  exact ⟨a, b, notCtx, f⟩

end Matcher

#print axioms markets
#print axioms rules_kept
#print axioms traded_live
#print axioms market_stays
#print axioms trade_both
#print axioms dex_same_trade
#print axioms trade_auth
#print axioms tradeWithMatcher_both
#print axioms tradeWithMatcher_auth
#print axioms dex_same_matcher

end OldTradeHandlers
