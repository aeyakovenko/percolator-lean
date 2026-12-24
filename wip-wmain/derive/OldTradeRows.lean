import Percolator.Core.Proofs.TradeSignedDone
import Percolator.Core.Proofs.TradeWithMatcherPage

/-!
The trade statements of the old page `Core/Audit/TradeAndLiq.lean`, restated over the new calls of Ops 11 and 23.

The old calls traded one market and had a mode byte; the new ones take orders for several markets. The old conjuncts
are said here of every traded market.

TradeAuthSolvencyAndFrame: weaker: `op11_old`; lost: a call that trades nothing was refused (old `0 < qty`), now it
  succeeds and changes nothing (accepted, protected-files.md); the DEX record keeps no sums (`dexBucketSum`,
  `dexSolvent`, `dexIdentFrozen`); the
  conditions for opening are chosen by what the trade does, not by the mode byte
TradeRejectsUnsignedOrAliased: weaker: `op11_refused`; lost: said only in a DEX that is `Sane` and for a program id
  that is no token program (old: on every chain); a price above the maximum in a market with quantity 0 is ignored
TradeWithMatcherAuthSolvencyAndFrame: weaker: `op23_old`; lost: the matcher program's `executable` flag is not said; a
  call that trades nothing is allowed; no sums in the DEX record
TradeWithMatcherRejectsUnsignedOrBadMatcher: weaker: `op23_refused`; lost: `executable = false` is not a refusal; said
  only in a `Sane` DEX and for a program id that is no token program
-/
set_option autoImplicit false

namespace OldTradeRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-- The old rules of a market that no trade changes (`mktRulesFrozen`), over the new record. -/
def RulesFrozen (m m' : Rec.Market) : Prop :=
  m'.dex = m.dex ∧ m'.oracleAuth = m.oracleAuth ∧ m'.insuranceAuth = m.insuranceAuth ∧ m'.bufferAuth = m.bufferAuth ∧
  m'.rewardRecipient = m.rewardRecipient ∧ m'.marketId = m.marketId ∧ m'.imBps = m.imBps ∧ m'.mmBps = m.mmBps ∧
  m'.liqFeeBps = m.liqFeeBps ∧ m'.tradeFeeBps = m.tradeFeeBps ∧ m'.maxMoveBps = m.maxMoveBps ∧ m'.maxOi = m.maxOi ∧
  m'.minMm = m.minMm ∧ m'.fundingCfg = m.fundingCfg ∧ m'.maxStaleness = m.maxStaleness ∧ m'.maxFrontBps = m.maxFrontBps

/-- What the old sentences said of the books and the frame, of one deal. -/
def Books (d : Deal) (written : List Pubkey) : Prop :=
  (∀ p ∈ [d.a, d.b], PortfolioOf d.after d.pid d.dex p ∧ SumsExact (d.after.acctOrEmpty p).data) ∧
  (∀ f ∈ d.fills, RulesFrozen (f.m d.before) (f.m d.after)) ∧
  (∀ k, k ∉ d.a :: d.b :: written ++ d.fills.map (·.market) → d.after.acctOrEmpty k = d.before.acctOrEmpty k)

theorem books {d : Deal} {written : List Pubkey} (done : Proofs.TradeDone.Done d written)
    (nothing : NothingElseChanges d written) : Books d written := by
  obtain ⟨others, sane, -, markets⟩ := nothing
  refine ⟨fun p hp => ?_, fun f mem => ?_, others⟩
  · have before : PortfolioOf d.before d.pid d.dex p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      · rw [List.mem_singleton.mp hp]
        exact done.records.2
    have after := (Proofs.TradeDone.kinds_after done p).2.1.mpr before
    exact ⟨after, (sane.2.1 p after).1⟩
  · have eq := (markets f mem).2.2.2.1
    unfold RulesFrozen
    rw [eq]
    simp

/-- What had to hold for each traded market, by what the trade does (old: by the mode byte). -/
def Guards (d : Deal) : Prop :=
  (∀ f ∈ d.fills, 0 < f.qty ∧ f.price ≤ MAX_PRICE.toNat ∧
    (0 < f.bothOpen d.before → (f.m d.before).status = STATUS_ACTIVE) ∧
    (f.bothClose d.before < f.qty → (f.m d.before).status = STATUS_ACTIVE → Young d.before (f.m d.before)) ∧
    (f.price ≠ 0 → f.bothClose d.before < f.qty →
      f.far d.before ≤ f.mark d.before * ((f.m d.before).imBps.toNat - (f.m d.before).mmBps.toNat) /
        BPS_DEN.toNat)) ∧
  ∀ p ∈ [d.a, d.b], NeedsInitial d.before p d.fills →
    (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p

theorem guards {d : Deal} {written : List Pubkey} (all : Sentences d written) : Guards d := by
  refine ⟨fun f mem => ?_, fun p hp => (all.2.2.2.1 p hp).2⟩
  obtain ⟨qty, price, -, -, -, -, opens, -, young, band, -⟩ := (all.1 f mem).1
  exact ⟨qty, price, opens, young, band⟩

/-! ### Op 11 -/

theorem op11_old (t : TradeOp11.Call) (h : t.Happened) :
    t.buyer.key ≠ t.seller.key ∧ PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧
    PortfolioOf t.c t.pid t.dex.key t.seller.key ∧ (∀ k ∈ t.keys, MarketOf t.c t.pid t.dex.key k) ∧
    t.buyer.before.owner = t.buyerOwner.key ∧ t.buyerOwner.signed ∧
    t.seller.before.owner = t.sellerOwner.key ∧ t.sellerOwner.signed ∧
    Books t.deal [] ∧ Guards t.deal ∧ MoneyIsThere t.deal := by
  obtain ⟨accounts, -, -, -⟩ := Proofs.TradeSignedDone.onlyIf t h
  obtain ⟨two, -, -, -, -, -, -, -, pa, pb, bs, bo, ss, so, passed⟩ := accounts
  have all := (Proofs.TradeSignedDone.whatItDoes t h).1
  have done := (Proofs.TradeSignedDone.done t h.1 h.2.1).1
  exact ⟨two, pa, pb, fun k mem => (passed.2.1 k mem).1, bo, bs, so, ss, books done all.2.2.2.2.2.2.2.2.2.2.2.1,
    guards all, all.2.2.2.2.2.2.2.2.1⟩

theorem op11_refused (t : TradeOp11.Call) (sane : Sane t.c t.pid t.dex.key) (token : NotATokenProgram t.pid)
    (bad : ¬ t.buyerOwner.signed ∨ ¬ t.sellerOwner.signed ∨ t.buyer.key = t.seller.key ∨
      ∃ f ∈ t.fills, MAX_PRICE.toNat < f.price) : ¬ t.ok ∧ t.after = t.c := by
  have no : ¬ t.ok := fun ok => by
    obtain ⟨accounts, -, fits, -⟩ := Proofs.TradeSignedDone.onlyIf t ⟨ok, sane, token⟩
    obtain ⟨two, -, -, -, -, -, -, -, -, -, bs, -, ss, -⟩ := accounts
    rcases bad with h | h | h | ⟨f, mem, big⟩
    · exact h bs
    · exact h ss
    · exact two h
    · exact Nat.not_lt.mpr (fits f mem).2.1 big
  exact ⟨no, t.refused no⟩

/-! ### Op 23 -/

theorem op23_old (t : TradeOp23.Call) (h : t.Happened) :
    t.orders.length ≤ 8 ∧ t.taker.key ≠ t.maker.key ∧ PortfolioOf t.c t.pid t.dex.key t.taker.key ∧
    PortfolioOf t.c t.pid t.dex.key t.maker.key ∧ t.taker.before.owner = t.takerOwner.key ∧ t.takerOwner.signed ∧
    t.maker.before.matcherCtx = t.ctx.key ∧ t.ctx.key ≠ Pubkey.zero ∧ t.matcher.key ≠ t.pid ∧
    t.ctx.old.owner = t.matcher.key ∧ MatcherAnswerAt.size ≤ t.ctx.old.data.size ∧
    TradeOp23.Answered t.c t.maker.key t.ctx.key t.orders t.ctx.new.data ∧
    TradeOp23.WithinLimits t.orders t.ctx.new.data ∧ Books t.deal [t.ctx.key] ∧ Guards t.deal ∧
    MoneyIsThere t.deal := by
  obtain ⟨accounts, few, -⟩ := Proofs.TradeWithMatcherPage.onlyIf t h
  obtain ⟨two, -, -, -, -, -, -, -, pa, pb, signed, owner, -, chosen, nonzero, ctxOwner, -, size, notCore, -⟩ :=
    accounts
  have all := (Proofs.TradeWithMatcherPage.whatItDoes t h).1
  have answers := Proofs.TradeWithMatcherPage.onlyGoodAnswers t h
  have done := (Proofs.TradeWithMatcherDone.done t h.1 h.2.1).1
  exact ⟨few, two, pa, pb, owner, signed, chosen, nonzero, notCore, ctxOwner, size, answers.1, answers.2,
    books done all.2.2.2.2.2.2.2.2.2.2.2.1, guards all, all.2.2.2.2.2.2.2.2.1⟩

theorem op23_refused (t : TradeOp23.Call) (sane : Sane t.c t.pid t.dex.key) (token : NotATokenProgram t.pid)
    (bad : ¬ t.takerOwner.signed ∨ t.maker.before.matcherCtx ≠ t.ctx.key ∨
      t.maker.before.matcherCtx = Pubkey.zero ∨ t.ctx.old.owner ≠ t.matcher.key ∨ t.matcher.key = t.pid ∨
      t.taker.key = t.maker.key) : ¬ t.ok ∧ t.after = t.c := by
  have no : ¬ t.ok := fun ok => by
    obtain ⟨accounts, -⟩ := Proofs.TradeWithMatcherPage.onlyIf t ⟨ok, sane, token⟩
    obtain ⟨two, -, -, -, -, -, -, -, -, -, signed, -, -, chosen, nonzero, ctxOwner, -, -, notCore, -⟩ := accounts
    rcases bad with h | h | h | h | h | h
    · exact h signed
    · exact h chosen
    · exact nonzero (chosen.symm.trans h)
    · exact h ctxOwner
    · exact notCore h
    · exact two h
  exact ⟨no, t.refused no⟩

end OldTradeRows

#print axioms OldTradeRows.op11_old
#print axioms OldTradeRows.op11_refused
#print axioms OldTradeRows.op23_old
#print axioms OldTradeRows.op23_refused
