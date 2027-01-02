import Percolator.Core.Proofs.TakeoverExample
import Percolator.Core.Proofs.TakeoverCallWorks

/-!
# Takeover example: the whole position, only by the rule of three fifths

The loser has a lock of 10 where 50 are needed in market A, a second position in market B and an unpaid gain of 100 in
market C. Money and gains cover all margins of 55, but this lock is below three fifths of 50. A taker with money asks
for everything, and the whole position goes. A third portfolio holds the other side. No calculation is evaluated: the
call succeeds by sentence 2.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Floor
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def accounts : List ChainAcct :=
  [dex,
    portfolio 20 30 0 15000000 55000000 110000000
      (leg SIDE_LONG 1 11 10000000 0 50000000 100000000 10000000 ++
       leg SIDE_SHORT 2 12 1000000 0 5000000 10000000 5000000 ++
       leg SIDE_FLAT 3 13 0 100000000 0 0 0),
    portfolio 21 31 200000000 0 0 0 [],
    portfolio 22 32 100000000 55000000 55000000 110000000
      (leg SIDE_SHORT 1 11 10000000 0 50000000 100000000 50000000 ++
       leg SIDE_LONG 2 12 1000000 0 5000000 10000000 5000000),
    market 11 1 10000000 1 2 0 0, market 12 2 1000000 1 2 0 0, market 13 3 0 0 1 0 100000000,
    ⟨key 40, splTokenProgId, 1, ⟨⟨blank 64 ++ u64ToLeBytes 1000000000000 ++ blank 93⟩⟩, false⟩]

abbrev chain : Chain := chainOf accounts
def passed : List Pubkey := [key 11, key 12, key 13]
def asked : UInt64 := 100000000

/-- A fact about the example, computed. The words of the page are unfolded down to the records, which the kernel then
reads quickly. -/
macro "takeover_facts" : tactic => `(tactic| kernel_facts [Call.CanBeTaken, Call.TakerIsReady, Call.loser, Call.taker,
  Call.markets, Call.hit, Hit.m, Hit.x, Hit.y, Hit.held, Hit.qty, Hit.needed, Hit.smallest, Hit.enough, Hit.toFill,
  Hit.worth, Hit.rounding, lacks, Attempt.account, Attempt.passed, AttemptAccount.before, positionAt, TradeText.legsIn,
  TradeText.position, cash, Settled, UpToDate, Young, Priced, CountsFit, contracts, index, mm, im, payable, funds])

theorem isMarket : ∀ a ∈ accounts, MarketOf chain (key 1) (key 10) a.key → a.key ∈ passed := by
  kernel_facts
theorem isPortfolio : ∀ a ∈ accounts, PortfolioOf chain (key 1) (key 10) a.key → a.key ∈ portfolios := by
  kernel_facts
theorem sums : ∀ k ∈ passed, let m := marketAt chain k
    heldIn chain portfolios k (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
    heldIn chain portfolios k (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
    0 ≤ withoutHolder chain portfolios k SIDE_LONG ∧ 0 ≤ withoutHolder chain portfolios k SIDE_SHORT ∧
    heldIn chain portfolios k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain portfolios k (fun p => if p.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  kernel_facts
theorem totals : ∀ p ∈ portfolios, SumsExact (chain.acctOrEmpty p).data := by
  kernel_facts
theorem free : ∀ p ∈ portfolios, ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by
  kernel_facts
theorem once : ∀ p ∈ portfolios, ((positions chain p).map (·.marketId)).Nodup := by
  kernel_facts
theorem real : ∀ p ∈ portfolios, ∀ q ∈ positions chain p,
    MarketOf chain (key 1) (key 10) q.market ∧ q.marketId = (marketAt chain q.market).marketId ∧
    (q.side ≠ SIDE_FLAT ∨ 0 < q.posPnl) ∧ (q.side = SIDE_FLAT ∨ q.side = SIDE_LONG ∨ q.side = SIDE_SHORT) ∧
    (q.side = SIDE_FLAT ↔ q.qty = 0) ∧
    (q.side ≠ SIDE_FLAT → 0 < q.factor ∧ sideFactor q (marketAt chain q.market) ≤ q.factor) ∧
    (q.side ≠ SIDE_FLAT → (marketAt chain q.market).status ≠ STATUS_RESOLVED) ∧
    q.cachedMm.toNat ≤ 2 ^ 57 ∧ q.cachedIm.toNat ≤ 2 ^ 57 := by
  kernel_facts
theorem limits : ∀ k ∈ passed,
    Limits (marketAt chain k) ∧ (marketAt chain k).premiumSlot.toNat ≤ chain.slot.toNat := by
  kernel_facts [Limits]
theorem held : ∀ k ∈ passed ++ portfolios ++ [key 10], (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel
theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := passed) ⟨isMarket, isPortfolio, sums, totals, free, once, real, limits, held⟩

theorem fits : AgaveTxBounds chain (metas passed) signers (data asked passed) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

def call_ : TakeoverText.Call := callOf chain asked passed fits

theorem these : call_.TheseAccounts := by
  have all : ∀ t ∈ call_.metas.drop 4, metaIsWritable call_.metas t.key = true := by decide +kernel
  have writable : ∀ m ∈ call_.markets, m.writable := fun m mem => by
    obtain ⟨t, there, rfl⟩ := List.mem_map.mp mem
    exact all t there
  have dex : DexOf call_.c call_.pid call_.dex.key := by
    unfold DexOf
    decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    show metaIsWritable call_.metas call_.loser.key = true by decide +kernel,
    show metaIsWritable call_.metas call_.taker.key = true by decide +kernel, writable, dex,
    by takeover_facts, by takeover_facts, by takeover_facts, by takeover_facts, by takeover_facts⟩

theorem backed : VaultCovers chain (key 1) (key 10) (key 40) := by
  refine covered accounts (key 40) ?_
  change ((accounts.map (·.key)).map fun k => owedBy chain (key 1) (key 10) k).sum ≤ tokens chain (key 40)
  kernel_facts [owedBy, tokens, ChainAcct.splAmount]

theorem allowed : call_.Allowed := by
  refine ⟨these, by takeover_facts, by decide +kernel, show call_.owner.key ∈ call_.sg by decide +kernel,
    by takeover_facts, ?_, ?_,
    by takeover_facts, ?_, ?_, ⟨by takeover_facts, by takeover_facts, .inr (by takeover_facts)⟩, by takeover_facts,
    by takeover_facts, .inl (by takeover_facts)⟩
  · takeover_facts
  · takeover_facts
  · takeover_facts
  · takeover_facts

theorem ready : call_.TakerIsReady := by
  takeover_facts

theorem distinct : call_.Distinct := by
  unfold Attempt.Distinct
  decide +kernel

theorem happened : call_.Happened :=
  ⟨Percolator.Core.Proofs.TakeoverCalls.works call_ (key 40) sane backed distinct allowed ready (by takeover_facts),
    sane⟩

theorem gains : 100000000 ≤ call_.hit.gains call_.loser.key := by
  have mem : positionIn (chain.acctOrEmpty (key 20)).data 2 ∈ positions chain (key 20) := by takeover_facts
  have counts : (marketAt chain (positionIn (chain.acctOrEmpty (key 20)).data 2).market).status = STATUS_ACTIVE ∧
      Young chain (marketAt chain (positionIn (chain.acctOrEmpty (key 20)).data 2).market) := by
    takeover_facts
  have gain : (positionIn (chain.acctOrEmpty (key 20)).data 2).posPnl.toNat = 100000000 := by takeover_facts
  unfold Hit.gains
  change 100000000 ≤ ((positions chain (key 20)).map _).sum
  refine le_sum (List.mem_map.mpr ⟨_, mem, ?_⟩)
  exact (ite_eq_left counts).trans gain

/-- The whole position goes; money and gains cover all margins; the loser has a second market and somebody else holds
the market that is taken. This call also has all that sentence 2 asks for, with the vault at key 40. -/
theorem examples :
    (call_.Happened ∧ call_.hit.x'.side = SIDE_FLAT ∧ call_.TakerIsReady ∧ call_.Distinct ∧
      VaultCovers call_.c call_.pid call_.dex.key (key 40)) ∧
    (∃ r : TakeoverText.Call, r.Happened ∧ r.loser.before.totalMm.toNat ≤
      cash r.loser.before + r.hit.gains r.loser.key) ∧
    ∃ r : TakeoverText.Call, r.Happened ∧
      (∃ l ∈ positions r.c r.loser.key, l.side ≠ SIDE_FLAT ∧ l.market ≠ r.hit.market) ∧
      ∃ p, PortfolioOf r.c r.pid r.dex.key p ∧ p ≠ r.loser.key ∧ p ≠ r.taker.key ∧
        TradeText.position r.c p r.hit.market ≠ 0 := by
  have whole : call_.hit.x'.side = SIDE_FLAT :=
    (Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded _ happened).2.2.1.mpr (by takeover_facts)
  refine ⟨⟨happened, whole, ready, distinct, backed⟩, ⟨call_, happened, ?_⟩,
    call_, happened, by takeover_facts, key 22, by takeover_facts, by decide +kernel, by decide +kernel,
    by takeover_facts⟩
  have mm : call_.loser.before.totalMm.toNat = 55000000 := by takeover_facts
  have money : cash call_.loser.before = 15000000 := by takeover_facts
  have := gains
  omega

end Percolator.Core.Proofs.TakeoverExample.Floor

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Floor."
