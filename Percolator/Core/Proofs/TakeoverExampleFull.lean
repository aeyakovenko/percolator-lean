import Percolator.Core.Proofs.TakeoverExample

/-! # Takeover example: refused, because the lock is full -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Full
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def accounts : List ChainAcct :=
  [dex,
    portfolio 20 30 0 50000000 50000000 100000000 (leg SIDE_LONG 1 11 10000000 0 50000000 100000000 50000000),
    portfolio 21 31 200000000 0 0 0 [],
    portfolio 22 32 100000000 50000000 50000000 100000000
      (leg SIDE_SHORT 1 11 10000000 0 50000000 100000000 50000000),
    market 11 1 10000000 1 2 0 0]

abbrev chain : Chain := chainOf accounts
def passed : List Pubkey := [key 11]
def asked : UInt64 := 100000000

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
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Everything is in order, but the lock is full. -/
theorem refused : ∃ r : TakeoverText.Call, Sane r.c r.pid r.dex.key ∧ r.TheseAccounts ∧ r.hit.x.side ≠ SIDE_FLAT ∧
    r.hit.x.lockedMm = r.hit.x.cachedMm ∧ ¬ r.ok := by
  have full : call_.hit.x.lockedMm = call_.hit.x.cachedMm := by decide +kernel
  refine ⟨call_, sane, these, by decide +kernel, full, fun ok => ?_⟩
  have can := (Percolator.Core.Proofs.TakeoverCalls.onlyIf call_ ⟨ok, sane⟩).2.2.2.2.2.2.2.2.2.2.1
  have less := can.2.1
  rw [full] at less
  exact UInt64.lt_irrefl _ less

end Percolator.Core.Proofs.TakeoverExample.Full

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Full."
