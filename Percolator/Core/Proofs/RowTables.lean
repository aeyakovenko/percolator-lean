import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.LockRows
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow

/-!
# Five tables of all operations, and the sentences from them

The rows are in `MarketRows.lean`, `PaysRows.lean`, `UntouchedRows.lean`, `LockRows.lean` and `LendRows.lean`. The
tables stand here because the lemmas about trades and takeovers (`TradeAttempts.lean`) use those files. A new row of the
program makes each table fail until it has its own.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

namespace Percolator.Core.Proofs.MarketEach

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- A new row of the table makes this fail until it has its own. -/
theorem marketOpStep_all (op : UInt8) : MarketOpStep op := by
  by_cases listed : ∃ run, (op, run) ∈ Percolator.Core.rows
  · obtain ⟨run, member⟩ := listed
    simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first
      | exact initDex_market
      | exact createMarket_market
      | exact price_market
      | exact newPfl_market
      | exact deposit_market .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
      | exact withdraw_market
      | exact deposit_market .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
      | exact potPayout_market .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
      | exact refresh_market
      | exact TradeSignedAttempts.laterRows.market
      | exact liquidate_market
      | exact clear_market
      | exact windDown_market
      | exact TakeoverAttempts.laterRows.market
      | exact resolve_market
      | exact claim_market
      | exact closePortfolio_market
      | exact claimReward_market
      | exact matcher_market
      | exact TradeWithMatcherAttempts.laterRows.market
      | exact deposit_market .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
      | exact potPayout_market .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
      | exact closeMarket_market
  -- no call with another first byte succeeds
  · intro dep c c' metas sg data calls reached _ _ _ byte one
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have found := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    rw [byte] at found
    obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp (show op ∈ Percolator.Core.rows.map Prod.fst from found)
    exact absurd ⟨run, member⟩ listed

/-- The list `MarketHistory` asks for. -/
theorem marketOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, MarketOpStep op :=
  fun op _ => marketOpStep_all op

/-- Whatever anybody did before, the money can still be released. -/
theorem nobodyStuckEver : Audit.Exit.NobodyStuckEver :=
  Proofs.Exit.nobodyStuckEver opsStep fun _ _ reached => reached_statuses marketOpSteps reached

/-- **Sentence 2d of the never page.** -/
theorem aMarketStaysUntilItHasEnded : Audit.Never.AMarketStaysUntilItHasEnded :=
  Never.aMarketStaysUntilItHasEnded marketOpSteps

end Percolator.Core.Proofs.MarketEach

namespace Percolator.Core.Proofs.Pays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem paysOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, PaysOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_pays
    | exact createMarket_pays
    | exact price_pays
    | exact newPfl_pays
    | exact deposit_pays .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_pays
    | exact deposit_pays .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_pays .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_pays
    | exact TradeSignedAttempts.laterRows.pays
    | exact liquidate_pays
    | exact clear_pays
    | exact windDown_pays
    | exact TakeoverAttempts.laterRows.pays
    | exact resolve_pays
    | exact claim_pays
    | exact closePortfolio_pays
    | exact claimReward_pays
    | exact matcher_pays
    | exact TradeWithMatcherAttempts.laterRows.pays
    | exact deposit_pays .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_pays .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_pays

/-- 2b of the headline page, for the table as it is. -/
theorem paysOnlyItsOwn_holds : PaysOnlyItsOwn := paysOnlyItsOwn paysOpSteps

end Percolator.Core.Proofs.Pays

namespace Percolator.Core.Proofs.Untouch

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem untouchedOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, UntouchedOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_same.untouched
    | exact createMarket_same.untouched
    | exact price_same.untouched
    | exact newPfl_same.untouched
    | exact (deposit_same .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)).untouched
    | exact withdraw_left
    | exact (deposit_same .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)).untouched
    | exact (potPayout_same .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)).untouched
    | exact refresh_left
    | exact TradeSignedAttempts.laterRows.untouched
    | exact liquidate_left
    | exact clear_left
    | exact windDown_same.untouched
    | exact TakeoverAttempts.laterRows.untouched
    | exact resolve_same.untouched
    | exact claim_left
    | exact closePortfolio_left
    | exact claimReward_same.untouched
    | exact matcher_left
    | exact TradeWithMatcherAttempts.laterRows.untouched
    | exact (deposit_same .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)).untouched
    | exact (potPayout_same .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)).untouched
    | exact closeMarket_same.untouched

/-- 2a of the headline page, for the table as it is. -/
theorem untouched_holds : Untouched := untouched untouchedOpSteps

end Percolator.Core.Proofs.Untouch

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A new row of the table makes this fail until it has its own. -/
theorem lockOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LockOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact of_same Untouch.initDex_same
    | exact of_same Untouch.createMarket_same
    | exact of_same Untouch.price_same
    | exact of_same Untouch.newPfl_same
    | exact of_same (Untouch.deposit_same .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry))
    | exact withdraw_lock
    | exact of_same (Untouch.deposit_same .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry))
    | exact of_same (Untouch.potPayout_same .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry))
    | exact refresh_lock
    | exact TradeSignedAttempts.laterRows.lock
    | exact liquidate_lock
    | exact clear_lock
    | exact of_same Untouch.windDown_same
    | exact TakeoverAttempts.laterRows.lock
    | exact of_same Untouch.resolve_same
    | exact claim_lock
    | exact closePortfolio_lock
    | exact of_same Untouch.claimReward_same
    | exact matcher_lock
    | exact TradeWithMatcherAttempts.laterRows.lock
    | exact of_same (Untouch.deposit_same .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry))
    | exact of_same (Untouch.potPayout_same .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry))
    | exact of_same Untouch.closeMarket_same

/-- 4c of the headline page, for the table as it is. -/
theorem lockStaysWithUnits_holds : LockStaysWithUnits := lockStaysWithUnits lockOpSteps

end Percolator.Core.Proofs.Lock

namespace Percolator.Core.Proofs.Lend

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- A new row of the table makes this fail until it has its own. -/
theorem lendSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LendStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_lend
    | exact createMarket_lend
    | exact price_lend
    | exact newPfl_lend
    | exact deposit_lend .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_lend
    | exact deposit_lend .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_lend .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_lend
    | exact ⟨_, TradeSignedAttempts.routed, TradeSignedAttempts.laterRows.lend⟩
    | exact liquidate_lend
    | exact clear_lend
    | exact windDown_lend
    | exact ⟨_, TakeoverAttempts.routed, TakeoverAttempts.laterRows.lend⟩
    | exact resolve_lend
    | exact claim_lend
    | exact closePortfolio_lend
    | exact claimReward_lend
    | exact matcher_lend
    | exact ⟨_, TradeWithMatcherAttempts.routed, TradeWithMatcherAttempts.laterRows.lend⟩
    | exact deposit_lend .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_lend .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_lend

/-- Both sentences about one step. -/
theorem step {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (is : MarketOf c dep.progId dex k) (now : MarketOf c' dep.progId dex k) :
    Within c c' k ∨ (Lends c c' k ∧ ∃ metas sg data calls, e = .ours metas sg data calls ∧
      Signed (byteArrayRead data 0) sg (marketNow c k)) := by
  obtain ⟨reached, -, one⟩ := next
  have sane := (reached_sane opsStep reached).2
  have numbered := reached_numbered opsStep reached
  cases e with
  | other p => exact .inl (.data (other_data reached.2.1 one k is.1).2.1)
  | ours metas sg data calls =>
    have saneAfter := (opsStep dep c c' metas sg data calls reached numbered sane one).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    obtain ⟨run, routed, each⟩ := lendSteps _ listed
    have all := Pays.of_call routed (Q := fun b => b = c' → Within c b k ∨
        (Lends c b k ∧ Signed (byteArrayRead data 0) sg (marketNow c k))) entry rfl one
      (fun d ok pid start _ signers done => by
        have within := each d ok (fun x => pid ▸ start ▸ sane x) dex k (pid ▸ start ▸ is)
        -- a market keeps its SOL, so the end of the transaction keeps it
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inl now)
        unfold Within PricesStay Lends lent marketNow at within ⊢
        rw [← eq, ← start, ← signers]
        exact within) rfl
    exact all.imp_right fun ⟨lends, signed⟩ => ⟨lends, metas, sg, data, calls, rfl, signed⟩

/-- **Sentence 7 of the never page.** -/
theorem lendsOnlyUpToTheLimit : LendsOnlyUpToTheLimit := by
  intro dep dex k c c' e next is now grew
  exact (step next is now).elim (fun h => h.1 grew) fun h => h.1 grew

/-- **Sentence 8 of the never page.** -/
theorem pricesMoveOnlyInAPriceUpdate : PricesMoveOnlyInAPriceUpdate := by
  intro dep dex k c c' e next is now
  exact (step next is now).imp (fun h => h.2 now.2.1) fun ⟨_, metas, sg, data, calls, eq, signed⟩ =>
    ⟨metas, sg, data, calls, eq, signed⟩

end Percolator.Core.Proofs.Lend

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.lendsOnlyUpToTheLimit"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.pricesMoveOnlyInAPriceUpdate"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.marketOpSteps"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.nobodyStuckEver"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Pays.paysOnlyItsOwn_holds"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Untouch.untouched_holds"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lock.lockStaysWithUnits_holds"
