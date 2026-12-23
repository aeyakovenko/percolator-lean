import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.ClearPositionPromises

/-!
# `LockStaysWithUnits`, row by row
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

/-- An account that the instruction leaves with its data. -/
private theorem positions_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
    (ok : d.ok) {dex p : Pubkey} (is : PortfolioOf d.c d.pid dex p)
    (data : (d.after.acctOrEmpty p).data = (d.c.acctOrEmpty p).data) : positions d.committed p = positions d.c p := by
  have eq := Pays.committed_after ok (k := p) (by rw [data, is.2.1]; decide)
  unfold positions
  rw [eq, data]

open Percolator.Core.Audit.OwnerOps in
theorem matcher_lock : LockOpStep IxOp.setPortfolioMatcher :=
  of_handler (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, places, data, -, only⟩ := matcher_effect call done
    refine of_positions sane is ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := data.2.2.trans old.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      have held : positions d.after call.pfl.key = positions d.c call.pfl.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j mem => places j (List.mem_range.mp mem))
      unfold positions at held ⊢
      rw [eq]
      exact held
    · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := only p (by simpa using mine)
      unfold positions
      rw [eq]

open Percolator.Core.Audit.Withdraw in
theorem withdraw_lock : LockOpStep IxOp.withdrawCollateral :=
  of_handler (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok dex p sane is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    obtain ⟨-, data, legs⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine of_positions sane is ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := data.2.2.trans q.isPortfolio.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      have held : positions d.after call.pfl.key = positions d.c call.pfl.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j mem => legs j (List.mem_range.mp mem))
      unfold positions at held ⊢
      rw [eq]
      exact held
    · by_cases tokens : p = call.dest.key ∨ p = call.vault.key
      · have size : (d.c.acctOrEmpty p).data.size = 165 := by
          rcases tokens with same | same <;> rw [same]
          · exact q.paid.destination.2.1
          · exact q.paid.source.2.1
        rw [is.2.1] at size
        exact absurd size (by decide)
      · have out : p ∉ [call.pfl.key, call.dest.key, call.vault.key] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨mine, fun e => tokens (.inl e), fun e => tokens (.inr e)⟩
        have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := q.only p out
        unfold positions
        rw [eq]

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_lock : LockOpStep IxOp.closeAccount :=
  of_handler (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    refine of_subset sane is fun l' mem => ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.committed.acctOrEmpty call.pfl.key).data.size = 0 := closed.2.1
      have none : positions d.committed call.pfl.key = [] := by
        unfold positions
        refine List.filter_eq_nil_iff.mpr fun l has => ?_
        obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
        have zero : (d.committed.acctOrEmpty call.pfl.key).data = ByteArray.empty :=
          ByteArray.size_eq_zero_iff.mp size
        have empty : ∀ j < 8, positionIn ByteArray.empty j = noPosition := by decide
        rw [zero, empty j (List.mem_range.mp within)]
        decide
      unfold sided at mem
      rw [none] at mem
      exact absurd mem List.not_mem_nil
    · have same : positions d.committed p = positions d.c p := by
        by_cases owner : p = call.owner.key
        · subst owner
          exact positions_after ok is (congrArg (·.data) paid)
        · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
            only p (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨mine, owner⟩)
          unfold positions
          rw [eq]
      unfold sided at mem ⊢
      rwa [same] at mem

open Percolator.Core.Audit.Resolve in
theorem claim_lock : LockOpStep IxOp.claimResolved :=
  of_handler (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect call done
    refine of_subset sane is fun l' mem => ?_
    by_cases mine : p = call.pfl.key
    · subst mine
      have size : (d.after.acctOrEmpty call.pfl.key).data.size = 904 := pflRec.2.2.1
      have eq := Pays.committed_after ok (k := call.pfl.key) (by rw [size]; decide)
      unfold sided at mem ⊢
      obtain ⟨has, side⟩ := List.mem_filter.mp mem
      refine List.mem_filter.mpr ⟨?_, side⟩
      have held : l' ∈ positions d.after call.pfl.key := by
        unfold positions at has ⊢
        rwa [eq] at has
      unfold positions at held ⊢
      obtain ⟨has, active⟩ := List.mem_filter.mp held
      obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, within, ?_⟩, active⟩
      by_cases claimed : j = call.index
      · have empty : positionIn (d.after.acctOrEmpty call.pfl.key).data j = noPosition := claimed ▸ taken
        rw [empty] at active
        exact absurd active (by decide)
      · exact (others j (List.mem_range.mp within) claimed).symm
    · have other : p ≠ call.mkt.key := fun same => by
        have size : (d.c.acctOrEmpty call.mkt.key).data.size = 424 := (claim_onlyIf call done).2.2.2.2.2.1.2.2.1
        rw [← same, is.2.1] at size
        exact absurd size (by decide)
      have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
        only p (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨other, mine⟩)
      unfold sided positions at mem ⊢
      rwa [eq] at mem

theorem clear_lock : LockOpStep IxOp.clearDeadLeg :=
  of_handler (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok dex p sane is => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, ⟨dm, isMkt⟩, ⟨dx, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    obtain ⟨mkt', pfl', x, j, new, ms, -, -, -, -, -, -, -, wrote⟩ := Proofs.ClearPosition.did d.fits ran
    obtain ⟨rfl, rfl⟩ : mkt = mkt' ∧ pfl = pfl' := by simpa using shape.symm.trans ms
    refine of_subset sane is fun l' mem => ?_
    by_cases mine : p = pfl.key
    rotate_left
    · have other : p ≠ mkt.key := fun same => by
        have size : (d.c.acctOrEmpty mkt.key).data.size = 424 := isMkt.2.1
        rw [← same, is.2.1] at size
        exact absurd size (by decide)
      have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
        wrote.others p (by simp [other, mine]) (by simp)
      unfold sided positions at mem ⊢
      rwa [eq] at mem
    subst mine
    have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
    have allowed' : Audit.ClearPosition.clearOk d.c d.pid [mkt, pfl] d.sg d.ix = true := shape ▸ allowed
    have sameDex : dx = dex := isPfl.2.2.2.symm.trans is.2.2.2
    let r : Audit.ClearPosition.Clear :=
      ⟨d.c, d.pid, dex, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed', sane, sameDex ▸ isPfl⟩
    obtain ⟨i, l, n', f⟩ := Proofs.ClearPosition.facts r
    rw [shape] at ran
    have now : d.committed.acctOrEmpty pfl.key = r.after.acctOrEmpty pfl.key := Never.clear_same r ran _
    unfold sided at mem ⊢
    obtain ⟨has, side⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, side⟩
    unfold positions at has ⊢
    rw [now] at has
    obtain ⟨has, active⟩ := List.mem_filter.mp has
    obtain ⟨j', within, rfl⟩ := List.mem_map.mp has
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j', within, ?_⟩, active⟩
    by_cases cleared : j' = i
    · subst cleared
      by_cases gain : l.posPnl = 0
      · have empty : positionIn (r.after.acctOrEmpty pfl.key).data j' = noPosition := f.places.2.2 gain
        rw [empty] at active
        exact absurd active (by decide)
      · have flat : positionIn (r.after.acctOrEmpty pfl.key).data j' = Proofs.ClearPosition.flatOf l :=
          f.places.2.1 gain
        rw [flat] at side
        exact absurd (of_decide_eq_true side) (fun h => h rfl)
    · exact (f.places.1 j' (List.mem_range.mp within) cleared).symm

/-! ### The refresh and mode 0 -/

theorem portfolio_lock {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) :
    Holds r.c r.committed p := by
  obtain ⟨only, data, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (r.c.acctOrEmpty a.key).data.size = 424 := by
    rcases which with h | ⟨h, -⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
  by_cases mine : p = r.portfolio.key
  rotate_left
  · have out : p ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      rcases List.mem_cons.mp m with same | listed
      · exact mine same
      · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
        have size := facts.2 a inside
        rw [same, is.2.1] at size
        exact absurd size (by decide)
    have eq : r.committed.acctOrEmpty p = r.c.acctOrEmpty p := only p out
    refine of_subset sane is fun l' mem => ?_
    unfold sided positions at mem ⊢
    rwa [eq] at mem
  subst mine
  have same : r.dex.key = dex := facts.1.2.2.2.symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have now : (r.after.acctOrEmpty r.portfolio.key).data.size = 904 := data.2.2.trans facts.1.2.1
  have eq := Pays.committed_after ok (k := r.portfolio.key) (by rw [now]; decide)
  intro l first l' second market _
  have held : l' ∈ r.mine' := by
    have := (List.mem_filter.mp second).1
    unfold positions at this
    rw [eq] at this
    exact this
  obtain ⟨L, A, t⟩ := Proofs.PortfolioThen.table which happ
  obtain ⟨l₀, member, -, -, n⟩ := t.back held
  have before : l₀ = l := one_per_market sane is (List.mem_filter.mp first).1 member (n.id.2.1.trans market)
  subst before
  rw [show l'.rawBasis = l₀.rawBasis from n.id.2.2.2.symm, show l'.cachedMm.toNat = mm l₀ (r.m l₀) from n.mm,
    show l'.lockedMm.toNat = Proofs.PortfolioThen.lockOf r l₀ from n.lock]
  have kept : r.kept l₀ ≤ Proofs.PortfolioThen.lockOf r l₀ := Nat.le_add_right _ _
  refine Nat.le_trans ?_ kept
  have scaled : (l₀.lockedMm.toNat - (-(booked r.c l₀)).toNat) * l₀.rawBasis.toNat / l₀.rawBasis.toNat ≤
      r.left l₀ := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm l₀.rawBasis.toNat]
    exact Nat.le_refl _
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) scaled, Nat.min_le_right _ _⟩

theorem refresh_lock : LockOpStep IxOp.refreshLeg :=
  of_handler (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok dex p sane is => by
    obtain ⟨r, fine, c, pid, -, -, committed⟩ := PortfolioCalls.refresh d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← committed]
    exact portfolio_lock r (.inl rfl) fine dex p sane is

theorem liquidate_lock : LockOpStep IxOp.liquidate :=
  of_handler (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok dex p sane is => by
    obtain ⟨r, fine, c, pid, -, -, committed, close⟩ := PortfolioCalls.close d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← committed]
    exact portfolio_lock r (.inr close) fine dex p sane is

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem lockOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LockOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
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
    | exact liquidate_lock
    | exact clear_lock
    | exact of_same Untouch.windDown_same
    | exact of_same Untouch.resolve_same
    | exact claim_lock
    | exact closePortfolio_lock
    | exact of_same Untouch.claimReward_same
    | exact matcher_lock
    | exact of_same (Untouch.deposit_same .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry))
    | exact of_same (Untouch.potPayout_same .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry))
    | exact of_same Untouch.closeMarket_same

/-- 4c of the headline page, for the table as it is. -/
theorem lockStaysWithUnits_holds : LockStaysWithUnits := lockStaysWithUnits lockOpSteps

end Percolator.Core.Proofs.Lock
