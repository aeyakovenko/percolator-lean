import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.TradeDone
import Percolator.Core.Proofs.TakeoverDone

/-!
# A finished market stays finished, step by step (never page, 2f)

A resolved market that owes no gain has no position: one on a side is never in a resolved market, and one without a
side is an unpaid gain. So a call either does not write the market, or writes only its buffers.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Finished

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never

/-- A finished market that is still a market owes no gain and has no reward waiting. -/
def Quiet (c c' : Chain) (pid k : Pubkey) : Prop := ∀ dex, MarketOf c pid dex k → Finished (marketAt c k) →
  ∀ x, MarketOf c' pid x k → (marketAt c' k).totalPosPnl = 0 ∧ (marketAt c' k).rewardAccrued = 0

/-- What a row of the table owes this sentence. -/
def FinishedOpStep (op : UInt8) : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (data : ByteArray)
    (calls : List CpiCall), Reached Percolator.Core.program dep c → Never.Numbered c dep.progId →
    (∀ dex, Sane c dep.progId dex) → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
    ∀ k, Quiet c c' dep.progId k

/-- About the handler's own attempts, and about the end of the transaction. -/
theorem of_attempts {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → (∀ dex, Sane d.committed d.pid dex) →
      ∀ k, Quiet d.c d.committed d.pid k) : FinishedOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane byte step => by
    have after := (Never.saneOpStep_all op dep c c' metas sg data calls reached numbered sane byte step).2
    exact Never.of_handler routed (Q := fun a b => a = c → (∀ dex, Sane b dep.progId dex) →
        ∀ k, Quiet a b dep.progId k) reached byte step (fun d ok pid _ same saneAfter => by
          rw [← pid] at saneAfter ⊢
          exact each d ok (fun x => by rw [pid, same]; exact sane x) saneAfter) rfl after

/-- About the chain right after the instruction: a market that is still one at the end has its lamports, so the end
    of the transaction keeps it. -/
theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → ∀ k, Quiet d.c d.after d.pid k) :
    FinishedOpStep op :=
  of_attempts routed fun d ok sane saneAfter k dex is done x now => by
    have lives : (d.committed.acctOrEmpty k).lamports ≠ 0 := (saneAfter x).2.2.2 k (.inr (.inl now))
    have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_acct ok (.inl lives)
    have there : MarketOf d.after d.pid x k := by
      unfold MarketOf Audit.marketAt at now ⊢
      rw [eq]
      exact now
    have quiet := each d ok sane k dex is done x there
    unfold Audit.marketAt at quiet ⊢
    rwa [eq] at quiet

/-- **No position is in a finished market.** -/
theorem unheld {c : Chain} {pid x p k : Pubkey} (sane : ∀ d, Sane c pid d)
    (done : Finished (marketAt c k)) (is : PortfolioOf c pid x p) {l : Rec.Leg} (inside : l ∈ positions c p) :
    l.market ≠ k := by
  intro at_
  have facts := ((sane x).2.1 p is).2.2.2 l inside
  have mine : MarketOf c pid x k := at_ ▸ facts.1
  have flat : l.side = SIDE_FLAT := Classical.byContradiction fun open_ =>
    facts.2.2.2.2.2.2.1 open_ (at_ ▸ done.1)
  have gain : 0 < l.posPnl := facts.2.2.1.resolve_left fun h => h flat
  have sum := ((sane x).1 [p] (by simp) (fun q m => List.mem_singleton.mp m ▸ is) k mine).2.2.2.2.1
  have part : l.posPnl.toNat ≤ heldIn c [p] k (·.posPnl.toNat) := by
    unfold heldIn
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Proofs.PortfolioMoney.le_sum (f := fun l : Rec.Leg => l.posPnl.toNat)
      (List.mem_filter.mpr ⟨inside, decide_eq_true at_⟩)
  have none_ : (marketAt c k).totalPosPnl.toNat = 0 := by
    rw [done.2.1]
    rfl
  have some : 0 < l.posPnl.toNat := UInt64.lt_iff_toNat_lt.mp gain
  omega

/-- The data and the owner are what they were. -/
theorem Quiet.same {c c' : Chain} {pid k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Quiet c c' pid k := by
  intro dex _ done x _
  have view : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  rw [view]
  exact done.2

/-- No market afterwards. -/
theorem Quiet.gone {c c' : Chain} {pid k : Pubkey} (after : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat) :
    Quiet c c' pid k := fun _ _ _ _ is => absurd is.2.1 after

/-- No market before. -/
theorem Quiet.fresh {c c' : Chain} {pid k : Pubkey} (none_ : ∀ dex, ¬ MarketOf c pid dex k) : Quiet c c' pid k :=
  fun dex is => absurd is (none_ dex)

/-- A market that was not resolved. -/
theorem Quiet.open_ {c c' : Chain} {pid k : Pubkey} (status : (marketAt c k).status ≠ STATUS_RESOLVED) :
    Quiet c c' pid k := fun _ _ done => absurd done.1 status

/-- The gains and the rewards of the market are what they were. -/
theorem Quiet.kept {c c' : Chain} {pid k : Pubkey}
    (gains : (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl)
    (rewards : (marketAt c' k).rewardAccrued = (marketAt c k).rewardAccrued) : Quiet c c' pid k :=
  fun _ _ done _ _ => ⟨gains.trans done.2.1, rewards.trans done.2.2⟩

theorem of_keys {c c' : Chain} {pid : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : ∀ k ∈ keys, Quiet c c' pid k) :
    ∀ k, Quiet c c' pid k := fun k => by
  by_cases mine : k ∈ keys
  · exact each k mine
  · exact .same (by rw [rest k mine])

/-! ### The trades and the takeover -/

private theorem size : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

open Percolator.Core.Audit.TradeText in
open Percolator.Core.Proofs.TradeDone (Done) in
/-- **Op 11 and 23.** A market that is traded is active or winds down. -/
theorem trade {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (k : Pubkey) :
    Quiet d.before d.after d.pid k := by
  obtain ⟨_, _, _, _, _, -, -, -, written⟩ := done.calculation
  by_cases one : k = d.a ∨ k = d.b
  · rcases one with rfl | rfl
    · exact .gone ((written.first.account.2.2.1.trans done.records.1.2.1) ▸ size)
    · exact .gone ((written.second.account.2.2.1.trans done.records.2.2.1) ▸ size)
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    refine .open_ fun resolved => ?_
    rcases (done.header f mem).market.2 with h | h
    all_goals exact absurd (h.symm.trans resolved) (by decide)
  by_cases theirs : k ∈ matcher
  · obtain ⟨before, -⟩ := written.stranger k theirs
    exact .fresh fun _ is => before is.1
  exact .same (by rw [written.only k (by simp_all)])

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) : ∀ k, Quiet h.before h.after h.pid k := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, loser, taker, rest⟩ := done.calculation
  obtain ⟨isLoser, isTaker, -⟩ := done.records
  refine of_keys [h.market, h.loser, h.taker] rest fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · refine .open_ fun resolved => ?_
    exact absurd (done.active.1.symm.trans resolved) (by decide)
  · exact .gone ((loser.account.2.2.1.trans isLoser.2.1) ▸ size)
  · exact .gone ((taker.account.2.2.1.trans isTaker.2.1) ▸ size)

end Percolator.Core.Proofs.Finished
