import Percolator.Oracles.Proofs.EwmaDriftCrank
import Percolator.Oracles.Proofs.EwmaDriftReal

/-!
# Percolator.Oracles.Proofs.EwmaDriftInduction

The drift over a whole history, from two facts about Core: what every state that it reached says of a market
(`Bounds`), and that a step which leaves the price leaves the sum (`Stays`).
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftInduction
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Core.Audit
open Percolator.Core.Audit.Funding
open Percolator.Oracles.Audit.EwmaCrank Percolator.Oracles.Audit.EwmaDrift Percolator.Oracles.Audit.EwmaOracle
open Percolator.BufferPools.Audit.ShareValue (AnyStep Step CoreRuns)

/-- A market of a state that Core reached has lamports, and neither of its two slots is in the future. -/
def Bounds (core : Deployment) (dex mkt : Pubkey) : Prop := ∀ c : Chain,
  Reached Percolator.Core.program core c → MarketOf c core.progId dex mkt →
    (c.acctOrEmpty mkt).lamports ≠ 0 ∧ (marketAt c mkt).lastOracleSlot.toNat ≤ c.slot.toNat ∧
      (marketAt c mkt).premiumSlot.toNat ≤ c.slot.toNat

/-- A step that leaves the price and the oracle's record leaves what stood. -/
def Stays (ewma core : Deployment) (dex mkt o : Pubkey) : Prop := ∀ (c b : Chain) (e : TxEntry),
  Reached Percolator.Core.program core c → MarketOf c core.progId dex mkt → IsOracle c ewma.progId o →
  AnyStep ewma core c e b → Keeps core dex mkt o ewma c b →
  (marketAt b mkt).markPrice = (marketAt c mkt).markPrice ∧
    (marketAt b mkt).lastOracleSlot = (marketAt c mkt).lastOracleSlot →
  oracleAt b o = oracleAt c o →
  stoodAt (marketAt b mkt) b.slot.toNat = stoodAt (marketAt c mkt) c.slot.toNat

variable {ewma core : Deployment} {dex mkt o : Pubkey}

private theorem append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

private theorem then_ {a b : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program core a)
    (path : HistoryPath (EntryStep core) a es b) : Reached Percolator.Core.program core b := by
  obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, append before path⟩

private theorem core_path {c c' : Chain} {runs : List Percolator.BufferPools.Audit.ShareValue.CoreRun}
    (path : CoreRuns core c runs c') : ∃ es, HistoryPath (EntryStep core) c es c' := by
  induction path with
  | nil c => exact ⟨[], .nil c⟩
  | core run _ ih =>
    obtain ⟨es, rest⟩ := ih
    exact ⟨_, .entry run rest⟩
  | other run _ ih =>
    obtain ⟨es, rest⟩ := ih
    exact ⟨_, .entry run rest⟩

private theorem reached_step {c b : Chain} {e : TxEntry} (reached : Reached Percolator.Core.program core c)
    (step : AnyStep ewma core c e b) : Reached Percolator.Core.program core b := by
  obtain ⟨runs, step⟩ := step
  have forCore : ∃ es, HistoryPath (EntryStep core) c es b := by
    cases step with
    | crossMarginBuffer _ forCore _ => exact core_path forCore
    | core run _ _ _ => exact ⟨_, .entry run (.nil _)⟩
    | third _ forCore => exact ⟨_, .entry forCore (.nil _)⟩
  obtain ⟨es, path⟩ := forCore
  exact then_ reached path

private theorem moved_reap {c : Chain} (market : (c.acctOrEmpty mkt).lamports ≠ 0)
    (oracle : (c.acctOrEmpty o).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty mkt = c.acctOrEmpty mkt ∧
      (reapZeroLamportAccounts c).acctOrEmpty o = c.acctOrEmpty o := by
  have kept (k : Pubkey) (some_ : (c.acctOrEmpty k).lamports ≠ 0) :
      (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
    unfold Chain.acctOrEmpty reapZeroLamportAccounts at *
    cases is : c.accts k with
    | none => simp [is]
    | some a =>
      rw [is] at some_
      simp only [is]
      rw [ite_eq_right (by simpa using some_)]
  exact ⟨kept mkt market, kept o oracle⟩

private theorem crank_keeps_total {c : Chain} (d : Crank) (q : Quote) (ran : d.ok) (start : d.c = c)
    (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked) (reads : d.Reads q)
    (down : ¬ (d.facts q).Good) (uncut : (d.facts q).Uncut) :
    Percolator.Oracles.Audit.EwmaDrift.moved d.committed d.market.key d.oracle.key =
      Percolator.Oracles.Audit.EwmaDrift.moved c d.market.key d.oracle.key := by
  obtain ⟨out, room, decided, mark, priced, fresh, horizon, rem⟩ :=
    EwmaDriftReal.crank_real d ran deployed q reads
  have slot : d.committed.slot = d.c.slot := by
    obtain ⟨post, run, accepted⟩ := ran
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
    rfl
  rw [← start]
  exact EwmaDriftCrank.moved_crank d q room decided down uncut mark priced fresh slot horizon rem

/-- **The drift is the premium that stood**, from the two facts about Core. -/
theorem drift (bounds : Bounds core dex mkt) (stays : Stays ewma core dex mkt o) {c c' : Chain} {es : List TxEntry}
    {total : Int} (history : Drifts ewma core dex mkt o c es c' total)
    (reached : Reached Percolator.Core.program core c) (market : MarketOf c core.progId dex mkt)
    (oracle : IsOracle c ewma.progId o) :
    Percolator.Oracles.Audit.EwmaDrift.moved c' mkt o =
      Percolator.Oracles.Audit.EwmaDrift.moved c mkt o + total := by
  induction history with
  | nil c => omega
  | @quiet c b c' e es total step keeps price record rest ih =>
    rw [ih (reached_step reached step) keeps.market keeps.oracle]
    have sum := stays c b e reached market oracle step keeps price record
    have same : Percolator.Oracles.Audit.EwmaDrift.moved b mkt o =
        Percolator.Oracles.Audit.EwmaDrift.moved c mkt o := by
      unfold Percolator.Oracles.Audit.EwmaDrift.moved
      dsimp only
      rw [record, price.1, sum]
    rw [same]
  | @crank c c' es total d q ran deployed named step ours keeps down uncut rest ih =>
    rw [ih (reached_step reached step) keeps.market keeps.oracle]
    have program : core.entrypoint = Percolator.Core.program := reached.1
    rw [program] at deployed
    obtain ⟨rfl, rfl⟩ := ours
    rw [crank_keeps_total d q ran.1 ran.2.2.1 deployed down.1 down.2 uncut]
  | @reap c c' es total rest ih =>
    obtain ⟨live, -⟩ := bounds c reached market
    obtain ⟨sameM, sameO⟩ := moved_reap live oracle.1
    have after : Reached Percolator.Core.program core (reapZeroLamportAccounts c) :=
      then_ reached (.reap (.nil _))
    have stillM : MarketOf (reapZeroLamportAccounts c) core.progId dex mkt := by
      unfold MarketOf marketAt
      rw [sameM]
      exact market
    have stillO : IsOracle (reapZeroLamportAccounts c) ewma.progId o := by
      unfold IsOracle
      rw [sameO]
      exact oracle
    rw [ih after stillM stillO]
    have same : Percolator.Oracles.Audit.EwmaDrift.moved (reapZeroLamportAccounts c) mkt o =
        Percolator.Oracles.Audit.EwmaDrift.moved c mkt o := by
      unfold Percolator.Oracles.Audit.EwmaDrift.moved marketAt oracleAt
      rw [sameM, sameO]
      rfl
    rw [same]
  | @time c b c' es total slot accts rest ih =>
    have same : ∀ k, b.acctOrEmpty k = c.acctOrEmpty k := fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]
    have after : Reached Percolator.Core.program core b := then_ reached (.time slot accts (.nil _))
    have stillM : MarketOf b core.progId dex mkt := by
      unfold MarketOf marketAt
      rw [same]
      exact market
    have stillO : IsOracle b ewma.progId o := by
      unfold IsOracle
      rw [same]
      exact oracle
    obtain ⟨-, priced, set_⟩ := bounds c reached market
    rw [ih after stillM stillO, EwmaDriftTime.moved_time slot accts priced set_]
    omega

end Percolator.Oracles.Proofs.EwmaDriftInduction
