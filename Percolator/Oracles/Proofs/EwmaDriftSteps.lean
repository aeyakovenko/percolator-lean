import Percolator.Core.Proofs.History
import Percolator.Oracles.Proofs.EwmaDriftInduction
import Percolator.Oracles.Proofs.EwmaHistory

/-!
# Percolator.Oracles.Proofs.EwmaDriftSteps

A step that leaves the price and the oracle's record leaves what stood (`Stays`). The oracle's own instructions are
dealt with here: Init does not touch the market, and a crank for it would date its price anew. What an instruction of
Core leaves is `CoreKept`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftSteps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Core.Audit
open Percolator.Core.Audit.Funding
open Percolator.Oracles.Audit.EwmaCrank Percolator.Oracles.Audit.EwmaDrift Percolator.Oracles.Audit.EwmaOracle
open Percolator.BufferPools.Audit.ShareValue (AnyStep Step)
open Percolator.Oracles.Proofs.EwmaDriftInduction

/-- Somebody holds something in the market. -/
def Held (m : Rec.Market) : Prop := m.holdersLong ≠ 0 ∨ m.holdersShort ≠ 0

/-- What a call leaves of a market that was there: a price of this slot, or the same price and the same sum. -/
def Kept (a b : Rec.Market) (slot : UInt64) : Prop :=
  (b.lastOracleSlot = slot ∧ a.lastOracleSlot < slot) ∨
    (b.markPrice = a.markPrice ∧ b.lastOracleSlot = a.lastOracleSlot ∧
      (Held a → stoodAt b slot.toNat = stoodAt a slot.toNat))

/-- What one instruction of Core leaves of a market that keeps its number. -/
def CoreKept (core : Deployment) (dex mkt : Pubkey) : Prop := ∀ (a b : Chain) (metas : List TxAccMeta)
  (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall),
  Reached Percolator.Core.program core a → EntryStep core a (.ours metas sg data calls) b →
  MarketOf a core.progId dex mkt → MarketOf b core.progId dex mkt →
  (marketAt b mkt).marketId = (marketAt a mkt).marketId → Kept (marketAt a mkt) (marketAt b mkt) a.slot

variable {ewma core : Deployment} {dex mkt o : Pubkey}

private theorem entry_slot {dep : Deployment} {a b : Chain} {e : TxEntry} (run : EntryStep dep a e b) :
    b.slot = a.slot := by
  cases run with
  | ours => rfl
  | other _ _ sameClock => rw [sameClock]

private theorem same_market {a b : Chain} (is : b.acctOrEmpty mkt = a.acctOrEmpty mkt) :
    marketAt b mkt = marketAt a mkt := by
  unfold marketAt
  rw [is]

/-- A crank of the oracle for this market, with the real Core, dates its price anew. -/
private theorem crank_dates (d : Crank) (ok : d.ok) (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked) :
    (marketAt d.committed d.market.key).lastOracleSlot ≠ d.market.before.lastOracleSlot := by
  obtain ⟨_, _, ⟨q, reads, -⟩, -⟩ := EwmaCrankPromises.did d ok
  obtain ⟨out, -, decided, -, priced, -⟩ := EwmaDriftReal.crank_real d ok deployed q reads
  have older : d.market.before.lastOracleSlot < d.c.slot := (EwmaCrankPlan.thePrice _ _ decided).1.1
  rw [priced]
  exact fun same => absurd (same ▸ older) (UInt64.lt_irrefl _)

/-- An instruction of the oracle leaves the market, if it leaves the slot of its price. -/
private theorem ewma_market {c b : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (isEwma : ewma.entrypoint = Percolator.EwmaOracle.dispatch)
    (apart : ewma.progId ≠ core.progId) (market : MarketOf c core.progId dex mkt)
    (run : EntryStepWhere ewma (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) b)
    (isCore : core.entrypoint = Percolator.Core.program)
    (last : (marketAt b mkt).lastOracleSlot = (marketAt c mkt).lastOracleSlot) : marketAt b mkt = marketAt c mkt := by
  rcases EwmaHistory.everyCallIsDescribed ewma c b metas sg data calls isEwma run.step with
    ⟨d, ok, pid, start, stop, -⟩ | ⟨d₀, ok₀, pid₀, start₀, stop₀, same₀⟩
  · refine same_market ?_
    rw [← stop, ← start]
    refine (EwmaInit.effect d ok).2.2.2.1 mkt fun listed => ?_
    have marker : byteArrayReadU32 (d.c.acctOrEmpty d.oracle.key).data 0 = 0 := (EwmaInit.onlyIf d ok).fresh.2.2.2
    rw [start, ← List.mem_singleton.mp listed] at marker
    exact absurd (marker.symm.trans market.2.2.1) (by decide)
  · obtain ⟨only, -, record⟩ := EwmaCrankPromises.nothingElse d₀ ok₀
    have other : mkt ≠ d₀.oracle.key := fun is => by
      have kept : (d₀.c.acctOrEmpty d₀.oracle.key).owner = d₀.pid := by
        have may := (EwmaCrankPromises.did d₀ ok₀).choose_spec.choose_spec.2.1
        exact may.2.2.2.1.2.1
      rw [start₀, ← is, pid₀] at kept
      exact apart (kept.symm.trans market.1)
    by_cases here : d₀.market.key = mkt
    · obtain ⟨sameMetas, -, sameData, -⟩ := TxEntry.ours.inj same₀
      have enough : 5 ≤ metas.length := sameMetas ▸ d₀.enough
      have opcode : 0 < data.size ∧ byteArrayRead data 0 = 1 := sameData ▸ d₀.opcode
      obtain ⟨cpi, linked, returns, post, deployed, policy, -, bounds, unlinked, done, -, after, accepted⟩ := run
      let d : Crank :=
        { c := c, pid := ewma.progId, sg := sg, ix := data, metas := metas, cpi := cpi, linked := linked,
          returns := returns, enough := enough, fits := bounds, opcode := opcode, policy := policy,
          unlinked := unlinked }
      have entryRun : Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start = .ok () post :=
        (congrFun (congrFun isEwma ACC_MEM_LO) d.start).symm.trans done
      have ok : d.ok := ⟨post, entryRun, accepted⟩
      have committed : d.committed = b := by
        unfold Attempt.committed
        rw [d.result_of_run entryRun accepted]
        exact after.symm
      have marketKey : d.market.key = mkt := by
        rw [← here]
        change (metas[1]'_).key = (d₀.metas[1]'_).key
        simp only [sameMetas]
      have coreKey : d.core.key = core.progId := by
        have may := (EwmaCrankPromises.did d ok).choose_spec.choose_spec.2.1
        have owned : (c.acctOrEmpty d.market.key).owner = d.core.key := may.2.2.2.2.2.1.2.1
        rw [marketKey] at owned
        exact owned.symm.trans market.1
      have real : Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
        rw [coreKey, ← isCore]
        exact deployed
      have dated := crank_dates d ok real
      have before : d.market.before = marketAt c mkt := by
        change marketAt c d.market.key = _
        rw [marketKey]
      rw [committed, marketKey, before] at dated
      exact absurd last dated
    · refine same_market ?_
      rw [← stop₀, ← start₀]
      refine only mkt fun listed => ?_
      rcases List.mem_cons.mp listed with is | listed
      · exact other is
      · exact here (List.mem_singleton.mp listed).symm

/-- **A step that leaves the price and the oracle's record leaves what stood.** -/
theorem stays (isEwma : ewma.entrypoint = Percolator.EwmaOracle.dispatch) (apart : ewma.progId ≠ core.progId)
    (kept : CoreKept core dex mkt) : Stays ewma core dex mkt o := by
  intro c b e reached market _ step keeps price _
  have isCore : core.entrypoint = Percolator.Core.program := reached.1
  have of_market (slot : b.slot = c.slot) (same : marketAt b mkt = marketAt c mkt) :
      stoodAt (marketAt b mkt) b.slot.toNat = stoodAt (marketAt c mkt) c.slot.toNat := by rw [slot, same]
  obtain ⟨runs, step⟩ := step
  cases step with
  | crossMarginBuffer run _ _ =>
    exact of_market (entry_slot run.step) (ewma_market isEwma apart market run isCore price.2)
  | core run _ _ _ =>
    have slot := entry_slot run
    rcases kept _ _ _ _ _ _ reached run market keeps.market keeps.same with ⟨now, older⟩ | ⟨-, -, sum⟩
    · exact absurd (now.symm.trans price.2 ▸ older) (UInt64.lt_irrefl _)
    · rw [slot]
      exact sum keeps.held
  | third _ forCore =>
    refine of_market (entry_slot forCore) ?_
    obtain ⟨-, data, -⟩ := Percolator.Core.Proofs.Never.other_data reached.2.1 forCore mkt market.1
    unfold marketAt
    rw [data]

end Percolator.Oracles.Proofs.EwmaDriftSteps
