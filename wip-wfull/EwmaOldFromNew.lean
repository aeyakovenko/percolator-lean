import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaLatch
import Percolator.Oracles.Audit.EwmaOracle

/-!
Not part of the tree (`lake env lean wip-wrepro/EwmaOldFromNew.lean`). The old statements about
EwmaOracle's Init and settings, about today's program, derived from the new sentences:
`ewmaOracle_init_pins_authorities`, the Init promise of `Audit/EwmaOracle` and `ewma_binding_trace`.
Not derived: that the core program's account is executable (the new Init does not check it), and
that `authority` did not sign (no sentence says it; no key signs for a program address).
`ewmaOracle_terminal_monotonic` is `SettlePriceIsFinal`, proved in the tree. The other statements
of `TypedEwmaAndOcoSpecs` are about the crank and the matcher, which do not change.
-/

set_option autoImplicit false

namespace EwmaOldFromNew

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.EwmaInit
open Percolator.Oracles.Proofs

/-- Who signed, what the accounts were, and what the market said. -/
theorem init_pins_authorities (d : Init) (ok : d.ok) :
    d.oracle.signed ∧ d.oracle.writable ∧ IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0 ∧
    d.core.key ≠ d.pid ∧ AtCanonical (seeds d.oracle.key) d.pid d.authority.key ∧
    IsRecord d.market.old d.core.key Percolator.Core.Rec.Market.size Percolator.MAGIC_MARKET ∧
    d.market.before.status = STATUS_ACTIVE ∧ d.market.before.oracleAuth = d.authority.key ∧
    (d.args.mode = MODE_AFTER_HOURS ∨ d.args.mode = MODE_TERMINAL) := by
  have a := (EwmaInit.onlyIf d ok)
  obtain ⟨decay, planned⟩ := a.plan
  obtain ⟨_, _, _, _, _, _, _, mode, _⟩ := EwmaInit.crankable _ _ _ planned
  exact ⟨a.signed.1, a.signed.2, a.fresh, a.core, a.authority, a.market, a.active, a.named, mode⟩

/-- The limits on the choices and the fee budget. -/
theorem init_limits (d : Init) (ok : d.ok) :
    ∃ decay, (initPlan d.args d.mkt).eval = .ok decay ∧ hasHandler d.args.feedKind = true ∧
      byteArrayReadU64 d.ix 5 ≤ BPS_DEN ∧ 1 ≤ d.args.maxAge ∧ d.args.maxAge ≤ 9000 ∧
      d.args.settleAge ≤ 9000 ∧ 1 ≤ d.args.horizon ∧ d.args.horizon ≤ MAX_MARK_HORIZON_SLOTS ∧
      evBudgetOkU64 d.mkt.maxMove ((d.mkt.funding >>> 32) &&& 0xFFFF) decay d.mkt.tradeFee d.args.horizon = true := by
  have a := (EwmaInit.onlyIf d ok)
  obtain ⟨decay, planned⟩ := a.plan
  obtain ⟨_, _, _, _, feed, horizon, _⟩ := EwmaInit.crankable _ _ _ planned
  obtain ⟨age, age', settle⟩ := EwmaInit.ages _ _ _ planned
  obtain ⟨_, horizon', _⟩ := EwmaInit.limits _ _ _ planned
  obtain ⟨_, _, _, _, _, budget⟩ := EwmaInit.feeBudget _ _ _ planned
  exact ⟨decay, planned, feed, a.band, age, age', settle, horizon, horizon', budget⟩

/-- What is written, and that nothing else changes. -/
theorem init_commits (d : Init) (ok : d.ok) :
    (∃ bump decay, CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump ∧
      d.oracle.after = d.record bump decay ∧ decay = (d.mkt.funding >>> 48) &&& 0xFFFF) ∧
    byteArrayReadU32 d.oracle.new.data 0 = Percolator.EwmaOracle.Rec.Oracle.marker ∧
    d.OnlyChanges [d.oracle.key] := by
  obtain ⟨⟨bump, decay, canonical, planned, after⟩, marked, _, only, _⟩ := EwmaInit.effect d ok
  obtain ⟨_, _, _, is, _⟩ := EwmaInit.feeBudget _ _ _ planned
  exact ⟨⟨bump, decay, canonical, after, is⟩, marked, only⟩

/-- `ewma_genesis`: a successful Init leaves an oracle. -/
theorem init_makes_oracle (d : Init) (ok : d.ok) :
    Percolator.Oracles.Audit.EwmaLatch.IsOracle d.pid d.oracle.key d.after := by
  have a := EwmaInit.onlyIf d ok
  obtain ⟨_, marked, data, _, _⟩ := EwmaInit.effect d ok
  obtain ⟨live, same, sized⟩ := data
  have lamports : d.oracle.new.lamports ≠ 0 := by rw [same]; exact live
  have get : d.after.accts d.oracle.key = some d.oracle.new := by
    change d.after.accts d.oracle.key = some (d.after.acctOrEmpty d.oracle.key)
    cases h : d.after.accts d.oracle.key with
    | some x => simp [Chain.acctOrEmpty, h]
    | none =>
      have : d.oracle.new.lamports = 0 := by
        change (d.after.acctOrEmpty d.oracle.key).lamports = 0
        simp only [Chain.acctOrEmpty, h]
      exact absurd this lamports
  refine ⟨d.oracle.new, get, ?_, ?_, lamports, marked⟩
  · rw [same]; exact a.fresh.2.1
  · exact sized.trans a.fresh.2.2.1

/-- `ewma_binding_trace`: over any history, the settings of an oracle stay. -/
theorem binding_trace (dep : Deployment) (entry : dep.entrypoint = Percolator.EwmaOracle.dispatch)
    (c c' : Chain) (history : List TxEntry) (key : Pubkey) (run : HistoryPath (EntryStep dep) c history c')
    (is : Percolator.Oracles.Audit.EwmaLatch.IsOracle dep.progId key c) :
    Percolator.Oracles.Audit.EwmaImmutableEq (Percolator.Oracles.Audit.readEwma (c'.acctOrEmpty key).data)
      (Percolator.Oracles.Audit.readEwma (c.acctOrEmpty key).data) := by
  obtain ⟨is', same⟩ := EwmaLatch.settingsFixed dep entry c c' history key run is
  have magic : ∀ x : Chain, Percolator.Oracles.Audit.EwmaLatch.IsOracle dep.progId key x →
      byteArrayReadU32 (x.acctOrEmpty key).data EwoOff.magic.toNat = MAGIC_EWMA_ORACLE := by
    intro x ⟨a, get, _, _, _, m⟩
    simpa [Chain.acctOrEmpty, get] using m
  have f := fun {β : Type} (g : Percolator.EwmaOracle.Rec.Oracle → β) => congrArg g same
  exact ⟨(magic c' is').trans (magic c is).symm, f (·.pdaBump), f (·.feedKind), f (·.settleFeedKind),
    f (·.flags), f (·.mode), f (·.ahBandBps), f (·.percProg), f (·.market), f (·.liveFeed),
    f (·.liveFeedOwner), f (·.liveFeedId), f (·.settleFeed), f (·.settleFeedOwner), f (·.settleFeedId),
    f (·.maxFeedAge), f (·.maxConfBps), f (·.markHorizonSlots), f (·.expirySlot), f (·.minSettlePrice),
    f (·.maxSettlePrice), f (·.settleMaxAge), f (·.settleMaxConfBps), f (·.decaySlots)⟩

end EwmaOldFromNew

#eval LeanSVM.Verify.Hygiene.auditNamespace "EwmaOldFromNew."
