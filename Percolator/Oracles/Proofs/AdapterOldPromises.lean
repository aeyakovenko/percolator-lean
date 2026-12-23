import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterRead

/-!
# Percolator.Oracles.Proofs.AdapterOldPromises

The adapter promises of `TypedOracleAdapterSpecs`, about today's two handlers, derived from the
sentences about the declared ones.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterOldPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

/-- `oracleAdapter_crank_respects_pin_and_auth`, the accounts: an accepted crank is for the program
and the market that the adapter names. -/
theorem crank_respects_accounts (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling crankAdapter c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
      x.key 3 = (Key.field 0 AdpOff.percProg).get x ∧ x.key 1 = (Key.field 0 AdpOff.market).get x := by
  obtain ⟨x, _, _, saw, _, _, _, prog, market, _⟩ :=
    AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds ran
  exact ⟨x, saw, prog, market⟩

/-- `oracleAdapter_crank_respects_pin_and_auth`, the pinned feed: a crank reads no feed, it uses
what was recorded, and a Pyth look counts only if the account holds the pinned feed id. -/
theorem pinned_pyth_id {l : Nat} (lim : Limits) (quote : Bool) (x : Query.Inputs (Fin 2))
    (size : PythOff.minSize ≤ UInt64.ofNat (x.acct 1).data.size)
    (pinned : byteArrayRead (x.acct 0).data 7 &&& (if quote then FLAG_PIN_QFID else FLAG_PIN_FID) ≠ 0)
    (r : Reading) (read : (pythReading (l := l) lim quote).eval x = .ok r) (ok : r.ok = true) :
    (Key.field 1 PythOff.feedId).get x =
      (if quote then (Key.field 0 AdpOff.quoteFeedId).get x else (Key.field 0 AdpOff.feedId).get x) := by
  obtain ⟨r', read', says⟩ := AdapterRead.pyth l lim quote x size
  obtain rfl : r = r' := Except.ok.inj (read.symm.trans read')
  exact (says.ok.mp ok).2.2.1 pinned

/-- `oracleAdapter_init_pins_feed_and_market`. -/
theorem init_pins_feed_and_market (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    ∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedType = byteArrayRead d.ix 2 ∧
      (d.record bump).percProg = d.core.key ∧ (d.record bump).market = d.market.key ∧
      (d.record bump).feedId = byteArrayReadPubkey d.ix 28 := by
  obtain ⟨⟨bump, _, after⟩, _⟩ := AdapterInit.effect d ok
  exact ⟨bump, after, rfl, rfl, rfl, rfl⟩

/-- `oracleAdapter_init_pythV2_rejects_zero_feedId`. -/
theorem init_pythV2_rejects_zero_feedId (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok)
    (pyth : byteArrayRead d.ix 2 = FEED_PYTH_V2) : byteArrayReadPubkey d.ix 28 ≠ default :=
  (AdapterInit.onlyIf d ok).args.pinned pyth

/-- `oracleAdapter_init_maxFeedAge_capped`. -/
theorem init_maxFeedAge_capped (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    1 ≤ byteArrayReadU64 d.ix 4 ∧ byteArrayReadU64 d.ix 4 ≤ MAX_ORACLE_STALENESS :=
  (AdapterInit.onlyIf d ok).args.age

end Percolator.Oracles.Proofs.AdapterOldPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterOldPromises."
