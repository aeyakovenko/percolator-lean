import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterCrank
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Proofs.AdapterRead

/-!
# Percolator.Oracles.Proofs.AdapterOldPromises

The adapter promises about today's two handlers, those of `TypedOracleAdapterSpecs` and the two of
`TypedCompanionFixes`, derived from the sentences about the declared ones.

`oracleAdapter_crank_respects_pin_and_auth`: `crank_respects_accounts`, `pinned_pyth_id`.
`oracleAdapter_init_pins_feed_and_market`: `init_pins_feed_and_market`.
`oracleAdapter_init_pythV2_rejects_zero_feedId`: `init_pythV2_rejects_zero_feedId`.
`oracleAdapter_init_maxFeedAge_capped`: `init_maxFeedAge_capped`.
`oracleAdapter_hybrid_ah_horizon_bounded`: `hybrid_horizon_bounded`.
`oracleAdapter_carry_preserves_base_clock`: `carry_preserves_clock`.
helper: `move_and_funding_within_step`, used only by `AdapterCrankGuardAndClamp`.
helper: `no_price_without_good_base`, used only by `AdapterCrankRejectsStaleOrBadFeed`.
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
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x := by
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
      (if quote then (Key.field 0 Rec.Adapter.quoteFeedIdOff).get x else (Key.field 0 Rec.Adapter.feedIdOff).get x) :=
          by
  obtain ⟨r', read', says⟩ := AdapterRead.pyth l lim quote x size
  obtain rfl : r = r' := Except.ok.inj (read.symm.trans read')
  exact (says.ok.mp ok).2.2.1 pinned

/-- `oracleAdapter_init_pins_feed_and_market`. -/
theorem init_pins_feed_and_market (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    byteArrayReadU32 d.adapter.new.data 0 = Percolator.Oracle.Rec.Adapter.marker ∧
    ∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedType = byteArrayRead d.ix 2 ∧
      (d.record bump).percProg = d.core.key ∧ (d.record bump).market = d.market.key ∧
      (d.record bump).feedId = byteArrayReadPubkey d.ix 28 := by
  obtain ⟨⟨bump, _, after⟩, marked, _⟩ := AdapterInit.effect d ok
  exact ⟨marked, bump, after, rfl, rfl, rfl, rfl⟩

/-- `oracleAdapter_init_pythV2_rejects_zero_feedId`. -/
theorem init_pythV2_rejects_zero_feedId (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok)
    (pyth : byteArrayRead d.ix 2 = FEED_PYTH_V2) : byteArrayReadPubkey d.ix 28 ≠ default :=
  (AdapterInit.onlyIf d ok).args.pinned pyth

/-- `oracleAdapter_init_maxFeedAge_capped`. -/
theorem init_maxFeedAge_capped (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    1 ≤ byteArrayReadU64 d.ix 4 ∧ byteArrayReadU64 d.ix 4 ≤ MAX_ORACLE_STALENESS :=
  (AdapterInit.onlyIf d ok).args.age

/-- `oracleAdapter_hybrid_ah_horizon_bounded`: after hours, a price is decided only within the
horizon of the last publication that moved the average. -/
theorem hybrid_horizon_bounded (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (fundBps : UInt64) (now : Now) (u : Update)
    (hybrid : lim.hybrid = true)
    (decided : (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) :
    now.slot - a.movedAt ≤ lim.horizon := by
  obtain ⟨_, _, source, _⟩ := AdapterCrank.source _ _ _ _ _ _ _ _ _ _ _ decided
  unfold Percolator.Oracles.Audit.AdapterCrank.Base at source
  rw [ite_eq_left hybrid] at source
  exact source.2.2.2.2

/-- `oracleAdapter_carry_preserves_base_clock`: a publication stored before moves neither the average
nor the slot the horizon is counted from. -/
theorem carry_preserves_clock (s : Side) (r : Reading) (a : Average) (alpha dev slot : UInt64)
    (carried : moves s r = false) : (average s r a alpha dev slot).movedAt = a.movedAt :=
  congrArg Average.movedAt (AdapterCrank.averageOnce s r a alpha dev slot carried)

/-- The move bound of `AdapterCrankGuardAndClamp`: an accepted crank moves the mark and charges funding by at most
`allowed` together, and charges none in an empty market. -/
theorem move_and_funding_within_step (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (fundBps : UInt64) (now : Now) (u : Update)
    (decided : (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) :
    (m.empty = true → u.fund = 0) ∧
    (m.empty = false →
      u.mark.toNat - m.mark.toNat + (m.mark.toNat - u.mark.toNat) + u.fund.toNat ≤
        Percolator.Oracles.Audit.AdapterCrank.allowed m now.slot) := by
  obtain ⟨_, target, _, stepped, _⟩ := AdapterCrank.source _ _ _ _ _ _ _ _ _ _ _ decided
  have says := AdapterCrank.crankPromises.steps _ _ _ _ _ stepped
  constructor
  · intro empty
    rw [ite_eq_left empty] at says
    rw [says]
  · intro full
    rw [ite_eq_right (by rw [full]; decide)] at says
    obtain ⟨mark, fund, _⟩ := says
    have moved_le : Percolator.Oracles.Audit.AdapterCrank.moved m target now.slot ≤
        Percolator.Oracles.Audit.AdapterCrank.allowed m now.slot := Nat.min_le_right _ _
    have fund_le : Percolator.Oracles.Audit.AdapterCrank.funding m target fundBps now.slot ≤
        Percolator.Oracles.Audit.AdapterCrank.allowed m now.slot -
          Percolator.Oracles.Audit.AdapterCrank.moved m target now.slot := by
      unfold Percolator.Oracles.Audit.AdapterCrank.funding
      split
      · exact Nat.zero_le _
      · exact Nat.min_le_right _ _
    have distance : u.mark.toNat - m.mark.toNat + (m.mark.toNat - u.mark.toNat) ≤
        Percolator.Oracles.Audit.AdapterCrank.moved m target now.slot := by
      split at mark
      · omega
      · omega
    omega

/-- `AdapterCrankRejectsStaleOrBadFeed`, the price: outside after-hours, no price is decided unless the base side
was looked at in this slot and is live, fresh, in range and narrow. -/
theorem no_price_without_good_base (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (fundBps : UInt64) (now : Now) (u : Update)
    (ordinary : lim.hybrid = false)
    (decided : (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) :
    Percolator.Oracles.Audit.AdapterCrank.Good base basePyth lim now := by
  obtain ⟨_, _, source, _⟩ := AdapterCrank.source _ _ _ _ _ _ _ _ _ _ _ decided
  unfold Percolator.Oracles.Audit.AdapterCrank.Base at source
  rw [ite_eq_right (by rw [ordinary]; decide)] at source
  exact source.1

/-- `AdapterCrankRejectsStaleOrBadFeed`, a bad publication: whatever format read it, one that is broken, or new and
not usable (old, too wide, out of range), leaves a side that no crank may take a price from. -/
theorem bad_publication_is_not_good (s : Side) (r : Reading) (wellFormed good : Prop) (id time : UInt64)
    (price conf : Nat) (says : Percolator.Oracles.Audit.AdapterRead.Says r wellFormed id time price conf good)
    (bad : ¬ wellFormed ∨ (s.seen ≤ r.id ∧ ¬ good)) (slot : UInt64) (pyth : Bool) (lim : CrankLimits) (now : Now) :
    ¬ Percolator.Oracles.Audit.AdapterCrank.Good (record s r slot) pyth lim now := by
  intro fine
  have live := fine.live
  unfold record at live
  cases ok : r.ok with
  | false => simp [ok] at live
  | true =>
    have formed := says.ok.mp ok
    rcases bad with broken | ⟨new, unusable⟩
    · exact broken formed
    have no : r.usable = false := Bool.eq_false_iff.mpr fun yes => unusable ((says.usable formed).mp yes)
    have later : ¬ r.id < s.seen := UInt64.not_lt.mpr new
    simp [ok, no, later] at live

/-- `AdapterInitAuthAndPin` and `AdapterInitRejectsBadAuthOrParams`, the rest: an Init that succeeds was signed by an
adapter never set up before, for a market of `core` that names the adapter's address, within the limits. It stores the
feed account and its owner, changes no other account and calls nothing. -/
theorem init_rest (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    d.adapter.signed ∧ IsRecord d.adapter.old d.pid Percolator.Oracle.Rec.Adapter.size 0 ∧
    IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET ∧
    d.market.before.oracleAuth = d.authority.key ∧
    byteArrayReadU64 d.ix 12 ≤ BPS_DEN ∧ byteArrayReadU64 d.ix 20 ≤ BPS_DEN ∧
    byteArrayRead d.ix 2 ≤ FEED_SWITCHBOARD ∧
    (∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedAccount = d.feed.key ∧
      (d.record bump).feedOwner = d.feed.old.owner) ∧
    d.OnlyChanges [d.adapter.key] ∧ d.calls = [] := by
  have allowed := AdapterInit.onlyIf d ok
  obtain ⟨⟨bump, _, after⟩, _, _, only, calls⟩ := AdapterInit.effect d ok
  exact ⟨allowed.signed.1, allowed.fresh, allowed.market, allowed.named, allowed.args.conf, allowed.args.funding,
    allowed.args.feed, ⟨bump, after, rfl, rfl⟩, only, calls⟩

end Percolator.Oracles.Proofs.AdapterOldPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterOldPromises."
