import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterCrank

/-! The two crank rows of the deleted `Oracles/Audit/OracleAdapter`, joined to a successful run.

- AdapterCrankGuardAndClamp: cranked_bounds (with `AdapterCrankProgram.Cranked`, `AdapterCrank.PriceSource`,
  `Steps`)
- AdapterCrankRejectsStaleOrBadFeed: cranked_good_base (and `AdapterCrankProgram.CrankUsesRecord`: a crank uses what a
  record stored; `bad_publication_is_not_good` of wip-wdead/derive/OldAdapter.lean: a bad publication leaves a side
  no crank may use)

Differences:
moved: a crank reads no feed and leaves the adapter as it was. The feed account, its owner and the pinned feed id are
  checked by the record (`AdapterRecordProgram.Allowed`, `pinned_pyth_id` of that file), and the average is
  moved by the record (`AdapterCrank.AverageRule`).
weaker: the old sentence said that the oracle account of the call is this adapter's program address. No page says it
  now: `Cranked` says that account 2 is marked as signer. Core accepts only the market's oracle authority.
better: the bound on the move holds for every old price (the old one asked for no overflow and a price of at least 1).
-/
set_option autoImplicit false

namespace WmainOldAdapterCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator
  Percolator.Oracle Percolator.OracleAdapter Percolator.Oracles.Audit.AdapterCrank
  Percolator.Oracles.Audit.AdapterCrankProgram Percolator.Oracles.Audit.AdapterRecordProgram
open Percolator.Oracles.Proofs

/- Copied from wip-wdead/derive/OldAdapter.lean (a derivation file cannot import another). -/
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

/-- The market words that `decision` reads. -/
def market (mkt : ByteArray) : CrankMarket :=
  ⟨wordAt mkt Percolator.Rec.Market.markPriceOff, wordAt mkt Percolator.Rec.Market.maxMoveBpsOff,
      wordAt mkt Percolator.Rec.Market.fundingCfgOff, wordAt mkt Percolator.Rec.Market.lastOracleSlotOff,
    wordAt mkt Percolator.Rec.Market.oiLongOff == 0 && wordAt mkt Percolator.Rec.Market.oiShortOff == 0 &&
      wordAt mkt Percolator.Rec.Market.rawBasisLongOff == 0 &&
      wordAt mkt Percolator.Rec.Market.rawBasisShortOff == 0⟩

/-- What a decided price is, for the market words `m`: an empty market takes the price of the feed at once; otherwise
move and funding together stay within the market's step, and the mark goes towards the price, not past it. -/
def Bounded (m : CrankMarket) (target slot : UInt64) (u : Update) : Prop :=
  (m.empty = true → u.mark = target ∧ u.fund = 0) ∧
  (m.empty = false →
    u.mark.toNat - m.mark.toNat + (m.mark.toNat - u.mark.toNat) + u.fund.toNat ≤ allowed m slot ∧
    (m.mark ≤ target → m.mark.toNat ≤ u.mark.toNat ∧ u.mark.toNat ≤ target.toNat) ∧
    (target ≤ m.mark → target.toNat ≤ u.mark.toNat ∧ u.mark.toNat ≤ m.mark.toNat))

theorem step_bounded (m : CrankMarket) (target fundBps slot : UInt64) (u : Update)
    (stepped : (step m target fundBps slot).eval = .ok u) : Bounded m target slot u := by
  have says := Percolator.Oracles.Proofs.AdapterCrank.crankPromises.steps _ _ _ _ _ stepped
  constructor
  · intro empty
    rw [ite_eq_left empty] at says
    subst says
    exact ⟨rfl, rfl⟩
  · intro full
    rw [ite_eq_right (by rw [full]; decide)] at says
    obtain ⟨mark, fund, _⟩ := says
    have near : moved m target slot ≤ target.toNat - m.mark.toNat + (m.mark.toNat - target.toNat) :=
      Nat.min_le_left _ _
    have within : moved m target slot ≤ allowed m slot := Nat.min_le_right _ _
    have rest : funding m target fundBps slot ≤ allowed m slot - moved m target slot := by
      unfold funding
      split
      · exact Nat.zero_le _
      · exact Nat.min_le_right _ _
    split at mark
    · rename_i up
      have up' := UInt64.le_iff_toNat_le.mp up
      refine ⟨by omega, fun _ => by omega, fun down => ?_⟩
      have down' := UInt64.le_iff_toNat_le.mp down
      omega
    · rename_i up
      have below : target.toNat < m.mark.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr up
        omega
      exact ⟨by omega, fun h => absurd h up, fun _ => by omega⟩

/-- `AdapterCrankGuardAndClamp`, the call: a successful crank made one `UpdateOracle` call, to the program that the
adapter names, with the market writable and account 2 signing; its price comes from the two recorded sides as
`Base` says, and it is bounded as `Bounded` says. Only the market can change. -/
theorem cranked_bounds (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling crankAdapter c ms sg ix pid c' calls) :
    ∃ (x : Query.Inputs (Fin 4)) (u : Update) (made : CpiCall) (target : UInt64),
      Saw x c ms sg ix pid ∧ calls = [made] ∧
      made.Is (x.key 3) [(x.key 1, true, false), (x.key 2, false, true)]
        (IxBytes.u8 IxOp.updateOracle
          (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes ∧
      WroteBut c c' pid [] [x.key 1] ∧
      0 < target.toNat ∧ target ≤ MAX_PRICE ∧
      Bounded (market (x.acct 1).data) target c.slot u := by
  obtain ⟨x, u, made, saw, _, _, _, _, _, _, _, _, _, decided, one, is, wrote⟩ :=
    Percolator.Oracles.Proofs.AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds ran
  unfold decision at decided
  obtain ⟨_, target, _, stepped, positive, atMost, _⟩ :=
    Percolator.Oracles.Proofs.AdapterCrank.source _ _ _ _ _ _ _ _ _ _ _ decided
  exact ⟨x, u, made, target, saw, one, is, wrote, positive, atMost, step_bounded _ _ _ _ _ stepped⟩

/-- `AdapterCrankRejectsStaleOrBadFeed`: outside after-hours, a successful crank had a base side that was looked at
in this slot and was live, fresh, in range and narrow. -/
theorem cranked_good_base (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling crankAdapter c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
      let d := (x.acct 0).data
      byteArrayRead d Rec.Adapter.flagsOff.toNat &&& FLAG_HYBRID_AH = 0 →
        Good (sideOf d Rec.Adapter.baseSeenOff) (byteArrayRead d Rec.Adapter.feedTypeOff.toNat == FEED_PYTH_V2)
          ⟨wordAt d Rec.Adapter.maxFeedAgeOff, wordAt d Rec.Adapter.maxConfBpsOff,
            wordAt d Rec.Adapter.ewmaAlphaBpsOff != 0 || false, false,
            wordAt (x.acct 1).data Percolator.Rec.Market.maxStalenessOff⟩
          ⟨c.slot, c.unixTimestamp⟩ := by
  obtain ⟨x, u, _, saw, _, _, _, _, _, _, _, _, _, decided, _⟩ :=
    Percolator.Oracles.Proofs.AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds ran
  refine ⟨x, saw, fun ordinary => ?_⟩
  unfold decision at decided
  simp only [ordinary, bne_self_eq_false] at decided
  exact no_price_without_good_base
    _ _ _ _ _ _ _ _ _ _ _ rfl decided

#print axioms cranked_bounds
#print axioms cranked_good_base
end WmainOldAdapterCrank
