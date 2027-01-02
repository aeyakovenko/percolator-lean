import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Proofs.EwmaHandler
import Percolator.Oracles.Proofs.FeedBounds
import Percolator.Core.Proofs.FundingArith

/-!
# Percolator.Oracles.Proofs.EwmaCrankHandler

The handler of a crank: that it is safe for each kind, and what it finds in the accounts, in the words of
`Audit/EwmaCrank.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Proofs.EwmaHandler

def cfgSpec : AccountSpec (Fin 5) :=
  { writable := true, owner := .program, minSize := Rec.Oracle.size,
    exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }

section
variable (read : UInt64 → Query (Fin 5) 2 CrankView)

theorem safe (now : UInt64) : (crank read now).toUpdateN.Safe := by
  refine (crank read now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cfgSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [crank, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
    List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl | rfl
  all_goals
    dsimp only [cfgSpec]
    decide

end

theorem sized : Handler.WellSized updateOracleCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 9 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

theorem custom_bounded (now : UInt64) : (crank customRead now).toUpdateN.Bounded := by
  refine (crank customRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (customRead now).bounded x
  unfold customRead crankViewQ crankMarketQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.customQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem chainlink_bounded (ts now : UInt64) : (crank (chainlinkRead ts) now).toUpdateN.Bounded := by
  refine (crank (chainlinkRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (chainlinkRead ts now).bounded x
  unfold chainlinkRead crankViewQ crankMarketQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.chainlinkQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem switchboard_bounded (now : UInt64) : (crank switchboardRead now).toUpdateN.Bounded := by
  refine (crank switchboardRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (switchboardRead now).bounded x
  unfold switchboardRead crankViewQ crankMarketQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.switchboardQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem pyth_bounded (ts now : UInt64) : (crank (pythRead ts) now).toUpdateN.Bounded := by
  refine (crank (pythRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have feed : ∀ (pin : Bool) (now ts maxAge : UInt64),
      (quoteOf (l := 2) true ⟨now, ts⟩ maxAge
        (seePyth (2 : Fin 5) · pin (.field 0 Rec.Oracle.liveFeedIdOff))).bounded x :=
    fun _ _ _ _ => FeedBounds.pythQuote_bounded _ _ _ _ _ _
      (show (Query.Key.field (0 : Fin 5) Rec.Oracle.liveFeedIdOff).fits x from cfg.fits (by decide) (by decide))
  change (pythRead ts now).bounded x
  unfold pythRead crankViewQ crankMarketQ crankCfgQ crankMktQ liveFeedQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, feed]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

/-! ### One handler for the four kinds -/

def kinds : CheckedDispatch.OpcodeRows :=
  [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
   (FEED_SWITCHBOARD, crankSwitchboard)]

def readOf (kind : UInt8) (time slot : UInt64) : Query (Fin 5) 2 CrankView :=
  if kind = FEED_PYTH_V2 then pythRead time slot
  else if kind = FEED_CHAINLINK then chainlinkRead time slot
  else if kind = FEED_SWITCHBOARD then switchboardRead slot
  else customRead slot

abbrev handler (kind : UInt8) (time slot : UInt64) : Handler 1 (Fin 5) 2 CrankView CrankOut :=
  crank (readOf kind time) slot

theorem bounded (kind : UInt8) (time slot : UInt64) : (handler kind time slot).toUpdateN.Bounded := by
  have at_ (read : UInt64 → Query (Fin 5) 2 CrankView) (is : readOf kind time = read)
      (fine : (crank read slot).toUpdateN.Bounded) : (handler kind time slot).toUpdateN.Bounded := by
    unfold handler
    rw [is]
    exact fine
  by_cases p : kind = FEED_PYTH_V2
  · exact at_ (pythRead time) (funext fun _ => ite_eq_left p) (pyth_bounded _ _)
  by_cases c : kind = FEED_CHAINLINK
  · exact at_ (chainlinkRead time) (funext fun _ => (ite_eq_right p).trans (ite_eq_left c)) (chainlink_bounded _ _)
  by_cases s : kind = FEED_SWITCHBOARD
  · exact at_ switchboardRead
      (funext fun _ => (ite_eq_right p).trans ((ite_eq_right c).trans (ite_eq_left s))) (switchboard_bounded _)
  exact at_ customRead (funext fun _ => (ite_eq_right p).trans ((ite_eq_right c).trans (ite_eq_right s)))
    (custom_bounded _)

theorem kinds_are : ∀ p ∈ kinds, p.1 ≤ FEED_SWITCHBOARD ∧ Runs (handler p.1) p.2 := by
  intro p member
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨by decide, .inr ⟨crank customRead, fun _ => rfl, rfl⟩⟩
  · exact ⟨by decide, .inl rfl⟩
  · exact ⟨by decide, .inl rfl⟩
  · exact ⟨by decide, .inr ⟨crank switchboardRead, fun _ => rfl, rfl⟩⟩

theorem small {kind : UInt8} (less : kind ≤ FEED_SWITCHBOARD) : kind = FEED_CUSTOM ∨ kind = FEED_PYTH_V2 ∨
    kind = FEED_CHAINLINK ∨ kind = FEED_SWITCHBOARD := by
  revert kind
  decide

theorem listed {kind : UInt8} (less : kind ≤ FEED_SWITCHBOARD) : ∃ entry, (kind, entry) ∈ kinds := by
  rcases small less with rfl | rfl | rfl | rfl
  · exact ⟨_, .head _⟩
  · exact ⟨_, .tail _ (.head _)⟩
  · exact ⟨_, .tail _ (.tail _ (.head _))⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _)))⟩

/-! ### What the reads find -/

section
variable (d : Crank)

/-- The two records fit together. -/
def Fine : Prop :=
  let o := d.oracle.before
  let m := d.market.before
  (o.percProg, o.market, o.dex, o.marketId) = (d.core.key, d.market.key, m.dex, m.marketId)

open Percolator.Core.Proofs.FundingArith in
/-- The program's sum of every slot since the last price is `stoodAt` of the page. -/
theorem stoodAt_int (m : Percolator.Rec.Market) (slot : UInt64)
    (premium : (Core.Audit.Funding.premium m).natAbs ≤ PREM_FULL.toNat)
    (stood : (Core.Audit.Funding.stood m).natAbs ≤ MAX_STOOD.toNat) :
    ((Core.Impl.Funding.owedAt (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
      m.premiumEwma m.premiumSlot m.premiumStood m.lastOracleSlot slot).toNat : Int) - PREM_ZERO.toNat =
      Core.Audit.Funding.stoodAt m slot.toNat := by
  have z := zero_nat
  rw [show PREM_FULL.toNat = 1000000000000 by decide] at premium
  rw [show MAX_STOOD.toNat = 1000000000000000000 by decide] at stood
  have largest : Core.Audit.Funding.top m ≤ 6553500000000 := by
    have cap := cap_le m.fundingCfg
    have scale : PREM_FULL.toNat / 10000 = 100000000 := by decide
    unfold Core.Audit.Funding.top Core.Audit.Funding.capBps
    rw [scale]
    omega
  have speedMost : Core.Audit.Funding.speed m ≤ 6553500000000 := by
    unfold Core.Audit.Funding.speed
    split
    · omega
    · exact Nat.le_trans (Nat.div_le_self _ _) largest
  have since := Core.Proofs.Settle.excess_toNat m.lastOracleSlot m.premiumSlot
  have last := m.lastOracleSlot.toNat_lt
  have now := slot.toNat_lt
  have counted : (m.lastOracleSlot + Core.Impl.Settle.least (Core.Impl.Settle.excess slot m.lastOracleSlot)
      (SLOTS_PER_8H * 10)).toNat = Core.Audit.Funding.counted m slot.toNat := by
    have a : (Core.Impl.Settle.least (Core.Impl.Settle.excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10)).toNat =
        min (slot.toNat - m.lastOracleSlot.toNat) 720000 := by
      rw [Core.Proofs.Settle.least_toNat, Core.Proofs.Settle.excess_toNat, eighty_nat]
    unfold Core.Audit.Funding.counted
    rw [eighty_page, Core.Proofs.Settle.add_toNat (by omega), a]
  have len : (Core.Impl.Settle.excess (Core.Impl.Settle.excess (m.lastOracleSlot +
      Core.Impl.Settle.least (Core.Impl.Settle.excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10)) m.premiumSlot)
      (Core.Impl.Settle.excess m.lastOracleSlot m.premiumSlot)).toNat =
      Core.Audit.Funding.counted m slot.toNat - m.premiumSlot.toNat -
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) := by
    rw [Core.Proofs.Settle.excess_toNat, Core.Proofs.Settle.excess_toNat, counted, since]
    omega
  have short : Core.Audit.Funding.counted m slot.toNat - m.premiumSlot.toNat -
      (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) ≤ 720000 := by
    unfold Core.Audit.Funding.counted
    rw [eighty_page]
    omega
  have q : (Core.Impl.Funding.left (Core.Impl.Funding.sizeOf m.premiumEwma)
      (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (Core.Impl.Settle.excess m.lastOracleSlot m.premiumSlot)).toNat = Core.Audit.Funding.size m
        (max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat) := by
    rw [left_toNat, sizeOf_toNat, speed_toNat, since]
    unfold Core.Audit.Funding.size
    rw [show m.lastOracleSlot.toNat - m.premiumSlot.toNat =
      max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat by omega]
  have qMost : (Core.Impl.Funding.left (Core.Impl.Funding.sizeOf m.premiumEwma)
      (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (Core.Impl.Settle.excess m.lastOracleSlot m.premiumSlot)).toNat ≤ 1000000000000 := by
    rw [q]
    unfold Core.Audit.Funding.size
    omega
  have sum : (Core.Impl.Funding.area (Core.Impl.Funding.left (Core.Impl.Funding.sizeOf m.premiumEwma)
      (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (Core.Impl.Settle.excess m.lastOracleSlot m.premiumSlot))
      (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
      (Core.Impl.Settle.excess (Core.Impl.Settle.excess (m.lastOracleSlot +
        Core.Impl.Settle.least (Core.Impl.Settle.excess slot m.lastOracleSlot) (SLOTS_PER_8H * 10))
        m.premiumSlot) (Core.Impl.Settle.excess m.lastOracleSlot m.premiumSlot))).toNat =
      added m slot.toNat := by
    rw [area_toNat _ _ _ (by omega) (by rw [speed_toNat]; omega) (by omega), len, q, speed_toNat]
    unfold added
    dsimp only
    rw [List.range'_eq_map_range, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    unfold Core.Audit.Funding.size
    simp only [Function.comp_apply, Nat.mul_add]
    omega
  have most : added m slot.toNat ≤ 720000 * 1000000000000 := by
    refine Nat.le_trans (added_le m slot.toNat) (Nat.mul_le_mul ?_ premium)
    unfold Core.Audit.Funding.counted
    rw [eighty_page]
    omega
  have field : (m.premiumStood.toNat : Int) = PREM_ZERO.toNat + Core.Audit.Funding.stood m := by
    unfold Core.Audit.Funding.stood
    omega
  have is : Core.Audit.Funding.stoodAt m slot.toNat =
      Core.Audit.Funding.stood m + (Core.Audit.Funding.premium m).sign * added m slot.toNat := by
    unfold Core.Audit.Funding.stoodAt
    rw [owedAt_added]
    omega
  rw [is]
  unfold Core.Impl.Funding.owedAt
  dsimp only
  generalize Core.Impl.Funding.area _ _ _ = x at sum ⊢
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h
  · rw [Core.Proofs.Settle.add_toNat (by omega), Int.natCast_add, field, sum]
    by_cases zero : Core.Audit.Funding.premium m = 0
    · have : added m slot.toNat = 0 := by
        have := added_le m slot.toNat
        rw [zero] at this
        simpa using this
      simp [zero, this]
      omega
    · have : 0 < Core.Audit.Funding.premium m := by
        unfold Core.Audit.Funding.premium at zero ⊢
        omega
      rw [Int.sign_eq_one_of_pos this]
      omega
  · have : Core.Audit.Funding.premium m < 0 := by
      unfold Core.Audit.Funding.premium
      omega
    rw [Int.sign_eq_neg_one_of_neg this, Core.Proofs.Settle.sub_toNat (by omega)]
    omega

/-- The sum that the program reads is the one of the page, in a market that has room. -/
theorem stood_is (m : Percolator.Rec.Market) (slot : UInt64)
    (premium : (Core.Audit.Funding.premium m).natAbs ≤ PREM_FULL.toNat)
    (stood : (Core.Audit.Funding.stood m).natAbs ≤ MAX_STOOD.toNat) :
    UInt64.ofNat (PREM_ZERO.toNat + Core.Audit.Funding.stoodAt m slot.toNat).toNat =
      Core.Impl.Funding.owedAt (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
        m.premiumEwma m.premiumSlot m.premiumStood m.lastOracleSlot slot := by
  have h := stoodAt_int m slot premium stood
  rw [show (PREM_ZERO.toNat : Int) + Core.Audit.Funding.stoodAt m slot.toNat =
      ((Core.Impl.Funding.owedAt
        (Core.Impl.Funding.speed m.fundingCfg (Core.Impl.Funding.top m.fundingCfg m.maxMoveBps))
        m.premiumEwma m.premiumSlot m.premiumStood m.lastOracleSlot slot).toNat : Int) by omega,
    Int.toNat_natCast, UInt64.ofNat_toNat]

/-- The program's two checks of the size are `Room`. -/
theorem room_iff (m : Percolator.Rec.Market) :
    (Core.Impl.Funding.sizeOf m.premiumEwma <= PREM_FULL &&
      Core.Impl.Funding.sizeOf m.premiumStood <= MAX_STOOD) = true ↔
    (Core.Audit.Funding.premium m).natAbs ≤ PREM_FULL.toNat ∧
      (Core.Audit.Funding.stood m).natAbs ≤ MAX_STOOD.toNat := by
  have written : (Core.Impl.Funding.sizeOf m.premiumStood).toNat = (Core.Audit.Funding.stood m).natAbs :=
    Core.Proofs.FundingArith.sizeOf_toNat { m with premiumEwma := m.premiumStood }
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
    Core.Proofs.FundingArith.sizeOf_toNat, written]

/-- The view of a crank for which the feed says `q`. -/
def viewOf (q : Quote) : CrankView := ⟨(d.facts q).cfg, (d.facts q).mkt, q⟩

theorem view_iff {quote : CrankCfg → Query (Fin 5) 2 Quote} {v : CrankView} :
    (crankViewQ d.c.slot quote).eval d.inputs = .ok v ↔ Fine d ∧ d.Room ∧
      ∃ q, (quote (d.facts ⟨false, 0, 0⟩).cfg).eval d.inputs = .ok q ∧ v = viewOf d q := by
  unfold crankViewQ crankMarketQ crankCfgQ crankMktQ Fine Crank.Room
  constructor
  · intro h
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
    obtain ⟨⟨h2, h3, hd, hm⟩, mk, ⟨small, rfl⟩, q, hq, rfl⟩ := h
    have room := (room_iff d.market.before).mp small
    exact ⟨Prod.ext (of_decide_eq_true h2).symm (Prod.ext (of_decide_eq_true h3).symm
      (Prod.ext (of_decide_eq_true hd).symm hm.symm)), room, q, hq, by
        unfold viewOf Crank.facts
        dsimp only
        rw [stood_is _ _ room.1 room.2]
        rfl⟩
  · rintro ⟨same, room, q, hq, rfl⟩
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
    exact ⟨⟨decide_eq_true (congrArg (·.1) same).symm, decide_eq_true (congrArg (·.2.1) same).symm,
      decide_eq_true (congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm⟩,
      _, ⟨(room_iff d.market.before).mpr room, rfl⟩, q, hq, by
      unfold viewOf Crank.facts
      dsimp only
      rw [stood_is _ _ room.1 room.2]
      rfl⟩

theorem feed_iff {kind : UInt8} : (liveFeedQ (l := 2) kind).eval d.inputs = .ok () ↔
    (d.oracle.before.feedKind, d.oracle.before.liveFeed, d.oracle.before.liveFeedOwner) =
      (kind, d.feed.key, d.feed.old.owner) := by
  unfold liveFeedQ
  constructor
  · intro h
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
    exact Prod.ext h.1 (Prod.ext (of_decide_eq_true h.2.1).symm (of_decide_eq_true h.2.2).symm)
  · intro same
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
    exact ⟨congrArg (·.1) same, decide_eq_true (congrArg (·.2.1) same).symm,
      decide_eq_true (congrArg (·.2.2) same).symm⟩

theorem live_iff {see : Now → Query (Fin 5) 2 Seen} {q : Quote} {now : Now}
    (same : (reader d.kind 2 (.field 0 Rec.Oracle.liveFeedIdOff) ⟨d.c.slot, d.c.unixTimestamp⟩).eval d.inputs =
      (see now).eval d.inputs)
    (time : ∀ s, Judged (countsSeconds d.kind) now d.oracle.before.maxFeedAge s q ↔
      Judged (countsSeconds d.kind) ⟨d.c.slot, d.c.unixTimestamp⟩ d.oracle.before.maxFeedAge s q) :
    (do
      liveFeedQ d.kind
      quoteOf (countsSeconds d.kind) now d.oracle.before.maxFeedAge see : Query (Fin 5) 2 Quote).eval d.inputs =
        .ok q ↔ d.Reads q := by
  unfold Crank.Reads
  simp only [Query.query_bind, quote_iff, time, same]
  exact ⟨fun ⟨_, feed, says⟩ => ⟨(feed_iff d).mp feed, says⟩, fun ⟨feed, says⟩ => ⟨(), (feed_iff d).mpr feed, says⟩⟩

theorem read_iff {v : CrankView} (less : d.kind ≤ FEED_SWITCHBOARD) :
    (handler d.kind d.c.unixTimestamp d.c.slot).read.eval d.inputs = .ok v ↔ Fine d ∧ d.Room ∧
      ∃ q, d.Reads q ∧ v = viewOf d q := by
  change (readOf d.kind d.c.unixTimestamp d.c.slot).eval d.inputs = .ok v ↔ _
  unfold readOf
  rcases small less with is | is | is | is
  · rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_right (other is)]
    refine (view_iff d).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
      and_congr_left fun _ => ?_)
    have h := live_iff d (see := seeCustom (2 : Fin 5)) (q := q) (now := ⟨d.c.slot, 0⟩) (by
        unfold reader
        rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_right (other is)]
        rfl) (by
        rw [is]
        exact fun _ => Iff.rfl)
    refine Iff.trans ?_ h
    rw [is]
    exact Iff.rfl
  · rw [ite_eq_left is]
    refine (view_iff d).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
      and_congr_left fun _ => ?_)
    have h := live_iff d (q := q) (now := ⟨d.c.slot, d.c.unixTimestamp⟩)
      (see := (seePyth (2 : Fin 5) · true (.field 0 Rec.Oracle.liveFeedIdOff))) (by
        unfold reader
        rw [ite_eq_left is]) (fun _ => Iff.rfl)
    refine Iff.trans ?_ h
    rw [is]
    exact Iff.rfl
  · rw [ite_eq_right (other is), ite_eq_left is]
    refine (view_iff d).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
      and_congr_left fun _ => ?_)
    have h := live_iff d (see := seeChainlink (2 : Fin 5)) (q := q) (now := ⟨d.c.slot, d.c.unixTimestamp⟩) (by
        unfold reader
        rw [ite_eq_right (other is), ite_eq_left is]) (fun _ => Iff.rfl)
    refine Iff.trans ?_ h
    rw [is]
    exact Iff.rfl
  · rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_left is]
    refine (view_iff d).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
      and_congr_left fun _ => ?_)
    have h := live_iff d (see := seeSwitchboard (2 : Fin 5)) (q := q) (now := ⟨d.c.slot, 0⟩) (by
        unfold reader
        rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_left is]
        rfl) (by
        rw [is]
        exact fun _ => Iff.rfl)
    refine Iff.trans ?_ h
    rw [is]
    exact Iff.rfl
end

end Percolator.Oracles.Proofs.EwmaCrankHandler
