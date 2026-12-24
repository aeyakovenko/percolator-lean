import Percolator.Oracles.Proofs.EwmaHandler
import Percolator.Oracles.Proofs.FeedBounds

/-!
# Percolator.Oracles.Proofs.EwmaSettleHandler

The handler of a settlement: that it is safe for each format of feed, and what it finds in the accounts, in the words of
`Audit/EwmaSettle.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaSettleHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaSettle
open Percolator.Oracles.Audit.EwmaCrank (Judged reader)
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Proofs.EwmaHandler

variable {read : UInt64 → Query (Fin 4) 2 SettleView}

def cfgSpec : AccountSpec (Fin 4) :=
  { writable := true, owner := .program, minSize := Rec.Oracle.size,
    exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }

theorem safe (now : UInt64) : (settle read now).toUpdateN.Safe := by
  refine (settle read now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cfgSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [settle, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
    List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl
  all_goals
    dsimp only [cfgSpec]
    decide

theorem custom_bounded (now : UInt64) : (settle (settleCustomRead) now).toUpdateN.Bounded := by
  refine (settle (settleCustomRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleCustomRead now).bounded x
  unfold settleCustomRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.customQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem chainlink_bounded (now : UInt64) : (settle (settleChainlinkRead) now).toUpdateN.Bounded := by
  refine (settle (settleChainlinkRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleChainlinkRead now).bounded x
  unfold settleChainlinkRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.chainlinkQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
theorem switchboard_bounded (now : UInt64) : (settle (settleSwitchboardRead) now).toUpdateN.Bounded := by
  refine (settle (settleSwitchboardRead) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settleSwitchboardRead now).bounded x
  unfold settleSwitchboardRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, FeedBounds.switchboardQuote_bounded]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem pyth_bounded (ts now : UInt64) : (settle (settlePythRead ts) now).toUpdateN.Bounded := by
  refine (settle (settlePythRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have feed : ∀ (pin : Bool) (now ts maxAge : UInt64),
      (quoteOf (l := 2) true ⟨now, ts⟩ maxAge
        (seePyth (2 : Fin 4) · pin (.field 0 Rec.Oracle.settleFeedIdOff))).bounded x :=
    fun _ _ _ _ => FeedBounds.pythQuote_bounded _ _ _ _ _ _
      (show (Query.Key.field (0 : Fin 4) Rec.Oracle.settleFeedIdOff).fits x from cfg.fits (by decide) (by decide))
  change (settlePythRead ts now).bounded x
  unfold settlePythRead settleStateQ settleFeedQ settleTailQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16, feed]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
    | exact Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (FeedBounds.pythQuote_long x 2 (by assumption)))

/-! ### One handler for the four formats -/

def kinds : CheckedDispatch.OpcodeRows :=
  [(FEED_CUSTOM, settleCustom), (FEED_PYTH_V2, settlePyth), (FEED_CHAINLINK, settleChainlink),
   (FEED_SWITCHBOARD, settleSwitchboard)]

def readOf (format : UInt8) (time slot : UInt64) : Query (Fin 4) 2 SettleView :=
  if format = FEED_PYTH_V2 then settlePythRead time slot
  else if format = FEED_CHAINLINK then settleChainlinkRead slot
  else if format = FEED_SWITCHBOARD then settleSwitchboardRead slot
  else settleCustomRead slot

abbrev handler (format : UInt8) (time slot : UInt64) : Handler 1 (Fin 4) 2 SettleView Bool :=
  settle (readOf format time) slot

theorem bounded (format : UInt8) (time slot : UInt64) : (handler format time slot).toUpdateN.Bounded := by
  have at_ (read : UInt64 → Query (Fin 4) 2 SettleView) (is : readOf format time = read)
      (fine : (settle read slot).toUpdateN.Bounded) : (handler format time slot).toUpdateN.Bounded := by
    unfold handler
    rw [is]
    exact fine
  by_cases p : format = FEED_PYTH_V2
  · exact at_ (settlePythRead time) (funext fun _ => ite_eq_left p) (pyth_bounded _ _)
  by_cases c : format = FEED_CHAINLINK
  · exact at_ settleChainlinkRead (funext fun _ => (ite_eq_right p).trans (ite_eq_left c)) (chainlink_bounded _)
  by_cases s : format = FEED_SWITCHBOARD
  · exact at_ settleSwitchboardRead
      (funext fun _ => (ite_eq_right p).trans ((ite_eq_right c).trans (ite_eq_left s))) (switchboard_bounded _)
  · exact at_ settleCustomRead (funext fun _ => (ite_eq_right p).trans ((ite_eq_right c).trans (ite_eq_right s)))
      (custom_bounded _)

theorem kinds_are : ∀ p ∈ kinds, p.1 < 4 ∧ Runs (handler p.1) p.2 := by
  intro p member
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨by decide, .inr ⟨settle settleCustomRead, fun _ => rfl, rfl⟩⟩
  · exact ⟨by decide, .inl rfl⟩
  · exact ⟨by decide, .inr ⟨settle settleChainlinkRead, fun _ => rfl, rfl⟩⟩
  · exact ⟨by decide, .inr ⟨settle settleSwitchboardRead, fun _ => rfl, rfl⟩⟩

theorem small {format : UInt8} (less : format < 4) : format = FEED_CUSTOM ∨ format = FEED_PYTH_V2 ∨
    format = FEED_CHAINLINK ∨ format = FEED_SWITCHBOARD := by
  revert format
  decide

theorem listed {format : UInt8} (less : format < 4) : ∃ entry, (format, entry) ∈ kinds := by
  rcases small less with rfl | rfl | rfl | rfl
  · exact ⟨_, .head _⟩
  · exact ⟨_, .tail _ (.head _)⟩
  · exact ⟨_, .tail _ (.tail _ (.head _))⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _)))⟩

/-! ### What the reads find -/

section
variable (d : Settle)

/-- The two records fit together, and the oracle can settle now. -/
def Fine : Prop :=
  let o := d.oracle.before
  let m := d.market.before
  (o.percProg, o.market, o.dex, o.marketId) = (d.core.key, d.market.key, m.dex, m.marketId) ∧
  o.mode = MODE_TERMINAL ∧ o.state = STATE_LIVE ∧ o.expirySlot ≤ d.c.slot ∧ m.status = STATUS_ACTIVE

theorem state_iff {expiry : UInt64} : (settleStateQ (l := 2) d.c.slot).eval d.inputs = .ok expiry ↔
    Fine d ∧ expiry = d.oracle.before.expirySlot := by
  unfold settleStateQ Fine
  constructor
  · intro h
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
    obtain ⟨h1, h2, h3, h4, hd, hm, h5, h6, rfl⟩ := h
    exact ⟨⟨Prod.ext (of_decide_eq_true h3).symm (Prod.ext (of_decide_eq_true h4).symm
      (Prod.ext (of_decide_eq_true hd).symm hm.symm)), h1, h2, h6, h5⟩, rfl⟩
  · rintro ⟨⟨same, h1, h2, h6, h5⟩, rfl⟩
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
    exact ⟨h1, h2, decide_eq_true (congrArg (·.1) same).symm, decide_eq_true (congrArg (·.2.1) same).symm,
      decide_eq_true (congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm, h5, h6, rfl⟩

theorem age_eq (kind live : UInt8) (a b : UInt64) :
    (if (kind != live || decide (a < b)) = true then a else b) = if kind = live then Min.min a b else a := by
  by_cases same : kind = live
  · subst same
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq, ↓reduceIte]
    change _ = if a ≤ b then a else b
    by_cases less : a < b
    · rw [ite_eq_left less, ite_eq_left (UInt64.le_of_lt less)]
    · rw [ite_eq_right less]
      split
      · exact UInt64.le_antisymm (UInt64.not_lt.mp less) (by assumption)
      · rfl
  · simp [same]

theorem feed_iff {age : UInt64} : (settleFeedQ (l := 2) d.format).eval d.inputs = .ok age ↔
    (d.oracle.before.settleFeedKind, d.oracle.before.settleFeed, d.oracle.before.settleFeedOwner) =
      (d.format, d.feed.key, d.feed.old.owner) ∧ age = d.maxAge := by
  unfold settleFeedQ Settle.maxAge
  constructor
  · intro h
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
    obtain ⟨h1, h2, h3, rfl⟩ := h
    exact ⟨Prod.ext h1 (Prod.ext (of_decide_eq_true h2).symm (of_decide_eq_true h3).symm), age_eq _ _ _ _⟩
  · rintro ⟨same, rfl⟩
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
    exact ⟨congrArg (·.1) same, decide_eq_true (congrArg (·.2.1) same).symm,
      decide_eq_true (congrArg (·.2.2) same).symm, age_eq _ _ _ _⟩

/-- The view of a settlement at the price and confidence of `q`. -/
def viewOf (q : Quote) : SettleView :=
  let o := d.oracle.before
  ⟨byteArrayReadU64 d.oracle.old.data 0, q, o.settleMaxConfBps, o.minSettlePrice, o.maxSettlePrice,
    d.market.before.markPrice⟩

theorem tail_iff {word0 : UInt64} {q : Quote} {v : SettleView} (word : word0 = byteArrayReadU64 d.oracle.old.data 0) :
    (settleTailQ (l := 2) word0 q).eval d.inputs = .ok v ↔ q.fresh = true ∧ v = viewOf d q := by
  subst word
  unfold settleTailQ viewOf
  constructor
  · intro h
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16]
    exact ⟨h1, rfl⟩

/-- What a settlement finds: the reading `s`, which is young and from after expiry. -/
def Finds (v : SettleView) : Prop :=
  Fine d ∧ ∃ s, d.Reads s ∧ s.formed = true ∧ s.dated = true ∧ Young (d.format == FEED_PYTH_V2) d.now d.maxAge s.time ∧
    d.AfterExpiry s ∧ (0 < s.price ∧ s.price ≤ MAX_PRICE) ∧ v = viewOf d ⟨true, s.price, s.conf⟩

theorem since {slot time unix expiry age t : UInt64} (expired : expiry ≤ slot) :
    Young false ⟨slot, time⟩ (sinceExpiry age slot expiry) t ↔ Young false ⟨slot, unix⟩ age t ∧ expiry ≤ t := by
  have e := UInt64.le_iff_toNat_le.mp expired
  have m : (sinceExpiry age slot expiry).toNat = Min.min age.toNat (slot.toNat - expiry.toNat) := by
    unfold sinceExpiry
    rw [ite_min, UInt64.toNat_sub_of_le _ _ expired]
  unfold Young
  simp only [Bool.false_eq_true, ↓reduceIte, m, UInt64.le_iff_toNat_le]
  omega

theorem judged_fresh {pyth : Bool} {now : Now} {maxAge : UInt64} {s : Seen} {q : Quote}
    (h : Judged pyth now maxAge s q) (fresh : q.fresh = true) : q = ⟨true, s.price, s.conf⟩ := by
  obtain ⟨f, p, c⟩ := q
  obtain ⟨-, price, conf, -⟩ := h
  dsimp only at fresh price conf
  rw [fresh, price, conf]

/-- The three formats that count in slots. -/
theorem slot_iff {see : Now → Query (Fin 4) 2 Seen} {v : SettleView} (kind : UInt8) (is : d.format = kind)
    (other : d.format ≠ FEED_PYTH_V2)
    (same : (reader d.format 2 (d.oracle.before.flags &&& FLAG_PIN_SETTLE_FID != 0)
      (.field 0 Rec.Oracle.settleFeedIdOff) d.now).eval d.inputs = (see ⟨d.c.slot, 0⟩).eval d.inputs) :
    (do
      let expiry ← settleStateQ d.c.slot
      let age ← settleFeedQ kind
      let word0 ← Query.word 0 0
      let q ← quoteOf false ⟨d.c.slot, 0⟩ (sinceExpiry age d.c.slot expiry) see
      settleTailQ word0 q : Query (Fin 4) 2 SettleView).eval d.inputs = .ok v ↔ Finds d v := by
  subst is
  have slots : (d.format == FEED_PYTH_V2) = false := beq_eq_false_iff_ne.mpr other
  unfold Finds Settle.Reads Settle.AfterExpiry
  simp only [Query.query_bind, state_iff, feed_iff, quote_iff, slots, ite_eq_right other]
  constructor
  · rintro ⟨_, ⟨fine, rfl⟩, _, ⟨feed, rfl⟩, word0, word, q, ⟨s, says, judged⟩, tail⟩
    obtain ⟨fresh, rfl⟩ := (tail_iff d (Except.ok.inj word).symm).mp tail
    have is := judged_fresh judged fresh
    obtain ⟨formed, price, -, young, fits⟩ := judged
    obtain ⟨dated, young⟩ := young.mp fresh
    obtain ⟨young, after⟩ := (since (unix := d.c.unixTimestamp) fine.2.2.2.1).mp young
    exact ⟨fine, s, ⟨feed, same.trans says⟩, formed, dated, young, after, price ▸ fits fresh, by rw [is]⟩
  · rintro ⟨fine, s, ⟨feed, says⟩, formed, dated, young, after, fits, rfl⟩
    refine ⟨_, ⟨fine, rfl⟩, _, ⟨feed, rfl⟩, _, rfl, ⟨true, s.price, s.conf⟩, ⟨s, same.symm.trans says, formed, rfl,
      rfl, ?_, fun _ => fits⟩, (tail_iff d rfl).mpr ⟨rfl, rfl⟩⟩
    exact ⟨fun _ => ⟨dated, (since fine.2.2.2.1).mpr ⟨young, after⟩⟩, fun _ => rfl⟩

theorem pyth_time {n l : Nat} {i : Fin n} {now : Now} {pin : Bool} {fid : Key (Fin n)} {x : Query.Inputs (Fin n)}
    {s : Seen} (h : (seePyth (l := l) i now pin fid).eval x = .ok s) (formed : s.formed = true) :
    s.time = byteArrayReadU64 (x.acct i).data PythOff.publishTime.toNat := by
  have long : PythOff.minSize ≤ UInt64.ofNat (x.acct i).data.size := by
    unfold seePyth at h
    svm_query_ok [Nat.add_zero] at h
    exact h.1
  obtain ⟨s', read, says⟩ := AdapterRead.pyth n l i now pin fid x long
  obtain rfl : s' = s := Except.ok.inj (read.symm.trans h)
  exact (says.id (says.formed.mp formed)).2

theorem third {slot time expiry published : UInt64} (expired : expiry ≤ slot) :
    (published > time ∨ time - published ≤ (slot - expiry) / 3) ↔
      time.toNat ≤ published.toNat + (slot.toNat - expiry.toNat) / 3 := by
  have three : ((slot - expiry) / 3).toNat = (slot.toNat - expiry.toNat) / 3 := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ expired]
    rfl
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, three]
  by_cases later : time.toNat < published.toNat
  · exact ⟨fun _ => by omega, fun _ => .inl later⟩
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

theorem pyth_iff {v : SettleView} (is : d.format = FEED_PYTH_V2) :
    (settlePythRead d.c.unixTimestamp d.c.slot).eval d.inputs = .ok v ↔ Finds d v := by
  have pyth : (d.format == FEED_PYTH_V2) = true := beq_iff_eq.mpr is
  have feed {age : UInt64} := feed_iff d (age := age)
  rw [show settleFeedQ (l := 2) d.format = settleFeedQ FEED_PYTH_V2 by rw [is]] at feed
  have reads : ∀ s, (reader d.format (2 : Fin 4) (d.oracle.before.flags &&& FLAG_PIN_SETTLE_FID != 0)
      (.field 0 Rec.Oracle.settleFeedIdOff) d.now).eval d.inputs = .ok s ↔
      (seePyth (l := 2) (2 : Fin 4) d.now (d.oracle.before.flags &&& FLAG_PIN_SETTLE_FID != 0)
        (.field 0 Rec.Oracle.settleFeedIdOff)).eval d.inputs = .ok s := by
    intro s
    unfold reader
    rw [ite_eq_left is]
  unfold settlePythRead Finds Settle.Reads Settle.AfterExpiry
  simp only [Query.query_bind, state_iff, feed, quote_iff, pyth, ite_eq_left is, reads, Query.check_ok]
  constructor
  · rintro ⟨_, ⟨fine, rfl⟩, _, ⟨feed, rfl⟩, word0, word, flags, isFlags, q, ⟨s, says, judged⟩, _, _, posted, isPosted,
      published, isPublished, _, late, _, near, tail⟩
    cases Except.ok.inj isFlags
    cases Except.ok.inj isPosted
    cases Except.ok.inj isPublished
    obtain ⟨fresh, rfl⟩ := (tail_iff d (Except.ok.inj word).symm).mp tail
    have is := judged_fresh judged fresh
    obtain ⟨formed, price, -, young, fits⟩ := judged
    obtain ⟨dated, young⟩ := young.mp fresh
    refine ⟨fine, s, ⟨feed, says⟩, formed, dated, young, ⟨of_decide_eq_true late, ?_⟩, price ▸ fits fresh, by rw [is]⟩
    rw [pyth_time says formed]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at near
    exact (third fine.2.2.2.1).mp near
  · rintro ⟨fine, s, ⟨feed, says⟩, formed, dated, young, ⟨late, near⟩, fits, rfl⟩
    rw [pyth_time says formed] at near
    refine ⟨_, ⟨fine, rfl⟩, _, ⟨feed, rfl⟩, _, rfl, _, rfl, ⟨true, s.price, s.conf⟩, ⟨s, says, formed, rfl, rfl,
      ⟨fun _ => ⟨dated, young⟩, fun _ => rfl⟩, fun _ => fits⟩, (), rfl, _, rfl, _, rfl, (), decide_eq_true late, (), ?_,
      (tail_iff d rfl).mpr ⟨rfl, rfl⟩⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact (third fine.2.2.2.1).mpr near

theorem read_iff {v : SettleView} (less : d.format < 4) :
    (handler d.format d.c.unixTimestamp d.c.slot).read.eval d.inputs = .ok v ↔ Finds d v := by
  change (readOf d.format d.c.unixTimestamp d.c.slot).eval d.inputs = .ok v ↔ Finds d v
  unfold readOf
  rcases small less with is | is | is | is
  · rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_right (other is)]
    refine slot_iff d _ is (other is) ?_
    unfold reader
    rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_right (other is)]
    rfl
  · rw [ite_eq_left is]
    exact pyth_iff d is
  · rw [ite_eq_right (other is), ite_eq_left is]
    refine slot_iff d _ is (other is) ?_
    unfold reader
    rw [ite_eq_right (other is), ite_eq_left is]
    rfl
  · rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_left is]
    refine slot_iff d _ is (other is) ?_
    unfold reader
    rw [ite_eq_right (other is), ite_eq_right (other is), ite_eq_left is]
    rfl
end

theorem plan_iff {v : SettleView} {done : Bool} : (settlePlan v).eval = .ok done ↔
    v.quote.conf.toNat ≤ v.quote.price.toNat * v.maxConf.toNat / 10000 ∧
    v.quote.price.toNat * v.maxConf.toNat / 10000 < 2 ^ 64 ∧
    v.minP ≤ v.quote.price ∧ v.quote.price ≤ v.maxP ∧ done = (v.quote.price == v.mark) := by
  have bps : BPS_DEN.toNat = 10000 := by decide
  constructor
  · intro h
    unfold settlePlan at h
    obtain ⟨widest, hw, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨_, hc, h⟩ := Scalar.eval_ok_bind.mp h
    have hc := Scalar.eval_ok_require.mp hc
    obtain ⟨_, hp, h⟩ := Scalar.eval_ok_bind.mp h
    have hp := Scalar.eval_ok_require.mp hp
    have h := Scalar.eval_ok_pure.mp h
    have ew := AdapterCrank.mulDiv_ok hw
    rw [bps] at ew
    simp only [decide_eq_true_eq, Bool.and_eq_true, ge_iff_le] at hc hp
    have limit := widest.toNat_lt
    have := UInt64.le_iff_toNat_le.mp hc
    exact ⟨by omega, by omega, hp.1, hp.2, h.symm⟩
  · rintro ⟨narrow, inRange, low, high, rfl⟩
    have mul : (Scalar.mulDiv v.quote.price v.maxConf BPS_DEN).eval =
        .ok (UInt64.ofNat (v.quote.price.toNat * v.maxConf.toNat / 10000)) := by
      change (if BPS_DEN ≠ 0 ∧ v.quote.price.toNat * v.maxConf.toNat / BPS_DEN.toNat < 2 ^ 64 then
          Except.ok (UInt64.ofNat (v.quote.price.toNat * v.maxConf.toNat / BPS_DEN.toNat))
        else .error Err.arithmeticOverflow) = _
      rw [bps, ite_eq_left ⟨by decide, inRange⟩]
    unfold settlePlan
    refine Scalar.eval_ok_bind.mpr ⟨_, mul, ?_⟩
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
    · refine decide_eq_true ?_
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' inRange]
      exact narrow
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr rfl⟩
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨low, high⟩

end Percolator.Oracles.Proofs.EwmaSettleHandler
