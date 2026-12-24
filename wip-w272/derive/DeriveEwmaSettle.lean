import DeriveEwmaShared

/-! The old sentences about the settlement of the EWMA oracle, about its history and about unknown instructions
(`OldEwma.lean`), from the pages `EwmaSettle` and `EwmaOracle`.

`KindNow` and `OnlyKindsNow` are the old `SettleOfKind` and `OnlyKinds` of a step of the deployed program (`EntryStep`),
as the old `SettleWorks` was, in place of `RanCalling`. The others have their old text. The refusal of an unknown
instruction before any call, whatever a called program does, is `unknownRefused` in `Proofs/EwmaHistory.lean`. -/
set_option autoImplicit false

namespace DeriveEwmaSettle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles Percolator.Oracles.Audit
open Percolator.Oracles.Audit.EwmaSettle (Settle)
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Proofs.EwmaSettleHandler (since third age_eq pyth_time judged_fresh)
open OldEwma.EwmaSettle DeriveEwmaShared

def KindNow (kind : UInt8) (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind →
    Settled quoted c c' ms sg ix d.progId calls

def OnlyKindsNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨ byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨ byteArrayRead ix 1 = FEED_SWITCHBOARD)

/-! ### The feeds -/

def At (d : Settle) : Handler.ClockNow := ⟨d.c.slot, d.c.unixTimestamp⟩

/-- What the page asks of a reading, but for the limits on confidence and price that Init chose. -/
def Fresh (d : Settle) (s : Seen) : Prop :=
  s.formed = true ∧ s.dated = true ∧ Young (d.format == FEED_PYTH_V2) d.now d.maxAge s.time ∧ d.AfterExpiry s ∧
  (0 < s.price ∧ s.price ≤ MAX_PRICE)

structure Matches (kind : UInt8) (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop where
  less : kind < 4
  reads : ∀ (d : Settle) (q : Quote), d.format = kind → d.oracle.before.expirySlot ≤ d.c.slot →
    (quoted d.inputs (At d) q ∧ q.fresh = true ↔ ∃ s, d.Reads s ∧ Fresh d s ∧ q = ⟨true, s.price, s.conf⟩)

theorem limit (d : Settle) : ageLimit d.inputs d.format = d.maxAge := age_eq _ _ _ _

theorem slots {kind : UInt8} (less : kind < 4) (other : kind ≠ FEED_PYTH_V2) : Matches kind (FeedQuoted kind) := by
  refine ⟨less, fun d q is expired => ?_⟩
  subst is
  have no : (d.format == FEED_PYTH_V2) = false := beq_eq_false_iff_ne.mpr other
  -- a feed that is not Pyth's has no id to pin
  have readers : ∀ s, (OldEwma.EwmaCrankProgram.see d.format (2 : Fin 4) false (.field 0 Rec.Oracle.settleFeedIdOff)
      ⟨d.c.slot, d.c.unixTimestamp⟩).eval d.inputs = .ok s ↔
      (EwmaCrank.reader d.format (2 : Fin 4) (d.oracle.before.flags &&& FLAG_PIN_SETTLE_FID != 0)
        (.field 0 Rec.Oracle.settleFeedIdOff) d.now).eval d.inputs = .ok s := by
    intro s
    unfold OldEwma.EwmaCrankProgram.see EwmaCrank.reader
    rw [ite_eq_right other, ite_eq_right other]
    rfl
  unfold FeedQuoted Pinned Settle.Reads Fresh Settle.AfterExpiry At
  dsimp only
  simp only [ite_eq_right other, no, limit d]
  constructor
  · rintro ⟨⟨⟨format, key, own⟩, s, read, says⟩, fresh⟩
    have judged := quoted_iff.mp says
    have is := judged_fresh judged fresh
    obtain ⟨formed, price, -, young, fits⟩ := judged
    obtain ⟨dated, young⟩ := young.mp fresh
    obtain ⟨young, after⟩ := (since expired).mp young
    exact ⟨s, ⟨Prod.ext format (Prod.ext key.symm own.symm), (readers s).mp read⟩,
      ⟨formed, dated, young, after, price ▸ fits fresh⟩, is⟩
  · rintro ⟨s, ⟨same, read⟩, ⟨formed, dated, young, after, fits⟩, rfl⟩
    exact ⟨⟨⟨congrArg (·.1) same, (congrArg (·.2.1) same).symm, (congrArg (·.2.2) same).symm⟩, s, (readers s).mpr read,
      quoted_iff.mpr ⟨formed, rfl, rfl, ⟨fun _ => ⟨dated, (since expired).mpr ⟨young, after⟩⟩, fun _ => rfl⟩,
        fun _ => fits⟩⟩, rfl⟩

theorem pyth : Matches FEED_PYTH_V2 PythQuoted := by
  refine ⟨by decide, fun d q is expired => ?_⟩
  have yes : (d.format == FEED_PYTH_V2) = true := beq_iff_eq.mpr is
  have readers : ∀ s, (seePyth (l := 2) (2 : Fin 4) ⟨d.c.slot, d.c.unixTimestamp⟩
      ((byteArrayRead (d.inputs.acct 0).data Rec.Oracle.flagsOff.toNat &&& FLAG_PIN_SETTLE_FID) != 0)
      (.field 0 Rec.Oracle.settleFeedIdOff)).eval d.inputs = .ok s ↔
      (EwmaCrank.reader d.format (2 : Fin 4) (d.oracle.before.flags &&& FLAG_PIN_SETTLE_FID != 0)
        (.field 0 Rec.Oracle.settleFeedIdOff) d.now).eval d.inputs = .ok s := by
    intro s
    unfold EwmaCrank.reader
    rw [ite_eq_left is]
    rfl
  have limit : ageLimit d.inputs FEED_PYTH_V2 = d.maxAge := is ▸ limit d
  unfold PythQuoted Pinned Settle.Reads Fresh Settle.AfterExpiry At
  dsimp only
  simp only [ite_eq_left is, yes, limit]
  constructor
  · rintro ⟨⟨⟨format, key, own⟩, ⟨s, read, says⟩, late, near⟩, fresh⟩
    have judged := quoted_iff.mp says
    have same := judged_fresh judged fresh
    obtain ⟨formed, price, -, young, fits⟩ := judged
    obtain ⟨dated, young⟩ := young.mp fresh
    refine ⟨s, ⟨Prod.ext (format.trans is.symm) (Prod.ext key.symm own.symm), (readers s).mp read⟩,
      ⟨formed, dated, young, ⟨late, ?_⟩, price ▸ fits fresh⟩, same⟩
    rw [pyth_time read formed]
    exact (third expired).mp near
  · rintro ⟨s, ⟨same, read⟩, ⟨formed, dated, young, ⟨late, near⟩, fits⟩, rfl⟩
    have read := (readers s).mpr read
    rw [pyth_time read formed] at near
    exact ⟨⟨⟨(congrArg (·.1) same).trans is, (congrArg (·.2.1) same).symm, (congrArg (·.2.2) same).symm⟩,
      ⟨s, read, quoted_iff.mpr ⟨formed, rfl, rfl, ⟨fun _ => ⟨dated, young⟩, fun _ => rfl⟩, fun _ => fits⟩⟩, late,
      (third expired).mpr near⟩, rfl⟩

theorem custom : Matches FEED_CUSTOM (FeedQuoted FEED_CUSTOM) := slots (by decide) (by decide)
theorem chainlink : Matches FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK) := slots (by decide) (by decide)
theorem switchboard : Matches FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD) := slots (by decide) (by decide)

/-! ### The instruction -/

section
variable {kind : UInt8} {quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop}

theorem allowed_old (is : Matches kind quoted) {d : Settle} (second : d.format = kind) {s : Seen} (may : d.Allowed s) :
    Allowed quoted d.inputs (At d) ⟨true, s.price, s.conf⟩ := by
  obtain ⟨_, _, _, oracle, writable, market, same, mode, live, expired, active, reads, formed, dated, young, after, fits,
    narrow, small, low, high⟩ := may
  exact
    { writable, owned := oracle.2.1, funded := oracle.1, size := size_of oracle.2.2.1, magic := oracle.2.2.2
      terminal := mode, live, program := (congrArg (·.1) same).symm, market := (congrArg (·.2.1) same).symm
      sameMarket := ⟨(congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm⟩, marketOwner := market.2.1
      marketFunded := market.1, marketSize := size_of market.2.2.1, marketMagic := market.2.2.2, marketActive := active
      expired, feed := ((is.reads d _ second expired).mpr ⟨s, reads, ⟨formed, dated, young, after, fits⟩, rfl⟩).1
      fresh := rfl, inRange := small, narrow, low, high }

theorem allowed_new (is : Matches kind quoted) {d : Settle} (second : d.format = kind) (long : 2 ≤ d.ix.size)
    (unique : ((d.metas.take 4).map TxAccMeta.key).Nodup) {q : Quote} (may : Allowed quoted d.inputs (At d) q) :
    ∃ s, d.Allowed s := by
  obtain ⟨s, reads, ⟨formed, dated, young, after, fits⟩, rfl⟩ :=
    (is.reads d q second may.expired).mp ⟨may.feed, may.fresh⟩
  rw [Proofs.EwmaSettlePromises.four_keys d] at unique
  exact ⟨s, long, second ▸ is.less, unique, ⟨may.funded, may.owned, size_eq 0 may.size, may.magic⟩, may.writable,
    ⟨may.marketFunded, may.marketOwner, size_eq 1 may.marketSize, may.marketMagic⟩,
    Prod.ext may.program.symm (Prod.ext may.market.symm (Prod.ext may.sameMarket.1.symm may.sameMarket.2.symm)),
    may.terminal, may.live, may.expired, may.marketActive, reads, formed, dated, young, after, fits, may.narrow,
    may.inRange, may.low, may.high⟩

variable (page : EwmaSettle.Promises)
include page

theorem settle_of {dep : Deployment} (entry : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') (two : byteArrayRead ix 0 = 2) :
    ∃ d : Settle, d.ok ∧ d.c = c ∧ d.metas = ms ∧
      d.sg = sg ∧ d.ix = ix ∧ d.pid = dep.progId ∧ d.committed = c' ∧ d.calls = calls := by
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at entry
  subst entry
  have made : ∃ a : Attempt EwmaOracle.dispatch 2 0, a.c = c ∧ a.pid = progId ∧ a.sg = sg ∧ a.ix = ix ∧
      a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls :=
    Attempt.ofStepAt (n := 0) step ⟨not_empty two (by decide), two⟩ (Nat.zero_le _)
  obtain ⟨a, h1, h2, h3, h4, h5, ok, h6, h7⟩ := made
  exact ⟨{ a with enough := page.1.1 a ok }, ok, h1, h5, h3, h4, h2, h6, h7⟩

theorem settled (is : Matches kind quoted) : KindNow kind quoted := by
  intro dep entry c c' ms sg ix calls step two second
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := settle_of page entry step two
  rw [← pid]
  obtain ⟨s, may, after⟩ := page.2.1 d ok
  obtain ⟨only, data, left, quiet⟩ := page.2.2.1 d ok
  refine ⟨d.inputs, ⟨true, s.price, s.conf⟩, saw d, allowed_old is second may, quiet, ?_⟩
  have record := may.2.2.2.1
  have same : (if (s.price == d.market.before.markPrice) = true then STATE_TERMINATED else STATE_SETTLING) =
      if s.price = d.market.before.markPrice then STATE_TERMINATED else STATE_SETTLING := by
    simp only [beq_iff_eq]
  rw [← same] at after
  have but := wroteBut (read := Rec.Oracle.readBytes) (i := EwmaSettle.SettleAccounts.oracle) (passed := []) ok
    record.2.1 only data left.1 (bytes_of
      (st := if (s.price == d.market.before.markPrice) = true then STATE_TERMINATED else STATE_SETTLING) (ps := [.settledPrice s.price]) record left after)
  exact ⟨but.owned, fun p listed => but.written p listed List.not_mem_nil,
    fun k a get out => but.kept k a get out List.not_mem_nil, fun k out => but.others k out List.not_mem_nil, but.slot⟩

theorem onlyKinds : OnlyKindsNow := by
  intro dep entry c c' ms sg ix calls step two
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := settle_of page entry step two
  obtain ⟨_, long, less, _⟩ := (page.1.2 d).mp ok
  exact ⟨long, Proofs.EwmaSettleHandler.small less⟩

theorem settleWorks (is : Matches kind quoted) : SettleWorks kind quoted := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signed bounds two second long count unique may
  let d : Settle :=
    { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked, returns := returns,
      enough := count, fits := bounds, opcode := ⟨by omega, two⟩, policy := policy, unlinked := unlinked }
  obtain ⟨q, may⟩ := may d.inputs (saw d)
  have ok : d.ok := (page.1.2 d).mpr (allowed_new is (d := d) second long unique may)
  refine ⟨d.committed, ?_⟩
  have step := step_of entry (d := d) rfl signed ok
  rwa [(page.2.2.1 d ok).2.2.2] at step

/-- All of the old page. -/
theorem settle : (KindNow FEED_CUSTOM (FeedQuoted FEED_CUSTOM) ∧ KindNow FEED_PYTH_V2 PythQuoted ∧
    KindNow FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK) ∧ KindNow FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD) ∧
    OnlyKindsNow) ∧ SettleWorks FEED_CUSTOM (FeedQuoted FEED_CUSTOM) ∧ SettleWorks FEED_PYTH_V2 PythQuoted ∧
    SettleWorks FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK) ∧
    SettleWorks FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD) :=
  ⟨⟨settled page custom, settled page pyth, settled page chainlink, settled page switchboard, onlyKinds page⟩,
    settleWorks page custom, settleWorks page pyth, settleWorks page chainlink, settleWorks page switchboard⟩
end

/-! ### Over a history -/

theorem oracle_iff (pid key : Pubkey) (c : Chain) : OldEwma.EwmaLatch.IsOracle pid key c ↔ EwmaOracle.IsOracle c pid key := by
  unfold OldEwma.EwmaLatch.IsOracle EwmaOracle.IsOracle
  constructor
  · rintro ⟨a, get, own, size, live, marker⟩
    have is : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
    rw [is]
    exact ⟨live, own, size, marker⟩
  · rintro ⟨live, own, size, marker⟩
    cases get : c.accts key with
    | none =>
      unfold Chain.acctOrEmpty at live
      rw [get] at live
      exact absurd rfl live
    | some a =>
      have is : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
      rw [is] at live own size marker
      exact ⟨a, rfl, own, size, live, marker⟩

theorem latched_iff (pid key : Pubkey) (price : UInt64) (c : Chain) : OldEwma.EwmaLatch.Latched pid key price c ↔
    EwmaOracle.IsOracle c pid key ∧ (EwmaOracle.oracleAt c key).state ≠ STATE_LIVE ∧
      (EwmaOracle.oracleAt c key).settledPrice = price := by
  rw [← oracle_iff]
  unfold OldEwma.EwmaLatch.Latched OldEwma.EwmaLatch.IsOracle EwmaOracle.oracleAt
  constructor
  · rintro ⟨a, get, own, size, live, marker, state, is⟩
    have same : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
    rw [same]
    exact ⟨⟨a, get, own, size, live, marker⟩, state, is⟩
  · rintro ⟨⟨a, get, own, size, live, marker⟩, state, is⟩
    have same : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
    rw [same] at state is
    exact ⟨a, get, own, size, live, marker, state, is⟩

section
variable (page : EwmaOracle.Promises)
include page

theorem settingsFixed : OldEwma.EwmaLatch.SettingsFixed := by
  intro dep entry c c' history key run here
  obtain ⟨last, same⟩ := page.2.2.2.2.1 dep c c' history key entry run ((oracle_iff _ _ _).mp here)
  exact ⟨(oracle_iff _ _ _).mpr last, same⟩

theorem settlePriceIsFinal : OldEwma.EwmaLatch.SettlePriceIsFinal := by
  intro dep entry c c' history key price run here
  obtain ⟨oracle, out, is⟩ := (latched_iff _ _ _ _).mp here
  obtain ⟨out', is'⟩ := page.2.2.2.2.2.1 dep c c' history key entry run oracle out
  exact (latched_iff _ _ _ _).mpr ⟨(page.2.2.2.2.1 dep c c' history key entry run oracle).1, out', is'.trans is⟩
end

theorem unknownRejects : OldEwma.EwmaUnknownOpRejects := by
  intro c pid ms sg ix cpi bounds unknown
  obtain ⟨e, refused⟩ := Proofs.EwmaHistory.unknownRefused (pid := pid)
    (st := { serializeTx c ms sg ix pid with cpiHandler := cpi }) bounds rfl unknown
  obtain ⟨e', refused'⟩ := Proofs.EwmaHistory.unknownRefused (st := serializeTx c ms sg ix pid) bounds rfl unknown
  refine ⟨⟨e, _, refused, rfl⟩, ?_, ?_⟩
  · simp [OldEwma.ewmaOk, Contract.succeeded, refused']
  · simp [OldEwma.runEwma, executeChainTxn, refused']
end DeriveEwmaSettle

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveEwmaSettle."
#print axioms DeriveEwmaSettle.settle
#print axioms DeriveEwmaSettle.settingsFixed
#print axioms DeriveEwmaSettle.settlePriceIsFinal
#print axioms DeriveEwmaSettle.unknownRejects
example := DeriveEwmaSettle.settle Percolator.Oracles.Proofs.EwmaHistory.promises.2.2.1
example := DeriveEwmaSettle.settingsFixed Percolator.Oracles.Proofs.EwmaHistory.promises
