import DeriveEwmaShared

/-! The old sentences about the crank instruction of the EWMA oracle (`OldEwma.lean`), from the page `EwmaCrank`.

`KindNow`, `OnlyKindsNow` and `SignsNow` are the old `CrankOfKind`, `OnlyKinds` and `SignsOnlyAsItself` with one thing
changed: they speak of a step of the deployed program (`EntryStep`), as the old `Works` did, in place of `RanCalling`,
which also allows start states that no transaction has. What each says of the step is the old text. The others are
unchanged. -/
set_option autoImplicit false

namespace DeriveEwmaCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles Percolator.Oracles.Audit Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit.EwmaCrank (Crank)
open OldEwma.EwmaCrankProgram DeriveEwmaShared

def KindNow (kind state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind →
    Cranked state quoted c c' ms sg ix d.progId calls

def OnlyKindsNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 1 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨ byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨ byteArrayRead ix 1 = FEED_SWITCHBOARD ∨
      byteArrayRead ix 1 = KIND_SETTLING)

def SignsNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 1 →
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix d.progId ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨
          pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0) (cfgOf (x.acct 0).data).bump) d.progId key = true

/-! ### The feeds -/

/-- The old words for a kind say what the page says of it. -/
structure Matches (kind state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop where
  less : kind ≤ KIND_SETTLING
  state : state = if kind = KIND_SETTLING then STATE_SETTLING else STATE_LIVE
  reads : ∀ (d : Crank) (r : List TrailEntry) (q : Quote), d.kind = kind →
    (quoted { d.inputs with rest := r } ⟨d.c.slot, d.c.unixTimestamp⟩ (cfgOf d.oracle.old.data) q ↔ d.Reads q)

theorem feed {kind : UInt8} (less : kind ≤ KIND_SETTLING) (live : kind ≠ KIND_SETTLING) :
    Matches kind STATE_LIVE (FeedQuoted kind) := by
  refine ⟨less, (ite_eq_right live).symm, fun d r q is => ?_⟩
  subst is
  have readers : ∀ s, (see d.kind (2 : Fin 5) (((cfgOf d.oracle.old.data).flags &&& FLAG_PIN_LIVE_FID) != 0)
      (.field 0 Rec.Oracle.liveFeedIdOff) ⟨d.c.slot, d.c.unixTimestamp⟩).eval { d.inputs with rest := r } = .ok s ↔
      (EwmaCrank.reader d.kind (2 : Fin 5) (d.oracle.before.flags &&& FLAG_PIN_LIVE_FID != 0)
        (.field 0 Rec.Oracle.liveFeedIdOff) ⟨d.c.slot, d.c.unixTimestamp⟩).eval d.inputs = .ok s := fun s =>
    Iff.of_eq (congrArg (· = Except.ok s) (reader_rest d.kind (2 : Fin 5) _ _ _ d.inputs r))
  unfold FeedQuoted Pinned EwmaCrank.Crank.Reads
  dsimp only
  rw [ite_eq_right live]
  constructor
  · rintro ⟨⟨format, key, own⟩, s, read, says⟩
    exact ⟨Prod.ext format (Prod.ext key.symm own.symm), s, (readers s).mp read, quoted_iff.mp says⟩
  · rintro ⟨same, s, read, says⟩
    exact ⟨⟨congrArg (·.1) same, (congrArg (·.2.1) same).symm, (congrArg (·.2.2) same).symm⟩, s,
      (readers s).mpr read, quoted_iff.mpr says⟩

theorem settling : Matches KIND_SETTLING STATE_SETTLING NoQuote := by
  refine ⟨by decide, (ite_eq_left rfl).symm, fun d r q is => ?_⟩
  unfold NoQuote EwmaCrank.Crank.Reads
  dsimp only
  rw [ite_eq_left is]

theorem custom : Matches FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) := feed (by decide) (by decide)
theorem pyth : Matches FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2) := feed (by decide) (by decide)
theorem chainlink : Matches FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK) := feed (by decide) (by decide)
theorem switchboard : Matches FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD) :=
  feed (by decide) (by decide)

theorem one_reading {d : Crank} {q q' : Quote} (h : d.Reads q) (h' : d.Reads q') : q = q' := by
  unfold EwmaCrank.Crank.Reads at h h'
  dsimp only at h h'
  split at h
  · rename_i is
    rw [ite_eq_left is] at h'
    exact h.trans h'.symm
  · rename_i is
    rw [ite_eq_right is] at h'
    obtain ⟨_, s, read, _, price, conf, fresh, _⟩ := h
    obtain ⟨_, s', read', _, price', conf', fresh', _⟩ := h'
    obtain rfl : s = s' := Except.ok.inj (read.symm.trans read')
    obtain ⟨f, p, c⟩ := q
    obtain ⟨f', p', c'⟩ := q'
    dsimp only at price conf fresh price' conf' fresh'
    rw [price, conf, price', conf', Bool.eq_iff_iff.mpr (fresh.trans fresh'.symm)]

theorem one_decision {d : Crank} {o o' : CrankOut} (h : d.Decides o) (h' : d.Decides o') : o = o' := by
  obtain ⟨q, reads, is⟩ := h
  obtain ⟨q', reads', is'⟩ := h'
  rw [one_reading reads reads'] at is
  exact Except.ok.inj (is.symm.trans is')

section
variable (page : EwmaCrank.Promises)
include page

/-- A step of the program whose first byte is 1 is a crank of the page. -/
theorem crank_of {dep : Deployment} (entry : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') (one : byteArrayRead ix 0 = 1) :
    ∃ d : Crank, d.ok ∧ d.c = c ∧ d.metas = ms ∧
      d.sg = sg ∧ d.ix = ix ∧ d.pid = dep.progId ∧ d.committed = c' ∧ d.calls = calls := by
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at entry
  subst entry
  have made : ∃ a : Attempt EwmaOracle.dispatch 1 0, a.c = c ∧ a.pid = progId ∧ a.sg = sg ∧ a.ix = ix ∧
      a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls :=
    Attempt.ofStepAt (n := 0) step ⟨not_empty one (by decide), one⟩ (Nat.zero_le _)
  obtain ⟨a, h1, h2, h3, h4, h5, ok, h6, h7⟩ := made
  exact ⟨{ a with enough := page.2.2.2.1.1 a ok }, ok, h1, h5, h3, h4, h2, h6, h7⟩

/-- What a crank wrote, in the old words. -/
theorem wrote {d : Crank} (ok : d.ok) {o : CrankOut} (decides : d.Decides o) :
    WroteBut d.c d.committed d.pid (written d.inputs d.c.slot d.oracle.before.state o) [d.market.key] := by
  obtain ⟨_, _, unique, record, _⟩ := ((page.2.2.2.1.2 d).1 ok).1
  obtain ⟨o', _, decides', _, _, after⟩ := page.2.2.2.2.2.1 d ok
  obtain rfl := one_decision decides decides'
  obtain ⟨only, data, left⟩ := page.2.2.2.2.2.2.1 d ok
  refine wroteBut (read := Rec.Oracle.readBytes) (i := EwmaCrank.CrankAccounts.oracle) ok
    record.2.1 only data left.1
    (bytes_of (ps := [.lastLivePrice o.lastLive, .ewmaPrice o.mark, .lastCrankSlot d.c.slot]) record left after)

theorem cranked {kind state : UInt8} {quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}
    (is : Matches kind state quoted) : KindNow kind state quoted := by
  intro dep entry c c' ms sg ix calls step one second
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := crank_of page entry step one
  rw [← pid]
  obtain ⟨_, _, _, oracle, writable, market, same, inState, _⟩ := ((page.2.2.2.1.2 d).1 ok).1
  obtain ⟨o, made, decides, calls, made_, _⟩ := page.2.2.2.2.2.1 d ok
  have wrote := wrote page ok decides
  obtain ⟨q, reads, decided⟩ := decides
  have second : d.kind = kind := second
  have inState : d.oracle.before.state = state := by rw [inState, second, is.state]
  rw [inState] at wrote
  have decided : (crankPlan ⟨d.oracle.before.state, cfgOf d.oracle.old.data, mktOf d.market.old.data, d.c.slot, q⟩).eval =
      .ok o := decided
  rw [inState] at decided
  exact ⟨d.inputs, saw d, oracle.2.1, writable, size_of oracle.2.2.1, oracle.2.2.2, inState,
    (congrArg (·.1) same).symm, (congrArg (·.2.1) same).symm, (congrArg (·.2.2.1) same).symm,
    (congrArg (·.2.2.2) same).symm, market.2.1, size_of market.2.2.1, market.2.2.2, q, o, made,
    (is.reads d d.inputs.rest q second).mpr reads, decided, calls, made_, wrote⟩

theorem onlyKinds : OnlyKindsNow := by
  intro dep entry c c' ms sg ix calls step one
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := crank_of page entry step one
  obtain ⟨long, less, _⟩ := ((page.2.2.2.1.2 d).1 ok).1
  exact ⟨long, Proofs.EwmaCrankHandler.small less⟩

theorem signsOnlyAsItself : SignsNow := by
  intro dep entry c c' ms sg ix calls step one
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := crank_of page entry step one
  rw [← pid]
  refine ⟨d.inputs, saw d, fun made listed key writable signed => ?_⟩
  obtain ⟨o, made', _, calls, is, _⟩ := page.2.2.2.2.2.1 d ok
  rw [calls] at listed
  rw [List.mem_singleton.mp listed] at signed
  unfold CpiCall.hasAccount at signed
  rw [is.2.1] at signed
  have who : key = d.authority.key := by
    have listed : (pubkeyToBytes key, writable, true) = (pubkeyToBytes d.market.key, true, false) ∨
        (pubkeyToBytes key, writable, true) = (pubkeyToBytes d.authority.key, false, true) := by
      simpa [EwmaCrank.Crank.asked] using signed
    rcases listed with no | yes
    · exact absurd (congrArg (·.2.2) no) Bool.noConfusion
    · exact pubkeyToBytes_injective (congrArg (·.1) yes)
  subst who
  rcases ((page.2.2.2.1.2 d).1 ok).2 with itself | signer
  · exact .inr ((Proofs.EwmaCrankPromises.address_iff _ _ _ _).mpr itself)
  · exact .inl signer

/-- The first half of the old page. -/
theorem program : KindNow FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) ∧
    KindNow FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2) ∧
    KindNow FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK) ∧
    KindNow FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD) ∧
    KindNow KIND_SETTLING STATE_SETTLING NoQuote ∧ OnlyKindsNow ∧ SignsNow :=
  ⟨cranked page custom, cranked page pyth,
    cranked page chainlink, cranked page switchboard, cranked page settling,
    onlyKinds page, signsOnlyAsItself page⟩
end

/-! ### When it succeeds -/

section
variable {kind state : UInt8} {quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop}

/-- The old conditions, on what the program sees, are the page's. -/
theorem allowed_new (is : Matches kind state quoted) {d : Crank} (second : d.kind = kind) (long : 2 ≤ d.ix.size)
    (unique : ((d.metas.take 5).map TxAccMeta.key).Nodup) {r : List TrailEntry} {q : Quote} {o : CrankOut}
    (may : Crankable state quoted { d.inputs with rest := r } ⟨d.c.slot, d.c.unixTimestamp⟩ q o) :
    d.Allowed ∧ d.SignsAsItself ∧ (d.market.writable ∧ d.market.old.executable = false) ∧ d.Decides o ∧
      d.oracle.before.state = state := by
  have inState : d.oracle.before.state = state := may.inState
  have decides : d.Decides o := by
    refine ⟨q, (is.reads d r q second).mp may.feed, ?_⟩
    change (crankPlan ⟨d.oracle.before.state, cfgOf d.oracle.old.data, mktOf d.market.old.data, d.c.slot, q⟩).eval = _
    rw [inState]
    exact may.decided
  rw [Proofs.EwmaCrankPromises.five_keys d] at unique
  refine ⟨⟨long, second ▸ is.less, unique, ⟨may.funded, may.oracle⟩, may.writable, ⟨may.held, may.market⟩, ?_, ?_,
    o, decides⟩, Proofs.AdapterCrankPromises.of_canonical may.authority, may.open_, decides, inState⟩
  · exact Prod.ext may.core.symm (Prod.ext may.named.symm (Prod.ext may.sameMarket.1.symm may.sameMarket.2.symm))
  · rw [inState, second]
    exact is.state

/-- The accounts that Core is given are not the oracle, the only account that is written. -/
theorem apart {d : Crank} (may : d.Allowed) (words : Contract.Words) :
    ∀ a ∈ d.asked, a.1 ∉ [(d.oracle.key, words)].map Prod.fst := by
  obtain ⟨market, authority, _⟩ := Proofs.EwmaCrankPromises.core_apart may.2.2.1
  intro a inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact fun h => market (List.mem_singleton.mp h)
  · rw [List.mem_singleton.mp inside]
    exact fun h => authority (List.mem_singleton.mp h)

variable (page : EwmaCrank.Promises)
include page

theorem worked {dep : Deployment} (entry : dep.entrypoint = EwmaOracle.dispatch) {d : Crank} (pid : d.pid = dep.progId)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) {o : CrankOut} (decides : d.Decides o)
    (ok : d.ok) : ∃ c' made, EntryStep dep d.c (.ours d.metas d.sg d.ix [made]) c' ∧
      made.Is d.core.key (asked d.market.key d.authority.key) (callData o) ∧
      WroteBut d.c c' dep.progId (written d.inputs d.c.slot d.oracle.before.state o) [d.market.key] := by
  obtain ⟨o', made, decides', calls, is, _⟩ := page.2.2.2.2.2.1 d ok
  obtain rfl := one_decision decides decides'
  refine ⟨d.committed, made, ?_, is, pid ▸ wrote page ok decides⟩
  rw [← calls]
  exact step_of entry pid signed ok

theorem works (is : Matches kind state quoted) : Works kind state quoted := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signed bounds op second long count unique x q o sees may
    accepts
  let d : Crank :=
    { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked, returns := returns,
      enough := count, fits := bounds, opcode := ⟨by omega, op⟩, policy := policy, unlinked := unlinked }
  have same := same_inputs (d := d) sees
  generalize x.rest = r at same
  subst same
  obtain ⟨allowed, itself, plain, decides, inState⟩ := allowed_new is (d := d) second long unique may
  have result := worked page entry (d := d) rfl signed decides ((page.2.2.2.1.2 d).2 allowed itself
    ⟨plain.1, plain.2, fun o' decides' => by
      obtain rfl := one_decision decides decides'
      exact accepts_back (put_wrote _ allowed.2.2.2.1.2.1) (apart allowed _)
        (accepts _ (put_wrote _ allowed.2.2.2.1.2.1))⟩)
  rw [inState] at result
  exact result

theorem succeedsWithTheRealCore (is : Matches kind state quoted) : SucceedsWithTheRealCore kind state quoted := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signed bounds op second long count unique x q o sees may
    takes answers
  let d : Crank :=
    { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked, returns := returns,
      enough := count, fits := bounds, opcode := ⟨by omega, op⟩, policy := policy, unlinked := unlinked }
  have same := same_inputs (d := d) sees
  generalize x.rest = r at same
  subst same
  obtain ⟨allowed, itself, plain, decides, inState⟩ := allowed_new is (d := d) second long unique may
  have result := worked page entry (d := d) rfl signed decides ((page.2.2.2.1.2 d).2 allowed itself
    ⟨plain.1, plain.2, fun o' decides' => by
      obtain rfl := one_decision decides decides'
      have wrote := put_wrote (c := c) (k := d.oracle.key) (pid := d.pid) (written d.inputs c.slot state o).head!.2
        allowed.2.2.2.1.2.1
      have out := apart allowed (written d.inputs c.slot state o).head!.2
      exact accepts_back wrote out (answers _ wrote takes.1 (Core.Proofs.PriceAnswers.core_runs takes wrote
        ⟨out _ (.head _), out _ (.tail _ (.head _))⟩))⟩)
  rw [inState] at result
  exact result

theorem realExample (is : Matches kind state quoted) (listed : kind ∈ [FEED_CUSTOM, KIND_SETTLING]) :
    RealExample kind state quoted := by
  obtain ⟨d, second, allowed, own, ⟨writes, plain, real⟩, deployed⟩ := page.2.2.2.2.2.2.2.2 kind listed
  have ⟨long, _, unique, oracle, writable, market, same, inState, o, decides⟩ := allowed
  obtain ⟨takes, answers⟩ := real o decides
  have ⟨q, reads, decided⟩ := decides
  have inState : d.oracle.before.state = state := by rw [inState, second, is.state]
  have decided : (crankPlan ⟨d.oracle.before.state, cfgOf d.oracle.old.data, mktOf d.market.old.data, d.c.slot, q⟩).eval =
      .ok o := decided
  rw [inState] at decided
  refine ⟨⟨d.pid, EwmaOracle.dispatch, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩, d.cpi, d.linked,
    d.c, d.metas, d.sg, d.ix, d.inputs, q, o, rfl, deployed, d.policy, d.unlinked,
    fun _ _ => Or.inl ⟨trivial, fun f => f⟩, d.fits, d.opcode.2, second, long, d.enough, ?_, saw d, ?_, takes, ?_⟩
  · rw [Proofs.EwmaCrankPromises.five_keys d]
    exact unique
  · exact
      { writable, funded := oracle.1, oracle := oracle.2, inState, core := (congrArg (·.1) same).symm
        named := (congrArg (·.2.1) same).symm
        sameMarket := ⟨(congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm⟩
        market := market.2, held := market.1, open_ := ⟨writes, plain⟩, authority := own
        feed := (is.reads d d.inputs.rest q second).mpr reads, decided }
  · intro c₁ wrote other _
    have none_ : Wrote d.c d.c d.pid [] := ⟨nofun, nofun, fun _ _ get _ => get, fun _ _ => rfl, rfl⟩
    exact Proofs.AdapterCrankPromises.accepts_kept wrote (apart allowed _) (answers d.c none_ other
      (Core.Proofs.PriceAnswers.core_runs takes none_ ⟨List.not_mem_nil, List.not_mem_nil⟩))

theorem everyKindWorks : EveryKindWorks :=
  ⟨works page custom, works page pyth,
    works page chainlink, works page switchboard, works page settling⟩

theorem everyKindWorksWithTheRealCore : EveryKindWorksWithTheRealCore :=
  ⟨succeedsWithTheRealCore page custom,
    succeedsWithTheRealCore page pyth,
    succeedsWithTheRealCore page chainlink,
    succeedsWithTheRealCore page switchboard, succeedsWithTheRealCore page settling⟩

theorem realExamples : RealExamples :=
  ⟨realExample page custom (.head _), realExample page settling (.tail _ (.head _))⟩
end
end DeriveEwmaCrank

#print axioms DeriveEwmaCrank.program
#print axioms DeriveEwmaCrank.everyKindWorks
#print axioms DeriveEwmaCrank.everyKindWorksWithTheRealCore
#print axioms DeriveEwmaCrank.realExamples
example := DeriveEwmaCrank.program Percolator.Oracles.Proofs.EwmaCrankReal.promises
