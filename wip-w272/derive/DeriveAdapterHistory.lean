import DeriveRecord
import DeriveCrank

/-! The old sentences about the oracle adapter over a history (`OldCrank.lean`), from the pages `AdapterInit`,
`AdapterRecord`, `AdapterCrank` and `AdapterHistory`. `ThreeNow`, `EveryRecordNow`, `CallsNow` and `UsesRecordNow` are
the old sentences with one thing changed: they speak of a step of the deployed program, not of its inner functions. The
others have their old text. -/
set_option autoImplicit false

namespace DeriveAdapterHistory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.HandlerContract
open Percolator.Oracles Percolator.Oracles.Audit Percolator.Core.Audit.PriceAnswers

/-! ### The same words -/

theorem adapter_iff (pid key : Pubkey) (c : Chain) : OldCrank.IsAdapter pid key c ↔ AdapterHistory.IsAdapter c pid key := by
  unfold OldCrank.IsAdapter AdapterHistory.IsAdapter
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

theorem settings_is (data : ByteArray) :
    OldCrank.settings data = AdapterHistory.settings (Rec.Adapter.readBytes data) := rfl

theorem side_is (data : ByteArray) (quote : Bool) :
    OldRecord.sideOf data (OldRecord.sideAt quote) = AdapterRecord.side (Rec.Adapter.readBytes data) quote := by
  cases quote
  all_goals rfl

theorem from_feed {quote : Bool} {format : UInt8} {x : Query.Inputs (Fin 2)} {now : Handler.ClockNow} {r : Reading}
    (less : format ≤ 3) (may : OldRecord.Allowed quote format (AdapterRecord.reader quote format) x now r) :
    OldCrank.FromFeed quote x now r := by
  have cases : format = 0 ∨ format = 1 ∨ format = 2 ∨ format = 3 := by
    have := UInt8.le_iff_toNat_le.mp less
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact .inl may
  · exact .inr (.inl may)
  · exact .inr (.inr (.inl may))
  · exact .inr (.inr (.inr may))

theorem format_le {kind : UInt8} (less : kind < 8) : (if decide (4 ≤ kind) then kind - 4 else kind) ≤ 3 ∧
    kind = (if decide (4 ≤ kind) then kind - 4 else kind) + (if decide (4 ≤ kind) then 4 else 0) := by
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 := by
    have := UInt8.lt_iff_toNat_lt.mp less
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem sidesStored : OldCrank.SidesStored := by
  intro quote a r slot size new
  have flag : ∀ b : Bool, ((if b = true then (1 : UInt64) else 0) != 0) = b := by decide
  have read : Rec.Adapter.readBytes new = _ := (congrArg Rec.Adapter.readBytes (by
    change afterWrites a (OldRecord.written quote a.data r slot).words = _
    rw [DeriveRecord.written_is]
    exact DslLifecycle.contract_words_apply_data ..)).trans (Rec.Adapter.readBytes_set _ _ (Nat.le_of_eq size.symm))
  rw [side_is, side_is, side_is, side_is, read]
  unfold DeriveRecord.puts
  dsimp only
  generalize record (AdapterRecord.side (Rec.Adapter.readBytes a.data) quote) r slot = s
  cases quote
  all_goals
    refine ⟨?_, rfl⟩
    change (⟨s.seen, (if s.live = true then (1 : UInt64) else 0) != 0, s.id, s.price, s.conf, s.time, s.lookedAt⟩ :
      Side) = s
    rw [flag]

/-! ### Which instructions there are -/

/-- The old `OnlyThreeInstructions`. -/
def ThreeNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' →
    0 < ix.size ∧ (byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨
      (byteArrayRead ix 0 = 2 ∧ 2 ≤ ix.size ∧ byteArrayRead ix 1 < 8))

/-- The old `EveryRecordReadsTheFeed`. -/
def EveryRecordNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ byteArrayRead ix 1 < 8 ∧ calls = [] ∧
    ∃ x r, Saw x c ms sg ix d.progId ∧
      OldCrank.FromFeed (decide (4 ≤ byteArrayRead ix 1)) x ⟨c.slot, c.unixTimestamp⟩ r ∧
      Wrote c c' d.progId
        [(x.key 0, (OldRecord.written (decide (4 ≤ byteArrayRead ix 1)) (x.acct 0).data r c.slot).words)]

/-- The old `CallsOnlyInCrank`. -/
def CallsNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    EntryStep d c (.ours ms sg ix calls) c' → calls ≠ [] → byteArrayRead ix 0 = 1

/-- The old `CrankUsesRecord`. -/
def UsesRecordNow : Prop :=
  ∀ (quote : Bool) (format : UInt8), format ≤ 3 →
  ∀ (dep : Deployment), dep.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray)
    (calls calls' : List CpiCall),
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = format + (if quote then 4 else 0) →
    EntryStep dep c (.ours ms sg ix calls) c' →
    byteArrayRead ix' 0 = 1 → EntryStep dep d (.ours ms' sg' ix' calls') d' →
    ∀ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest →
      ms' = adapter :: mkt :: auth :: prog :: rest' → d.accts adapter.key = c'.accts adapter.key →
      ∃ x r a u made,
        Saw x c ms sg ix dep.progId ∧
        OldRecord.Allowed quote format (AdapterRecord.reader quote format) x ⟨c.slot, c.unixTimestamp⟩ r ∧
        c.accts adapter.key = some a ∧
        (OldCrank.decision (afterWrites a (OldRecord.written quote a.data r c.slot).words)
          (d.acctOrEmpty mkt.key).data ⟨d.slot, d.unixTimestamp⟩).eval = .ok u ∧
        calls' = [made] ∧
        made.Is prog.key (asked mkt.key auth.key) (OldCrank.callData u)

section
variable (init : AdapterInit.Promises) (record_ : AdapterRecord.Promises) (crank : AdapterCrank.Promises)
  (page : AdapterHistory.Promises)

include page record_ in
theorem three : ThreeNow := by
  intro dep entry c c' ms sg ix calls step
  rcases page.1 dep c c' ms sg ix calls entry step with ⟨d, _, _, _, _, same⟩ | ⟨d, _, _, _, _, same⟩ |
    ⟨d, ok, _, _, _, same⟩
  · rw [(TxEntry.ours.inj same).2.2.1]
    exact ⟨d.opcode.1, .inl d.opcode.2⟩
  · rw [(TxEntry.ours.inj same).2.2.1]
    exact ⟨d.opcode.1, .inr (.inl d.opcode.2)⟩
  · rw [(TxEntry.ours.inj same).2.2.1]
    have may := (record_.1.2 d).mp ok
    exact ⟨d.opcode.1, .inr (.inr ⟨d.opcode.2, may.1, may.2.1⟩)⟩

include page record_ in
theorem everyRecord : EveryRecordNow := by
  intro dep entry c c' ms sg ix calls step two
  obtain ⟨_, zero | one | ⟨_, long, less⟩⟩ := three record_ page dep entry c c' ms sg ix calls step
  · exact absurd (zero.symm.trans two) (by decide)
  · exact absurd (one.symm.trans two) (by decide)
  obtain ⟨le, is⟩ := format_le less
  obtain ⟨x, r, sees, may, quiet, wrote⟩ := DeriveRecord.recorded record_ le dep entry c c' ms sg ix calls two is step
  exact ⟨long, less, quiet, x, r, sees, from_feed le may, wrote⟩

include init page record_ in
theorem callsOnlyInCrank : CallsNow := by
  intro dep entry c c' ms sg ix calls step some_
  rcases page.1 dep c c' ms sg ix calls entry step with ⟨d, ok, _, _, _, same⟩ | ⟨d, _, _, _, _, same⟩ |
    ⟨d, ok, _, _, _, same⟩
  · exact absurd ((TxEntry.ours.inj same).2.2.2.trans (init.effect d ok).2.2.2.2) some_
  · rw [(TxEntry.ours.inj same).2.2.1]
    exact d.opcode.2
  · exact absurd ((TxEntry.ours.inj same).2.2.2.trans (record_.2.2.1 d ok).2.2.2) some_

include record_ crank in
theorem crankUsesRecord : UsesRecordNow := by
  intro quote format le dep entry c c' d d' ms ms' sg sg' ix ix' calls calls' two kind step one step' adapter feed mkt
    auth prog rest rest' shape shape' same
  obtain ⟨x, r, saw, allowed, _, wrote⟩ := DeriveRecord.recorded record_ le dep entry c c' ms sg ix calls two kind step
  obtain ⟨y, u, made, saw', _, _, _, _, _, _, _, _, _, _, _, decided, calls_, is, _⟩ :=
    DeriveCrank.cranked crank dep entry d d' ms' sg' ix' calls' one step'
  subst shape shape'
  have first : x.key 0 = adapter.key := by
    have keys := saw.keys
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero,
      List.cons.injEq] at keys
    exact keys.1.symm
  have keys' := saw'.keys
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq] at keys'
  obtain ⟨k0, k1, k2, k3, _⟩ := keys'
  have size : UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size := allowed.2.2.1
  have found : c.accts adapter.key = some (x.acct 0) := by
    have acct : x.acct 0 = c.acctOrEmpty adapter.key := by rw [saw.acct 0, first]
    cases get : c.accts adapter.key with
    | none =>
      rw [acct] at size
      simp only [Chain.acctOrEmpty, get] at size
      exact absurd size (by decide)
    | some a => rw [acct]; simp [Chain.acctOrEmpty, get]
  have after := wrote.written _ (List.mem_singleton.mpr rfl) (x.acct 0) (first ▸ found)
  rw [first] at after
  have now : (y.acct 0).data = afterWrites (x.acct 0) (OldRecord.written quote (x.acct 0).data r c.slot).words := by
    rw [saw'.acct 0, show y.key 0 = adapter.key from k0.symm]
    simp only [Chain.acctOrEmpty, same, after]
  have market : y.acct 1 = d.acctOrEmpty mkt.key := by rw [saw'.acct 1, show y.key 1 = mkt.key from k1.symm]
  rw [now, market] at decided
  rw [show y.key 3 = prog.key from k3.symm, show y.key 1 = mkt.key from k1.symm,
    show y.key 2 = auth.key from k2.symm] at is
  exact ⟨x, r, x.acct 0, u, made, saw, allowed, found, decided, calls_, is⟩

/-! ### Over a history -/

include page in
theorem settingsFixed : OldCrank.SettingsFixed := by
  intro dep entry c c' history key run here
  obtain ⟨last, same⟩ := page.2.1 dep c c' history key entry run ((adapter_iff _ _ _).mp here)
  exact ⟨(adapter_iff _ _ _).mpr last, same⟩

include record_ in
/-- What a record of the page left, in the old words. -/
theorem left {dep : Deployment} {d : AdapterRecord.Record} {e : TxEntry} {s : Chain}
    (ran : AdapterHistory.Ran d dep d.c e s) :
    d.adapter.after = Rec.Adapter.readBytes (s.acctOrEmpty d.adapter.key).data := by
  obtain ⟨ok, _, _, stop, _⟩ := ran
  have is : d.adapter.new = d.committed.acctOrEmpty d.adapter.key := d.after_survivor ok (record_.2.2.1 d ok).2.2.1.1
  rw [← stop, ← is]
  rfl

include record_ in
theorem recorded_old {dep : Deployment} {key : Pubkey} {quote : Bool} {d : AdapterRecord.Record} {e : TxEntry} {s : Chain}
    (ran : AdapterHistory.Ran d dep d.c e s) (target : d.adapter.key = key) (side_ : d.quote = quote) :
    OldCrank.RecordsTheFeed quote dep key d.c e s := by
  obtain ⟨ok, pid, _, _, same⟩ := id ran
  have may := (record_.1.2 d).mp ok
  obtain ⟨r, reads, noted, _⟩ := Proofs.AdapterHistory.record_leaves d ok
  have saw := DeriveRecord.saw d
  rw [pid] at saw
  refine ⟨d.metas, d.sg, d.ix, d.calls, d.inputs, r, same, saw, target, ?_, ?_⟩
  · rw [← side_]
    exact from_feed (format_le may.2.1).1 (DeriveRecord.allowed_old may reads)
  · rw [side_is, side_is, ← target, ← left record_ ran, ← side_]
    exact noted

include page record_ in
theorem sidesComeFromTheFeed : OldCrank.SidesComeFromTheFeed := by
  intro dep entry c c' history key quote run here
  rcases (page.2.2.1 dep c c' history key entry run ((adapter_iff _ _ _).mp here)).1 quote with
    same | ⟨d, ⟨target, side_, before, e, after, s, is, first, step, ran, last⟩, now⟩
  · refine .inl ?_
    dsimp only
    rw [side_is, side_is]
    exact same
  · refine .inr ⟨before, e, after, d.c, s, is, first, step, last, recorded_old record_ ran target side_, ?_⟩
    dsimp only
    rw [side_is, side_is, ← target, ← left record_ ran]
    exact target.symm ▸ now

include page record_ in
theorem averageComesFromTheFeed : OldCrank.AverageComesFromTheFeed := by
  intro dep entry c c' history key run here
  rcases (page.2.2.1 dep c c' history key entry run ((adapter_iff _ _ _).mp here)).2 with
    same | ⟨d, ⟨target, side_, before, e, after, s, is, first, step, ran, last⟩, now⟩
  · exact .inl same
  · refine .inr ⟨before, e, after, d.c, s, is, first, step, last, recorded_old record_ ran target side_, ?_⟩
    change (Rec.Adapter.readBytes _).average = (Rec.Adapter.readBytes _).average
    rw [← target, ← left record_ ran]
    exact target.symm ▸ now

include page record_ in
theorem livePriceWasRecorded : OldCrank.LivePriceWasRecorded := by
  intro dep entry c c' history key quote run here old new live
  have olds : old = AdapterRecord.side (AdapterHistory.adapterAt c key) quote := side_is _ _
  have news : new = AdapterRecord.side (AdapterHistory.adapterAt c' key) quote := side_is _ _
  rw [news] at live ⊢
  rw [olds]
  rcases page.2.2.2 dep c c' history key quote entry run ((adapter_iff _ _ _).mp here) live with
    was | ⟨d, r, ⟨target, side_, before, e, after, s, is, first, step, ran, last⟩, reads, usable, same⟩
  · exact .inl was
  · refine .inr ⟨before, e, after, d.c, s, is, first, step, last, ?_⟩
    obtain ⟨ok, pid, _, _, shape⟩ := id ran
    have may := (record_.1.2 d).mp ok
    have saw := DeriveRecord.saw d
    rw [pid] at saw
    refine ⟨d.metas, d.sg, d.ix, d.calls, d.inputs, r, shape, saw, target, ?_, usable, same⟩
    rw [← side_]
    exact from_feed (format_le may.2.1).1 (DeriveRecord.allowed_old may reads)
end

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveAdapterHistory."
#print axioms livePriceWasRecorded
#print axioms crankUsesRecord
end DeriveAdapterHistory
