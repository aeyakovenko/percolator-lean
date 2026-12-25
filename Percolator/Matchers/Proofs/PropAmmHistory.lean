import LeanSVM.Verify.TransactionStepCpi
import Percolator.Matchers.Proofs.PropAmmQuote
import Percolator.Matchers.Proofs.PropAmmSetup
import Percolator.Matchers.Proofs.PropAmmNote

/-! # What the owner of a context can rely on over a history -/
set_option autoImplicit false

namespace Percolator.PropAmm.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open Percolator.Declared

/-- The second byte of a little-endian `u32`. -/
theorem second_byte (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp
  ext i h
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  revert h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega

/-- What no call of the program touches. -/
structure Keeps (old new : ByteArray) : Prop where
  marker : byteArrayReadU32 new 0 = byteArrayReadU32 old 0
  owner : (view new).owner = (view old).owner
  count : (view new).allowedCount = (view old).allowedCount
  program : (view new).adapterProg = (view old).adapterProg
  list : ∀ i < 8, marketOf new i = marketOf old i
  adapters : ∀ i < 8, adapterOf new i = adapterOf old i

theorem Keeps.refl (data : ByteArray) : Keeps data data := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keeps.trans {a b c : ByteArray} (one : Keeps a b) (two : Keeps b c) : Keeps a c :=
  ⟨two.marker.trans one.marker, two.owner.trans one.owner, two.count.trans one.count, two.program.trans one.program,
    fun i h => (two.list i h).trans (one.list i h), fun i h => (two.adapters i h).trans (one.adapters i h)⟩

/-- The noted price of place `i`, with its time and clock. -/
def noteOf (data : ByteArray) (i : Nat) : UInt64 × UInt64 × UInt64 :=
  (notedPrice data i, notedTime data i, notedClock data i)

theorem list_of_view {old new : ByteArray} (markets : (view new).market0 = (view old).market0 ∧
      (view new).market1 = (view old).market1 ∧ (view new).market2 = (view old).market2 ∧
      (view new).market3 = (view old).market3 ∧ (view new).market4 = (view old).market4 ∧
      (view new).market5 = (view old).market5 ∧ (view new).market6 = (view old).market6 ∧
      (view new).market7 = (view old).market7) : ∀ i < 8, marketOf new i = marketOf old i := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := markets
  intro i low
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · omega

theorem Keeps.of_update (d : Audit.Update) (effect : d.Effect) :
    Keeps d.context.old.data d.context.new.data ∧
      ∀ i < 8, noteOf d.context.new.data i = noteOf d.context.old.data i := by
  obtain ⟨marker, settings, -, arrays⟩ := effect
  refine ⟨⟨marker, by rw [settings], by rw [settings], by rw [settings], list_of_view
    ⟨(congrArg Context.market0 settings :), (congrArg Context.market1 settings :),
      (congrArg Context.market2 settings :), (congrArg Context.market3 settings :),
      (congrArg Context.market4 settings :), (congrArg Context.market5 settings :),
      (congrArg Context.market6 settings :), (congrArg Context.market7 settings :)⟩,
    fun i h => (arrays i h).1⟩, fun i h => ?_⟩
  obtain ⟨-, price, time, clock⟩ := arrays i h
  unfold noteOf
  rw [price, time, clock]

theorem Keeps.of_note (d : Audit.Note) (effect : d.Effect) :
    Keeps d.context.old.data d.context.new.data ∧
      ∀ i < 8, i ≠ d.index → noteOf d.context.new.data i = noteOf d.context.old.data i := by
  obtain ⟨-, -, -, marker, settings, -, arrays⟩ := effect
  refine ⟨⟨marker, by rw [settings], by rw [settings], by rw [settings], list_of_view
    ⟨(congrArg Context.market0 settings :), (congrArg Context.market1 settings :),
      (congrArg Context.market2 settings :), (congrArg Context.market3 settings :),
      (congrArg Context.market4 settings :), (congrArg Context.market5 settings :),
      (congrArg Context.market6 settings :), (congrArg Context.market7 settings :)⟩,
    fun i h => (arrays i h).1⟩, fun i h ne => ?_⟩
  obtain ⟨price, time, clock⟩ := (arrays i h).2 ne
  unfold noteOf
  rw [price, time, clock]

theorem Keeps.of_quote (d : Audit.Quote) (record : IsContext d.context.old d.pid) (effect : d.Effect) :
    Keeps d.context.old.data d.context.new.data ∧
      ∀ i < 8, noteOf d.context.new.data i = noteOf d.context.old.data i := by
  obtain ⟨marker, -, -, -, -, words⟩ := effect
  have tagged : byteArrayReadU32 d.context.old.data 0 = Context.marker := record.2.2.2
  have word : ∀ (off : Nat) (i : Nat), i < 79 → off = 144 + 8 * i →
      byteArrayReadU64 d.context.new.data off = byteArrayReadU64 d.context.old.data off := by
    intro off i small is
    rw [is]
    exact words i small
  have key : ∀ base : Nat, (∃ i, i + 4 ≤ 79 ∧ base = 144 + 8 * i) →
      byteArrayReadPubkey d.context.new.data base = byteArrayReadPubkey d.context.old.data base := by
    intro base ⟨i, small, is⟩
    unfold byteArrayReadPubkey
    rw [word base i (by omega) is, word (base + 8) (i + 1) (by omega) (by omega),
      word (base + 16) (i + 2) (by omega) (by omega), word (base + 24) (i + 3) (by omega) (by omega)]
  refine ⟨⟨marker.trans tagged.symm, key 144 ⟨0, by omega, rfl⟩, ?_, key 296 ⟨19, by omega, rfl⟩,
    fun i low => word _ (8 + i) (by omega) (by omega),
    fun i low => key _ ⟨23 + 4 * i, by omega, by omega⟩⟩, fun i low => ?_⟩
  · have w7 := words 7 (by omega)
    change byteArrayReadU64 d.context.new.data 200 = byteArrayReadU64 d.context.old.data 200 at w7
    have low := congrArg UInt64.toUInt32 w7
    rw [← byteArrayReadU32_eq_u64_toUInt32, ← byteArrayReadU32_eq_u64_toUInt32] at low
    have at1 := congrArg (fun u : UInt32 => (u >>> 8).toUInt8) low
    simp only [byteArrayReadU32, second_byte] at at1
    exact at1
  · unfold noteOf notedPrice notedTime notedClock
    rw [word (584 + 8 * i) (55 + i) (by omega) (by omega), word (648 + 8 * i) (63 + i) (by omega) (by omega),
      word (712 + 8 * i) (71 + i) (by omega) (by omega)]

/-- Entry `e`, from `a` to `b`, was the note `d` at place `i` of the context `k`. -/
structure Wrote (dep : Deployment) (a : Chain) (e : TxEntry) (b : Chain) (k : Pubkey) (i : Nat)
    (d : Audit.Note) : Prop where
  ok : d.ok
  program : d.pid = dep.progId
  key : d.context.key = k
  place : d.index = i
  start : d.c = a
  entry_ : e = .ours d.metas d.sg d.ix d.calls
  done : d.committed = b
  value : noteOf (b.acctOrEmpty k).data i = (d.price, d.time, if d.pyth then 1 else 0)
  forward : notedPrice (a.acctOrEmpty k).data i = 0 ∨ notedTime (a.acctOrEmpty k).data i ≤ d.time
  priced : d.price ≠ 0

/-- One entry of a history keeps the context, and writes a noted price only by a note. -/
theorem context_step (dep : Deployment) (entryIs : dep.entrypoint = entry) (c c' : Chain) (e : TxEntry) (k : Pubkey)
    (context : IsContext (c.acctOrEmpty k) dep.progId) (step : EntryStep dep c e c') :
    IsContext (c'.acctOrEmpty k) dep.progId ∧ Keeps (c.acctOrEmpty k).data (c'.acctOrEmpty k).data ∧
      ∀ i < 8, noteOf (c'.acctOrEmpty k).data i = noteOf (c.acctOrEmpty k).data i ∨ ∃ d, Wrote dep c e c' k i d := by
  obtain ⟨live, owned, size, tagged⟩ := context
  have same_ : ∀ data : ByteArray, ∀ i < 8, noteOf data i = noteOf data i ∨ ∃ d, Wrote dep c e c' k i d :=
    fun _ _ _ => .inl rfl
  cases e with
  | other p =>
    cases step with
    | other notOurs rules _ =>
      cases get : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
      | some a =>
        have was : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [was] at live owned size tagged ⊢
        obtain ⟨lam, more, is⟩ := rules.ownerRule k a get (by rw [owned]; exact notOurs.symm)
        have now : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, is]
        rw [now]
        refine ⟨⟨fun zero => live (UInt64.toNat_inj.mp ?_), owned, size, tagged⟩, .refl _, fun _ _ => .inl rfl⟩
        change lam = 0 at zero
        rw [zero] at more
        exact Nat.le_zero.mp more
  | ours ms sg ix calls =>
    have keep : ∀ (data : ByteArray), c'.acctOrEmpty k = { c.acctOrEmpty k with data := data } →
        data.size = (c.acctOrEmpty k).data.size → Keeps (c.acctOrEmpty k).data data →
        (∀ i < 8, noteOf data i = noteOf (c.acctOrEmpty k).data i ∨ ∃ d, Wrote dep c (.ours ms sg ix calls) c' k i d) →
        IsContext (c'.acctOrEmpty k) dep.progId ∧ Keeps (c.acctOrEmpty k).data (c'.acctOrEmpty k).data ∧
          ∀ i < 8, noteOf (c'.acctOrEmpty k).data i = noteOf (c.acctOrEmpty k).data i ∨
            ∃ d, Wrote dep c (.ours ms sg ix calls) c' k i d := by
      intro data is length kept notes
      have now : (c'.acctOrEmpty k).data = data := by rw [is]
      refine ⟨?_, now ▸ kept, now ▸ notes⟩
      rw [is]
      exact ⟨live, owned, length.trans size, kept.marker.trans tagged⟩
    have other : c'.acctOrEmpty k = c.acctOrEmpty k → _ := fun is =>
      keep _ (by rw [is]) rfl (.refl _) (fun _ _ => .inl rfl)
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entryIs] at ran
    have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) c ms sg ix dep.progId c'
        calls := table ▸ ran
    obtain ⟨data, handler, member, -⟩ := RanCalling.row bounds ran unique
    have attempt := Attempt.ofStep step data
    rw [entryIs] at attempt
    obtain ⟨a, cIs, pidIs, msIs, ixIs, sgIs, ok, done, callsIs⟩ := attempt
    have op : byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨ byteArrayRead ix 0 = 3 := by
      simpa [rows] using List.mem_map_of_mem (f := Prod.fst) member
    have again : ∀ (o : UInt8) (n : Nat), byteArrayRead ix 0 = o →
        (∀ d : Attempt entry o 0, d.ok → d.metas.length = n) →
        ∃ d : Attempt entry o n, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.pid = dep.progId ∧
          TxEntry.ours ms sg ix calls = .ours d.metas d.sg d.ix d.calls := by
      intro o n is exactly
      subst is
      refine ⟨⟨a.c, a.pid, a.sg, a.ix, a.metas, a.cpi, a.linked, a.returns, Nat.le_of_eq (exactly a ok).symm, a.fits,
        a.opcode, a.policy, a.unlinked⟩, ok, cIs, done, pidIs, ?_⟩
      change _ = TxEntry.ours a.metas a.sg a.ix a.calls
      rw [msIs, sgIs, ixIs, callsIs]
    rcases op with h | h | h | h
    · obtain ⟨d, ok, cd, done, pd, -⟩ := again 0 _ h init_exactly
      subst cd done
      obtain ⟨-, data, only, -⟩ := initEffect d ok
      have record := ((initExactlyWhenAllowed.2 d).mp ok).2.2.2.2.2.1
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, -, olds⟩
      · exact other is
      · have blank : byteArrayReadU32 (d.c.acctOrEmpty k).data 0 = 0 := olds ▸ record.2.2.2
        rw [tagged] at blank
        exact absurd blank (by decide)
    · obtain ⟨d, ok, cd, done, pd, -⟩ := again 1 _ h update_exactly
      subst cd done
      obtain ⟨effect, data, only, -⟩ := Proofs.effect d ok
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · obtain ⟨kept, notes⟩ := Keeps.of_update d effect
        exact keep _ is (olds ▸ data.2.2) (olds ▸ kept) (fun i h => .inl (olds ▸ notes i h))
    · obtain ⟨d, ok, cd, done, pd, -⟩ := again 2 _ h quote_exactly
      subst cd done
      have record := ((quoteExactlyWhenAllowed.2 d).mp ok).2.2.2.2.1
      obtain ⟨effect, data, only, -⟩ := quoteEffect d ok
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · obtain ⟨kept, notes⟩ := Keeps.of_quote d record effect
        exact keep _ is (olds ▸ data.2.2) (olds ▸ kept) (fun i h => .inl (olds ▸ notes i h))
    · obtain ⟨attempted, ok, cd, done, pd, entryIs'⟩ := again 3 _ h note_exactly
      obtain ⟨d, rfl⟩ : ∃ d : Audit.Note, d = attempted := ⟨attempted, rfl⟩
      subst cd done
      have allowed := (noteExactlyWhenAllowed.2 d).mp ok
      obtain ⟨effect, data, only, -⟩ := noteEffect d ok
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨at_, is, olds⟩
      · exact other is
      · obtain ⟨kept, notes⟩ := Keeps.of_note d effect
        refine keep _ is (olds ▸ data.2.2) (olds ▸ kept) (fun i h => ?_)
        by_cases here : i = d.index
        · subst here
          have now : (d.committed.acctOrEmpty k).data = d.context.new.data := by rw [is]
          refine .inr ⟨d, ok, pd, at_.symm, rfl, rfl, entryIs', rfl, ?_, ?_, ?_⟩
          · rw [now]
            unfold noteOf
            rw [effect.1, effect.2.1, effect.2.2.1]
          · exact olds ▸ allowed.forward
          · intro zero
            have positive := allowed.price.1
            rw [zero] at positive
            exact absurd positive (by decide)
        · exact .inl (olds ▸ notes i h here)

theorem ownerStays : Audit.OwnerStays := by
  intro dep c c' history entryIs path k context
  have kept := along_record dep.progId k (fun data => Keeps (c.acctOrEmpty k).data data)
    (fun a e b step isContext same => by
      obtain ⟨after, more, -⟩ := context_step dep entryIs a b e k isContext step
      exact ⟨after, same.trans more⟩)
    path context (.refl _)
  exact ⟨kept.1, kept.2.owner, kept.2.count, kept.2.program, fun i h => ⟨kept.2.list i h, kept.2.adapters i h⟩⟩

/-- A noted price at `c'` is the one at `c`, or a note of the history wrote it. -/
theorem traced {dep : Deployment} (entryIs : dep.entrypoint = entry) (k : Pubkey) (i : Nat) (small : i < 8)
    {c c' : Chain} {history : List TxEntry} (path : HistoryPath (EntryStep dep) c history c') :
    IsContext (c.acctOrEmpty k) dep.progId →
      noteOf (c'.acctOrEmpty k).data i = noteOf (c.acctOrEmpty k).data i ∨
        ∃ d, NotedIn dep c history c' k i d ∧
          noteOf (c'.acctOrEmpty k).data i = (d.price, d.time, if d.pyth then 1 else 0) := by
  induction path with
  | nil _ => exact fun _ => .inl rfl
  | @entry c m c' e es step rest ih =>
    intro here
    obtain ⟨next, -, notes⟩ := context_step dep entryIs c m e k here step
    rcases ih next with now | ⟨d, ⟨ok, program, key, place, before, e', after, s, is, first, one, entry_, done, more⟩,
      value⟩
    · rcases notes i small with same | ⟨d, w⟩
      · exact .inl (now.trans same)
      · refine .inr ⟨d, ⟨w.ok, w.program, w.key, w.place, [], e, es, m, rfl, w.start ▸ .nil _, w.start.symm ▸ step,
          w.entry_, w.done, rest⟩, now.trans w.value⟩
    · exact .inr ⟨d, ⟨ok, program, key, place, e :: before, e', after, s, congrArg (e :: ·) is, .entry step first, one,
        entry_, done, more⟩, value⟩
  | @reap c c' es rest ih =>
    intro here
    have same := reap_live c k here.1
    rw [same] at ih
    rcases ih here with was | ⟨d, ⟨ok, program, key, place, before, e, after, s, is, first, one, entry_, done, more⟩,
      value⟩
    · exact .inl was
    · exact .inr ⟨d, ⟨ok, program, key, place, before, e, after, s, is, .reap first, one, entry_, done, more⟩, value⟩
  | @time c m c' es slot accts rest ih =>
    intro here
    have same : m.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    rw [same] at ih
    rcases ih here with was | ⟨d, ⟨ok, program, key, place, before, e, after, s, is, first, one, entry_, done, more⟩,
      value⟩
    · exact .inl was
    · exact .inr ⟨d, ⟨ok, program, key, place, before, e, after, s, is, .time slot accts first, one, entry_, done,
        more⟩, value⟩

theorem onlyNotesWritePrices : Audit.OnlyNotesWritePrices := by
  intro dep c c' history entryIs path k context i small old new
  rcases traced entryIs k i small path context with same | ⟨d, noted, value⟩
  · exact .inl ⟨congrArg Prod.fst same, congrArg (·.2.1) same, congrArg (·.2.2) same⟩
  · exact .inr ⟨d, noted, congrArg Prod.fst value, congrArg (·.2.1) value, congrArg (·.2.2) value⟩

theorem notedTimesOnlyMoveForward : Audit.NotedTimesOnlyMoveForward := by
  intro dep c c' history entryIs path k context i small old new priced
  have kept := along_record dep.progId k
    (fun data => notedPrice data i ≠ 0 ∧ notedTime old i ≤ notedTime data i)
    (fun a e b step isContext ⟨live, later⟩ => by
      obtain ⟨after, -, notes⟩ := context_step dep entryIs a b e k isContext step
      refine ⟨after, ?_⟩
      rcases notes i small with same | ⟨d, w⟩
      · have price : notedPrice (b.acctOrEmpty k).data i = notedPrice (a.acctOrEmpty k).data i :=
          congrArg Prod.fst same
        have time : notedTime (b.acctOrEmpty k).data i = notedTime (a.acctOrEmpty k).data i :=
          congrArg (·.2.1) same
        rw [price, time]
        exact ⟨live, later⟩
      · have price : notedPrice (b.acctOrEmpty k).data i = d.price := congrArg Prod.fst w.value
        have time : notedTime (b.acctOrEmpty k).data i = d.time := congrArg (·.2.1) w.value
        rw [price, time]
        exact ⟨w.priced, UInt64.le_trans later (w.forward.resolve_left live)⟩)
    path context ⟨priced, UInt64.le_refl _⟩
  exact kept.2

end Percolator.PropAmm.Proofs
