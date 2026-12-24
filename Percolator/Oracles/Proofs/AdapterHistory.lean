import Percolator.Oracles.Audit.AdapterHistory
import Percolator.Oracles.Proofs.AdapterCrankReal
import Percolator.Oracles.Proofs.AdapterRecordPromises

/-!
# Percolator.Oracles.Proofs.AdapterHistory

From the pages of the three instructions to every history.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterHistory

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Oracles.Audit.AdapterInit (Init)
open Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.AdapterCrank (Crank)

/-! ### Which instruction it was -/

def rows : CheckedDispatch.OpcodeRows :=
  [(0, Adapter.init), (1, crankAdapter), (2, Adapter.record)]

theorem dispatch_eq : Adapter.dispatch = CheckedDispatch.dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => rfl

/-- An Init has at least five accounts. -/
theorem init_count {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Adapter.init c ms sg ix pid c' calls) : 5 ≤ ms.length := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩ := ran
  rw [AdapterInit.init_run bounds same] at done
  split at done
  rotate_left
  · exact nomatch done
  simp only [CheckedDispatch.selectOp] at done
  split at done
  · have run : RanCalling initAdapterPlain c ms sg ix pid c' calls :=
      ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after, recorded⟩
    rw [AdapterInit.plain_eq] at run
    exact Nat.le_of_eq (RanCalling.exactly bounds run (by decide)).1.symm
  split at done
  · have run : RanCalling initAdapterQuote c ms sg ix pid c' calls :=
      ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after, recorded⟩
    rw [AdapterInit.quote_eq] at run
    have := (RanCalling.exactly bounds run (by decide)).1
    omega
  · exact nomatch done

theorem everyCallIsDescribed : EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program entry step
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program
  subst program
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have ran : RanCalling Adapter.dispatch c ms sg ix progId c' calls := ran
  have whole := ran
  rw [dispatch_eq] at ran
  obtain ⟨long, handler, member, run⟩ := RanCalling.row bounds ran
  have go (op : UInt8) (n : Nat) (byte : byteArrayRead ix 0 = op) (enough : n ≤ ms.length) :
      ∃ d : Attempt Adapter.dispatch op n,
        Ran d ⟨progId, Adapter.dispatch, offCurve, progPda, user, pda⟩ c entry c' := by
    obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ := Attempt.ofStepAt step ⟨long, byte⟩ enough
    exact ⟨a, ok, pid, chain, committed, by rw [metas, signers, data, made]⟩
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨byte, rfl⟩ | ⟨byte, rfl⟩ | ⟨byte, rfl⟩
  · exact .inl (go 0 5 byte (init_count bounds run))
  · obtain ⟨a, ok, _, _, _, same⟩ := go 1 0 byte (Nat.zero_le _)
    have four := AdapterCrankPromises.whoCan.1 a ok
    rw [← (TxEntry.ours.inj same).1] at four
    exact .inr (.inl (go 1 4 byte four))
  · obtain ⟨a, ok, _, _, _, same⟩ := go 2 0 byte (Nat.zero_le _)
    have two := AdapterRecordPromises.whoCan.1 a ok
    rw [← (TxEntry.ours.inj same).1] at two
    exact .inr (.inr (go 2 2 byte two))

/-! ### One entry -/

/-- A record of a side: what it leaves in the adapter. -/
theorem record_leaves (d : Record) (ok : d.ok) : ∃ r, d.Reads r ∧
    side d.adapter.after d.quote = record (side d.adapter.before d.quote) r d.c.slot ∧
    side d.adapter.after (!d.quote) = side d.adapter.before (!d.quote) ∧
    (d.quote = true → d.adapter.after.average = d.adapter.before.average) ∧
    settings d.adapter.after = settings d.adapter.before := by
  obtain ⟨r, reads, after⟩ := AdapterRecordPromises.notes d ok
  have flag : ∀ b : Bool, ((if b = true then (1 : UInt64) else 0) != 0) = b := by decide
  refine ⟨r, reads, ?_⟩
  dsimp only at after
  rw [after]
  generalize record (side d.adapter.before d.quote) r d.c.slot = s
  cases d.quote
  · refine ⟨?_, rfl, nofun, rfl⟩
    unfold side withSide
    simp only [Bool.false_eq_true, ↓reduceIte, flag]
  · refine ⟨?_, rfl, fun _ => rfl, rfl⟩
    unfold side withSide
    simp only [↓reduceIte, flag]

/-- An adapter stays one, and is as it was, or the entry was a record of it. -/
theorem one_entry {dep : Deployment} (program : dep.entrypoint = Adapter.dispatch) {c c' : Chain} {e : TxEntry}
    {k : Pubkey} (step : EntryStep dep c e c') (here : IsAdapter c dep.progId k) :
    IsAdapter c' dep.progId k ∧ (adapterAt c' k = adapterAt c k ∨
      ∃ d : Record, Ran d dep c e c' ∧ d.adapter.key = k ∧ adapterAt c' k = d.adapter.after) := by
  have same (is : c'.acctOrEmpty k = c.acctOrEmpty k) : IsAdapter c' dep.progId k ∧
      (adapterAt c' k = adapterAt c k ∨
        ∃ d : Record, Ran d dep c e c' ∧ d.adapter.key = k ∧ adapterAt c' k = d.adapter.after) := by
    unfold IsAdapter adapterAt
    rw [is]
    exact ⟨here, .inl rfl⟩
  cases e with
  | ours ms sg ix calls =>
    rcases everyCallIsDescribed dep c c' ms sg ix calls program step with
      ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ran⟩
    · refine same ?_
      rw [← stop, ← start]
      refine (AdapterInit.effect d ok).2.2.2.1 k fun listed => ?_
      have marker := (AdapterInit.onlyIf d ok).fresh.2.2.2
      have mine := here.2.2.2
      rw [← start, List.mem_singleton.mp listed] at mine
      exact absurd (marker.symm.trans mine) (by decide)
    · refine same ?_
      rw [← stop, ← start]
      refine AdapterCrankPromises.nothingElse d ok k fun listed => ?_
      have marker := ((AdapterCrankPromises.whoCan.2 d).1 ok).1.2.2.1.2.2.2
      have mine := here.2.2.2
      rw [← start, List.mem_singleton.mp listed] at mine
      exact absurd (marker.symm.trans mine) (by decide)
    · obtain ⟨ok, pid, start, stop, _⟩ := id ran
      obtain ⟨only, _, record_, _⟩ := AdapterRecordPromises.nothingElse d ok
      by_cases target : d.adapter.key = k
      · subst target
        have left : c'.acctOrEmpty d.adapter.key = d.adapter.new := by
          rw [← stop]
          exact (d.after_survivor ok record_.1).symm
        refine ⟨?_, .inr ⟨d, ran, rfl, ?_⟩⟩
        · unfold IsAdapter
          rw [left, ← pid]
          exact record_
        · unfold adapterAt
          rw [left]
          rfl
      · refine same ?_
        rw [← stop, ← start]
        exact only k fun listed => target (List.mem_singleton.mp listed).symm
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨live, own, size, marker⟩ := here
      cases get : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty at live
        rw [get] at live
        exact absurd rfl live
      | some a =>
        have old : c.acctOrEmpty k = a := by
          unfold Chain.acctOrEmpty
          rw [get]
        rw [old] at live own size marker
        obtain ⟨lam, more, get'⟩ := rules.ownerRule k a get (by
          rw [own]
          exact fun h => notOurs h.symm)
        have now : c'.acctOrEmpty k = { a with lamports := lam } := by
          unfold Chain.acctOrEmpty
          rw [get']
        unfold IsAdapter adapterAt
        rw [now, old]
        refine ⟨⟨fun z => live (UInt64.toNat_inj.mp ?_), own, size, marker⟩, .inl rfl⟩
        change lam = 0 at z
        rw [z] at more
        exact Nat.le_zero.mp more

/-! ### Every history -/

theorem reaped {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases get : c.accts k with
  | none =>
    unfold Chain.acctOrEmpty at live
    rw [get] at live
    exact absurd rfl live
  | some a =>
    have old : c.acctOrEmpty k = a := by
      unfold Chain.acctOrEmpty
      rw [get]
    rw [old] at live ⊢
    unfold Chain.acctOrEmpty
    rw [reapZeroLamportAccounts_accts_some.mpr ⟨get, live⟩]

theorem settingsStay : SettingsStay := by
  intro dep c c' history k program run
  induction run with
  | nil _ => exact fun here => ⟨here, rfl⟩
  | entry step _ ih =>
    intro here
    obtain ⟨next, change_⟩ := one_entry program step here
    obtain ⟨last, same⟩ := ih next
    refine ⟨last, same.trans ?_⟩
    rcases change_ with is | ⟨d, ⟨ok, _, start, _⟩, target, is⟩
    · rw [is]
    · obtain ⟨_, _, _, _, _, kept⟩ := record_leaves d ok
      rw [is, kept, ← start, ← target]
      rfl
  | reap _ ih =>
    intro here
    have same := reaped here.1
    unfold IsAdapter at here
    unfold IsAdapter adapterAt at ih ⊢
    rw [same] at ih
    exact ih here
  | @time c m _ _ _ accts _ ih =>
    intro here
    have same : m.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    unfold IsAdapter at here
    unfold IsAdapter adapterAt at ih ⊢
    rw [same] at ih
    exact ih here

/-- What holds of the adapter at the end held at the start, or a record in the history made it so. -/
theorem traced (Q : Rec.Adapter → Prop) (made : Record → Prop) (quote : Bool)
    (one : ∀ d : Record, d.ok → Q d.adapter.after → Q d.adapter.before ∨ (d.quote = quote ∧ made d))
    {dep : Deployment} (program : dep.entrypoint = Adapter.dispatch) {c c' : Chain} {history : List TxEntry}
    {k : Pubkey} (run : HistoryPath (EntryStep dep) c history c') : IsAdapter c dep.progId k →
    Q (adapterAt c' k) → Q (adapterAt c k) ∨ ∃ d, RecordedIn dep c history c' k quote d ∧ made d := by
  induction run with
  | nil _ => exact fun _ holds => .inl holds
  | @entry c m c' e es step rest ih =>
    intro here holds
    obtain ⟨next, change_⟩ := one_entry program step here
    rcases ih next holds with now | ⟨d, ⟨target, side_, before, e', after, s, is, first, more⟩, did⟩
    · rcases change_ with is | ⟨d, ran, target, is⟩
      · exact .inl (is ▸ now)
      rw [is] at now
      rcases one d ran.1 now with was | ⟨side_, did⟩
      · refine .inl ?_
        have old : d.adapter.before = adapterAt c k := by
          rw [← ran.2.2.1, ← target]
          rfl
        exact old ▸ was
      · have start := ran.2.2.1
        exact .inr ⟨d, ⟨target, side_, [], e, es, m, rfl, start ▸ .nil _, start.symm ▸ step,
          start.symm ▸ ran, rest⟩, did⟩
    · exact .inr ⟨d, ⟨target, side_, e :: before, e', after, s, congrArg (e :: ·) is, .entry step first, more⟩, did⟩
  | @reap c c' es rest ih =>
    intro here holds
    have same := reaped here.1
    unfold IsAdapter at here
    unfold adapterAt
    unfold IsAdapter adapterAt at ih
    rw [same] at ih
    rcases ih here holds with was | ⟨d, ⟨target, side_, before, e, after, s, is, first, more⟩, did⟩
    · exact .inl was
    · exact .inr ⟨d, ⟨target, side_, before, e, after, s, is, .reap first, more⟩, did⟩
  | @time c m c' es slot accts rest ih =>
    intro here holds
    have same : m.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    unfold IsAdapter at here
    unfold adapterAt
    unfold IsAdapter adapterAt at ih
    rw [same] at ih
    rcases ih here holds with was | ⟨d, ⟨target, side_, before, e, after, s, is, first, more⟩, did⟩
    · exact .inl was
    · exact .inr ⟨d, ⟨target, side_, before, e, after, s, is, .time slot accts first, more⟩, did⟩

theorem other_side {q quote : Bool} (ne : q ≠ quote) : quote = !q := by
  revert q quote
  decide

theorem onlyRecordsMoveThePrice : OnlyRecordsMoveThePrice := by
  intro dep c c' history k program run here old new
  constructor
  · intro quote
    refine traced (fun a => side new quote = side a quote) (fun d => side new quote = side d.adapter.after quote) quote
      (fun d ok now => ?_) program run here rfl
    by_cases is : d.quote = quote
    · exact .inr ⟨is, now⟩
    · obtain ⟨_, _, _, kept, _⟩ := record_leaves d ok
      rw [← other_side is] at kept
      exact .inl (now.trans kept)
  · refine traced (fun a => new.average = a.average) (fun d => new.average = d.adapter.after.average) false
      (fun d ok now => ?_) program run here rfl
    cases is : d.quote
    · exact .inr ⟨rfl, now⟩
    · obtain ⟨_, _, _, _, kept, _⟩ := record_leaves d ok
      exact .inl (now.trans (kept is))

/-- A record leaves a side live only with the publication it had, or with the one just read. -/
theorem record_live (old : Side) (r : Reading) (slot : UInt64) (live : (record old r slot).live = true) :
    (old.live = true ∧ publication (record old r slot) = publication old) ∨
      (r.usable = true ∧ publication (record old r slot) = (r.id, r.price, r.conf, r.time)) := by
  unfold record at live ⊢
  split at live
  · exact nomatch live
  split at live
  · rename_i h1 h2
    rw [ite_eq_right h1, ite_eq_left h2]
    exact .inl ⟨live, rfl⟩
  split at live
  · rename_i h1 h2 h3
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    exact .inr ⟨h3, rfl⟩
  · exact nomatch live

theorem livePriceWasRecorded : LivePriceWasRecorded := by
  intro dep c c' history k quote program run here old new live
  refine (traced (fun a => (side a quote).live = true ∧ publication new = publication (side a quote))
    (fun d => ∃ r, d.Reads r ∧ r.usable = true ∧ publication new = (r.id, r.price, r.conf, r.time)) quote
    (fun d ok ⟨now, same⟩ => ?_) program run here ⟨live, rfl⟩).imp id
      fun ⟨d, recorded, r, reads⟩ => ⟨d, r, recorded, reads⟩
  obtain ⟨r, reads, noted, kept, _⟩ := record_leaves d ok
  by_cases is : d.quote = quote
  · subst is
    rw [noted] at now same
    rcases record_live _ _ _ now with ⟨was, as_⟩ | ⟨usable, as_⟩
    · exact .inl ⟨was, same.trans as_⟩
    · exact .inr ⟨rfl, r, reads, usable, same.trans as_⟩
  · rw [← other_side is] at kept
    rw [kept] at now same
    exact .inl ⟨now, same⟩

/-! ### What follows from the pages -/

section
variable {dep : Deployment} (program : dep.entrypoint = Adapter.dispatch) {c c' : Chain} {accounts : List TxAccMeta}
  {signers : List Pubkey} {data : ByteArray} {calls : List CpiCall}
  (step : EntryStep dep c (.ours accounts signers data calls) c')
include program step

/-- **The adapter calls a program, and signs for it, only in Crank.** -/
theorem callsOnlyInCrank (some_ : calls ≠ []) : ∃ d : Crank, Ran d dep c (.ours accounts signers data calls) c' := by
  rcases everyCallIsDescribed dep c c' accounts signers data calls program step with
    ⟨d, ok, _, _, _, same⟩ | crank | ⟨d, ok, _, _, _, same⟩
  · exact absurd ((TxEntry.ours.inj same).2.2.2.trans (AdapterInit.effect d ok).2.2.2.2) some_
  · exact crank
  · exact absurd ((TxEntry.ours.inj same).2.2.2.trans (AdapterRecordPromises.nothingElse d ok).2.2.2) some_

/-- **Every call whose first byte is 2 reads the adapter's own feed.** `Allowed` says that the feed account and its
owner are those that Init fixed. -/
theorem everyRecordReadsTheFeed (two : byteArrayRead data 0 = 2) : ∃ (d : Record) (r : Reading),
    Ran d dep c (.ours accounts signers data calls) c' ∧ d.Allowed ∧ d.Reads r ∧
    side d.adapter.after d.quote = record (side d.adapter.before d.quote) r d.c.slot := by
  rcases everyCallIsDescribed dep c c' accounts signers data calls program step with
    ⟨d, _, _, _, _, same⟩ | ⟨d, _, _, _, _, same⟩ | ⟨d, ran⟩
  · rw [(TxEntry.ours.inj same).2.2.1] at two
    exact absurd (d.opcode.2.symm.trans two) (by decide)
  · rw [(TxEntry.ours.inj same).2.2.1] at two
    exact absurd (d.opcode.2.symm.trans two) (by decide)
  · obtain ⟨r, reads, noted, _⟩ := record_leaves d ran.1
    exact ⟨d, r, ran, (AdapterRecordPromises.whoCan.2 d).mp ran.1, reads, noted⟩
end

/-- **A crank uses what the record stored.** If the adapter is as the record left it, the update that Core is asked for
is decided from what that record read. -/
theorem crankUsesRecord (d : Record) (e : Crank) (recorded : d.ok) (cranked : e.ok)
    (same : e.adapter.before = d.adapter.after) : ∃ r u made, d.Reads r ∧
    e.facts.side d.quote = record (side d.adapter.before d.quote) r d.c.slot ∧ e.facts.decides = .ok u ∧
    e.calls = [made] ∧ made.Is e.core.key e.asked (Audit.AdapterCrank.request u) := by
  obtain ⟨r, reads, noted, _⟩ := record_leaves d recorded
  obtain ⟨u, made, decided, one, is⟩ := AdapterCrankPromises.asksCoreForThePrice e cranked
  refine ⟨r, u, made, reads, ?_, decided, one, is⟩
  change side e.adapter.before d.quote = _
  rw [same]
  exact noted

theorem promises : Audit.AdapterHistory.Promises :=
  ⟨everyCallIsDescribed, settingsStay, onlyRecordsMoveThePrice, livePriceWasRecorded⟩

#print axioms promises

end Percolator.Oracles.Proofs.AdapterHistory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterHistory."
