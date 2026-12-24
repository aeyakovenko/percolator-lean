import LeanSVM.Verify.DslAuto
import Percolator.Oracles.Proofs.AdapterRecord
import Percolator.Oracles.Proofs.AdapterRecordHandler
import Percolator.Oracles.Proofs.AdapterRuns

/-!
# Percolator.Oracles.Proofs.AdapterRecordPromises

Op 2 of the adapter: each promise of `Audit/AdapterRecord.lean`, on the deployed dispatcher. The eight entries, one for
each format and side, are one handler with two parameters, so there is one proof.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Proofs.AdapterRecordHandler

/-- The handler of one kind of record, at the time `time`. -/
abbrev handler (quote : Bool) (format : UInt8) (time slot : UInt64) : Handler 1 (Fin 2) 2 RecordView Recorded :=
  recordHandler quote format (reader quote format) time slot

theorem handler_bounded (quote : Bool) (format : UInt8) (time slot : UInt64) :
    (handler quote format time slot).toUpdateN.Bounded := by
  refine record_bounded _ _ _ (fun x sat lim => ?_) _ _
  unfold reader
  split
  · exact customRead_bounded x sat lim
  · split
    · exact pythRead_bounded quote x sat lim
    · split
      · exact chainlinkRead_bounded x sat lim
      · exact switchboardRead_bounded x sat lim

/-- Both parameters, from the second byte of the data. -/
def isQuote (kind : UInt8) : Bool := decide (4 ≤ kind)
def formatOf (kind : UInt8) : UInt8 := if isQuote kind then kind - 4 else kind

/-- An entry of the program is this handler, for its kind. -/
def Is (kind : UInt8) (entry : Ptr → SolanaM Unit) : Prop := entry = Handler.entryTimed
  (fun now => handler (isQuote kind) (formatOf kind) now.unixTime now.slot) Handler.getClockNow PErr.aliasedAccounts

theorem kinds_are : ∀ p ∈ kinds, p.1 < 8 ∧ Is p.1 p.2 := by
  have same {quote : Bool} {format : UInt8} {read : Limits → Query (Fin 2) 2 Reading} {entry : Ptr → SolanaM Unit}
      (is : ∀ input, entry input = Handler.entryTimed
        (fun now => recordHandler quote format read now.unixTime now.slot)
        Handler.getClockNow PErr.aliasedAccounts input) (reads : read = reader quote format) :
      entry = Handler.entryTimed (fun now => handler quote format now.unixTime now.slot) Handler.getClockNow
        PErr.aliasedAccounts := by
    subst reads
    exact funext is
  intro p member
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, same (entry := recordCustomBase) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordPythBase) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordChainlinkBase) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordSwitchboardBase) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordCustomQuote) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordPythQuote) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordChainlinkQuote) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩
  · exact ⟨by decide, same (entry := recordSwitchboardQuote) (fun _ => DslEvent.verifiedBody_eq _ _) rfl⟩

theorem small {kind : UInt8} (less : kind < 8) : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨
    kind = 6 ∨ kind = 7 := by
  have := UInt8.lt_iff_toNat_lt.mp less
  simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
  omega

theorem kind_listed {kind : UInt8} (less : kind < 8) : ∃ entry, (kind, entry) ∈ kinds := by
  rcases small less with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [kinds]

section
variable (d : Record)

theorem adapter_sat : adapterSpec.Sat d.inputs 0 ↔
    d.adapter.writable ∧ IsRecord d.adapter.old d.pid Rec.Adapter.size Rec.Adapter.marker := by
  refine (d.sat_record 0 adapterSpec (size := Rec.Adapter.size) (marker := MAGIC_ADAPTER) rfl rfl rfl rfl
    (UInt64.le_refl _)).trans ?_
  exact ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, nofun, h.2⟩⟩

/-- What the handler finds in the two accounts, in the words of the page. -/
theorem finds {v : RecordView}
    (read : (handler d.quote d.format d.c.unixTimestamp d.c.slot).read.eval d.inputs = .ok v) :
    (d.quote = true → d.adapter.before.flags &&& FLAG_HAS_QUOTE ≠ 0) ∧
    feedOf d.adapter.before d.quote = (d.format, d.feed.key, d.feed.old.owner) ∧ d.Reads v.reading := by
  obtain ⟨flags, format, key, owner, reading, _⟩ := read_ok read
  refine ⟨flags, ?_, reading⟩
  unfold feedOf
  revert format key owner
  cases d.quote
  all_goals
    intro format key owner
    exact Prod.ext format (Prod.ext key.symm owner.symm)

/-- And the other way round. -/
theorem found {r : Reading} (flags : d.quote = true → d.adapter.before.flags &&& FLAG_HAS_QUOTE ≠ 0)
    (feed : feedOf d.adapter.before d.quote = (d.format, d.feed.key, d.feed.old.owner)) (reads : d.Reads r) :
    ∃ v, (handler d.quote d.format d.c.unixTimestamp d.c.slot).read.eval d.inputs = .ok v := by
  have feed : byteArrayRead (d.inputs.acct 0).data
        (if d.quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat = d.format ∧
      d.inputs.key 1 = (Key.field 0 (if d.quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff)).get
        d.inputs ∧
      (d.inputs.acct 1).owner = (Key.field 0
        (if d.quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff)).get d.inputs := by
    unfold feedOf at feed
    revert feed
    cases d.quote
    all_goals
      intro feed
      exact ⟨congrArg Prod.fst feed, (congrArg (·.2.1) feed).symm, (congrArg (·.2.2) feed).symm⟩
  let a := d.adapter.before
  refine ⟨⟨⟨side a d.quote, ⟨a.average, a.movedAt⟩⟩, a.ewmaAlphaBps, a.ewmaMaxDevBps, r⟩, ?_⟩
  change (recordRead d.quote d.format d.c.unixTimestamp d.c.slot (reader d.quote d.format)).eval d.inputs = _
  unfold recordRead
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr ?_, ?_⟩
  · by_cases q : d.quote = true
    · have := flags q
      simp only [q, Bool.not_true, Bool.false_or]
      exact bne_iff_ne.mpr this
    · simp [q]
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (beq_iff_eq.mpr feed.1), ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (decide_eq_true feed.2.1), ?_⟩
  refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
  refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (decide_eq_true feed.2.2), ?_⟩
  refine Query.query_bind.mpr ⟨_, side_run d.quote d.inputs, ?_⟩
  iterate 6 (refine Query.query_bind.mpr ⟨_, rfl, ?_⟩)
  exact Query.query_bind.mpr ⟨r, reads, rfl⟩
end

/-- A successful record ran the handler of its kind. -/
theorem ran_kind {n : Nat} (d : Attempt Adapter.dispatch 2 n) (ok : d.ok) :
    2 ≤ d.ix.size ∧ byteArrayRead d.ix 1 < 8 ∧ RanCalling (Handler.entry
      (handler (isQuote (byteArrayRead d.ix 1)) (formatOf (byteArrayRead d.ix 1)) d.c.unixTimestamp)
      getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨long, entry, member, ran⟩ := record_row d.fits (d.ran_routed routedRecord ok)
  obtain ⟨less, is⟩ := kinds_are _ member
  dsimp only [Is] at less is
  subst is
  exact ⟨long, less, Handler.untimed (fun now => handler (isQuote (byteArrayRead d.ix 1))
    (formatOf (byteArrayRead d.ix 1)) now.unixTime now.slot) d.fits ran⟩

/-- All that a successful record says of itself. -/
theorem did (d : Record) (ok : d.ok) : d.Allowed ∧ d.calls = [] ∧ ∃ r, d.Reads r ∧
    WroteBut d.c d.committed d.pid
      [(d.adapter.key, (Rec.Adapter.set (puts d.quote d.adapter.before r d.c.slot)).words)] [] := by
  obtain ⟨long, less, ran⟩ := ran_kind d ok
  obtain ⟨_, v, new, b, _, _, _, sat, read, computed, _, slots, _⟩ :=
    Handler.ran (handler d.quote d.format d.c.unixTimestamp) (safe _ _) (handler_bounded _ _ _ _) d.fits ran
  obtain ⟨_, v', new', _, _, read', computed', _, noCalls, wrote⟩ :=
    Handler.ran_quiet (handler d.quote d.format d.c.unixTimestamp) (safe _ _) (handler_bounded _ _ _ _)
      (fun _ _ _ _ => rfl) d.fits ran
  obtain ⟨writable, record_⟩ := (adapter_sat d).mp (sat (0, adapterSpec) (.head _))
  obtain ⟨flags, feed, reads⟩ := finds d read
  refine ⟨⟨long, less, fun same => ?_, writable, record_, flags, feed, _, reads⟩, noCalls, v'.reading,
    (finds d read').2.2, ?_⟩
  · have zero := (slots 0).1
    have one := (slots 1).1
    have := (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex 2 d.enough 0).isLt
      (prefixIndex 2 d.enough 1).isLt (b.hNonDup _ zero) (b.hNonDup _ one) same)
    exact absurd this (show (0 : Nat) ≠ 1 by decide)
  · obtain rfl : _ = new' := Except.ok.inj computed'
    have words := fields_eq read'
    have wrote : WroteBut d.c d.committed d.pid [(d.adapter.key, ((handler d.quote d.format d.c.unixTimestamp
      d.c.slot).fields 0 v' d.c.slot (v'.after d.quote d.c.slot)).words)] [] := wrote
    rw [words] at wrote
    exact wrote

theorem works (d : Record) (may : d.Allowed) : d.ok := by
  obtain ⟨long, less, apart, writable, record_, flags, feed, r, reads⟩ := may
  obtain ⟨v, read⟩ := found d flags feed reads
  have unique : ((d.metas.take 2).map TxAccMeta.key).Nodup := by
    have two : (d.metas.take 2).map TxAccMeta.key = [d.adapter.key, d.feed.key] := by
      refine List.ext_getElem (by simp [Nat.min_eq_left d.enough]) fun i hi hj => ?_
      simp only [List.getElem_map, List.getElem_take]
      match i, hj with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [two]
    exact List.nodup_cons.mpr ⟨fun h => apart (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩
  have sat : ∀ p ∈ (handler d.quote d.format d.c.unixTimestamp d.c.slot).specs, p.2.Sat d.inputs p.1 := by
    intro p member
    rw [List.mem_singleton.mp member]
    exact (adapter_sat d).mpr ⟨writable, record_⟩
  obtain ⟨_, _, _, post, ran, _, _⟩ := Handler.works_no_call (handler d.quote d.format d.c.unixTimestamp) (safe _ _)
    (handler_bounded _ _ _ _)
    { progId := d.pid, isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True, entrypoint := Handler.entry (handler d.quote d.format d.c.unixTimestamp)
        getClockSlot PErr.aliasedAccounts }
    (dupErr := PErr.aliasedAccounts) (ms := d.metas) (sg := d.sg) (ix := d.ix) (c := d.c) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough unique long sat (fun _ no => nomatch no) read rfl
    (fun _ => rfl)
  obtain ⟨entry, member⟩ := kind_listed less
  refine ⟨post, ?_⟩
  rw [d.at_start routedRecord]
  rw [record_run (pid := d.pid) (st := d.start) d.fits rfl, ite_eq_left long]
  refine (CheckedDispatch.selectOp_iff (by decide)).mpr ⟨entry, member, ?_⟩
  rw [show entry = _ from (kinds_are _ member).2]
  exact (Handler.entryTimed_start (fun now => handler d.quote d.format now.unixTime now.slot) PErr.aliasedAccounts
    d.cpi d.linked d.returns d.fits d.enough unique).trans ran

theorem whoCan : WhoCan :=
  ⟨fun d ok => (Handler.ran _ (safe _ _) (handler_bounded _ _ _ _) d.fits (ran_kind d ok).2.2).1,
    fun d => ⟨fun ok => (did d ok).1, works d⟩⟩

section
variable (d : Record) (ok : d.ok)
include ok

theorem adapter_new {r : Reading}
    (wrote : WroteBut d.c d.committed d.pid
      [(d.adapter.key, (Rec.Adapter.set (puts d.quote d.adapter.before r d.c.slot)).words)] []) :
    d.adapter.new = { d.adapter.old with
      data := DslLifecycle.applyWordsBytes d.adapter.old.data
        (Rec.Adapter.set (puts d.quote d.adapter.before r d.c.slot)).words } := by
  have new := d.newData ok wrote (i := RecordAccounts.adapter) (.head _) List.not_mem_nil
    (did d ok).1.2.2.2.2.1.1 Rec.Adapter.readBytes
  rwa [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at new
end

theorem notes : NotesTheFeed := fun d ok => by
  obtain ⟨may, _, r, reads, wrote⟩ := did d ok
  refine ⟨r, reads, ?_⟩
  change Rec.Adapter.readBytes d.adapter.new.data = _
  rw [adapter_new d ok wrote]
  refine (Rec.Adapter.readBytes_set _ _ (Nat.le_of_eq may.2.2.2.2.1.2.2.1.symm)).trans ?_
  unfold puts withSide
  change _ = _
  cases d.quote
  all_goals rfl

theorem nothingElse : NothingElse := fun d ok => by
  obtain ⟨may, noCalls, r, _, wrote⟩ := did d ok
  obtain ⟨live, owned, size, marker⟩ := may.2.2.2.2.1
  have only := d.onlyData ok wrote (i := RecordAccounts.adapter) (.head _) List.not_mem_nil live Rec.Adapter.readBytes
  have new := adapter_new d ok wrote
  refine ⟨d.onlyChanges wrote (fun _ listed => ?_) (fun _ no => nomatch no), only, ⟨?_, ?_, only.2.2.trans size, ?_⟩,
    noCalls⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp listed))
  · rw [new]
    exact live
  · rw [new]
    exact owned
  · rw [new]
    exact Rec.Adapter.set_marker _ _ (Nat.le_of_eq size.symm) marker

theorem promises : Promises :=
  ⟨whoCan, notes, nothingElse, AdapterRecord.noted, AdapterRecord.movesWhen,
    AdapterRecord.newAverage, AdapterRecord.staysSound, AdapterRuns.recordExample⟩

end Percolator.Oracles.Proofs.AdapterRecordPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRecordPromises."
