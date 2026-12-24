import Percolator.Oracles.Audit.AdapterRecordProgram
import Percolator.Oracles.Proofs.AdapterRecordImpl
import Percolator.Oracles.Proofs.ChainlinkBounds

/-! `Recorded` from `Handler.ran`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Oracles.Audit.AdapterRecordProgram

example (input : Ptr) : recordPythBase input = Handler.entryTimed
    (fun now => recordHandler false FEED_PYTH_V2 (fun lim => pythReading lim false) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input := DslEvent.verifiedBody_eq _ _

variable {quote : Bool} {format : UInt8} {read : Limits → Query (Fin 2) 2 Reading}

def adapterSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := Rec.Adapter.size,
    exactSize := some Rec.Adapter.size, tag := some (0, MAGIC_ADAPTER) }

theorem safe (time now : UInt64) : (recordHandler quote format read time now).toUpdateN.Safe := by
  refine (recordHandler quote format read time now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => adapterSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  cases quote <;>
  · simp only [recordHandler, putSide, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
      List.not_mem_nil, or_false, Bool.false_eq_true, ↓reduceIte]
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [adapterSpec]
      decide

theorem bind_inv {α β : Type} {q : Query (Fin 2) 2 α} {f : α → Query (Fin 2) 2 β} {x : Query.Inputs (Fin 2)} {y : β}
    (h : (q >>= f).eval x = .ok y) : ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok y at h
  cases e : q.eval x with
  | error => rw [e] at h; exact nomatch h
  | ok a => rw [e] at h; exact ⟨a, rfl, h⟩

theorem check_inv {b : Bool} {err : UInt64} {x : Query.Inputs (Fin 2)} {u : Unit}
    (h : (Query.check (l := 2) (ι := Fin 2) b err).eval x = .ok u) : b = true := by
  change (if b then Except.ok () else .error err) = .ok u at h
  cases b
  · exact nomatch h
  · rfl

theorem word_inv {i : Fin 2} {o v : UInt64} {x : Query.Inputs (Fin 2)}
    (h : (Query.word (l := 2) i o).eval x = .ok v) : byteArrayReadU64 (x.acct i).data o.toNat = v :=
  Except.ok.inj h

theorem byte_inv {i : Fin 2} {o : UInt64} {v : UInt8} {x : Query.Inputs (Fin 2)}
    (h : (Query.byte (l := 2) i o).eval x = .ok v) : byteArrayRead (x.acct i).data o.toNat = v :=
  Except.ok.inj h

theorem same_inv {a b : Key (Fin 2)} {v : Bool} {x : Query.Inputs (Fin 2)}
    (h : (Query.same (l := 2) a b).eval x = .ok v) : decide (a.get x = b.get x) = v :=
  Except.ok.inj h

theorem side_inv {at_ : UInt64} {x : Query.Inputs (Fin 2)} {s : Side}
    (h : (sideQ (l := 2) (0 : Fin 2) at_).eval x = .ok s) : s = sideOf (x.acct 0).data at_ := by
  unfold sideQ at h
  obtain ⟨_, a, h⟩ := bind_inv h
  obtain ⟨_, b, h⟩ := bind_inv h
  obtain ⟨_, c, h⟩ := bind_inv h
  obtain ⟨_, d, h⟩ := bind_inv h
  obtain ⟨_, e, h⟩ := bind_inv h
  obtain ⟨_, f, h⟩ := bind_inv h
  obtain ⟨_, g, h⟩ := bind_inv h
  cases word_inv a; cases word_inv b; cases word_inv c; cases word_inv d
  cases word_inv e; cases word_inv f; cases word_inv g
  exact (Except.ok.inj h).symm

/-- What the reads of `recordRead` found. -/
theorem read_ok {time now : UInt64} {x : Query.Inputs (Fin 2)} {v : RecordView}
    (h : (recordRead quote format time now read).eval x = .ok v) :
    let d := (x.acct 0).data
    (quote = true → byteArrayRead d Rec.Adapter.flagsOff.toNat &&& FLAG_HAS_QUOTE ≠ 0) ∧
    byteArrayRead d (if quote then Rec.Adapter.quoteFeedTypeOff else Rec.Adapter.feedTypeOff).toNat = format ∧
    x.key 1 = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOff else Rec.Adapter.feedAccountOff)).get x ∧
    (x.acct 1).owner = (Key.field 0 (if quote then Rec.Adapter.quoteFeedOwnerOff else Rec.Adapter.feedOwnerOff)).get x ∧
    (read ⟨⟨now, time⟩, wordAt d Rec.Adapter.maxFeedAgeOff,
        wordAt d Rec.Adapter.maxConfBpsOff⟩).eval x = .ok v.reading ∧
    v.before.side = sideOf d (sideAt quote) ∧ v.before.average.value = wordAt d Rec.Adapter.averageOff ∧
    v.before.average.movedAt = wordAt d Rec.Adapter.movedAtOff ∧ v.alpha = wordAt d Rec.Adapter.ewmaAlphaBpsOff ∧
    v.maxDev = wordAt d Rec.Adapter.ewmaMaxDevBpsOff := by
  unfold recordRead at h
  obtain ⟨flags, hflags, h⟩ := bind_inv h
  obtain ⟨_, c1, h⟩ := bind_inv h
  obtain ⟨kind, hkind, h⟩ := bind_inv h
  obtain ⟨_, c2, h⟩ := bind_inv h
  obtain ⟨s1, hs1, h⟩ := bind_inv h
  obtain ⟨_, c3, h⟩ := bind_inv h
  obtain ⟨s2, hs2, h⟩ := bind_inv h
  obtain ⟨_, c4, h⟩ := bind_inv h
  obtain ⟨side, hside, h⟩ := bind_inv h
  obtain ⟨value, hvalue, h⟩ := bind_inv h
  obtain ⟨movedAt, hmoved, h⟩ := bind_inv h
  obtain ⟨alpha, halpha, h⟩ := bind_inv h
  obtain ⟨maxDev, hdev, h⟩ := bind_inv h
  obtain ⟨maxAge, hage, h⟩ := bind_inv h
  obtain ⟨maxConf, hconf, h⟩ := bind_inv h
  obtain ⟨reading, hread, h⟩ := bind_inv h
  cases Except.ok.inj h
  cases byte_inv hflags; cases byte_inv hkind
  cases same_inv hs1; cases same_inv hs2
  cases word_inv hvalue; cases word_inv hmoved; cases word_inv halpha; cases word_inv hdev
  cases word_inv hage; cases word_inv hconf
  have k1 := check_inv c1
  have k2 := check_inv c2
  have k3 := check_inv c3
  have k4 := check_inv c4
  refine ⟨?_, by simpa using k2, of_decide_eq_true k3, of_decide_eq_true k4, hread, side_inv ?_,
    rfl, rfl, rfl, rfl⟩
  · intro q; subst q; simpa using k1
  · cases quote <;> exact hside

theorem fields_eq {time now : UInt64} {x : Query.Inputs (Fin 2)} {v : RecordView}
    (h : (recordRead quote format time now read).eval x = .ok v) :
    ((recordHandler quote format read time now).fields 0 v now (v.after quote now)).words =
      (written quote (x.acct 0).data v.reading now).words := by
  obtain ⟨_, _, _, _, _, side, value, movedAt, alpha, dev⟩ := read_ok h
  simp only [recordHandler, written, putSide, Percolator.Oracles.Proofs.AdapterRecordImpl.after_eq, average,
    ← side, ← value, ← movedAt, ← alpha, ← dev]
  cases quote
  · simp only [sideAt, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases moves v.before.side v.reading <;> rfl
  · rfl

/-- `Recorded` for any entry that is `recordHandler` at the clock, given that its reads stay inside the accounts. -/
theorem recorded (entry : Ptr → SolanaM Unit)
    (is : ∀ input, entry input = Handler.entryTimed
      (fun now => recordHandler quote format read now.unixTime now.slot)
      Handler.getClockNow PErr.aliasedAccounts input)
    (bounded : ∀ time now, (recordHandler quote format read time now).toUpdateN.Bounded) :
    Recorded entry quote format read := by
  intro c c' ms sg ix pid calls bounds success
  rw [show entry = fun input => Handler.entryTimed
    (fun now => recordHandler quote format read now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input from funext is] at success
  have timed := Handler.untimed _ bounds success
  obtain ⟨count, v, new, b, before, done, saw, sat, inner, computed, _, _, _, _, _, noCalls, _, _,
    _, _, _, wrote, stepped, accts, slot, called⟩ :=
    Handler.ran (fun now => recordHandler quote format read c.unixTimestamp now) (safe _ _) (bounded _ _) bounds timed
  have same : done = before := by
    change (pure () : SolanaM Unit) before = .ok () done at stepped
    cases stepped; rfl
  subst done
  have new_eq : new = v.after quote c.slot := (Except.ok.inj computed).symm
  subst new
  have cfg : adapterSpec.Sat _ 0 := sat (0, adapterSpec) (List.Mem.head _)
  obtain ⟨flags, format_ok, key, owner, hread, _⟩ := read_ok inner
  refine ⟨_, v.reading, saw, ⟨?_, ?_, ?_, ?_, flags, format_ok, key, owner, hread⟩, by rw [called, noCalls], ?_⟩
  · exact cfg.writable rfl
  · exact cfg.owner
  · exact cfg.exactSize _ rfl
  · exact cfg.tag _ _ rfl
  · have w : Wrote c c' pid [(_, _)] := { wrote with
      written := fun p h a found => (accts _).trans (wrote.written p h a found)
      kept := fun k a found h => (accts _).trans (wrote.kept k a found h)
      others := fun k h => by
        have := wrote.others k h
        unfold Chain.acctOrEmpty at this ⊢
        rw [accts]
        exact this
      slot := slot }
    rw [← fields_eq inner]
    exact w

theorem customBase_bounded (time now : UInt64) :
    (recordHandler false FEED_CUSTOM customReading time now).toUpdateN.Bounded := by
  refine (recordHandler false FEED_CUSTOM customReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead false FEED_CUSTOM time now customReading).bounded x
  unfold recordRead sideQ customReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem customQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_CUSTOM customReading time now).toUpdateN.Bounded := by
  refine (recordHandler true FEED_CUSTOM customReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead true FEED_CUSTOM time now customReading).bounded x
  unfold recordRead sideQ customReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem pythBase_bounded (time now : UInt64) :
    (recordHandler false FEED_PYTH_V2 (fun lim => pythReading lim false) time now).toUpdateN.Bounded := by
  refine (recordHandler false FEED_PYTH_V2 (fun lim => pythReading lim false) time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead false FEED_PYTH_V2 time now (fun lim => pythReading lim false)).bounded x
  unfold recordRead sideQ pythReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem pythQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_PYTH_V2 (fun lim => pythReading lim true) time now).toUpdateN.Bounded := by
  refine (recordHandler true FEED_PYTH_V2 (fun lim => pythReading lim true) time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead true FEED_PYTH_V2 time now (fun lim => pythReading lim true)).bounded x
  unfold recordRead sideQ pythReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem chainlinkBase_bounded (time now : UInt64) :
    (recordHandler false FEED_CHAINLINK chainlinkReading time now).toUpdateN.Bounded := by
  refine (recordHandler false FEED_CHAINLINK chainlinkReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead false FEED_CHAINLINK time now chainlinkReading).bounded x
  unfold recordRead sideQ chainlinkReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem chainlinkQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_CHAINLINK chainlinkReading time now).toUpdateN.Bounded := by
  refine (recordHandler true FEED_CHAINLINK chainlinkReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead true FEED_CHAINLINK time now chainlinkReading).bounded x
  unfold recordRead sideQ chainlinkReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem switchboardBase_bounded (time now : UInt64) :
    (recordHandler false FEED_SWITCHBOARD switchboardReading time now).toUpdateN.Bounded := by
  refine (recordHandler false FEED_SWITCHBOARD switchboardReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead false FEED_SWITCHBOARD time now switchboardReading).bounded x
  unfold recordRead sideQ switchboardReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem switchboardQuote_bounded (time now : UInt64) :
    (recordHandler true FEED_SWITCHBOARD switchboardReading time now).toUpdateN.Bounded := by
  refine (recordHandler true FEED_SWITCHBOARD switchboardReading time now).toVerifiedHandlerN.bounded
    (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  change (recordRead true FEED_SWITCHBOARD time now switchboardReading).bounded x
  unfold recordRead sideQ switchboardReading
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index_if _ _) _ (by assumption) (by decide)

theorem recordProgram : RecordProgram where
  customBase := recorded recordCustomBase (fun _ => DslEvent.verifiedBody_eq _ _) customBase_bounded
  customQuote := recorded recordCustomQuote (fun _ => DslEvent.verifiedBody_eq _ _) customQuote_bounded
  pythBase := recorded recordPythBase (fun _ => DslEvent.verifiedBody_eq _ _) pythBase_bounded
  pythQuote := recorded recordPythQuote (fun _ => DslEvent.verifiedBody_eq _ _) pythQuote_bounded
  chainlinkBase := recorded recordChainlinkBase (fun _ => DslEvent.verifiedBody_eq _ _) chainlinkBase_bounded
  chainlinkQuote := recorded recordChainlinkQuote (fun _ => DslEvent.verifiedBody_eq _ _) chainlinkQuote_bounded
  switchboardBase := recorded recordSwitchboardBase (fun _ => DslEvent.verifiedBody_eq _ _) switchboardBase_bounded
  switchboardQuote := recorded recordSwitchboardQuote (fun _ => DslEvent.verifiedBody_eq _ _) switchboardQuote_bounded

end Percolator.Oracles.Proofs.AdapterRecordProgram
