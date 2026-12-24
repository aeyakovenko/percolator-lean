import Percolator.HistoryEffect
import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.AdapterHistory
import Percolator.Oracles.Proofs.EwmaCrankReal

/-!
# Percolator.Oracles.Proofs.EwmaHistory

From the pages of the three instructions of the EWMA oracle to every history.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaHistory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.WitnessKit
open LeanSVM.Input LeanSVM.Verify.TxForward
open Percolator Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Oracles.Abi Percolator.HistoryKit
open Percolator.Oracles.Audit.EwmaInit (Init)
open Percolator.Oracles.Audit.EwmaCrank (Crank)
open Percolator.Oracles.Audit.EwmaSettle (Settle)
open Percolator.Oracles.Audit.EwmaOracle
open Percolator.Oracles.Proofs.AdapterHistory (reaped)

/-! ### Which instruction it was -/

/-- An Init has at least five accounts. -/
theorem init_count {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling EwmaOracle.init c ms sg ix pid c' calls) : 5 ≤ ms.length := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩ := ran
  rw [EwmaInit.init_run bounds same] at done
  split at done
  rotate_left
  · exact nomatch done
  simp only [CheckedDispatch.selectOp] at done
  split at done
  · have run : RanCalling initOraclePlain c ms sg ix pid c' calls :=
      ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after, recorded⟩
    rw [EwmaInit.plain_eq] at run
    exact Nat.le_of_eq (RanCalling.exactly bounds run (by decide)).1.symm
  split at done
  · have run : RanCalling initOracleSettle c ms sg ix pid c' calls :=
      ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after, recorded⟩
    rw [EwmaInit.settle_eq] at run
    have := (RanCalling.exactly bounds run (by decide)).1
    omega
  · exact nomatch done

theorem everyCallIsDescribed : EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program entry step
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program
  subst program
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have ran : RanCalling EwmaOracle.dispatch c ms sg ix progId c' calls := ran
  rw [EwmaInit.dispatch_eq] at ran
  obtain ⟨long, handler, member, run⟩ := RanCalling.row bounds ran
  have go (op : UInt8) (n : Nat) (byte : byteArrayRead ix 0 = op) (enough : n ≤ ms.length) :
      ∃ d : Attempt EwmaOracle.dispatch op n,
        Ran d ⟨progId, EwmaOracle.dispatch, offCurve, progPda, user, pda⟩ c entry c' := by
    obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ := Attempt.ofStepAt step ⟨long, byte⟩ enough
    exact ⟨a, ok, pid, chain, committed, by rw [metas, signers, data, made]⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨byte, rfl⟩ | ⟨byte, rfl⟩ | ⟨byte, rfl⟩
  · exact .inl (go 0 5 byte (init_count bounds run))
  · obtain ⟨a, ok, _, _, _, same⟩ := go 1 0 byte (Nat.zero_le _)
    have five := EwmaCrankPromises.whoCan.1 a ok
    rw [← (TxEntry.ours.inj same).1] at five
    exact .inr (.inl (go 1 5 byte five))
  · obtain ⟨a, ok, _, _, _, same⟩ := go 2 0 byte (Nat.zero_le _)
    have four := EwmaSettlePromises.whoCan.1 a ok
    rw [← (TxEntry.ours.inj same).1] at four
    exact .inr (.inr (go 2 4 byte four))

/-- Empty data and every first byte from 3 up are refused before any call, whatever the accounts are and whatever a
called program would do. -/
theorem unknownRefused {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (unknown : ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) : ∃ e, EwmaOracle.dispatch ACC_MEM_LO st = .err e st := by
  by_cases some_ : 0 < ix.size
  · have big := UInt8.le_iff_toNat_le.mp (unknown.resolve_left (Nat.ne_of_gt some_))
    have other (k : UInt8) (small : k.toNat < 3) : byteArrayRead ix 0 ≠ k := fun is => by
      rw [is] at big
      exact Nat.not_le_of_lt small big
    refine ⟨PErr.invalidInstruction, EwmaHandler.first_byte (op := byteArrayRead ix 0)
      (run := fun _ => SolanaM.fail PErr.invalidInstruction) (fun st => ?_) c ms sg ix pid st bounds same some_ rfl⟩
    simp only [CheckedDispatch.selectOp, beq_iff_eq, ite_eq_right (other 0 (by decide)),
      ite_eq_right (other 1 (by decide)), ite_eq_right (other 2 (by decide))]
  · have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
      LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
    rw [show EwmaOracle.dispatch ACC_MEM_LO st = CheckedDispatch.dispatchRows
        [(0, EwmaOracle.init), (1, handleCrank), (2, handleTriggerSettle)] PErr.invalidInstruction ACC_MEM_LO st from
      congrFun (DslEvent.verifiedBody_eq _ _ : EwmaOracle.dispatch ACC_MEM_LO = _) st]
    unfold CheckedDispatch.dispatchRows
    rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
    dsimp only
    rw [show ix.size = 0 by omega]
    exact ⟨_, rfl⟩

/-! ### One entry -/

/-- What may change in an oracle: not its settings, and once it has left the live state, not the settled price. -/
def Kept (old new : Rec.Oracle) : Prop :=
  settings new = settings old ∧
  (old.state ≠ STATE_LIVE → new.state ≠ STATE_LIVE ∧ new.settledPrice = old.settledPrice)

theorem crank_keeps (d : Crank) (ok : d.ok) : Kept d.oracle.before d.oracle.after := by
  obtain ⟨o, _, _, _, _, after⟩ := EwmaCrankPromises.asksCoreForThePrice d ok
  dsimp only at after
  rw [after]
  refine ⟨rfl, fun out => ⟨?_, rfl⟩⟩
  change (if o.done then STATE_TERMINATED else d.oracle.before.state) ≠ STATE_LIVE
  split
  · decide
  · exact out

theorem settle_keeps (d : Settle) (ok : d.ok) : Kept d.oracle.before d.oracle.after := by
  obtain ⟨s, may, after⟩ := EwmaSettlePromises.storesThePrice d ok
  rw [after]
  exact ⟨rfl, fun out => absurd may.2.2.2.2.2.2.2.2.1 out⟩

/-- An oracle stays one, and what is fixed in it stays. -/
theorem one_entry {dep : Deployment} (program : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain} {e : TxEntry}
    {k : Pubkey} (step : EntryStep dep c e c') (here : IsOracle c dep.progId k) :
    IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
  have same (is : c'.acctOrEmpty k = c.acctOrEmpty k) :
      IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
    unfold IsOracle oracleAt
    rw [is]
    exact ⟨here, rfl, fun out => ⟨out, rfl⟩⟩
  cases e with
  | ours ms sg ix calls =>
    rcases everyCallIsDescribed dep c c' ms sg ix calls program step with
      ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ok, pid, start, stop, _⟩
    · refine same ?_
      rw [← stop, ← start]
      refine (EwmaInit.effect d ok).2.2.2.1 k fun listed => ?_
      have marker := (EwmaInit.onlyIf d ok).fresh.2.2.2
      have mine := here.2.2.2
      rw [← start, List.mem_singleton.mp listed] at mine
      exact absurd (marker.symm.trans mine) (by decide)
    · obtain ⟨only, _, record⟩ := EwmaCrankPromises.nothingElse d ok
      by_cases target : d.oracle.key = k
      · subst target
        have left : c'.acctOrEmpty d.oracle.key = d.oracle.new := by
          rw [← stop]
          exact (d.after_survivor ok record.1).symm
        unfold IsOracle oracleAt
        rw [left, ← pid, ← start]
        exact ⟨record, crank_keeps d ok⟩
      · refine same ?_
        rw [← stop, ← start]
        refine only k fun listed => ?_
        rcases List.mem_cons.mp listed with is | listed
        · exact target is.symm
        have marker := ((EwmaCrankPromises.whoCan.2 d).1 ok).1.2.2.2.2.2.1.2.2.2
        have mine := here.2.2.2
        rw [← start, List.mem_singleton.mp listed] at mine
        exact absurd (marker.symm.trans mine) (by decide)
    · obtain ⟨only, _, record, _⟩ := EwmaSettlePromises.nothingElse d ok
      by_cases target : d.oracle.key = k
      · subst target
        have left : c'.acctOrEmpty d.oracle.key = d.oracle.new := by
          rw [← stop]
          exact (d.after_survivor ok record.1).symm
        unfold IsOracle oracleAt
        rw [left, ← pid, ← start]
        exact ⟨record, settle_keeps d ok⟩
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
        unfold IsOracle oracleAt
        rw [now, old]
        refine ⟨⟨fun z => live (UInt64.toNat_inj.mp ?_), own, size, marker⟩, rfl, fun out => ⟨out, rfl⟩⟩
        change lam = 0 at z
        rw [z] at more
        exact Nat.le_zero.mp more

/-! ### Every history -/

theorem kept {dep : Deployment} (program : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain}
    {history : List TxEntry} {k : Pubkey} (run : HistoryPath (EntryStep dep) c history c') :
    IsOracle c dep.progId k → IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
  induction run with
  | nil _ => exact fun here => ⟨here, rfl, fun out => ⟨out, rfl⟩⟩
  | entry step _ ih =>
    intro here
    obtain ⟨next, settings_, price⟩ := one_entry program step here
    obtain ⟨last, settings', price'⟩ := ih next
    refine ⟨last, settings'.trans settings_, fun out => ?_⟩
    obtain ⟨out', is⟩ := price out
    exact ⟨(price' out').1, (price' out').2.trans is⟩
  | reap _ ih =>
    intro here
    have same := reaped here.1
    unfold IsOracle at here
    unfold IsOracle oracleAt at ih ⊢
    rw [same] at ih
    exact ih here
  | @time c m _ _ _ accts _ ih =>
    intro here
    have same : m.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    unfold IsOracle at here
    unfold IsOracle oracleAt at ih ⊢
    rw [same] at ih
    exact ih here

theorem settingsStay : SettingsStay := fun _ _ _ _ _ program run here =>
  ⟨(kept program run here).1, (kept program run here).2.1⟩

theorem settledPriceIsFinal : SettledPriceIsFinal := fun _ _ _ _ _ program run here => (kept program run here).2.2

/-! ### An oracle from a blank record: Init, then a settlement -/

/-- A blank record of the program, a market that takes its prices from the record's authority, and a price feed. -/
def start : Chain :=
  mkChain
    [ (ewoCfgKey,  ⟨ewoCfgKey, ewoPid, 1, mkZeroBytes Rec.Oracle.size.toNat, false⟩)
    , (ewoMktKey,  mkEwoMarketAcct 100_000 100)
    , (ewoLiveKey, mkEwoFeedAcct 110_000 10 210)
    , (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    100

/-- Terminal mode, custom feeds, expiry at slot 200. -/
def initIx : ByteArray :=
  ⟨#[0, 0, MODE_TERMINAL, FEED_CUSTOM, FEED_CUSTOM] ++
    ([500, 100, 500, 100_000, 200, 10_000, 500_000, 100, 500].flatMap (u64ToLeBytes ·)).toArray ++
    (List.replicate 64 0).toArray⟩

def initMetas : List TxAccMeta :=
  [⟨ewoCfgKey, true⟩, ⟨ewoPdaKey, false⟩, ⟨ewoPercKey, false⟩, ⟨ewoMktKey, false⟩, ⟨ewoLiveKey, false⟩]

def initCall : Init :=
  call EwmaOracle.dispatch ewoPid 0 5 start initMetas [ewoCfgKey] initIx (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- The record that `Init` writes: the authority has the bump 255, and the market's funding decays in 200 slots. -/
def oracle : ChainAcct :=
  let words := (Rec.Oracle.init (initCall.record ewoPdaBump)).words
  ⟨ewoCfgKey, ewoPid, 1, applyFast (mkZeroBytes Rec.Oracle.size.toNat) words, false⟩

def made : Chain := update start [oracle]

/-- The chain after `Init`, at slot 220. -/
def later : Chain := { made with slot := 220 }

/-- Nobody's address is off the curve here, and everybody can sign. -/
def dep : Deployment := Deployment.anyone ewoPid EwmaOracle.dispatch (fun _ => False) (fun _ => False)

theorem init_plan : (initPlan initCall.args initCall.mkt).eval = .ok 200 := by decide +kernel

theorem init_ok : initCall.ok := by
  refine (EwmaInit.whoCan initCall).mpr
    ⟨?_, ?_, ?_, ?_, (EwmaInit.accepted init_plan).1, ?_, ?_, canonical ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals facts!

/-- What an `Init` leaves, once its bump is known. -/
theorem init_writes (d : Init) (ok : d.ok) {bump : UInt8}
    (known : (tryFindPda (Audit.EwmaInit.seeds d.oracle.key) (pubkeyToBytes d.pid)).map (·.2) = some bump)
    (live : (d.c.acctOrEmpty d.oracle.key).lamports ≠ 0) :
    d.committed.acctOrEmpty d.oracle.key = { d.c.acctOrEmpty d.oracle.key with
      data := applyFast (d.c.acctOrEmpty d.oracle.key).data (Rec.Oracle.init (d.record bump)).words } ∧
    d.OnlyChanges [d.oracle.key] := by
  obtain ⟨_, bump', r⟩ := EwmaInit.ran d ok
  obtain rfl : bump' = bump := by
    rw [r.canonical] at known
    exact Option.some.inj known
  have wrote := r.wrote
  rw [r.record] at wrote
  have wrote : WroteBut _ _ _ _ [] := .of_agree wrote (fun _ _ => rfl) wrote.slot
  exact ⟨wrote_at wrote (List.Mem.head _) List.not_mem_nil live, Attempt.onlyChanges wrote (by simp) (by simp)⟩

theorem init_leaves : initCall.committed = made := by
  obtain ⟨now, only⟩ := init_writes initCall init_ok (bump := ewoPdaBump) (by decide +kernel)
    (by decide +kernel)
  refine committed_update init_ok ?_ only (by decide)
  exact List.forall_mem_cons.mpr ⟨now, nofun⟩

theorem settle_fits : AgaveTxBounds later ewoSettleMetas [] ⟨#[2, FEED_CUSTOM]⟩ :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

def settleCall : Settle := EwmaRuns.settleOn later FEED_CUSTOM settle_fits

theorem settle_ok : settleCall.ok :=
  EwmaRuns.settles _ (by decide) (by ready!) (by decide +kernel) (s := ⟨true, true, 210, 210, 110_000, 10⟩)
    (by settles!) (by settles!)

theorem settlesLater : ∃ history, HistoryPath (EntryStep dep) initCall.committed history settleCall.committed := by
  have step := (stepped (dep := dep) settleCall rfl settle_ok rfl fun _ _ => .inl ⟨trivial, id⟩).2
  rw [init_leaves]
  exact ⟨_, waited made (by decide) (.entry step (.nil _))⟩

theorem someHistory : SomeHistory := by
  obtain ⟨history, run⟩ := settlesLater
  obtain ⟨_, _, record, _⟩ := EwmaSettlePromises.nothingElse settleCall settle_ok
  have left : settleCall.committed.acctOrEmpty settleCall.oracle.key = settleCall.oracle.new :=
    (settleCall.after_survivor settle_ok record.1).symm
  refine ⟨dep, initCall, history, settleCall.committed, rfl, init_ok, rfl, run, ?_, ?_⟩
  · change IsRecord (settleCall.committed.acctOrEmpty settleCall.oracle.key) _ _ _
    rw [left]
    exact record
  · change (Rec.Oracle.readBytes (settleCall.committed.acctOrEmpty settleCall.oracle.key).data).state ≠ STATE_LIVE
    rw [left]
    obtain ⟨s, _, after⟩ := EwmaSettlePromises.storesThePrice settleCall settle_ok
    change settleCall.oracle.after.state ≠ STATE_LIVE
    rw [after]
    change (if s.price = settleCall.market.before.markPrice then STATE_TERMINATED else STATE_SETTLING) ≠ STATE_LIVE
    split
    all_goals decide

theorem promises : Audit.EwmaOracle.Promises :=
  ⟨EwmaInit.promises, EwmaCrankReal.promises, EwmaRuns.settlePromises, everyCallIsDescribed, settingsStay,
    settledPriceIsFinal, someHistory⟩

#print axioms promises

end Percolator.Oracles.Proofs.EwmaHistory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaHistory."
