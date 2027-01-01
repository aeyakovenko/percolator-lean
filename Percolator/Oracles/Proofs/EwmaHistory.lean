import LeanSVM.Verify.ExampleHistory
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
open Percolator Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Oracles.Abi LeanSVM.Verify.ExampleHistory
open Percolator.Oracles.Audit.EwmaInit (Init)
open Percolator.Oracles.Audit.EwmaCrank (Crank)
open Percolator.Oracles.Audit.EwmaOracle
open Percolator.Oracles.Proofs.AdapterHistory (reaped)

/-! ### Which instruction it was -/

/-- An Init has at least five accounts. -/
theorem init_count {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling initOracle c ms sg ix pid c' calls) : 5 ≤ ms.length := by
  rw [EwmaInit.init_eq] at ran
  exact Nat.le_of_eq (RanCalling.exactly bounds ran (by decide)).1.symm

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
  rcases member with ⟨byte, rfl⟩ | ⟨byte, rfl⟩
  · exact .inl (go 0 5 byte (init_count bounds run))
  · obtain ⟨a, ok, _, _, _, same⟩ := go 1 0 byte (Nat.zero_le _)
    have five := EwmaCrankPromises.whoCan.1 a ok
    rw [← (TxEntry.ours.inj same).1] at five
    exact .inr (go 1 5 byte five)

/-- Empty data and every first byte from 2 up are refused before any call, whatever the accounts are and whatever a
called program would do. -/
theorem unknownRefused {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (unknown : ix.size = 0 ∨ 2 ≤ byteArrayRead ix 0) : ∃ e, EwmaOracle.dispatch ACC_MEM_LO st = .err e st := by
  by_cases some_ : 0 < ix.size
  · have big := UInt8.le_iff_toNat_le.mp (unknown.resolve_left (Nat.ne_of_gt some_))
    have other (k : UInt8) (small : k.toNat < 2) : byteArrayRead ix 0 ≠ k := fun is => by
      rw [is] at big
      exact Nat.not_le_of_lt small big
    refine ⟨PErr.invalidInstruction, EwmaHandler.first_byte (op := byteArrayRead ix 0)
      (run := fun _ => SolanaM.fail PErr.invalidInstruction) (fun st => ?_) c ms sg ix pid st bounds same some_ rfl⟩
    simp only [CheckedDispatch.selectOp, beq_iff_eq, ite_eq_right (other 0 (by decide)),
      ite_eq_right (other 1 (by decide))]
  · have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
      LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
    rw [show EwmaOracle.dispatch ACC_MEM_LO st = CheckedDispatch.dispatchRows
        [(0, initOracle), (1, handleCrank)] PErr.invalidInstruction ACC_MEM_LO st from
      congrFun (DslEvent.verifiedBody_eq _ _ : EwmaOracle.dispatch ACC_MEM_LO = _) st]
    unfold CheckedDispatch.dispatchRows
    rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
    dsimp only
    rw [show ix.size = 0 by omega]
    exact ⟨_, rfl⟩

/-! ### One entry -/

/-- What may change in an oracle: not its settings. -/
def Kept (old new : Rec.Oracle) : Prop := settings new = settings old

theorem crank_keeps (d : Crank) (ok : d.ok) : Kept d.oracle.before d.oracle.after := by
  obtain ⟨o, _, _, _, _, after⟩ := EwmaCrankPromises.asksCoreForThePrice d ok
  dsimp only at after
  rw [after]
  rfl

/-- An oracle stays one, and what is fixed in it stays. -/
theorem one_entry {dep : Deployment} (program : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain} {e : TxEntry}
    {k : Pubkey} (step : EntryStep dep c e c') (here : IsOracle c dep.progId k) :
    IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
  have same (is : c'.acctOrEmpty k = c.acctOrEmpty k) :
      IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
    unfold IsOracle oracleAt
    rw [is]
    exact ⟨here, rfl⟩
  cases e with
  | ours ms sg ix calls =>
    rcases everyCallIsDescribed dep c c' ms sg ix calls program step with
      ⟨d, ok, pid, start, stop, _⟩ | ⟨d, ok, pid, start, stop, _⟩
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
        refine ⟨⟨fun z => live (UInt64.toNat_inj.mp ?_), own, size, marker⟩, rfl⟩
        change lam = 0 at z
        rw [z] at more
        exact Nat.le_zero.mp more

/-! ### Every history -/

theorem kept {dep : Deployment} (program : dep.entrypoint = EwmaOracle.dispatch) {c c' : Chain}
    {history : List TxEntry} {k : Pubkey} (run : HistoryPath (EntryStep dep) c history c') :
    IsOracle c dep.progId k → IsOracle c' dep.progId k ∧ Kept (oracleAt c k) (oracleAt c' k) := by
  induction run with
  | nil _ => exact fun here => ⟨here, rfl⟩
  | entry step _ ih =>
    intro here
    obtain ⟨next, settings_⟩ := one_entry program step here
    obtain ⟨last, settings'⟩ := ih next
    exact ⟨last, settings'.trans settings_⟩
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
  ⟨(kept program run here).1, (kept program run here).2⟩

/-! ### An oracle from a blank record: Init, then a crank -/

/-- A blank record of the program, a market that takes its prices from the record's authority, and a price feed. -/
def start : Chain :=
  mkChain
    [ (ewoCfgKey,  ⟨ewoCfgKey, ewoPid, 1, mkZeroBytes Rec.Oracle.size.toNat, false⟩)
    , (ewoMktKey,  mkEwoMarketAcct 100_000 100)
    , (ewoLiveKey, mkEwoFeedAcct 110_000 10 210)
    , (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    100

/-- A custom feed. -/
def initIx : ByteArray :=
  ⟨#[0, FEED_CUSTOM] ++ ([500, 100, 500, 100_000, 1_000].flatMap (u64ToLeBytes ·)).toArray ++
    (List.replicate 32 0).toArray⟩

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
    ⟨?_, ?_, ?_, (EwmaInit.accepted init_plan).1, ?_, ?_, canonical ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem crank_fits : AgaveTxBounds later ewoCrankMetas [] ⟨#[1, FEED_CUSTOM]⟩ :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

def crankLater : Crank := EwmaRuns.crankCall later FEED_CUSTOM crank_fits

def decision : CrankOut := ⟨110_000, 110_000, 220⟩

theorem crank_decides : crankLater.Decides decision :=
  ⟨⟨true, 110_000, 10⟩, by feeds! ⟨true, true, 210, 210, 110_000, 10, false⟩, by decide +kernel⟩

theorem crank_ok : crankLater.ok := by
  have own : CanonicalBump (Audit.EwmaInit.seeds crankLater.oracle.key) crankLater.pid crankLater.authority.key
      crankLater.oracle.before.pdaBump := EwmaRuns.ownAddress (by decide +kernel)
  refine EwmaCrankPromises.works _ (EwmaRuns.crank_allowed (by decide) (by ready!) crank_decides)
    (AdapterCrankPromises.of_canonical own) ⟨?_, ?_, fun o' _ => ?_⟩
  · change metaIsWritable ewoCrankMetas ewoMktKey = true
    decide +kernel
  · change (later.acctOrEmpty ewoMktKey).executable = false
    decide +kernel
  · refine calleeModel_accepts EwmaRuns.core_kept (fun a listed => ?_) fun mem _ _ => ⟨mem, rfl⟩
    have small : ∀ k ∈ [ewoMktKey, ewoPdaKey], (later.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      decide +kernel
    exact small a.1 (List.mem_map_of_mem (f := Prod.fst) listed)

theorem cranksLater : ∃ history, HistoryPath (EntryStep dep) initCall.committed history crankLater.committed := by
  have step := (stepped (dep := dep) crankLater rfl crank_ok rfl fun _ _ => .inl ⟨trivial, id⟩).2
  rw [init_leaves]
  exact ⟨_, waited made (by decide) (.entry step (.nil _))⟩

theorem someHistory : SomeHistory := by
  obtain ⟨history, run⟩ := cranksLater
  obtain ⟨_, _, record⟩ := EwmaCrankPromises.nothingElse crankLater crank_ok
  have left : crankLater.committed.acctOrEmpty crankLater.oracle.key = crankLater.oracle.new :=
    (crankLater.after_survivor crank_ok record.1).symm
  refine ⟨dep, initCall, history, crankLater.committed, rfl, init_ok, rfl, run, ?_, ?_⟩
  · change IsRecord (crankLater.committed.acctOrEmpty crankLater.oracle.key) _ _ _
    rw [left]
    exact record
  · change (Rec.Oracle.readBytes (crankLater.committed.acctOrEmpty crankLater.oracle.key).data).lastLiveSlot ≠
      (Rec.Oracle.readBytes (initCall.committed.acctOrEmpty ewoCfgKey).data).lastLiveSlot
    rw [left, init_leaves]
    obtain ⟨o, _, decides, _, _, after⟩ := EwmaCrankPromises.asksCoreForThePrice crankLater crank_ok
    obtain rfl := EwmaCrankReal.decides_one crank_decides decides
    dsimp only at after
    change crankLater.oracle.after.lastLiveSlot ≠ _
    rw [after]
    change (220 : UInt64) ≠ (Rec.Oracle.readBytes (made.acctOrEmpty ewoCfgKey).data).lastLiveSlot
    decide +kernel

theorem promises : Audit.EwmaOracle.Promises :=
  ⟨EwmaInit.promises, EwmaCrankReal.promises, everyCallIsDescribed, settingsStay, someHistory⟩

#print axioms promises

end Percolator.Oracles.Proofs.EwmaHistory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaHistory."
