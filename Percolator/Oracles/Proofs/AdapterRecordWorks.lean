import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Proofs.AdapterRecordProgram

/-! An allowed record succeeds (`Handler.works_no_call`). -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRecordProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.AdapterRecordProgram

/-- `[2, kind]` as `Adapter.record` runs it. -/
def kinds : List (UInt8 × (Ptr → SolanaM Unit)) :=
  [(0, recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase), (3, recordSwitchboardBase),
   (4, recordCustomQuote), (5, recordPythQuote), (6, recordChainlinkQuote), (7, recordSwitchboardQuote)]

theorem record_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} {h : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (long : 2 ≤ ix.size)
    (row : (byteArrayRead ix 1, h) ∈ kinds) (done : h ACC_MEM_LO st = .ok () post) :
    Adapter.record ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have short := bounds.2.2
  unfold Adapter.record
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, _, valid.parseIxOnly_valid, ?_⟩
  dsimp only
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨(), st, (require_ok_iff ..).mpr ⟨?_, rfl⟩, ?_⟩
  · refine decide_eq_true ?_
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact long
  have byte : SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 :=
    (congrFun same _).trans (serializeTx_ix_byte c ms sg ix pid short long)
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨byteArrayRead ix 1, st, ?_, ?_⟩
  · change SvmStep.ok (SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) st = _
    rw [byte]
  exact (selectOp_iff (bad := OErr.badFeedFormat) (by decide)).mpr ⟨h, row, done⟩

theorem routedRecord : Attempt.Routes Adapter.dispatch 2 Adapter.record := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

theorem side_run (at_ : UInt64) (x : Query.Inputs (Fin 2)) :
    (sideQ (l := 2) (0 : Fin 2) at_).eval x = .ok (sideOf (x.acct 0).data at_) := rfl

theorem works_of {quote : Bool} {format : UInt8} {read : Limits → Query (Fin 2) 2 Reading}
    {entry : Ptr → SolanaM Unit}
    (row : (format + (if quote then 4 else 0), entry) ∈ kinds)
    (is : ∀ input, entry input = Handler.entryTimed
      (fun now => recordHandler quote format read now.unixTime now.slot)
      Handler.getClockNow PErr.aliasedAccounts input)
    (bounded : ∀ time now, (recordHandler quote format read time now).toUpdateN.Bounded) :
    Works quote format read := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op isKind long count unique allowed
  let x := trailingInputs c ms sg ix d.progId (prefixIndex 2 count) 2
  have saw : Saw x c ms sg ix d.progId := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := d.progId) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  obtain ⟨funded, r, writable, owned, size, magic, hasQuote, fmt, key, owner, readOk⟩ := allowed x saw
  have run : ∃ v, (recordRead quote format c.unixTimestamp c.slot read).eval x = .ok v := by
    let data := (x.acct 0).data
    refine ⟨⟨⟨sideOf data (sideAt quote), ⟨wordAt data Rec.Adapter.averageOff, wordAt data Rec.Adapter.movedAtOff⟩⟩,
      wordAt data Rec.Adapter.ewmaAlphaBpsOff, wordAt data Rec.Adapter.ewmaMaxDevBpsOff, r⟩, ?_⟩
    unfold recordRead
    refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (by
      cases quote
      · rfl
      · simpa using hasQuote rfl), ?_⟩
    refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (by simpa using fmt), ?_⟩
    refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (decide_eq_true key), ?_⟩
    refine Query.query_bind.mpr ⟨_, rfl, ?_⟩
    refine Query.query_bind.mpr ⟨(), Query.check_ok.mpr (decide_eq_true owner), ?_⟩
    refine Query.query_bind.mpr ⟨_, side_run
      (if quote then Rec.Adapter.quoteSeenOff else Rec.Adapter.baseSeenOff) x, ?_⟩
    iterate 6 (refine Query.query_bind.mpr ⟨_, rfl, ?_⟩)
    refine Query.query_bind.mpr ⟨r, readOk, ?_⟩
    rfl
  obtain ⟨v, readRun⟩ := run
  have sat : ∀ p ∈ (recordHandler quote format read c.unixTimestamp c.slot).specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [recordHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    refine ⟨fun _ => writable, fun no => absurd no Bool.false_ne_true, owned, fun _ => ?_,
      fun _ _ no => absurd no (by simp), fun off word e => ?_, fun _ => funded, fun m e => ?_⟩
    · change Rec.Adapter.size ≤ UInt64.ofNat (x.acct 0).data.size
      rw [size]
      exact UInt64.le_refl _
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact magic
    · obtain rfl := Option.some.inj e
      exact size
  obtain ⟨c', -, -, post, ran, noCalls, commit⟩ := Handler.works_no_call
    (fun slot => recordHandler quote format read c.unixTimestamp slot) (safe _ _) (bounded _ _)
    { progId := d.progId, entrypoint := Handler.entry
        (fun slot => recordHandler quote format read c.unixTimestamp slot) getClockSlot PErr.aliasedAccounts,
      isOffCurve := d.isOffCurve, isProgPda := d.isProgPda, userSigns := d.userSigns, pdaSigns := d.pdaSigns }
    (dupErr := PErr.aliasedAccounts) (ms := ms) (sg := sg) (ix := ix) (c := c) policy unlinked rfl signed
    bounds count unique long sat (fun _ hp => (nomatch hp)) readRun rfl (fun _ => rfl)
  have entry_ : entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    rw [is, Handler.entryTimed_start (fun now => recordHandler quote format read now.unixTime now.slot)
      PErr.aliasedAccounts cpi linked returns bounds count unique]
    exact ran
  have short : 0 < ix.size := by omega
  have handled : Adapter.record ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      .ok () post := record_run bounds rfl long (isKind ▸ row) entry_
  have whole : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    rw [at_, routedRecord c ms sg ix d.progId (Handler.start c ms sg ix d.progId cpi linked returns) bounds rfl short
      op]
    exact handled
  refine ⟨c', ?_⟩
  rw [commit, ← noCalls]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked whole rfl

theorem recordWorks : RecordWorks where
  customBase := works_of (List.Mem.head _) (fun _ => DslEvent.verifiedBody_eq _ _) customBase_bounded
  customQuote := works_of (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (fun _ => DslEvent.verifiedBody_eq _ _) customQuote_bounded
  pythBase := works_of (.tail _ (.head _)) (fun _ => DslEvent.verifiedBody_eq _ _) pythBase_bounded
  pythQuote := works_of (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (fun _ => DslEvent.verifiedBody_eq _ _) pythQuote_bounded
  chainlinkBase := works_of (.tail _ (.tail _ (.head _)))
    (fun _ => DslEvent.verifiedBody_eq _ _) chainlinkBase_bounded
  chainlinkQuote := works_of (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (fun _ => DslEvent.verifiedBody_eq _ _) chainlinkQuote_bounded
  switchboardBase := works_of (.tail _ (.tail _ (.tail _ (.head _))))
    (fun _ => DslEvent.verifiedBody_eq _ _) switchboardBase_bounded
  switchboardQuote := works_of (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (fun _ => DslEvent.verifiedBody_eq _ _) switchboardQuote_bounded

#print axioms recordWorks
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterRecordProgram."

end Percolator.Oracles.Proofs.AdapterRecordProgram
