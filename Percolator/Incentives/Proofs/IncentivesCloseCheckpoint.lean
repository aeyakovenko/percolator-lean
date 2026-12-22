import Percolator.Incentives.Proofs.IncentivesAdmin
import LeanSVM.Verify.MemBytes

/-!
# Percolator.Incentives.Proofs.IncentivesCloseCheckpoint

Proof of the Op 6 promise (`Op6CloseReceiptCheckpoint`). The declared handler `closeCheckpoint` refines its
contract on the real `dispatch`, and each clause of the promise is read off that contract.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslCloseSilent
open Percolator Percolator.IncentivesModule Percolator.Incentives.Impl
open Percolator.Incentives.Audit
open Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. The declared handler is safe and reads in bounds -/

theorem handleCloseReceiptCheckpoint_eq :
    handleCloseReceiptCheckpoint = closeCheckpoint.entry getClockSlot IErr.badParams :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem query_bounded_bind {ι α β : Type} {l : Nat} (q : Query ι l α) (f : α → Query ι l β)
    (x : Query.Inputs ι) :
    (q >>= f).bounded x ↔ q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x := Iff.rfl

private theorem query_ok_bind {ι α β : Type} {l : Nat} (q : Query ι l α) (f : α → Query ι l β)
    (x : Query.Inputs ι) (b : β) :
    (q >>= f).eval x = .ok b ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok b := by
  change (q.eval x >>= fun a => (f a).eval x) = _ ↔ _
  cases q.eval x
  all_goals simp [Bind.bind, Except.bind]

private theorem check_ok {ι : Type} {l : Nat} (b : Bool) (e : UInt64) (x : Query.Inputs ι) (u : Unit) :
    (Query.check (l := l) b e).eval x = .ok u ↔ b = true := by
  cases b
  all_goals simp [Query.check]

private abbrev cfgSpec : AccountSpec (Fin CloseCheckpoint.count) :=
  { owner := .program, minSize := IncentiveConfig.size, tag := some (0, INC_CFG_MAGIC) }
private abbrev chkSpec : AccountSpec (Fin CloseCheckpoint.count) :=
  { writable := true, owner := .program, minSize := ReceiptCheckpoint.size, tag := some (0, INC_CHK_MAGIC) }
private abbrev ownerSpec : AccountSpec (Fin CloseCheckpoint.count) := { signer := true, writable := true }

theorem closeCheckpoint_bounded : closeCheckpoint.Bounded :=
  closeCheckpoint.bounded
    (fun p hp => by
      simp only [closeCheckpoint, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x hIx hSat _ => by
      have h0 := hSat (CloseCheckpoint.config, cfgSpec) (by simp [closeCheckpoint])
      have h1 := hSat (CloseCheckpoint.checkpoint, chkSpec) (by simp [closeCheckpoint])
      simp only [closeCheckpoint]
      exact ⟨⟨h1.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨h1.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨h1.fits (by decide) (by decide), fun _ _ =>
        ⟨hIx, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem closeCheckpoint_safe : closeCheckpoint.Safe :=
  closeCheckpoint.safe (specT := chkSpec) (specD := ownerSpec) (by simp [closeCheckpoint])
    (by simp [closeCheckpoint]) rfl rfl (by simp [closeCheckpoint]) rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [closeCheckpoint, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      decide)

/-! ### 2. What a successful evaluation says -/

private theorem scalarMul_ok {a b r : UInt64} (h : (scalarMul a b).eval = .ok r) :
    r.toNat = a.toNat * b.toNat := by
  have run := (Query.Scalar.run_ok_iff _ { mem := fun _ => 0 } r).mpr h
  obtain ⟨fits, rfl, _⟩ := (checkedMul64_ok_iff ..).mp run
  exact MathAuto.toNat_mul_eq fits

private theorem scalarAdd_ok {a b r : UInt64} (h : (Query.Scalar.add a b).eval = .ok r) :
    r.toNat = a.toNat + b.toNat := by
  simp only [Query.Scalar.add] at h
  split at h
  · cases h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by assumption)]
  · cases h

private theorem claimOpen_ok {genesis epochLen epoch : UInt64} {r : UInt64 × UInt64 × UInt64}
    (h : (claimOpenScalar genesis epochLen epoch).eval = .ok r) :
    r.2.2.toNat = incClaimOpenSlot genesis.toNat epochLen.toNat epoch.toNat := by
  unfold claimOpenScalar at h
  simp only [Query.Scalar.eval_ok_bind] at h
  obtain ⟨m, hm, a, ha, e, he, o, ho, hr⟩ := h
  cases hr
  dsimp only
  rw [scalarAdd_ok ho, scalarAdd_ok he, scalarAdd_ok ha, scalarMul_ok hm]
  unfold incClaimOpenSlot submitGraceSlots
  simp [Nat.shiftRight_eq_div_pow]

/-- Everything a successful close has checked, on account bytes. -/
structure CloseFacts (x : Query.Inputs (Fin CloseCheckpoint.count)) (slot : UInt64) : Prop where
  signed : x.signer CloseCheckpoint.owner = true
  magic  : (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).magic = INC_CHK_MAGIC
  cfg    : (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).cfg = x.key CloseCheckpoint.config
  owner  : (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).owner =
    x.key CloseCheckpoint.owner
  done   : (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).hasClaimed = 1 ∨
    (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).epochScore = 0 ∨
    byteArrayRead x.ix 1 = 1
  opened : incClaimOpenSlot
    (IncentiveConfig.readBytes (x.acct CloseCheckpoint.config).data).genesisSlot.toNat
    (IncentiveConfig.readBytes (x.acct CloseCheckpoint.config).data).epochLenSlots.toNat
    (ReceiptCheckpoint.readBytes (x.acct CloseCheckpoint.checkpoint).data).lastEpoch.toNat ≤ slot.toNat
  noWrap : (x.acct CloseCheckpoint.owner).lamports.toNat +
    (x.acct CloseCheckpoint.checkpoint).lamports.toNat < 2 ^ 64

theorem closeCheckpoint_facts {x : Query.Inputs (Fin CloseCheckpoint.count)} {slot : UInt64}
    {fs : Contract.Words} (h : closeCheckpoint.eval x slot = .ok fs) :
    CloseFacts x slot ∧ fs = [(0, DEAD_MAGIC.toUInt64)] := by
  obtain ⟨_, hLam, a, hFull, b, hComp, hFs⟩ := (Query.Close.eval_ok ..).mp h
  obtain ⟨hSat, _, hRead⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  have hChk := hSat (CloseCheckpoint.checkpoint, chkSpec) (by simp [closeCheckpoint])
  have hOwn := hSat (CloseCheckpoint.owner, ownerSpec) (by simp [closeCheckpoint])
  simp only [closeCheckpoint, query_ok_bind, check_ok] at hRead
  obtain ⟨_, h1, _, h1T, _, h2, _, h2T, cl, hcl, sc, hsc, ff, hff, _, hDone, g, hg, e, he, l, hl, hRet⟩ := hRead
  cases h1
  cases h2
  cases hcl
  cases hsc
  cases hff
  cases hg
  cases he
  cases hl
  cases hRet
  simp only [closeCheckpoint, VerifiedCloseHandlerSilent.toCloseModel, Query.Scalar.eval_ok_bind,
    Query.Scalar.eval_ok_require] at hComp
  obtain ⟨r, hr, hOpen⟩ := hComp
  refine ⟨⟨hOwn.signer rfl, hChk.tag _ _ rfl, of_decide_eq_true h1T, of_decide_eq_true h2T, ?_, ?_, hLam⟩,
    hFs.symm⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at hDone
    exact or_assoc.mp hDone
  · have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hOpen)
    rw [claimOpen_ok hr] at this
    exact this

/-! ### 3. The deployed `dispatch` runs the declared handler -/

section Run
variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

private abbrev closeInputs (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hN : CloseCheckpoint.count ≤ ms.length) : Query.Inputs (Fin CloseCheckpoint.count) :=
  Query.inputs c ms sg ix pid (prefixIndex CloseCheckpoint.count hN)

private theorem dispatch_op6 (hB : AgaveTxBounds c ms sg ix) (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) :
    IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      closeCheckpoint.entry getClockSlot IErr.badParams ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [← handleCloseReceiptCheckpoint_eq]
  exact dispatch_eq_of_opcode (op := 6) (opcodeInput_of_bounds hB 6 (by omega) hTag)

private theorem clock_run (S : LocalTxSetup c ms sg ix pid) :
    ∃ w, TxForward.TxExecState (fun _ => False) getClockSlot S.slots.sPre c.slot w := by
  obtain ⟨r, w, hExec, hr, _⟩ := TxForward.fwd_getClockSlot S.slots.sPre
    ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩ (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot : r = c.slot := hr
  exact ⟨w, hSlot ▸ hExec⟩

private theorem dispatch_run (S : LocalTxSetup c ms sg ix pid) (hN : CloseCheckpoint.count ≤ ms.length)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) :
    IncentivesModule.dispatch ACC_MEM_LO S.slots.sPre =
      closeCheckpoint.run getClockSlot (Query.slotCursor S.slots (prefixIndex CloseCheckpoint.count hN))
        S.slots.sPre := by
  refine (dispatch_op6 S.bounds hLen hTag).trans ?_
  unfold VerifiedCloseHandlerSilent.entry
  change (parsePrefixStrict _ _ _ >>= _) S.slots.sPre = _
  rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem (s := S.slots.sPre) CloseCheckpoint.count
    IErr.badParams S.slots hN (fun _ => S.nonDup _) rfl)]

/-- The transaction result of Op 6 is the result of the declared contract. -/
theorem closeCheckpoint_outcome (S : LocalTxSetup c ms sg ix pid) (hN : CloseCheckpoint.count ≤ ms.length)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) :
    (closeCheckpoint.model (closeInputs c pid ms sg ix hN) c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (incOk c pid ms sg ix) (runInc c pid ms sg ix).accts := by
  obtain ⟨w, hClk⟩ := clock_run S
  exact Contract.refines (prog := IncentivesModule.dispatch) (ix := ix)
    (closeCheckpoint.verify_close_silent closeCheckpoint_safe closeCheckpoint_bounded S.slots
      (prefixIndex CloseCheckpoint.count hN) (fun _ => S.nonDup _) STACK_MEM_HI c.slot hClk
      (dispatch_run S hN hLen hTag))

private theorem close_eval (S : LocalTxSetup c ms sg ix pid) (hN : CloseCheckpoint.count ≤ ms.length)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) (hOk : incOk c pid ms sg ix = true) :
    CloseFacts (closeInputs c pid ms sg ix hN) c.slot ∧
      closeCheckpoint.eval (closeInputs c pid ms sg ix hN) c.slot = .ok [(0, DEAD_MAGIC.toUInt64)] := by
  obtain ⟨fs, hEv⟩ := (closeCheckpoint.toCloseModel.enabled closeCheckpoint_safe _ c.slot).mp
    ((closeCheckpoint_outcome S hN hLen hTag).1.mp hOk)
  obtain ⟨facts, rfl⟩ := closeCheckpoint_facts hEv
  exact ⟨facts, hEv⟩

private theorem marker_readback (w : SvmState) (p : Ptr) :
    (w.writeU64 p DEAD_MAGIC.toUInt64).readU32 p = DEAD_MAGIC := by
  have byte (k : Nat) (hk : k < 8) := MemBytes.writeU64_mem_byte w p DEAD_MAGIC.toUInt64 hk
  have b0 := byte 0 (by decide)
  have b1 := byte 1 (by decide)
  have b2 := byte 2 (by decide)
  have b3 := byte 3 (by decide)
  rw [show p + UInt64.ofNat 0 = p from u64_add_0 p] at b0
  change (w.writeU64 p _).mem (p + 1) = _ at b1
  change (w.writeU64 p _).mem (p + 2) = _ at b2
  change (w.writeU64 p _).mem (p + 3) = _ at b3
  simp only [SvmState.readU32, b0, b1, b2, b3]
  decide

/-- After a successful close the record in the program's own memory carries the dead marker. -/
private theorem marked_dead (S : LocalTxSetup c ms sg ix pid) (hN : CloseCheckpoint.count ≤ ms.length)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) {post : SvmState}
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    post.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = DEAD_MAGIC := by
  obtain ⟨w, hClk⟩ := clock_run S
  have hEv := (close_eval S hN hLen hTag (incOk_iff_ok.mpr ⟨post, hDisp⟩)).2
  let index := prefixIndex CloseCheckpoint.count hN
  have readLam (k : Fin CloseCheckpoint.count) : AccountView.lamports (S.slots.slotPtr (index k)) w =
      .ok ((closeInputs c pid ms sg ix hN).acct k).lamports w := by
    have info := S.slots.slot_info (S.nonDup (index k))
    have hdr : SpanValid (S.slots.slotPtr (index k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
      change _ + 88 < _
      omega⟩
    have eq := hClk.mem.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)
    exact (TxForward.fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v w) (eq.trans info.2.2.2.2.2.1))
  have hPerf := closeCheckpoint.performs_silent closeCheckpoint_bounded S.slots.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots (t := S.slots.sPre) S.slots index (fun _ => S.nonDup _) (MemStackOr.refl _ _) hIx)
    hClk.run (readLam _) (readLam _)
  rw [hEv, ← dispatch_run S hN hLen hTag] at hPerf
  dsimp only [VerifiedCloseHandlerSilent.PerformsSilent] at hPerf
  rw [VerifiedCloseHandlerSilent.wordStores_tailSilent_eq] at hPerf
  have hPost := (SvmStep.ok.inj (hDisp.symm.trans hPerf)).2
  have h1 : 1 < ms.length := Nat.lt_of_lt_of_le (by decide) hN
  have h2 : 2 < ms.length := Nat.lt_of_lt_of_le (by decide) hN
  have info1 := serializeTx_slot_info c ms sg ix pid S.bounds h1 (nonDup_of_local S h1)
  have info2 := serializeTx_slot_info c ms sg ix pid S.bounds h2 (nonDup_of_local S h2)
  have data := dataPtr_toNat_eq pid S.bounds h1 (nonDup_of_local S h1)
  have apart := slot_disjoint_ne S h1 h2 (by decide)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have lam : ABI.accLamportsOffset.toNat = 72 := rfl
  have b1 := info1.2.1
  have b2 := info2.2.1
  have lam1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset).toNat = _ :=
    MathAuto.toNat_add_eq (by omega)
  have lam2 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 + ABI.accLamportsOffset).toNat = _ :=
    MathAuto.toNat_add_eq (by omega)
  subst hPost
  refine (MemBytes.readU32_writeU64_disj _ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accLamportsOffset) _ _
    (by omega) (by omega) (by omega)).trans ?_
  refine (MemBytes.readU32_writeU64_disj _ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 + ABI.accLamportsOffset) _ _
    (by omega) (by omega) (by omega)).trans ?_
  change (w.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + 0) DEAD_MAGIC.toUInt64).readU32
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = DEAD_MAGIC
  rw [u64_add_0]
  exact marker_readback w _

end Run

private theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

/-- The committed accounts after a successful close: the record is gone and the owner holds its rent. -/
theorem closeCheckpoint_effect {c : Chain} {pid : Pubkey} {cfg chk owner : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c (cfg :: chk :: owner :: rest) sg ix pid)
    (hLive : IncLive c (cfg :: chk :: owner :: rest)) (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6)
    (hOk : incOk c pid (cfg :: chk :: owner :: rest) sg ix = true) :
    let c' := runInc c pid (cfg :: chk :: owner :: rest) sg ix
    let o := c.acctOrEmpty owner.key
    c'.accts chk.key = none ∧
    c'.acctOrEmpty owner.key = { o with lamports := o.lamports + (c.acctOrEmpty chk.key).lamports } ∧
    ((c.accts owner.key).isSome → (c'.accts owner.key).isSome) ∧
    (∀ k, k ≠ chk.key → k ≠ owner.key → c'.accts k = c.accts k) ∧ (chkOf c chk.key).magic = INC_CHK_MAGIC := by
  intro c' o
  let ms := cfg :: chk :: owner :: rest
  have hN : CloseCheckpoint.count ≤ ms.length := Nat.le_add_left 3 rest.length
  obtain ⟨facts, hEv⟩ := close_eval S hN hLen hTag hOk
  obtain ⟨hNe, _, hWr, _, _⟩ := closeCheckpoint_safe _ _ _ hEv
  have hNe' : owner.key ≠ chk.key := fun h => hNe h.symm
  have hWr' : metaIsWritable ms owner.key = true := hWr
  have step := closeCheckpoint_outcome S hN hLen hTag
  have hRes : c'.accts = (closeCheckpoint.model (closeInputs c pid ms sg ix hN) c.slot).commit ⟨pid, ms, sg⟩ c := by
    rw [step.2, hOk]
    rfl
  have hModel : closeCheckpoint.model (closeInputs c pid ms sg ix hN) c.slot =
      .seq (.words chk.key [(0, DEAD_MAGIC.toUInt64)])
        (.transfer chk.key owner.key (c.acctOrEmpty chk.key).lamports) := by
    change Query.Close.contract _ _ _ (closeCheckpoint.eval _ _) = _
    rw [hEv]
    rfl
  have hOther : ∀ k, k ≠ chk.key → (Contract.words chk.key [(0, DEAD_MAGIC.toUInt64)]).apply c.acctOrEmpty k =
      c.acctOrEmpty k := fun k h => Query.Update2.words_other chk.key k _ c.acctOrEmpty h
  have hOwn : c'.accts owner.key =
      if o.lamports + (c.acctOrEmpty chk.key).lamports == 0 then none
      else some { o with lamports := o.lamports + (c.acctOrEmpty chk.key).lamports } := by
    rw [hRes, hModel]
    simp only [Contract.commit, hWr', ↓reduceIte, Contract.apply, hNe', hOther owner.key hNe']
    rfl
  have hZero : (o.lamports + (c.acctOrEmpty chk.key).lamports == 0) = true → c.accts owner.key = none := by
    intro h
    have hz := congrArg UInt64.toNat (beq_iff_eq.mp h)
    have hSum : (o.lamports + (c.acctOrEmpty chk.key).lamports).toNat = _ := MathAuto.toNat_add_eq facts.noWrap
    rw [hSum] at hz
    have hz0 : (0 : UInt64).toNat = 0 := rfl
    cases hA : c.accts owner.key with
    | none => rfl
    | some a =>
      have ha : o = a := acctOrEmpty_of_some hA
      exact absurd (UInt64.toNat_inj.mp (Nat.add_eq_zero_iff.mp hz).1) (ha ▸ hLive owner.key hWr' a hA)
  refine ⟨?_, ?_, ?_, ?_, facts.magic⟩
  · rw [hRes]
    exact closeCheckpoint.toCloseModel.reaped closeCheckpoint_safe _ c.slot ⟨_, hEv⟩
  · by_cases hz : (o.lamports + (c.acctOrEmpty chk.key).lamports == 0) = true
    · have hNone := hZero hz
      rw [ite_eq_left hz] at hOwn
      have ho : o = ⟨owner.key, Pubkey.zero, 0, ByteArray.empty, false⟩ := by
        change c.acctOrEmpty owner.key = _
        unfold Chain.acctOrEmpty
        rw [hNone]
      change c'.acctOrEmpty owner.key = { o with lamports := o.lamports + (c.acctOrEmpty chk.key).lamports }
      rw [beq_iff_eq.mp hz, ho]
      unfold Chain.acctOrEmpty
      rw [hOwn]
    · rw [Bool.not_eq_true] at hz
      rw [hz] at hOwn
      exact acctOrEmpty_of_some hOwn
  · intro hSome
    rw [hOwn]
    split
    · rw [hZero (by assumption)] at hSome
      cases hSome
    · rfl
  · intro k hC hO
    rcases step.lookup k with h | ⟨_, hW, h⟩
    · exact h
    · refine h.trans ?_
      rw [hModel]
      simp only [Contract.apply, hC, hO, ↓reduceIte, hOther k hC]
      cases hA : c.accts k with
      | none => simp [Chain.acctOrEmpty, hA]
      | some a =>
        rw [acctOrEmpty_of_some hA]
        simp [hLive k hW a hA]

/-- A successful close presents at least its three accounts. -/
theorem closeCheckpoint_count {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6)
    (hOk : incOk c pid ms sg ix = true) : CloseCheckpoint.count ≤ ms.length := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  rw [dispatch_op6 S.bounds hLen hTag] at hDisp
  obtain ⟨_, _, hParse, _⟩ := (bind_ok_iff ..).mp hDisp
  obtain ⟨num, _, hNum, hRest⟩ := (bind_ok_iff ..).mp hParse
  obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hRest
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hLt := hv.lenLt64
  have hEq : num = UInt64.ofNat (txAccSpecs c ms sg).length := (SvmStep.ok.inj hNum).1.symm.trans hv.numAccsEq
  have hGe : num ≥ UInt64.ofNat CloseCheckpoint.count := of_decide_eq_true (Classical.byContradiction fun h => by
    simp [SolanaM.require, h] at hReq)
  have hNat := UInt64.le_iff_toNat_le.mp hGe
  rw [hEq] at hNat
  change 3 ≤ (UInt64.ofNat (txAccSpecs c ms sg).length).toNat at hNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, txAccSpecs_length] at hNat
  exact hNat

theorem op6_closeReceiptCheckpoint_proved : Op6CloseReceiptCheckpoint := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c pid cfg chk owner rest sg ix ms S hLive hLen hTag hOk
    have facts := (close_eval S (Nat.le_add_left 3 rest.length) hLen hTag hOk).1
    obtain ⟨hGone, hOwner, _, hFrame, _⟩ := closeCheckpoint_effect S hLive hLen hTag hOk
    refine ⟨of_decide_eq_true facts.signed, facts.cfg, facts.owner, facts.opened, facts.done, hGone, ?_, hFrame⟩
    rw [hOwner]
    exact MathAuto.toNat_add_eq facts.noWrap
  · intro c pid cfg chk owner rest sg ix ms S hLen hTag c0 k0 hBad
    apply incRejects_of_not_ok
    intro post hDisp
    have facts := (close_eval S (Nat.le_add_left 3 rest.length) hLen hTag (incOk_iff_ok.mpr ⟨post, hDisp⟩)).1
    rcases hBad with hNoSg | hOwnNe | hEarly
    · exact hNoSg (of_decide_eq_true facts.signed)
    · exact hOwnNe facts.owner
    · exact Nat.not_le.mpr hEarly facts.opened
  · intro c pid cfg chk owner rest sg ix ms hB hLen hTag hAlias
    apply incRejects_of_not_ok
    intro post hDisp
    have hAl : StrictInput.Aliased CloseCheckpoint.count ms := by
      intro h
      simp [ms, hAlias] at h
    have hRej := parsePrefixStrict_reject_alias (s := serializeTx c ms sg ix pid) CloseCheckpoint.count
      IErr.badParams (serializeTx_valid_input_of_bounds c ms sg ix pid hB) hAl (Nat.le_add_left 3 rest.length)
    rw [dispatch_op6 hB hLen hTag, VerifiedCloseHandlerSilent.entry, StrictInput.bind_error hRej] at hDisp
    cases hDisp
  · intro c pid cfg chk owner rest sg ix post ms S hLen hTag hDisp
    exact marked_dead S (Nat.le_add_left 3 rest.length) hLen hTag hDisp

end Percolator.Incentives.Proofs
