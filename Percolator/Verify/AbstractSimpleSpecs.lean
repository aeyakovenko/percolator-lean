import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.ExitViewAuto
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Core.SimpleOps
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.AbstractKernelSpecsCtx
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open Percolator.Core.Kernels.Specs (DexTrace)
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
def Conserved (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty
elab "simplePrivate% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.SimpleOps (`Percolator.Core.SimpleOps ++ id.getId)))
section
variable {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k : Nat}
theorem clock {s t : SvmState} {slot : UInt64} (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Core.Kernels.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp - 40 :=
  have ⟨rfl, _, hSp, hOut, _⟩ := DoStep.do_getSlot_ok hLo hHi ((AbstractVaultSpecs.kernel_getClock_iff ..).mp h)
  ⟨rfl, fun x hx => hOut x (fun h => hx (Or.inl h)), hSp⟩
theorem freshChecked (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {hCpi : VerifyCpiHandler}
    {size : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState} (h : (AccountView.requireWritable
    (b.slotPtr i.val) >>= fun _ => checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr
    (b.slotPtr i.val) err) (b.sPreCpi hCpi) = .ok () t) : t = b.sPreCpi hCpi ∧ metaIsWritable m (b.key i) = true ∧
    ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧
      SpanValid (b.dataPtr i.val) size := by
  obtain ⟨writable, h⟩ := bind_checkWritable_ok h
  obtain ⟨⟨owner, len⟩, h⟩ := bind_checkOwned_ok h
  obtain rfl := pureM_checkUninitErr _ _ _ _ _ h
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd min4 (fun _ _ => rfl)
    (owner.trans b.lift_progId) len (bind_checkUninitErr_ok (f := fun _ => pure ()) (r := ()) ((bind_ok_iff ..).mpr
      ⟨(), _, h, rfl⟩)).1
  exact ⟨rfl, (ConstructiveChainAuto.slotFacts b i.isLt nd).writable.mp writable, a, ha, ho, hs, hm, hv⟩
theorem fresh (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size : UInt64}
    (minSize : 4 ≤ size.toNat) {t : SvmState}
    (h : (simplePrivate% checkFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ SpanValid (b.dataPtr i.val) size :=
  have ⟨same, writable, a, ha, own, sz, _, valid⟩ := freshChecked (hCpi := defaultCpiHandler) b nd minSize h
  ⟨same, writable, a, ha, own, sz, valid⟩
theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β} {P : α → SvmState → Prop}
    (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) : ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
theorem accountEq (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
theorem acctFit (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (accountEq b ha).symm ▸ hs ▸ Nat.le_refl _
theorem slotDirty (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64}
    {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x :=
  ⟨i, hi, nd, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hs (Nat.le_add_right _ _)) _)⟩
private theorem frameCommit1 (funded : ExistingFunded c m) (b : TxSlotBundle c m sg ix p k)
    (i : Fin k) (nd : b.nonDup i = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧ ∀ key, key ≠ b.key i → (c.accts key = none →
      metaIsWritable m key = false) → (commitTx c m sg t).accts key = c.accts key :=
  let frame := fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  ⟨frame, fun key hne hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun _ _ he hm => hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm))))) hnew (funded key)⟩
theorem fieldWithin {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size)
    (fit : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) := MemStackOr.weaken (fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv
  fun _ member => List.mem_singleton.mp member ▸ fit) h
private theorem keyAfter (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (ni : b.nonDup i = true)
    (nj : b.nonDup j = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) : readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) =
    b.key j := (b.slot_hdr_info_of_unchanged nj (b.hdr_unchanged_of_inDirtyDataSlots (fr.weaken fun _ hx =>
  slotDirty b ni (List.mem_singleton_self _) hsz hx) nj)).1
theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (hne : j ≠ i)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := FrameAuto.slots_disjoint
  (FrameAuto.slot_data_span ni (Nat.le_trans fit (Nat.le_add_right _ _))) (FrameAuto.slot_subspan nj
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])) (Ne.symm hne) ni nj
theorem pureFunding (cfg : UInt64) : PureM (Core.Kernels.checkFundingCfg cfg) :=
  PureM.ite _ (fun _ => PureM.require _ _) (fun _ => PureM.pure _)
private instance (cfg : UInt64) : PureOp (Core.Kernels.checkFundingCfg cfg) := ⟨pureFunding cfg⟩
theorem wSpan_inSpan {m sz o : UInt64} {n : Nat} (hv : SpanValid m sz) (h : o.toNat + n ≤ sz.toNat) {x : Ptr}
    (hx : WSpan (m + o) n x) : inSpan m sz x :=
  let hnw := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : o.toNat ≤ sz.toNat) _) hv.2)
  let hle := hnw.symm ▸ (Nat.add_assoc _ o.toNat n).symm ▸ Nat.add_le_add_left h _
  let h2 := (WSpan.iff_inSpanNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hv.2))).mp hx
  ⟨Nat.le_trans (Nat.le_add_right _ _) (hnw ▸ h2.1), Nat.lt_of_lt_of_le h2.2 hle⟩
end
open Query in
private theorem start_unpack (i : Ptr) : handleStartWindDown i =
    (StartWindDownAccs.unpack i >>= fun a => do
      let p := AccountView.dataPtr a.1
      SolanaM.require ((← Market.get_status p) == STATUS_ACTIVE) PErr.invalidStatus
      let slot ← Core.Kernels.getClockSlot
      let v ← (windDownAction.value () slot).run ⟨fun _ => a.1, a.2.1, a.2.2⟩
      Market.set_status p v) := by
  simp only [handleStartWindDown, StartWindDownAccs.unpack, ByteUpdate.run, windDownAction,
    checkWritable, AccountView.requireWritable, checkOwnedMagic, checkOwned, requireKeyEq, checkMagic,
    run_bind, run_pure, check, same, Key.ptr, size, writable, tag, word, byte, bind_assoc, pure_bind,
    AccountView.readDataU32, loadU32, u64_add_0, AccountView.dataPtr]
  rfl

/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem startWindDown_checked {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ Market.read t b.mktData = {pre with status := STATUS_WINDDOWN} ∧
      MemStackOr b.tx.sPre t (inSpan b.mktData Market.size) := by
  rw [start_unpack] at run
  obtain ⟨⟨_, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl⟩, run⟩ := via run (StartWindDownAccs.unpack_sound bounds)
  dsimp only at run
  svm_peel_all run
  obtain ⟨_, w, ⟨rfl, hClock, _⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  simp only [windDownAction, Query.run_bind, Query.run_pure, Query.word, Query.check, bind_assoc, pure_bind] at run
  svm_peel_all run
  obtain ⟨after, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  have ⟨fit, touched⟩ : MktOff.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size ∧
      MemStackOr (serializeTx c metas signers ix p) t (inSpan (b.tx.dataPtr 0) MktOff.size) :=
    ⟨acctFit b.tx b.mkt_some b.mkt_size, hClock.stack_then (fieldWithin b.mkt_spanValid (by decide) writes)⟩
  have ⟨readPre, readClock⟩ : Market.readBytes b.mktAcct.data = Market.read b.tx.sPre (b.tx.dataPtr 0) ∧
      Market.read w (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    ⟨accountEq b.tx b.mkt_some ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) fit,
     Market.read_eq_of_memStackOr b.mkt_spanValid hClock (fun _ _ h => h.elim)⟩
  exact ⟨b, readPre.symm ▸ ‹_›, by rwa [readPre, ← readClock], after.trans (by rw [readClock, ← readPre]), touched⟩

theorem startWindDown_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : StartWindDownAccs.Bundle c metas signers ix p, MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨b, active, stale, after, touched⟩ := startWindDown_checked bounds run
  have fit := acctFit b.tx b.mkt_some b.mkt_size
  obtain ⟨frame, hUnt⟩ := frameCommit1 funded b.tx ⟨0, by decide⟩ (b.allNonDup 0) fit touched
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ :=
    Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
      (funded _ b.mkt_writable _ b.mkt_some)
  exact ⟨⟨b, active, stale, ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans
    (b.mkt_size.trans (congrArg UInt64.toNat market_offsets_rfl.1.symm)), readPost.trans after⟩, hUnt⟩,
    fun _ => touched⟩
theorem handleStartWindDown_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((startWindDown_effect bounds funded run).1) := (startWindDown_effect bounds funded run).1
private def mkSlotBundle {c metas signers ix p} (bounds : AgaveTxBounds c metas signers ix) {k : Nat}
    (hLen : k ≤ metas.length) : TxSlotBundle c metas signers ix p k where
  hB := bounds
  hLen := hLen
  nonDup := fun i =>
    !((txAccSpecs c metas signers)[i.val]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le i.isLt hLen)).isDup
  hNonDup := fun i h => by
    simpa only [Bool.not_eq_true'] using h

private theorem add_ne_of_lt8 {p : Ptr} (nw : p.toNat + 8 ≤ 2 ^ 64) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i.toNat ≠ j.toNat) :
    p + i ≠ p + j := by
  intro h
  have hTo := congrArg UInt64.toNat h
  rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hTo
  omega

private theorem mem_writeU64_at {s : SvmState} {p v : UInt64} (nw : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).mem p = v.toUInt8 ∧
    (s.writeU64 p v).mem (p + 1) = (v >>> 8).toUInt8 ∧
    (s.writeU64 p v).mem (p + 2) = (v >>> 16).toUInt8 ∧
    (s.writeU64 p v).mem (p + 3) = (v >>> 24).toUInt8 ∧
    (s.writeU64 p v).mem (p + 4) = (v >>> 32).toUInt8 ∧
    (s.writeU64 p v).mem (p + 5) = (v >>> 40).toUInt8 ∧
    (s.writeU64 p v).mem (p + 6) = (v >>> 48).toUInt8 ∧
    (s.writeU64 p v).mem (p + 7) = (v >>> 56).toUInt8 := by
  have neq (i j : UInt64) (hi : i.toNat < 8) (hj : j.toNat < 8) (h : i.toNat ≠ j.toNat) :
      p + i ≠ p + j := add_ne_of_lt8 nw hi hj h
  have ne0 (j : UInt64) (hj : j.toNat < 8) (h : 0 ≠ j.toNat) : p ≠ p + j := by
    simpa [u64_add_0] using neq 0 j (by decide) hj h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (ne0 1 (by decide) (by decide)), beq_false_of_ne (ne0 2 (by decide) (by decide)),
      beq_false_of_ne (ne0 3 (by decide) (by decide)), beq_false_of_ne (ne0 4 (by decide) (by decide)),
      beq_false_of_ne (ne0 5 (by decide) (by decide)), beq_false_of_ne (ne0 6 (by decide) (by decide)),
      beq_false_of_ne (ne0 7 (by decide) (by decide)), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 1 2 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 1 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 1 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 1 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 1 6 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 1 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 2 3 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 2 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 2 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 2 6 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 2 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 3 4 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 3 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 3 6 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 3 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 4 5 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 4 6 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 4 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 5 6 (by decide) (by decide) (by decide)),
      beq_false_of_ne (neq 5 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_false_of_ne (neq 6 7 (by decide) (by decide) (by decide)),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · rw [← memWriteU64_eq_writeU64_mem]
    unfold memWriteU64 memWriteU8
    simp only [beq_self_eq_true, ↓reduceIte]

private theorem u64_write_u32_bytes {s : SvmState} {p : Ptr} (nw : p.toNat + 8 ≤ 2 ^ 64) (v : UInt32) :
    (s.writeU64 p v.toUInt64).readU32 p = v ∧
    (s.writeU64 p v.toUInt64).readU8 (p + 4) = 0 := by
  obtain ⟨m0, m1, m2, m3, m4, _, _, _⟩ := mem_writeU64_at (s := s) (v := v.toUInt64) nw
  refine ⟨?_, ?_⟩
  · unfold SvmState.readU32
    simp only [m0, m1, m2, m3]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt32.toBitVec_toUInt64,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hi, h, show i < 16 by omega, show i < 24 by omega, show i < 64 by omega]
    · simp [hi, show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
        show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, show i < 64 by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
        show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega,
        show i < 64 by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
        show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega,
        show 24 + (i - 24) = i by omega, show i < 64 by omega]
  · change (s.writeU64 p v.toUInt64).mem (p + 4) = 0
    rw [m4]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [UInt32.toBitVec_toUInt64, hi]

private theorem writeU8_eq_writeU64_of_mem {s : SvmState} {p q v : UInt64} {b : UInt8}
    (h : (s.writeU64 p v).mem = (s.writeU8 q b).mem) :
    s.writeU8 q b = s.writeU64 p v := by
  cases s
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8 at h ⊢
  dsimp only at h ⊢
  rw [h]

theorem u64_write_patch_status_mem {s : SvmState} {p : Ptr} (nw : p.toNat + 8 ≤ 2 ^ 64) (st : UInt8) :
    (s.writeU64 p (Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 p) st)).mem =
      (s.writeU8 (p + 4) st).mem := by
  have hRd := mem_writeU64_at (s := s) (v := Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 p) st) nw
  have hShift : Market.statusOff * 8 = (32 : UInt64) := by decide
  have hMask : ~~~((0xFF : UInt64) <<< 32) = (0xFFFFFF00FFFFFFFF : UInt64) := by decide
  have hW : Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 p) st =
      (s.readU64 p &&& (0xFFFFFF00FFFFFFFF : UInt64)) ||| (st.toUInt64 <<< 32) := by
    unfold Core.Impl.SimpleOpsDsl.patchMarketStatus
    dsimp only
    rw [hShift, hMask]
  have hB : (s.readU64 p).toUInt8 = s.mem p ∧
      (s.readU64 p >>> 8).toUInt8 = s.mem (p + 1) ∧
      (s.readU64 p >>> 16).toUInt8 = s.mem (p + 2) ∧
      (s.readU64 p >>> 24).toUInt8 = s.mem (p + 3) ∧
      (s.readU64 p >>> 40).toUInt8 = s.mem (p + 5) ∧
      (s.readU64 p >>> 48).toUInt8 = s.mem (p + 6) ∧
      (s.readU64 p >>> 56).toUInt8 = s.mem (p + 7) := by
    have hEq := memReadBytes_8_eq_u64ToLeBytes s.mem p
    have ha : ∀ k : UInt64, p + k + 1 = p + (k + 1) := fun k => u64_add_assoc p k 1
    simp only [memReadBytes, u64ToLeBytes, ha, List.cons.injEq, and_true] at hEq
    exact ⟨hEq.1.symm, hEq.2.1.symm, hEq.2.2.1.symm, hEq.2.2.2.1.symm,
      hEq.2.2.2.2.2.1.symm, hEq.2.2.2.2.2.2.1.symm, hEq.2.2.2.2.2.2.2.symm⟩
  have hSame (sh : UInt64) (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24 ∨ sh = 40 ∨ sh = 48 ∨ sh = 56) :
      ((Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 p) st) >>> sh).toUInt8 =
        (s.readU64 p >>> sh).toUInt8 := by
    rw [hW]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [UInt8.toBitVec_toUInt64]
  have hSt : ((Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 p) st) >>> 32).toUInt8 = st := by
    rw [hW]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [UInt8.toBitVec_toUInt64]
  funext a
  by_cases ha : inSpan p 8 a
  · unfold inSpan at ha
    have hLe : p ≤ a := UInt64.le_iff_toNat_le.mpr ha.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (a - p).toNat = a.toNat - p.toNat := UInt64.toNat_sub_of_le _ _ hLe
    have hOff : (a - p).toNat < 8 := by omega
    have haEq : a = p + (a - p) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by omega), hSub]
      omega
    have hCases : a = p ∨ a = p + 1 ∨ a = p + 2 ∨ a = p + 3 ∨ a = p + 4 ∨ a = p + 5 ∨ a = p + 6 ∨ a = p + 7 := by
      rw [haEq]
      have hd : (a - p).toNat = 0 ∨ (a - p).toNat = 1 ∨ (a - p).toNat = 2 ∨ (a - p).toNat = 3 ∨
          (a - p).toNat = 4 ∨ (a - p).toNat = 5 ∨ (a - p).toNat = 6 ∨ (a - p).toNat = 7 := by omega
      have hEqU : a - p = UInt64.ofNat (a - p).toNat := UInt64.ofNat_toNat.symm
      rw [hEqU]
      rcases hd with h | h | h | h | h | h | h | h
      · rw [h]
        exact Or.inl (u64_add_0 p)
      · rw [h]
        exact Or.inr (Or.inl rfl)
      · rw [h]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    have hNe4 (k : UInt64) (hk : k.toNat < 8) (hne : k.toNat ≠ 4) : p + k ≠ p + 4 := by
      intro h
      have hTo := congrArg UInt64.toNat h
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h4] at hTo
      omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : a ≠ a + 4 := by
        have h := hNe4 0 (by decide) (by decide)
        rwa [u64_add_0] at h
      have h0s : (Core.Impl.SimpleOpsDsl.patchMarketStatus (s.readU64 a) st).toUInt8 = (s.readU64 a).toUInt8 := by
        simpa using hSame 0 (Or.inl rfl)
      simp only [SvmState.writeU8, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact hRd.1.trans (h0s.trans hB.1)
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 1 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.1.trans ((hSame 8 (by decide)).trans hB.2.1)
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 2 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.2.1.trans ((hSame 16 (by decide)).trans hB.2.2.1)
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 3 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.2.2.1.trans ((hSame 24 (by decide)).trans hB.2.2.2.1)
    · simp only [SvmState.writeU8, beq_self_eq_true, ↓reduceIte]
      exact hRd.2.2.2.2.1.trans hSt
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 5 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.2.2.2.2.1.trans ((hSame 40 (by decide)).trans hB.2.2.2.2.1)
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 6 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.2.2.2.2.2.1.trans ((hSame 48 (by decide)).trans hB.2.2.2.2.2.1)
    · simp only [SvmState.writeU8, beq_false_of_ne (hNe4 7 (by decide) (by decide)), Bool.false_eq_true, ↓reduceIte]
      exact hRd.2.2.2.2.2.2.2.trans ((hSame 56 (by decide)).trans hB.2.2.2.2.2.2)
  · rw [mem_writeU64_outside_span s p a _ (by omega) ha]
    unfold SvmState.writeU8
    have hneq : a ≠ p + 4 := by
      intro heq
      apply ha
      rw [heq]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by omega)
      exact ⟨by omega, by omega⟩
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]

private theorem bind_bounded {ι α β : Type} {l : Nat} (q : Query ι l α) (f : α → Query ι l β) (x : Query.Inputs ι)
    (hq : q.bounded x) (hf : ∀ a, q.eval x = .ok a → (f a).bounded x) : (q >>= f).bounded x :=
  ⟨hq, hf⟩

theorem initPortfolio_read_bounded (x : Query.Inputs Core.Impl.SimpleOpsDsl.Slot3) :
    Core.Impl.SimpleOpsDsl.initPortfolioHandler.read.bounded x := by
  open Core.Impl.SimpleOpsDsl in
  have wf0 : (dexReadSpec (ι := Slot3)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed dexReadSpec Dex.size Dex.magicOff
    decide
  have wf1 : (freshSpec (ι := Slot3) PflOff.size).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed freshSpec PflOff.size
    decide
  have wf2 : (sigSpec (ι := Slot3)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed sigSpec
    decide
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a0 dexReadSpec wf0 x)
  intro _ _
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a1 (freshSpec PflOff.size) wf1 x)
  intro _ _
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a2 sigSpec wf2 x)
  intro _ _
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩

private theorem storePubkeyWords_spec {base off : UInt64} {k : Pubkey} {s0 t : SvmState} {sz : UInt64}
    (hv : SpanValid base sz) (fit : off.toNat + 32 ≤ sz.toNat)
    (h : (storeU64 base off k.w0 >>= fun _ => storeU64 base (off + 8) k.w1 >>= fun _ =>
      storeU64 base (off + 16) k.w2 >>= fun _ => storeU64 base (off + 24) k.w3) s0 = .ok () t) :
    readPubkey t (base + off) = k ∧ StructMemWrites base [⟨off, 32⟩] s0 t := by
  obtain ⟨⟨⟩, s1, h0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s2, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s3, h2, h3⟩ := (bind_ok_iff ..).mp h
  have hSzLt : sz.toNat < 2 ^ 64 := sz.toBitVec.isLt
  have hBase : base.toNat + off.toNat + 32 < 2 ^ 64 := by
    have := hv.2
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have ho8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have ho16 : (off + 16).toNat = off.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have ho24 : (off + 24).toNat = off.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have nw0 := (hv.field_noWrap (off := off) (w := 8) (by omega)).2.1
  have nw1 := (hv.field_noWrap (off := off + 8) (w := 8) (by omega)).2.1
  have nw2 := (hv.field_noWrap (off := off + 16) (w := 8) (by omega)).2.1
  have nw3 := (hv.field_noWrap (off := off + 24) (w := 8) (by omega)).2.1
  have hs1 : s1 = s0.writeU64 (base + off) k.w0 := (storeU64_ok_iff ..).mp h0
  have hs2 : s2 = s1.writeU64 (base + (off + 8)) k.w1 := (storeU64_ok_iff ..).mp h1
  have hs3 : s3 = s2.writeU64 (base + (off + 16)) k.w2 := (storeU64_ok_iff ..).mp h2
  have ht : t = s3.writeU64 (base + (off + 24)) k.w3 := (storeU64_ok_iff ..).mp h3
  have hW0 : StructMemWrites base [⟨off, 8⟩] s0 s1 := StructMemWrites.storeU64 nw0 h0
  have hW1 : StructMemWrites base [⟨off + 8, 8⟩] s1 s2 := StructMemWrites.storeU64 nw1 h1
  have hW2 : StructMemWrites base [⟨off + 16, 8⟩] s2 s3 := StructMemWrites.storeU64 nw2 h2
  have hW3 : StructMemWrites base [⟨off + 24, 8⟩] s3 t := StructMemWrites.storeU64 nw3 h3
  have hSub (o : UInt64) (ho : off.toNat ≤ o.toNat ∧ o.toNat + 8 ≤ off.toNat + 32) :
      ∀ x, inSpan (base + o) 8 x → inSpan (base + off) 32 x := by
    intro x hx
    unfold inSpan at hx ⊢
    have hbo : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hboff : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hW : StructMemWrites base [⟨off, 32⟩] s0 t := by
    have w0' : StructMemWrites base [⟨off, 32⟩] s0 s1 := MemStackOr.weaken (fun x hx => by
      obtain ⟨f, hf, hIn⟩ := hx
      rw [List.mem_singleton.mp hf] at hIn
      exact ⟨⟨off, 32⟩, List.mem_singleton_self _, hSub off ⟨Nat.le_refl _, by omega⟩ x hIn⟩) hW0
    have w1' : StructMemWrites base [⟨off, 32⟩] s1 s2 := MemStackOr.weaken (fun x hx => by
      obtain ⟨f, hf, hIn⟩ := hx
      rw [List.mem_singleton.mp hf] at hIn
      exact ⟨⟨off, 32⟩, List.mem_singleton_self _, hSub (off + 8) (by omega) x hIn⟩) hW1
    have w2' : StructMemWrites base [⟨off, 32⟩] s2 s3 := MemStackOr.weaken (fun x hx => by
      obtain ⟨f, hf, hIn⟩ := hx
      rw [List.mem_singleton.mp hf] at hIn
      exact ⟨⟨off, 32⟩, List.mem_singleton_self _, hSub (off + 16) (by omega) x hIn⟩) hW2
    have w3' : StructMemWrites base [⟨off, 32⟩] s3 t := MemStackOr.weaken (fun x hx => by
      obtain ⟨f, hf, hIn⟩ := hx
      rw [List.mem_singleton.mp hf] at hIn
      exact ⟨⟨off, 32⟩, List.mem_singleton_self _, hSub (off + 24) (by omega) x hIn⟩) hW3
    exact ((w0'.trans_same w1').trans_same w2').trans_same w3'
  have ha1 : base + off + 8 = base + (off + 8) := UInt64.add_assoc base off 8
  have ha2 : base + off + 16 = base + (off + 16) := UInt64.add_assoc base off 16
  have ha3 : base + off + 24 = base + (off + 24) := UInt64.add_assoc base off 24
  have hDisj (a b : Nat) (hab : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 ≤ 32) (hb : b + 8 ≤ 32) :
      spansDisjoint (base + (off + UInt64.ofNat a)) 8 (base + (off + UInt64.ofNat b)) 8 := by
    have hUa : (UInt64.ofNat a).toNat = a := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hUb : (UInt64.ofNat b).toNat = b := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hOa : (off + UInt64.ofNat a).toNat = off.toNat + a := by
      rw [u64_add_toNat_noWrap (by omega), hUa]
    have hOb : (off + UInt64.ofNat b).toNat = off.toNat + b := by
      rw [u64_add_toNat_noWrap (by omega), hUb]
    have hTa : (base + (off + UInt64.ofNat a)).toNat = base.toNat + off.toNat + a := by
      rw [u64_add_toNat_noWrap (by omega), hOa]
      omega
    have hTb : (base + (off + UInt64.ofNat b)).toNat = base.toNat + off.toNat + b := by
      rw [u64_add_toNat_noWrap (by omega), hOb]
      omega
    rcases hab with h | h
    · left
      omega
    · right
      omega
  refine ⟨?_, hW⟩
  unfold readPubkey
  rw [ha1, ha2, ha3]
  let sf := (((s0.writeU64 (base + off) k.w0).writeU64 (base + (off + 8)) k.w1).writeU64
      (base + (off + 16)) k.w2).writeU64 (base + (off + 24)) k.w3
  have htsf : t = sf := by rw [ht, hs3, hs2, hs1]
  rw [htsf]
  have r3 : sf.readU64 (base + (off + 24)) = k.w3 :=
    SvmState.readU64_writeU64_same _ _ _
  have r2 : sf.readU64 (base + (off + 16)) = k.w2 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ nw3 nw2 (hDisj 24 16 (by omega) (by omega) (by omega)),
      SvmState.readU64_writeU64_same]
  have r1 : sf.readU64 (base + (off + 8)) = k.w1 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ nw3 nw1 (hDisj 24 8 (by omega) (by omega) (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ nw2 nw1 (hDisj 16 8 (by omega) (by omega) (by omega)),
      SvmState.readU64_writeU64_same]
  have r0 : sf.readU64 (base + off) = k.w0 := by
    have h0eq : base + (off + UInt64.ofNat 0) = base + off := by
      change base + (off + 0) = base + off
      rw [u64_add_0]
    rw [readU64_writeU64_disjoint_span _ _ _ _ nw3 nw0 (h0eq ▸ hDisj 24 0 (by omega) (by omega) (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ nw2 nw0 (h0eq ▸ hDisj 16 0 (by omega) (by omega) (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ nw1 nw0 (h0eq ▸ hDisj 8 0 (by omega) (by omega) (by omega)),
      SvmState.readU64_writeU64_same]
  change Pubkey.mk (sf.readU64 (base + off)) (sf.readU64 (base + (off + 8)))
    (sf.readU64 (base + (off + 16))) (sf.readU64 (base + (off + 24))) = k
  rw [r0, r1, r2, r3]

/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records. -/
theorem initPortfolio_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  open Core.Impl.SimpleOpsDsl in
  unfold handleInitPortfolio runStrict3 runDirect Query.Update.run at run
  obtain ⟨⟨a0, a1, a2, ixS, pid⟩, sP, hParse, run⟩ := (bind_ok_iff ..).mp run
  let txAll : TxSlotBundle c metas signers ix p metas.length := mkSlotBundle bounds (Nat.le_refl _)
  obtain ⟨rfl, h3', rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := txAll.validInput.parseStrict3_ok hParse
  have h3 : 3 ≤ metas.length := by
    rw [← txAccSpecs_length c metas signers]
    exact h3'
  let tx3 : TxSlotBundle c metas signers ix p 3 := mkSlotBundle bounds h3
  let idx : Slot3 → Fin metas.length := fun
    | .a0 => ⟨0, by omega⟩
    | .a1 => ⟨1, by omega⟩
    | .a2 => ⟨2, by omega⟩
  have full : ∀ i : Slot3, txAll.nonDup (idx i) = true := fun i => by
    cases i
    · simp only [txAll, mkSlotBundle, idx, TxSlotBundle.specs] at nd0 ⊢
      simp only [nd0, Bool.not_false]
    · simp only [txAll, mkSlotBundle, idx, TxSlotBundle.specs] at nd1 ⊢
      simp only [nd1, Bool.not_false]
    · simp only [txAll, mkSlotBundle, idx, TxSlotBundle.specs] at nd2 ⊢
      simp only [nd2, Bool.not_false]
  obtain ⟨hIxReq, run⟩ := Verify.bind_require_ok run
  have hIx1 : 1 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIxReq)
    have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      have hSm := bounds.2.2
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    exact hLen ▸ hGe
  have hDec := Query.decodeSlots txAll idx full (MemStackOr.refl _ _) hIx1
  have hCurEq : (⟨(fun i => match i with
        | .a0 => accPtr ACC_MEM_LO txAll.specs 0
        | .a1 => accPtr ACC_MEM_LO txAll.specs 1
        | .a2 => accPtr ACC_MEM_LO txAll.specs 2),
      ⟨afterAccsPtr ACC_MEM_LO txAll.specs + 8, UInt64.ofNat ix.size⟩,
      afterAccsPtr ACC_MEM_LO txAll.specs + 8 + UInt64.ofNat ix.size⟩ : Query.Cursor Slot3) =
      Query.slotCursor txAll idx := by
    unfold Query.slotCursor TxSlotBundle.slotPtr
    congr 1
    funext i
    cases i
    all_goals rfl
  change (initPortfolioHandler.read.run (Query.slotCursor txAll idx) >>= fun a => _) txAll.sPre = .ok () t at run
  have hReadValid := initPortfolioHandler.read.valid hDec (initPortfolio_read_bounded _)
  obtain ⟨keys, sR, hReadOk, run⟩ := (bind_ok_iff ..).mp run
  rw [hReadValid] at hReadOk
  cases hEv : initPortfolioHandler.read.eval (Query.inputs c metas signers ix p idx) with
  | error _ =>
    rw [hEv] at hReadOk
    cases hReadOk
  | ok kv =>
    rw [hEv] at hReadOk
    cases hReadOk
    simp only [initPortfolioHandler, requireSpec, Query.query_bind, Query.exists_unit,
      VerifiedHandler.AccountSpec.check_eval_ok_iff, Query.size, Query.check,
      Core.Impl.readKey, Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      and_true, Pure.pure, Query.pure] at hEv
    obtain ⟨hDexSat, hPflSat, hSigSat, hDSz, hPSz, hKeysEq⟩ := hEv
    have hOwnerSig : tx3.key ⟨2, by decide⟩ ∈ signers := by
      have hS := hSigSat.signer rfl
      simpa [Query.inputs, idx, TxSlotBundle.key, TxSlotBundle.accMeta] using hS
    have hAllNd : ∀ i : Fin 3, tx3.nonDup i = true := fun i => by
      rcases i with ⟨_ | _ | _ | j, hj⟩
      · simp only [tx3, mkSlotBundle, TxSlotBundle.specs] at nd0 ⊢
        simp only [nd0, Bool.not_false]
      · simp only [tx3, mkSlotBundle, TxSlotBundle.specs] at nd1 ⊢
        simp only [nd1, Bool.not_false]
      · simp only [tx3, mkSlotBundle, TxSlotBundle.specs] at nd2 ⊢
        simp only [nd2, Bool.not_false]
      · omega
    let b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p := ⟨tx3, hAllNd, hOwnerSig⟩
    have hKey0 : b.dexKey = (metas[0]'(by omega)).key := rfl
    have hKey1 : b.pflKey = (metas[1]'(by omega)).key := rfl
    have hKey2 : b.ownerKey = (metas[2]'(by omega)).key := rfl
    have hPflWr : metaIsWritable metas b.pflKey = true := by
      rw [hKey1]
      simpa [Query.inputs, idx] using hPflSat.writable rfl
    have hPflSzNat : (c.acctOrEmpty b.pflKey).data.size = PflOff.size.toNat := by
      have hEq : UInt64.ofNat (c.acctOrEmpty b.pflKey).data.size = PflOff.size := by
        rw [hKey1]
        simpa [Query.inputs, idx] using hPSz
      have hLt : (c.acctOrEmpty b.pflKey).data.size < 2 ^ 64 := by
        have hB := bounds.2.1 (metas[1]'(by omega)) (List.getElem_mem _)
        rw [hKey1]
        omega
      have hTo := congrArg UInt64.toNat hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hTo
    have hOld : c.accts b.pflKey = some (c.acctOrEmpty b.pflKey) :=
      AbstractVaultSpecs.present_of_data_size_pos (by
        rw [hPflSzNat]
        decide)
    let old := c.acctOrEmpty b.pflKey
    have hOldOwn : old.owner = p := by
      dsimp only [old]
      rw [hKey1]
      simpa [Query.inputs, idx, freshSpec] using hPflSat.owner
    have hOldMag : byteArrayReadU32 old.data 0 = 0 := by
      have hT := hPflSat.tag 0 0 rfl
      dsimp only [old]
      rw [hKey1]
      simpa [Query.inputs, idx] using hT
    have hv : SpanValid (b.tx.dataPtr 1) PflOff.size :=
      (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (b.allNonDup 1)).spanValid (w := PflOff.size)
        (by
          show PflOff.size.toNat ≤ (c.acctOrEmpty b.pflKey).data.size
          omega)
    have hs : PflOff.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := by
      show PflOff.size.toNat ≤ (c.acctOrEmpty b.pflKey).data.size
      omega
    have arr := portfolioLayout.frame_of_spanValid hv
    have hh := portfolioLayout.hdr_spanValid arr
    dsimp only [initPortfolioHandler, Pure.pure, SolanaM.pure, Query.Scalar.pure, Query.Update.run,
      writesZeroWords, writesPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil,
      Query.Event.emit, Query.slotCursor, idx] at run
    have hRunTail : (LeanSVM.CPI.zeroWords (b.tx.dataPtr 1) 0 (PflOff.size >>> 3) >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) PortfolioHeader.magicOff MAGIC_PORTFOLIO.toUInt64 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) PortfolioHeader.dexOff keys.1.w0 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 8) keys.1.w1 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 16) keys.1.w2 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 24) keys.1.w3 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) PortfolioHeader.ownerOff keys.2.w0 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 8) keys.2.w1 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 16) keys.2.w2 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 24) keys.2.w3 >>= fun _ =>
        log64 0 0 0 0 0) b.tx.sPre = .ok () t := by
      dsimp only [Bind.bind, SolanaM.bind, SolanaM.pure, AccountView.dataPtr] at run ⊢
      have hSPre : txAll.sPre = b.tx.sPre := rfl
      have hPtr1 : accPtr ACC_MEM_LO txAll.specs 1 + ABI.accDataOffset = b.tx.dataPtr 1 := rfl
      rw [hSPre, hPtr1] at run
      exact run
    obtain ⟨⟨⟩, s0, hZero, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, s1, hMagSt, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd0, hD0, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd1, hD1, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd2, hD2, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, s2, hD3, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, so0, hO0, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, so1, hO1, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, so2, hO2, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, s3, hO3, hLog⟩ := (bind_ok_iff ..).mp hRunTail
    have hDexSt : (storeU64 (b.tx.dataPtr 1) PortfolioHeader.dexOff keys.1.w0 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 8) keys.1.w1 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 16) keys.1.w2 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.dexOff + 24) keys.1.w3) s1 = .ok () s2 := by
      simp only [Bind.bind, SolanaM.bind, hD0, hD1, hD2, hD3]
    have hOwnSt : (storeU64 (b.tx.dataPtr 1) PortfolioHeader.ownerOff keys.2.w0 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 8) keys.2.w1 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 16) keys.2.w2 >>= fun _ =>
        storeU64 (b.tx.dataPtr 1) (PortfolioHeader.ownerOff + 24) keys.2.w3) s2 = .ok () s3 := by
      simp only [Bind.bind, SolanaM.bind, hO0, hO1, hO2, hO3]
    obtain ⟨_, _, _, _, z8, _, z32, z64, zKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) hZero
    have hzHdr : PortfolioHeader.read s0 (b.tx.dataPtr 1) = zeroHeader := by
      unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
      simp (discharger := decide) only [z8, z32, z64, zKey]
      rfl
    have nw0 := (hh.field_noWrap (off := 0) (w := 8) (by decide)).2.1
    have hs1 : s1 = s0.writeU64 (b.tx.dataPtr 1 + PortfolioHeader.magicOff) MAGIC_PORTFOLIO.toUInt64 :=
      (storeU64_ok_iff ..).mp hMagSt
    have w1 : StructMemWrites (b.tx.dataPtr 1) [⟨0, 8⟩] s0 s1 := StructMemWrites.storeU64 nw0 hMagSt
    obtain ⟨hM32, hL8⟩ := u64_write_u32_bytes (s := s0) nw0 MAGIC_PORTFOLIO
    have m1 : PortfolioHeader.read s1 (b.tx.dataPtr 1) =
        { zeroHeader with magic := MAGIC_PORTFOLIO } := by
      rw [← hzHdr]
      unfold PortfolioHeader.read
      have rU64 (o : UInt64) (hf : o.toNat + 8 ≤ 144)
          (hd : ∀ (g : FieldSpan), g ∈ [⟨0, 8⟩] → o.toNat + 8 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
        StructMemWrites.readU64_of_disj w1 hh hf (by decide) hd
      have rKey (o : UInt64) (hf : o.toNat + 32 ≤ 144)
          (hd : ∀ (g : FieldSpan), g ∈ [⟨0, 8⟩] → o.toNat + 32 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
        StructMemWrites.readPubkey_of_disj w1 hh hf (by decide) hd
      have hM32' : s1.readU32 (b.tx.dataPtr 1 + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO := by
        rw [hs1]
        simpa [PortfolioHeader.magicOff, u64_add_0] using hM32
      have hL8' : s1.readU8 (b.tx.dataPtr 1 + PortfolioHeader.legCountOff) = 0 := by
        rw [hs1]
        simpa [PortfolioHeader.magicOff, PortfolioHeader.legCountOff, u64_add_0] using hL8
      have hzLeg : s0.readU8 (b.tx.dataPtr 1 + PortfolioHeader.legCountOff) = 0 := z8 4 (by decide)
      rw [hM32', hL8', hzLeg,
        rU64 PortfolioHeader.portfolioIdOff (by decide) (by decide),
        rU64 PortfolioHeader.totalLockedMmOff (by decide) (by decide),
        rKey PortfolioHeader.dexOff (by decide) (by decide),
        rKey PortfolioHeader.ownerOff (by decide) (by decide),
        rU64 PortfolioHeader.capitalOff (by decide) (by decide),
        rU64 PortfolioHeader.totalMmOff (by decide) (by decide),
        rU64 PortfolioHeader.totalImOff (by decide) (by decide),
        rKey PortfolioHeader.matcherCtxOff (by decide) (by decide)]
    obtain ⟨hDexR, w2⟩ := storePubkeyWords_spec hh (by decide) hDexSt
    obtain ⟨hOwnR, w3⟩ := storePubkeyWords_spec hh (by decide) hOwnSt
    have hLogEq : t.mem = s3.mem := by
      unfold log64 sysLog64 at hLog
      cases hLog
      rfl
    have hLogFr : MemStackOr s3 t (fun _ => False) := fun x _ => hLogEq ▸ rfl
    have m2 : PortfolioHeader.read s2 (b.tx.dataPtr 1) =
        { zeroHeader with magic := MAGIC_PORTFOLIO, dex := keys.1 } := by
      have hStep : PortfolioHeader.read s2 (b.tx.dataPtr 1) =
          { PortfolioHeader.read s1 (b.tx.dataPtr 1) with dex := keys.1 } := by
        unfold PortfolioHeader.read
        have r32 := StructMemWrites.readU32_of_disj (off := 0) w2 hh (by decide) (by decide) (by decide)
        have r8 := StructMemWrites.readU8_of_disj (off := 4) w2 hh (by decide) (by decide) (by decide)
        have r64 (o : UInt64) (hf : o.toNat + 8 ≤ 144)
            (hd : ∀ (g : FieldSpan), g ∈ [⟨24, 32⟩] →
              o.toNat + 8 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
          StructMemWrites.readU64_of_disj w2 hh hf (by decide) hd
        have rK (o : UInt64) (hf : o.toNat + 32 ≤ 144)
            (hd : ∀ (g : FieldSpan), g ∈ [⟨24, 32⟩] →
              o.toNat + 32 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
          StructMemWrites.readPubkey_of_disj w2 hh hf (by decide) hd
        rw [r32, r8, r64 8 (by decide) (by decide), r64 16 (by decide) (by decide), hDexR,
          rK 56 (by decide) (by decide), r64 88 (by decide) (by decide),
          r64 96 (by decide) (by decide), r64 104 (by decide) (by decide), rK 112 (by decide) (by decide)]
      rw [hStep, m1]
    have m3 : PortfolioHeader.read s3 (b.tx.dataPtr 1) =
        { zeroHeader with magic := MAGIC_PORTFOLIO, dex := keys.1, owner := keys.2 } := by
      have hStep : PortfolioHeader.read s3 (b.tx.dataPtr 1) =
          { PortfolioHeader.read s2 (b.tx.dataPtr 1) with owner := keys.2 } := by
        unfold PortfolioHeader.read
        have r32 := StructMemWrites.readU32_of_disj (off := 0) w3 hh (by decide) (by decide) (by decide)
        have r8 := StructMemWrites.readU8_of_disj (off := 4) w3 hh (by decide) (by decide) (by decide)
        have r64 (o : UInt64) (hf : o.toNat + 8 ≤ 144)
            (hd : ∀ (g : FieldSpan), g ∈ [⟨56, 32⟩] →
              o.toNat + 8 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
          StructMemWrites.readU64_of_disj w3 hh hf (by decide) hd
        have rK (o : UInt64) (hf : o.toNat + 32 ≤ 144)
            (hd : ∀ (g : FieldSpan), g ∈ [⟨56, 32⟩] →
              o.toNat + 32 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ o.toNat) :=
          StructMemWrites.readPubkey_of_disj w3 hh hf (by decide) hd
        rw [r32, r8, r64 8 (by decide) (by decide), r64 16 (by decide) (by decide),
          rK 24 (by decide) (by decide), hOwnR, r64 88 (by decide) (by decide),
          r64 96 (by decide) (by decide), r64 104 (by decide) (by decide), rK 112 (by decide) (by decide)]
      rw [hStep, m2]
    have hKv1 : keys.1 = b.dexKey := by
      rw [hKey0]
      have := congrArg Prod.fst hKeysEq.symm
      simpa [Query.inputs, idx] using this
    have hKv2 : keys.2 = b.ownerKey := by
      rw [hKey2]
      have := congrArg Prod.snd hKeysEq.symm
      simpa [Query.inputs, idx] using this
    have m4 : PortfolioHeader.read t (b.tx.dataPtr 1) =
        { zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey } := by
      rw [← hKv1, ← hKv2, ← m3]
      exact PortfolioHeader.read_eq_of_memStackOr hh hLogFr (fun _ _ hf => hf)
    have fHdr : MemStackOr s0 t (inSpan (b.tx.dataPtr 1) 144) :=
      (((fieldWithin hh (by decide) w1).trans_same (fieldWithin hh (by decide) w2)).trans_same
        (fieldWithin hh (by decide) w3)).trans_same (hLogFr.weaken fun _ hf => False.elim hf)
    have fH : MemStackOr b.tx.sPre t (inSpan (b.tx.dataPtr 1) PflOff.size) :=
      (zeroWords_memStackOr_span hv (by decide) hZero).trans_same
        (fHdr.weaken fun _ hx => ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩)
    obtain ⟨frame, hUnt⟩ := frameCommit1 funded b.tx 1 (b.allNonDup 1) hs fH
    obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ :=
      portfolioLayout.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hOld
      (Nat.le_of_eq (hPflSzNat.trans (by decide)).symm) hPflWr (funded _ hPflWr _ hOld)
    refine ⟨⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hOldOwn,
      hSz.trans (hPflSzNat.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)),
      hdr.trans m4, fun j hj => ?_⟩, hUnt⟩, fun _ => ⟨old, hOld, hPflSzNat, hOldMag, fH⟩⟩
    have hm := (by decide : ∀ k < 8, (UInt64.ofNat k * 104).toNat = k * 104) j hj
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have fit (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ 104) : (144 + (UInt64.ofNat j * 104 + o)).toNat + w ≤ 976 := by
      have ha := u64_add_toNat_noWrap (a := UInt64.ofNat j * 104) (b := o)
        (hm ▸ (by omega : j * 104 + o.toNat < 2 ^ 64))
      rw [u64_add_toNat_noWrap (h144 ▸ ha ▸ hm ▸ (by omega : 144 + (j * 104 + o.toNat) < 2 ^ 64)), ha, hm, h144]
      omega
    have hjLt : (UInt64.ofNat j).toNat < 8 := by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine (slots j hj).trans ((Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr hjLt) fHdr
      (fun _ hS hH => not_inSpan_of_spansDisjoint (portfolioLayout.hdr_disj_slot arr hjLt) hS hH)).trans ?_)
    change Leg.read s0 (b.tx.dataPtr 1 + 144 + UInt64.ofNat j * 104) = zeroLeg
    unfold Leg.read zeroLeg Leg.readBytes
    simp (discharger := decide) only [UInt64.add_assoc, fun o hf => z8 (144 + (UInt64.ofNat j * 104 + o)) (fit o 1 hf),
      fun o hf => z64 (144 + (UInt64.ofNat j * 104 + o)) (fit o 8 hf), fun o hf =>
        zKey (144 + (UInt64.ofNat j * 104 + o)) (fit o 32 hf)]
    rfl
theorem handleInitPortfolio_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((initPortfolio_effect bounds funded run).1) := (initPortfolio_effect bounds funded run).1
/-- Op 22 preserves every other header field and every leg. -/
theorem setPortfolioMatcher_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds)
  have nd0 := b.allNonDup 0
  obtain ⟨⟨⟩, _, ⟨writable, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable nd0)
  obtain ⟨⟨⟩, _, ⟨rfl, old, hold, hProg, size, hMagic, hv⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic nd0 (by decide))
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (PortfolioHeader.require_owner_ok_iff ..).mp
  have sz := acctFit b.tx hold size
  have readPre : PortfolioHeader.readBytes old.data = PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hold ▸ PortfolioHeader.readBytes_eq_read_pre b.tx nd0 (Nat.le_trans (by decide) sz)
  obtain ⟨count, _, ⟨hc, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  have countLen : count.toNat = metas.length := by rw [hc, b.tx.validInput.numAccsEq, TxSlotBundle.specs,
    txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hh : SpanValid (b.tx.dataPtr 0) PortfolioHeader.size :=
    portfolioLayout.hdr_spanValid (portfolioLayout.frame_of_spanValid hv)
  suffices res : PortfolioHeader.read t (b.tx.dataPtr 0) = {PortfolioHeader.readBytes old.data with
      matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
      StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t by
    obtain ⟨frame, hUnt⟩ := frameCommit1 funded b.tx ⟨0, by decide⟩ nd0 sz (fieldWithin hv (by decide) res.2)
    obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame nd0 hold
      (Nat.le_of_eq (size.trans (by decide)).symm) writable (funded _ writable _ hold)
    exact ⟨⟨b, old, hold, readPre ▸ auth.trans (b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)),
      b.owner_signer, a, ha, hOwn.trans hProg, hSz.trans (size.trans (congrArg UInt64.toNat
        portfolioLayout_totalSize.symm)), ar.trans res.1, legs.trans ((accountEq b.tx hold ▸
        (portfolioLayout.readBytes_pre b.tx nd0 sz).2.2) ▸ portfolioLayout.slotList_after_header_write
        (portfolioLayout.frame_of_spanValid hv) (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) res.2), hUnt⟩,
      fun _ => ⟨old, hold, hProg, size, hMagic, fieldWithin hv (by decide) res.2⟩⟩
  split at run
  · rename_i bindMatcher
    have h3 : 3 ≤ metas.length := countLen ▸ UInt64.le_iff_toNat_le.mp bindMatcher
    let bx := mkCanonBundle (progId := p) bounds h3
    obtain ⟨_, _, cursor, run⟩ := (bind_ok_iff ..).mp run
    cases (bx.nextCursor_at (i := 1) (by omega)).symm.trans (cursor : AccountView.nextCursor (bx.slotPtr 1) bx.sPre = _)
    obtain ⟨nonDup, run⟩ := Verify.bind_require_ok run
    have ndj := (lift_requireNonDup_canon bounds h3 2 (progId := p) ((requireNonDup_ok_iff _ PErr.aliasedAccounts _
      _).mpr ⟨beq_iff_eq.mp nonDup, rfl⟩)).2
    have ndf : bx.nonDup 0 = true := congrArg (!·) (b.tx.hNonDup 0 nd0)
    obtain ⟨disj, nw⟩ :=
      bx.data_disj_keyPtr ndf ndj (off := PortfolioHeader.matcherCtxOff) (Nat.le_trans (by decide) sz)
    obtain ⟨readPost, writes⟩ := PortfolioHeader.read_after_copy_matcherCtx _ _ _ _ hh disj nw run
    have hK2 : readPubkey bx.sPre (AccountView.keyPtr (bx.slotPtr (2 : Fin 3).val)) =
        (metas[2]?.map TxAccMeta.key).getD Pubkey.zero := (bx.lift_read_keyPtr ndj).trans (by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (show 2 < metas.length by omega)])
    exact ⟨readPost.trans (by rw [hK2, show bx.sPre = b.tx.sPre from rfl, ← readPre]), writes⟩
  · rename_i clearMatcher
    have h2 : metas.length ≤ 2 :=
      countLen ▸ Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp clearMatcher))
    obtain ⟨w, _, _, _, _, _, _, _, z⟩ := zeroInit_all_zero_fields _ 32
      (hh.subspan (off := PortfolioHeader.matcherCtxOff) (subSz := 32) (by decide)) (by decide) run
    have writes : StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t :=
      MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact ⟨_, List.mem_singleton.mpr rfl, by simpa only [inFieldSpan, u64_add_0] using hx⟩) w
    have zk : readPubkey t (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff) = Pubkey.zero := by
      simpa only [u64_add_0] using z 0 (by decide)
    rw [List.getElem?_eq_none (by omega), readPre]
    exact ⟨(by svm_struct_congr using [writes, zk, hh] : PortfolioHeader.read t (b.tx.dataPtr 0) =
      {PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) with matcherCtx := Pubkey.zero}), writes⟩
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((setPortfolioMatcher_effect bounds funded run).1) := (setPortfolioMatcher_effect bounds funded run).1
open TypedChainComposition (IsDexAcct IsMktAcct mktOf dexOf)
private def dustStage1 (hasIns hasRew : Bool) (d : Dex) (m : Market) : Dex × Market :=
  if m.realizedPool > 0 then
    if hasIns then
      ({ d with totalResidual := d.totalResidual - m.realizedPool
                totalInsurance := d.totalInsurance + m.realizedPool },
       { m with realizedPool := 0, insurance := m.insurance + m.realizedPool })
    else if hasRew then
      ({ d with totalResidual := d.totalResidual - m.realizedPool
                totalRewards := d.totalRewards + m.realizedPool },
       { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + m.realizedPool })
    else
      ({ d with totalResidual := d.totalResidual - m.realizedPool
                totalInsurance := d.totalInsurance + m.realizedPool },
       { m with realizedPool := 0, insurance := m.insurance + m.realizedPool })
  else (d, m)

private def dustStage2 (hasIns hasRew : Bool) (d1 : Dex) (m1 : Market) : Dex × Market :=
  if !hasIns && hasRew then
    if m1.insurance > 0 then
      ({ d1 with totalInsurance := d1.totalInsurance - m1.insurance
                 totalRewards := d1.totalRewards + m1.insurance },
       { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance })
    else (d1, { m1 with insFronted := 0 })
  else (d1, { m1 with insFronted := 0 })

private def dustStage3 (hasIns hasBuf hasRew : Bool) (d2 : Dex) (m2 : Market) : Dex × Market :=
  if !hasBuf && m2.buffer > 0 then
    if hasRew then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer
                 totalRewards := d2.totalRewards + m2.buffer },
       { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer })
    else if hasIns then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer
                 totalInsurance := d2.totalInsurance + m2.buffer },
       { m2 with buffer := 0, insurance := m2.insurance + m2.buffer })
    else (d2, m2)
  else (d2, m2)

/-- Pure 3-stage terminal dust sweep pair matching `resolveMarketHandler` and `sweepResolvedDust`. -/
def resolveDustSweepPair (d : Dex) (m : Market) : Dex × Market :=
  let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
  let p1 := dustStage1 hasIns hasRew d m
  let p2 := dustStage2 hasIns hasRew p1.1 p1.2
  dustStage3 hasIns hasBuf hasRew p2.1 p2.2

/-- Exact post-state pair `(Dex, Market)` produced by Op 16 (`ResolveMarket`). -/
def resolvePostPair (d : Dex) (m : Market) : Dex × Market :=
  let mMid : Market := { m with
    status := STATUS_RESOLVED
    resolvedNum := min m.realizedPool m.totalPosPnl
    resolvedDen := m.totalPosPnl
    insFronted := 0 }
  if m.totalPosPnl = 0 then resolveDustSweepPair d mMid else (d, mMid)

private theorem pubkey_or_ne_zero_iff (d : ByteArray) (off : Nat) :
    ((byteArrayReadU64 d off ||| byteArrayReadU64 d (off + 8) |||
      byteArrayReadU64 d (off + 16) ||| byteArrayReadU64 d (off + 24)) != 0) =
    decide (byteArrayReadPubkey d off ≠ Pubkey.zero) := by
  have hZero : ∀ a b : UInt64, (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
    intro a b
    constructor
    · intro h
      have hb : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
      have hBit (i : Nat) : a.toBitVec.getLsbD i = false ∧ b.toBitVec.getLsbD i = false := by
        have hgi := congrArg (fun x => x.getLsbD i) hb
        have hz : (0 : BitVec 64).getLsbD i = false := by simp
        rw [BitVec.getLsbD_or, hz] at hgi
        exact Bool.or_eq_false_iff.mp hgi
      constructor
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [(hBit i).1]
        simp
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [(hBit i).2]
        simp
    · rintro ⟨rfl, rfl⟩
      rfl
  unfold byteArrayReadPubkey Pubkey.zero
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, Pubkey.mk.injEq, hZero, and_assoc]

private theorem moveBucketSpec_ok_iff {amt dSrc mDst dDst a b c : UInt64} :
    Core.Impl.SimpleOpsDsl.moveBucketSpec amt dSrc mDst dDst = .ok (a, b, c) ↔
      amt.toNat ≤ dSrc.toNat ∧ mDst.toNat + amt.toNat < 2 ^ 64 ∧ dDst.toNat + amt.toNat < 2 ^ 64 ∧
      a = dSrc - amt ∧ b = mDst + amt ∧ c = dDst + amt := by
  unfold Core.Impl.SimpleOpsDsl.moveBucketSpec
  simp only [Query.Scalar.sub, Query.Scalar.add, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases h1 : amt ≤ dSrc
  · have h1Nat : amt.toNat ≤ dSrc.toNat := UInt64.le_iff_toNat_le.mp h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : mDst.toNat + amt.toNat < 2 ^ 64
    · simp only [h2, ↓reduceIte]
      by_cases h3 : dDst.toNat + amt.toNat < 2 ^ 64
      · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, h1Nat, true_and, eq_comm]
      · simp only [h3, ↓reduceIte, false_and, and_false, iff_false]
        intro h
        cases h
    · simp only [h2, ↓reduceIte, false_and, and_false, iff_false]
      intro h
      cases h
  · have h1Nat : ¬ amt.toNat ≤ dSrc.toNat := fun h => h1 (UInt64.le_iff_toNat_le.mpr h)
    simp only [h1, h1Nat, ↓reduceIte, false_and, iff_false]
    intro h
    cases h

private theorem moveBucket_ok_nat {amt a b c a' b' c' : UInt64}
    (hm : Core.Impl.SimpleOpsDsl.moveBucketSpec amt a b c = .ok (a', b', c')) :
    a'.toNat + c'.toNat = a.toNat + c.toNat ∧ amt ≤ a ∧ b.toNat + amt.toNat < 2 ^ 64 ∧
      c.toNat + amt.toNat < 2 ^ 64 ∧ a' = a - amt ∧ b' = b + amt ∧ c' = c + amt := by
  obtain ⟨hLe, hBAdd, hAdd, rfl, rfl, rfl⟩ := moveBucketSpec_ok_iff.mp hm
  refine ⟨?_, UInt64.le_iff_toNat_le.mpr hLe, hBAdd, hAdd, rfl, rfl, rfl⟩
  rw [u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hAdd]
  omega

private theorem moveBucket_bind_ok {α : Type} {amt a b c : UInt64} {f : UInt64 × UInt64 × UInt64 → Except UInt64 α}
    {v : α} (h : (Core.Impl.SimpleOpsDsl.moveBucketSpec amt a b c >>= f) = .ok v) :
    ∃ a' b' c', a'.toNat + c'.toNat = a.toNat + c.toNat ∧ amt ≤ a ∧ b.toNat + amt.toNat < 2 ^ 64 ∧
      c.toNat + amt.toNat < 2 ^ 64 ∧ a' = a - amt ∧ b' = b + amt ∧ c' = c + amt ∧
      f (a', b', c') = .ok v := by
  cases hm : Core.Impl.SimpleOpsDsl.moveBucketSpec amt a b c with
  | error _ =>
    rw [hm] at h
    cases h
  | ok p =>
    rcases p with ⟨a', b', c'⟩
    rw [hm] at h
    obtain ⟨hSum, hLe, hBAdd, hAdd, rfl, rfl, rfl⟩ := moveBucket_ok_nat hm
    exact ⟨_, _, _, hSum, hLe, hBAdd, hAdd, rfl, rfl, rfl, h⟩

private theorem resolveComputeSpec_matches {d : Dex} {m : Market} {w0 : UInt64}
    {out : Core.Impl.SimpleOpsDsl.ResolveOut}
    (hSpec : Core.Impl.SimpleOpsDsl.resolveComputeSpec
      ⟨w0, m.realizedPool, m.totalPosPnl, m.insurance, m.rewardAccrued, m.buffer,
       decide (m.insuranceAuth ≠ Pubkey.zero), decide (m.rewardRecipient ≠ Pubkey.zero),
       decide (m.bufferAuth ≠ Pubkey.zero),
       d.totalResidual, d.totalInsurance, d.totalRewards, d.totalBuffer⟩ = .ok out) :
    let pair := resolvePostPair d m
    out.w0' = Core.Impl.SimpleOpsDsl.patchMarketStatus w0 STATUS_RESOLVED ∧
    out.resNum = min m.realizedPool m.totalPosPnl ∧
    { d with totalResidual := out.dRes, totalInsurance := out.dIns,
             totalRewards := out.dRew, totalBuffer := out.dBuf } = pair.1 ∧
    { m with status := STATUS_RESOLVED, resolvedNum := out.resNum, resolvedDen := m.totalPosPnl,
             insFronted := 0, realizedPool := out.rPool, insurance := out.ins,
             rewardAccrued := out.rew, buffer := out.buf } = pair.2 ∧
    pair.1.totalCapital.toNat + pair.1.totalInsurance.toNat + pair.1.totalResidual.toNat +
      pair.1.totalRewards.toNat + pair.1.totalBuffer.toNat =
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
      d.totalRewards.toNat + d.totalBuffer.toNat ∧
    DexTrace (fun k => k = .sweep) d pair.1 ∧
    (m.insuranceAuth ≠ Pubkey.zero → m.insurance.toNat ≤ pair.2.insurance.toNat) := by
  have minEq : (if m.realizedPool < m.totalPosPnl then m.realizedPool else m.totalPosPnl) =
      min m.realizedPool m.totalPosPnl :=
    UInt64.toNat_inj.mp ((Core.Kernels.Specs.minU_toNat _ _).trans (UInt64ArithAuto.toNat_min _ _).symm)
  unfold Core.Impl.SimpleOpsDsl.resolveComputeSpec at hSpec
  dsimp only at hSpec
  by_cases hPnl : m.totalPosPnl = 0
  · have hBne : (m.totalPosPnl != 0) = false := by
      rw [hPnl]
      rfl
    simp only [hBne, Bool.false_eq_true, ↓reduceIte] at hSpec
    cases hS1 : Core.Impl.SimpleOpsDsl.sweepStage1Spec
        ⟨w0, m.realizedPool, m.totalPosPnl, m.insurance, m.rewardAccrued, m.buffer,
         decide (m.insuranceAuth ≠ Pubkey.zero), decide (m.rewardRecipient ≠ Pubkey.zero),
         decide (m.bufferAuth ≠ Pubkey.zero),
         d.totalResidual, d.totalInsurance, d.totalRewards, d.totalBuffer⟩ with
    | error _ =>
      simp only [hS1, Bind.bind, Except.bind] at hSpec
      cases hSpec
    | ok v1 =>
      rcases v1 with ⟨rPool1, ins1, rew1, dRes1, dIns1, dRew1⟩
      simp only [hS1, Bind.bind, Except.bind] at hSpec
      cases hS2 : Core.Impl.SimpleOpsDsl.sweepStage2Spec
          (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero))
          ins1 rew1 dIns1 dRew1 with
      | error _ =>
        simp only [hS2] at hSpec
        cases hSpec
      | ok v2 =>
        rcases v2 with ⟨ins2, rew2, dIns2, dRew2⟩
        simp only [hS2] at hSpec
        cases hS3 : Core.Impl.SimpleOpsDsl.sweepStage3Spec
            (decide (m.bufferAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero))
            (decide (m.insuranceAuth ≠ Pubkey.zero)) ins2 rew2 m.buffer dIns2 dRew2 d.totalBuffer with
        | error _ =>
          simp only [hS3] at hSpec
          cases hSpec
        | ok v3 =>
          rcases v3 with ⟨ins3, rew3, buf3, dIns3, dRew3, dBuf3⟩
          simp only [hS3, Pure.pure, Except.pure, Except.ok.injEq] at hSpec
          subst hSpec
          let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
          let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
          let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
          let mMid : Market := { m with
            status := STATUS_RESOLVED
            resolvedNum := min m.realizedPool m.totalPosPnl
            resolvedDen := m.totalPosPnl
            insFronted := 0 }
          let d1 : Dex := { d with totalResidual := dRes1, totalInsurance := dIns1, totalRewards := dRew1 }
          let m1 : Market := { mMid with realizedPool := rPool1, insurance := ins1, rewardAccrued := rew1 }
          let d2 : Dex := { d1 with totalInsurance := dIns2, totalRewards := dRew2 }
          let m2 : Market := { m1 with insFronted := 0, insurance := ins2, rewardAccrued := rew2 }
          let d3 : Dex := { d2 with totalInsurance := dIns3, totalRewards := dRew3, totalBuffer := dBuf3 }
          let m3 : Market := { m2 with insurance := ins3, rewardAccrued := rew3, buffer := buf3 }
          unfold Core.Impl.SimpleOpsDsl.sweepStage1Spec at hS1
          unfold Core.Impl.SimpleOpsDsl.sweepStage2Spec at hS2
          unfold Core.Impl.SimpleOpsDsl.sweepStage3Spec at hS3
          dsimp only at hS1 hS2 hS3
          have h1 : dRes1.toNat + dIns1.toNat + dRew1.toNat =
              d.totalResidual.toNat + d.totalInsurance.toNat + d.totalRewards.toNat ∧
              dustStage1 hasIns hasRew d mMid = (d1, m1) ∧
              DexTrace (fun k => k = .sweep) d d1 ∧
              (m.insuranceAuth ≠ Pubkey.zero → m.insurance.toNat ≤ ins1.toNat) := by
            unfold dustStage1
            by_cases hRp : m.realizedPool > 0
            · have hRpPos : 0 < m.realizedPool.toNat := UInt64.lt_iff_toNat_lt.mp hRp
              have hRpMid : mMid.realizedPool > 0 := hRp
              simp only [hRp, hRpMid, ↓reduceIte] at hS1 ⊢
              cases hI : decide (m.insuranceAuth ≠ Pubkey.zero)
              all_goals cases hR : decide (m.rewardRecipient ≠ Pubkey.zero)
              all_goals
                have hI' : hasIns = _ := hI
                have hR' : hasRew = _ := hR
                simp only [hI, hR, hI', hR', Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte] at hS1 ⊢
                obtain ⟨_, _, _, hSum, hLe, hMAdd, hDAdd, rfl, rfl, rfl, hOk⟩ := moveBucket_bind_ok hS1
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOk
                refine ⟨by omega, rfl, ?_, ?_⟩
              · exact .snoc (.refl _) ⟨.sweep, rfl, .sweepDustToIns m.realizedPool hRpPos hLe hDAdd⟩
              · intro hNe
                have hT := decide_eq_true hNe
                rw [hI] at hT
                cases hT
              · exact .snoc (.refl _) ⟨.sweep, rfl, .sweepDustToFee m.realizedPool hRpPos hLe hDAdd⟩
              · intro hNe
                have hT := decide_eq_true hNe
                rw [hI] at hT
                cases hT
              · exact .snoc (.refl _) ⟨.sweep, rfl, .sweepDustToIns m.realizedPool hRpPos hLe hDAdd⟩
              · intro _
                rw [u64_add_toNat_noWrap hMAdd]
                omega
              · exact .snoc (.refl _) ⟨.sweep, rfl, .sweepDustToIns m.realizedPool hRpPos hLe hDAdd⟩
              · intro _
                rw [u64_add_toNat_noWrap hMAdd]
                omega
            · have hRpMid : ¬ mMid.realizedPool > 0 := hRp
              simp only [hRp, hRpMid, ↓reduceIte] at hS1 ⊢
              simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS1
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS1
              exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
          have h2 : dIns2.toNat + dRew2.toNat = dIns1.toNat + dRew1.toNat ∧
              dustStage2 hasIns hasRew d1 m1 = (d2, m2) ∧
              DexTrace (fun k => k = .sweep) d1 d2 ∧
              (m.insuranceAuth ≠ Pubkey.zero → ins1.toNat ≤ ins2.toNat) := by
            unfold dustStage2
            cases hI : decide (m.insuranceAuth ≠ Pubkey.zero)
            all_goals cases hR : decide (m.rewardRecipient ≠ Pubkey.zero)
            all_goals
              have hI' : hasIns = _ := hI
              have hR' : hasRew = _ := hR
              simp only [hI, hR, hI', hR', Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hS2 ⊢
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS2
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hS2
              exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
            · by_cases hPos : ins1 > 0
              · have hInsPos : 0 < ins1.toNat := UInt64.lt_iff_toNat_lt.mp hPos
                have hPos1 : m1.insurance > 0 := hPos
                simp only [hPos, hPos1, decide_true, ↓reduceIte] at hS2 ⊢
                obtain ⟨_, _, _, hSum, hLe, _, hDAdd, rfl, rfl, rfl, hOk⟩ := moveBucket_bind_ok hS2
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hOk
                refine ⟨by omega, rfl,
                  .snoc (.refl _) ⟨.sweep, rfl, .sweepOrphanIns ins1 hInsPos hLe hDAdd⟩,
                  fun hNe => by
                    have hT := decide_eq_true hNe
                    rw [hI] at hT
                    cases hT⟩
              · have hPos1 : ¬ m1.insurance > 0 := hPos
                simp only [hPos, hPos1, decide_false, Bool.false_eq_true, ↓reduceIte] at hS2 ⊢
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS2
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hS2
                exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
            all_goals
              simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS2
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hS2
              exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
          have h3 : dIns3.toNat + dRew3.toNat + dBuf3.toNat =
              dIns2.toNat + dRew2.toNat + d.totalBuffer.toNat ∧
              dustStage3 hasIns hasBuf hasRew d2 m2 = (d3, m3) ∧
              DexTrace (fun k => k = .sweep) d2 d3 ∧
              (m.insuranceAuth ≠ Pubkey.zero → ins2.toNat ≤ ins3.toNat) := by
            unfold dustStage3
            cases hB : decide (m.bufferAuth ≠ Pubkey.zero)
            · by_cases hPos : m.buffer > 0
              · have hBufPos : 0 < m.buffer.toNat := UInt64.lt_iff_toNat_lt.mp hPos
                have hPos2 : m2.buffer > 0 := hPos
                have hB' : hasBuf = false := hB
                simp only [hB, hB', hPos, hPos2, Bool.not_false, decide_true, Bool.true_and, ↓reduceIte] at hS3 ⊢
                cases hR : decide (m.rewardRecipient ≠ Pubkey.zero)
                all_goals cases hI : decide (m.insuranceAuth ≠ Pubkey.zero)
                all_goals
                  have hR' : hasRew = _ := hR
                  have hI' : hasIns = _ := hI
                  simp only [hR, hI, hR', hI', Bool.false_eq_true, ↓reduceIte] at hS3 ⊢
                · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS3
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS3
                  exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
                · obtain ⟨_, _, _, hSum, hLe, hMAdd, hDAdd, rfl, rfl, rfl, hOk⟩ := moveBucket_bind_ok hS3
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOk
                  refine ⟨by omega, rfl,
                    .snoc (.refl _) ⟨.sweep, rfl, .sweepOrphanBufToIns m.buffer hBufPos hLe hDAdd⟩,
                    fun _ => by
                      rw [u64_add_toNat_noWrap hMAdd]
                      omega⟩
                · obtain ⟨_, _, _, hSum, hLe, _, hDAdd, rfl, rfl, rfl, hOk⟩ := moveBucket_bind_ok hS3
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOk
                  exact ⟨by omega, rfl,
                    .snoc (.refl _) ⟨.sweep, rfl, .sweepOrphanBufToFee m.buffer hBufPos hLe hDAdd⟩,
                    fun _ => Nat.le_refl _⟩
                · obtain ⟨_, _, _, hSum, hLe, _, hDAdd, rfl, rfl, rfl, hOk⟩ := moveBucket_bind_ok hS3
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOk
                  exact ⟨by omega, rfl,
                    .snoc (.refl _) ⟨.sweep, rfl, .sweepOrphanBufToFee m.buffer hBufPos hLe hDAdd⟩,
                    fun _ => Nat.le_refl _⟩
              · have hPos2 : ¬ m2.buffer > 0 := hPos
                have hB' : hasBuf = false := hB
                simp only [hB, hB', hPos, hPos2, Bool.not_false, decide_false, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte] at hS3 ⊢
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS3
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS3
                exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
            · have hB' : hasBuf = true := hB
              simp only [hB, hB', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hS3 ⊢
              simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hS3
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hS3
              exact ⟨rfl, rfl, .refl _, fun _ => Nat.le_refl _⟩
          have hPair : resolvePostPair d m = (d3, m3) := by
            rw [resolvePostPair, ite_eq_left hPnl, resolveDustSweepPair]
            dsimp only
            change dustStage3 hasIns hasBuf hasRew
              (dustStage2 hasIns hasRew (dustStage1 hasIns hasRew d mMid).1 (dustStage1 hasIns hasRew d mMid).2).1
              (dustStage2 hasIns hasRew (dustStage1 hasIns hasRew d mMid).1 (dustStage1 hasIns hasRew d mMid).2).2 =
              (d3, m3)
            rw [h1.2.1, h2.2.1, h3.2.1]
          dsimp only
          rw [hPair, minEq]
          refine ⟨rfl, rfl, rfl, rfl, ?_, (h1.2.2.1.trans h2.2.2.1).trans h3.2.2.1,
            fun hNe => Nat.le_trans (h1.2.2.2 hNe) (Nat.le_trans (h2.2.2.2 hNe) (h3.2.2.2 hNe))⟩
          have hCap : d3.totalCapital = d.totalCapital := rfl
          have hRes : d3.totalResidual = dRes1 := rfl
          have hIns : d3.totalInsurance = dIns3 := rfl
          have hRew : d3.totalRewards = dRew3 := rfl
          have hBuf : d3.totalBuffer = dBuf3 := rfl
          rw [hCap, hRes, hIns, hRew, hBuf]
          omega
  · have hBne : (m.totalPosPnl != 0) = true := bne_iff_ne.mpr hPnl
    simp only [hBne, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hSpec
    subst hSpec
    simp only [resolvePostPair, hPnl, ↓reduceIte, minEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, .refl _, fun _ => Nat.le_refl _⟩

theorem resolveMarket_read_bounded (x : Query.Inputs Core.Impl.SimpleOpsDsl.Slot2) :
    Core.Impl.SimpleOpsDsl.resolveMarketHandler.read.bounded x := by
  open Core.Impl.SimpleOpsDsl in
  have wf0 : (dexWrSpec (ι := Slot2)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed dexWrSpec Dex.size Dex.magicOff
    decide
  have wf1 : (marketWrSpec (ι := Slot2)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed marketWrSpec Market.size Market.magicOff
    decide
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a0 dexWrSpec wf0 x)
  intro _ _
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a1 marketWrSpec wf1 x)
  intro _ _
  refine ⟨⟨⟨trivial, trivial⟩, fun _ _ => trivial⟩, fun _ _ => ?_⟩
  refine ⟨trivial, fun dSz hDSz => ⟨trivial, fun _ hDChk => ⟨trivial, fun mSz hMSz => ⟨trivial, fun _ hMChk => ?_⟩⟩⟩⟩
  simp only [Query.size, Except.ok.injEq] at hDSz hMSz
  simp only [Query.check, Query.succeeds_test, beq_iff_eq] at hDChk hMChk
  have hDEq : UInt64.ofNat (x.acct .a0).data.size = Dex.size := hDSz.trans hDChk.1
  have hMEq : UInt64.ofNat (x.acct .a1).data.size = Market.size := hMSz.trans hMChk.1
  have f0 (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ Dex.size.toNat) : Query.Fits x .a0 o w := by
    unfold Query.Fits AccountRegion.fits
    rw [hDEq]
    exact hf
  have f1 (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ Market.size.toNat) : Query.Fits x .a1 o w := by
    unfold Query.Fits AccountRegion.fits
    rw [hMEq]
    exact hf
  refine ⟨⟨f1 Market.dexOff 32 (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨f1 Market.statusOff 1 (by decide), fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨f1 Market.oiLongOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.oiShortOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.rawBasisLongOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.rawBasisShortOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.activeLegsOff 8 (by decide), fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩⟩⟩
  refine ⟨f1 Market.magicOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.realizedPoolOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.totalPosPnlOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.insuranceOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.rewardAccruedOff 8 (by decide), fun _ _ =>
    ⟨f1 Market.bufferOff 8 (by decide), fun _ _ => ?_⟩⟩⟩⟩⟩⟩
  have fPk (o : UInt64) (hf : o.toNat + 32 ≤ Market.size.toNat) :
      (fieldPubkeyNonZero (l := 1) .a1 o).bounded x :=
    ⟨f1 o 8 (by omega), fun _ _ =>
     ⟨f1 (o + 8) 8 (by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hM : Market.size.toNat = 464 := rfl
        rw [u64_add_toNat_noWrap (by omega)]
        omega), fun _ _ =>
     ⟨f1 (o + 16) 8 (by
        have h16 : (16 : UInt64).toNat = 16 := rfl
        have hM : Market.size.toNat = 464 := rfl
        rw [u64_add_toNat_noWrap (by omega)]
        omega), fun _ _ =>
     ⟨f1 (o + 24) 8 (by
        have h24 : (24 : UInt64).toNat = 24 := rfl
        have hM : Market.size.toNat = 464 := rfl
        rw [u64_add_toNat_noWrap (by omega)]
        omega), fun _ _ => trivial⟩⟩⟩⟩
  refine ⟨fPk Market.insuranceAuthOff (by decide), fun _ _ =>
    ⟨fPk Market.rewardRecipientOff (by decide), fun _ _ =>
    ⟨fPk Market.bufferAuthOff (by decide), fun _ _ => ?_⟩⟩⟩
  exact ⟨f0 Dex.totalResidualOff 8 (by decide), fun _ _ =>
    ⟨f0 Dex.totalInsuranceOff 8 (by decide), fun _ _ =>
    ⟨f0 Dex.totalRewardsOff 8 (by decide), fun _ _ =>
    ⟨f0 Dex.totalBufferOff 8 (by decide), fun _ _ => trivial⟩⟩⟩⟩

theorem resolveMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        let before := Market.readBytes m.data
        before.dex = b.dexKey ∧ before.status = STATUS_WINDDOWN ∧
        before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧
        before.rawBasisShort = 0 ∧ before.activeLegs = 0 ∧ (before.totalPosPnl ≠ 0 →
          ∃ d' m', (commitTx c metas signers t).accts b.dexKey = some d' ∧
            (commitTx c metas signers t).accts b.mktKey = some m' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
            Market.readBytes m'.data = { before with
              status := STATUS_RESOLVED
              resolvedNum := min before.realizedPool before.totalPosPnl
              resolvedDen := before.totalPosPnl
              insFronted := 0 })) ∧
    (∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p) (d m : ChainAcct),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧ IsMktAcct p m ∧
      (mktOf m).dex = b.dexKey ∧ (mktOf m).status = STATUS_WINDDOWN ∧
      (mktOf m).oiLong = 0 ∧ (mktOf m).oiShort = 0 ∧ (mktOf m).rawBasisLong = 0 ∧
      (mktOf m).rawBasisShort = 0 ∧ (mktOf m).activeLegs = 0 ∧
      MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) ∧
      Dex.read t b.dexData = (resolvePostPair (dexOf d) (mktOf m)).1 ∧
      Market.read t b.mktData = (resolvePostPair (dexOf d) (mktOf m)).2 ∧
      (Dex.read t b.dexData).totalCapital.toNat + (Dex.read t b.dexData).totalInsurance.toNat +
        (Dex.read t b.dexData).totalResidual.toNat + (Dex.read t b.dexData).totalRewards.toNat +
        (Dex.read t b.dexData).totalBuffer.toNat =
        (dexOf d).totalCapital.toNat + (dexOf d).totalInsurance.toNat +
        (dexOf d).totalResidual.toNat + (dexOf d).totalRewards.toNat +
        (dexOf d).totalBuffer.toNat ∧
      DexTrace (fun k => k = .sweep) (dexOf d) (Dex.read t b.dexData) ∧
      ((mktOf m).insuranceAuth ≠ Pubkey.zero →
        (mktOf m).insurance.toNat ≤ (Market.read t b.mktData).insurance.toNat)) := by
  open Core.Impl.SimpleOpsDsl in
  unfold handleResolveMarket runStrict2 runDirect2 Query.Update2.run at run
  obtain ⟨⟨a0, a1, ixS, pid⟩, sP, hParse, run⟩ := (bind_ok_iff ..).mp run
  let txAll : TxSlotBundle c metas signers ix p metas.length := mkSlotBundle bounds (Nat.le_refl _)
  obtain ⟨rfl, h2', rfl, rfl, rfl, rfl, nd0, nd1⟩ := txAll.validInput.parseStrict2_ok hParse
  have h2 : 2 ≤ metas.length := by
    rw [← txAccSpecs_length c metas signers]
    exact h2'
  let tx2 : TxSlotBundle c metas signers ix p 2 := mkSlotBundle bounds h2
  let idx : Slot2 → Fin metas.length := fun
    | .a0 => ⟨0, by omega⟩
    | .a1 => ⟨1, by omega⟩
  have full : ∀ i : Slot2, txAll.nonDup (idx i) = true := fun i => by
    cases i
    · simp only [txAll, mkSlotBundle, idx, TxSlotBundle.specs] at nd0 ⊢
      simp only [nd0, Bool.not_false]
    · simp only [txAll, mkSlotBundle, idx, TxSlotBundle.specs] at nd1 ⊢
      simp only [nd1, Bool.not_false]
  obtain ⟨hIxReq, run⟩ := Verify.bind_require_ok run
  have hIx1 : 1 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIxReq)
    have hSm := bounds.2.2
    have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    exact hLen ▸ hGe
  have hDec := Query.decodeSlots txAll idx full (MemStackOr.refl _ _) hIx1
  have hCurEq : (⟨(fun i => match i with
        | .a0 => accPtr ACC_MEM_LO txAll.specs 0
        | .a1 => accPtr ACC_MEM_LO txAll.specs 1),
      ⟨afterAccsPtr ACC_MEM_LO txAll.specs + 8, UInt64.ofNat ix.size⟩,
      afterAccsPtr ACC_MEM_LO txAll.specs + 8 + UInt64.ofNat ix.size⟩ : Query.Cursor Slot2) =
      Query.slotCursor txAll idx := by
    unfold Query.slotCursor TxSlotBundle.slotPtr
    congr 1
    funext i
    cases i
    all_goals rfl
  change (resolveMarketHandler.read.run (Query.slotCursor txAll idx) >>= fun a => _) txAll.sPre = .ok () t at run
  have hReadValid := resolveMarketHandler.read.valid hDec (resolveMarket_read_bounded _)
  obtain ⟨rv, sR, hReadOk, run⟩ := (bind_ok_iff ..).mp run
  rw [hReadValid] at hReadOk
  cases hEv : resolveMarketHandler.read.eval (Query.inputs c metas signers ix p idx) with
  | error _ =>
    rw [hEv] at hReadOk
    cases hReadOk
  | ok r =>
    rw [hEv] at hReadOk
    cases hReadOk
    simp only [resolveMarketHandler, requireSpec, requireDistinct, fieldPubkeyNonZero,
      Query.query_bind, Query.exists_unit, VerifiedHandler.AccountSpec.check_eval_ok_iff,
      Query.size, Query.check, Query.same, Query.byte, Query.word, Query.Key.get,
      Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      and_true, Pure.pure, Query.pure] at hEv
    obtain ⟨hDexSat, hMktSat, hNe01, hDSz, hMSz, hLink, hWd,
      ⟨⟨⟨⟨hOiL, hOiS⟩, hRawL⟩, hRawS⟩, hLegs⟩, hREq⟩ := hEv
    have hAllNd : ∀ i : Fin 2, tx2.nonDup i = true := fun i => by
      rcases i with ⟨_ | _ | j, hj⟩
      · simp only [tx2, mkSlotBundle, TxSlotBundle.specs] at nd0 ⊢
        simp only [nd0, Bool.not_false]
      · simp only [tx2, mkSlotBundle, TxSlotBundle.specs] at nd1 ⊢
        simp only [nd1, Bool.not_false]
      · omega
    have hDexWr : metaIsWritable metas (tx2.key ⟨0, by decide⟩) = true := by
      simpa [Query.inputs, idx, TxSlotBundle.key, TxSlotBundle.accMeta] using hDexSat.writable rfl
    have hMktWr : metaIsWritable metas (tx2.key ⟨1, by decide⟩) = true := by
      simpa [Query.inputs, idx, TxSlotBundle.key, TxSlotBundle.accMeta] using hMktSat.writable rfl
    let b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p := ⟨tx2, hAllNd, hDexWr, hMktWr⟩
    have hKey0 : b.dexKey = (metas[0]'(by omega)).key := rfl
    have hKey1 : b.mktKey = (metas[1]'(by omega)).key := rfl
    have hDSzNat : (c.acctOrEmpty b.dexKey).data.size = Dex.size.toNat := by
      have hEq : UInt64.ofNat (c.acctOrEmpty b.dexKey).data.size = Dex.size := by
        rw [hKey0]
        simpa [Query.inputs, idx] using hDSz
      have hLt : (c.acctOrEmpty b.dexKey).data.size < 2 ^ 64 := by
        have hB := bounds.2.1 (metas[0]'(by omega)) (List.getElem_mem _)
        rw [hKey0]
        omega
      have hTo := congrArg UInt64.toNat hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hTo
    have hMSzNat : (c.acctOrEmpty b.mktKey).data.size = Market.size.toNat := by
      have hEq : UInt64.ofNat (c.acctOrEmpty b.mktKey).data.size = Market.size := by
        rw [hKey1]
        simpa [Query.inputs, idx] using hMSz
      have hLt : (c.acctOrEmpty b.mktKey).data.size < 2 ^ 64 := by
        have hB := bounds.2.1 (metas[1]'(by omega)) (List.getElem_mem _)
        rw [hKey1]
        omega
      have hTo := congrArg UInt64.toNat hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hTo
    have hd : c.accts b.dexKey = some (c.acctOrEmpty b.dexKey) :=
      AbstractVaultSpecs.present_of_data_size_pos (by
        rw [hDSzNat]
        decide)
    have hm : c.accts b.mktKey = some (c.acctOrEmpty b.mktKey) :=
      AbstractVaultSpecs.present_of_data_size_pos (by
        rw [hMSzNat]
        decide)
    let d := c.acctOrEmpty b.dexKey
    let m := c.acctOrEmpty b.mktKey
    have hIsD : IsDexAcct p d :=
      ⟨by
        dsimp only [d]
        rw [hKey0]
        simpa [Query.inputs, idx, dexWrSpec] using hDexSat.owner,
       hDSzNat,
       by
        dsimp only [d, dexOf, Dex.readBytes]
        rw [hKey0]
        simpa [Query.inputs, idx] using hDexSat.tag Dex.magicOff MAGIC_DEX rfl⟩
    have hIsM : IsMktAcct p m :=
      ⟨by
        dsimp only [m]
        rw [hKey1]
        simpa [Query.inputs, idx, marketWrSpec] using hMktSat.owner,
       hMSzNat,
       by
        dsimp only [m, mktOf, Market.readBytes]
        rw [hKey1]
        simpa [Query.inputs, idx] using hMktSat.tag Market.magicOff MAGIC_MARKET rfl⟩
    have vd : SpanValid b.dexData Dex.size :=
      (ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) (b.allNonDup 0)).spanValid (w := Dex.size)
        (by
          show Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
          omega)
    have vm : SpanValid b.mktData Market.size :=
      (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (b.allNonDup 1)).spanValid (w := Market.size)
        (by
          show Market.size.toNat ≤ (c.acctOrEmpty b.mktKey).data.size
          omega)
    have dp : Dex.readBytes d.data = Dex.read b.tx.sPre b.dexData :=
      Dex.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hd hDSzNat)
    have mp : Market.readBytes m.data = Market.read b.tx.sPre b.mktData :=
      Market.readBytes_eq_read_pre b.tx (b.allNonDup 1) (acctFit b.tx hm hMSzNat)
    have hW0Eq : byteArrayReadU64 m.data Market.magicOff.toNat = b.tx.sPre.readU64 b.mktData := by
      have hF := (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (b.allNonDup 1)).readU64 0
        (by
          show (0 : UInt64).toNat + 8 ≤ (c.acctOrEmpty b.mktKey).data.size
          rw [hMSzNat]
          decide)
      rw [u64_add_0] at hF
      exact hF.symm
    have hRFields : rv =
        ⟨b.tx.sPre.readU64 b.mktData, (mktOf m).realizedPool, (mktOf m).totalPosPnl,
         (mktOf m).insurance, (mktOf m).rewardAccrued, (mktOf m).buffer,
         decide ((mktOf m).insuranceAuth ≠ Pubkey.zero),
         decide ((mktOf m).rewardRecipient ≠ Pubkey.zero),
         decide ((mktOf m).bufferAuth ≠ Pubkey.zero),
         (dexOf d).totalResidual, (dexOf d).totalInsurance,
         (dexOf d).totalRewards, (dexOf d).totalBuffer⟩ := by
      rw [← hREq, ← hW0Eq]
      congr 1
      all_goals
        try exact pubkey_or_ne_zero_iff _ _
        try rfl
    dsimp only [resolveMarketHandler, Pure.pure, SolanaM.pure, Query.Update2.run] at run
    simp only [Bind.bind, SolanaM.bind] at run
    obtain ⟨out, sC, hComp, run⟩ := (bind_ok_iff ..).mp run
    have hCompSpec : resolveComputeSpec rv = .ok out ∧ sC = b.tx.sPre := by
      have hCv := (resolveMarketHandler.compute rv 0).valid b.tx.sPre
      change resolveComputeRun rv b.tx.sPre = Query.result b.tx.sPre (resolveComputeSpec rv) at hCv
      change resolveComputeRun rv b.tx.sPre = .ok out sC at hComp
      rw [hCv] at hComp
      cases hEq : resolveComputeSpec rv with
      | error _ =>
        rw [hEq] at hComp
        cases hComp
      | ok v =>
        rw [hEq] at hComp
        cases hComp
        exact ⟨rfl, rfl⟩
    obtain ⟨hSpecOk, rfl⟩ := hCompSpec
    rw [hRFields] at hSpecOk
    obtain ⟨hOutW0, hOutResN, hOutDex, hOutMkt, hOutSum, hOutTrace, hOutIns⟩ := resolveComputeSpec_matches hSpecOk
    have hRunTail : (storeU64 b.dexData Dex.totalResidualOff out.dRes >>= fun _ =>
        storeU64 b.dexData Dex.totalInsuranceOff out.dIns >>= fun _ =>
        storeU64 b.dexData Dex.totalRewardsOff out.dRew >>= fun _ =>
        storeU64 b.dexData Dex.totalBufferOff out.dBuf >>= fun _ =>
        storeU64 b.mktData Market.resolvedNumOff out.resNum >>= fun _ =>
        storeU64 b.mktData Market.resolvedDenOff rv.totPnl >>= fun _ =>
        storeU64 b.mktData Market.magicOff out.w0' >>= fun _ =>
        storeU64 b.mktData Market.insFrontedOff 0 >>= fun _ =>
        storeU64 b.mktData Market.realizedPoolOff out.rPool >>= fun _ =>
        storeU64 b.mktData Market.insuranceOff out.ins >>= fun _ =>
        storeU64 b.mktData Market.rewardAccruedOff out.rew >>= fun _ =>
        storeU64 b.mktData Market.bufferOff out.buf >>= fun _ =>
        log64 0 0 0 0 0) b.tx.sPre = .ok () t := by
      change (storeU64 b.dexData Dex.totalResidualOff out.dRes >>= fun _ =>
        storeU64 b.dexData Dex.totalInsuranceOff out.dIns >>= fun _ =>
        storeU64 b.dexData Dex.totalRewardsOff out.dRew >>= fun _ =>
        storeU64 b.dexData Dex.totalBufferOff out.dBuf >>= fun _ =>
        storeU64 b.mktData Market.resolvedNumOff out.resNum >>= fun _ =>
        storeU64 b.mktData Market.resolvedDenOff rv.totPnl >>= fun _ =>
        storeU64 b.mktData Market.magicOff out.w0' >>= fun _ =>
        storeU64 b.mktData Market.insFrontedOff 0 >>= fun _ =>
        storeU64 b.mktData Market.realizedPoolOff out.rPool >>= fun _ =>
        storeU64 b.mktData Market.insuranceOff out.ins >>= fun _ =>
        storeU64 b.mktData Market.rewardAccruedOff out.rew >>= fun _ =>
        storeU64 b.mktData Market.bufferOff out.buf >>= fun _ =>
        log64 0 0 0 0 0) b.tx.sPre = .ok () t at run
      exact run
    obtain ⟨⟨⟩, sd1, hd1, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd2, hd2, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd3, hd3, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sd4, hd4, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm1, hm1, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm2, hm2, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm3, hm3, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm4, hm4, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm5, hm5, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm6, hm6, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm7, hm7, hRunTail⟩ := (bind_ok_iff ..).mp hRunTail
    obtain ⟨⟨⟩, sm8, hm8, hLog⟩ := (bind_ok_iff ..).mp hRunTail
    have hLogEq : t.mem = sm8.mem := by
      unfold log64 sysLog64 at hLog
      cases hLog
      rfl
    have hLogFr : MemStackOr sm8 t (fun _ => False) := fun x _ => hLogEq ▸ rfl
    have hFrDex : MemStackOr b.tx.sPre sd4 (inSpan b.dexData Dex.size) :=
      (((fieldWithin vd (by decide) (StructMemWrites.storeU64 (vd.field_noWrap (by decide)).2.1 hd1)).trans_same
        (fieldWithin vd (by decide) (StructMemWrites.storeU64 (vd.field_noWrap (by decide)).2.1 hd2))).trans_same
        (fieldWithin vd (by decide) (StructMemWrites.storeU64 (vd.field_noWrap (by decide)).2.1 hd3))).trans_same
        (fieldWithin vd (by decide) (StructMemWrites.storeU64 (vd.field_noWrap (by decide)).2.1 hd4))
    have hFrMkt : MemStackOr sd4 sm8 (inSpan b.mktData Market.size) :=
      (((((((fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm1)).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm2))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm3))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm4))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm5))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm6))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm7))).trans_same
        (fieldWithin vm (by decide) (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm8))
    have hDirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) :=
      ((hFrDex.weaken fun _ hx => slotDirty b.tx (b.allNonDup 0) (by simp) (acctFit b.tx hd hDSzNat) hx).trans_same
        (hFrMkt.weaken fun _ hx => slotDirty b.tx (b.allNonDup 1) (by simp) (acctFit b.tx hm hMSzNat) hx)).trans_same
        (hLogFr.weaken fun _ hf => False.elim hf)
    have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) (b.allNonDup 0) (b.allNonDup 1)
      (acctFit b.tx hd hDSzNat) (acctFit b.tx hm hMSzNat)
    have hDexSd4 : Dex.read sd4 b.dexData = (resolvePostPair (dexOf d) (mktOf m)).1 := by
      rw [← hOutDex, show dexOf d = Dex.read b.tx.sPre b.dexData from dp]
      have hd1' : Dex.set_totalResidual b.dexData out.dRes b.tx.sPre = .ok () sd1 := hd1
      have hd2' : Dex.set_totalInsurance b.dexData out.dIns sd1 = .ok () sd2 := hd2
      have hd3' : Dex.set_totalRewards b.dexData out.dRew sd2 = .ok () sd3 := hd3
      have hd4' : Dex.set_totalBuffer b.dexData out.dBuf sd3 = .ok () sd4 := hd4
      rw [Dex.set_totalBuffer_read _ _ vd hd4', Dex.set_totalRewards_read _ _ vd hd3',
        Dex.set_totalInsurance_read _ _ vd hd2', Dex.set_totalResidual_read _ _ vd hd1']
    have hDexT : Dex.read t b.dexData = (resolvePostPair (dexOf d) (mktOf m)).1 :=
      (Dex.read_eq_of_memStackOr vd (hFrMkt.trans_same (hLogFr.weaken fun _ hf => False.elim hf))
        (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)).trans hDexSd4
    have hMktSd4 : Market.read sd4 b.mktData = mktOf m :=
      (Market.read_eq_of_memStackOr vm hFrDex (fun _ hx hy => not_inSpan_of_spansDisjoint disj hx hy)).trans mp.symm
    have hMktSm2EqW0 : sm2.readU64 b.mktData = b.tx.sPre.readU64 b.mktData := by
      have hSm1 := StructMemWrites.readU64_of_disj (off := 0)
        (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm1) vm (by decide) (by decide) (by decide)
      have hSm2 := StructMemWrites.readU64_of_disj (off := 0)
        (StructMemWrites.storeU64 (vm.field_noWrap (by decide)).2.1 hm2) vm (by decide) (by decide) (by decide)
      rw [u64_add_0] at hSm1 hSm2
      have hSd4 : sd4.readU64 b.mktData = b.tx.sPre.readU64 b.mktData := by
        have hEq := hFrDex.readU64_outside vm (off := 0) (by decide)
          (fun _ hx hy => not_inSpan_of_spansDisjoint disj (by
            rw [u64_add_0] at hx
            exact ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩) hy)
        simpa [u64_add_0] using hEq
      exact hSm2.trans (hSm1.trans hSd4)
    have hSm3Status : storeU8 b.mktData Market.statusOff STATUS_RESOLVED sm2 = .ok () sm3 := by
      have hEqSm3 : sm3 = sm2.writeU64 (b.mktData + Market.magicOff) out.w0' := (storeU64_ok_iff ..).mp hm3
      have nw0 := (vm.field_noWrap (off := 0) (w := 8) (by decide)).2.1
      rw [u64_add_0] at nw0
      have hMem := u64_write_patch_status_mem (s := sm2) nw0 STATUS_RESOLVED
      rw [hMktSm2EqW0, ← hOutW0] at hMem
      have hW : sm2.writeU8 (b.mktData + Market.statusOff) STATUS_RESOLVED =
          sm2.writeU64 (b.mktData + Market.magicOff) out.w0' := by
        change sm2.writeU8 (b.mktData + 4) STATUS_RESOLVED = sm2.writeU64 (b.mktData + 0) out.w0'
        rw [u64_add_0]
        exact writeU8_eq_writeU64_of_mem hMem
      rw [hEqSm3, ← hW]
      rfl
    have hRtotPnl : rv.totPnl = (mktOf m).totalPosPnl := by
      rw [hRFields]
    have hMktSm8 : Market.read sm8 b.mktData = (resolvePostPair (dexOf d) (mktOf m)).2 := by
      rw [← hOutMkt, ← hMktSd4]
      rw [hRtotPnl] at hm2
      have hm1' : Market.set_resolvedNum b.mktData out.resNum sd4 = .ok () sm1 := hm1
      have hm2' : Market.set_resolvedDen b.mktData (mktOf m).totalPosPnl sm1 = .ok () sm2 := hm2
      have hm3' : Market.set_status b.mktData STATUS_RESOLVED sm2 = .ok () sm3 := hSm3Status
      have hm4' : Market.set_insFronted b.mktData 0 sm3 = .ok () sm4 := hm4
      have hm5' : Market.set_realizedPool b.mktData out.rPool sm4 = .ok () sm5 := hm5
      have hm6' : Market.set_insurance b.mktData out.ins sm5 = .ok () sm6 := hm6
      have hm7' : Market.set_rewardAccrued b.mktData out.rew sm6 = .ok () sm7 := hm7
      have hm8' : Market.set_buffer b.mktData out.buf sm7 = .ok () sm8 := hm8
      rw [Market.set_buffer_read _ _ vm hm8', Market.set_rewardAccrued_read _ _ vm hm7',
        Market.set_insurance_read _ _ vm hm6', Market.set_realizedPool_read _ _ vm hm5',
        Market.set_insFronted_read _ _ vm hm4', Market.set_status_read _ _ vm hm3',
        Market.set_resolvedDen_read _ _ vm hm2', Market.set_resolvedNum_read _ _ vm hm1', hMktSd4]
    have hMktT : Market.read t b.mktData = (resolvePostPair (dexOf d) (mktOf m)).2 :=
      (Market.read_eq_of_memStackOr vm hLogFr (fun _ _ hf => hf)).trans hMktSm8
    have hMktLink : (mktOf m).dex = b.dexKey := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey0, hKey1]
      dsimp only [Query.inputs, idx] at hLink
      exact of_decide_eq_true hLink
    have hMktWd : (mktOf m).status = STATUS_WINDDOWN := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hWd
    have hMktOiL : (mktOf m).oiLong = 0 := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hOiL
    have hMktOiS : (mktOf m).oiShort = 0 := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hOiS
    have hMktRawL : (mktOf m).rawBasisLong = 0 := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hRawL
    have hMktRawS : (mktOf m).rawBasisShort = 0 := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hRawS
    have hMktLegs : (mktOf m).activeLegs = 0 := by
      dsimp only [m, mktOf, Market.readBytes]
      rw [hKey1]
      simpa only [Query.inputs, idx] using hLegs
    refine ⟨⟨b, d, m, hd, hm, hMktLink, hMktWd, hMktOiL, hMktOiS, hMktRawL, hMktRawS, hMktLegs, fun hPnl => ?_⟩,
      b, d, m, hd, hm, hIsD, hIsM, hMktLink, hMktWd, hMktOiL, hMktOiS, hMktRawL, hMktRawS, hMktLegs,
      hDirty, hDexT, hMktT, ?_, ?_, ?_⟩
    · obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 0) hd
        (hDSzNat ▸ Nat.le_refl _) b.dex_writable (funded _ b.dex_writable _ hd)
      obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 1) hm
        (hMSzNat ▸ Nat.le_refl _) b.mkt_writable (funded _ b.mkt_writable _ hm)
      have hPnl' : (mktOf m).totalPosPnl ≠ 0 := hPnl
      have hPairNz : resolvePostPair (dexOf d) (mktOf m) = (dexOf d, { mktOf m with
          status := STATUS_RESOLVED, resolvedNum := min (mktOf m).realizedPool (mktOf m).totalPosPnl,
          resolvedDen := (mktOf m).totalPosPnl, insFronted := 0 }) := by
        rw [resolvePostPair, ite_eq_right hPnl']
      exact ⟨d', m', hd', hm', dRead.trans (hDexT.trans (congrArg Prod.fst hPairNz)),
        mRead.trans (hMktT.trans (congrArg Prod.snd hPairNz))⟩
    · rw [hDexT]
      exact hOutSum
    · rw [hDexT]
      exact hOutTrace
    · rw [hMktT]
      exact hOutIns
/-- Op 16 requires a wind-down market with no OI, raw basis or active legs. -/
theorem handleResolveMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((resolveMarket_effect bounds funded run).1) := (resolveMarket_effect bounds funded run).1
theorem sidePay_writes {m delta : UInt64} {side : Bool} {s t : SvmState}
    (room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe
theorem clock_foot {r : UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : Core.Kernels.getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 40 := by
  unfold Core.Kernels.getClockSlot at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega
theorem wspan_field {m off : UInt64} {n : Nat} {x : Ptr} (hv : SpanValid m Market.size)
    (hn : (UInt64.ofNat n).toNat = n) (hf : off.toNat + n ≤ Market.size.toNat) (h : WSpan (m + off) n x) :
    inFieldSpan m ⟨off, UInt64.ofNat n⟩ x :=
  (WSpan.iff_inSpan (len := UInt64.ofNat n) (hn.symm ▸ (hv.field_noWrap hf).2.1)).mp (hn.symm ▸ h)
/-- The market bytes `handleUpdateOracle` may write: mark, oracle slot, both `k` accumulators, premium EWMA. -/
abbrev oracleSpans : List FieldSpan := [⟨Market.markPriceOff, 8⟩, ⟨Market.lastOracleSlotOff, 8⟩,
  ⟨Market.kLongOff, 8⟩, ⟨Market.kShortOff, 8⟩, ⟨Market.premiumEwmaOff, 8⟩]
theorem oracle_writes {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (hv : SpanValid b.mktData Market.size) :
    StructMemWrites b.mktData oracleSpans b.tx.sPre t := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, _, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.UpdateOracleAccs.unpack_sound bounds)
  have hr : 4096 ≤ (serializeTx c metas signers ix p).stackSp.toNat := show 4096 ≤ STACK_MEM_HI.toNat by decide
  svm_symexec +split run using [clock_foot, sidePay_writes]
  all_goals first
    | exact ⟨Nat.le_trans (by omega) hstack.1, hstack.2⟩
    | refine (hframe.to_memStackOr (Nat.le_refl _)).weaken fun x => ?_
  all_goals
    repeat' refine fun h => Or.elim h ?_ ?_
    all_goals exact fun hx => ⟨_, by repeat (first | exact .head _ | apply List.Mem.tail),
      wspan_field hv (by decide) (by decide) hx⟩
/-- Eight-hour rate in the market's packed configuration, prorated over at most ten windows. -/
def fundingLimit (price cfg elapsed : UInt64) : Nat :=
  price.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min elapsed.toNat (SLOTS_PER_8H.toNat * 10)) /
    (POS_SCALE.toNat * SLOTS_PER_8H.toNat)

private theorem fundingScale (cfg dt : UInt64) :
    ((((cfg >>> 32) &&& 0xFFFF) * 100) * (if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10)).toNat ≤
      ((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min dt.toNat (SLOTS_PER_8H.toNat * 10) := by
  rw [UInt64.toNat_mul, UInt64.toNat_mul]
  apply Nat.le_trans (Nat.mod_le _ _)
  apply Nat.mul_le_mul (Nat.mod_le _ _)
  rw [show SLOTS_PER_8H.toNat * 10 = (SLOTS_PER_8H * 10).toNat from rfl]
  simp only [UInt64.lt_iff_toNat_lt]
  split
  all_goals omega

private theorem withinBudget {q diff fund delta : UInt64} {bound : Nat}
    (dist : diff ≤ q) (cap : fund ≤ (if delta < q - diff then delta else q - diff))
    (limit : delta.toNat ≤ bound) : diff.toNat + fund.toNat ≤ q.toNat ∧ fund.toNat ≤ bound := by
  have sub := UInt64.toNat_sub_of_le _ _ dist
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at cap dist
  split at cap
  all_goals omega

/-- A flat market may reset its price with zero funding. Otherwise the two charges
share one movement budget and the funding magnitude also obeys the elapsed-time cap. -/
def OracleBudget (before : Market) (slot : UInt64) (ix : ByteArray) : Prop :=
  let price := byteArrayReadU64 ix 1
  let oldPrice := before.markPrice
  let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
  let limit := if slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
    then before.maxMoveBps >>> 1 else before.maxMoveBps
  let sign := byteArrayRead ix 9
  let fund := byteArrayReadU64 ix 10
  ((before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) ∧
    sign = 0 ∧ fund = 0 ∨
   sign ≤ 1 ∧ distance.toNat + fund.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat ∧
   fund.toNat ≤ fundingLimit oldPrice before.fundingCfg (slot - before.lastOracleSlot))

theorem oracle_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          0 < price ∧ price ≤ MAX_PRICE ∧ price = byteArrayReadU64 ix 1 ∧
          OracleBudget before c.slot ix) ∧
    (∀ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∀ old, c.accts b.mktKey = some old →
      old.owner = p ∧ old.data.size = Market.size.toNat ∧ byteArrayReadU32 old.data 0 = MAGIC_MARKET ∧
      metaIsWritable metas b.mktKey = true ∧ SpanValid b.mktData Market.size ∧
      StructMemWrites b.mktData oracleSpans b.tx.sPre t) := by
  have frame := oracle_writes bounds run
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.UpdateOracleAccs.unpack_sound bounds)
  obtain ⟨len, run⟩ := Verify.bind_require_ok run
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨wrt, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (b.allNonDup 0))
  obtain ⟨⟨⟩, _, ⟨rfl, old, hOld, own, size, magic, hv⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic (b.allNonDup 0)
    (by decide))
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hOld size)
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  obtain ⟨pPos, pMax⟩ := ‹s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) > 0 ∧
    s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) ≤ MAX_PRICE›
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  refine ⟨⟨b, old, hOld, pre ▸ auth.trans (b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)),
    (b.tx.slot_info (b.allNonDup 1)).2.2.2.2.2.2.2.1.mp ‹_›, pre ▸ beq_iff_eq.mp hAct, pre ▸ same ▸
    (‹s.readU64 (AccountView.dataPtr (b.tx.slotPtr 0) + Market.lastOracleSlotOff) < b.tx.sPre.slot› :
      (Market.read s (b.tx.dataPtr 0)).lastOracleSlot < b.tx.sPre.slot), s, fr, pPos, pMax, ?_⟩,
    fun b' old' hOld' => Option.some.inj (hOld.symm.trans hOld') ▸ ⟨own, size, magic, wrt, hv, frame b hv⟩⟩
  have fit : 18 ≤ ix.size := by
    have hl : 18 ≤ UInt64.ofNat ix.size := of_decide_eq_true len
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hl) (Nat.mod_le ..)
  have agree := fr.accMemUnchanged b.tx.ixSpanValid (fun _ _ h => h)
  have hPrice := serializeTx_ix_readU64 bounds agree (off := 1) (by omega)
  have hSign := serializeTx_ix_readU8 bounds agree (off := 9) (by omega)
  have hFund := serializeTx_ix_readU64 bounds agree (off := 10) fit
  refine ⟨hPrice, ?_⟩
  unfold OracleBudget
  rw [← hPrice, ← hSign, ← hFund, pre, ← same, show b.tx.dataPtr 0 = AccountView.dataPtr (b.tx.slotPtr 0) from rfl]
  rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨he, run⟩ | ⟨_, run⟩
  · svm_peel_step run
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at he
    exact .inl ⟨he, hg⟩
  svm_peel_all run
  obtain ⟨q, u, hq, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, value, _, _, stack, mem, -⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _
    (by rw [MathSpecs.StackRoom, hSpS]
        decide) hq
  svm_peel_step run
  have dist := hg
  clear hg
  svm_peel_step run
  have hu : Market.read u (AccountView.dataPtr (b.tx.slotPtr 0)) =
      Market.read s (AccountView.dataPtr (b.tx.slotPtr 0)) :=
    Market.read_eq_of_memStackOr hv
      (show MemStackOr s u (fun _ => False) from fun x hx => mem x fun h => hx (.inl h)) (fun _ _ h => h.elim)
  right
  dsimp only [Market.read]
  unfold MathSpecs.floorMulDiv at value
  have cfg := congrArg Market.fundingCfg hu
  dsimp only [Market.read] at cfg
  rw [← cfg]
  rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  · svm_peel_step run
    exact ⟨hg.1 ▸ (by decide : (0 : UInt8) ≤ 1), hg.2 ▸
      ⟨Nat.le_trans (UInt64.le_iff_toNat_le.mp dist) (Nat.le_of_eq value), Nat.zero_le _⟩⟩
  · rcases (DoStep.do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
    · dsimp only at run
      svm_peel_step run
      obtain ⟨hs, cap⟩ := hg
      obtain ⟨move, rate⟩ := withinBudget dist cap (Nat.zero_le 0)
      exact ⟨hs, Nat.le_trans move (Nat.le_of_eq value), Nat.le_trans rate (Nat.zero_le _)⟩
    · obtain ⟨delta, v, hd, run⟩ := (bind_ok_iff ..).mp run
      dsimp only at run
      svm_peel_step run
      have room : 8 ≤ u.stackSp.toNat :=
        Nat.le_trans (by rw [hSpS]
                         decide) stack.1
      have bound := Nat.le_trans (Nat.le_of_eq (MathAuto.mulDiv64_lift room hd).2.1)
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ (fundingScale _ _)))
      obtain ⟨hs, cap⟩ := hg
      obtain ⟨move, rate⟩ := withinBudget dist cap bound
      exact ⟨hs, Nat.le_trans move (Nat.le_of_eq value), rate⟩

/-- Op 4 accepts updates only from the market's stored oracle signer. -/
theorem handleUpdateOracle_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((oracle_effect bounds run).1) := (oracle_effect bounds run).1
def closeProgram (b : TxSlotBundle c metas sg ix p n) (i j : Fin n) (size : UInt64) : SolanaM Unit := do
  let funds ← AccountView.lamports (b.slotPtr i.val)
  let destFunds ← AccountView.lamports (b.slotPtr j.val)
  let total ← checkedAdd64 destFunds funds
  LeanSVM.CPI.zeroWords (b.dataPtr i.val) 0 (size >>> 3)
  storeU64 (b.dataPtr i.val) 0 MAGIC_CLOSED.toUInt64
  AccountView.setLamports (b.slotPtr j.val) total
  AccountView.setLamports (b.slotPtr i.val) 0
  log64 0 0 0 0 0

/-- Closing deletes the source and credits its full balance, including a zero refund. -/
abbrev CloseCommit (c next : Chain) (src dst : Pubkey) : Prop :=
  next.accts src = none ∧ (next.acctOrEmpty dst).lamports.toNat =
    (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat

/-- A positive refund balance gives an actual destination account, including a newly funded one. -/
theorem CloseCommit.dest {c next src dst} (h : CloseCommit c next src dst)
    (positive : 0 < (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat) :
    ∃ a, next.accts dst = some a ∧
      a.lamports.toNat = (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat := by
  have total := h.2
  cases found : next.accts dst with
  | none =>
    rw [← total] at positive
    simp [Chain.acctOrEmpty, found] at positive
  | some a => exact ⟨a, rfl, by simpa [Chain.acctOrEmpty, found] using total⟩

theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j) (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 8 ≤ size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j size b.sPre = .ok () t) :
    CloseCommit c (commitTx c metas sg t) (b.key i) destKey ∧
    ∃ mid, MemStackOr b.sPre mid (b.inDirtyDataSlots [i.val]) ∧
      MemStackOr mid t (fun x => inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∧ mid.readU32 (b.dataPtr i.val) = MAGIC_CLOSED := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  unfold closeProgram at run
  obtain ⟨funds, sf, hLamI, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨destFunds, sdf, hLamJ, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨total, st, hAdd, run⟩ := (bind_ok_iff ..).mp run
  have ⟨hFunds, hsf⟩ : b.sPre.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = funds ∧ b.sPre = sf := by
    simpa [AccountView.lamports, rawLoadU64] using hLamI
  subst hsf
  have ⟨hDestFunds, hsdf⟩ : b.sPre.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) = destFunds ∧ b.sPre = sdf := by
    simpa [AccountView.lamports, rawLoadU64] using hLamJ
  subst hsdf
  obtain ⟨hNoOv, rfl, _, rfl⟩ := (checkedAdd64_ok_iff ..).mp hAdd
  obtain ⟨⟨⟩, s0, hzero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, hmagic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s2, hSetJ, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s3, hSetI, hLog⟩ := (bind_ok_iff ..).mp run
  have nw0 := (hv.field_noWrap (off := 0) (w := 8) fit).2.1
  have hs1 : s1 = s0.writeU64 (b.dataPtr i.val + 0) MAGIC_CLOSED.toUInt64 := (storeU64_ok_iff ..).mp hmagic
  have w1 : StructMemWrites (b.dataPtr i.val) [⟨0, 8⟩] s0 s1 := StructMemWrites.storeU64 nw0 hmagic
  have magic : s1.readU32 (b.dataPtr i.val) = MAGIC_CLOSED := by
    rw [hs1, u64_add_0]
    exact (u64_write_u32_bytes (u64_add_0 (b.dataPtr i.val) ▸ nw0) MAGIC_CLOSED).1
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := UInt64.toNat_zero ▸ Nat.zero_add _ ▸
    UInt64.toNat_shiftRight size 3 ▸ Nat.shiftRight_eq_div_pow size.toNat 3 ▸ Nat.div_mul_le_self _ 8
  have frame := ((zeroWords_memStackOr_span hv hDiv hzero).trans_same (fieldWithin hv fit w1)).weaken
    fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsize hx
  have hs2 : s2 = s1.writeU64 (b.slotPtr j.val + ABI.accLamportsOffset) (destFunds + funds) := by
    simpa [AccountView.setLamports, rawStoreU64, eq_comm] using hSetJ
  have hs3 : s3 = s2.writeU64 (b.slotPtr i.val + ABI.accLamportsOffset) 0 := by
    simpa [AccountView.setLamports, rawStoreU64, eq_comm] using hSetI
  have hLogEq : t.mem = s3.mem := by
    unfold log64 sysLog64 at hLog
    cases hLog
    rfl
  have hLamFr : MemStackOr s1 t (fun x => inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) := by
    have nwJ := ((hSpan nj).field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).2.1
    have nwI := ((hSpan ni).field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).2.1
    intro x hx
    rw [hLogEq, hs3, hs2, mem_writeU64_outside_span _ _ x 0 (by omega) (fun h => hx (Or.inr (Or.inr h))),
      mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx (Or.inr (Or.inl h)))]
  have readLam {n : Fin k} (nd : b.nonDup n = true) := (b.slot_info nd).2.2.2.2.2.1
  subst hkj
  have cleared : t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = 0 := by
    have hS3 : s3.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = 0 := by
      rw [hs3]
      exact SvmState.readU64_writeU64_same _ _ _
    exact (congrArg (fun m => memReadU64 m (b.slotPtr i.val + ABI.accLamportsOffset)) hLogEq).trans hS3
  refine ⟨⟨commitTx_slot_reaped c metas sg t wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i ni) cleared,
    ?_⟩, s1, frame, hLamFr, magic⟩
  rw [commitTx_acctOrEmpty_writable_lamports c metas sg t wj
    (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nj)]
  change (t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset)).toNat = _
  have hRdJ : t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) = destFunds + funds := by
    have hS3 : s3.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) = destFunds + funds := by
      rw [hs3, hs2, readU64_writeU64_disjoint_span _ _ _ 0 ((hSpan ni).field_noWrap (by decide)).2.1
        ((hSpan nj).field_noWrap (by decide)).2.1 (by svm_disj), SvmState.readU64_writeU64_same]
    exact (congrArg (fun m => memReadU64 m (b.slotPtr j.val + ABI.accLamportsOffset)) hLogEq).trans hS3
  rw [hRdJ, u64_add_toNat_noWrap hNoOv, ← hFunds, ← hDestFunds, readLam ni, readLam nj, Nat.add_comm]
  rfl

theorem closeAccount_read_bounded (x : Query.Inputs Core.Impl.SimpleOpsDsl.Slot3) :
    Core.Impl.SimpleOpsDsl.closeAccountHandler.read.bounded x := by
  open Core.Impl.SimpleOpsDsl in
  have wf0 : (ownedWritableSpec (ι := Slot3)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed ownedWritableSpec
    decide
  have wf1 : (sigSpec (ι := Slot3)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed sigSpec
    decide
  have wf2 : (wrSpec (ι := Slot3)).WellFormed := by
    unfold VerifiedHandler.AccountSpec.WellFormed wrSpec
    decide
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a0 ownedWritableSpec wf0 x)
  intro _ _
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a1 sigSpec wf1 x)
  intro _ _
  apply bind_bounded _ _ _ (VerifiedHandler.AccountSpec.check_bounded .a2 wrSpec wf2 x)
  intro _ _
  refine ⟨⟨⟨trivial, trivial⟩, fun _ _ => trivial⟩, fun _ _ => ?_⟩
  refine ⟨trivial, fun dlen hSz => ⟨trivial, fun _ hChk => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  simp only [Query.check, Query.succeeds_test, Bool.or_eq_true, beq_iff_eq] at hChk
  have hFit4 : Query.Fits x .a0 PortfolioHeader.magicOff 4 := by
    unfold Query.Fits AccountRegion.fits
    rcases hChk.1 with hP | hM
    · rw [← hSz] at hP
      rw [hP]
      decide
    · rw [← hSz] at hM
      rw [hM]
      decide
  refine ⟨hFit4, fun magic _ => ?_⟩
  by_cases hP : (magic == MAGIC_PORTFOLIO) = true
  · simp only [queryIf, hP, ↓reduceIte]
    refine ⟨trivial, fun _ hSzP => ?_⟩
    simp only [Query.check, Query.succeeds_test, beq_iff_eq] at hSzP
    have hSzEq : UInt64.ofNat (x.acct .a0).data.size = PflOff.size := hSz.trans hSzP.1
    have fP (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ PflOff.size.toNat) : Query.Fits x .a0 o w := by
      unfold Query.Fits AccountRegion.fits
      rw [hSzEq]
      exact hf
    have fLeg (j : UInt64) (hj : j.toNat < 8) : (checkLegFlat (l := 1) .a0 j).bounded x := by
      have h144 : PortfolioHeader.size.toNat = 144 := rfl
      have h104 : Leg.size.toNat = 104 := rfl
      have h976 : PflOff.size.toNat = 976 := rfl
      have hMul : (j * Leg.size).toNat = j.toNat * 104 := by
        rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
      have hOff : (PortfolioHeader.size + j * Leg.size).toNat = 144 + j.toNat * 104 := by
        rw [u64_add_toNat_noWrap (by omega), h144, hMul]
      refine ⟨fP _ 1 (by
        have h0 : Leg.activeOff.toNat = 0 := rfl
        rw [u64_add_toNat_noWrap (by omega), hOff, h0]
        omega), fun _ _ =>
        ⟨fP _ 1 (by
          have h1 : Leg.sideOff.toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by omega), hOff, h1]
          omega), fun _ _ => trivial⟩⟩
    have fAllLegs : (checkAllLegsFlat (l := 1) .a0).bounded x :=
      ⟨fLeg 0 (by decide), fun _ _ => ⟨fLeg 1 (by decide), fun _ _ =>
        ⟨fLeg 2 (by decide), fun _ _ => ⟨fLeg 3 (by decide), fun _ _ =>
        ⟨fLeg 4 (by decide), fun _ _ => ⟨fLeg 5 (by decide), fun _ _ =>
        ⟨fLeg 6 (by decide), fun _ _ => fLeg 7 (by decide)⟩⟩⟩⟩⟩⟩⟩
    refine ⟨⟨fP PortfolioHeader.ownerOff 32 (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
    refine ⟨fP PortfolioHeader.capitalOff 8 (by decide), fun _ _ =>
      ⟨fP PortfolioHeader.totalLockedMmOff 8 (by decide), fun _ _ =>
      ⟨fP PortfolioHeader.totalMmOff 8 (by decide), fun _ _ =>
      ⟨fP PortfolioHeader.totalImOff 8 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨fAllLegs, fun _ _ => trivial⟩⟩⟩⟩⟩⟩
  · simp only [queryIf, hP, Bool.false_eq_true, ↓reduceIte]
    by_cases hM : (magic == MAGIC_MARKET) = true
    · simp only [hM, ↓reduceIte]
      refine ⟨trivial, fun _ hSzM => ?_⟩
      simp only [Query.check, Query.succeeds_test, beq_iff_eq] at hSzM
      have hSzEq : UInt64.ofNat (x.acct .a0).data.size = Market.size := hSz.trans hSzM.1
      have fM (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ Market.size.toNat) : Query.Fits x .a0 o w := by
        unfold Query.Fits AccountRegion.fits
        rw [hSzEq]
        exact hf
      refine ⟨fM Market.statusOff 1 (by decide), fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
      refine ⟨fM Market.oiLongOff 8 (by decide), fun _ _ =>
        ⟨fM Market.oiShortOff 8 (by decide), fun _ _ =>
        ⟨fM Market.rawBasisLongOff 8 (by decide), fun _ _ =>
        ⟨fM Market.rawBasisShortOff 8 (by decide), fun _ _ =>
        ⟨fM Market.insuranceOff 8 (by decide), fun _ _ =>
        ⟨fM Market.insFrontedOff 8 (by decide), fun _ _ =>
        ⟨fM Market.bufferOff 8 (by decide), fun _ _ =>
        ⟨fM Market.realizedPoolOff 8 (by decide), fun _ _ =>
        ⟨fM Market.rewardAccruedOff 8 (by decide), fun _ _ =>
        ⟨fM Market.activeLegsOff 8 (by decide), fun _ _ =>
        ⟨fM Market.totalPosPnlOff 8 (by decide), fun _ _ =>
        ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · simp only [hM, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ _ => trivial⟩

/-- Op 19 requires a signing authority and a distinct writable destination. -/
theorem closeAccount_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧ (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧ size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon size b.tx.sPre = .ok () t := by
  open Core.Impl.SimpleOpsDsl in
  obtain ⟨⟨_, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds)
  dsimp only at run
  unfold runCloseAccount runDirectClose Query.Close.run at run
  let txAll : TxSlotBundle c metas signers ix p metas.length := mkSlotBundle bounds (Nat.le_refl _)
  let idx : Slot3 → Fin metas.length := fun
    | .a0 => ⟨0, Nat.lt_of_lt_of_le (by decide) b.tx.hLen⟩
    | .a1 => ⟨1, Nat.lt_of_lt_of_le (by decide) b.tx.hLen⟩
    | .a2 => ⟨b.destCanon.val, Nat.lt_of_lt_of_le b.destCanon.isLt b.tx.hLen⟩
  have full : ∀ i : Slot3, txAll.nonDup (idx i) = true := fun i => by
    cases i
    · have h0 := b.tx.hNonDup ⟨0, by decide⟩ b.acc_nonDup
      simp only [txAll, mkSlotBundle, idx, h0, Bool.not_false]
    · have h1 := b.tx.hNonDup ⟨1, by decide⟩ b.authority_nonDup
      simp only [txAll, mkSlotBundle, idx, h1, Bool.not_false]
    · have h2 := b.tx.hNonDup b.destCanon b.dest_canon_nonDup
      simp only [txAll, mkSlotBundle, idx, h2, Bool.not_false]
  obtain ⟨hIxReq, run⟩ := Verify.bind_require_ok run
  have hIx1 : 1 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIxReq)
    have hSm := bounds.2.2
    have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    exact hLen ▸ hGe
  have hDec := Query.decodeSlots txAll idx full (MemStackOr.refl _ _) hIx1
  change (closeAccountHandler.read.run (Query.slotCursor txAll idx) >>= fun a => _) txAll.sPre = .ok () t at run
  have hReadValid := closeAccountHandler.read.valid hDec (closeAccount_read_bounded _)
  obtain ⟨isPfl, sR, hReadOk, run⟩ := (bind_ok_iff ..).mp run
  rw [hReadValid] at hReadOk
  cases hEv : closeAccountHandler.read.eval (Query.inputs c metas signers ix p idx) with
  | error _ =>
    rw [hEv] at hReadOk
    cases hReadOk
  | ok flag =>
    rw [hEv] at hReadOk
    cases hReadOk
    simp only [closeAccountHandler, requireSpec, requireDistinct, queryIf,
      Query.query_bind, Query.exists_unit, VerifiedHandler.AccountSpec.check_eval_ok_iff,
      Query.size, Query.check, Query.same, Query.tag, Query.Key.get,
      Query.succeeds_test, Except.ok.injEq, exists_eq_left',
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, and_true, Pure.pure, Query.pure] at hEv
    obtain ⟨hAccSat, hSigSat, hDestSat, hNe02, hSzOr, hRest⟩ := hEv
    have hKey0 : b.accKey = (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key := rfl
    have hKey1 : b.authorityKey = (metas[1]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key := rfl
    have hKey2 : b.tx.key b.destCanon =
        (metas[b.destCanon.val]'(Nat.lt_of_lt_of_le b.destCanon.isLt b.tx.hLen)).key := rfl
    have hAuthSig : b.authorityKey ∈ signers := by
      rw [hKey1]
      simpa [Query.inputs, idx] using hSigSat.signer rfl
    have hNe : b.accKey ≠ b.destKey := by
      have h : b.accKey ≠ b.tx.key b.destCanon := by
        rw [hKey0, hKey2]
        dsimp only [Query.inputs, idx] at hNe02
        exact of_decide_eq_false hNe02
      rwa [b.dest_canon_key] at h
    have hWr0 : metaIsWritable metas b.accKey = true := by
      rw [hKey0]
      simpa [Query.inputs, idx] using hAccSat.writable rfl
    have hWrD : metaIsWritable metas (b.tx.key b.destCanon) = true := by
      rw [hKey2]
      simpa [Query.inputs, idx] using hDestSat.writable rfl
    have hOwn0 : (b.tx.acct 0).owner = p := by
      change (c.acctOrEmpty b.accKey).owner = p
      rw [hKey0]
      simpa [Query.inputs, idx, ownedWritableSpec] using hAccSat.owner
    have hDataLen : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.tx.acct 0).data.size :=
      (ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup).dataLen
    have hLe : (UInt64.ofNat (b.tx.acct 0).data.size).toNat ≤ (b.tx.acct 0).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    have hTailEq : closeProgram b.tx 0 b.destCanon
        (if isPfl then PflOff.size else Market.size) b.tx.sPre = .ok () t := by
      dsimp only [closeProgram, closeAccountHandler, Core.Impl.SimpleOpsDsl.writesZeroWords,
        LeanSVM.Writes.put, LeanSVM.Writes.nil, Query.Close.tail, Query.Event.emit, Query.slotCursor, idx,
        Pure.pure, SolanaM.pure, Query.Scalar.pure, Bind.bind, SolanaM.bind,
        AccountView.dataPtr, TxSlotBundle.dataPtr] at run ⊢
      cases isPfl
      · exact run
      · exact run
    by_cases hPM : byteArrayReadU32 (c.acctOrEmpty b.accKey).data PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO
    · have hPM' : byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data
          PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO := hKey0 ▸ hPM
      simp only [Query.inputs, idx] at hRest
      simp only [hPM', ↓reduceIte, Query.query_bind, Query.exists_unit, Query.word,
        Query.succeeds_test, Except.ok.injEq, exists_eq_left', and_true] at hRest
      obtain ⟨hSzP0, hOwnEq, _, hLegsOk, hFlag⟩ := hRest
      subst hFlag
      have hSzP : UInt64.ofNat (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data.size =
          PflOff.size := by
        by_cases hc : UInt64.ofNat (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data.size =
            PflOff.size
        · exact hc
        · simp only [hc, ↓reduceIte] at hSzP0
          cases hSzP0
      have hSzB : UInt64.ofNat (b.tx.acct 0).data.size = PflOff.size := by
        change UInt64.ofNat (c.acctOrEmpty b.accKey).data.size = PflOff.size
        rw [hKey0]
        exact hSzP
      have hSzEq : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size :=
        hDataLen.trans hSzB
      exact ⟨b, hAuthSig, hNe, Or.inl ⟨hPM, by
          show byteArrayReadPubkey (c.acctOrEmpty b.accKey).data PortfolioHeader.ownerOff.toNat = b.authorityKey
          rw [hKey0, hKey1]
          exact of_decide_eq_true hOwnEq⟩, hWr0, hWrD, hOwn0,
        PflOff.size, Or.inl rfl, hSzEq, hSzB ▸ hLe, hTailEq⟩
    · have hPM' : ¬ byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data
          PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO := hKey0 ▸ hPM
      simp only [Query.inputs, idx] at hRest
      simp only [hPM', ↓reduceIte] at hRest
      by_cases hMM : byteArrayReadU32 (c.acctOrEmpty b.accKey).data PortfolioHeader.magicOff.toNat = MAGIC_MARKET
      · have hMM' : byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data
            PortfolioHeader.magicOff.toNat = MAGIC_MARKET := hKey0 ▸ hMM
        simp only [hMM', ↓reduceIte, Query.query_bind, Query.exists_unit, Query.byte,
          Query.word, Query.succeeds_test, Except.ok.injEq, exists_eq_left', and_true] at hRest
        obtain ⟨hSzM0, hStRes, _, hFlag⟩ := hRest
        subst hFlag
        have hSzM : UInt64.ofNat (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data.size =
            Market.size := by
          by_cases hc :
              UInt64.ofNat (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data.size =
                Market.size
          · exact hc
          · simp only [hc, ↓reduceIte] at hSzM0
            cases hSzM0
        have hSzB : UInt64.ofNat (b.tx.acct 0).data.size = Market.size := by
          change UInt64.ofNat (c.acctOrEmpty b.accKey).data.size = Market.size
          rw [hKey0]
          exact hSzM
        have hSzEq : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size :=
          hDataLen.trans hSzB
        exact ⟨b, hAuthSig, hNe, Or.inr ⟨hMM, by
            show byteArrayRead (c.acctOrEmpty b.accKey).data Market.statusOff.toNat = STATUS_RESOLVED
            rw [hKey0]
            exact hStRes⟩, hWr0, hWrD, hOwn0,
          Market.size, Or.inr rfl, hSzEq, hSzB ▸ hLe, hTailEq⟩
      · have hMM' : ¬ byteArrayReadU32 (c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.tx.hLen)).key).data
            PortfolioHeader.magicOff.toNat = MAGIC_MARKET := hKey0 ▸ hMM
        simp only [hMM', ↓reduceIte, Query.query_bind, Query.exists_unit, Query.succeeds_test] at hRest
        exact False.elim (Bool.false_ne_true hRest.1.1)
theorem handleCloseAccount_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      metaIsWritable metas b.accKey = true ∧ CloseCommit c (commitTx c metas signers t) b.accKey b.destKey ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) :=
  let ⟨b, sig, ne, guards, wi, wj, _, _, kind, len, fits, tail⟩ := closeAccount_effect bounds run
  ⟨b, sig, ne, wi, (closeTail b.tx b.acc_nonDup b.dest_canon_nonDup (fun eq => ne ((congrArg b.tx.key eq).trans
    b.dest_canon_key)) wi wj len fits (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail).1, guards⟩
theorem genesisRecord {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size) (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32) (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) : Dex.read t base = { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze
      quoteMint := readPubkey s mint, vaultPda := readPubkey s vault, nextMarketId := 1 } ∧
      MemStackOr s t (inSpan base Dex.size) := by
  have _ := spansDisjoint_sub_left hv (o1 := Dex.quoteMintOff) (w1 := 32) (by decide) dm
  have _ := spansDisjoint_sub_left hv (o1 := Dex.vaultPdaOff) (w1 := 32) (by decide) dv
  have _ := hv.subspan (off := Dex.quoteMintOff) (subSz := 32) (by decide)
  have _ := hv.subspan (off := Dex.vaultPdaOff) (subSz := 32) (by decide)
  dsimp only [zeroWordsRun, Dex.copy_quoteMint, Dex.copy_vaultPda] at run
  svm_symexec run
  refine ⟨?_, by svm_frame_close⟩
  rw [show zeroDex = Dex.zero by decide]
  svm_pres_close
private theorem initVaultCpis (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation p hCpi)
    {sTop sAlloc sAssign sGen : SvmState} {bump : UInt8} {rent cur : UInt64}
    (hTokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (hSysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) (b.tx.sPreCpi hCpi) = .ok () sTop)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump sTop = .ok () sAlloc)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump sAlloc = .ok () sAssign)
    (hInit3 : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) sAssign = .ok () sGen) :
    (b.tx.acct 3).data.size = 0 ∧ sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.tx.sPre sGen (fun x => (b.tx.acct 1).data.size = 0 ∧
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧ AccMemUnchanged b.tx.sPre sGen (b.tx.slotPtr 0) 88 ∧
      readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6))) = b.tx.key 2 ∧
      readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6))) = b.tx.key 3 := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have ⟨i0, i1, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨b.tx.slot_info (nd ⟨0, by decide⟩),
    b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩),
    b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i3 i4 i5
  have ⟨n8, n80, n165, n200, n224⟩ : (8 : UInt64).toNat = 8 ∧ (80 : UInt64).toNat = 80 ∧
    (165 : UInt64).toNat = 165 ∧ (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega),
    ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  have keyOf {i : Fin 6} {v} (h : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h)
  obtain ⟨topWrites, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre sTop (fun x =>
      (b.tx.acct 1).data.size = 0 ∧ inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      sTop.cpiHandler = hCpi ∧ 1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hK13 : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 1) ≠ accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (((serializeTxWithCpi_accKey ..).symm.trans (he.trans
            (serializeTxWithCpi_accKey ..))).trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, _, _, _, mem, zero⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by svm_frame_arith) hSysId i1.1
        (by svm_frame_arith) i3.1 (by svm_frame_arith) (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3))
        hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      have empty := congrArg UInt64.toNat (zero.symm.trans i1.2.2.2.2.2.2.1)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by svm_frame_arith)] at empty
      exact ⟨mem.weaken fun _ => Or.imp_left (fun hit => ⟨empty.symm, hit⟩), h, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have topFr := topWrites.weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) fun _ => Or.imp_left And.right
  let W (x : Ptr) := (b.tx.acct 1).data.size = 0 ∧ inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have W1 : MemStackOr b.tx.sPre sTop W := topWrites.weaken fun _ => Or.imp_right fun hx => by
    unfold inSpan at hx ⊢
    svm_frame_arith
  have sysKey : b.tx.key 5 = systemProgId := keyOf hSysId
  have hVault :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (slot_spanValid (head i) (nd i)) (Avoids.or (fun x hx hit =>
      Avoids.span (slots_disjoint (head i) (fits 1)
      (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)) x hx hit.2) (Avoids.span (slots_disjoint (head i) hVault
      (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have W2 : MemStackOr b.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  obtain ⟨lenLe, W4⟩ := tokenInitializeAccount3_initVault_step b.tx nd policy hGuard (h3.trans (h2.trans hH1))
    (by omega) (by omega) (hTokId.imp keyOf keyOf) W3 (keyAt W3) (keyAt W2) s2Len s3Own assignFr hInit3
  have vaultKey := (W4.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
    (fun hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm (slots_disjoint (slot_subspan (off := ABI.accKeyOffset)
      (w := 32) (nd 3) (by simp [slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1))) hK hit.2)
    fun hv => by
      change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
      simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
      omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  let lenSpan := slot_subspan (b := b.tx) (i := 3) (off := ABI.accDataLenOffset) (w := 8) (nd 3)
    (by simp [slotSize, ABI.accDataLenOffset, pad])
  have empty := congrArg UInt64.toNat (preLen.symm.trans ((topFr.readU64_disjoint (FrameAuto.slot_spanValid lenSpan
    (nd 3)) (Avoids.or (Avoids.span (slots_disjoint lenSpan (fits 1) (by decide) (nd 3) (nd 1))) (Avoids.span
      (fields_disjoint (slot_spanValid (head 3) (nd 3)) (by decide) (by decide) (by decide))))).trans
    i3.2.2.2.2.2.2.1))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by svm_frame_arith)] at empty
  exact ⟨empty.symm, lenLe, W4, hdr W4 0 (by decide), keyAt W4 2 (by decide), vaultKey⟩
set_option hygiene false in
local macro "peelInitDex" sig:rcasesPat wrt:rcasesPat dw:rcasesPat old:rcasesPat hO:rcasesPat
    sz:rcasesPat mag:rcasesPat hv:rcasesPat tid:rcasesPat sid:rcasesPat : tactic => `(tactic| (
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  obtain ⟨$sig, run⟩ := bind_checkSigner_ok (SvmPeel.bind_require_ok run).2
  obtain ⟨$wrt, run⟩ := bind_checkWritable_ok run
  obtain ⟨⟨⟩, _, ⟨rfl, $dw, $old, $hO, _, $sz, $mag, $hv⟩, run⟩ :=
    via (SvmPeel.bind_require_ok run).2 (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨$tid, rfl⟩, run⟩ := via run (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨$sid, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run))
/-- Initialization effect for legacy SPL Token (`defaultCpiHandler`) and Token-2022 under
    `Token2022NoOwnerEscalation`: mint acceptance, vault CPI isolation (`dataLen ≤ 165`), genesis `Dex` record. -/
theorem initDex_effect {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation p hCpi)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
        CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent (b.tx.sPreCpi hCpi) = .ok () sTop) ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := readPubkey b.tx.sPre (AccountView.keyPtr b.mintPtr)
        vaultPda := readPubkey b.tx.sPre (AccountView.keyPtr b.vaultPdaPtr) }) ∧
      ∃ old s4, c.accts b.dexKey = some old ∧ old.data.size = Dex.size.toNat ∧ byteArrayReadU32 old.data 0 = 0 ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
        (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
        MemStackOr b.tx.sPre s4 (fun x => (b.tx.acct 1).data.size = 0 ∧
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧
        AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧ MemStackOr s4 t (inSpan b.dexData Dex.size) := by
  peelInitDex signed writable dexWrt old hOld size magic hv hTokId hSysId
  have rentMin := of_decide_eq_true (Bool.and_eq_true_iff.mp hreq).2
  obtain ⟨⟨⟩, sf, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨beforeLamports, _, ⟨lamEq, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, len, mem, header, mint, vault⟩ :=
    initVaultCpis b policy hGuard hTokId hSysId topup hAlloc hAssign hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit) (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0)
    (nd 0) (nd 3) fit) run
  rw [mint.trans (b.tx.lift_read_keyPtr (i := 2) (nd 2)).symm, vault.trans (b.tx.lift_read_keyPtr (i := 3) (nd 3)).symm]
    at readback
  refine ⟨b, (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (nd 1)).signer.mp signed, fun hz => ⟨_, sTop,
    rentMin, ?_⟩, ⟨_, _, _, readback⟩, old, sGen, hOld, size, magic, dexWrt, (ConstructiveChainAuto.slotFacts b.tx
    (k := 3) (by decide) (nd 3)).writable.mp writable, vsz, len, mem, header, tail⟩
  rw [lamEq.trans ((b.tx.slot_info (nd 3)).2.2.2.2.2.1.trans hz)] at topup
  change CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) _ (b.tx.sPreCpi hCpi) = .ok () sTop
  simpa only [UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin, ↓reduceIte, UInt64.sub_zero]
    using topup
/-- A successful initialization installs the full genesis record after the vault CPIs. -/
theorem handleInitDex_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ (start : {s : SvmState // s = b.tx.sPre}) (bump decimals freeze : UInt8), Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey start.val (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start.val (AccountView.keyPtr b.vaultPdaPtr) } ∧ Conserved (Dex.read t b.dexData) :=
  let ⟨b, sig, rent, ⟨bump, dec, freeze, record⟩, _⟩ := initDex_effect bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave p) (Or.inl rfl) (fun {_} h => h) run
  ⟨b, sig, rent, ⟨b.tx.sPre, rfl⟩, bump, dec, freeze, record, (congrArg Conserved record).mpr (rfl : (0 : Nat) = 0)⟩
def mktFields (m : Market) := (m.magic, m.status, m.adlLong, m.kLong)
private theorem do_if_same {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α} {k : α → SolanaM β}
    {s t : SvmState} {r : β} (hm : PureM act) (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) :
    ∃ v, k v s = .ok r t :=
  let ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  if hc : c then ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  else ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem peelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64} {k : SolanaM α}
    {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ => Core.Kernels.pubkeyIsZero p >>=
      fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) : k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
private theorem mktOptCopy {mData off src : Ptr} {c : Prop} [Decidable c] {s₀ s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (prev : MemStackOr s₀ s (inSpan mData Market.size) ∧ mktFields (Market.read s mData) = (MAGIC_MARKET,
      STATUS_ACTIVE, ADL_ONE, K_ZERO)) (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    MemStackOr s₀ t (inSpan mData Market.size) ∧ mktFields (Market.read t mData) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  split at h
  · refine ⟨prev.1.trans_same ((PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h).weaken
      fun _ => vm.inSpan_sub fit), Eq.trans ?_ prev.2⟩
    rcases hb with rfl | rfl | rfl
    all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ prev
theorem createMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧
      m.data.size = Market.size.toNat ∧ byteArrayReadU32 m.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      Dex.read t b.dexData = {dexOf d with nextMarketId := (dexOf d).nextMarketId + 1} ∧
      (Dex.read t b.dexData).nextMarketId.toNat = (dexOf d).nextMarketId.toNat + 1 ∧ SpanValid b.mktData Market.size ∧
      mktFields (Market.read t b.mktData) = (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩, run⟩ := via run
    (Lifecycle.CreateMarketAccs.unpack_sound bounds)
  dsimp only at run
  svm_peel_step run
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (nd 0))
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩, run⟩ := via run (freshChecked (hCpi := defaultCpiHandler) b.tx
    (nd 1) (by decide))
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := do_if_same (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := do_if_same (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := peelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, hMul, run⟩ :=
    via run (Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩)
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := via run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have dFit := acctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd hMul.2.2.2.1
    (fun _ _ h => h.elim)).trans
    (accountEq b.tx (i := ⟨0, by decide⟩) hD ▸ Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  rw [show (Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0))).nextMarketId = (Dex.read mid b.dexData).nextMarketId
    from rfl, show UInt64.toNat 1 = 1 from rfl, readStable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with nextMarketId :=
      (Dex.readBytes oldD.data).nextMarketId + 1} := (Dex.set_nextMarketId_read _ _ vd setId).trans
    (congrArg (fun d => {d with nextMarketId := d.nextMarketId + 1}) readStable)
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _⟩, run⟩ := via run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ := via run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have fCHi : MemStackOr sC sC₁₃ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1) + 88) 216) := by svm_frame_close
  have p13 : mktFields (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
    have read13 := (show Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1)) = _ from by svm_struct_update)
    simpa [mktFields, (show (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).magic = MAGIC_MARKET from by
      svm_struct_update), (show (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).status = STATUS_ACTIVE from by
      svm_struct_update)] using congrArg mktFields read13
  have early : MemStackOr s0 s0₇ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) := by svm_frame_close
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := mktOptCopy vm1 (by decide) (Or.inl rfl) ⟨((fieldWithin vm1 (by decide) w0).trans_same early).trans_same
    (fClk.stack_then (fCHi.weaken fun _ => vm1.inSpan_sub (by decide))), p13⟩ h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := via run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := via run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨marketFrame, initOk⟩ := mktOptCopy vm1 (by decide) (Or.inr (Or.inr rfl)) (mktOptCopy vm1 (by decide)
    (Or.inr (Or.inl rfl)) ⟨(p1.1.trans_same (fieldWithin vm1 (by decide) wf)).trans_same (fieldWithin vm1 (by decide)
      wp), (congrArg mktFields rp).trans ((congrArg mktFields rf).trans p1.2)⟩ h3) run
  have dex := (Dex.read_eq_of_memStackOr vd marketFrame fun _ hx hy => not_inSpan_of_spansDisjoint
    (b.tx.lift_disj_data (by decide : (0 : Fin 4) ≠ 1) (nd 0) (nd 1) dFit (acctFit b.tx hM szM)) hy hx).trans updated
  exact ⟨b, oldD, aM, hD, hM, ⟨owner, szD, magic⟩, szM, uninit, wd, wm, (hMul.2.2.2.1.stack_then
    (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd setId)).trans_union marketFrame, dex, dex ▸ inc, vm, initOk⟩
/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market. -/
theorem handleCreateMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ old, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read t b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read t b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read t b.dexData) ↔ Conserved d) ∧
        (Market.read t b.mktData).magic = MAGIC_MARKET ∧ (Market.read t b.mktData).status = STATUS_ACTIVE ∧
        (Market.read t b.mktData).adlLong = ADL_ONE ∧ (Market.read t b.mktData).kLong = K_ZERO :=
  let ⟨b, d, _, hd, _, _, _, _, _, _, _, dex, inc, _, initOk⟩ := createMarket_effect bounds run
  ⟨b, d, hd, dex, inc, dex ▸ Iff.rfl, by simpa only [mktFields, Prod.mk.injEq] using initOk⟩
/-- `handleInitDex` rejects any extended mint (`dataLen ≠ 82`) carrying one of the 11
    accounting- or ABI-breaking Token-2022 extensions under both `allowFreeze = 0` and
    `allowFreeze = 1`. -/
theorem handleInitDex_rejects_accounting_extensions
    {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (hBadMint : ∀ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) ≠ Token2022.BASE_MINT_SIZE ∧
      ∃ ty ∈ [Token2022.ExtensionType.TransferFeeConfig, Token2022.ExtensionType.TransferHook,
        Token2022.ExtensionType.Pausable, Token2022.ExtensionType.ScaledUiAmount,
        Token2022.ExtensionType.InterestBearingConfig, Token2022.ExtensionType.NonTransferable,
        Token2022.ExtensionType.ConfidentialTransferMint,
        Token2022.ExtensionType.ConfidentialTransferFeeConfig,
        Token2022.ExtensionType.ConfidentialMintBurn, Token2022.ExtensionType.MintCloseAuthority,
        Token2022.ExtensionType.PermissionedBurn],
      ∃ payload, Token2022Specs.ExtensionAt (b.tx.sPreCpi hCpi) (AccountView.dataPtr (b.tx.slotPtr 2)) ty
        ((b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) - Token2022.TLV_START_OFF)
        Token2022.TLV_START_OFF payload) :
    handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) ≠ .ok () t := by
  intro run
  peelInitDex _ _ _ _ _ _ _ _ _ _
  obtain ⟨hLong, ty, hTy, payload, hExt⟩ := hBadMint b
  obtain ⟨_, _, ⟨⟩, _⟩ := via run (Token2022Specs.requireCollateralMint_rejects_accounting_extensions hLong hTy hExt)
/-- With `allowFreeze = 1`, `requireCollateralMint` accepts a Token-2022 mint carrying one KYC/metadata extension,
    and every succeeding `handleInitDex` under `Token2022NoOwnerEscalation` writes `quoteMint`, `vaultPda` and a
    165-byte-bounded vault account. -/
theorem handleInitDex_accepts_kyc_extension
    {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {decimals : UInt8} {ty size : UInt16}
    (hOwner : accOwner (b.tx.sPreCpi hCpi) b.mintPtr = accKey (b.tx.sPreCpi hCpi) b.tokProgPtr)
    (hTok22 : accKey (b.tx.sPreCpi hCpi) b.tokProgPtr = splToken2022ProgId)
    (hLen : (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset) =
      Token2022.TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr b.mintPtr ≤
      AccountView.dataPtr b.mintPtr + (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset))
    (hAcctTy : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + Token2022.ACCOUNT_TYPE_OFF) =
      Token2022.ACCT_TYPE_MINT)
    (hInit : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 45) = 1)
    (hDec : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 44) = decimals)
    (hTy : ty ∈ [Token2022.ExtensionType.DefaultAccountState, Token2022.ExtensionType.PermanentDelegate,
      Token2022.ExtensionType.MetadataPointer, Token2022.ExtensionType.TokenMetadata])
    (hTag : (b.tx.sPreCpi hCpi).readU16 (AccountView.dataPtr b.mintPtr + Token2022.TLV_START_OFF) = ty)
    (hTlvLen : (b.tx.sPreCpi hCpi).readU16
      (AccountView.dataPtr b.mintPtr + (Token2022.TLV_START_OFF + 2)) = size) :
    Token2022.requireCollateralMint b.mintPtr b.tokProgPtr decimals ((1 : UInt8) == 1)
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
      (b.tx.sPreCpi hCpi) = .ok () (b.tx.sPreCpi hCpi) ∧
    (∀ t, CpiPolicyAgave p hCpi → Token2022NoOwnerEscalation p hCpi →
      (∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
        .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
        Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
          .ok v (serializeTx c metas signers ix p)) →
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t →
      ∃ b' : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
        (∃ bump dec' freeze, Dex.read t b'.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := dec', allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey b'.tx.sPre (AccountView.keyPtr b'.mintPtr)
          vaultPda := readPubkey b'.tx.sPre (AccountView.keyPtr b'.vaultPdaPtr) }) ∧
        ∃ s4 : SvmState, s4.readU64 (b'.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165) := by
  refine ⟨Token2022Specs.requireCollateralMint_accepts_kyc_extension
    hOwner hTok22 hLen hNe355 hPtr hAcctTy hInit hDec hTy hTag hTlvLen, fun t pol h22 unpackAt run =>
    let ⟨b', _, _, rec, _, s4, _, _, _, _, _, _, hLen165, _⟩ := initDex_effect bounds pol (Or.inr h22) unpackAt run
    ⟨b', rec, s4, hLen165⟩⟩
/-- The serialized test-92 mint: base mint, mint discriminator, and three KYC TLVs. -/
def test92KycMint : ByteArray := ⟨Array.ofFn fun k : Fin 275 => Token2022Cpi.fixtureMintByte false k.val⟩
/-- Check the complete concrete payload, including frozen default and both authority pointers. -/
theorem test92KycMint_layout : test92KycMint.size = 275 ∧ byteArrayRead test92KycMint 45 = 1 ∧
    byteArrayRead test92KycMint 165 = Token2022.ACCT_TYPE_MINT ∧
    byteArrayReadU16 test92KycMint 166 = Token2022.ExtensionType.DefaultAccountState ∧
    byteArrayReadU16 test92KycMint 168 = 1 ∧ byteArrayRead test92KycMint 170 = 2 ∧
    byteArrayReadU16 test92KycMint 171 = Token2022.ExtensionType.PermanentDelegate ∧
    byteArrayReadU16 test92KycMint 173 = 32 ∧ byteArrayReadU16 test92KycMint 207 =
    Token2022.ExtensionType.MetadataPointer ∧ byteArrayReadU16 test92KycMint 209 = 64 := by decide +kernel
/-- The three-extension image passes the actual collateral mint guard. -/
theorem test92KycMint_accepted : (match Token2022.requireCollateralMint ((Token2022Cpi.fixtureInfo 1).lamportsPtr - 72)
    (256 - 8) 6 true 1 1 1 1 { mem := Token2022Cpi.fixtureMem true } with | .ok _ _ => true | .err _ _ => false) =
    true := by decide +kernel
/-- Real SolInstruction and SolAccountInfo descriptors for the frozen-default KYC fixture. -/
def test92InitMemory : UInt64 → UInt8 := fun p => let x := p.toNat
  if 2048 ≤ x && x < 2088 then Token2022Cpi.wordByte ([256, 512, 2, 768, 33].getD ((x - 2048) / 8) 0) ((x - 2048) % 8)
  else if 1024 ≤ x && x < 1136 then let (n, k, info) := ((x - 1024) / 56, (x - 1024) % 56,
    Token2022Cpi.fixtureInfo ((x - 1024) / 56))
    if k < 40 then Token2022Cpi.wordByte ([info.keyPtr, info.lamportsPtr, info.dataLen, info.dataPtr,
      info.ownerPtr].getD (k / 8) 0) (k % 8) else if k = 49 && n = 0 then 1 else 0
  else (Token2022Cpi.fixtureMem true) p
def test92InitState : SvmState := { mem := test92InitMemory, cpiHandler := token2022CpiHandler }
def test92InitInvocation : CpiInvocation := decodeCpiInvocation test92InitState.mem 2048 1024 2 0 0
  test92InitState.callerProgramId test92InitState.txDataAllocated test92InitState.callerSlotPrivileges
  test92InitState.slot test92InitState.epochStartTimestamp test92InitState.epoch test92InitState.leaderScheduleEpoch
  test92InitState.unixTimestamp test92InitState.rent test92InitState.callerSlotOrigDataLens
def test92InitPre : Init22Pre test92InitState.mem test92InitInvocation := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel,
  Token2022Cpi.fixtureInfo 0, Token2022Cpi.fixtureInfo 1, 2, rfl, by decide +kernel, by decide +kernel,
  by decide +kernel⟩
/-- Construct the successful syscall on the concrete mint, without an assumed callee execution. -/
theorem test92_initializeAccount3_syscall_exists : ∃ t, sysInvokeSignedC 2048 1024 2 0 0 test92InitState = .ok 0 t := by
  apply TypedToken2022Guard.initializeAccount3_token2022_syscall_exists rfl test92InitPre
  rintro propMem ⟨acc, mint, state, infos, _, _, defaultState, rfl, _⟩
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [test92InitPre.infos, List.cons.injEq, and_true] using infos
  cases Option.some.inj (test92InitPre.defaultState.symm.trans defaultState)
  refine ⟨by decide, Or.inr (by decide), by decide, rfl, ?_, ?_, nofun, nofun, ?_, ?_, ?_⟩
  all_goals decide +kernel
private theorem initVaultCpis_default (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {sTop sAlloc sAssign sGen : SvmState} {bump : UInt8} {rent cur : UInt64}
    (hRent : 2_039_280 ≤ rent.toNat)
    (hCur : cur = b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset))
    (hTokId : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey b.tx.sPre (b.tx.slotPtr 4) = splToken2022ProgId)
    (hSysId : accKey b.tx.sPre (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) b.tx.sPre = .ok () sTop)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump sTop = .ok () sAlloc)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump sAlloc = .ok () sAssign)
    (hInit3 : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) sAssign = .ok () sGen) :
    accOwner sGen (b.tx.slotPtr 3) = splTokenProgId ∧
    sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
    2_039_280 ≤ (sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat ∧
    splMint sGen (b.tx.slotPtr 3) = b.tx.key 2 ∧
    splOwner sGen (b.tx.slotPtr 3) = b.tx.key 3 ∧
    (b.tx.key 2 ≠ nativeMintPubkey → splBalance sGen (b.tx.slotPtr 3) = 0) ∧
    splState sGen (b.tx.slotPtr 3) = 1 ∧
    sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) = 0 ∧
    sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 := by
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave p
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have i0 := b.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i2 := b.tx.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i2 i3 i4 i5
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have k0 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have keyOf {i : Fin 6} {v} (h : accKey b.tx.sPre (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans h
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  obtain ⟨W1, hH1, hLow, hHigh, hLamTop⟩ : MemStackOr b.tx.sPre sTop W ∧
      sTop.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      2_039_280 ≤ (sTop.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat := by
    split at topup
    · rename_i hLt
      have hK13 : accKey b.tx.sPre (b.tx.slotPtr 1) ≠ accKey b.tx.sPre (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, hOv, _, hToEq, mem, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by svm_frame_arith) hSysId i1.1
        (by svm_frame_arith) i3.1 (by svm_frame_arith) (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3))
        hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      refine ⟨mem.weaken fun _ => Or.imp_right fun hx => by
          unfold inSpan at hx ⊢
          svm_frame_arith, h, hTop ▸ by decide, hTop ▸ by decide, ?_⟩
      rw [hToEq, ← hCur]
      rw [← hCur] at hOv
      have hLtN : cur.toNat < rent.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      rw [u64_add_toNat_noWrap hOv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hLtN))]
      omega
    · rename_i hNotLt
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      refine ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, ?_⟩
      rw [← hCur]
      have hGe : rent.toNat ≤ cur.toNat := Nat.le_of_not_lt fun hLt => hNotLt (UInt64.lt_iff_toNat_lt.mpr hLt)
      omega
  have sysKey : b.tx.key 5 = systemProgId := keyOf hSysId
  have hVault :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (slot_spanValid (head i) (nd i)) (Avoids.or
      (Avoids.span (slots_disjoint (head i) (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
      (Avoids.span (slots_disjoint (head i) hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have h72 : (b.tx.slotPtr 3 + 72).toNat = (b.tx.slotPtr 3).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hHigh i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have hH3Def : sAssign.cpiHandler = defaultCpiHandler := h3.trans (h2.trans hH1)
  have hTokSpl : b.tx.key 4 = splTokenProgId := by
    have hk4 : accKey sAssign (b.tx.slotPtr 4) = b.tx.key 4 := keyAt W3 ⟨4, by decide⟩ (by decide)
    rcases hTokId with h1 | h22
    · exact keyOf (i := ⟨4, by decide⟩) h1
    · exact absurd (hk4.trans (keyOf (i := ⟨4, by decide⟩) h22))
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, hOwn, hLen165, _, hMint, hSplOwn, hBal, hSt, hDel, _, initFr⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl
      i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have hBal0 : b.tx.key 2 ≠ nativeMintPubkey → splBalance sGen (b.tx.slotPtr 3) = 0 := by
    intro hNeNat
    have hNotNat : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2)) = false := by
      cases hB : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2))
      · rfl
      · have hEq : accKey sAssign (b.tx.slotPtr 2) = nativeMintPubkey :=
          (isNativeMintKey_iff_readPubkey sAssign _).mp hB
        exact absurd ((keyAt W3 2 (by decide)).symm.trans hEq) hNeNat
    rw [hBal, hNotNat]
    rfl
  have hClose0 : sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 :=
    tokenInitializeAccount3_closeAuthOpt_zero hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl
      i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have hKey3Sub := slot_subspan (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, pad])
  have vaultKey3 : readPubkey sAssign (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6))) = b.tx.key 3 :=
    (W3.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
      (fun hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm
        (slots_disjoint hKey3Sub (fits 1) (by decide) (nd 3) (nd 1))) hK hit)
      fun hv => by
        change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
        simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
        omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  have hLamSpan : SpanValid (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 :=
    FrameAuto.slot_spanValid (fits 3) (nd 3)
  have hLamAlloc : sAlloc.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sTop.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    allocFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpanNat (b.tx.slotPtr 3 + 80) 8 x ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 x at hin
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, h80, data3, UInt64.reduceToNat] at hx hin
      omega
  have hLamAssign : sAssign.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAlloc.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    assignFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, own3, UInt64.reduceToNat] at hx hin
      omega
  have hLamGen : sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAssign.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    initFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, data3, UInt64.reduceToNat] at hx hin
      omega
  exact ⟨hOwn, hLen165, (hLamGen.trans (hLamAssign.trans hLamAlloc)) ▸ hLamTop,
    hMint.trans (keyAt W3 2 (by decide)), hSplOwn.trans vaultKey3, hBal0, hSt, hDel, hClose0⟩
/-- Genesis initialization effect under `defaultCpiHandler`: exports both the genesis `Dex` record
    and the initialized classic-SPL vault state (`owner = splTokenProgId`, `dataLen = 165`,
    `lamports ≥ 2_039_280`, `splMint = mintKey`, `splOwner = vaultPdaKey`,
    `mintKey ≠ nativeMintPubkey → splBalance = 0`, `splState = 1`,
    `splDelegateOpt = 0`, `splCloseAuthOpt = 0`), plus full write footprint. -/
theorem initDex_genesis_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, ∃ old,
      c.accts b.dexKey = some old ∧ old.owner = p ∧ old.data.size = Dex.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
      (b.tx.acct 3).data.size = 0 ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := b.mintKey, vaultPda := b.vaultPdaKey }) ∧
      accOwner t (b.tx.slotPtr 3) = splTokenProgId ∧
      t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
      2_039_280 ≤ (t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat ∧
      splMint t (b.tx.slotPtr 3) = b.mintKey ∧
      splOwner t (b.tx.slotPtr 3) = b.vaultPdaKey ∧
      (b.mintKey ≠ nativeMintPubkey → splBalance t (b.tx.slotPtr 3) = 0) ∧
      splState t (b.tx.slotPtr 3) = 1 ∧
      t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) = 0 ∧
      t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 ∧
      MemStackOr b.tx.sPre t (fun x => ((b.tx.acct 1).data.size = 0 ∧
        inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∨
        inSpan b.dexData Dex.size x) ∧
      AccMemUnchanged b.tx.sPre t (b.tx.slotPtr 0) 88 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds unpack
  have nd := b.allNonDup
  obtain ⟨signed, run⟩ := bind_checkSigner_ok (SvmPeel.bind_require_ok run).2
  obtain ⟨writable, run⟩ := bind_checkWritable_ok run
  obtain ⟨⟨⟩, _, ⟨rfl, dexWrt, old, hOld, hOldOwn, size, magic, hv⟩, run⟩ :=
    via (SvmPeel.bind_require_ok run).2 (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨hTokId, rfl⟩, run⟩ := via run (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨hSysId, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  have rentMin := of_decide_eq_true (Bool.and_eq_true_iff.mp hreq).2
  obtain ⟨⟨⟩, sf, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨beforeLamports, _, ⟨lamEq, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, _, mem, header, mint, vault⟩ := initVaultCpis b (defaultCpiHandler_satisfies_cpiPolicyAgave p)
    (Or.inl rfl) hTokId hSysId topup hAlloc hAssign hInit3
  obtain ⟨hVOwn, hVLen, hVLam, hVMint, hVSplOwn, hVBal0, hVSt, hVDel, hVClose⟩ :=
    initVaultCpis_default b (UInt64.le_iff_toNat_le.mp rentMin) lamEq hTokId hSysId topup hAlloc hAssign hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit) (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0)
    (nd 0) (nd 3) fit) run
  rw [mint, vault] at readback
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSp := slot_data_span (b := b.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVSp := slot_subspan (b := b.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
    (by simp [slotSize, ABI.accOwnerOffset, pad])
  have hVDisj := slots_disjoint hVSp hDexSp (by decide) (nd 3) (nd 0)
  have hVUnch : AccMemUnchanged sGen t (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    tail.accMemUnchanged (slot_spanValid hVSp (nd 3)) (Avoids.span hVDisj)
  have hVInfo := b.tx.slot_info (nd ⟨3, by decide⟩)
  dsimp only at hVInfo
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have d3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n108 : (108 : UInt64).toNat = 108 := rfl
  have n129 : (129 : UInt64).toNat = 129 := rfl
  have n213 : (213 : UInt64).toNat = 213 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have hSub (p : Ptr) (w : UInt64) (hLo : (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat ≤ p.toNat)
      (hHi : p.toNat + w.toNat ≤ (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat + 213) :
      memEqRange t.mem sGen.mem p w := fun x hx => by
    unfold inSpan at hx
    exact (hVUnch x (by
      unfold inSpan
      omega)).symm
  have hOwnEq : accOwner t (b.tx.slotPtr 3) = accOwner sGen (b.tx.slotPtr 3) :=
    readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hLenEq : t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) := by
    have h80 : (b.tx.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.tx.slotPtr 3).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hLamEq : t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) := by
    have h72 : (b.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 3).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hMintEq : splMint t (b.tx.slotPtr 3) = splMint sGen (b.tx.slotPtr 3) := by
    unfold splMint SPL_TOKEN_MINT_OFF
    rw [u64_add_0]
    exact readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hSplOwnEq : splOwner t (b.tx.slotPtr 3) = splOwner sGen (b.tx.slotPtr 3) := by
    unfold splOwner SPL_TOKEN_OWNER_OFF
    have h32 : (AccountView.dataPtr (b.tx.slotPtr 3) + 32).toNat = (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 32 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hBalEq : splBalance t (b.tx.slotPtr 3) = splBalance sGen (b.tx.slotPtr 3) := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF
    have n64 : (64 : UInt64).toNat = 64 := rfl
    have h64 : (AccountView.dataPtr (b.tx.slotPtr 3) + 64).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hStEq : splState t (b.tx.slotPtr 3) = splState sGen (b.tx.slotPtr 3) := by
    unfold splState SPL_TOKEN_STATE_OFF
    have h108 : (AccountView.dataPtr (b.tx.slotPtr 3) + 108).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 108 := u64_add_toNat_noWrap (by omega)
    exact (hVUnch (AccountView.dataPtr (b.tx.slotPtr 3) + 108) (by
      unfold inSpan
      omega)).symm
  have hDelEq : t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) =
      sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) := by
    have h72d : (AccountView.dataPtr (b.tx.slotPtr 3) + 72).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 72 := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) (hSub _ 4 (by omega) (by omega))
  have hCloseEq : t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) =
      sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) := by
    have h129 : (AccountView.dataPtr (b.tx.slotPtr 3) + 129).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 129 := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) (hSub _ 4 (by omega) (by omega))
  have hHdr0 : AccMemUnchanged b.tx.sPre t (b.tx.slotPtr 0) 88 := by
    have h0Info := b.tx.slot_info (nd ⟨0, by decide⟩)
    dsimp only at h0Info
    have d0 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
    have n88 : (88 : UInt64).toNat = 88 := rfl
    have hHdrTail : AccMemUnchanged sGen t (b.tx.slotPtr 0) 88 :=
      tail.accMemUnchanged (slot_spanValid (slot_base_span (i := 0) (b := b.tx) (w := 88)
        (by simp [slotSize, pad])) (nd 0)) fun x hx hd => by
        change inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size x at hd
        unfold inSpan at hx hd
        omega
    exact fun x hx => (header x hx).trans (hHdrTail x hx)
  exact ⟨b, old, hOld, hOldOwn, size, magic, dexWrt,
    (ConstructiveChainAuto.slotFacts b.tx (k := 3) (by decide) (nd 3)).writable.mp writable, vsz,
    ⟨_, _, _, readback⟩, hOwnEq.trans hVOwn, hLenEq.trans hVLen, hLamEq ▸ hVLam,
    hMintEq.trans hVMint, hSplOwnEq.trans hVSplOwn, fun hNe => hBalEq.trans (hVBal0 hNe),
    hStEq.trans hVSt, hDelEq.trans hVDel, hCloseEq.trans hVClose, mem.trans_union tail, hHdr0⟩
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
