import Percolator.Verify.TypedKernelSpecs
import Percolator.Core.SimpleOps
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructUpdateAuto
/-! Record-level facts about successful executions of the typed lifecycle handlers. -/
namespace Percolator.Verify.TypedSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps
def Conserved (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty
local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| (rw [bind_ok_iff] at $h:ident
             obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ := $h:ident
             try dsimp (config := { zeta := false }) only at $h:ident))
local elab "simplePrivate% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.SimpleOps (`Percolator.Core.SimpleOps ++ id.getId)))
section Helpers
variable {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k : Nat}
theorem clock {s t : SvmState} {slot : UInt64} (hLo : 41 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : Core.Kernels.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp - 40 := by
  have hg : LeanSVM.getClockSlot s = .ok slot t := by
    unfold Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64 at *
    simpa only [bind_ok_iff, require_ok_iff, u64_add_0] using h
  obtain ⟨rfl, -, hSp, hOut, -⟩ := DoStep.do_getSlot_ok hLo hHi hg
  exact ⟨rfl, fun x hx => hOut x (fun h => hx (Or.inl h)), hSp⟩
theorem fresh (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size : UInt64}
    (minSize : 4 ≤ size.toNat) {t : SvmState}
    (h : (simplePrivate% checkFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ SpanValid (b.dataPtr i.val) size := by
  obtain ⟨w, h⟩ := Verify.bind_pureM_unit_ok (PureM.requireWritable _ _) h
  obtain ⟨o, h⟩ := Verify.bind_pureM_unit_ok (pureM_checkOwned _ _ _) h
  obtain ⟨_, a, ha, ho, hs, hv⟩ := b.lift_checkOwned nd (by omega) o
  exact ⟨pureM_checkUninitErr _ _ _ _ _ h, (b.lift_checkWritable nd w).1, a, ha, ho, hs, hv⟩
private theorem accountEq (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
private theorem acctFit (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (accountEq b ha).symm ▸ hs ▸ Nat.le_refl _
private theorem slotDirty (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64}
    {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x :=
  ⟨i, hi, nd, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hs (Nat.le_add_right _ _)) _)⟩
private theorem frameCommit1 (b : TxSlotBundle c m sg ix p k) (i : Fin k) (nd : b.nonDup i = true) {sz : UInt64}
    (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧ ∀ key, key ≠ b.key i →
      (c.accts key = none → metaIsWritable m key = false) → (commitTx c m sg t).accts key = c.accts key :=
  ⟨fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx, fun _ hne =>
    b.commitTx_untouched_of_memStackOr rfl ((fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _)
      hsz hx).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) fun _ _ he hm =>
        hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm))))⟩
private theorem fieldWithin {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size)
    (fit : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) := MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => hv.inSpan_sub fit (Eq.mp
  (congrArg (fun g => inSpan (base + g.off) g.size _) (List.mem_singleton.mp hg)) hx)) h
private theorem keyAfter (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (ni : b.nonDup i = true)
    (nj : b.nonDup j = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := (b.slot_hdr_info_of_unchanged nj
  (b.hdr_unchanged_of_inDirtyDataSlots (fr.weaken fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsz hx) nj)).1
private theorem do_if_same {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α} {k : α → SolanaM β}
    {s t : SvmState} {r : β} (hm : PureM act) (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) :
    ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem peelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64} {k : SolanaM α}
    {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ => Core.Kernels.pubkeyIsZero p >>=
      fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) : k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
private theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (hne : j ≠ i)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := FrameAuto.slots_disjoint
  (FrameAuto.slot_data_span ni (Nat.le_trans fit (Nat.le_add_right _ _))) (FrameAuto.slot_subspan nj
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])) (Ne.symm hne) ni nj
theorem pureFunding (cfg : UInt64) : PureM (Core.Kernels.checkFundingCfg cfg) :=
  PureM.ite _ (fun _ => PureM.require _ _) (fun _ => PureM.pure _)
private instance (cfg : UInt64) : PureOp (Core.Kernels.checkFundingCfg cfg) := ⟨pureFunding cfg⟩
private theorem wSpan_inSpan {m sz o : UInt64} {n : Nat} (hv : SpanValid m sz)
    (h : o.toNat + n ≤ sz.toNat) {x : Ptr} (hx : WSpan (m + o) n x) : inSpan m sz x :=
  let hnw := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : o.toNat ≤ sz.toNat) _) hv.2)
  let hle := hnw.symm ▸ (Nat.add_assoc _ o.toNat n).symm ▸ Nat.add_le_add_left h _
  let h2 := (WSpan.iff_inSpanNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hv.2))).mp hx
  ⟨Nat.le_trans (Nat.le_add_right _ _) (hnw ▸ h2.1), Nat.lt_of_lt_of_le h2.2 hle⟩
end Helpers
/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem handleStartWindDown_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleStartWindDown at run
  step run into ⟨_, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl⟩ := StartWindDownAccs.unpack_sound bounds unpack
  svm_peel_all run
  step run into _, w, getSlot
  obtain ⟨rfl, hClock, _⟩ := clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) getSlot
  svm_peel_all run
  obtain ⟨after, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  have fit := acctFit b.tx b.mkt_some b.mkt_size
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ (b.allNonDup 0) fit
    (hClock.stack_then (fieldWithin b.mkt_spanValid (by decide) writes))
  have readPre : Market.readBytes b.mktAcct.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx b.mkt_some ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) fit
  have readClock : Market.read w (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr b.mkt_spanValid hClock (fun _ _ h => h.elim)
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ :=
    Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨b, readPre.symm ▸ ‹(Market.read b.tx.sPre (b.tx.dataPtr 0)).status = STATUS_ACTIVE›, by rwa [readPre,
    ← readClock], ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans (b.mkt_size.trans (congrArg UInt64.toNat
      market_offsets_rfl.1.symm)), readPost.trans (after.trans (by rw [readClock, ← readPre]))⟩, hUnt⟩
/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records. -/
theorem handleInitPortfolio_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleInitPortfolio at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound bounds unpack
  step run into ⟨⟩, _, checkDex
  let f : Fin 3 := 1
  have nd := b.allNonDup
  obtain ⟨rfl, _, _, _, _, _, _⟩ := b.tx.lift_checkOwnedMagic (nd 0) (by decide) checkDex
  step run into ⟨⟩, _, checkPfl
  obtain ⟨rfl, writable, old, hOld, hProg, size, hv⟩ := fresh b.tx (nd f) (by decide) checkPfl
  have hs := acctFit b.tx hOld size
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  step run into ⟨⟩, s0, zero
  step run into ⟨⟩, s1, magic
  step run into ⟨⟩, s2, dex
  obtain ⟨_, _, _, _, z8, _, z32, z64, zKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) zero
  have hzHdr : PortfolioHeader.read s0 (b.tx.dataPtr f.val) = zeroHeader := by
    unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
    simp (discharger := decide) only [z8, z32, z64, zKey]
    rfl
  obtain ⟨m1, w1⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh magic
  have dd := b.tx.data_disj_keyPtr (nd f) (nd 0) (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m2, w2⟩ := PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd.1 dd.2 dex
  have od := b.tx.data_disj_keyPtr (nd f) (nd 2) (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m3, w3⟩ := PortfolioHeader.read_after_copy_owner _ _ _ _ hh od.1 od.2 run
  have a1 := (zeroWords_memStackOr_span hv (by decide) zero).trans_same (fieldWithin hv (by decide) w1)
  have a2 := a1.trans_same (fieldWithin hv (by decide) w2)
  rw [m2, m1, hzHdr, keyAfter b.tx (nd f) (nd 0) hs a1, keyAfter b.tx (nd f) (nd 2) hs a2] at m3
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx f (nd f) hs (a2.trans_same (fieldWithin hv (by decide) w3))
  obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame (nd f) hOld
    (Nat.le_of_eq (size.trans (by decide)).symm) writable
  have fH := ((fieldWithin hh (by decide) w1).trans_same (fieldWithin hh (by decide) w2)).trans_same
    (fieldWithin hh (by decide) w3)
  refine ⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hProg,
    hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), hdr.trans m3, fun j hj => ?_⟩, hUnt⟩
  have hm := (by decide : ∀ j < 8, (UInt64.ofNat j * 104).toNat = j * 104) j hj
  have fit (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ 104) : (144 + (UInt64.ofNat j * 104 + o)).toNat + w ≤ 976 := by
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have ha := u64_add_toNat_noWrap (a := UInt64.ofNat j * 104) (b := o) (by omega)
    rw [u64_add_toNat_noWrap (a := 144) (b := UInt64.ofNat j * 104 + o) (by omega), ha, hm, h144]
    omega
  refine (slots j hj).trans ((Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr (by rwa
    [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) fH (fun _ hS hH => not_inSpan_of_spansDisjoint
      (portfolioLayout.hdr_disj_slot arr (by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) hS hH)).trans ?_)
  change Leg.read s0 (b.tx.dataPtr f.val + 144 + UInt64.ofNat j * 104) = zeroLeg
  unfold Leg.read zeroLeg Leg.readBytes
  simp (discharger := decide) only [UInt64.add_assoc, fun o hf => z8 (144 + (UInt64.ofNat j * 104 + o)) (fit o 1 hf),
    fun o hf => z64 (144 + (UInt64.ofNat j * 104 + o)) (fit o 8 hf), fun o hf =>
      zKey (144 + (UInt64.ofNat j * 104 + o)) (fit o 32 hf)]
  rfl
/-- Op 22 preserves every other header field and every leg. -/
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleSetPortfolioMatcher at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  have nd0 := b.allNonDup 0
  step run into ⟨⟩, _, chkW
  obtain ⟨writable, rfl⟩ := b.tx.lift_checkWritable nd0 chkW
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, old, hold, hProg, size, _, hv⟩ := b.tx.lift_checkOwnedMagic nd0 (by decide) chkM
  step run into ⟨⟩, _, chkO
  obtain ⟨auth, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp chkO
  have sz := acctFit b.tx hold size
  have readPre : PortfolioHeader.readBytes old.data = PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hold ▸ PortfolioHeader.readBytes_eq_read_pre b.tx nd0 (Nat.le_trans (by decide) sz)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  step run into count, _, getCount
  obtain ⟨hc, rfl⟩ := (rawLoadU64_ok_iff ..).mp (getCount : rawLoadU64 ACC_MEM_LO b.tx.sPre = _)
  have countLen : count.toNat = metas.length := by
    rw [hc, b.tx.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hh : SpanValid (b.tx.dataPtr 0) PortfolioHeader.size :=
    portfolioLayout.hdr_spanValid (portfolioLayout.frame_of_spanValid hv)
  suffices res : PortfolioHeader.read t (b.tx.dataPtr 0) = {PortfolioHeader.readBytes old.data with
      matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
      StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t by
    obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ nd0 sz (fieldWithin hv (by decide) res.2)
    obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame nd0 hold
      (Nat.le_of_eq (size.trans (by decide)).symm) writable
    exact ⟨b, old, hold, readPre ▸ auth.trans hk1, b.owner_signer, a, ha, hOwn.trans hProg, hSz.trans (size.trans
      (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), ar.trans res.1, legs.trans ((accountEq b.tx hold ▸
        (portfolioLayout.readBytes_pre b.tx nd0 sz).2.2) ▸ portfolioLayout.slotList_after_header_write
        (portfolioLayout.frame_of_spanValid hv) (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) res.2), hUnt⟩
  split at run
  · rename_i bindMatcher
    have h3 : 3 ≤ metas.length := countLen ▸ UInt64.le_iff_toNat_le.mp bindMatcher
    let bx := mkCanonBundle (progId := p) bounds h3
    step run into _, _, cursor
    change AccountView.nextCursor (bx.slotPtr 1) bx.sPre = .ok _ _ at cursor
    rw [bx.nextCursor_at (i := 1) (by omega)] at cursor
    cases cursor
    step run into nd, _, chk
    obtain ⟨rfl, rfl⟩ := (isNonDupAcc_ok_iff ..).mp chk
    obtain ⟨nonDup, run⟩ := Verify.bind_require_ok run
    have ndj := (lift_requireNonDup_canon bounds h3 2
      (progId := p) ((requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mpr ⟨beq_iff_eq.mp nonDup, rfl⟩)).2
    have ndf : bx.nonDup 0 = true := congrArg (!·) (b.tx.hNonDup 0 nd0)
    obtain ⟨disj, nw⟩ := bx.data_disj_keyPtr ndf ndj
      (off := PortfolioHeader.matcherCtxOff) (Nat.le_trans (by decide) sz)
    obtain ⟨readPost, writes⟩ := PortfolioHeader.read_after_copy_matcherCtx _ _ _ _ hh disj nw run
    have hK2 : readPubkey bx.sPre (AccountView.keyPtr (bx.slotPtr (2 : Fin 3).val)) =
        (metas[2]?.map TxAccMeta.key).getD Pubkey.zero := (bx.lift_read_keyPtr ndj).trans
      (by simp [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (show 2 < metas.length by omega)])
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
/-- Op 16 requires a wind-down market with no OI, raw basis or active legs. -/
theorem handleResolveMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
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
              insFronted := 0 }) := by
  unfold handleResolveMarket at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  have ⟨ni, nj⟩ := (⟨b.allNonDup 0, b.allNonDup 1⟩ : _ ∧ _)
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, _, sd, _, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, m, hm, _, sm, _, vm⟩ := b.tx.lift_checkOwnedMagic nj (by decide) chkM
  have dp : Dex.readBytes d.data = Dex.read b.tx.sPre b.dexData :=
    accountEq b.tx (i := ⟨0, by decide⟩) hd ▸ Dex.readBytes_eq_read_pre b.tx ni (acctFit b.tx hd sd)
  have mp : Market.readBytes m.data = Market.read b.tx.sPre b.mktData :=
    accountEq b.tx (i := ⟨1, by decide⟩) hm ▸ Market.readBytes_eq_read_pre b.tx nj (acctFit b.tx hm sm)
  step run into ⟨⟩, _, chkKey
  obtain ⟨mdl, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp chkKey
  iterate 4 svm_peel_step run
  obtain ⟨⟨⟨⟨hl, hs⟩, hrl⟩, hrs⟩, hal⟩ := ‹(((b.tx.sPre.readU64 (AccountView.dataPtr (b.tx.slotPtr 1) +
    Market.oiLongOff) = 0 ∧ _) ∧ _) ∧ _) ∧ _›
  svm_symexec run 4
  have vmM : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  have beforeSweep : MemStackOr b.tx.sPre s₄ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) :=
    by svm_frame_close
  have minEq (x y : UInt64) : (if x < y then x else y) = min x y := by
    by_cases h1 : x < y
    · simp [UInt64.min_def, h1, UInt64.le_of_lt h1]
    · by_cases h2 : x ≤ y
      · simp [UInt64.min_def, UInt64.le_antisymm h2 (UInt64.not_lt.mp h1)]
      · simp [UInt64.min_def, h1, h2]
  have upd : Market.read s₄ b.mktData = { Market.readBytes m.data with
      resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
      resolvedDen := (Market.readBytes m.data).totalPosPnl, status := STATUS_RESOLVED, insFronted := 0 } := by
    rw [mp, ← minEq, show b.mktData = AccountView.dataPtr (b.tx.slotPtr 1) from rfl]
    svm_struct_update
  change _ = readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 0)) at mdl
  refine ⟨b, d, m, hd, hm, mp ▸ mdl.trans (b.tx.lift_read_keyPtr (i := (0 : Fin 2)) ni),
    mp ▸ ‹(Market.read b.tx.sPre b.mktData).status = STATUS_WINDDOWN›,
    mp ▸ hl, mp ▸ hs, mp ▸ hrl, mp ▸ hrs, mp ▸ hal, fun hPnl => ?_⟩
  have ht : t = s₄ := by
    have hg : (Market.read s₄ (AccountView.dataPtr (b.tx.slotPtr 1))).totalPosPnl ≠ 0 :=
      (upd ▸ hPnl : (Market.read s₄ b.mktData).totalPosPnl ≠ 0)
    unfold Core.Kernels.sweepResolvedDust at run
    step run into _, _, hv
    obtain ⟨rfl, rfl⟩ := (Market.get_totalPosPnl_ok_iff _ _ _ _).mp hv
    simpa only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte, pure_ok_iff, true_and] using run
  subst t
  have frame := beforeSweep.weaken fun _ hx => slotDirty b.tx nj (List.mem_singleton_self _) (acctFit b.tx hm sm) hx
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl frame ni hd (sd ▸ Nat.le_refl _) b.dex_writable
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl frame nj hm (sm ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨d', m', hd', hm', dRead.trans ((Dex.read_eq_of_memStackOr vd beforeSweep (fun _ hx hy =>
    not_inSpan_of_spansDisjoint (b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) ni nj (acctFit b.tx hd sd)
      (acctFit b.tx hm sm)) hy hx)).trans dp.symm), mRead.trans upd⟩
/-- Op 4 accepts updates only from the market's stored oracle signer. -/
theorem handleUpdateOracle_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          let oldPrice := before.markPrice
          let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
          let limit := if c.slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
            then before.maxMoveBps >>> 1 else before.maxMoveBps
          0 < price ∧ price ≤ MAX_PRICE ∧ (¬ (before.oiLong = 0 ∧ before.oiShort = 0 ∧
              before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) →
            distance.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat) := by
  unfold handleUpdateOracle at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  iterate 3 svm_peel_step run
  step run into ⟨⟩, _, owned
  obtain ⟨rfl, old, hOld, _, size, _, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  step run into _, _, hSt
  obtain ⟨rfl, rfl⟩ := (Market.get_status_ok_iff _ _ _ _).mp hSt
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hOld size)
  step run into ⟨⟩, _, req
  obtain ⟨auth, rfl⟩ := (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp req
  step run into _, s, getSlot
  obtain ⟨rfl, fr, hSpClk⟩ := clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) getSlot
  svm_peel_all run
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  obtain ⟨pPos, pMax⟩ := ‹s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) > 0 ∧
    s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) ≤ MAX_PRICE›
  refine ⟨b, old, hOld, pre ▸ auth.trans hk1, (b.tx.slot_info (b.allNonDup 1)).2.2.2.2.2.2.2.1.mp
    ‹b.tx.sPre.readU8 (b.tx.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0›, pre ▸ beq_iff_eq.mp hAct, pre ▸ same ▸
    (‹s.readU64 (AccountView.dataPtr (b.tx.slotPtr 0) + Market.lastOracleSlotOff) < b.tx.sPre.slot› :
      (Market.read s (b.tx.dataPtr 0)).lastOracleSlot < b.tx.sPre.slot), s, fr, pPos, pMax, fun loaded => ?_⟩
  rw [pre, ← same, show b.tx.dataPtr 0 = AccountView.dataPtr (b.tx.slotPtr 0) from rfl] at loaded ⊢
  rw [ite_eq_right fun hc => absurd (by
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
    exact hc) loaded] at run
  svm_peel_all run
  step run into q, _, computed
  svm_peel_step run
  obtain ⟨_, qValue, _, _⟩ := MathAuto.mulDiv64_lift (hSpClk ▸ (by decide : 8 ≤ (STACK_MEM_HI - 40).toNat)) computed
  exact qValue ▸ UInt64.le_iff_toNat_le.mp (‹_› : (_ ≤ q))
private theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j) (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : (do
      zeroWordsRun (b.dataPtr i.val) (size >>> 3)
      PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED
      let funds ← AccountView.lamports (b.slotPtr i.val)
      let destFunds ← AccountView.lamports (b.slotPtr j.val)
      AccountView.setLamports (b.slotPtr j.val) (← checkedAdd64 destFunds funds)
      AccountView.setLamports (b.slotPtr i.val) 0) b.sPre = .ok () t) :
    ∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts destKey = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (c.acctOrEmpty (b.key i)).lamports.toNat + (c.acctOrEmpty destKey).lamports.toNat := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  step run into ⟨⟩, s0, hzero
  step run into ⟨⟩, s1, hmagic
  obtain ⟨_, w1⟩ := storeU32_at_spec hv fit (hmagic : storeU32 (b.dataPtr i.val) 0 MAGIC_CLOSED s0 = .ok () s1)
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have frame := ((zeroWords_memStackOr_span hv hDiv hzero).trans_same (fieldWithin hv fit w1)).weaken
    fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsize hx
  have readLam {n : Fin k} (nd : b.nonDup n = true) : s1.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) =
      (b.acct n).lamports := ((b.hdr_unchanged_of_inDirtyDataSlots frame nd).readU64 (hSpan nd)
    (by decide)).symm.trans (b.slot_info nd).2.2.2.2.2.1
  svm_symexec run
  subst hkj
  refine ⟨_, _, commitTx_writable_at_slot c metas sg t wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i ni),
    commitTx_writable_at_slot c metas sg t wj (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nj), hs1₂ ▸
      SvmState.readU64_writeU64_same _ _ _, by
        change (t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset)).toNat = _
        rw [hs1₂, readU64_writeU64_disjoint_span s1₁ _ _ 0 ((hSpan ni).field_noWrap (by decide)).2.1
          ((hSpan nj).field_noWrap (by decide)).2.1 (by svm_disj), hs1₁, SvmState.readU64_writeU64_same,
          MathAuto.toNat_add_eq ‹_›, readLam ni, readLam nj, Nat.add_comm]
        rfl⟩
/-- Op 19 requires a signing authority and a distinct writable destination. -/
theorem handleCloseAccount_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) := by
  unfold handleCloseAccount at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  iterate 3 svm_peel_step run
  step run into ⟨⟩, _, hNeRun
  obtain ⟨hNe, rfl⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp hNeRun
  svm_peel_all run
  have distinct : b.accKey ≠ b.destKey := fun h => hNe ((b.tx.lift_read_keyPtr ni).trans
    (h.trans (b.dest_canon_key.symm.trans (b.tx.lift_read_keyPtr nj).symm)))
  have hle : (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat ≤
      (b.tx.acct ⟨0, by decide⟩).data.size := (b.tx.slot_info ni).2.2.2.2.2.2.1 ▸ Nat.mod_le _ _
  have hne : (0 : Fin 3) ≠ b.destCanon := fun h => distinct ((congrArg b.tx.key h).trans b.dest_canon_key)
  refine ⟨b, (b.tx.slot_info na).2.2.2.2.2.2.2.1.mp ‹_›, distinct, ?_⟩
  split at run
  · rename_i isPfl
    svm_peel_step run
    have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size := ‹_›
    step run into ⟨⟩, _, auth
    obtain ⟨owner, rfl⟩ := (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp auth
    svm_peel_all run
    step run into ⟨⟩, _, fl
    rw [(Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).1] at run
    have rPfl := PortfolioHeader.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
    exact ⟨closeTail b.tx ni nj hne ((b.tx.slot_info ni).2.2.2.2.2.2.2.2.1.mp ‹_›) ((b.tx.slot_info
      nj).2.2.2.2.2.2.2.2.1.mp ‹_›) sz (sz ▸ hle) (by decide) b.dest_canon_key (bind_pure_ok run), Or.inl
      ⟨(congrArg PortfolioHeader.magic rPfl).trans (beq_iff_eq.mp isPfl), (congrArg PortfolioHeader.owner rPfl).trans
        (owner.trans (b.tx.lift_read_keyPtr (i := ⟨1, by decide⟩) na))⟩⟩
  · split at run
    · rename_i isMkt
      obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
      have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size := beq_iff_eq.mp szEq
      step run into _, _, hStM
      obtain ⟨rfl, rfl⟩ := (Market.get_status_ok_iff _ _ _ _).mp hStM
      obtain ⟨stRes, run⟩ := Verify.bind_require_ok run
      svm_peel_all run
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp (‹_› : (Pure.pure (Market.size >>> 3) : SolanaM UInt64) b.tx.sPre = _)
      have rMkt := Market.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
      exact ⟨closeTail b.tx ni nj hne ((b.tx.slot_info ni).2.2.2.2.2.2.2.2.1.mp ‹_›) ((b.tx.slot_info
        nj).2.2.2.2.2.2.2.2.1.mp ‹_›) sz (sz ▸ hle) (by decide) b.dest_canon_key run, Or.inr ⟨(congrArg Market.magic
        rMkt).trans (beq_iff_eq.mp isMkt), (congrArg Market.status rMkt).trans (beq_iff_eq.mp stRes)⟩⟩
    · cases run
private theorem genesisRecord {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size) (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32) (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) :
    Dex.read t base = { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze
      quoteMint := readPubkey s mint, vaultPda := readPubkey s vault, nextMarketId := 1 } ∧
      MemStackOr s t (inSpan base Dex.size) := by
  step run into ⟨⟩, s0, zero
  have hz := Dex.zeroInit base hv (by simpa [zeroWordsRun] using zero)
  svm_symexec run 4
  have f4 : MemStackOr s s0₄ (inSpan base Dex.size) :=
    MemStackOr.trans_same (fun _ hx => hz.2.1 _ (fun hi => hx (Or.inr hi))) (by svm_frame_close)
  have u4 : Dex.read s0₄ base = { Dex.read s0 base with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze } := by svm_struct_update
  step run into ⟨⟩, s5, cMint
  obtain ⟨rm, wm⟩ := Dex.read_after_copy_quoteMint _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dm)
    (Nat.le_of_lt hm.2) cMint
  have f5 := f4.trans_same (fieldWithin hv (by decide) wm)
  step run into ⟨⟩, s6, cVault
  obtain ⟨rv, wv⟩ := Dex.read_after_copy_vaultPda _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dv)
    (Nat.le_of_lt hvault.2) cVault
  rw [Dex.set_nextMarketId_read _ _ hv run, rv, readPubkey_eq_of_memStackOr_span hvault (spansDisjoint_symm dv) f5,
    rm, readPubkey_eq_of_memStackOr_span hm (spansDisjoint_symm dm) f4, u4, hz.1]
  exact ⟨rfl, (f5.trans_same (fieldWithin hv (by decide) wv)).trans_same (Dex.set_nextMarketId_memStackOr_struct
    _ _ _ _ hv run)⟩
/-- A successful initialization installs the full genesis record after the vault CPIs. -/
theorem handleInitDex_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ (start : {s : SvmState // s = b.tx.sPre}) (bump decimals freeze : UInt8),
        Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey start.val (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start.val (AccountView.keyPtr b.vaultPdaPtr) } ∧ Conserved (Dex.read t b.dexData) := by
  unfold handleInitDex at run
  step run into ⟨_, _, _, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds unpack
  have nd := b.allNonDup
  svm_peel_step run
  step run into ⟨⟩, _, sign
  obtain ⟨signer, rfl⟩ := b.tx.lift_checkSigner (nd 1) sign
  iterate 2 svm_peel_step run
  step run into ⟨⟩, _, check
  obtain ⟨rfl, _, old, hOld, _, size, hv⟩ := fresh b.tx (nd 0) (by decide) check
  step run into ⟨⟩, sTok, chkTok
  have ⟨hTokId, hTokS⟩ : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId ∧ sTok = b.tx.sPre := by
    simp only [Core.Kernels.checkTokenProg, accKey, readPubkey, splTokenProgId, bind_ok_iff, loadU64_ok_iff,
      require_ok_iff, u64_add_0, beq_iff_eq, SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3] at chkTok ⊢
    rcases chkTok with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨h0, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨h1, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨h2, rfl⟩, _, _, ⟨rfl, rfl⟩, h3, rfl⟩
    exact ⟨by simp [h0, h1, h2, h3], rfl⟩
  subst hTokS
  step run into ⟨⟩, sSys, chkSys
  obtain ⟨hSysId, rfl⟩ := (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp chkSys
  iterate 3 (obtain ⟨_, _, run⟩ := Verify.bind_pureM_ok (PureM.loadU8 _ _) run)
  obtain ⟨rent, _, run⟩ := Verify.bind_pureM_ok (PureM.loadU64 _ _) run
  obtain ⟨rentGuard, run⟩ := Verify.bind_require_ok run
  have rentMin : (2_039_280 : UInt64) ≤ rent := of_decide_eq_true ((Bool.and_eq_true _ _).mp rentGuard).2
  obtain ⟨_, run⟩ := Verify.bind_pureM_unit_ok (PureM.requireKeyEq _ _ _) run
  iterate 6 (first
    | (obtain ⟨_, _, run⟩ := Verify.bind_pureM_ok (PureM.dataLen _) run)
    | (obtain ⟨_, _, run⟩ := Verify.bind_pureM_ok (PureM.loadU8 _ _) run)
    | (obtain ⟨_, run⟩ := Verify.bind_require_ok run))
  obtain ⟨sf, freezeCheck, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain rfl : sf = b.tx.sPre := by
    split at freezeCheck
    · exact ((require_ok_iff ..).mp freezeCheck).2
    · exact ((pure_ok_iff ..).mp freezeCheck).2
  step run into beforeLamports, _, lam
  obtain ⟨lamEq, rfl⟩ := (rawLoadU64_ok_iff (b.tx.slotPtr 3 + ABI.accLamportsOffset) _ _ _).mp lam
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  step run into ⟨⟩, sAlloc, hAlloc
  step run into ⟨⟩, sAssign, hAssign
  step run into ⟨⟩, sGen, hInit3
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave p
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + 40) 213 x
  have hNats : (40 : UInt64).toNat = 40 ∧ (213 : UInt64).toNat = 213 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 ∧ STACK_MEM_HI.toNat = 0x300000000 ∧
      ABI.accKeyOffset.toNat = 8 ∧ (32 : UInt64).toNat = 32 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have sBnd (k : Fin 6) : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr k.val).toNat ∧ (b.tx.slotPtr k.val).toNat + 253 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.tx.slotPtr k.val)).toNat ∧
      (AccountView.keyPtr (b.tx.slotPtr k.val)).toNat + 32 < 2 ^ 64 := by
    have := b.tx.slot_info (nd k)
    have := hNats
    have : (AccountView.keyPtr (b.tx.slotPtr k.val)).toNat = (b.tx.slotPtr k.val).toNat + 8 :=
      (u64_add_toNat_noWrap (by omega) : (b.tx.slotPtr k.val + ABI.accKeyOffset).toNat = _).trans
        (by rw [hNats.2.2.2.2.2.2.1])
    exact ⟨by omega, by omega, by omega, by omega⟩
  have addNat {k : Nat} (hk : k < 6) {off : Ptr} (ho : off.toNat ≤ 253) :
      (b.tx.slotPtr k + off).toNat = (b.tx.slotPtr k).toNat + off.toNat :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left ho _) (sBnd ⟨k, hk⟩).2.1)
  have ws (k : Fin 6) (off w : UInt64) (fit : off.toNat + w.toNat ≤ 253) : FrameAuto.WithinSlot b.tx k
      (b.tx.slotPtr k.val + off) w := FrameAuto.slot_subspan (nd k) (by
    simp only [FrameAuto.slotSize, hNats]
    omega)
  have slotDisj {k j : Fin 6} {off w : Ptr} (ho : 40 ≤ off.toNat) (hw : off.toNat + w.toNat ≤ 253) {x : Ptr}
      (hxk : inSpan (AccountView.keyPtr (b.tx.slotPtr j.val)) 32 x) (hxw : inSpan (b.tx.slotPtr k.val + off) w x) :
      False := by
    by_cases h : j = k
    · subst h
      have := addNat j.isLt (by decide : ABI.accKeyOffset.toNat ≤ 253)
      have := addNat j.isLt (by omega : off.toNat ≤ 253)
      unfold AccountView.keyPtr inSpan at hxk hxw
      omega
    · exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint (ws j ABI.accKeyOffset 32 (by decide))
        (ws k off w (by omega)) h (nd j) (nd k)) hxw hxk
  have keyPres {u} (hMem : MemStackOr b.tx.sPre u W) (j : Fin 6) : readPubkey u
      (AccountView.keyPtr (b.tx.slotPtr j.val)) = b.tx.key j := (hMem.readPubkey_disjoint (b.tx.keyPtr_spanValid
    (nd j)) fun _ hxk hx => hx.elim (slotDisj (k := 1) (by decide) (by decide) hxk)
      (slotDisj (k := 3) (by decide) (by decide) hxk)).trans (b.tx.lift_read_keyPtr (nd j))
  have toW3 (off w : UInt64) (fit : 40 ≤ off.toNat ∧ off.toNat + w.toNat ≤ 253) {x : UInt64}
      (hx : inSpan (b.tx.slotPtr 3 + off) w x) : W x := Or.inr (by
    have := addNat (k := 3) (by decide) (by decide : (40 : UInt64).toNat ≤ 253)
    have := addNat (k := 3) (by decide) (by omega : off.toNat ≤ 253)
    unfold inSpan at hx ⊢
    omega)
  have ⟨b0, b1, b2, b3, b4, b5⟩ := (⟨sBnd 0, sBnd 1, sBnd 2, sBnd 3, sBnd 4, sBnd 5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨hMem1, hH1, hSp1⟩ : MemStackOr b.tx.sPre sTop W ∧ sTop.cpiHandler = defaultCpiHandler ∧
      (STACK_MEM_HI.toNat - 200 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat) := by
    split at topup
    · obtain ⟨hSp1, hH1, -, -, -, -, -, -, -, -, -, hM⟩ := systemTransfer_ok hPol rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) b5.1 (by omega) hSysId b1.1 (by omega) b3.1
        (by omega) (FrameAuto.slots_disjoint (ws 1 ABI.accLamportsOffset 8 (by decide))
          (ws 3 ABI.accLamportsOffset 8 (by decide)) (by decide) (nd 1) (nd 3)) topup
      rw [hSp1, show b.tx.sPre.stackSp = STACK_MEM_HI from rfl]
      exact ⟨hM.weaken fun _ hx => hx.elim Or.inl (toW3 ABI.accLamportsOffset 8 (by decide)), hH1, by decide, by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      rw [show b.tx.sPre.stackSp.toNat = STACK_MEM_HI.toNat from rfl]
      exact ⟨MemStackOr.refl _ _, rfl, by decide, by decide⟩
  obtain ⟨hSp2, -, hH2, -, -, -, -, -, -, -, -, hMem2⟩ := systemAllocateSigned_memStackOr hPol hH1 (by omega) hSp1.2
    b5.1 (by omega) ((keyPres hMem1 5).trans ((b.tx.lift_read_keyPtr (nd 5)).symm.trans hSysId)) b3.1 (by omega)
    b0.2.2.1 b0.2.2.2 hAlloc
  have hMem2' := hMem1.trans_same (hMem2.weaken fun _ hx =>
    hx.elim (toW3 ABI.accDataLenOffset 8 (by decide)) (toW3 ABI.accDataOffset 165 (by decide)))
  have hSp2v : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [hSp2, u64_sub_toNat_noWrap (by omega), hNats.2.2.2.1]
  obtain ⟨hSp3, -, hH3, -, -, -, hMem3⟩ := systemAssignSigned_memStackOr hPol (hH2.trans hH1) (by omega) (by omega)
    b5.1 (by omega) ((keyPres hMem2' 5).trans ((b.tx.lift_read_keyPtr (nd 5)).symm.trans hSysId)) b3.1 (by omega)
    (newOwnerKeyPtr := AccountView.keyPtr (b.tx.slotPtr 4)) (keySeedPtr := AccountView.keyPtr (b.tx.slotPtr 0))
    b4.2.2.1 b4.2.2.2 b0.2.2.1 b0.2.2.2 hAssign
  have hMem3' := hMem2'.trans_same (hMem3.weaken fun _ => toW3 ABI.accOwnerOffset 32 (by decide))
  have hSp3v : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [hSp3, u64_sub_toNat_noWrap (by omega), hNats.2.2.2.2.1]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, hMem4⟩ := tokenInitializeAccount3_memStackOr hPol (hH3.trans
    (hH2.trans hH1)) (by omega) (by omega) b4.1 (by omega) ((keyPres hMem3' 4).trans
      ((b.tx.lift_read_keyPtr (nd 4)).symm.trans hTokId)) b3.1 (by omega) b2.1 (by omega) (ownerKeyPtr :=
    AccountView.keyPtr (b.tx.slotPtr 3)) b3.2.2.1 b3.2.2.2 hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, _⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) run
  have hGen := hMem3'.trans_same (hMem4.weaken fun _ => toW3 ABI.accDataOffset 165 (by decide))
  rw [(keyPres hGen 2).trans (b.tx.lift_read_keyPtr (nd 2)).symm, (keyPres hGen 3).trans (b.tx.lift_read_keyPtr
    (nd 3)).symm, show b.tx.slotPtr ((2 : Fin 6) : Nat) = b.tx.slotPtr 2 from rfl, show b.tx.slotPtr
    ((3 : Fin 6) : Nat) = b.tx.slotPtr 3 from rfl, show b.tx.dataPtr (0 : Fin 6).val = b.dexData from rfl] at readback
  refine ⟨b, signer, fun hz => ⟨_, sTop, rentMin, ?_⟩, ⟨b.tx.sPre, rfl⟩, _, _, _, readback,
    (congrArg Conserved readback).mpr (rfl : (0 : Nat) = 0)⟩
  rw [lamEq.trans ((b.tx.slot_info (nd 3)).2.2.2.2.2.1.trans hz)] at topup
  change CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) rent b.tx.sPre = .ok () sTop
  simpa only [UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin, ↓reduceIte, UInt64.sub_zero]
    using topup
private def mktFields (m : Market) := (m.magic, m.status, m.adlLong, m.kLong)
private theorem mktOptCopy {mData off src : Ptr} {c : Prop} [Decidable c] {s₀ s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (prev : MemStackOr s₀ s (inSpan mData Market.size) ∧ mktFields (Market.read s mData) = (MAGIC_MARKET,
      STATUS_ACTIVE, ADL_ONE, K_ZERO)) (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    MemStackOr s₀ t (inSpan mData Market.size) ∧ mktFields (Market.read t mData) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  split at h
  · have fr := (PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h).weaken fun _ => vm.inSpan_sub fit
    refine ⟨prev.1.trans_same fr, Eq.trans ?_ prev.2⟩
    simp only [mktFields, Prod.mk.injEq]
    rcases hb with rfl | rfl | rfl
    · svm_pres_close
    · svm_pres_close
    · svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ prev
/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market. -/
theorem handleCreateMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ old, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read t b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read t b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read t b.dexData) ↔ Conserved d) ∧
        (Market.read t b.mktData).magic = MAGIC_MARKET ∧ (Market.read t b.mktData).status = STATUS_ACTIVE ∧
        (Market.read t b.mktData).adlLong = ADL_ONE ∧ (Market.read t b.mktData).kLong = K_ZERO := by
  unfold handleCreateMarket at run
  step run into ⟨_, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  iterate 2 svm_peel_step run
  have nd := b.allNonDup
  step run into ⟨⟩, _, checkD
  obtain ⟨rfl, oldD, hD, _, szD, _, vd⟩ := b.tx.lift_checkOwnedMagic (nd 0) (by decide) checkD
  step run into ⟨⟩, _, checkM
  obtain ⟨rfl, _, aM, hM, _, szM, vm⟩ := fresh b.tx (nd 1) (by decide) checkM
  step run into ⟨⟩, _, matchMint
  obtain ⟨_, rfl⟩ := (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp matchMint
  svm_peel_all run
  obtain ⟨fCfg, run⟩ := do_if_same (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := do_if_same (PureM.loadU16 _ _) run
  dsimp (config := { zeta := false }) only at run
  svm_peel_all run
  replace run := peelFeeGuard run
  svm_peel_all run
  step run into _, mid, mul
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  step run into _, sId, getId
  obtain ⟨rfl, hMid⟩ := (Dex.get_nextMarketId_ok_iff _ _ _ _).mp getId
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  step run into ⟨⟩, u, setId
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have dFit := acctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (accountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  rw [show (Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0))).nextMarketId = (Dex.read mid b.dexData).nextMarketId
    from rfl, show UInt64.toNat 1 = 1 from rfl, readStable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with nextMarketId :=
      (Dex.readBytes oldD.data).nextMarketId + 1} := (Dex.set_nextMarketId_read _ _ vd setId).trans
    (congrArg (fun d => {d with nextMarketId := d.nextMarketId + 1}) readStable)
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  step run into ⟨⟩, s0, hZero
  obtain ⟨w0, hSp0, _⟩ := zeroInit_all_zero_fields _ _ vm1 (by decide) hZero
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  step run into clk, sC, hClk
  obtain ⟨_, fClk, hSpClk⟩ := clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)) hClk
  svm_symexec run 13
  have eqC := Market.read_eq_of_memStackOr vm1 fClk (fun _ _ h => h.elim)
  have fCHi : MemStackOr sC sC₁₃ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1) + 88) 216) := by svm_frame_close
  have p13 : mktFields (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) = (MAGIC_MARKET, STATUS_ACTIVE,
      ADL_ONE, K_ZERO) := by
    simp only [mktFields, Market.read, Prod.mk.injEq]
    exact ⟨(readU32_of_unch (vm1.field_noWrap (by decide)).2.1 (fCHi.accMemUnchanged (vm1.subspan
      (off := Market.magicOff) (subSz := 4) (by decide)) fun _ hx hy => not_inSpan_of_spansDisjoint
        (FrameAuto.fields_disjoint vm1 (by decide) (by decide) (Or.inl (by decide))) hy hx)).trans
      ((congrArg Market.magic eqC).trans (readU32_of_written hs0₁ (vm1.field_noWrap (by decide)).2.1
        (by svm_frame_close))), (fCHi.readU8_disjoint (vm1.subspan (off := Market.statusOff) (subSz := 1)
      (by decide)) fun _ hx hy => not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint vm1 (by decide)
        (by decide) (Or.inl (by decide))) hy hx).trans ((congrArg Market.status eqC).trans (readU8_of_written
      hs0₂ (by svm_frame_close))), readU64_of_written hsC₉ (vm1.field_noWrap (by decide)).2.1
      (by svm_frame_close), readU64_of_written hsC₁₁ (vm1.field_noWrap (by decide)).2.1 (by svm_frame_close)⟩
  have fH := (((fieldWithin vm1 (by decide) w0).trans_same ((‹SymFrame _ s0 s0₇›.to_memStackOr (hSp0 ▸ hSp ▸
    hMul.2.2.1.2)).weaken fun _ h => Or.elim h (Or.elim · (Or.elim · (Or.elim · (Or.elim · (Or.elim · (wSpan_inSpan
      vm1 (by decide)) (wSpan_inSpan vm1 (by decide))) (wSpan_inSpan vm1 (by decide))) (wSpan_inSpan vm1
      (by decide))) (wSpan_inSpan vm1 (by decide))) (wSpan_inSpan vm1 (by decide))) (wSpan_inSpan vm1
      (by decide)))).trans_same (fClk.weaken fun _ h => h.elim)).trans_same (fCHi.weaken fun _ => vm1.inSpan_sub
    (by decide))
  dsimp only [Market.copy_rewardRecipient, Market.copy_insuranceAuth, Market.copy_bufferAuth] at run
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := mktOptCopy vm1 (by decide) (Or.inl rfl) ⟨fH, p13⟩ h1
  step run into ⟨⟩, u2, h2
  obtain ⟨rf, wf⟩ := Market.read_after_set_fundingCfg _ _ _ _ vm1 h2
  step run into ⟨⟩, uPrem, hPrem
  obtain ⟨rp, wp⟩ := Market.read_after_set_premiumEwma _ _ _ _ vm1 hPrem
  have framed := (p1.1.trans_same (fieldWithin vm1 (by decide) wf)).trans_same (fieldWithin vm1 (by decide) wp)
  have fields := (congrArg mktFields rp).trans ((congrArg mktFields rf).trans p1.2)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨fr, initOk⟩ := mktOptCopy vm1 (by decide) (Or.inr (Or.inr rfl)) (mktOptCopy vm1 (by decide) (Or.inr
    (Or.inl rfl)) ⟨framed, fields⟩ h3) run
  simp only [mktFields, Prod.mk.injEq] at initOk
  have hDexT := (Dex.read_eq_of_memStackOr vd fr (fun _ hx hy => not_inSpan_of_spansDisjoint (b.tx.lift_disj_data
    (by decide : (0 : Fin 4) ≠ 1) (nd 0) (nd 1) dFit (acctFit b.tx hM szM)) hy hx)).trans updated
  exact ⟨b, oldD, hD, hDexT, hDexT ▸ inc, hDexT ▸ Iff.rfl, initOk.1, initOk.2.1, initOk.2.2.1, initOk.2.2.2⟩
end Percolator.Verify.TypedSimpleSpecs
