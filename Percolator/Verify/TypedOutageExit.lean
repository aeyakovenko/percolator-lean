/-
  Percolator.Verify.TypedOutageExit -- constructive outage exit as chain-level `ProgramAgaveTrace`s
  over the compiled `Core.dispatch`: StartWindDown -> ClearDeadLeg -> ResolveMarket -> Withdraw,
  StartWindDown -> ResolveMarket -> ClaimResolved -> Withdraw, and a two-portfolio 5-step exit.
-/
import Percolator.Verify.TypedWindDownTrace
import LeanSVM.Verify.TxForward
namespace Percolator.Verify.TypedOutageExit
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify ChainLiveness TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto TypedWindDownAndLiveness
open TypedWindDownTrace
private abbrev dexOf (a : ChainAcct) := Dex.readBytes a.data
private abbrev marketOf (a : ChainAcct) := Market.readBytes a.data
private abbrev headerOf (a : ChainAcct) := PortfolioHeader.readBytes a.data
private abbrev legOf (a : ChainAcct) (index : Nat) := portfolioLayout.readSlotBytes a.data index
theorem parse7_exists {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7) (hnd : ∀ i, b.nonDup i = true) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts b.sPre = .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3,
      b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7, UInt64.ofNat (metas.length - 7),
      { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size },
      afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) b.sPre := by
  have hn : b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.validInput.numAccsEq
  have h64 : metas.length < 2 ^ 64 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.validInput.lenLt64
  have hlen := b.hLen
  have hge : (7 : UInt64) ≤ UInt64.ofNat metas.length :=
    UInt64.le_iff_toNat_le.mpr (by simpa [Nat.mod_eq_of_lt h64] using hlen)
  have hcnt : UInt64.ofNat (metas.length - 7) = UInt64.ofNat metas.length - 7 := UInt64.ofNat_sub hlen
  have hsk := b.skipAccounts_ok (n := 7) hlen
  rw [hcnt] at hsk
  have hix := b.validInput.ixLenEq
  have marker (i : Fin 7) :
      AccountView.requireNonDup (b.slotPtr i.val) PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (hnd i)).2.2.1, rfl⟩
  unfold parseStrict7Trail Input.numAccounts
  rw [b.firstAcc_eq, hcnt]
  refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hn.symm, rfl⟩) ?_
  svm_fwd using [hsk, marker 0, marker 1, marker 2, marker 3, marker 4, marker 5, marker 6]
theorem slot_rd8 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a) (off : UInt64)
    (hfit : off.toNat < a.data.size) : b.sPre.readU8 (b.dataPtr i.val + off) = byteArrayRead a.data off.toNat :=
  serializeTx_slot_readU8_at c metas sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit
theorem slot_rd32 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a) (off : UInt64)
    (hfit : off.toNat + 4 ≤ a.data.size) : b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 a.data off.toNat :=
  serializeTx_slot_readU32_at c metas sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit
theorem slot_rdPk {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a) (off : UInt64)
    (hfit : off.toNat + 32 ≤ a.data.size) :
    readPubkey b.sPre (b.dataPtr i.val + off) = byteArrayReadPubkey a.data off.toNat :=
  serializeTx_slot_readPubkey_at c metas sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit
theorem slot_splAmt {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a) (hSz : 72 ≤ a.data.size) :
    splBalance b.sPre (b.slotPtr i.val) = a.splAmount :=
  serializeTx_slot_splAmount c metas sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha hSz
theorem slot_basic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (b.slotPtr i.val).toNat ∧ (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64
    ∧ b.sPre.mem (b.slotPtr i.val) = ABI.nonDupMarker ∧ accKey b.sPre (b.slotPtr i.val) = b.key i ∧
    accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner ∧
    b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size ∧
    (b.sPre.mem (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ sg) ∧
    (b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (b.key i) = true) := by
  obtain ⟨lo, hi, nd', key, own, _, len, sig, wr, _⟩ := b.slot_info nd
  have h : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, hi, nd', key, own, by simpa using len, sig, wr⟩
theorem slot_disj88 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n} (hne : i ≠ j)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {szi szj : UInt64} (hi : szi.toNat ≤ (b.acct i).data.size)
    (hj : szj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.slotPtr i.val) (88 + szi) (b.slotPtr j.val) (88 + szj) := by
  apply slots_disjoint _ _ hne ni nj
  all_goals apply slot_base_span
  all_goals simp only [slotSize, UInt64.toNat_add, UInt64.reduceToNat]
  all_goals omega
theorem data_field_disj {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) {oi oj wi wj : UInt64}
    (hi : oi.toNat + wi.toNat ≤ (b.acct i).data.size) (hj : oj.toNat + wj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val + oi) wi (b.dataPtr j.val + oj) wj :=
  slots_disjoint (slot_data_subspan ni (by omega)) (slot_data_subspan nj (by omega)) hne ni nj
theorem dex_decimals_eq (s : SvmState) (p : Ptr) : (Dex.read s p).decimals = s.mem (p + DexOff.decimals) := rfl
theorem dex_bump_eq (s : SvmState) (p : Ptr) : (Dex.read s p).vaultBump = s.mem (p + DexOff.vaultBump) := rfl
/-- A successful `Core.dispatch` is a `ProgramAgaveStep.targetTx` landing on `commitTx`. -/
theorem agaveStep_of_dispatch_ok {c : Chain} {pid : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (hOk : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) : ProgramAgaveStep pid Core.dispatch isOffCurve
      isProgPda allowedSigners allowedInboundPdas matcherIxGuard c (commitTx c metas signers t) signers :=
  AgaveConstructiveStep.target_of_ok (mkStrictBundle (k := 0) bounds (Nat.zero_le _) (fun i => Fin.elim0 i)) hSign hOk
theorem span_dirty {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {dirty : List Nat}
    (hi : i.val ∈ dirty) (nd : b.nonDup i = true) {off w x : UInt64} (hfit : off.toNat + w.toNat ≤ (b.acct i).data.size)
    (hin : inSpan (b.dataPtr i.val + off) w x) : b.inDirtyDataSlots dirty x := by
  obtain ⟨j, hj, rest⟩ :=
    in_dirtyData_padded (dirty := [i]) (by simp) nd (Nat.le_trans hfit (Nat.le_add_right _ _)) hin
  simp only [List.map_singleton, List.mem_singleton] at hj
  exact ⟨j, hj.symm ▸ hi, rest⟩
/-- Canonical Op 7 instruction: one opcode byte followed by the little-endian amount. -/
def withdrawIx (amount : UInt64) : ByteArray :=
  ⟨([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).toArray⟩

@[simp] theorem withdrawIx_size (amount : UInt64) : (withdrawIx amount).size = 9 := rfl

@[simp] theorem withdrawIx_op (amount : UInt64) :
    byteArrayRead (withdrawIx amount) 0 = IxOp.withdrawCollateral := rfl

@[simp] theorem withdrawIx_amount (amount : UInt64) :
    byteArrayReadU64 (withdrawIx amount) 1 = amount := by
  change
    (amount.toUInt8.toUInt32 ||| ((amount >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((amount >>> 16).toUInt8.toUInt32 <<< 16) ||| ((amount >>> 24).toUInt8.toUInt32 <<< 24)).toUInt64 |||
    (((amount >>> 32).toUInt8.toUInt32 ||| ((amount >>> 40).toUInt8.toUInt32 <<< 8) |||
      ((amount >>> 48).toUInt8.toUInt32 <<< 16) ||| ((amount >>> 56).toUInt8.toUInt32 <<< 24)).toUInt64 <<< 32) =
    amount
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hlt : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
             (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hlt with h | h | h | h | h | h | h | h
  · simp [hi, h, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show i - 8 < 8 by omega,
          show i < 16 by omega, show i < 24 by omega, show 8 + (i - 8) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show i - 16 < 8 by omega, show i < 24 by omega,
          show 16 + (i - 16) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i < 24) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
          show i - 32 < 24 by omega, show 32 + (i - 32) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show i - 32 - 8 < 8 by omega,
          show i - 32 < 16 by omega, show i - 32 < 24 by omega, show i - 32 < 32 by omega,
          show 40 + (i - 32 - 8) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show i - 32 - 16 < 8 by omega, show i - 32 < 24 by omega,
          show i - 32 < 32 by omega, show 48 + (i - 32 - 16) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show ¬ (i - 32 - 16 < 8) by omega, show ¬ (i - 32 < 24) by omega,
          show i - 32 - 24 < 8 by omega, show i - 32 < 32 by omega, show 56 + (i - 32 - 24) = i by omega]

def withdrawMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨destKey, true⟩, ⟨mintKey, false⟩, ⟨vaultKey, true⟩,
    ⟨tokKey, false⟩]
private abbrev WithdrawPost (c post : Chain) (pid dexKey pflKey destKey vaultKey : Pubkey) (d f dst vlt : ChainAcct)
    (amount : UInt64) : Prop :=
  (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey → post.accts key = c.accts key) ∧
  ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
    post.accts destKey = some dst' ∧ d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
    d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size =
    dst.data.size ∧ (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧ (dexOf d').vaultBalance =
    (dexOf d).vaultBalance - amount ∧ (headerOf f').capital = (headerOf f).capital - amount ∧ vlt'.splAmount =
    vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount
theorem op7_withdraw_constructive (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup) (hd : c.accts dexKey = some d)
    (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat) (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (headerOf f).dex = dexKey ∧ (headerOf f).owner = ownerKey) (tokId : tokKey = splTokenProgId)
    (dexMint : (dexOf d).quoteMint = mintKey) (dexVault : (dexOf d).vaultPda = vaultKey)
    (flat : ∀ j : UInt64, j.toNat < 8 → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (headerOf f).capital.toNat)
    (noOv : ((headerOf f).capital.toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf f).totalIm.toNat ≤ ((headerOf f).capital.toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat) (vaultBalGe : amount.toNat ≤ (dexOf d).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals) (vaultSt : byteArrayRead vlt.data 108 = 1)
    (destSt : byteArrayRead dst.data 108 = 1) (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
    (destNN : byteArrayReadU32 dst.data 109 = 0) (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump) (pubkeyToBytes pid) = pubkeyToBytes
    vaultKey) (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) : ∃ t,
      Core.dispatch ACC_MEM_LO
    (serializeTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t
    ∧ (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey → ProgramAgaveStep pid
    Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
    (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t) [ownerKey]) ∧
    WithdrawPost c (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t) pid
    dexKey pflKey destKey vaultKey d f dst vlt amount := by
  let metas := withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
  let b : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, withdrawMetas] using! distinct)
  have nd (i : Fin 7) : b.nonDup i = true := rfl
  have sb (i : Fin 7) := slot_basic b (nd i)
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = f ∧ b.acct 3 = dst ∧ b.acct 4 = mnt ∧ b.acct 5 = vlt :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt⟩
  obtain ⟨g0, g1, g3, g4, g5⟩ := And.intro (Nat.le_of_eq size.1.symm) (And.intro (Nat.le_of_eq size.2.symm)
    (And.intro (Nat.le_of_eq splSz.2.2.symm) (And.intro (Nat.le_of_eq splSz.2.1.symm) (Nat.le_of_eq splSz.1.symm))))
  have fits (i : Fin 7) {w : Nat} (h : w ≤ (b.acct i).data.size) : (b.slotPtr i).toNat + 88 + w < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) (sb i).2.1
  have dis (i j : Fin 7) (h : i ≠ j) {u v : UInt64} (hu : u.toNat ≤ (b.acct i).data.size)
      (hv : v.toNat ≤ (b.acct j).data.size) := slot_disj88 b h (nd i) (nd j) hu hv
  have hw : ∀ i ∈ ([0, 1, 3, 5] : List (Fin 7)), WritableSlot b i := fun i hi => ⟨rfl, metaIsWritable_of_getElem _ _ (by
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals rfl)⟩
  have preD : dexOf (b.acct 0) = Dex.read b.sPre (b.dataPtr 0) := (readStruct b (nd 0) (svm_codec Dex) g0).symm
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd 1) (Nat.le_of_eq size.2.symm)
  change headerOf (b.acct 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr (0 : Fin 7)) = dexKey := (sb 0).2.2.2.1
  have k5 : accKey b.sPre (b.slotPtr (5 : Fin 7)) = vaultKey := (sb 5).2.2.2.1
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have sp : b.sPre.stackSp = 0x300000000 := rfl
  have hb := bounds.2.2
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have a5 := slot_splAmt b (nd 5) hvlt (splSz.1 ▸ by decide)
  have a3 := slot_splAmt b (nd 3) hdst (splSz.2.2 ▸ by decide)
  have keys : destKey ≠ vaultKey ∧ mintKey ≠ destKey := by grind [List.nodup_cons]
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ :=
    op7_core_withdraw_flat
      (by simpa using! parse7_exists b nd) rfl rfl (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        all_goals exact op7_callerAccount b (nd _))
      (dis 5 3 (u := 165) (v := 165) (by decide) g5 g3) (dis 5 4 (u := 165) (v := 82) (by decide) g5 g4) (dis 3 4 (u
        := 165) (v := 82) (by decide) g3 g4) rfl (sp ▸ by decide) (sp ▸ by decide)
      (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide)
      (show (pubkeyToBytes pid).length = 32 by simp [pubkeyToBytes, u64ToLeBytes]) (sb 0).1 (Nat.le_of_lt (fits 0 g0))
      (sb 1).1 (Nat.le_of_lt (fits 1 g1)) (sb 6).1 (fits 6 (Nat.zero_le _)) (sb 5).1 (fits 5 g5) (sb 4).1 (fits 4 g4)
      (sb 3).1 (fits 3 g3) (dis 0 1 (by decide) g0 g1) (dis 0 5 (by decide) g0 g5) (dis 0 4 (by decide) g0 g4)
      (dis 0 3 (by decide) g0 g3) (dis 0 6 (v := 0) (by decide) g0 (Nat.zero_le _)) (dis 1 5 (by decide) g1 g5)
      (dis 1 4 (by decide) g1 g4) (dis 1 3 (by decide) g1 g3) (dis 1 6 (v := 0) (by decide) g1 (Nat.zero_le _))
      (data_field_disj b (i := 5) (j := 3) (by decide) (nd _) (nd _) (splSz.1 ▸ by decide) (splSz.2.2 ▸ by decide))
      (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen)) ((readIxWord b 1 ixLen).trans ixAmt)
      (UInt64.lt_iff_toNat_lt.mpr amtPos) ((sb 2).2.2.2.2.2.2.1.mpr (List.mem_singleton_self _))
      ((sb 0).2.2.2.2.2.2.2.mpr (hw 0 (by decide)).2) ((sb 1).2.2.2.2.2.2.2.mpr (hw 1 (by decide)).2)
      ((sb 5).2.2.2.2.2.2.2.mpr (hw 5 (by decide)).2) ((sb 3).2.2.2.2.2.2.2.mpr (hw 3 (by decide)).2)
      (op7_callerWritable b (nd 5) (hw 5 (by decide)).2)
      (op7_callerWritable b (nd 3) (hw 3 (by decide)).2)
      ((sb 0).2.2.2.2.1.trans (owner.1.trans b.lift_progId.symm)) ((sb 0).2.2.2.2.2.1.trans (congrArg _ size.1)) magic.1
      ((sb 1).2.2.2.2.1.trans (owner.2.trans b.lift_progId.symm)) ((sb 1).2.2.2.2.2.1.trans (congrArg _ size.2)) magic.2
      (k0.trans linked.1.symm) ((sb 2).2.2.2.1.trans linked.2.symm) (sb 6).2.2.1 (sb 4).2.2.1 (sb 5).2.2.1
      ((sb 6).2.2.2.1.trans tokId) ((sb 4).2.2.2.1.trans dexMint.symm) (k5.trans dexVault.symm)
      (fun e => keys.1 ((sb 3).2.2.2.1.symm.trans (e.trans k5)))
      (fun e => keys.2 ((sb 4).2.2.2.1.symm.trans (e.trans (sb 3).2.2.2.1))) (sp ▸ by decide)
      (fun j hj => by simpa only [legOf, preL j.toNat hj, UInt64.ofNat_toNat] using! flat j hj) capGe noOv imOk totCapGe
      vaultBalGe ((sb 5).2.2.2.2.1.trans splOwn.1) ((sb 4).2.2.2.2.1.trans splOwn.2.1)
      ((sb 3).2.2.2.2.1.trans splOwn.2.2) ((sb 5).2.2.2.2.2.1.trans (congrArg _ splSz.1))
      ((sb 4).2.2.2.2.2.1.trans (congrArg _ splSz.2.1)) ((sb 3).2.2.2.2.2.1.trans (congrArg _ splSz.2.2))
      ((slot_rd8 b (nd 4) hmnt 45 (splSz.2.1 ▸ by decide)).trans mintInit)
      ((slot_rd8 b (nd 4) hmnt 44 (splSz.2.1 ▸ by decide)).trans mintDec)
      ((slot_rd8 b (nd 5) hvlt 108 (splSz.1 ▸ by decide)).trans vaultSt)
      ((slot_rd8 b (nd 3) hdst 108 (splSz.2.2 ▸ by decide)).trans destSt)
      ((u64_add_0 _ ▸ slot_rdPk b (nd 5) hvlt 0 (splSz.1 ▸ by decide)).trans (vaultMint.trans (sb 4).2.2.2.1.symm))
      ((u64_add_0 _ ▸ slot_rdPk b (nd 3) hdst 0 (splSz.2.2 ▸ by decide)).trans (destMint.trans (sb 4).2.2.2.1.symm))
      ((slot_rd32 b (nd 5) hvlt 109 (splSz.1 ▸ by decide)).trans vaultNN)
      ((slot_rd32 b (nd 3) hdst 109 (splSz.2.2 ▸ by decide)).trans destNN)
      (by
        intro tag eq
        exact vaultDelegate (((slot_rd32 b (nd 5) hvlt 72 (splSz.1 ▸ by decide)).symm.trans tag))
          ((slot_rdPk b (nd 5) hvlt 76 (splSz.1 ▸ by decide)).symm.trans (eq.trans k5)))
      ((slot_rdPk b (nd 5) hvlt 32 (splSz.1 ▸ by decide)).trans (vaultAuth.trans k5.symm))
      (a5 ▸ splBal) (a3 ▸ splNoOv) pda (k5 ▸ offCurve)
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    rw [TxSlotBundle.sPre, route_serialized bounds (by omega), ixOp]
    simpa +decide [TypedChainComposition.route, TxSlotBundle.sPre] using run
  refine ⟨t, disp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds disp (by simpa using h), ?_⟩
  have mem : MemStackOr b.sPre t (dirtyData b [0, 1, 3, 5]) := fun x h => by
    refine frame x (Nat.le_of_not_gt (not_or.mp h).1) ?_ ?_ ?_ ?_ ?_
    all_goals exact fun hx => (not_or.mp h).2 (in_dirtyData_small (by decide) (nd _) (by decide) hx)
  have cover : CommitCoverage b [0, 1, 3, 5] := commitCoverage_of_writable_present fun k hk => by
    simp [metas, withdrawMetas, metaIsWritable, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [hd, hf, hdst, hvlt]
  have post := commit_dirty_and_clean rfl mem hw cover [] (by simp)
  have rD := post.readStruct 0 (by decide) (svm_codec Dex) g0
  have rH := post.readStruct 1 (by decide) (svm_codec PortfolioHeader) (Nat.le_trans (by decide) g1)
  refine ⟨fun k h0 h1 h3 h5 => post.clean k (show k ∉ [dexKey, pflKey, destKey, vaultKey] by simp [*]), _, _, _, _,
    post.present 0 (by decide), post.present 1 (by decide), post.present 5 (by decide), post.present 3 (by decide),
    (post.owner 0 (by decide)).trans owner.1, (post.owner 1 (by decide)).trans owner.2, post.owner 5 (by decide),
    post.owner 3 (by decide), post.dataLen 0 (by decide), post.dataLen 1 (by decide), post.dataLen 5 (by decide),
    post.dataLen 3 (by decide),
    (congrArg Dex.totalCapital rD).trans (preD ▸ totalOut), (congrArg Dex.vaultBalance rD).trans (preD ▸ vaultOut),
    (congrArg PortfolioHeader.capital rH).trans (preH ▸ capOut),
    (commitSlot_readU64 (off := 64) (post.readback 5 (by decide)) (Nat.le_trans (by decide) g5)).trans (a5 ▸ srcOut),
    (commitSlot_readU64 (off := 64) (post.readback 3 (by decide)) (Nat.le_trans (by decide) g3)).trans (a3 ▸ dstOut)⟩
theorem bounds_of_cdb (c : Chain) (metas : List TxAccMeta) (ix : ByteArray)
    (hc : ChainDataBounded c) (hl : metas.length ≤ 255) (hix : ix.size ≤ 1232) : AgaveTxBounds c metas [] ix :=
  agaveTxBounds_of_chainDataBounded c metas [] ix hc hl hix
/-- Single `ProgramAgaveStep` as a one-step trace over `Core.dispatch`. -/
abbrev AT (pid : Pubkey) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) : Chain → Chain → Prop :=
  ProgramAgaveTrace pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
theorem cdb_update3 {c c' : Chain} (hc : ChainDataBounded c) {k1 k2 k3 : Pubkey} {o1 o2 o3 n1 n2 n3 : ChainAcct}
    (h1 : c.accts k1 = some o1) (h2 : c.accts k2 = some o2) (h3 : c.accts k3 = some o3) (g1 : c'.accts k1 = some n1)
    (g2 : c'.accts k2 = some n2) (g3 : c'.accts k3 = some n3) (s1 : n1.data.size = o1.data.size)
    (s2 : n2.data.size = o2.data.size) (s3 : n3.data.size = o3.data.size)
    (frame : ∀ key, key ≠ k1 → key ≠ k2 → key ≠ k3 → c'.accts key = c.accts key) : ChainDataBounded c' := by
  intro k a hk
  obtain ⟨o, ho, hs⟩ : ∃ o, c.accts k = some o ∧ a.data.size = o.data.size := by
    by_cases e1 : k = k1
    all_goals by_cases e2 : k = k2
    all_goals by_cases e3 : k = k3
    all_goals simp_all
  exact hs ▸ hc k o ho
private abbrev firstMatchingLeg (f : ChainAcct) (idx marketId : UInt64) : Prop :=
  ∀ j < idx.toNat, let leg := legOf f j
    leg.active = 0 ∨ leg.marketId ≠ marketId
private abbrev settledLeg (leg : Leg) (m : Market) : Prop :=
  leg.entryK = (if leg.side = SIDE_LONG then m.kLong else m.kShort) ∧ leg.posPnl = 0
private abbrev marginFits (total cached minimum : UInt64) : Prop :=
  (if total ≥ cached then total - cached else 0).toNat + minimum.toNat < 2 ^ 64
/-- Market record right after `StartWindDown`. -/
def windM (M : Market) : Market := { M with status := STATUS_WINDDOWN }
/-- Market record right after `ClearDeadLeg` of leg `l` from market record `M1`. -/
def clearedM (M1 : Market) (l : Leg) : Market := { closeM M1 l.side l.rawBasis with activeLegs := M1.activeLegs - 1 }
/-- Market record right after `ResolveMarket`. -/
def resolvedM (M : Market) : Market :=
  { M with status := STATUS_RESOLVED, resolvedNum := min M.realizedPool M.totalPosPnl, resolvedDen := M.totalPosPnl,
           insFronted := 0 }
/-- Portfolio header after `ClearDeadLeg` of leg `l`. -/
def clearedH (h : PortfolioHeader) (l : Leg) : PortfolioHeader :=
  { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0,
           totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0,
           capital := h.capital + l.lockedMm, totalLockedMm := h.totalLockedMm - l.lockedMm }
private theorem bcdb {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} (hc : ChainDataBounded c)
    (hl : metas.length ≤ 255 := by exact Nat.le_of_ble_eq_true rfl) (hix : ix.size ≤ 1232 := by decide) :
    AgaveTxBounds c metas [] ix := bounds_of_cdb c metas ix hc hl hix
private theorem rframe {c : Chain} {t : SvmState} {dexKey mktKey k : Pubkey} (h1 : k ≠ dexKey) (h2 : k ≠ mktKey) :
    (commitTx c (resolveMetas dexKey mktKey) [] t).accts k = c.accts k := commitTx_not_writable_eq _ _ _ _ (by
      simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])
section Prefix
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}
/-- `StartWindDown → ClearDeadLeg → ResolveMarket` on one portfolio of an empty-OI market. -/
theorem prefixClear (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size =
    Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧ (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey) (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat) (idx : UInt64)
    (idxLt : idx.toNat < 8) (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
    l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (marketOf m)) (ol : (marketOf m).oiLong = 0)
    (os : (marketOf m).oiShort = 0) (rbEq : (legOf f idx.toNat).rawBasis =
    (if (legOf f idx.toNat).side = SIDE_LONG then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort)) (rbOther :
    (if (legOf f idx.toNat).side = SIDE_LONG then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf f).totalMm (legOf f idx.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf f).totalIm (legOf f idx.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (headerOf f).totalLockedMm.toNat)
    (capFits : (headerOf f).capital.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64) : ∃ c3, AT pid isOffCurve
    isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧ ChainDataBounded c3 ∧ c3.slot = c.slot ∧
    (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c3.accts key = c.accts key) ∧ ∃ d' m' f', c3.accts dexKey =
    some d' ∧ c3.accts mktKey = some m' ∧ c3.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
    d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Dex.readBytes d'.data =
    Dex.readBytes d.data ∧ marketOf m' = resolvedM (clearedM (windM (marketOf m)) (legOf f idx.toNat)) ∧ headerOf f' =
    clearedH (headerOf f) (legOf f idx.toNat) ∧ portfolioLayout.readSlotBytes f'.data idx.toNat =
    Core.Kernels.Specs.zeroLeg ∧
    (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)
    := by
  obtain ⟨⟨hdm, hdf⟩, hmf⟩ : (dexKey ≠ mktKey ∧ dexKey ≠ pflKey) ∧ mktKey ≠ pflKey := by simpa using distinct
  obtain ⟨t1, -, st1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    op14_windDown_certified c pid mktKey m hm owner.2.1 size.2.1 magic.2.1 active stale (bcdb hc)
  have hd1 := (fr1 _ hdm).trans hd
  have hf1 := (fr1 _ hmf.symm).trans hf
  have s1' := s1.trans size.2.1.symm
  have cdb1 := cdb_update3 hc hm hm hm ha1 ha1 ha1 s1' s1' s1' fun k h _ _ => fr1 k h
  obtain ⟨t2, ok2, ⟨d2, m2, f2, hd2, hm2, hf2, od2, om2, of2, sd2, sm2, sf2, rd2, rm2, rf2, rz2, ro2⟩, fr2⟩ :=
    op13_clearDeadLeg_constructive _ pid dexKey mktKey pflKey d a1 f (bcdb cdb1) distinct hd1 ha1 hf1
      ⟨owner.1, o1, owner.2.2⟩ ⟨size.1, s1, size.2.2⟩ ⟨magic.1, r1 ▸ magic.2.1, magic.2.2⟩ ⟨r1 ▸ linked.1, linked.2⟩
      (Or.inr (r1 ▸ rfl)) idx idxLt (r1 ▸ first) (r1 ▸ target) (r1 ▸ settled) (r1 ▸ by simp only [ol, os, ite_self])
      (r1 ▸ Nat.le_of_eq (congrArg UInt64.toNat rbEq)) (r1 ▸ by simp [legsOne]) (r1 ▸ mmFits) (r1 ▸ imFits) lockFits
      capFits
  have cdb2 := cdb_update3 cdb1 hd1 ha1 hf1 hd2 hm2 hf2 sd2 sm2 sf2 fr2
  have e2 : Market.readBytes m2.data = clearedM (windM (marketOf m)) (legOf f idx.toNat) :=
    rm2.trans (congrArg (clearedM · (legOf f idx.toNat)) r1)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ : (marketOf m2).magic = MAGIC_MARKET ∧ (marketOf m2).dex = dexKey ∧
      (marketOf m2).status = STATUS_WINDDOWN ∧ (marketOf m2).oiLong = 0 ∧ (marketOf m2).oiShort = 0 ∧
      (marketOf m2).rawBasisLong = 0 ∧ (marketOf m2).rawBasisShort = 0 ∧ (marketOf m2).activeLegs = 0 ∧
      (marketOf m2).totalPosPnl ≠ 0 := by
    by_cases h : (legOf f idx.toNat).side = SIDE_LONG
    all_goals simp_all [clearedM, closeM, windM]
  obtain ⟨t3, ok3, d3, m3, hd3, hm3, od3, om3, sd3, sm3, rd3, rm3⟩ := op16_resolveMarket_constructive _ pid dexKey
    mktKey d2 m2 hdm hd2 hm2 od2 om2 (sd2.trans size.1) (sm2.trans s1) (rd2 ▸ magic.1) q1 q2 q3 q4 q5 q6 q7 q8 q9
    (bcdb cdb2)
  refine ⟨_, ((ProgramAgaveTrace.single (st1 _ _ _ _ _)).trans (.single (agaveStep_of_dispatch_ok (bcdb cdb1) ok2
    (by simp)))).trans (.single (agaveStep_of_dispatch_ok (bcdb cdb2) ok3 (by simp))),
    cdb_update3 cdb2 hd2 hm2 hm2 hd3 hm3 hm3 sd3 sm3 sm3 (fun k h1 h2 _ => rframe h1 h2), rfl, fun k h1 h2 h3 =>
    (rframe h1 h2).trans ((fr2 k h1 h2 h3).trans (fr1 k h2)), d3, m3, f2, hd3, hm3,
    (rframe hdf.symm hmf.symm).trans hf2, od3, om3, of2, by rw [sd3, sd2], by rw [sm3, sm2, s1, size.2.1], sf2,
    rd3.trans rd2, (e2 ▸ rm3 :), rf2, rz2, ro2⟩
/-- Claimable payout of leg `l` against resolved market record `M`. -/
def payOf (l : Leg) (M : Market) : Nat :=
  l.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat
/-- Market record after wind-down, clearing leg `l`, and resolution. -/
def resolvedAfterClear (M : Market) (l : Leg) : Market := resolvedM (clearedM (windM M) l)
local notation "bPay" m:arg a:arg ia:arg b:arg ib:arg =>
  payOf (legOf b (UInt64.toNat ib)) (resolvedAfterClear (marketOf m) (legOf a (UInt64.toNat ia)))
/-- SPL-side and instruction facts for `Op 7` (withdraw) prior to the SPL delegate-first guard.
    Chain theorems with `w.Inv` in scope derive the absent-delegate condition automatically;
    standalone non-invariant witnesses supply it through `WithdrawSplFacts`. -/
def WithdrawSplFactsCore (pid dexKey mintKey vaultKey tokKey : Pubkey) (d dst mnt vlt : ChainAcct) (ix : ByteArray)
    (amount : UInt64) : Prop := (byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 9 ≤ ix.size ∧ ix.size ≤ 1232 ∧
    byteArrayReadU64 ix 1 = amount ∧ 0 < amount.toNat) ∧ tokKey = splTokenProgId ∧ (dexOf d).quoteMint = mintKey ∧
    (dexOf d).vaultPda = vaultKey ∧ amount.toNat ≤ (dexOf d).vaultBalance.toNat ∧
    (vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId) ∧
    (vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) ∧ byteArrayRead mnt.data 45 = 1 ∧ byteArrayRead
    mnt.data 44 = (dexOf d).decimals ∧ byteArrayRead vlt.data 108 = 1 ∧ byteArrayRead dst.data 108 = 1 ∧
    byteArrayReadPubkey vlt.data 0 = mintKey ∧ byteArrayReadPubkey dst.data 0 = mintKey ∧ byteArrayReadU32 vlt.data 109
    = 0 ∧ byteArrayReadU32 dst.data 109 = 0 ∧ byteArrayReadPubkey vlt.data 32 = vaultKey ∧ amount.toNat ≤
    vlt.splAmount.toNat ∧ dst.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ pdaDerive
    (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump) (pubkeyToBytes pid) = pubkeyToBytes vaultKey ∧
    ConcreteIsOffCurvePda vaultKey
/-- SPL-side and instruction facts for `Op 7` (withdraw), including the SPL Token delegate-first
    condition (`delegate = Some(vaultKey)` would authorize as delegate rather than owner). -/
def WithdrawSplFacts (pid dexKey mintKey vaultKey tokKey : Pubkey) (d dst mnt vlt : ChainAcct) (ix : ByteArray)
    (amount : UInt64) : Prop :=
  WithdrawSplFactsCore pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount ∧
    (byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey)
private theorem wdTail {c c3 : Chain} {pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey}
    {extra : List Pubkey} {d d0 f f0 m3 dst mnt vlt : ChainAcct} {ix : ByteArray} {amount r tcap idx : UInt64}
    {H : PortfolioHeader} {P : ChainAcct → Prop}
    (tr : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3) (hc : ChainDataBounded c3)
    (distinct : (dexKey :: mktKey :: extra ++ [pflKey] ++ [ownerKey, destKey, mintKey, vaultKey, tokKey]).Nodup)
    (fr : ∀ k, k ∉ dexKey :: mktKey :: extra ++ [pflKey] → c3.accts k = c.accts k) (hd : c3.accts dexKey = some d)
    (hf : c3.accts pflKey = some f) (hm : c3.accts mktKey = some m3) (hP : P m3) (hdst : c.accts destKey = some dst)
    (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt) (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (rd : dexOf d = { dexOf d0 with totalResidual := r, totalCapital := tcap }) (rh : headerOf f = H)
    (magic : (dexOf d0).magic = MAGIC_DEX ∧ H.magic = MAGIC_PORTFOLIO) (linked : H.dex = dexKey ∧ H.owner = ownerKey)
    (cleared : portfolioLayout.readSlotBytes f.data idx.toNat = Core.Kernels.Specs.zeroLeg ∨
      (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_FLAT)
    (untouched : ∀ j, j < 8 → j ≠ idx.toNat → legOf f j = legOf f0 j) (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (legOf f0 j.toNat).active = 0 ∨ (legOf f0 j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d0 dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey) (totCapGe : amount.toNat ≤ tcap.toNat)
    (capGe : amount.toNat ≤ H.capital.toNat) (noOv : (H.capital.toNat - amount.toNat) + H.totalLockedMm.toNat < 2 ^ 64)
    (imOk : H.totalIm.toNat ≤ (H.capital.toNat - amount.toNat) + H.totalLockedMm.toNat) :
    ∃ t, let post := commitTx c3 (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t
      (∀ k ∈ extra, post.accts k = c3.accts k) ∧ AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard c c3 ∧ Core.dispatch ACC_MEM_LO (serializeTx c3 (withdrawMetas dexKey pflKey ownerKey destKey
        mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t ∧ AT pid isOffCurve isProgPda allowedSigners
        allowedInboundPdas matcherIxGuard c post ∧
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ P m' ∧
        (dexOf d').totalCapital = tcap - amount ∧ (headerOf f').capital = H.capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨pre, -, keys⟩ := List.nodup_append.mp distinct
  obtain ⟨pre, -, pk⟩ := List.nodup_append.mp pre
  obtain ⟨⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn, splSz, mintInit, mintDec,
    vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth, splBal, splNoOv, pda, offCurve⟩, vaultDelegate⟩
      := spl
  have flat (j : UInt64) (hj : j.toNat < 8) : (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT := by
    by_cases e : j = idx
    · exact e ▸ cleared.elim (fun h => Or.inl ((congrArg Leg.active h).trans rfl)) Or.inr
    · rw [untouched _ hj (fun h => e (UInt64.toNat_inj.mp h))]
      exact otherFlat j hj e
  obtain ⟨t, ok, step, fr7, d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ :=
    op7_withdraw_constructive (vaultDelegate := vaultDelegate) c3 pid dexKey pflKey ownerKey destKey mintKey vaultKey
      tokKey d f dst mnt vlt ix amount
      (agaveTxBounds_of_chainDataBounded c3 _ [ownerKey] ix hc (Nat.le_of_ble_eq_true rfl) ixSz)
      (distinct.sublist (by simp)) hd hf ((fr _ fun h => keys _ h destKey (by simp) rfl).trans hdst)
      ((fr _ fun h => keys _ h mintKey (by simp) rfl).trans hmnt)
      ((fr _ fun h => keys _ h vaultKey (by simp) rfl).trans hvlt)
      ixOp ixLen ixAmt amtPos owner size ⟨rd ▸ magic.1, rh ▸ magic.2⟩ (rh ▸ linked) tokId (rd ▸ dexMint) (rd ▸ dexVault)
      flat (rh ▸ capGe) (rh ▸ noOv) (rh ▸ imOk) (rd ▸ totCapGe) (rd ▸ vaultBalGe) splOwn splSz mintInit (rd ▸ mintDec)
      vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal splNoOv (rd ▸ pda) offCurve
  have keep (k : Pubkey) (hk : k ∈ mktKey :: extra) :=
    have hk' := List.mem_append_left [pflKey] (List.mem_cons_of_mem dexKey hk)
    fr7 k (fun h => ((List.nodup_cons.mp pre).1) (h ▸ hk)) (pk k (List.mem_cons_of_mem _ hk) pflKey (by simp))
      (fun h => keys k hk' destKey (by simp) h) (fun h => keys k hk' vaultKey (by simp) h)
  exact ⟨t, fun k hk => keep k (List.mem_cons_of_mem _ hk), tr, ok, tr.trans (.single (step _ _ _ _ _ hSign)), m3, d',
    f', vlt', dst', (keep mktKey (by simp)).trans hm, hd', hf', hv', hs', hP, by rw [tc, rd], by rw [cap, rh], va, da⟩
section Exit
variable (c : Chain) (pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size = Dex.size.toNat ∧ m.data.size =
    Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧ (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey) (pflOwner : (headerOf f).owner = ownerKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
include hc distinct hd hm hf hdst hmnt hvlt owner size magic linked pflOwner active stale
local notation "wmetas" => withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
local notation "cPay" i:arg => payOf (legOf f (UInt64.toNat i)) (resolvedM (windM (marketOf m)))
local notation "clrH" i:arg => clearedH (headerOf f) (legOf f (UInt64.toNat i))
theorem constructive_outage_exit_clear_to_withdraw (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
    l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (marketOf m)) (ol : (marketOf m).oiLong = 0)
    (os : (marketOf m).oiShort = 0) (rbEq : (legOf f idx.toNat).rawBasis =
    (if (legOf f idx.toNat).side = SIDE_LONG then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort)) (rbOther :
    (if (legOf f idx.toNat).side = SIDE_LONG then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf f).totalMm (legOf f idx.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf f).totalIm (legOf f idx.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (headerOf f).totalLockedMm.toNat)
    (capFits : (headerOf f).capital.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64) (otherFlat : ∀ j : UInt64,
    j.toNat < 8 → j ≠ idx → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey) (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat)
    (capGe : amount.toNat ≤ (clrH idx).capital.toNat)
    (noOv : ((clrH idx).capital.toNat - amount.toNat) + (clrH idx).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (clrH idx).totalIm.toNat ≤ ((clrH idx).capital.toNat - amount.toNat) + (clrH idx).totalLockedMm.toNat) :
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
    Core.dispatch ACC_MEM_LO (serializeTx cPre wmetas [ownerKey] ix pid) = .ok () t ∧ AT pid isOffCurve isProgPda
    allowedSigners allowedInboundPdas matcherIxGuard c (commitTx cPre wmetas [ownerKey] t) ∧
    let post := commitTx cPre wmetas [ownerKey] t
    ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ marketOf m' =
    resolvedAfterClear (marketOf m) (legOf f idx.toNat) ∧ (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧
    (headerOf f').capital = (clrH idx).capital - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount =
    dst.splAmount + amount := by
  obtain ⟨c3, tr3, cdb3, -, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3, ro3⟩ :=
    prefixClear c pid dexKey mktKey pflKey d m f hc (distinct.sublist (by simp)) hd hm hf owner size magic linked active
      stale idx idxLt first target settled ol os rbEq rbOther legsOne pnl mmFits imFits lockFits capFits
  exact ⟨c3, (wdTail (extra := []) tr3 cdb3 distinct (fun k hk => fr3 k (fun h => hk (by simp [h]))
    (fun h => hk (by simp [h])) (fun h => hk (by simp [h]))) hd3 hf3 hm3 rm3 hdst hmnt hvlt ⟨od3, of3⟩
    ⟨sd3.trans size.1, sf3.trans size.2.2⟩ rd3 rf3 ⟨magic.1, magic.2.2⟩ ⟨linked.2, pflOwner⟩ (Or.inl rz3) ro3 otherFlat
    spl hSign totCapGe capGe noOv imOk).imp fun _ h => h.2⟩
theorem constructive_outage_exit_claim_to_withdraw (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rl : (marketOf m).rawBasisLong = 0) (rs : (marketOf m).rawBasisShort = 0) (flat : (marketOf m).activeLegs = 0)
    (pnl : (marketOf m).totalPosPnl ≠ 0) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
    l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧ l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 <
    l.posPnl.toNat) (payFits : cPay idx < 2 ^ 64) (payPool : cPay idx ≤ (marketOf m).realizedPool.toNat)
    (payResidual : cPay idx ≤ (dexOf d).totalResidual.toNat)
    (capFits : (headerOf f).capital.toNat + cPay idx < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + cPay idx < 2 ^ 64)
    (pnlRemains : (legOf f idx.toNat).posPnl.toNat < (marketOf m).totalPosPnl.toNat) (otherFlat : ∀ j : UInt64, j.toNat
    < 8 → j ≠ idx → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((dexOf d).totalCapital + UInt64.ofNat (cPay idx)).toNat)
    (capGe : amount.toNat ≤ ((headerOf f).capital + UInt64.ofNat (cPay idx)).toNat)
    (noOv : (((headerOf f).capital + UInt64.ofNat (cPay idx)).toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat <
    2 ^ 64) (imOk : (headerOf f).totalIm.toNat ≤ (((headerOf f).capital + UInt64.ofNat (cPay idx)).toNat -
    amount.toNat) + (headerOf f).totalLockedMm.toNat) : let l := legOf f idx.toNat
    let M3 := resolvedM (windM (marketOf m))
    let pay : UInt64 := UInt64.ofNat (payOf l M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
    Core.dispatch ACC_MEM_LO (serializeTx cPre wmetas [ownerKey] ix pid) = .ok () t ∧ AT pid isOffCurve isProgPda
    allowedSigners allowedInboundPdas matcherIxGuard c (commitTx cPre wmetas [ownerKey] t) ∧
    let post := commitTx cPre wmetas [ownerKey] t
    ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ marketOf m' =
    { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - l.posPnl) } ∧
    (dexOf d').totalCapital = ((dexOf d).totalCapital + pay) - amount ∧ (headerOf f').capital =
    ((headerOf f).capital + pay) - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount +
    amount := by
  have dist3 : [dexKey, mktKey, pflKey].Nodup := distinct.sublist (by simp)
  obtain ⟨⟨hdm, hdf⟩, hmf⟩ : (dexKey ≠ mktKey ∧ dexKey ≠ pflKey) ∧ mktKey ≠ pflKey := by simpa using dist3
  obtain ⟨t1, -, st1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    op14_windDown_certified c pid mktKey m hm owner.2.1 size.2.1 magic.2.1 active stale (bcdb hc)
  have hd1 := (fr1 _ hdm).trans hd
  have s1' := s1.trans size.2.1.symm
  have cdb1 := cdb_update3 hc hm hm hm ha1 ha1 ha1 s1' s1' s1' fun k h _ _ => fr1 k h
  obtain ⟨t2, ok2, d2, m2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2⟩ := op16_resolveMarket_constructive _ pid dexKey
    mktKey d a1 hdm hd1 ha1 owner.1 o1 size.1 s1 magic.1 (r1 ▸ magic.2.1) (r1 ▸ linked.1) (r1 ▸ rfl) (r1 ▸ ol)
    (r1 ▸ os) (r1 ▸ rl) (r1 ▸ rs) (r1 ▸ flat) (r1 ▸ pnl) (bcdb cdb1)
  have hf2 := (rframe (t := t2) hdf.symm hmf.symm).trans ((fr1 _ hmf.symm).trans hf)
  have cdb2 := cdb_update3 cdb1 hd1 ha1 ha1 hd2 hm2 hm2 sd2 sm2 sm2 fun k h1 h2 _ => rframe h1 h2
  have e2 : Market.readBytes m2.data = resolvedM (windM (marketOf m)) := rm2.trans (congrArg resolvedM r1)
  obtain ⟨t3, ok3, ⟨d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3, ro3⟩, fr3⟩ :=
    op17_claimResolved_constructive _ pid dexKey mktKey pflKey d2 m2 f (bcdb cdb2) dist3 hd2 hm2 hf2
      ⟨od2, om2, owner.2.2⟩ ⟨sd2.trans size.1, sm2.trans s1, size.2.2⟩ ⟨rd2 ▸ magic.1, e2 ▸ magic.2.1, magic.2.2⟩
      ⟨e2 ▸ linked.1, linked.2⟩ (e2 ▸ rfl) idx idxLt (e2 ▸ first) (e2 ▸ target) (e2 ▸ pnl) (e2 ▸ payFits) (e2 ▸ payPool)
      (e2 ▸ rd2 ▸ payResidual) (e2 ▸ capFits) (e2 ▸ rd2 ▸ totalCapFits) (e2 ▸ pnlRemains)
  exact ⟨_, (wdTail (extra := []) (((ProgramAgaveTrace.single (st1 _ _ _ _ _)).trans
    (.single (agaveStep_of_dispatch_ok (bcdb cdb1) ok2 (by simp)))).trans
    (.single (agaveStep_of_dispatch_ok (bcdb cdb2) ok3 (by simp))))
    (cdb_update3 cdb2 hd2 hm2 hf2 hd3 hm3 hf3 sd3 sm3 sf3 fr3) distinct (fun k hk =>
      have h : k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflKey := by simpa using hk
      (fr3 k h.1 h.2.1 h.2.2).trans ((rframe h.1 h.2.1).trans (fr1 k h.2.1)))
    hd3 hf3 hm3 (e2 ▸ rm3 :) hdst hmnt hvlt ⟨od3, of3⟩ ⟨sd3.trans (sd2.trans size.1), sf3.trans size.2.2⟩
    (e2 ▸ rd2 ▸ rd3 :) (e2 ▸ rf3 :) ⟨magic.1, magic.2.2⟩ ⟨linked.2, pflOwner⟩
    (rz3 ▸ by
        split
        all_goals simp [target.2.2.2.1]) ro3 otherFlat spl hSign totCapGe capGe noOv imOk).imp fun _ h => h.2⟩
end Exit
private theorem racF (M : Market) (l : Leg) : let R := resolvedAfterClear M l
    R.magic = M.magic ∧ R.dex = M.dex ∧ R.marketId = M.marketId ∧
      R.realizedPool = M.realizedPool ∧ R.resolvedDen = M.totalPosPnl ∧ R.totalPosPnl = M.totalPosPnl := by
  by_cases h : l.side = SIDE_LONG
  all_goals simp [resolvedAfterClear, resolvedM, clearedM, closeM, windM, h]
theorem constructive_outage_exit_two_portfolio_full (c : Chain)
    (pid dexKey mktKey pflA pflB ownerKey destKey mintKey vaultKey tokKey : Pubkey) (d m fA fB dst mnt vlt : ChainAcct)
    (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflA, pflB, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hA : c.accts pflA = some fA)
    (hB : c.accts pflB = some fB) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (owner : d.owner = pid ∧ m.owner = pid ∧ fA.owner = pid ∧ fB.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ fA.data.size =
    portfolioLayout.totalSize.toNat ∧ fB.data.size = portfolioLayout.totalSize.toNat) (magic : (dexOf d).magic =
    MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧ (headerOf fA).magic = MAGIC_PORTFOLIO ∧ (headerOf fB).magic =
    MAGIC_PORTFOLIO) (linked : (marketOf m).dex = dexKey ∧ (headerOf fA).dex = dexKey ∧ (headerOf fB).dex = dexKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat) (idxA : UInt64)
    (idxALt : idxA.toNat < 8) (firstA : firstMatchingLeg fA idxA (marketOf m).marketId)
    (targetA : let l := legOf fA idxA.toNat
    l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settledA : settledLeg (legOf fA idxA.toNat) (marketOf m)) (ol : (marketOf m).oiLong = 0)
    (os : (marketOf m).oiShort = 0) (rbEq : (legOf fA idxA.toNat).rawBasis =
    (if (legOf fA idxA.toNat).side = SIDE_LONG then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort))
    (rbOther :
    (if (legOf fA idxA.toNat).side = SIDE_LONG then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf fA).totalMm (legOf fA idxA.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf fA).totalIm (legOf fA idxA.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf fA idxA.toNat).lockedMm.toNat ≤ (headerOf fA).totalLockedMm.toNat)
    (capFitsA : (headerOf fA).capital.toNat + (headerOf fA).totalLockedMm.toNat < 2 ^ 64) (idxB : UInt64)
    (idxBLt : idxB.toNat < 8) (firstB : firstMatchingLeg fB idxB (marketOf m).marketId)
    (targetB : let l := legOf fB idxB.toNat
    l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧ l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 <
    l.posPnl.toNat)
    (payFits : bPay m fA idxA fB idxB < 2 ^ 64) (payPool : bPay m fA idxA fB idxB ≤ (marketOf m).realizedPool.toNat)
    (payResidual : bPay m fA idxA fB idxB ≤ (dexOf d).totalResidual.toNat)
    (capFitsB : (headerOf fB).capital.toNat + bPay m fA idxA fB idxB < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + bPay m fA idxA fB idxB < 2 ^ 64)
    (pnlRemains : (legOf fB idxB.toNat).posPnl.toNat < (marketOf m).totalPosPnl.toNat)
    (pflOwner : (headerOf fB).owner = ownerKey) (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idxB →
    (legOf fB j.toNat).active = 0 ∨ (legOf fB j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((dexOf d).totalCapital + UInt64.ofNat (bPay m fA idxA fB idxB)).toNat)
    (capGe : amount.toNat ≤ ((headerOf fB).capital + UInt64.ofNat (bPay m fA idxA fB idxB)).toNat)
    (noOv : (((headerOf fB).capital + UInt64.ofNat (bPay m fA idxA fB idxB)).toNat - amount.toNat) +
      (headerOf fB).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf fB).totalIm.toNat ≤ (((headerOf fB).capital + UInt64.ofNat (bPay m fA idxA fB idxB)).toNat -
      amount.toNat) + (headerOf fB).totalLockedMm.toNat) : let lA := legOf fA idxA.toNat
    let lB := legOf fB idxB.toNat
    let M3 := resolvedAfterClear (marketOf m) lA
    let pay : UInt64 := UInt64.ofNat (payOf lB M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧ Core.dispatch
    ACC_MEM_LO (serializeTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid)
    = .ok () t ∧ AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
    (commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t) ∧
    let post := commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t
    ∃ m' d' f' vlt' dst' a', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧ post.accts pflB = some f' ∧
    post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ post.accts pflA = some a' ∧ headerOf a' =
    clearedH (headerOf fA) lA ∧ legOf a' idxA.toNat = Core.Kernels.Specs.zeroLeg ∧ marketOf m' =
    { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - lB.posPnl) } ∧
    (dexOf d').totalCapital = ((dexOf d).totalCapital + pay) - amount ∧ (headerOf f').capital =
    ((headerOf fB).capital + pay) - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount +
    amount := by
  have d4 : [dexKey, mktKey, pflA, pflB].Nodup := distinct.sublist (by simp)
  obtain ⟨⟨hdm, hdA, hdB⟩, ⟨hmA, hmB⟩, hAB⟩ : (dexKey ≠ mktKey ∧ dexKey ≠ pflA ∧ dexKey ≠ pflB) ∧
    (mktKey ≠ pflA ∧ mktKey ≠ pflB) ∧ pflA ≠ pflB := by simpa using d4
  obtain ⟨c3, tr3, cdb3, -, fr3, d3, m3, a3, hd3, hm3, ha3, od3, om3, oa3, sd3, sm3, sa3, rd3, rm3, ra3, rz3, ro3⟩ :=
    prefixClear c pid dexKey mktKey pflA d m fA hc (distinct.sublist (by simp)) hd hm hA
      ⟨owner.1, owner.2.1, owner.2.2.1⟩ ⟨size.1, size.2.1, size.2.2.1⟩ ⟨magic.1, magic.2.1, magic.2.2.1⟩
      ⟨linked.1, linked.2.1⟩ active stale idxA idxALt firstA targetA settledA ol os rbEq rbOther legsOne pnl mmFits
      imFits lockFits capFitsA
  have e3 : Market.readBytes m3.data = resolvedAfterClear (marketOf m) (legOf fA idxA.toNat) := rm3
  obtain ⟨magic3, dex3, id3, pool3, den3, pnl3⟩ := racF (marketOf m) (legOf fA idxA.toNat)
  have hB3 := (fr3 _ (Ne.symm hdB) (Ne.symm hmB) (Ne.symm hAB)).trans hB
  obtain ⟨t4, ok4, ⟨d4, m4, b4, hd4, hm4, hb4, od4, om4, ob4, sd4, sm4, sb4, rd4, rm4, rb4, rz4, ro4⟩, fr4⟩ :=
    op17_claimResolved_constructive _ pid dexKey mktKey pflB d3 m3 fB (bcdb cdb3) (distinct.sublist (by simp)) hd3 hm3
      hB3 ⟨od3, om3, owner.2.2.2⟩ ⟨sd3.trans size.1, sm3.trans size.2.1, size.2.2.2⟩
      ⟨rd3 ▸ magic.1, e3 ▸ magic3.symm ▸ magic.2.1, magic.2.2.2⟩ ⟨e3 ▸ dex3.symm ▸ linked.1, linked.2.2⟩ (e3 ▸ rfl) idxB
      idxBLt (e3 ▸ id3.symm ▸ firstB) (e3 ▸ id3.symm ▸ targetB) (e3 ▸ den3.symm ▸ pnl) (e3 ▸ payFits)
      (e3 ▸ pool3.symm ▸ payPool) (e3 ▸ rd3 ▸ payResidual) (e3 ▸ capFitsB) (e3 ▸ rd3 ▸ totalCapFits)
      (e3 ▸ pnl3.symm ▸ pnlRemains)
  obtain ⟨t, fx, tr, ok, tr', m', d', f', vlt', dst', hm', hd', hf', hv', hs', hP, tc, cap, va, da⟩ :=
    wdTail (extra := [pflA]) (P := (marketOf · = _))
      (tr3.trans (.single (agaveStep_of_dispatch_ok (bcdb cdb3) ok4 (by simp))))
      (cdb_update3 cdb3 hd3 hm3 hB3 hd4 hm4 hb4 sd4 sm4 sb4 fr4) distinct
      (fun k hk => have h : k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflA ∧ k ≠ pflB := by simpa using hk
        (fr4 k h.1 h.2.1 h.2.2.2).trans (fr3 k h.1 h.2.1 h.2.2.1))
      hd4 hb4 hm4 (e3 ▸ rm4 :) hdst hmnt hvlt ⟨od4, ob4⟩ ⟨sd4.trans (sd3.trans size.1), sb4.trans size.2.2.2⟩
      (e3 ▸ rd3 ▸ rd4 :) (e3 ▸ rb4 :) ⟨magic.1, magic.2.2.2⟩ ⟨linked.2.2, pflOwner⟩
      (rz4 ▸ by
        split
        all_goals simp [targetB.2.2.2.1]) ro4 otherFlat spl hSign totCapGe capGe noOv imOk
  exact ⟨_, t, tr, ok, tr', m', d', f', vlt', dst', a3, hm', hd', hf', hv', hs',
    (fx pflA (by simp)).trans ((fr4 _ (Ne.symm hdA) (Ne.symm hmA) hAB).trans ha3), ra3, rz3, hP, tc, cap, va, da⟩
end Prefix
end Percolator.Verify.TypedOutageExit
