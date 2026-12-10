/- Liquidation preservation across settlement, the optional SPL fee, and both liquidation modes. -/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqEnv4

namespace Percolator.Verify.TypedTradeWire2
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedVaultSpecs (VaultTokenFields token_slot_present kernel_checkToken_iff)
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedVaultWire (DirtyOK)

/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false

section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private abbrev DirtyData (b : TxSlotBundle c metas signers ix progId 7) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (j : Nat) (hj : j < metas.length), j ∈ ds ∧ NdSlot c metas signers j hj ∧
    inSpanNat (b.dataPtr j) ((c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) x

private theorem dirty_lift {b : TxSlotBundle c metas signers ix progId 7} {ds : List Nat} {x : Ptr}
    (h : b.inDirtyDataSlots ds x) : DirtyData b ds x := by
  obtain ⟨i, mem, nd, lo, hi⟩ := h
  exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, mem, b.hNonDup i nd, lo, hi⟩

private theorem span7_dirty {b : TxSlotBundle c metas signers ix progId 7}
    (b8 : TxSlotBundle c metas signers ix progId 8) (canon : b8.nonDup 7 = true)
    (hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size = PflOff.size.toNat)
    {x : Ptr} (hx : inSpan (AccountView.dataPtr (b8.slotPtr 7)) PflOff.size x) : DirtyData b [7, 0, 1, 2] x := by
  have h8 := b8.hLen
  have eqD : AccountView.dataPtr (b8.slotPtr 7) = b.dataPtr 7 := rfl
  rw [eqD] at hx
  exact ⟨7, by omega, List.Mem.head _, b8.hNonDup 7 canon, hx.1,
    Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq hz7.symm) (Nat.le_add_right _ _)) _)⟩

private theorem slot_avoid (b : TxSlotBundle c metas signers ix progId 7) {ds0 ds1 : List Nat} {j : Nat}
    (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {x : Ptr} (hxF : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (hx0 : j ∉ ds0 ∨ x.toNat < (b.slotPtr j).toNat + 88) :
    ¬ ((DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
  have info := serializeTx_slot_info c metas signers ix progId b.hB hj ndj
  have hsj : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
  rintro ((⟨i, hi, mi, ndi, hit⟩ | ⟨i, mi, ndi, hit⟩) | low)
  · by_cases eq : i = j
    · subst eq
      rcases hx0 with clean | h88
      · exact clean mi
      have hhi : (b.slotPtr i).toNat + 88 + _ + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
      have hd : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have h2 := hit.1
      rw [hd] at h2
      omega
    · have ii := serializeTx_slot_info c metas signers ix progId b.hB hi ndi
      have ihi : (b.slotPtr i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := ii.2.1
      have hd : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
      refine inSlotFull_disjoint_of_ne c metas signers ix progId b.hB hi hj eq ndi ndj (hsj ▸ hxF) ?_
      have hsi : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := rfl
      unfold inSlotFull
      unfold inSpanNat at hit
      rw [← hsi]
      exact ⟨by omega, by omega⟩
  · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hj
      (fun eq => c1 (eq ▸ mi)) (b.hNonDup i ndi) ndj (hsj ▸ hxF) hit
  · exact Nat.not_lt_of_ge (Nat.le_trans info.1 (hsj ▸ hxF).1) low

private theorem mem_clean {b : TxSlotBundle c metas signers ix progId 7} {ds0 ds1 : List Nat} {s0 s1 : SvmState}
    (fr : MemStackOr s0 s1 (fun x => (DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat))
    {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {w : Nat} (nw : j ∉ ds0 ∨ w = 88) (fit : w ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size)
    {x : Ptr} (hx : inSpanNat (b.slotPtr j) w x) : s1.mem x = s0.mem x :=
  fr x fun h => h.elim (fun st => Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    (Nat.le_trans (serializeTx_slot_info c metas signers ix progId b.hB hj ndj).1 hx.1)) st)
    (slot_avoid b hj ndj c1 ⟨hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left (Nat.le_trans fit (Nat.le_add_right _ _)) _)⟩
      (nw.elim Or.inl fun hw => Or.inr (hw ▸ hx.2)))

private theorem data_clear {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)

private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])

private theorem transfer_slots {b : TxSlotBundle c metas signers ix progId 7} {i j : Fin 7}
    (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) {x : Ptr}
    (written : SplTransferFootprintGen (b.slotPtr i.val) (b.slotPtr j.val) x) : b.inDirtySlots [j.val, i.val] x := by
  have inside {k : Fin 7} {p w : Ptr} (mem : k.val ∈ [j.val, i.val]) (nd : b.nonDup k = true)
      (r : FrameAuto.WithinSlot b k p w) (hit : inSpan p w x) : b.inDirtySlots [j.val, i.val] x :=
    ⟨k, mem, nd, Nat.le_trans r.1 hit.1, Nat.lt_of_lt_of_le hit.2 r.2⟩
  rcases written with src | dst | src | dst
  · exact inside (by simp) ndi (FrameAuto.slot_data_subspan ndi (Nat.le_trans (by decide) (Nat.le_add_left _ _))) src
  · exact inside (by simp) ndj (FrameAuto.slot_data_subspan ndj (Nat.le_trans (by decide) (Nat.le_add_left _ _))) dst
  · exact inside (by simp) ndi
      (FrameAuto.slot_subspan (off := ABI.accLamportsOffset) ndi (Nat.le_trans (by decide) (Nat.le_add_left 10240 _)))
      src
  · exact inside (by simp) ndj
      (FrameAuto.slot_subspan (off := ABI.accLamportsOffset) ndj (Nat.le_trans (by decide) (Nat.le_add_left 10240 _)))
      dst

private theorem key_ne {w : TypedWorld} (hInv : w.Inv c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩ <;> rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ hvI.2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)

private theorem tok_commit {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} (nd : b.nonDup i = true) {post t : SvmState} (hz : (b.acct i).data.size = 165)
    (hw : metaIsWritable metas (b.key i) = true) (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner) (mint : splMint t (b.slotPtr i.val) = (b.acct i).splMint)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧ a'.splMint = splMint t (b.slotPtr i.val) ∧
      a'.splOwner = splOwner t (b.slotPtr i.val) ∧ a'.splAmount = splBalance t (b.slotPtr i.val) ∧
      a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧ a'.splState = splState t (b.slotPtr i.val) ∧
      DirtyOK w c (commitTx c metas signers post) (b.key i) := by
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := hSame
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253) (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner
  let a := readChainAcctFromSlot post (b.key i) (b.slotPtr i.val) (b.acct i).executable
  have bytes : a.data = readByteArray post (b.dataPtr i.val) 165 := by
    change readByteArray post _ (post.readU64 _).toNat = _
    rw [len]
    rfl
  have fields : VaultTokenFields.readBytes a.data = VaultTokenFields.read t (b.dataPtr i.val) := by
    apply (svm_codec VaultTokenFields : TypedStructCodec VaultTokenFields).readBytes_eq
    · exact (b.slot_spanValid nd).1.mono (hz.symm ▸ (by decide : VaultTokenFields.size.toNat ≤ 165))
    · intro off small
      have hb := (b.slot_info nd).2.1
      have hd : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have fit : off < 165 := Nat.lt_of_lt_of_le small (by decide)
      refine (bytes ▸ byteArrayRead_readByteArray post _ 165 off fit).trans (hSame _ ?_)
      unfold inSpanNat
      rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
      omega
  have postMint : a.splMint = splMint t (b.slotPtr i.val) := congrArg VaultTokenFields.mint fields
  have head (v : ChainAcct) : v.splMint.w0.toUInt32 = byteArrayReadU32 v.data 0 := by
    change ((byteArrayReadU32 v.data 0).toUInt64 ||| ((byteArrayReadU32 v.data 4).toUInt64 <<< 32)).toUInt32 = _
    have hi (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      ext k hk
      simp [UInt64.toBitVec_toUInt32]
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, hi, UInt32.or_zero]
  have bsz : a.data.size = 165 := bytes ▸ readByteArray_size ..
  have magic := (head a).symm.trans ((congrArg (fun p : Pubkey => p.w0.toUInt32) (postMint.trans mint)).trans (head _))
  have lk := commitTx_writable_at_slot c metas signers post hw (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  exact ⟨a, lk, own, bsz, postMint, congrArg VaultTokenFields.wallet fields, congrArg VaultTokenFields.amount fields,
    congrArg VaultTokenFields.delegateOpt fields, congrArg VaultTokenFields.state fields,
    .sized (token_slot_present hz) lk (hz ▸ by decide) (bsz ▸ by decide) (bsz ▸ by decide)
      fun hr => ⟨own.trans hr.1, bsz ▸ by decide, magic.trans hr.2.2⟩⟩

private theorem portfolio_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  exact .of_lookups old rd.lookup
    (fun hm => absurd (hm.2.1.symm.trans ((rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1))
      (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key)))
    (fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide))
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))

private theorem market_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsMktAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (Market.read t (b.dataPtr i.val)).dex = (mktOf a).dex)
    (magic : (Market.read t (b.dataPtr i.val)).magic = (mktOf a).magic)
    (keep : (mktOf a).dex = w.dexKey → MktGlobalInv (Market.read t (b.dataPtr i.val)) ∧
      mktFrozenFields (Market.read t (b.dataPtr i.val)) = mktFrozenFields (mktOf a)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  have read := rd.readStruct (svm_codec Market) (eq ▸ Nat.le_of_eq typed.2.1.symm)
  change mktOf ((commitTx c metas signers t).acctOrEmpty (b.key i)) = Market.read t (b.dataPtr i.val) at read
  have size := rd.data_size_eq.trans ((congrArg (·.data.size) eq).trans typed.2.1)
  have sameDex := (congrArg Market.dex read).trans link
  exact .of_lookups old rd.lookup (fun _ key => read ▸ (keep (sameDex ▸ key)).1)
    (fun hp => absurd (size.symm.trans hp.2.1) (by decide))
    (fun _ key => .inl ⟨⟨rd.owner_eq.trans ((congrArg ChainAcct.owner eq).trans typed.1), size,
      (congrArg Market.magic read).trans (magic.trans typed.2.2)⟩, sameDex.trans key, read ▸ (keep key).2⟩)
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))

private def TrackedPost (d m p : Ptr) (s t : SvmState) (fee : Nat) : Prop :=
  MktGlobalInv (Market.read t m) ∧ DexBucketsConserved (Dex.read t d) ∧ GSum t p ∧
    mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read t d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read t d).vaultPda = (Dex.read s d).vaultPda ∧
    (Dex.read t d).vaultBalance.toNat + fee = (Dex.read s d).vaultBalance.toNat

private structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  dexNe : ∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.dexKey
  splCommit : ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j ∈ dsS), DirtyOK w c (commitTx c metas signers sPost)
      (b.key ⟨j, by rcases hdsS j hj with rfl | rfl <;> omega⟩)) ∧
    (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
      ((∀ j (hj : j ∈ dsS), b.key ⟨j, by rcases hdsS j hj with rfl | rfl <;> omega⟩ ≠ w.vaultKey) →
        ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
          a'.owner = vA.owner ∧ a'.data = vA.data) →
      vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
        v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
        (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
         else vA.splAmount.toNat ≤ v'.splAmount.toNat))
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨
    x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) → GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
    TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee
  act : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0
  room : StackRoom sFee 456

private theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ ds fee, FeeStage w b hCpi sFee slotIdx ds fee := by
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  have hds := size_le (b := b) (i := 0) accounts.hD accounts.szD
  have hms := size_le (b := b) (i := 1) accounts.hM accounts.szM
  have hfs := size_le (b := b) (i := 2) accounts.hP accounts.szP
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], 0, nofun, nofun, fun _ _ => ⟨nofun, fun vA _ keepV init del => ?_⟩,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI, fun mk dx gs =>
        ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, prefixSum gs, (hK mk dx).2.1, (hK mk dx).2.2.1, (hK mk dx).2.2.2.1,
          congrArg UInt64.toNat (hK mk dx).2.2.2.2.1⟩, hAct, room.mono (by omega)⟩
    obtain ⟨v', hv', ow, da⟩ := keepV nofun
    obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
    exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, by
      rw [bl]
      split <;> simp⟩
  · have hDex := ctxD.rd
    have hMkt := ctxD.rm
    have hActD := (congrArg Leg.active ctxD.rl).trans active
    have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    have ⟨hTok, vaultKey⟩ : b.key 6 = splTokenProgId ∧ (b.key 0 = w.dexKey → b.key 5 = w.vaultKey) := by
      unfold checkDexVaultAndMint at hVM
      iterate 3 svm_peel hVM
      obtain ⟨⟨⟩, _, tok, hVM⟩ := (bind_ok_iff ..).mp hVM
      obtain ⟨k6, rfl⟩ := (kernel_checkToken_iff ..).mp tok
      obtain ⟨_, hVM⟩ := PeelFrameAuto.bind_requireKeyEq_ok hVM
      obtain ⟨hv, -⟩ := (requireKeyEq_ok_iff ..).mp hVM
      refine ⟨(keyPtr_read_cpi b hCpi (hnd 6)).symm.trans k6, fun sameDex => ?_⟩
      obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
      obtain rfl : dA = accounts.oD := Option.some.inj (hdA.symm.trans (sameDex ▸ accounts.hD))
      exact (keyPtr_read_cpi b hCpi (i := 5) (hnd 5)).symm.trans
        (hv.trans ((congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix w.progId hCpi)
          (b.dataPtr 0)).trans accounts.rdD.symm)).trans hVk))
    let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      frame.weaken fun _ ⟨i, mem, _, span⟩ => ⟨i, by simpa using mem, hnd i, span⟩
    have ctx := TransferContext.of_bundle slots frameD
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    obtain ⟨post, cpiFrame, priv, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
    obtain ⟨hSW, hDW, ownsSrc, ownsDst, lenSrc, lenDst, -⟩ := post.pre
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
    have z5 : (b.acct 5).data.size = 165 :=
      (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
    have z3 : (b.acct 3).data.size = 165 :=
      (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
    have tokRd {i : Fin 7} (clean : i.val ∉ [0, 1, 2]) (hz : (b.acct i).data.size = 165) :
        VaultTokenFields.read sD (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data :=
      have spanV := FrameAuto.slot_spanValid
        (FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le (hz ▸ by decide))) (hnd i)
      (VaultTokenFields.read_eq_of_mem_agree spanV (frame.accMemUnchanged spanV fun _ hx =>
        data_clear (hnd i) clean (hz ▸ by decide) _ hx ∘ Or.inl ∘ b.inDirtyDataSlots_sub_inDirtySlots)).trans
        (VaultTokenFields.readBytes_eq_read_pre b (hnd i) (hz ▸ by decide)).symm
    have r5 := tokRd (by decide) z5
    have r3 := tokRd (by decide) z3
    have hdrEq (i : Fin 7) := WireAuto.CpiBufAuto.HdrEq.of_unchanged
      ((WireAuto.CpiBufAuto.inAccMem_slot (b := b) (hnd i)).spanValid (sz := 88)
        (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))) (hdrU i)
    have wr {i : Fin 7} (hiw : sD.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
        metaIsWritable metas (b.key i) = true :=
      ((b.slot_info (hnd i)).2.2.2.2.2.2.2.2.1).mp fun hz => hiw ((hdrEq i).isWritable.trans hz)
    have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [3, 5] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      (cpiFrame.mem.to_memStackOr hb.2).weaken fun _ h => h.elim Or.inr (Or.inl ∘ transfer_slots (hnd 5) (hnd 3))
    have footS : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨
        b.inDirtySlots [3, 5] x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)
    have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (data_clear (ds := [3, 5]) (hnd 0) (by decide) hds)
    have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (data_clear (ds := [3, 5]) (hnd 1) (by decide) hms)
    obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (data_clear (ds := [3, 5]) (hnd 2) (by decide) hfs)
    have hRoomFee : StackRoom sFee 456 :=
      StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
          cpiFrame.spLe⟩
    have dmidD : DMId sFeeIn sD (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
      ⟨hDex ▸ rfl, hMkt ▸ rfl, hMkt ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
    refine ⟨[3, 5], liqFee.toNat, fun j h => by simpa using h, fun j hj mem eq => ?_, ?_, footS,
      hI.trans (dmidD.trans (dmid_of_reads eD eM eH)), ?_, by rwa [eL slotIdx hi, hActD], hRoomFee⟩
    · rcases (by simpa using mem : j = 3 ∨ j = 5) with rfl | rfl
      · exact (key_ne hInv (token_slot_present z3) z3).2 (by decide) eq
      · exact (key_ne hInv (token_slot_present z5) z5).2 (by decide) eq
    · intro sPost ds tail ds37
      have sameTok {i : Fin 7} (clean : i.val ∉ ds) (hz : (b.acct i).data.size = 165) (x : Ptr)
          (hx : inSpanNat (b.slotPtr i.val) 253 x) : sPost.mem x = sFee.mem x :=
        mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
          (b.hNonDup i (hnd i)) nofun (Or.inl clean) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
      have mintEq {i : Fin 7} (rI : VaultTokenFields.read sD (b.dataPtr i.val) =
          VaultTokenFields.readBytes (b.acct i).data)
          (eq : splMint sFee (b.slotPtr i.val) = readPubkey sD (AccountView.dataPtr (b.slotPtr i.val))) :
          splMint sFee (b.slotPtr i.val) = (b.acct i).splMint := by
        have rm : readPubkey sD (b.dataPtr i.val + 0) = (b.acct i).splMint := congrArg VaultTokenFields.mint rI
        rw [UInt64.add_zero] at rm
        exact eq.trans rm
      have m5 := mintEq r5 (post.srcMint.trans post.pre.2.2.2.2.2.2.2.2.1.symm)
      have m3 := mintEq r3 (post.dstMint.trans post.pre.2.2.2.2.2.2.2.2.2.symm)
      obtain ⟨sA, hsGet, hsOw, hsSz, hsMint, hsWl, hsAm, hsDl, hsSt, hsDok⟩ :=
        tok_commit (w := w) (i := 5) (hnd 5) z5 (wr hSW) post.srcLen
          (post.srcOwner.trans (ownsSrc.symm.trans (hdr 5).2.1)) m5
          (sameTok (fun h => by rcases ds37 5 h with h | h <;> omega) z5)
      obtain ⟨dA2, hdGet, hdOw, hdSz, hdMint, hdWl, hdAm, hdDl, hdSt, hdDok⟩ :=
        tok_commit (w := w) (i := 3) (hnd 3) z3 (wr hDW) post.dstLen
          (post.dstOwner.trans (ownsDst.symm.trans (hdr 3).2.1)) m3
          (sameTok (fun h => by rcases ds37 3 h with h | h <;> omega) z3)
      obtain ⟨-, funded, noOv, debit, credit⟩ := post.effect.2.resolve_left (fun h => ctx.distinct h.1)
      have b5 : splBalance sD (b.slotPtr slots.source.val) = (b.acct 5).splAmount :=
        congrArg VaultTokenFields.amount r5
      have b3 : splBalance sD (b.slotPtr slots.destination.val) = (b.acct 3).splAmount :=
        congrArg VaultTokenFields.amount r3
      refine ⟨fun j hj => by
          rcases (by simpa using hj : j = 3 ∨ j = 5) with rfl | rfl
          · exact hdDok
          · exact hsDok,
        fun vA hvA keepV init del => ?_⟩
      by_cases same : b.key 0 = w.dexKey
      · have k5 := vaultKey same
        obtain rfl : b.acct 5 = vA := (congrArg c.acctOrEmpty k5).trans (acctOrEmpty_eq_of_lookup hvA)
        simp only [same, ↓reduceIte]
        refine ⟨sA, k5 ▸ hsGet, ⟨hsOw.trans ((hdr 5).2.1.symm.trans ownsSrc), hsSz, hsSt.trans post.srcState⟩,
          hsMint.trans m5, hsWl.trans (post.srcOwnerKept.trans (congrArg VaultTokenFields.wallet r5)),
          hsDl.trans (post.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt r5).trans del)), ?_⟩
        rw [hsAm]
        change (splBalance sFee (b.slotPtr slots.source.val)).toNat + liqFee.toNat = (b.acct 5).splAmount.toNat
        rw [debit, b5, MathAuto.toNat_sub_eq (show liqFee.toNat ≤ (b.acct 5).splAmount.toNat from b5 ▸ funded)]
        exact Nat.sub_add_cancel (b5 ▸ funded)
      have srcNe : b.key 5 ≠ w.vaultKey := fun k5 => by
        have nsig : sD.mem (b.slotPtr slots.authority.val + ABI.accIsSignerOffset) = 0 :=
          Classical.byContradiction fun h => (k5 ▸ w.vaultKey_not_mem_signers hSig)
            ((b.slot_info (hnd 5)).2.2.2.2.2.2.2.1.mp fun hz => h ((hdrEq 5).isSigner.trans hz))
        obtain ⟨der, -⟩ := priv.2.2 nsig
        have dom := hScope rfl (Nat.lt_of_lt_of_le (by decide) b.hLen) (Dex.read sFeeIn (b.dataPtr 0)).vaultBump
        change w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (b.key 0)
          (Dex.read sFeeIn (b.dataPtr 0)).vaultBump) at dom
        have s0 : readPubkey sD (b.slotPtr (0 : Fin 7).val + ABI.accKeyOffset) = b.key 0 := (hdr 0).1
        have hAuth : accKey sD (b.slotPtr slots.authority.val) = b.key 5 := (hdr 5).1
        rw [s0, hCallerD, hAuth, k5] at der
        exact same (w.vaultPdaTargetSeedUnique _ _ dom der).1
      simp only [same, ↓reduceIte]
      by_cases k3 : b.key 3 = w.vaultKey
      · obtain rfl : b.acct 3 = vA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hvA)
        refine ⟨dA2, k3 ▸ hdGet, ⟨hdOw.trans ((hdr 3).2.1.symm.trans ownsDst), hdSz, hdSt.trans post.dstState⟩,
          hdMint.trans m3, hdWl.trans (post.dstOwnerKept.trans (congrArg VaultTokenFields.wallet r3)),
          hdDl.trans (post.dstDelegate.trans ((congrArg VaultTokenFields.delegateOpt r3).trans del)), ?_⟩
        rw [hdAm]
        change (b.acct 3).splAmount.toNat ≤ (splBalance sFee (b.slotPtr slots.destination.val)).toNat
        rw [credit, b3, MathAuto.toNat_add_eq (show (b.acct 3).splAmount.toNat + liqFee.toNat < 2 ^ 64 from b3 ▸ noOv)]
        exact Nat.le_add_right _ _
      · obtain ⟨v', hv', ow, da⟩ := keepV fun j hj => by
          rcases (by simpa using hj : j = 3 ∨ j = 5) with rfl | rfl
          · exact k3
          · exact srcNe
        obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
        exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, bl ▸ Nat.le_refl _⟩
    · intro market dex gs
      have keep := hK market dex
      have hSubC : liqFee.toNat ≤ (Dex.read sFeeIn (b.dataPtr 0)).totalCapital.toNat := C
      have hSubV : liqFee.toNat ≤ (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance.toNat := V
      have bck : (feeDex (Dex.read sFeeIn (b.dataPtr 0)) liqFee).vaultBalance.toNat + liqFee.toNat =
          (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance.toNat ∧
          (DexBucketsConserved (Dex.read sFeeIn (b.dataPtr 0)) →
            DexBucketsConserved (feeDex (Dex.read sFeeIn (b.dataPtr 0)) liqFee)) := by
        simp only [feeDex, DexBucketsConserved]
        rw [MathAuto.toNat_sub_eq hSubC, MathAuto.toNat_sub_eq hSubV]
        omega
      have eDf := eD.trans hDex
      exact ⟨(eM.trans hMkt) ▸ keep.1, eDf ▸ bck.2 keep.2.2.2.2.2, gsum_frame pf cpiMem
          (data_clear (ds := [3, 5]) (hnd 2) (by decide) hfs) (sum (prefixSum gs)),
        (eM.trans hMkt) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
        (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
          (bck.1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩

private theorem finish_tail {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64} {mode side : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have eqK0 : P.b.key 0 = b.key 0 := rfl
  have eqD0 : P.b.dataPtr 0 = b.dataPtr 0 := rfl
  have eqD1 : P.b.dataPtr 1 = b.dataPtr 1 := rfl
  have eqD2 : P.b.dataPtr 2 = b.dataPtr 2 := rfl
  have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
  have dexRead : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    P.rdD.trans (eqD0 ▸ (dmp_dex_mem preMem (b.dataPtr 0)).symm)
  have marketRead : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    P.rdM.trans (eqD1 ▸ (dmp_mkt_mem preMem (b.dataPtr 1)).symm)
  have pflRead : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    chain_hdr_eq_read P.pf.vp (eqD2 ▸ P.agP)
  have mdex : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).dex = b.key 0 :=
    (congrArg Market.dex (eqD1 ▸ dmp_mkt_mem preMem (b.dataPtr 1))).trans (P.mktDex.trans eqK0)
  have pdex : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
    (congrArg PortfolioHeader.dex (eqD2 ▸ dmp_hdr_mem preMem (b.dataPtr 2))).trans (P.pflDex.trans eqK0)
  have hL := b.hLen
  have hds := size_le (b := b) (i := 0) P.hD P.szD
  have hms := size_le (b := b) (i := 1) P.hM P.szM
  have hfs := size_le (b := b) (i := 2) P.hP P.szP
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have charged (same : b.key 0 = w.dexKey) :
      TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee := by
    obtain ⟨a, _, hd, _, _, cons, _, _, _, _, _, _, markets, portfolios⟩ := id hInv
    obtain rfl : a = P.oD := Option.some.inj (hd.symm.trans (same ▸ eqK0 ▸ P.hD))
    exact FS.keeps (marketRead ▸ markets _ _ P.hM ⟨P.ownM, P.szM, P.magM⟩
        ((congrArg Market.dex marketRead).trans mdex |>.trans same))
      (dexRead ▸ cons) (dmp_gsum_of_pflMmExact pflRead (fun j hj => chain_leg_eq_read pf.vp (eqD2 ▸ P.agP) hj)
        (portfolios _ _ P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
          ((congrArg PortfolioHeader.dex pflRead).trans pdex |>.trans same)))
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (clean : j ∉ dsS) :
      AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean FS.foot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices body : ∃ ds, MemStackOr sFee sPost (DirtyData b ds) ∧ (∀ j ∈ ds, j < 3 ∨ j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ds → 3 ≤ j → (metas[j]'hj).key ≠ w.vaultKey) ∧
      (b.key 0 ≠ w.dexKey → ∀ j (hj : j < metas.length), j ∈ ds → 3 ≤ j → (metas[j]'hj).key ≠ w.dexKey) ∧
      (∀ j (hj : j < metas.length), j ∈ ds → 3 ≤ j →
        (NdSlot c metas signers j hj → AccMemUnchanged b.sPre sPost (b.slotPtr j) 88) →
        DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
      DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (b.key 0 = w.dexKey → TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost fee) by
    obtain ⟨ds, tail, dsSub, extraV, extraD, extra, ident, kept⟩ := body
    let post := commitTx c metas signers sPost
    have hdr (j : Nat) (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (noFee : j ∉ dsS) :
        AccMemUnchanged b.sPre sPost (b.slotPtr j) 88 :=
      (feeHdr hj ndj noFee).trans fun _ hx =>
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun (Or.inr rfl)
          (Nat.le_add_right _ _) hx).symm
    have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
      (TxCommitFrame.readback_of_header (b := b) (i := i) ⟨hnd i, wr⟩
        (hdr i.val (by omega) (nd i.val i.isLt) (fun h => absurd (FS.hdsS i.val h) (by omega)))).1
    have rd := read 0 (by decide) P.wD
    obtain ⟨splDok, splOut⟩ := FS.splCommit tail dsSub
    have good (j : Nat) (hj : j < metas.length) (mem : j ∈ [0, 1, 2] ++ ds ++ dsS) :
        DirtyOK w c post (metas[j]'hj).key := by
      by_cases small : j < 3
      · rcases j with _ | _ | _ | j
        · have size := rd.data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)
          exact .sized P.hD rd.lookup (P.szD ▸ by decide) (size ▸ by decide) (size ▸ by decide)
            fun hr => absurd (P.magD.symm.trans hr.2.2) (by decide)
        · exact market_dirty (b := b) (i := 1) P.hM ⟨P.ownM, P.szM, P.magM⟩ (read 1 (by decide) P.wM)
            (ident.2.2.1.trans (congrArg Market.dex marketRead.symm))
            (ident.2.1.trans (congrArg Market.magic marketRead.symm)) fun key =>
            let out := kept (mdex.symm.trans ((congrArg Market.dex marketRead).symm.trans key))
            ⟨out.1, out.2.2.2.1.trans (congrArg mktFrozenFields marketRead.symm)⟩
        · exact portfolio_dirty (b := b) (i := 2) P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
            (read 2 (by decide) P.wP) (ident.2.2.2.2.trans (congrArg PortfolioHeader.dex pflRead.symm))
            fun key => (kept (pdex.symm.trans ((congrArg PortfolioHeader.dex pflRead).symm.trans key))).2.2.1
        · omega
      rcases List.mem_append.mp mem with mem | fs
      · exact extra j hj ((List.mem_append.mp mem).resolve_left fun h => small (lt3 h)) (by omega)
          fun ndj => hdr j hj ndj fun h =>
            absurd (FS.hdsS j h) (by rcases dsSub j ((List.mem_append.mp mem).resolve_left fun h =>
              small (lt3 h)) with h2 | rfl <;> omega)
      · exact splDok j fs
    have footAll : MemStackOr b.sPre sPost
        (fun x => (DirtyData b ([0, 1, 2] ++ ds) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      (FS.foot.trans tail).weaken fun _ h =>
        h.elim (Or.imp_left (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩))
          fun ⟨j, hj, m, n, s⟩ => Or.inl (Or.inl ⟨j, hj, List.mem_append_right _ m, n, s⟩)
    have avoidDirty : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ds ++ dsS ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ds) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun j hj ndj clean x hx => slot_avoid b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
    have ac : AgaveAuto.AccountFrame c post
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ds ++ dsS ∧ (metas[j]'hj).key = k) :=
      accountFrame_of_avoid (pid := w.progId) b.hB rfl footAll avoidDirty
    apply TypedVaultWire.stepFacts_core hInv _ (fun k a clean ha =>
      (ac.present k a clean ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ac.absent
      fun _ ⟨j, hj, mem, keyEq⟩ => keyEq ▸ good j hj mem
    intro dA vA hdA hvA typed vaultKey buckets init mint owner delegate back
    have cleanOf {k : Pubkey} (n0 : b.key 0 ≠ k) (n1 : b.key 1 ≠ k) (n2 : b.key 2 ≠ k)
        (nDs : ∀ j (hj : j < metas.length), j ∈ ds → 3 ≤ j → (metas[j]'hj).key ≠ k)
        (nSpl : ∀ j (hj : j ∈ dsS), (metas[j]'(by rcases FS.hdsS j hj with rfl | rfl <;> omega)).key ≠ k) :
        ¬ ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ds ++ dsS ∧ (metas[j]'hj).key = k := by
      rintro ⟨j, hj, mem, rfl⟩
      by_cases small : j < 3
      · rcases j with _ | _ | _ | j
        · exact n0 rfl
        · exact n1 rfl
        · exact n2 rfl
        · omega
      rcases List.mem_append.mp mem with mem | fs
      · exact nDs j hj ((List.mem_append.mp mem).resolve_left fun h => small (lt3 h)) (by omega) rfl
      · exact nSpl j fs rfl
    have notV (nSpl : ∀ j (hj : j ∈ dsS), b.key ⟨j, by rcases FS.hdsS j hj with rfl | rfl <;> omega⟩ ≠ w.vaultKey) :
        ∃ a', post.accts w.vaultKey = some a' ∧ a'.owner = vA.owner ∧ a'.data = vA.data :=
      (ac.present w.vaultKey vA (cleanOf ((key_ne hInv P.hD P.szD).1 (by decide))
        ((key_ne hInv P.hM P.szM).1 (by decide)) ((key_ne hInv P.hP P.szP).1 (by decide)) extraV nSpl) hvA).imp
        fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
    obtain ⟨v', hv', typedV, mintV, ownerV, delV, balV⟩ := splOut vA hvA notV init delegate
    by_cases same : b.key 0 = w.dexKey
    · obtain rfl : dA = P.oD := Option.some.inj (hdA.symm.trans (same ▸ P.hD))
      obtain ⟨_, cons, _, _, quote, pda, vbal⟩ := kept same
      have dr : dexOf (post.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
        rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
      have orig : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
      have dx : IsDexAcct w.progId (post.acctOrEmpty (b.key 0)) :=
        ⟨rd.owner_eq.trans (orig ▸ P.ownD), rd.data_size_eq.trans (orig ▸ P.szD),
          (congrArg Dex.magic dr).trans (ident.1.trans ((congrArg Dex.magic dexRead.symm).trans P.magD))⟩
      rw [ite_eq_left same] at balV
      have eqQ := (congrArg Dex.quoteMint dr).trans (quote.trans (congrArg Dex.quoteMint dexRead.symm))
      refine ⟨_, v', same ▸ rd.lookup, dx, (congrArg Dex.vaultPda dr).trans
        (pda.trans ((congrArg Dex.vaultPda dexRead.symm).trans vaultKey)), dr ▸ cons, eqQ,
        hv', typedV, mintV.trans (mint.trans eqQ.symm), ownerV.trans owner, delV, ?_, ?_, nofun⟩
      rw [dexRead] at back
      all_goals simp only [dr, dexRead]
      all_goals omega
    · have cleanD := cleanOf same ((key_ne hInv P.hM P.szM).2 (by decide)) ((key_ne hInv P.hP P.szP).2 (by decide))
        (extraD same) fun j hj => FS.dexNe j (by rcases FS.hdsS j hj with rfl | rfl <;> omega) hj
      obtain ⟨d', hd', dow, dda, _⟩ := ac.present w.dexKey dA cleanD hdA
      have dexEq : dexOf d' = dexOf dA := congrArg Dex.readBytes dda
      rw [ite_eq_right same] at balV
      exact ⟨d', v', hd', ⟨dow.trans typed.1, dda ▸ typed.2.1, (congrArg Dex.magic dexEq).trans typed.2.2⟩,
        dexEq ▸ vaultKey, dexEq ▸ buckets, congrArg Dex.quoteMint dexEq,
        hv', typedV, (congrArg Dex.quoteMint dexEq).symm ▸ mintV.trans mint, ownerV.trans owner, delV,
        Nat.le_trans (congrArg Dex.vaultBalance dexEq ▸ back) balV,
        Nat.add_le_add balV (Nat.le_of_eq (congrArg (·.vaultBalance.toNat) dexEq)), nofun⟩
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) := by
      have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
      have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
          x.toNat < (b.slotPtr 6).toNat := by
        obtain ⟨j, mem, ndj, _, stop⟩ := hit
        have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
        rcases TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6) with left | right
        · rw [← Nat.add_assoc, ← Nat.add_assoc] at stop
          exact Nat.lt_of_lt_of_le stop left
        · have eq6 : (b.slotPtr (6 : Fin 7).val) = b.slotPtr 6 := rfl
          have lt1 : (b.slotPtr (6 : Fin 7).val).toNat < (b.slotPtr j.val).toNat := by omega
          exact absurd (Nat.le_trans lt1 (eq6 ▸ mono)) (Nat.lt_irrefl _)
      exact FS.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
          (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
            (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
          (below fun j hj => by rcases FS.hdsS j hj with h | h <;> omega)), Nat.not_lt_of_ge above⟩⟩)
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => by rcases FS.hdsS 0 h with h | h <;> omega)).1 hN hn9 pf hds hms hfs hlq hG
    have h8 := b8.hLen
    have nd7 : NdSlot c metas signers 7 (by omega) := b8.hNonDup 7 ts.canonical
    obtain ⟨oQ, eQ, typed, hdrQ, legsQ⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := mode1_rest pf hi ts.frame FS.room rest
    have tail : MemStackOr sFee sPost (DirtyData b [7, 0, 1, 2]) := hU2.2.2.2.weaken fun x hx => by
      have victim (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [7, 0, 1, 2] x :=
        let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
        ⟨j, hj, List.mem_cons_of_mem _ mem, nj, lo, hi⟩
      rcases hx with h | h | h | h
      · exact victim h
      · exact victim (.inl h)
      · exact victim (.inr (.inl h))
      · exact span7_dirty b8 ts.canonical hz7 h
    have is7 {j : Nat} (mem : j ∈ [7, 0, 1, 2]) (l : 3 ≤ j) : j = 7 :=
      (List.mem_cons.mp mem).resolve_right fun h => absurd (lt3 h) (by omega)
    refine ⟨[7, 0, 1, 2], tail, fun j h => (List.mem_cons.mp h).elim (fun e => .inr e) (fun t => .inl (lt3 t)),
      fun j hj mem l => is7 mem l ▸ n7, fun _ j hj mem l => is7 mem l ▸ n7d,
      fun j hj mem l header => ?_, FS.id.trans hU2.1, fun same => ?_⟩
    · obtain rfl := is7 mem l
      refine portfolio_dirty eQ typed (TxCommitFrame.readback_of_header (b := b8) (i := 7)
        ⟨ts.canonical, ts.writable⟩ (header nd7)).1 (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm))
        fun key => ?_
      have kept := charged (ts.dex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans key))
      exact hQgs kept.1 kept.2.1 (dmp_gsum_of_pflMmExact hdrQ legsQ ((uPred_old w hInv _ _ eQ).2 ⟨typed, key⟩))
    · obtain ⟨m1, c1, g1, k1, q1, v1, balance⟩ := charged same
      obtain ⟨m2, c2, k2, q2, v2⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act g1, k2.trans k1, q2.trans q1, v2.trans v1,
        (congrArg (·.toNat + fee) hU2.2.2.1).trans balance⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, _, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine ⟨[0, 1, 2], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd P h),
      fun j h => .inl (lt3 h), fun _ _ h _ => absurd (lt3 h) (by omega),
      fun _ _ _ h _ => absurd (lt3 h) (by omega), fun _ _ h _ => absurd (lt3 h) (by omega), FS.id.trans tId,
      fun same => ?_⟩
    obtain ⟨m1, c1, g1, k1, mint, pda, balance⟩ := charged same
    obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
    exact ⟨m2, tDex ▸ c1, tG FS.act g1, k2.trans k1, tDex ▸ mint, tDex ▸ pda,
      (congrArg (·.vaultBalance.toNat + fee) tDex).trans balance⟩

end Liquidation

theorem handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun hScope
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hAct : (Leg.read sFeeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rwa [hLeg slotIdx hi, hact]
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, fee, FS⟩ := fee_stage accounts pf hnd hInv hPol hSig hScope hi room cert hAct
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  exact finish_tail (b := b) (hCpi := hCpi) (sFee := sFee) (mode := mode) (side := side)
    hnd hInv accounts pf hi hN FS hTail

#print axioms handleLiquidate_pres
end Percolator.Verify.TypedTradeWire2