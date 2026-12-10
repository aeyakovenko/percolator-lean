/- Liquidation preservation across settlement, the optional SPL fee, and both liquidation modes. -/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqEnv4
namespace Percolator.Verify.TypedTradeWire2
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Core.Kernels.Specs.InvMkt LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto

open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq)

section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
/-- Numeric wire-layout facts used in the slot disjointness proofs. -/
private theorem lomega_facts : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 ∧ (40 : UInt64).toNat = 40 ∧
    (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧ (80 : UInt64).toNat = 80 ∧ (88 : UInt64).toNat = 88 ∧
    (253 : UInt64).toNat = 253 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 ∧ ABI.accStrideRoundAdd.toNat = 10343 ∧
    ABI.accDataLenOffset.toNat = 80 ∧ ABI.accLamportsOffset.toNat = 72 ∧ ABI.accKeyOffset.toNat = 8 ∧
    ABI.accIsSignerOffset.toNat = 1 ∧ ABI.accIsWritableOffset.toNat = 2 ∧ PflOff.size.toNat = 976 ∧
    Dex.size.toNat = 136 ∧ Market.size.toNat = 464 ∧ STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

/-- Full-slot dirty predicate (index based, bundle free): the union of the full serialized extents of the
non-duplicate slots in `ds`. -/
private def DF (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (i : Nat) (hi : i < metas.length), i ∈ ds ∧
    ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false ∧
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x

/-- Every address of a slot-`i` header lies at or after `accPtr i`, hence above every dirty slot below `i`. -/
private theorem df_below_ptr (hB : AgaveTxBounds c metas signers ix) {ds : List Nat} {i : Nat} (hi : i < metas.length)
    (ndi : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
    (earlier : ∀ j ∈ ds, j < i) {x : Ptr} (hit : DF c metas signers ds x) :
    x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  obtain ⟨j, hj, mem, ndj, _, stop⟩ := hit
  have lt := earlier j mem
  have disj := serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB hj hi (Nat.ne_of_lt lt) ndj ndi
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have bound : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ Nat.le_of_lt hi
  have := hv.accPtr_toNat (k := j) (by omega)
  have := hv.accPtr_toNat bound
  have := accOffsetNat_mono (accs := txAccSpecs c metas signers) (Nat.le_of_lt lt) bound
  dsimp only at disj
  omega

/-- The signed-transfer stack allocation leaves enough space for the takeover tail. -/
private theorem fee_tail_room {s t : SvmState} (room : StackRoom s (448 + 456))
    (used : t.stackSp = s.stackSp - 448) : StackRoom t 456 := by
  have cost : (448 : UInt64).toNat = 448 := rfl
  obtain ⟨lo, hi⟩ := room
  rw [StackRoom, used, MathAuto.toNat_sub_eq (show (448 : UInt64).toNat ≤ s.stackSp.toNat by omega)]
  exact ⟨by omega, Nat.le_trans (Nat.sub_le _ _) hi⟩

/-- A tail framed by account data preserves the committed record at every clean, writable slot. -/
private theorem commit_clean_slot {n : Nat} (b : TxSlotBundle c metas signers ix progId n) {i : Fin n}
    {s t : SvmState} {ds : List Nat} (nd : b.nonDup i = true) (clean : i.val ∉ ds)
    (wr : metaIsWritable metas (b.key i) = true) (tail : MemStackOr s t (b.inDirtyDataSlots ds))
    (len : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size) :
    (commitTx c metas signers t).accts (b.key i) = (commitTx c metas signers s).accts (b.key i) := by
  have geom := (b.slot_info nd).2.1
  have fit : ∀ k ≤ 88 + (b.acct i).data.size, (UInt64.ofNat k).toNat = k := fun k _ =>
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨head, data⟩ := b.slot_unchanged_of_memStackOr
    (tail.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) nd clean
  obtain ⟨dv, hv⟩ := b.slot_spanValid nd
  have headerFit (k : Nat) (hk : k ≤ 88) : k ≤ (UInt64.ofNat (88 + (b.acct i).data.size)).toNat :=
    (fit (88 + (b.acct i).data.size) (Nat.le_refl _)).symm ▸ Nat.le_trans hk (Nat.le_add_right _ _)
  have owner := head.readPubkey (off := ABI.accOwnerOffset) hv (headerFit 72 (by decide))
  have lam := head.readU64 (off := ABI.accLamportsOffset) hv (headerFit 80 (by decide))
  have size := head.readU64 (off := ABI.accDataLenOffset) hv (headerFit 88 (by decide))
  have bytes (j : Fin (b.acct i).data.size) := data.readU8 (off := UInt64.ofNat j.val) dv (by
    rw [fit _ (by omega), fit _ (by omega)]
    omega)
  have lookup := fun u => commitTx_writable_at_slot c metas signers u wr
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  rw [lookup t, lookup s]
  apply congrArg some
  change readChainAcctFromSlot t (b.key i) (b.slotPtr i.val) _ = readChainAcctFromSlot s (b.key i) (b.slotPtr i.val) _
  have sameOwner : readPubkey t (AccountView.ownerPtr (b.slotPtr i.val)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr i.val)) := owner.symm
  have sameData : readByteArray t (b.dataPtr i.val) (b.acct i).data.size =
      readByteArray s (b.dataPtr i.val) (b.acct i).data.size :=
    congrArg (fun f => ByteArray.mk (Array.ofFn f)) (funext fun j => (bytes j).symm)
  simp only [readChainAcctFromSlot, sameOwner, ← lam, ← size, len]
  exact congrArg (fun a => { readChainAcctFromSlot s (b.key i) (b.slotPtr i.val) _ with data := a }) sameData

/-- A tracked dex pays the exact vault fee. A foreign dex preserves the tracked dex and can only credit its vault. -/
private def FeeSplOut (w : TypedWorld) (c c₁ : Chain) (fee : Nat) (sameDex : Prop) : Prop :=
  (sameDex → ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA'.splAmount.toNat + fee = vA.splAmount.toNat) ∧
  (¬ sameDex → (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧ c₁.accts w.dexKey = c.accts w.dexKey)

open TypedVaultWire (DirtyOK) in
private theorem token_dirty {w : TypedWorld} {c t : Chain} {k : Pubkey} {a b : ChainAcct}
    (old : c.accts k = some a) (post : t.accts k = some b) (sz : a.data.size = 165)
    (ow : a.owner = splTokenProgId) (token : b.isInitSplTokenV1) (mint : b.splMint = a.splMint) :
    DirtyOK w c t k := by
  have head (v : ChainAcct) : v.splMint.w0.toUInt32 = byteArrayReadU32 v.data 0 := by
    change ((byteArrayReadU32 v.data 0).toUInt64 ||| ((byteArrayReadU32 v.data 4).toUInt64 <<< 32)).toUInt32 = _
    have hi (x : UInt32) : (x.toUInt64 <<< 32).toUInt32 = 0 := by
      apply UInt32.toNat_inj.mp
      simp [Nat.shiftLeft_eq]
    simp [hi]
  have magic := (head b).symm.trans ((congrArg (fun p : Pubkey => p.w0.toUInt32) mint).trans (head a))
  exact .sized old post (sz ▸ by decide) (token.2.1 ▸ by decide) (token.2.1 ▸ by decide)
    fun h => ⟨token.1.trans (ow.symm.trans h.1), token.2.1 ▸ by decide, magic.trans h.2.2⟩

/-- Preserving both account lookups satisfies the zero-fee transfer specification. -/
private theorem fee_zero {w : TypedWorld} {c c₁ : Chain} (hInv : w.Inv c)
    (hV : c₁.accts w.vaultKey = c.accts w.vaultKey) (sameDex : Prop)
    (hD : ¬ sameDex → c₁.accts w.dexKey = c.accts w.dexKey) : FeeSplOut w c c₁ 0 sameDex := by
  obtain ⟨-, vA, -, -, -, -, hvA, hvI, -, -, hvDel, -, -, -⟩ := hInv
  refine ⟨fun _ => ⟨vA, vA, hvA, by rw [hV, hvA], hvI, rfl, rfl, hvDel, rfl⟩, fun h => ⟨⟨vA, vA, hvA, by rw [hV, hvA],
    hvI, rfl, rfl, hvDel, Nat.le_refl _⟩, hD h⟩⟩

section Readback

open TypedVaultWire (DirtyOK)
open TxCommitFrame (SlotReadback)

variable {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n}
  {i : Fin n} {s t : SvmState} {a : ChainAcct}

private theorem portfolio_dirty (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  have size := (rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1
  refine .of_lookups old rd.lookup (fun hm => absurd (hm.2.1.symm.trans size) (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key))) ?_ ?_
  · exact fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide)
  · exact fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide)

private theorem market_dirty (old : c.accts (b.key i) = some a) (typed : IsMktAcct w.progId a)
    (rd : SlotReadback b t i) (link : (Market.read t (b.dataPtr i.val)).dex = (mktOf a).dex)
    (magic : (Market.read t (b.dataPtr i.val)).magic = (mktOf a).magic)
    (keep : (mktOf a).dex = w.dexKey → MktGlobalInv (Market.read t (b.dataPtr i.val)) ∧
      mktFrozenFields (Market.read t (b.dataPtr i.val)) = mktFrozenFields (mktOf a)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  have read := rd.readStruct (svm_codec Market) (eq ▸ Nat.le_of_eq typed.2.1.symm)
  change mktOf ((commitTx c metas signers t).acctOrEmpty (b.key i)) = Market.read t (b.dataPtr i.val) at read
  have size := rd.data_size_eq.trans ((congrArg (·.data.size) eq).trans typed.2.1)
  have owner := rd.owner_eq.trans ((congrArg ChainAcct.owner eq).trans typed.1)
  have sameDex := (congrArg Market.dex read).trans link
  refine .of_lookups old rd.lookup (fun _ key => read ▸ (keep (sameDex ▸ key)).1)
    (fun hp => absurd (size.symm.trans hp.2.1) (by decide)) ?_ ?_
  · exact fun _ key => .inl ⟨⟨owner, size, (congrArg Market.magic read).trans (magic.trans typed.2.2)⟩,
      sameDex.trans key, read ▸ (keep key).2⟩
  · exact fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide)

private theorem dex_dirty (old : c.accts (b.key i) = some a) (typed : IsDexAcct w.progId a)
    (rd : SlotReadback b t i) : DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  have size := rd.data_size_eq.trans ((congrArg (·.data.size) eq).trans typed.2.1)
  exact .sized old rd.lookup (typed.2.1 ▸ by decide) (size ▸ by decide) (size ▸ by decide)
    fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide)

/-- Extend an account-data footprint to the canonical bundle covering the whole transaction. -/
private abbrev allSlots (b : TxSlotBundle c metas signers ix progId n) :=
  mkCanonBundle (progId := progId) b.hB (Nat.le_refl metas.length)

private theorem data_extend (b : TxSlotBundle c metas signers ix progId n) {ds : List Nat} {x : Ptr}
    (h : b.inDirtyDataSlots ds x) : (allSlots b).inDirtyDataSlots ds x := by
  obtain ⟨i, mem, nd, span⟩ := h
  exact ⟨⟨i, Nat.lt_of_lt_of_le i.isLt b.hLen⟩, mem, (by simpa [allSlots, mkCanonBundle] using b.hNonDup i nd), span⟩

/-- A union of full slots supplies the clean-account hypotheses of the chain invariant rule. -/
private theorem accounts_outside {w : TypedWorld} {t : SvmState} {ds : List Nat} {W : Ptr → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (foot : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → t.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (cover : ∀ x, W x → DF c metas signers ds x)
    (checked : ∀ j (hj : j < metas.length), j ∈ ds →
      TypedVaultWire.DirtyOK w c (commitTx c metas signers t) (metas[j]'hj).key) :
    AgaveAuto.AccountFrame c (commitTx c metas signers t) (DirtyOK w c (commitTx c metas signers t)) := by
  let writes x := W x ∨ x.toNat < ACC_MEM_LO.toNat
  apply AgaveAuto.accountFrame_of_avoid (pid := w.progId) (W := writes) bounds rfl
    (fun x h => foot x (Nat.le_of_not_lt (h ∘ Or.inr ∘ Or.inr)) (h ∘ Or.inr ∘ Or.inl))
  intro j hj nd clean x inSlot
  have info := serializeTx_slot_info c metas signers ix w.progId bounds hj nd
  have span := inSlotHeaderOrData_sub_inSlotFull info.2.1 inSlot
  rintro (hit | low)
  · obtain ⟨i, hi, mem, ndi, written⟩ := cover x hit
    exact inSlotFull_disjoint_of_ne c metas signers ix w.progId bounds hi hj
      (fun e => clean (checked j hj (e ▸ mem))) ndi nd span written
  · exact Nat.not_lt_of_ge (Nat.le_trans info.1 span.1) low

end Readback

/-- A bundle's full dirty slots are the index-based `DF`. -/
private theorem inDirtySlots_sub_DF {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {ds : List Nat} {x : Ptr}
    (h : b.inDirtySlots ds x) : DF c metas signers ds x :=
  h.elim fun i ⟨hi, hnd, hx⟩ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, hi, b.hNonDup i hnd, hx⟩

/-- The footprint of the SPL transfer between two 165-byte non-duplicate slots lies in their full slots. -/
private theorem splFoot_sub_df {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}
    (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) {x : Ptr}
    (written : SplTransferFootprintGen (b.slotPtr i.val) (b.slotPtr j.val) x) :
    DF c metas signers [j.val, i.val] x := by
  have := lomega_facts
  have src := b.slot_info ndi
  have dst := b.slot_info ndj
  have := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have inside (k : Fin n) (mem : k.val ∈ [j.val, i.val]) (nd : b.nonDup k = true)
      (hit : inSlotFull (b.slotPtr k.val) (b.acct k).data.size x) : DF c metas signers [j.val, i.val] x :=
    ⟨k.val, Nat.lt_of_lt_of_le k.isLt b.hLen, mem, b.hNonDup k nd, hit⟩
  simp only [SplTransferFootprintGen, inSpan, UInt64.toNat_add] at written
  rcases written with h | h | h | h <;>
    first | exact inside i (by simp) ndi ⟨by omega, by omega⟩ | exact inside j (by simp) ndj ⟨by omega, by omega⟩

/-- The 88-byte header of a non-duplicate slot never meets the data regions of the dirty-data slots. -/
private theorem hdr_not_dirtyData (b : TxSlotBundle c metas signers ix progId k) {dirty : List Nat} {i : Fin k}
    (hnd : b.nonDup i = true) : ∀ x, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := by
  have := lomega_facts
  have hI := b.slot_info hnd
  rintro x ⟨hx1, hx2⟩ ⟨j, _, hjNd, hjIn1, hjIn2⟩
  have hJ := b.slot_info hjNd
  have hPD : (b.dataPtr j).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  by_cases hEq : j = i
  · subst hEq
    omega
  have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
  simp only [spansDisjoint, UInt64.toNat_add, UInt64.toNat_ofNat'] at hd
  omega

private theorem DF_mono {ds ds' : List Nat} (h : ∀ j, j ∈ ds → j ∈ ds') {x : Ptr} (hx : DF c metas signers ds x) :
    DF c metas signers ds' x :=
  hx.elim fun i ⟨hi, hid, hnd, hf⟩ => ⟨i, hi, h i hid, hnd, hf⟩

/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false

private abbrev Away (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ds : List Nat) (k : Pubkey) :=
  ∀ j (hj : j < metas.length), NdSlot c metas signers j hj → (metas[j]'hj).key = k → j ∉ ds

private theorem dirty_transport {w : TypedWorld} {c a b : Chain} {k : Pubkey} (eq : b.accts k = a.accts k)
    (good : TypedVaultWire.DirtyOK w c a k) : TypedVaultWire.DirtyOK w c b k := by
  obtain ⟨m, p, f, r⟩ := good
  constructor
  all_goals simpa only [eq] using ‹_›

private theorem slot_geo (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : NdSlot c metas signers i hi) : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ∧
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      10240 < 2 ^ 64 :=
  (serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hnd).imp_right And.left

/-- The full extent of a non-duplicate slot outside `ds` misses `DF ds`. -/
private theorem not_DF (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : NdSlot c metas
    signers j hj) {ds : List Nat} (hjd : j ∉ ds) {x : Ptr} (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas
    signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) x) :
    ¬ DF c metas signers ds x := fun ⟨_, hi, hid, hndi, hf⟩ =>
  inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hi hj (fun e => hjd (e ▸ hid)) hndi hnd hx hf

private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem off3 {k : Pubkey} {P : (j : Nat) → j < metas.length → Prop}
    (h0 : ∀ h, (metas[0]'h).key ≠ k) (h1 : ∀ h, (metas[1]'h).key ≠ k)
    (h2 : ∀ h, (metas[2]'h).key ≠ k) :
    ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ [0, 1, 2] := by
  intro j hj _ key mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> first | exact h0 hj key | exact h1 hj key | exact h2 hj key

private theorem off7 {k : Pubkey} {P : (j : Nat) → j < metas.length → Prop} (h7 : ∀ h, (metas[7]'h).key ≠ k)
    (off : ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ [0, 1, 2]) :
    ∀ (j : Nat) (hj : j < metas.length), P j hj → (metas[j]'hj).key = k → j ∉ [7, 0, 1, 2] := by
  intro j hj nd key mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact h7 hj key
  · exact off j hj nd key rest

open Percolator.Verify.TypedCommitAndSplBridge (MidAgrees) in
/-- `MidAgrees` for a key whose nondup slots all lie outside the dirty list `ds0`. -/
private theorem mid_agrees (hB : AgaveTxBounds c metas signers ix) {ds0 : List Nat} {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds0 x) {sD : SvmState} (hAgr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sD.mem x = (serializeTx c metas signers ix progId).mem x) {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a)
    (hkne : ∀ (j : Nat) (hj : j < metas.length), j ∈ ds0 → NdSlot c metas signers j hj → (metas[j]'hj).key ≠ k) :
    MidAgrees c metas signers ix progId sD k a := by
  intro j hj hkj hnd x hx
  have hsz : (c.acctOrEmpty (metas[j]'hj).key).data.size = a.data.size := by rw [hkj, acctOrEmpty_eq_of_lookup hk]
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have := slot_geo hB hj hnd
  exact hAgr x (by svm_wire_arith) fun hWx =>
    not_DF hB hj hnd (fun hm => hkne j hj hm hnd hkj) (by svm_wire_arith) (hW x hWx)

/-- The fixed vault and dex account sizes distinguish their keys from other typed accounts. -/
private theorem key_ne {w : TypedWorld} (hInv : w.Inv c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩ <;> rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ hvI.2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)

private theorem program_clean {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    (u : DMPCtx c metas signers ix w.progId) (inv : w.Inv c) :
    Away c metas signers [0, 1, 2] w.vaultKey ∧ (b.key 0 ≠ w.dexKey → Away c metas signers [0, 1, 2] w.dexKey) := by
  have nv := (key_ne inv u.hD u.szD).1 (by decide)
  obtain ⟨mv, md⟩ := (key_ne inv u.hM u.szM).imp (· (by decide)) (· (by decide))
  obtain ⟨pv, pd⟩ := (key_ne inv u.hP u.szP).imp (· (by decide)) (· (by decide))
  exact ⟨off3 (fun _ => nv) (fun _ => mv) (fun _ => pv), fun foreign => off3 (fun _ => foreign) (fun _ => md)
    (fun _ => pd)⟩

/-- Program records, token accounts and memory footprint at the mode dispatch. -/
private structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7) (d m p : Ptr)
    (s0 sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  lengths : ∀ j (hj : j < 7), j ∈ dsS →
    (sFee.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (b.acct ⟨j, hj⟩).data.size
  tokens : ∀ j (hj : j < 7), j ∈ dsS → TypedVaultWire.DirtyOK w c (commitTx c metas signers sFee) (b.key ⟨j, hj⟩)
  foot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ DF c metas signers dsS x) →
    sFee.mem x = s0.mem x
  id : DMId s0 sFee d m p
  keeps : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    MktGlobalInv (Market.read sFee m) ∧ DexBucketsConserved (Dex.read sFee d) ∧
      mktFrozenFields (Market.read sFee m) = mktFrozenFields (Market.read s0 m) ∧
      (Dex.read sFee d).quoteMint = (Dex.read s0 d).quoteMint ∧ (Dex.read sFee d).vaultPda = (Dex.read s0 d).vaultPda ∧
      (GSum s0 p → GSum sFee p)
  vbal : (Dex.read sFee d).vaultBalance.toNat + fee = (Dex.read s0 d).vaultBalance.toNat
  act : (Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0
  out1 : FeeSplOut w c (commitTx c metas signers sFee) fee (b.key 0 = w.dexKey)
  room : StackRoom sFee 456

private theorem FeeStage.header {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {d m p : Ptr} {sFee : SvmState} {idx : UInt64} {ds : List Nat} {fee : Nat}
    (stage : FeeStage w b d m p (b.sPreCpi hCpi) sFee idx ds fee) {j : Nat} (hj : j < metas.length)
    (nd : NdSlot c metas signers j hj) (clean : j ∉ ds) :
    AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := by
  let base := allSlots b
  have canon : base.nonDup ⟨j, hj⟩ = true := by simpa [base, allSlots, mkCanonBundle] using nd
  intro x hx
  apply Eq.symm
  apply stage.foot x (Nat.le_trans (slot_geo b.hB hj nd).1 hx.1)
  rintro (data | spl)
  · exact hdr_not_dirtyData base canon x hx (data_extend b data)
  · change inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x at hx
    exact not_DF b.hB hj nd clean ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ spl

/-- Transport of the fee `FeeSplOut` across the mode tail (footprint `DF dsT`), for the vault and the (foreign) dex
    key, whose slots lie outside the tail's dirty slots. -/
private theorem fee_transport {w : TypedWorld} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {d m p : Ptr}
    {sFee sPost : SvmState} {slotIdx : UInt64} {dsS dsT : List Nat} {fee : Nat}
    (FS : FeeStage w b d m p (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee slotIdx dsS fee)
    (tail : MemStackOr sFee sPost ((allSlots b).inDirtyDataSlots dsT))
    (k : Pubkey) (clean : Away c metas signers dsT k) :
    (commitTx c metas signers sPost).accts k = (commitTx c metas signers sFee).accts k := by
  cases hw : metaIsWritable metas k with
  | false => simp only [commitTx_readOnly_eq c metas signers _ hw]
  | true =>
    obtain ⟨j, hj, rfl, nd, -⟩ := commitTx_writable_slot c metas signers sPost hw
    let base := allSlots b
    have canon : base.nonDup ⟨j, hj⟩ = true := by simpa [base, allSlots, mkCanonBundle] using nd
    apply commit_clean_slot base canon (clean j hj nd rfl) hw tail
    by_cases hit : j ∈ dsS
    · exact FS.lengths j (by rcases FS.hdsS j hit with h | h <;> omega) hit
    have geo := base.slot_info canon
    have header := FS.header hj nd hit
    change (sFee.readU64 (base.slotPtr j + ABI.accDataLenOffset)).toNat = (base.acct ⟨j, hj⟩).data.size
    rw [(base.slot_hdr_info_of_unchanged canon header).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])

private theorem program_sizes {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (u : DMPCtx c metas signers ix w.progId) :
    Dex.size.toNat ≤ (b.acct 0).data.size ∧ Market.size.toNat ≤ (b.acct 1).data.size ∧
    PflOff.size.toNat ≤ (b.acct 2).data.size :=
  ⟨size_le (b := b) (i := 0) u.hD u.szD, size_le (b := b) (i := 1) u.hM u.szM,
    size_le (b := b) (i := 2) u.hP u.szP⟩

/-- A clean account's data span lies above the stack and outside every written slot. -/
private theorem data_clear {b : TxSlotBundle c metas signers ix progId k} {i : Fin k} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (DF c metas signers ds x ∨ x.toNat < ACC_MEM_LO.toNat) := by
  have geo := b.slot_info nd
  have ptr := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change inSpan (AccountView.dataPtr (b.slotPtr i.val)) sz x at hx
  have full : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := ⟨by svm_wire_arith, by svm_wire_arith⟩
  exact fun h => h.elim (not_DF b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean full)
    (Nat.not_lt_of_ge (Nat.le_trans geo.1 full.1))

private theorem commit_liquidation {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx : UInt64} (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c)
    (FS : FeeStage w b (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee slotIdx dsS fee)
    (P : DMPCtx c metas signers ix w.progId) (dexRead : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0))
    (marketRead : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
    (pflRead : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2))
    (mdex : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0)
    (ds : List Nat) (tail : MemStackOr sFee sPost ((allSlots b).inDirtyDataSlots ds))
      (disjoint : ∀ j ∈ dsS, j ∉ ds)
      (vault : Away c metas signers ds w.vaultKey)
      (foreign : b.key 0 ≠ w.dexKey → Away c metas signers ds w.dexKey)
      (extra : ∀ j (hj : j < metas.length), j ∈ ds → 3 ≤ j →
        (NdSlot c metas signers j hj → AccMemUnchanged b.sPre sPost (b.slotPtr j) 88) →
        TypedVaultWire.DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key)
      (ident : DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
      (vbal : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee =
        (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultBalance.toNat)
      (kept : b.key 0 = w.dexKey → MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧
        DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧ GSum sPost (b.dataPtr 2) ∧
        mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
          mktFrozenFields (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) ∧
        (Dex.read sPost (b.dataPtr 0)).quoteMint = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).quoteMint ∧
        (Dex.read sPost (b.dataPtr 0)).vaultPda = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultPda) :
      StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have e0 : c.accts (b.key 0) = some P.oD := P.hD
  have e1 : c.accts (b.key 1) = some P.oM := P.hM
  have e2 : c.accts (b.key 2) = some P.oP := P.hP
  have dTy : IsDexAcct w.progId P.oD := ⟨P.ownD, P.szD, P.magD⟩
  have mTy : IsMktAcct w.progId P.oM := ⟨P.ownM, P.szM, P.magM⟩
  have pTy : IsPflAcct w.progId P.oP := ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
  let post := commitTx c metas signers sPost
  let base := allSlots b
  have hB := b.hB
  have hL := b.hLen
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have nd (j : Nat) (hj : j < 7) := b.hNonDup ⟨j, hj⟩ (hnd _)
  have tr := fee_transport FS tail
  let W x := (base.inDirtyDataSlots ds x ∨ b.inDirtyDataSlots [0, 1, 2] x) ∨ DF c metas signers dsS x
  have frame (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat) (clear : ¬ W x) :=
    (tail x (not_or.mpr ⟨by omega, clear ∘ Or.inl ∘ Or.inl⟩)).trans
      (FS.foot x lo (fun h => clear (h.imp_left Or.inr)))
  have hdr (j : Nat) (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (noFee : j ∉ dsS) :
      AccMemUnchanged b.sPre sPost (b.slotPtr j) 88 := by
    have canon : base.nonDup ⟨j, hj⟩ = true := by simpa [base, allSlots, mkCanonBundle] using ndj
    have info := base.slot_info canon
    have valid : SpanValid (base.slotPtr j) 88 := ⟨by svm_wire_arith, by svm_wire_arith⟩
    exact (FS.header hj ndj noFee).trans (tail.accMemUnchanged valid (hdr_not_dirtyData base canon))
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) (i := i) ⟨hnd i, wr⟩
      (hdr i.val (by omega) (nd i.val i.isLt) (fun h => absurd (FS.hdsS i.val h) (by omega)))).1
  have rd := read 0 (by decide) P.wD
  have dr : dexOf (post.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
    rd.readStruct (svm_codec Dex) (size_le e0 dTy.2.1)
  have original : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup e0
  have dx : IsDexAcct w.progId (post.acctOrEmpty (b.key 0)) :=
    ⟨rd.owner_eq.trans (original ▸ dTy.1),
     rd.data_size_eq.trans (original ▸ dTy.2.1),
     (congrArg Dex.magic dr).trans (ident.1.trans ((congrArg Dex.magic dexRead.symm).trans dTy.2.2))⟩
  have good (j : Nat) (hj : j < metas.length) (mem : j ∈ [0, 1, 2] ++ ds ++ dsS) :
      TypedVaultWire.DirtyOK w c post (metas[j]'hj).key := by
    by_cases small : j < 3
    · rcases j with _ | _ | _ | j
      · exact dex_dirty e0 dTy rd
      · apply market_dirty e1 mTy (read 1 (by decide) P.wM)
          (ident.2.2.1.trans (congrArg Market.dex marketRead.symm))
          (ident.2.1.trans (congrArg Market.magic marketRead.symm))
        intro key
        have out := kept (mdex.symm.trans ((congrArg Market.dex marketRead).symm.trans key))
        exact ⟨out.1, out.2.2.2.1.trans (congrArg mktFrozenFields marketRead.symm)⟩
      · exact portfolio_dirty e2 pTy (read 2 (by decide) P.wP)
          (ident.2.2.2.2.trans (congrArg PortfolioHeader.dex pflRead.symm))
          fun key => (kept (pdex.symm.trans ((congrArg PortfolioHeader.dex pflRead).symm.trans key))).2.2.1
      · omega
    rcases List.mem_append.mp mem with mem | fs
    · have inside := (List.mem_append.mp mem).resolve_left fun h => small (lt3 h)
      exact extra j hj inside (by omega) fun ndj => hdr j hj ndj fun h => disjoint j h inside
    · have bound : j < 7 := by rcases FS.hdsS j fs with h | h <;> omega
      have same := tr (metas[j]'hj).key fun i hi ndi key => by
        by_cases eq : i = j
        · exact eq ▸ disjoint j fs
        · exact False.elim (txAccSpecs_nonDup_key_ne c metas signers hi hj eq ndi (nd j bound) key)
      exact dirty_transport same (FS.tokens j bound fs)
  have cover (x : Ptr) (h : W x) : DF c metas signers ([0, 1, 2] ++ ds ++ dsS) x := by
    rcases h with (a | b') | spl
    · exact DF_mono (fun i hi => by simp [hi]) (inDirtySlots_sub_DF base (base.inDirtyDataSlots_sub_inDirtySlots a))
    · exact DF_mono (fun i hi => List.mem_append_left _ (List.mem_append_left _ hi))
        (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots b'))
    · exact DF_mono (fun i hi => List.mem_append_right _ hi) spl
  have ac := accounts_outside hB frame cover good
  apply TypedVaultWire.stepFacts_core hInv _ (fun k a clean ha =>
    (ac.present k a clean ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ac.absent (fun _ => id)
  intro d v hd hv' typed vaultKey buckets init mint owner delegate back
  by_cases same : b.key 0 = w.dexKey
  · obtain rfl : d = P.oD := Option.some.inj (hd.symm.trans (same ▸ e0))
    obtain ⟨_, cons, _, _, quote, pda⟩ := kept same
    obtain ⟨v0, v', old, newV, typedV, mintV, ownerV, delV, balV⟩ := FS.out1.1 same
    obtain rfl : v0 = v := Option.some.inj (old.symm.trans hv')
    have eqQ := (congrArg Dex.quoteMint dr).trans (quote.trans (congrArg Dex.quoteMint dexRead.symm))
    refine ⟨_, v', same ▸ rd.lookup, dx, (congrArg Dex.vaultPda dr).trans
      (pda.trans ((congrArg Dex.vaultPda dexRead.symm).trans vaultKey)), dr ▸ cons, eqQ,
      (tr _ vault).trans newV, typedV, mintV.trans (mint.trans eqQ.symm), ownerV.trans owner, delV, ?_, ?_, nofun⟩
    rw [dexRead] at back
    all_goals simp only [dr, dexRead]
    all_goals omega
  · obtain ⟨⟨v0, v', old, newV, typedV, mintV, ownerV, delV, balV⟩, dexEq⟩ := FS.out1.2 same
    obtain rfl : v0 = v := Option.some.inj (old.symm.trans hv')
    exact ⟨d, v', (tr _ (foreign same)).trans (dexEq.trans hd), typed, vaultKey, buckets, rfl,
      (tr _ vault).trans newV, typedV, mintV.trans mint, ownerV.trans owner, delV, by omega, by omega, nofun⟩

private theorem finish_tail {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64} {mode side : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FS : FeeStage w b (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee slotIdx dsS fee)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
  have mdex : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).dex = b.key 0 :=
    (congrArg Market.dex (dmp_mkt_mem preMem (b.dataPtr 1))).trans accounts.mktDex
  have pdex : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
    (congrArg PortfolioHeader.dex (dmp_hdr_mem preMem (b.dataPtr 2))).trans accounts.pflDex
  have e0 : c.accts (b.key 0) = some accounts.oD := accounts.hD
  have e1 : c.accts (b.key 1) = some accounts.oM := accounts.hM
  have e2 : c.accts (b.key 2) = some accounts.oP := accounts.hP
  have hB := b.hB
  have hL := b.hLen
  obtain ⟨hds, hms, hfs⟩ := program_sizes b accounts
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have hW (x : Ptr) (h : b.inDirtyDataSlots [0, 1, 2] x) : DF c metas signers [0, 1, 2] x :=
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  have hPD (x : Ptr) (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    pflFoot_inDirty b hnd accounts h
  obtain ⟨awayV, awayD⟩ := program_clean (b := b) accounts hInv
  let pre := serializeTxWithCpi c metas signers ix w.progId hCpi
  let post := commitTx c metas signers sPost
  let base := allSlots b
  have dexRead : dexOf accounts.oD = Dex.read pre (b.dataPtr 0) := accounts.rdD.trans (dmp_dex_mem preMem _).symm
  have marketRead : mktOf accounts.oM = Market.read pre (b.dataPtr 1) :=
    accounts.rdM.trans (dmp_mkt_mem preMem _).symm
  have agree : DataAgrees pre (b.dataPtr 2) accounts.oP := accounts.agP
  have pflRead := chain_hdr_eq_read pf.vp agree
  have legRead := fun j (hj : j < 8) => chain_leg_eq_read pf.vp agree hj
  have tracked (same : b.key 0 = w.dexKey) :
      MktGlobalInv (Market.read pre (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read pre (b.dataPtr 0)) ∧
      GSum pre (b.dataPtr 2) := by
    obtain ⟨a, _, hd, _, _, cons, _, _, _, _, _, _, markets, portfolios⟩ := id hInv
    obtain rfl : a = accounts.oD := Option.some.inj (hd.symm.trans (same ▸ e0))
    have market := markets _ _ e1 ⟨accounts.ownM, accounts.szM, accounts.magM⟩
      ((congrArg Market.dex marketRead).trans (mdex.trans same))
    have port := portfolios _ _ e2 ⟨accounts.ownP, portfolioLayout_totalSize ▸ accounts.szP, accounts.magP⟩
      ((congrArg PortfolioHeader.dex pflRead).trans (pdex.trans same))
    exact ⟨marketRead ▸ market, dexRead ▸ cons, dmp_gsum_of_pflMmExact pflRead legRead port⟩
  have finish := commit_liquidation (sPost := sPost) hnd hInv FS accounts dexRead marketRead pflRead mdex pdex
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hWfoot (x : Ptr) (hit : b.inDirtyDataSlots [0, 1, 2] x ∨ DF c metas signers dsS x) :
        x.toNat < (b.slotPtr 6).toNat := by
      rcases hit with data | spl
      · exact df_below_ptr hB (by omega) (nd 6 (by decide)) (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
          (hW x data)
      · exact df_below_ptr hB (by omega) (nd 6 (by decide))
          (fun j hj => by rcases FS.hdsS j hj with h | h <;> omega) spl
    have header := FS.header (by omega) (nd 0 (by decide)) (fun hit => by rcases FS.hdsS 0 hit with h | h <;> omega)
    have key := (b.slot_hdr_info_of_unchanged (hnd 0) header).1
    have agree6 (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) :=
      FS.foot x (Nat.le_trans (b.slot_info (hnd 6)).1 hx) fun hit => Nat.not_lt_of_ge hx (hWfoot x hit)
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts hB hCpi b hnd agree6 key hN hn9 pf hds hms hfs hlq hG
    have h8 := b8.hLen
    have hO := mode1_rest pf hi ts.frame FS.room rest
    have nd7 : NdSlot c metas signers 7 (by omega) := b8.hNonDup 7 ts.canonical
    obtain ⟨oQ, eQ, typed, hdrQ, legsQ⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := hO
    have tail : MemStackOr sFee sPost (base.inDirtyDataSlots [7, 0, 1, 2]) := by
      apply hU2.2.2.2.weaken
      intro x hx
      have victim (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
          base.inDirtyDataSlots [7, 0, 1, 2] x := by
        obtain ⟨i, mem, ndi, span⟩ := data_extend b (hPD x h)
        exact ⟨i, List.mem_cons_of_mem _ mem, ndi, span⟩
      rcases hx with h | h | h | h
      · exact victim h
      · exact victim (.inl h)
      · exact victim (.inr (.inl h))
      · refine ⟨⟨7, by omega⟩, List.Mem.head _, by simpa [base, allSlots, mkCanonBundle] using nd7, h.1, ?_⟩
        apply Nat.lt_of_lt_of_le h.2
        apply Nat.add_le_add_left
        exact hz7.symm ▸ Nat.le_add_right _ _
    apply finish [7, 0, 1, 2] tail (fun j h => by rcases FS.hdsS j h with rfl | rfl <;> decide)
      (off7 (fun _ => n7) awayV)
      (fun ne => off7 (fun _ => n7d) (awayD ne))
      _ (FS.id.trans hU2.1) ((congrArg (·.toNat + fee) hU2.2.2.1).trans FS.vbal)
    · intro same
      obtain ⟨market, dex, sum⟩ := tracked same
      obtain ⟨m1, c1, k1, q1, v1, g1⟩ := FS.keeps market dex
      obtain ⟨m2, c2, k2, q2, v2⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act (g1 sum), k2.trans k1, q2.trans q1, v2.trans v1⟩
    · intro j hj mem large header
      obtain rfl : j = 7 := (List.mem_cons.mp mem).resolve_right fun h => absurd (lt3 h) (by omega)
      apply portfolio_dirty eQ typed (TxCommitFrame.readback_of_header (b := b8) (i := 7)
        ⟨ts.canonical, ts.writable⟩ (header nd7)).1 (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm))
      intro key
      have same := ts.dex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans key)
      obtain ⟨market, dex, _⟩ := tracked same
      have kept := FS.keeps market dex
      exact hQgs kept.1 kept.2.1 (dmp_gsum_of_pflMmExact hdrQ legsQ ((uPred_old w hInv _ _ eQ).2 ⟨typed, key⟩))
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, _, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    apply finish [0, 1, 2] (tMem.weaken fun x h => data_extend b (hPD x h))
      (fun j h => by rcases FS.hdsS j h with rfl | rfl <;> decide)
      awayV awayD
      (fun _ _ h large => absurd (lt3 h) (by omega)) (FS.id.trans tId)
      ((congrArg (·.vaultBalance.toNat + fee) tDex).trans FS.vbal)
    intro same
    obtain ⟨market, dex, sum⟩ := tracked same
    obtain ⟨m1, c1, k1, mint, pda, g1⟩ := FS.keeps market dex
    obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
    exact ⟨m2, tDex ▸ c1, tG FS.act (g1 sum), k2.trans k1, tDex ▸ mint, tDex ▸ pda⟩

private structure PaidFee (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (s t : SvmState) (fee : UInt64) : Prop where
  stack : t.stackSp = s.stackSp - 448
  foot : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ DF c metas signers [3, 5] x → t.mem x = s.mem x
  lengths : ∀ j (hj : j < 7), j ∈ [3, 5] →
    (t.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (b.acct ⟨j, hj⟩).data.size
  tokens : ∀ j (hj : j < 7), j ∈ [3, 5] → TypedVaultWire.DirtyOK w c (commitTx c metas signers t) (b.key ⟨j, hj⟩)
  out : FeeSplOut w c (commitTx c metas signers t) fee.toNat (b.key 0 = w.dexKey)

private theorem paid_fee {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sD sFee : SvmState} {hCpi : VerifyCpiHandler} {liqFee : UInt64} {dec bump : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas) (hb : StackRoom sD 449)
    (hHandD : sD.cpiHandler = hCpi) (hCallerD : sD.callerProgramId = pubkeyToBytes w.progId)
    (frame : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b [0, 1, 2]))
    (hTok : b.key 6 = splTokenProgId) (vault : b.key 0 = w.dexKey → b.key 5 = w.vaultKey)
    (offV : Away c metas signers [0, 1, 2] w.vaultKey)
    (offD : b.key 0 ≠ w.dexKey → Away c metas signers [0, 1, 2] w.dexKey)
    (hCPI : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
      (b.slotPtr 5) liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sD = .ok () sFee) :
    PaidFee w b sD sFee liqFee := by
  have hB := b.hB
  have hL := b.hLen
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd _)
  have hW (x : Ptr) (h : b.inDirtyDataSlots [0, 1, 2] x) :=
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
  have ctx := TransferContext.of_bundle slots frame
  have lo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (hnd 0)).1
  have nw0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (b.slot_info (hnd 0)).2.1
  have hK0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
    rwa [hCallerD, bytesToPubkey_pubkeyToBytes, hHandD]
  obtain ⟨post, _, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
    (SplTransferAuto.TransferGeometry.of_context ctx).1 (by omega) (by omega) (fun _ => ctx.disjoint) hCPI
  obtain ⟨_, _, ownsSrc, ownsDst, lenSrc, lenDst, _⟩ := post.pre
  have header (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
    (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
  have present (i : Fin 7) (len : sD.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
      (owner : accOwner sD (b.slotPtr i.val) = splTokenProgId) :
      ∃ a, c.accts (b.key i) = some a ∧ a.data.size = 165 ∧ a.owner = splTokenProgId := by
    have size := (readAccDataLen_of_dataFrame frame (hnd i)).symm.trans (congrArg UInt64.toNat len)
    obtain ⟨a, lookup⟩ : ∃ a, c.accts (b.key i) = some a := Option.ne_none_iff_exists'.mp fun hc =>
      absurd (show (c.acctOrEmpty (b.key i)).data.size = 165 from size) (by simp [Chain.acctOrEmpty, hc])
    have pre := acctOrEmpty_eq_of_lookup lookup
    exact ⟨a, lookup, pre ▸ size, pre ▸ (header i).2.1.symm.trans owner⟩
  obtain ⟨a5, e5, z5, w5⟩ := present 5 lenSrc ownsSrc
  obtain ⟨a3, e3, z3, w3⟩ := present 3 lenDst ownsDst
  have hAgr (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ b.inDirtyDataSlots [0, 1, 2] x) :=
    frame x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide) hx), hn⟩)
  have realloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have agree (i : Fin 7) (n : Nat) (clean : 3 ≤ i.val) (fit : n ≤ 253) (x : Ptr)
      (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val) n x) :
      sD.mem x = (serializeTx c metas signers ix w.progId).mem x :=
    hAgr x (Nat.le_trans (slot_geo hB (by omega) (nd i i.isLt)).1 hx.1) fun hw =>
      not_DF hB (j := i) (by omega) (nd i i.isLt) (fun hm => absurd (lt3 hm) (by omega))
        ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ (hW x hw)
  have seedKey : readPubkey sD (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := (header 0).1
  let transfer : SplTransferSlotsGen c metas signers ix w.progId sD := ⟨6, 5, 4, 3, 5, by omega, by omega,
    by omega, by omega, by omega, by omega, nd 6 (by omega), nd 5 (by omega), nd 4 (by omega), nd 3 (by omega),
    nd 5 (by omega), hTok, a5, a3, e5, e3, agree 6 88 (by decide) (by decide), agree 5 253 (by decide) (by decide),
    agree 4 170 (by decide) (by decide), agree 3 253 (by decide) (by decide), agree 5 88 (by decide) (by decide)⟩
  obtain ⟨pda, ⟨src, srcGet, srcInit, _, _, srcMint, srcOwner, _, _, srcDel, debit, amount⟩,
    ⟨dst, dstGet, dstInit, _, _, dstMint, dstOwner, _, dstDel, _, credit, received⟩, other⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok hB hPol transfer hHandD hCallerD hb.1 hb.2
      (by omega) (by omega) hCPI
  have eqAcct {i : Fin 7} {k : Pubkey} {a v : ChainAcct} (lookup : c.accts (b.key i) = some a)
      (key : b.key i = k) (old : c.accts k = some v) := Option.some.inj ((key ▸ lookup).symm.trans old)
  have srcOK := token_dirty (w := w) e5 srcGet z5 w5 srcInit srcMint
  have dstOK := token_dirty (w := w) e3 dstGet z3 w3 dstInit dstMint
  have out : FeeSplOut w c (commitTx c metas signers sFee) liqFee.toNat (b.key 0 = w.dexKey) := by
    obtain ⟨d, v, dexGet, typed, _, _, vaultGet, init, _, _, delegate, _⟩ := hInv
    constructor
    · intro same
      have key := vault same
      obtain rfl := eqAcct e5 key vaultGet
      exact ⟨_, src, vaultGet, key ▸ srcGet, srcInit, srcMint, srcOwner, srcDel delegate, by
        rw [amount, MathAuto.toNat_sub_eq debit]
        exact Nat.sub_add_cancel debit⟩
    · intro foreign
      have srcNe (key : b.key 5 = w.vaultKey) : False := by
        have der := pda fun h => w.vaultKey_not_mem_signers hSig (key ▸ h)
        have dom := hScope rfl (Nat.lt_of_lt_of_le (by decide : 0 < 7) hL) bump
        change w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) at dom
        change pdaDerive _ _ = pubkeyToBytes (b.key 5) at der
        rw [key, seedKey] at der
        exact foreign (w.vaultPdaTargetSeedUnique _ _ dom der).1
      refine ⟨?_, (other _ _ (fun eq => absurd (typed.2.1.symm.trans (eqAcct e5 eq.symm dexGet ▸ z5)) (by decide))
        (fun eq => absurd (typed.2.1.symm.trans (eqAcct e3 eq.symm dexGet ▸ z3)) (by decide)) dexGet
        (mid_agrees hB hW hAgr dexGet fun j hj mem ndj key => offD foreign j hj ndj key mem)).trans dexGet.symm⟩
      by_cases key : b.key 3 = w.vaultKey
      · obtain rfl := eqAcct e3 key vaultGet
        exact ⟨_, dst, vaultGet, key ▸ dstGet, dstInit, dstMint, dstOwner, dstDel.trans delegate, by
          rw [received, MathAuto.toNat_add_eq credit]
          exact Nat.le_add_right _ _⟩
      · exact ⟨v, v, vaultGet, other _ _ (Ne.symm srcNe) (Ne.symm key) vaultGet
          (mid_agrees hB hW hAgr vaultGet fun j hj mem ndj k => offV j hj ndj k mem),
          init, rfl, rfl, delegate, Nat.le_refl _⟩
  refine ⟨hstk, fun x hx clean => post.frame x hx (clean ∘ splFoot_sub_df (b := b) (hnd 5) (hnd 3)), ?_, ?_, out⟩
  · intro j hj mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (congrArg UInt64.toNat post.dstLen).trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup e3)).trans z3).symm
    · exact (congrArg UInt64.toNat post.srcLen).trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup e5)).trans z5).symm
  · intro j hj mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact dstOK
    · exact srcOK

private theorem vault_guard {d : Ptr} {m v t : AccountView} {s : SvmState}
    (run : checkDexVaultAndMint d m v t s = .ok () s) :
    readPubkey s t.keyPtr = splTokenProgId ∧ readPubkey s v.keyPtr = (Dex.read s d).vaultPda := by
  unfold checkDexVaultAndMint at run
  svm_symexec run using [@AccountView.requireNonDup, Percolator.Core.Kernels.checkTokenProg]
  simp only [UInt64.add_zero] at hreq_3
  exact ⟨by
    simp only [readPubkey, hreq_3, hreq_4, hreq_5, hreq_6, splTokenProgId]
    rfl,
    by simpa only [Dex.read, Dex.ptr_vaultPda] using hkey_1⟩

private theorem fee_keys {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} (accounts : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (hInv : w.Inv c) (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi)) :
    b.key 6 = splTokenProgId ∧ (b.key 0 = w.dexKey → b.key 5 = w.vaultKey) := by
  have e0 : c.accts (b.key 0) = some accounts.oD := accounts.hD
  have hPre := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  obtain ⟨token, hv⟩ := vault_guard hVM
  refine ⟨(keyPtr_read_cpi b hCpi (hnd 6)).symm.trans token, fun sameDex => ?_⟩
  obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
  have eq := Option.some.inj (e0.symm.trans (sameDex ▸ hdA))
  have hRead := Dex.readBytes_eq_read_pre b (hnd 0) (size_le e0 accounts.szD)
  rw [show b.acct 0 = accounts.oD from acctOrEmpty_eq_of_lookup e0, eq] at hRead
  have hDex := (dmp_dex_mem hPre _).trans hRead.symm
  exact (keyPtr_read_cpi b hCpi (i := 5) (hnd 5)).symm.trans (hv.trans ((congrArg Dex.vaultPda hDex).trans hVk))

open TxCommitAuto in
private theorem present_clean {b : TxSlotBundle c metas signers ix progId n} {s t : SvmState}
    {k : Pubkey} {a : ChainAcct} {entry : SolanaM Unit} {ds : List Nat} (run : entry s = .ok () t)
    (mem : MemStackOr b.sPre t (b.inDirtyDataSlots ds)) (away : Away c metas signers ds k)
    (old : c.accts k = some a) : (commitTx c metas signers t).accts k = c.accts k := by
  let wire : ChainWireEnv c progId (fun _ _ => entry s) metas signers ix n (commitTx c metas signers t) :=
    ⟨b, t, run, rfl⟩
  have effect : CommitEffect wire ds := ⟨mem⟩
  have clean : CleanKey wire.slots ds k := fun i nd eq _ =>
    away i (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) eq
  svm_commit_wire with wire

private theorem prefix_vault {d m p : Ptr} {idx slot fee : UInt64} {ab : Bool} {s t u v : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom t 56)
    (pre : MemStackOr s t (fun _ => False)) (post : MemStackOr u v (fun _ => False))
    (settle : settleAndRefreshLeg d m p idx slot ab t = .ok fee u) :
    (Dex.read v d).vaultBalance = (Dex.read s d).vaultBalance := by
  obtain ⟨sf, rwf⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p idx ab
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, balance, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pf hi slot ab t u fee rfl rfl rfl rfl room sf rwf settle
  rw [Dex.read_eq_of_memStackOr pf.vd post (fun _ _ x => x), ctx.rd, balance,
    Dex.read_eq_of_memStackOr pf.vd pre (fun _ _ x => x)]

private theorem fee_buckets (d : Dex) (fee : UInt64) (cap : fee.toNat ≤ d.totalCapital.toNat)
    (vault : fee.toNat ≤ d.vaultBalance.toNat) :
    (feeDex d fee).vaultBalance.toNat + fee.toNat = d.vaultBalance.toNat ∧
    (DexBucketsConserved d → DexBucketsConserved (feeDex d fee)) := by
  simp only [feeDex, DexBucketsConserved, MathAuto.toNat_sub_eq cap, MathAuto.toNat_sub_eq vault]
  omega

private theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hVb : (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultBalance)
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ ds fee, FeeStage w b (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee slotIdx ds fee := by
  have hB := b.hB
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := accounts.pf
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  obtain ⟨hds, hms, hfs⟩ := program_sizes b accounts
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPD (x : Ptr) (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    pflFoot_inDirty b hnd accounts h
  obtain ⟨awayV, awayD⟩ := program_clean (b := b) accounts hInv
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · have frame : MemStackOr b.sPre sFee (b.inDirtyDataSlots [0, 1, 2]) :=
      fun x h => hF x (fun hit => h (hit.imp_right (hPD x)))
    obtain ⟨dA, vA, hdA, -, -, -, hvA, -⟩ := id hInv
    refine ⟨[], 0, nofun, nofun, nofun, fun x hx hn => frame x (not_or.mpr ⟨by omega, hn ∘ Or.inl⟩), hI,
      fun mk dx => ?_, congrArg UInt64.toNat hVb, hAct, fee_zero hInv
      (present_clean hFeeBlk frame awayV hvA) _
      (fun ne => present_clean hFeeBlk frame (awayD ne) hdA),
      room.mono (by omega)⟩
    have h := hK mk dx
    exact ⟨h.1, h.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1, prefixSum⟩
  · have hDex := ctxD.rd
    have hMkt := ctxD.rm
    have hDM : DMId sFeeIn sD (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
      ⟨hDex ▸ rfl, hMkt ▸ rfl, hMkt ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
    have hMemFee := ctxD.w.weaken fun _ h => wall_pflFoot pf hi h
    have hActD := (congrArg Leg.active ctxD.rl).trans active
    have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    obtain ⟨balance, buckets⟩ := fee_buckets _ _ C V
    have hHandD := runtime.1.trans hMP.1
    have hCallerD := runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have hb := (room.of_sp_eq hspD).mono (show 449 ≤ 448 + 456 by decide)
    have hPre := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
    have frame : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b [0, 1, 2]) := by
      intro x clean
      have avoid : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :=
        fun h => clean (h.imp_right (hPD x))
      exact (hMemFee x avoid).trans ((hF x avoid).trans (congrFun hPre x))
    obtain ⟨hTok, vaultKey⟩ := fee_keys accounts hnd hInv hVM
    have paid := paid_fee hnd hInv hPol hSig hScope hb hHandD hCallerD frame hTok vaultKey
      awayV awayD hCPI
    have hWc : MemStackOr sD sFee (fun x => DF c metas signers [3, 5] x ∨
        x.toNat < ACC_MEM_LO.toNat) := fun x hx =>
      paid.foot x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
    have eD := Dex.read_eq_of_memStackOr pf.vd hWc (data_clear (ds := [3, 5]) (hnd 0) (by decide) hds)
    have eM := Market.read_eq_of_memStackOr pf.vm hWc (data_clear (ds := [3, 5]) (hnd 1) (by decide) hms)
    have hpc := data_clear (ds := [3, 5]) (hnd 2) (by decide) hfs
    obtain ⟨eH, eL⟩ := pfl_read_frame pf hWc hpc
    have eDf := eD.trans hDex
    refine ⟨[3, 5], liqFee.toNat, fun j h => by simpa using h, paid.lengths,
      paid.tokens, fun x hx hn => ?_, hI.trans (hDM.trans (dmid_of_reads eD eM eH)), ?_,
      (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans (balance.trans (congrArg UInt64.toNat hVb)),
      by rwa [eL slotIdx hi, hActD],
      paid.out,
      fee_tail_room (room.of_sp_eq hspD) paid.stack⟩
    · have clean : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :=
        not_or.mpr ⟨by omega, hn ∘ Or.inl ∘ hPD x⟩
      exact (paid.foot x hx (hn ∘ Or.inr)).trans ((hMemFee x clean).trans (hF x clean))
    · intro market dex
      have keep := hK market dex
      exact ⟨(eM.trans hMkt) ▸ keep.1, eDf ▸ buckets keep.2.2.2.2.2, (eM.trans hMkt) ▸ keep.2.1,
        eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1, gsum_frame pf hWc hpc ∘ sum ∘ prefixSum⟩

private theorem finish_prefix {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sPost sIn sSettle sFresh : SvmState} {slice : LeanSVM.ByteSlice} {mode side : UInt8}
    {n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (hP : LiqPrefix ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      slice b.progIdPtr mode side n reqQty rawB slotIdx curSlot mid shortfall freshCtx sIn sSettle sFresh) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have hB := b.hB
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := accounts.pf
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hVb := prefix_vault pf hi hSpIn hIn.1 hMem hSettle
  have hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 := by rwa [hLeg slotIdx hi, hact]
  have cert := (((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hFr.1)).trans (o13_stack_cert pf hSt.2.1)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, fee, FS⟩ := fee_stage accounts hnd hInv hPol hSig hScope hi room cert hVb hAct
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  exact finish_tail (b := b) (hCpi := hCpi) (sFee := sFee) (mode := mode) (side := side)
    hnd hInv accounts pf hi hN FS hTail
end Liquidation

theorem handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun hScope
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, _, hDMP, hMD, hPD, _⟩ := id hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  exact finish_prefix accounts hnd hInv hPol hSig hScope hP

#print axioms handleLiquidate_pres
end Percolator.Verify.TypedTradeWire2
