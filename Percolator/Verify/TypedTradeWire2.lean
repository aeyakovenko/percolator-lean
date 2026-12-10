/- Liquidation preservation across settlement, the optional SPL fee, and both liquidation modes. -/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM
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

section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
/-! ## A. The prefix chain `s0 ⟶ sFeeIn` as one certificate -/
/-! ## B. SPL fee slots: preconditions without a pre-existing `SplTransferSlotsGen` -/
/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false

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

/-- A present account of size `N` is not the vault (`165` bytes) unless `N = 165`, nor the dex (`Dex.size`) unless
    `N = 136`. -/
private theorem key_ne {w : TypedWorld} (hInv : w.Inv c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩ <;> rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ hvI.2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)

/-! ## C. The fee-block / CPI step on the typed records -/
/-- Output of the fee stage relative to the entry state `s0`: the SPL footprint data `dsS / SP`, the footprint of
    everything up to the fee CPI, and the post-fee certificate. -/
private structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7) (d m p : Ptr)
    (s0 sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (SP : Ptr → Prop) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  hSPsub : ∀ x, SP x → DF c metas signers dsS x
  hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
    ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧ ¬ inSpanNat (b.slotPtr j + 88) 4 x
  hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
    o.owner = splTokenProgId ∧ o.data.size = 165
  foot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) → sFee.mem x = s0.mem x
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

/-- Transport of the fee `FeeSplOut` across the mode tail (footprint `DF dsT`), for the vault and the (foreign) dex
    key, whose slots lie outside the tail's dirty slots. -/
private theorem feeSplOut_c2 {w : TypedWorld} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    {b : TxSlotBundle c metas signers ix w.progId 7} (hnd : ∀ i, b.nonDup i = true) {d m p : Ptr}
    {sFee sPost : SvmState} {slotIdx : UInt64} {dsS dsT : List Nat} {SP : Ptr → Prop} {fee : Nat}
    (FS : FeeStage w b d m p (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee slotIdx dsS SP fee)
    (hMem : MemStackOr sFee sPost (DF c metas signers dsT))
    (hV : ∀ (j : Nat) (hj : j < metas.length), NdSlot c metas signers j hj → (metas[j]'hj).key = w.vaultKey → j ∉ dsT)
    (hD : b.key 0 ≠ w.dexKey → ∀ (j : Nat) (hj : j < metas.length), NdSlot c metas signers j hj →
      (metas[j]'hj).key = w.dexKey → j ∉ dsT) :
    FeeSplOut w c (commitTx c metas signers sPost) fee (b.key 0 = w.dexKey) := by
  have clear {j : Nat} (hj : j < metas.length) (hndj : NdSlot c metas signers j hj) {x : Ptr}
      (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) :
      ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have := slot_geo hB hj hndj
    have hxf : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull
      rcases hx with hx | hx <;> svm_wire_arith
    rintro (hA | hS)
    · by_cases hj3 : j < 3
      · refine hdr_not_dirtyData b (dirty := [0, 1, 2]) (i := ⟨j, by omega⟩) (hnd ⟨j, by omega⟩) x ?_ hA
        show inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x
        svm_wire_arith
      · exact not_DF hB hj hndj (fun hm => hj3 (lt3 hm)) hxf
          (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots hA))
    · obtain ⟨i, hi, hid, hndi, hfull⟩ := FS.hSPsub x hS
      by_cases hij : i = j
      · subst hij
        have := FS.hSPhdr i (by rcases FS.hdsS i hid with h | h <;> omega) hid x hS
        exact hx.elim this.1 this.2.1
      · exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj hij hndi hndj hxf hfull
  have tr (k : Pubkey) (hkne : ∀ (j : Nat) (hj : j < metas.length), NdSlot c metas signers j hj →
      (metas[j]'hj).key = k → j ∉ dsT) :
      (commitTx c metas signers sPost).accts k = (commitTx c metas signers sFee).accts k := by
    cases hw : metaIsWritable metas k with
    | false => simp only [commitTx_readOnly_eq c metas signers _ hw]
    | true =>
      obtain ⟨j, hj, rfl, nd, -⟩ := commitTx_writable_slot c metas signers sPost hw
      exact commitTx_transport_df hB hj nd (hkne j hj nd rfl) hw hMem
        (slot_hdr_intact_split (progId := w.progId) hB FS.foot hj nd (fun _ hx => clear hj nd (Or.inl hx))
          fun _ hx => clear hj nd (Or.inr hx)).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [tr _ hV] using FS.out1.1 h
  · simpa only [tr _ hV, tr _ (hD h)] using FS.out1.2 h

private theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])

/-- The fee-CPI footprint (`src = slot 5`, `dst = slot 3`) misses the owner, `dataLen` and data head of slots 3 / 5. -/
private theorem spl_hdr_pos (hB : AgaveTxBounds c metas signers ix) (h7 : 7 ≤ metas.length)
    (nd5 : NdSlot c metas signers 5 (by omega)) (nd3 : NdSlot c metas signers 3 (by omega)) : ∀ j : Nat, j ∈ [3, 5] →
    ∀ x, SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) x →
    ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x := by
  intro j hjm x hx
  have h5 := (slot_geo hB (i := 5) (by omega) nd5).2
  have h3 := (slot_geo hB (i := 3) (by omega) nd3).2
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB (i := 5) (j := 3)
    (by omega) (by omega) (by omega) nd5 nd3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  unfold SplTransferFootprintGen at hx
  rcases hjm with rfl | rfl <;> svm_wire_arith

/-- A data span of a non-duplicate slot (within the account's data size) lies in the slot's full extent. -/
private theorem dataspan_full (hB : AgaveTxBounds c metas signers ix) {progId : Pubkey} {i : Nat}
    (hi : i < metas.length) (hnd : NdSlot c metas signers i hi) {n : UInt64} (hn : n.toNat ≤ (c.acctOrEmpty
      (metas[i]'hi).key).data.size) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) : inSlotFull (accPtr
    ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have := (serializeTx_slot_info c metas signers ix progId hB hi hnd).2.1
  unfold inSlotFull
  svm_wire_arith

/-- The data span of a non-duplicate slot `j ∉ ds` misses `W ⊆ DF ds` and everything below `ACC_MEM_LO`. -/
private theorem span_clear (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : NdSlot c metas signers j hj) {ds : List Nat} (hjd : j ∉ ds) {W : Ptr → Prop}
    (hW : ∀ x, W x → DF c metas signers ds x) {n : UInt64} (hn : n.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (x : Ptr) (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) n x) :
    ¬ (W x ∨ x.toNat < ACC_MEM_LO.toNat) := by
  have hf := dataspan_full (progId := Pubkey.zero) hB hj hnd hn hx
  have := slot_geo hB hj hnd
  unfold inSlotFull at hf
  exact fun h => h.elim (not_DF hB hj hnd hjd hf ∘ hW x) fun h => by svm_wire_arith
/-! ## D. Mode 0 without `PflMmExactRead`: market invariant and authority keys -/
/-- Mode-0 dispatch (`WINDDOWN` close or active ADL, then victim debit / free) preserves `MktGlobalInv` and the
    market authority keys under the market / dex invariants only (no `PflMmExactRead`). -/
private theorem mode0_keeps_mkt {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') (hI : MktGlobalInv (Market.read s m))
    (hC : DexBucketsConserved (Dex.read s d)) :
    MktGlobalInv (Market.read s' m) ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) := by
  unfold mode0Phase at h
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mkt, frozen, step⟩ : MktGlobalInv (Market.read mid m) ∧
        mktFrozenFields (Market.read mid m) = mktFrozenFields (Market.read s m) ∧ StackStep s mid 48 := by
    split at close
    · have room : StackRoom s 16 := hSp.mono (by omega)
      obtain ⟨_, ctx, keep, _⟩ :=
        closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG) rawClose true s mid rfl rfl rfl rfl room hI hC close
      exact ⟨ctx.rm ▸ keep.1, ctx.rm ▸ keep.2.1,
        (closeSingleLegSide_frame pf (side == SIDE_LONG) rawClose true room close).2.mono (by omega)⟩
    · obtain ⟨_, ctx, mkt, frozen, step⟩ := adlActive_inv pf hi Ctx.init (hSp.mono (by omega)) hI hC side rawClose close
      exact ⟨ctx.rm ▸ mkt, ctx.rm ▸ frozen, step.mono (by omega)⟩
  obtain ⟨_, _, _, _, mkt', frozen', _⟩ :=
    debitFree_id_frame_gsum pf hi rawClose curSlot (step.room_after (hSp.mono (by omega))) tail
  exact ⟨mkt' mkt, frozen'.trans frozen⟩

end Liquidation
/-! ## E. Main assembly -/
theorem handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate := by
  intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun hScope
  obtain ⟨b, slice, mode, side, n, reqQty, rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
    hnd, pf, W0, W1, W2, o0, o1, o2, mdex, pdex, k35, hm, hv, hP⟩ :=
    liq_prefix_settle_fresh_preserves hB hCpi hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, hKN, hmode, hi, hside, hrawB, hcur, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, hmsf, hFeeBlk, hTail⟩ := hP
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 2048)
    (by omega)
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := findLegLoop_active _ mid _ 0 slotIdx sIn sIn rfl hLoc hi
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hVb : (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance =
      (Dex.read (serializeTxWithCpi c metas signers ix w.progId hCpi) (b.dataPtr 0)).vaultBalance := by
    obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge _ _ _ slotIdx _
    obtain ⟨⟨D', M', H', L', _, _, _, _, _, ctx, -, -, hV, -⟩, -, -⟩ :=
      settleAndRefreshLeg_spec pf hi curSlot _ sIn sSettle shortfall rfl rfl rfl rfl hSpIn hSF hRW hSettle
    rw [Dex.read_eq_of_memStackOr pf.vd hMem (fun _ _ h => h), ctx.rd, hV,
      Dex.read_eq_of_memStackOr pf.vd hIn.1 (fun _ _ h => h)]
  have hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 := by rwa [hLeg slotIdx hi, hact]
  obtain ⟨a0, e0, ow0, z0, mg0⟩ := o0
  obtain ⟨a1, e1, ow1, z1, mg1⟩ := o1
  obtain ⟨a2, e2, ow2, z2, mg2⟩ := o2
  have hds := size_le e0 z0
  have hms := size_le e1 z1
  have hfs := size_le e2 z2
  have hL := b.hLen
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have hSt0 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hW (x : Ptr) (h : b.inDirtyDataSlots [0, 1, 2] x) : DF c metas signers [0, 1, 2] x :=
    inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)
  have hPD (x : Ptr) (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    pflFoot_inDirty b hnd pf hds hms hfs h
  have n0 := (key_ne hInv e0 z0).1 (by decide)
  obtain ⟨n1, n1d⟩ := (key_ne hInv e1 z1).imp (· (by decide)) (· (by decide))
  obtain ⟨n2, n2d⟩ := (key_ne hInv e2 z2).imp (· (by decide)) (· (by decide))
  obtain ⟨hF, hI, hK, prefixSum⟩ :=
    (((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hFr.1)).trans (o13_stack_cert pf hSt.2.1)
  obtain ⟨dsS, SP, fee, FS⟩ : ∃ (dsS : List Nat) (SP : Ptr → Prop) (fee : Nat), FeeStage w b (b.dataPtr 0)
      (b.dataPtr 1) (b.dataPtr 2) (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee slotIdx dsS SP fee := by
    rcases liqFeeBlock_id_frame_gsum pf hi _ _ liqFee _ _ _ _ _ (congrArg PortfolioHeader.capital hHdr)
      (congrArg Leg.lockedMm (hLeg slotIdx hi)) hLe hFeeBlk with
      ⟨-, rfl⟩ | ⟨hpos, sD, hDM, hDex, hMkt, hActD, hMemFee, hspD, hCapD, hVD, hGD, -, -, hCPI⟩
    · have hfoot (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ b.inDirtyDataSlots [0, 1, 2] x) :
          sFee.mem x = (serializeTx c metas signers ix w.progId).mem x :=
        hF x (not_or.mpr ⟨by omega, hn ∘ hPD x⟩)
      obtain ⟨dA, vA, hdA, -, -, -, hvA, -⟩ := id hInv
      refine ⟨[], fun _ => False, 0, nofun, nofun, nofun, nofun, fun x hx hn => hfoot x hx (hn ∘ Or.inl), hI,
        fun mk dx => ?_, congrArg UInt64.toNat hVb, hAct, liq_fee_spl_gen_bridge_zero hInv
        (liq_untouched hB hfoot hW (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2)) fun h => by simp [h] at hvA) _
        (fun hne => liq_untouched hB hfoot hW (off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d))
          fun h => by simp [h] at hdA), (liq_fee_room (hSp0.mono (by omega)) hStAll hSt rfl (Or.inl rfl)).2.2⟩
      have h := hK mk dx
      exact ⟨h.1, h.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1, prefixSum⟩
    · have hMPfee : MPq sFeeIn sFee := MPq.of_pres (by
        unfold liqFeeBlock
        ikunf
        repeat' (first | mps | exact Percolator.Verify.TypedLiqMeta.mp_cpi _ _ _ _ _ _ _ _ _ _)) hFeeBlk
      have hMPcpi : MPq sD sFee := MPq.of_pres (Percolator.Verify.TypedLiqMeta.mp_cpi _ _ _ _ _ _ _ _ _ _) hCPI
      have hHandD : sD.cpiHandler = hCpi := hMPcpi.1.symm.trans (hMPfee.1.trans hMP.1)
      have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId := hMPcpi.2.symm.trans (hMPfee.2.trans
        (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2))
      have hb := liq_fee_sp_bounds (hSp0.mono (by omega) : StackRoom _ (336 + 56 + 449)) hStAll hSt hspD
      have hPre := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
      have frame : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b [0, 1, 2]) := by
        intro x clean
        have avoid : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :=
          fun h => clean (h.imp_right (hPD x))
        exact (hMemFee x avoid).trans ((hF x avoid).trans (congrFun hPre x))
      have hTok : b.key 6 = splTokenProgId := (keyPtr_read_cpi b hCpi (i := 6) (hnd 6)).symm.trans (by
        unfold checkDexVaultAndMint at hVM
        iterate 3
          obtain ⟨_, check, hVM⟩ := bind_pureM_ok (PureM.requireNonDup _ _) hVM
        obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp hVM
        exact (TypedVaultSpecs.kernel_checkToken_iff .. |>.mp checked).1)
      let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frame
      have lo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (hnd 0)).1
      have nw0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        (b.slot_info (hnd 0)).2.1
      have hK0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
      obtain ⟨hstk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfrm, -,
        ownsSrc, ownsDst, lenSrc, lenDst, -, -⟩ :=
        tokenTransferCheckedSigned_general_ok_spec hPol hHandD hb.1 hb.2 ctx.tokenLo ctx.tokenEnd ctx.tokenId
          ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo ctx.authorityEnd
          (by omega) (by omega) ctx.distinct ctx.disjoint hCPI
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
      let X : VaultXferGen w c metas signers ix hCpi sD sFee := ⟨hB, hPol, hSig, ⟨6, 5, 4, 3, 5, by omega, by omega,
        by omega, by omega, by omega, by omega, nd 6 (by omega), nd 5 (by omega), nd 4 (by omega), nd 3 (by omega),
        nd 5 (by omega), hTok, a5, a3, e5, e3, agree 6 88 (by decide) (by decide), agree 5 253 (by decide) (by decide),
        agree 4 170 (by decide) (by decide), agree 3 253 (by decide) (by decide), agree 5 88 (by decide) (by decide)⟩,
        hHandD, hCallerD, hb.1, hb.2, liqFee, _, AccountView.keyPtr (b.slotPtr 0), _,
        (seedKey ▸ hScope rfl (by omega) _), by omega, by omega, hCPI, rfl⟩
      have agrees : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ k a,
          (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
          TypedCommitAndSplBridge.MidAgrees c metas signers ix w.progId sD k a := by
        rintro ne k a (rfl | rfl) lookup
        · exact mid_agrees hB hW hAgr lookup fun j hj mem _ key =>
            off3 (P := fun _ _ => True) (fun _ => n0) (fun _ => n1) (fun _ => n2) j hj trivial key mem
        · exact mid_agrees hB hW hAgr lookup fun j hj mem _ key => off3 (P := fun _ _ => True)
            (fun _ => ne ∘ seedKey.trans) (fun _ => n1d) (fun _ => n2d) j hj trivial key mem
      have vaultKey (same : readPubkey sD X.keySeedPtr = w.dexKey) : b.key 5 = w.vaultKey := by
        have sameDex := seedKey.symm.trans same
        obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
        have eq := Option.some.inj (e0.symm.trans (sameDex ▸ hdA))
        have hRead := Dex.readBytes_eq_read_pre b (hnd 0) hds
        rw [show b.acct 0 = a0 from acctOrEmpty_eq_of_lookup e0, eq] at hRead
        have hDex := (dmp_dex_mem hPre _).trans hRead.symm
        exact (keyPtr_read_cpi b hCpi (i := 5) (hnd 5)).symm.trans (hv.trans ((congrArg Dex.vaultPda hDex).trans hVk))
      have hSPsub : ∀ x, SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3) x → DF c metas signers [3, 5] x :=
        fun x hx => DF_mono (fun j hj => by simpa [or_comm] using hj) (splFoot_sub_df hB (by omega) (by omega)
          (nd 5 (by omega)) (nd 3 (by omega)) (acctOrEmpty_eq_of_lookup e5 ▸ z5) (acctOrEmpty_eq_of_lookup e3 ▸ z3) hx)
      have hWc : MemStackOr sD sFee (fun x => SplTransferFootprintGen (b.slotPtr 5) (b.slotPtr 3) x ∨
          x.toNat < ACC_MEM_LO.toNat) := fun x hx =>
        hfrm x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
      have eD := Dex.read_eq_of_memStackOr pf.vd hWc (span_clear hB _ (nd 0 (by omega)) (by decide) hSPsub hds)
      have eM := Market.read_eq_of_memStackOr pf.vm hWc (span_clear hB _ (nd 1 (by omega)) (by decide) hSPsub hms)
      have hpc := span_clear hB _ (nd 2 (by omega)) (by decide) hSPsub hfs
      obtain ⟨eH, eL⟩ := pfl_read_frame pf hWc hpc
      have eDf := eD.trans hDex
      refine ⟨[3, 5], _, liqFee.toNat, fun j h => by simpa using h, hSPsub,
        fun j _ => spl_hdr_pos hB hL (nd 5 (by omega)) (nd 3 (by omega)) j,
        fun j hj hjm o ho => ?_, fun x hx hn => ?_, hI.trans (hDM.trans (dmid_of_reads eD eM eH)), ?_,
        (congrArg (·.vaultBalance.toNat + liqFee.toNat) eD).trans (hVD.trans (congrArg UInt64.toNat hVb)),
        by rwa [eL slotIdx hi, hActD],
        seedKey ▸ liq_fee_spl_gen_bridge_pos X hInv agrees _ rfl vaultKey,
        (liq_fee_room (hSp0.mono (by omega)) hStAll hSt hspD (Or.inr hstk)).2.2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
        rcases hjm with rfl | rfl
        · exact Option.some.inj (ho.symm.trans e3) ▸ ⟨w3, z3⟩
        · exact Option.some.inj (ho.symm.trans e5) ▸ ⟨w5, z5⟩
      · have clean : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :=
          not_or.mpr ⟨by omega, hn ∘ Or.inl ∘ hPD x⟩
        exact (hfrm x hx (hn ∘ Or.inr)).trans ((hMemFee x clean).trans (hF x clean))
      · intro market dex
        have keep := hK market dex
        refine ⟨(eM.trans hMkt) ▸ keep.1, ?_, (eM.trans hMkt) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
          gsum_frame pf hWc hpc ∘ hGD hAct ∘ prefixSum⟩
        have k6 := keep.2.2.2.2.2
        simp only [DexBucketsConserved, feeDex, eDf, hDex] at k6 hCapD hVD ⊢
        omega
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, hlo, hG⟩ := liqTail_mode1_guards _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    obtain ⟨hNum, hlen⟩ := liq_numAccounts (progId := w.progId) hB hCpi
    have h9 : 9 ≤ metas.length := by
      have := UInt64.le_iff_toNat_le.mp hn9
      rwa [(SvmStep.ok.inj (hN.symm.trans hNum)).1, hlen] at this
    have hWfoot : ∀ x : Ptr, b.inDirtyDataSlots [0, 1, 2] x ∨ SP x → x.toNat < (b.slotPtr 6).toNat := fun x hx =>
      hx.elim (fun hx => df_below_ptr hB (by omega) (fun j hj => Nat.lt_of_lt_of_le (lt3 hj) (by decide)) (hW x hx))
      fun hx => df_below_ptr hB (by omega) (fun j hj => by rcases FS.hdsS j hj with h | h <;> omega) (FS.hSPsub x hx)
    have hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) := by
      intro x hx
      have := slot_geo hB (i := 0) (by omega) (nd 0 (by omega))
      change inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 32 x at hx
      have hx88 : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x := by svm_wire_arith
      rintro (hW | hW)
      · exact hdr_not_dirtyData b (i := 0) (hnd 0) x hx88 hW
      · exact not_DF hB (by omega) (nd 0 (by omega)) (fun h => by rcases FS.hdsS 0 h with h | h <;> omega)
          ⟨hx88.1, Nat.lt_of_lt_of_le hx88.2 (by omega)⟩ (FS.hSPsub x hW)
    have tkGen := fun (lq' lo' : AccountView) h1 h2 hg' => liq_taker_cursor_slots_acc hB hCpi b hnd
      (W := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) FS.foot hWfoot hK0 h9 pf hds hms hfs (lq := lq')
      (lo := lo') h1 h2 hg'
    obtain ⟨lq2, hlq2, hO⟩ := mode1_id_frame_gsum pf hi (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6)
      b.progIdPtr n shortfall side _ curSlot mid freshCtx rfl rfl rfl FS.room (fun lq' lo' h1 h2 hg' =>
        match (tkGen lq' lo' h1 h2 hg').2 with | ⟨g1, g2, g3, g4⟩ => ⟨g1, g2, g3, g4⟩) hTail
    obtain rfl := (SvmStep.ok.inj (hlq2.symm.trans hlq)).1
    obtain ⟨ts, tg⟩ := tkGen lq2 lo hlq hlo hG
    obtain rfl := ts.lq_eq
    obtain ⟨oQ, eQ, owQ, zQ, mgQ⟩ := ts.acct7
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    have hWmem : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sFee
        (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => FS.foot x (Nat.le_of_not_lt fun h => hx (Or.inr (Or.inr h))) (fun h => hx (Or.inr (Or.inl h)))
    have hqclear := span_clear hB (W := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) (by omega) ts.nd7
      (fun h => (List.mem_append.mp h).elim (fun h => absurd (lt3 h) (by omega))
        fun h => by rcases FS.hdsS 7 h with h | h <;> omega)
      (fun x h => h.elim (DF_mono (fun _ => List.mem_append_left _) ∘ hW x)
        (DF_mono (fun _ => List.mem_append_right [0, 1, 2]) ∘ FS.hSPsub x)) (Nat.le_of_eq hz7.symm)
    have hQrd := pfl_read_frame tg.pf hWmem hqclear
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := hO
    have hMemT : MemStackOr sFee sPost (DF c metas signers [7, 0, 1, 2]) := by
      refine MemStackOr.weaken (fun x hx => ?_) hU2.2.2.2
      have hsub := DF_mono (c := c) (metas := metas) (signers := signers) (x := x) fun j hj =>
        List.mem_cons_of_mem 7 (l := [0, 1, 2]) hj
      exact hx.elim (hsub ∘ hW x ∘ hPD x) (·.elim (hsub ∘ hW x ∘ hPD x ∘ Or.inl)
        (·.elim (hsub ∘ hW x ∘ hPD x ∘ Or.inr ∘ Or.inl) fun hx => ⟨7, by omega, by decide, ts.nd7,
          dataspan_full (progId := w.progId) hB (i := 7) (by omega) ts.nd7 (Nat.le_of_eq hz7.symm) hx⟩))
    refine liq_stepFacts_of_cert_tk w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex
      (FS.id.trans hU2.1) fee (by omega) ts.nd7 ts.w7 ⟨eQ, owQ, zQ, mgQ⟩ ts.sv7 ts.dex7
      ⟨hU2.2.1.2.2.2.1.trans (congrArg PortfolioHeader.magic hQrd.1),
        hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hQrd.1)⟩ (fun _ hM hC' hG hGq => ?_)
      (fun _ hM hC' => ?_) ((congrArg (·.toNat + fee) hU2.2.2.1).trans FS.vbal) FS.hdsS SP FS.hSPsub FS.hSPhdr
      (fun x hx hn => ?_) FS.hSplTy
      (feeSplOut_c2 hB hnd FS hMemT (off7 (fun _ => n7) (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2)))
        fun hne => off7 (fun _ => n7d) (off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d)))
    · obtain ⟨m1, c1, k1, _, _, g1⟩ := FS.keeps hM hC'
      obtain ⟨m2, c2, k2, -, -⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act (g1 hG), k2.trans k1, hQgs m1 c1 (gsum_frame tg.pf hWmem hqclear hGq)⟩
    · obtain ⟨m1, c1, _, mint, pda, _⟩ := FS.keeps hM hC'
      obtain ⟨-, -, -, qm, vp⟩ := hK2 m1 c1
      exact ⟨qm.trans mint, vp.trans pda⟩
    · have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      have hnP : ¬ PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x := fun h => hn (Or.inl (hPD x h))
      exact (hU2.2.2.2 x fun h => h.elim hnS (·.elim hnP (·.elim (hnP ∘ Or.inl) (·.elim (hnP ∘ Or.inr ∘ Or.inl)
        fun h => hn (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩)))))).trans
        (FS.foot x hx fun h => hn (h.imp_right Or.inr))
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, -, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine liq_stepFacts_of_cert w hCpi hB hInv b hnd (s0 := serializeTxWithCpi c metas signers ix w.progId hCpi)
      (sPost := sPost) rfl ⟨e0, ow0, z0, mg0⟩ ⟨e1, ow1, z1, mg1⟩ ⟨e2, ow2, z2, mg2⟩ W0 W1 W2 pf mdex pdex
      (FS.id.trans tId) fee (fun _ hM hC' hG => ?_)
      (fun _ hM hC' => by
        rw [tDex]
        exact ⟨(FS.keeps hM hC').2.2.2.1, (FS.keeps hM hC').2.2.2.2.1⟩)
      ((congrArg (·.vaultBalance.toNat + fee) tDex).trans FS.vbal) FS.hdsS SP FS.hSPsub FS.hSPhdr
      (fun x hx hn => ?_) FS.hSplTy
      (feeSplOut_c2 hB hnd FS (MemStackOr.weaken (fun x h => hW x (hPD x h)) tMem)
        (off3 (fun _ => n0) (fun _ => n1) (fun _ => n2)) fun hne => off3 (fun _ => hne) (fun _ => n1d) (fun _ => n2d))
    · obtain ⟨m1, c1, k1, _, _, g1⟩ := FS.keeps hM hC'
      obtain ⟨m2, k2⟩ := mode0_keeps_mkt pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
      exact ⟨m2, tDex ▸ c1, tG FS.act (g1 hG), k2.trans k1⟩
    · have hnS : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      exact (tMem x fun h => h.elim hnS fun h => hn (Or.inl (hPD x h))).trans (FS.foot x hx hn)
#print axioms handleLiquidate_pres
end Percolator.Verify.TypedTradeWire2
