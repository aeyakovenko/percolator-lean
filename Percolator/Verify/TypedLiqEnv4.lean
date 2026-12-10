import Percolator.Verify.TypedLiqId

/-! Read the takeover portfolio and its kernel frame from the successful mode-1 cursor checks. -/

namespace Percolator.Verify.TypedLiqEnv4

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Chain data and runtime frame for the takeover portfolio selected by the fee-state cursor. -/
structure TakerSlots (b : TxSlotBundle c metas signers ix progId 8) (s : SvmState) : Prop where
  canonical : b.nonDup 7 = true
  writable : metaIsWritable metas (b.key 7) = true
  dex : (PortfolioHeader.read s (b.dataPtr 7)).dex = b.key 0
  account : ∃ a, c.accts (b.key 7) = some a ∧ IsPflAcct progId a ∧
    pflOf a = PortfolioHeader.read s (b.dataPtr 7) ∧
    ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt (b.dataPtr 7) (UInt64.ofNat j))
  frame : TypedLiqId.TakerFrameU (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7)
    (AccountView.keyPtr (b.slotPtr 1))

open TypedLiqMode1 (TakerGuards) in
theorem takeover_accounts (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {sF : SvmState} (ag : ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → sF.mem x = (b.sPreCpi hCpi).mem x)
    (key0 : readPubkey sF (AccountView.keyPtr (b.slotPtr 0)) = b.key 0)
    {n : UInt64} (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (nine : 9 ≤ n)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size)
    {lq lo : AccountView}
    (hc1 : AccountView.nextCursor (b.slotPtr 6) sF = .ok lq sF)
    (hg : TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq lo b.progIdPtr sF) :
    ∃ b8 : TxSlotBundle c metas signers ix progId 8, lq = b8.slotPtr 7 ∧ TakerSlots b8 sF := by
  let below (x : Ptr) := x.toNat < (b.slotPtr 6).toNat
  have hMem : MemStackOr (b.sPreCpi hCpi) sF below := fun x hx => ag x (Nat.le_of_not_lt (hx ∘ Or.inr))
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have h9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp nine
  have parsed := ((rawLoadU64_ok_iff ..).mp num).1.trans hv.numAccsEq
  rw [parsed, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at h9
  have ge6 (i : Nat) (h6 : 6 ≤ i) (hi : i ≤ metas.length) :
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
    have hi' : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hi
    have := accOffsetNat_mono (accs := txAccSpecs c metas signers) h6 hi'
    have := hv.accPtr_toNat (k := 6) (by omega)
    have := hv.accPtr_toNat hi'
    omega
  have cursor (i : Nat) (hi : i < metas.length) (after : 6 ≤ i) :=
    MemStackOr.validInput_cursor_readback hv hMem (idx := i) (txAccSpecs_length .. ▸ hi)
      fun x hx hw => absurd hw (Nat.not_lt.mpr (Nat.le_trans (ge6 i after (Nat.le_of_lt hi)) hx.1))
  cases hc1.symm.trans (cursor 6 (by omega) (by decide)).1
  have c7 := cursor 7 (by omega) (by decide)
  obtain ⟨g1, _, _, g4, _, g6, g7, _⟩ := hg
  have nd7 := c7.2.2.2.1.mp ((requireNonDup_ok_iff ..).mp g1).1
  let b8 := mkStrictBundle (progId := progId) hB (show 8 ≤ metas.length by omega)
    fun i => Fin.lastCases nd7 (fun j => b.hNonDup j (hnd j)) i
  have hv7 := hv.header_spanValid (idx := 7) (txAccSpecs_length .. ▸ by omega)
  have hI7 := serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7
  have hge7 := ge6 7 (by omega) (by omega)
  have hPid : readPubkey sF b.progIdPtr = progId := by
    have hp := b.disj_progId (hnd 6)
    have h6 : (b.slotPtr (6 : Fin 7).val).toNat ≤ b.progIdPtr.toNat := by svm_wire_arith
    exact (TypedTradeWire1.rdPk_eq (Nat.le_of_lt hp.2) fun x hx =>
      ag x (Nat.le_trans h6 hx.1)).trans b.lift_progId
  obtain ⟨ho, hl, hm, -⟩ := TypedTradeWire1.dmp_checkOwnedMagic_ok g6
  obtain ⟨a7c, hGet7, hOw7, hSz7, hMg7, hSv7⟩ := b8.unpack_owned_magic_slot_of_agree (i := 7) rfl (by decide)
    (fun x hx => ag x (Nat.le_trans hge7 hx.1)) (ho.trans hPid) hl hm
  have hdrSize : (accHeaderSize ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega))).toNat = 88 := by
    simp [accHeaderSize, nd7]
  have w7 := (b8.unpack_requireWritable_meta_of_eq (i := 7) rfl
    (c7.2.1.readU8 hv7 (hdrSize ▸ by decide)).symm g4).1
  have hdp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  have sz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
    (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hGet7)).trans hSz7
  have keySpan : FrameAuto.WithinSlot b8 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) rfl (by
      change 40 ≤ 88 + (b8.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      svm_wire_arith)
  have takerSpan : FrameAuto.WithinSlot b8 7 (b8.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span rfl (Nat.le_trans (Nat.le_of_eq sz7.symm) (Nat.le_add_right _ _))
  have keyDisj := FrameAuto.slots_disjoint keySpan takerSpan (by decide) rfl rfl
  have tq : PFrame (b.dataPtr 0) (b.dataPtr 1) (b8.dataPtr 7) :=
    ⟨pf.vd, pf.vm, hSv7, pf.dm, b8.lift_disj_data (i := 0) (j := 7) (by decide) rfl rfl hS0 (Nat.le_of_eq sz7.symm),
      b8.lift_disj_data (i := 1) (j := 7) (by decide) rfl rfl hS1 (Nat.le_of_eq sz7.symm)⟩
  have agree : DataAgrees sF (b8.dataPtr 7) a7c := by
    intro j hj
    have address := u64_add_ofNat_toNat_noWrap (a := b8.dataPtr 7) (k := j) (by
      change (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)).toNat + j < 2 ^ 64
      omega)
    have after : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)).toNat := by omega
    rw [ag _ (address.symm ▸ Nat.le_trans after (Nat.le_add_right _ _))]
    have old : b8.acct 7 = a7c := acctOrEmpty_eq_of_lookup hGet7
    rw [← old]
    exact ((b8.slot_info (i := 7) rfl).2.2.2.2.2.2.2.2.2 j (sz7.symm ▸ hj)).symm
  exact ⟨b8, rfl, rfl, w7, ((PortfolioHeader.require_dex_ok_iff ..).mp g7).1.trans key0,
    ⟨a7c, hGet7, ⟨hOw7, portfolioLayout_totalSize ▸ hSz7, hMg7⟩,
      chain_hdr_eq_read hSv7 agree, fun _ hj => chain_leg_eq_read hSv7 agree hj⟩,
    ⟨tq, b8.lift_disj_data (i := 2) (j := 7) (by decide) rfl rfl hS2 (Nat.le_of_eq sz7.symm), keyDisj,
      Nat.le_of_lt (b.keyPtr_spanValid (hnd 1)).2⟩⟩

end Percolator.Verify.TypedLiqEnv4
