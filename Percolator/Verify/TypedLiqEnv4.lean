import LeanSVM
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.MathAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqMode1

/-!
Liquidation commits share three program slots and the optional fee SPL transfer.
Mode 1 adds a writable takeover portfolio and its signing authority.
-/

namespace Percolator.Verify.TypedLiqEnv4

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq)
open Percolator.Verify.TypedCommitAndSplBridge (MidAgrees)

/-- Literal / ABI-offset / layout-size facts preloaded by the local `lomega` tactic (`omega` plus these facts). -/
private theorem lomega_facts : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 ∧ (40 : UInt64).toNat = 40 ∧
    (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧ (80 : UInt64).toNat = 80 ∧ (88 : UInt64).toNat = 88 ∧
    (253 : UInt64).toNat = 253 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 ∧ ABI.accStrideRoundAdd.toNat = 10343 ∧
    ABI.accDataLenOffset.toNat = 80 ∧ ABI.accLamportsOffset.toNat = 72 ∧ ABI.accKeyOffset.toNat = 8 ∧
    ABI.accIsSignerOffset.toNat = 1 ∧ ABI.accIsWritableOffset.toNat = 2 ∧ PflOff.size.toNat = 976 ∧
    Dex.size.toNat = 136 ∧ Market.size.toNat = 464 ∧ STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
local macro "lomega" : tactic => `(tactic| (
  have := lomega_facts
  omega))

private theorem aoe {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a :=
  by rw [Chain.acctOrEmpty, h]

section Cursor

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Full-slot dirty predicate (index based, bundle free): the union of the full serialized extents of the
non-duplicate slots in `ds`. -/
def DF (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (i : Nat) (hi : i < metas.length), i ∈ ds ∧
    ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false ∧
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x

/-- `numAccounts` of the serialized transaction input is `metas.length`. -/
theorem liq_numAccounts (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler) :
    Input.numAccounts ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (UInt64.ofNat metas.length) (serializeTxWithCpi c metas signers ix progId hCpi) ∧
    (UInt64.ofNat metas.length).toNat = metas.length := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  refine ⟨(rawLoadU64_ok_iff ..).mpr ⟨by rw [hv.numAccsEq, txAccSpecs_length], rfl⟩, ?_⟩
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (txAccSpecs_length .. ▸ hv.lenLt64)]

/-- Every address of a slot-`i` header lies at or after `accPtr i`, hence above every dirty slot below `i`. -/
theorem df_below_ptr (hB : AgaveTxBounds c metas signers ix)
    {ds : List Nat} {i : Nat} (hi : i ≤ metas.length) (hds : ∀ j ∈ ds, j < i) {x : Ptr}
    (hx : DF c metas signers ds x) : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  obtain ⟨j, hj, hjd, hnd, hx⟩ := hx
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hj' : j < (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hj
  have hi' : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hi
  have hS := hv.slotsValid j hj'
  simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have hBnd := hStr ▸ accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hj hnd).2.2.2.2.2.2, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by lomega)]
  have h1 := accOffsetNat_succ hj'
  have h2 := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := j + 1) (j := i) (hds j hjd) hi'
  have p1 := hv.accPtr_toNat (Nat.le_of_lt hj')
  have p2 := hv.accPtr_toNat hi'
  unfold inSlotFull inSpanNat at hx
  lomega

open Percolator.Verify.TypedKernelInvPfl in
/-- Pure geometry of the takeover portfolio `q` relative to the victim triple: everything of `TakerFrame` that
does not depend on the chain invariant (`mm`, `clean` are *not* derivable from the geometry). -/
structure TakerGeom (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

/-- Facts about bundle slots 7 (`takerPfl`) and 8 (`takerOwner`) extracted from the cursor steps and the
`TakerGuards` of the mode-1 arm of `liqTail`. -/
structure TakerSlots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) (h9 : 9 ≤ metas.length) (lq lo : Ptr) : Prop where
  lq_eq : lq = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7
  lo_eq : lo = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8
  nd7 : ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega)).isDup = false
  nd8 : ((txAccSpecs c metas signers)[8]'(txAccSpecs_length .. ▸ by omega)).isDup = false
  w7 : metaIsWritable metas (metas[7]'(by omega)).key = true
  sig8 : (metas[8]'(by omega)).key ∈ signers
  ne7 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[7]'(by omega)).key
  ne8 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[8]'(by omega)).key
  ne78 : (metas[7]'(by omega)).key ≠ (metas[8]'(by omega)).key
  acct7 : ∃ a : ChainAcct, c.accts (metas[7]'(by omega)).key = some a ∧ a.owner = progId ∧
    a.data.size = PflOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO
  sv7 : SpanValid (AccountView.dataPtr lq) PflOff.size
  dex7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.dataPtr lq)).dex =
    (metas[0]'(by omega)).key
  own7 : (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.dataPtr lq)).owner =
    (metas[8]'(by omega)).key

open Percolator.Verify.TypedLiqMode1 (TakerGuards) in
/-- **Slots 7–8 (`nextCursor`) bundle geometry.**  From the entry state `serializeTxWithCpi …`, the cursor steps of
`liqTail`'s mode-1 arm (`tokProg → takerPfl → takerOwner`) evaluated at any state `sF` reached through a write
footprint `W` below slot 6 land on slots 7 and 8. The eight `TakerGuards` then yield the slot-7/8
metadata (`TakerSlots`: non-duplicate, writable, signer, distinct keys, program-owned/magic/exact-size chain
account, `.dex`/`.owner` readbacks) and the pure geometry `TakerGeom` (`PFrame d m q`, disjointness from the victim
portfolio, from the market-key span). -/
theorem liq_taker_cursor_slots (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (b.slotPtr 6).toNat)
    (hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x → ¬ W x)
    (h9 : 9 ≤ metas.length)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size)
    {lq lo : AccountView}
    (hc1 : AccountView.nextCursor (b.slotPtr 6) sF = .ok lq sF)
    (hc2 : AccountView.nextCursor lq sF = .ok lo sF)
    (hg : TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq lo b.progIdPtr sF) :
    TakerSlots c metas signers ix progId hCpi h9 lq lo ∧
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq)
      (AccountView.keyPtr (b.slotPtr 1)) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hW' : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := hW
  have ag (x : Ptr) (hx : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat) :
      sF.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x := by
    have hlo := hv.aboveAccLo
    have hp6 := hv.accPtr_toNat (k := 6) (txAccSpecs_length .. ▸ (by omega : 6 ≤ metas.length))
    exact hMem x fun h => h.elim (fun _ => by lomega) fun hw => absurd (hW' x hw) (by omega)
  have ge6 (i : Nat) (h6 : 6 ≤ i) (hi : i ≤ metas.length) :
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
    have hi' : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hi
    have := accOffsetNat_mono (accs := txAccSpecs c metas signers) h6 hi'
    have := hv.accPtr_toNat (k := 6) (by omega)
    have := hv.accPtr_toNat hi'
    omega
  -- cursor steps through slots 6, 7, 8 (their headers lie above the footprint)
  have key (i : Nat) (hi : i < metas.length) (h6 : 6 ≤ i) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) sF =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (i + 1)) sF ∧
      AccMemUnchanged (serializeTxWithCpi c metas signers ix progId hCpi) sF
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
        (accHeaderSize ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi))) ∧
      (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = ABI.nonDupMarker ↔
        ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false) :=
    have r := MemStackOr.validInput_cursor_readback (input := ACC_MEM_LO) (specs := txAccSpecs c metas signers)
      hv hMem (txAccSpecs_length .. ▸ hi) fun x hx hWx =>
        absurd (hW' x hWx) (Nat.not_lt.mpr (Nat.le_trans (ge6 i h6 (Nat.le_of_lt hi)) hx.1))
    ⟨r.1, r.2.1, r.2.2.2.1⟩
  have hd88 (i : Nat) (hi : i < metas.length)
      (h : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false) :
      (accHeaderSize ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi))).toNat = 88 := by
    simp [accHeaderSize, h]
  obtain ⟨a6, -⟩ := key 6 (by omega) (Nat.le_refl _)
  obtain ⟨a7, u7, m7⟩ := key 7 (by omega) (by omega)
  obtain ⟨-, u8, m8⟩ := key 8 (by omega) (by omega)
  cases hc1.symm.trans a6
  cases hc2.symm.trans a7
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  have nd7 := m7.mp ((requireNonDup_ok_iff _ _ _ _).mp g1).1
  have nd8 := m8.mp ((requireNonDup_ok_iff _ _ _ _).mp g2).1
  have nd : ∀ i : Fin 9, ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ by omega)).isDup = false :=
    fun i => Fin.lastCases nd8 (Fin.lastCases nd7 fun i => b.hNonDup i (hnd i)) i
  let b9 : TxSlotBundle c metas signers ix progId 9 := mkStrictBundle hB h9 nd
  have hv7 := hv.header_spanValid (idx := 7) (txAccSpecs_length .. ▸ by omega)
  have hv8 := hv.header_spanValid (idx := 8) (txAccSpecs_length .. ▸ by omega)
  have hI7 := serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7
  have hge7 := ge6 7 (by omega) (by omega)
  -- the program id read at `sF` (the program-id pointer lies above slot 6)
  have hPid : readPubkey sF b.progIdPtr = progId := by
    have hp := b.disj_progId (hnd 6)
    have h6 : (b.slotPtr (6 : Fin 7).val).toNat ≤ b.progIdPtr.toNat := by omega
    exact (Percolator.Verify.TypedTradeWire1.rdPk_eq (Nat.le_of_lt hp.2) fun x hx =>
      ag x (Nat.le_trans h6 hx.1)).trans b.lift_progId
  -- owned-magic guard of slot 7
  obtain ⟨ho, hl, hm, -⟩ := Percolator.Verify.TypedTradeWire1.dmp_checkOwnedMagic_ok g6
  obtain ⟨a7c, hGet7, hOw7, hSz7, hMg7, hSv7⟩ := b9.unpack_owned_magic_slot_of_agree (i := 7) rfl (by decide)
    (fun x hx => ag x (Nat.le_trans hge7 hx.1)) (ho.trans hPid) hl hm
  -- writable (slot 7) and signer (slot 8) guards
  have w7 := (b9.unpack_requireWritable_meta_of_eq (i := 7) rfl
    (u7.readU8 hv7 (hd88 7 (by omega) nd7 ▸ by decide)).symm g4).1
  have sig8 := (b9.unpack_requireSigner_meta_of_eq (i := 8) rfl
    (u8.readU8 hv8 (hd88 8 (by omega) nd8 ▸ by decide)).symm g3).1
  -- `.dex` / `.owner` of the taker header
  have hdp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  have hSvH : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      PortfolioHeader.size := hSv7.mono (by decide)
  have hrd := PortfolioHeader.read_eq_of_memStackOr hSvH hMem fun x ⟨h1, _⟩ hWx => absurd (hW' x hWx) (by omega)
  have key0 := (FrameAuto.MemStackOr.readPubkey_disjoint hMem (b.keyPtr_spanValid (hnd 0)) hK0).trans
    (Percolator.Verify.TypedLiqMode1.keyPtr_read_cpi b hCpi (i := 0) (hnd 0))
  have key8 := (u8.readPubkey hv8 (off := ABI.accKeyOffset) (hd88 8 (by omega) nd8 ▸ by decide)).symm.trans
    ((serializeTxWithCpi_readPubkey ..).trans
      (serializeTx_slot_info c metas signers ix progId hB (j := 8) (by omega) nd8).2.2.2.1)
  have sz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
    (congrArg (·.data.size) (aoe hGet7)).trans hSz7
  have keySpan : FrameAuto.WithinSlot b9 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) rfl (by
      change 40 ≤ 88 + (b9.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have takerSpan : FrameAuto.WithinSlot b9 7 (b9.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span rfl (Nat.le_trans (Nat.le_of_eq sz7.symm) (Nat.le_add_right _ _))
  have keyDisj := FrameAuto.slots_disjoint keySpan takerSpan (by decide) rfl rfl
  refine ⟨⟨rfl, rfl, nd7, nd8, w7, sig8,
    fun i hi => txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (nd ⟨i, by omega⟩) nd7,
    fun i hi => txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (nd ⟨i, by omega⟩) nd8,
    txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) nd7 nd8, ⟨a7c, hGet7, hOw7, hSz7, hMg7⟩,
    hSv7, (congrArg PortfolioHeader.dex hrd).symm.trans
      (((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp g7).1.trans key0),
    (congrArg PortfolioHeader.owner hrd).symm.trans
      (((PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp g8).1.trans key8)⟩,
    ⟨⟨pf.vd, pf.vm, hSv7, pf.dm, b9.lift_disj_data (i := 0) (j := 7) (by decide) rfl rfl hS0 (Nat.le_of_eq sz7.symm),
      b9.lift_disj_data (i := 1) (j := 7) (by decide) rfl rfl hS1 (Nat.le_of_eq sz7.symm)⟩,
    b9.lift_disj_data (i := 2) (j := 7) (by decide) rfl rfl hS2 (Nat.le_of_eq sz7.symm), keyDisj,
    Nat.le_of_lt (b.keyPtr_spanValid (hnd 1)).2⟩⟩

/-- Entry-room form: `336 + 56` bytes of prefix/settle/freshness/pre-fee stack use, then `449` for the fee CPI and
`456` for the tail: `StackRoom s (336 + 56 + 448 + 456)` suffices. -/
theorem liq_fee_room {s sFresh sFeeIn sD sFee : SvmState} (hSp : StackRoom s (336 + 56 + 448 + 456))
    (h1 : StackStep s sFresh 336) (h2 : StepOK sFresh sFeeIn 56) (h3 : sD.stackSp = sFeeIn.stackSp)
    (h : sFee = sD ∨ sFee.stackSp = sD.stackSp - 448) :
    449 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ StackRoom sFee 456 := by
  obtain ⟨⟨a, b⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, -⟩ := And.intro hSp (And.intro h1 h2)
  have e := congrArg UInt64.toNat h3
  have hsub : (sD.stackSp - 448).toNat = sD.stackSp.toNat - 448 :=
    toNat_sub_eq (a := sD.stackSp) (b := 448) (show 448 ≤ sD.stackSp.toNat by omega)
  have hHi : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  refine ⟨by omega, hHi, ?_⟩
  rcases h with rfl | hs
  · exact ⟨by omega, hHi⟩
  · rw [StackRoom, hs, hsub]
    exact ⟨by omega, Nat.le_trans (Nat.sub_le _ _) hHi⟩

/-- `readChainAcctFromSlot` only depends on the owner / lamports / `dataLen` / data window `[p + 40, p + 88 + n)`. -/
private theorem readChainAcct_congr {s s' : SvmState} {k : Pubkey} {p : Ptr} {exec : Bool} {n : Nat}
    (hn : (s.readU64 (p + ABI.accDataLenOffset)).toNat = n)
    (hnw : p.toNat + 88 + n < 2 ^ 64)
    (h : ∀ x, inSpanNat (p + 40) (48 + n) x → s'.mem x = s.mem x) :
    readChainAcctFromSlot s' k p exec = readChainAcctFromSlot s k p exec := by
  have h40 : (p + 40).toNat = p.toNat + 40 := toNat_add_eq (by lomega)
  have hO := ownerPtr_toNat_of_lt (a := p) (by omega)
  have h72 := toNat_add_eq (a := p) (b := ABI.accLamportsOffset) (by lomega)
  have h80 := toNat_add_eq (a := p) (b := ABI.accDataLenOffset) (by lomega)
  have hD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hOw : readPubkey s' (AccountView.ownerPtr p) = readPubkey s (AccountView.ownerPtr p) :=
    readPubkey_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ => h x ⟨by lomega, by lomega⟩
  have hLam : s'.readU64 (p + ABI.accLamportsOffset) = s.readU64 (p + ABI.accLamportsOffset) :=
    readU64_eq_of_mem_agree (by lomega) fun x ⟨h1, h2⟩ => h x ⟨by lomega, by lomega⟩
  have hLen : s'.readU64 (p + ABI.accDataLenOffset) = s.readU64 (p + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_agree (by lomega) fun x ⟨h1, h2⟩ => h x ⟨by lomega, by lomega⟩
  have hData : ∀ i : Fin n, s'.mem (AccountView.dataPtr p + UInt64.ofNat i.val) =
      s.mem (AccountView.dataPtr p + UInt64.ofNat i.val) := fun i =>
    have e := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p) (k := i.val) (by omega)
    h _ ⟨by omega, by omega⟩
  unfold readChainAcctFromSlot readByteArray
  rw [hOw, hLam, hLen, hn]
  simp only [hData]

/-- Transport of the committed account of an untouched-by-`ds` slot `j` across any step whose footprint lies in
`DF ds` (plus the stack): `sFee ⟶ sPost`. -/
theorem commitTx_transport_df (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState}
    {ds : List Nat} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hjd : j ∉ ds) (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hMem : MemStackOr sFee sPost (DF c metas signers ds))
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      (commitTx c metas signers sFee).accts (metas[j]'hj).key := by
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  have h40 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by lomega)
  rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd,
    commitTx_writable_at_slot c metas signers sFee hWrt hj rfl hnd, readChainAcct_congr hn (by omega)
      fun x ⟨hx1, hx2⟩ => hMem x fun h => h.elim (fun _ => by lomega) fun ⟨i, hi, hid, hndi, hfull⟩ =>
        inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hi hj (fun e => hjd (e ▸ hid)) hndi hnd
          ⟨by lomega, by lomega⟩ hfull]

/-- Key of a slot read in a state agreeing with the serialized input on the slot header. -/
theorem slot_key_eq_agree {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
    {n : Nat} (hn : 88 ≤ n)
    (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (metas[i]'hi).key := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  rw [accKey, readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix progId) (by omega)
    fun x ⟨h1, h2⟩ => hAg x ⟨by lomega, by lomega⟩]
  exact hI.2.2.2.1

/-- Owner of a slot read in a state agreeing with the serialized input on the slot header. -/
theorem slot_owner_eq_agree {sMid : SvmState} (hB : AgaveTxBounds c metas signers ix)
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
    {n : Nat} (hn : 88 ≤ n)
    (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) n x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (c.acctOrEmpty (metas[i]'hi).key).owner := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hK := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  rw [accOwner, readPubkey_eq_of_mem_agree (s2 := serializeTx c metas signers ix progId) (by omega)
    fun x ⟨h1, h2⟩ => hAg x ⟨by lomega, by lomega⟩]
  exact hI.2.2.2.2.1

/-- Hypotheses of the vault-signed fee transfer `sD ⟶ sF` over an *unconditional* slot context
(`SplTransferSlotsGen`: native / delegated / uninitialised SPL accounts are allowed. All effects follow
from the successful CPI). -/
structure VaultXferGen (w : TypedWorld) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (sMid sPost : SvmState) where
  hB : AgaveTxBounds c metas signers ix
  hPol : CpiPolicyAgave w.progId hCpi
  hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  S : SplTransferSlotsGen c metas signers ix w.progId sMid
  hHand : sMid.cpiHandler = hCpi
  hCaller : sMid.callerProgramId = pubkeyToBytes w.progId
  hSpLo : 449 ≤ sMid.stackSp.toNat
  hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  amount : UInt64
  dec : UInt8
  keySeedPtr : Ptr
  bump : UInt8
  hSeedDomain : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sMid keySeedPtr) bump)
  hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat
  hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64
  hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost
  hSrcAuth : (metas[S.iSrc]'S.hiSrc).key = (metas[S.iAuth]'S.hiAuth).key

namespace VaultXferGen

variable {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sMid sPost : SvmState} (X : VaultXferGen w c metas signers ix hCpi sMid sPost)

/-- A successful transfer certifies that both pre-state token accounts are 165 bytes. -/
private theorem sizes : X.S.srcAcct.data.size = 165 ∧ X.S.dstAcct.data.size = 165 := by
  have hB := X.hB
  have hIT := serializeTx_slot_info c metas signers ix w.progId hB X.S.hiTok X.S.hNdTok
  have hIS := serializeTx_slot_info c metas signers ix w.progId hB X.S.hiSrc X.S.hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix w.progId hB X.S.hiMint X.S.hNdMint
  have hID := serializeTx_slot_info c metas signers ix w.progId hB X.S.hiDst X.S.hNdDst
  have hIA := serializeTx_slot_info c metas signers ix w.progId hB X.S.hiAuth X.S.hNdAuth
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix w.progId hB X.S.hiSrc X.S.hiDst X.S.hNeSD X.S.hNdSrc
    X.S.hNdDst
  have hLenOf (i : Nat) (hi : i < metas.length)
      (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
      (hAg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 253 x →
        sMid.mem x = (serializeTx c metas signers ix w.progId).mem x) :
      (sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    have hI := serializeTx_slot_info c metas signers ix w.progId hB hi hnd
    have h80 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := ABI.accDataLenOffset)
      (by lomega)
    rw [readU64_eq_of_memEqRange (s2 := serializeTx c metas signers ix w.progId) (by lomega)
      (fun x ⟨h1, h2⟩ => hAg x ⟨by lomega, by lomega⟩), hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by lomega)]
  have hLS := hLenOf _ X.S.hiSrc X.S.hNdSrc X.S.hAgreeSrc
  have hLD := hLenOf _ X.S.hiDst X.S.hNdDst X.S.hAgreeDst
  have hDist : accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) X.S.iSrc) ≠
      accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) X.S.iDst) := by
    rw [slot_key_eq_agree hB X.S.hiSrc X.S.hNdSrc (by decide) X.S.hAgreeSrc,
      slot_key_eq_agree hB X.S.hiDst X.S.hNdDst (by decide) X.S.hAgreeDst]
    exact txAccSpecs_nonDup_key_ne c metas signers X.S.hiSrc X.S.hiDst X.S.hNeSD X.S.hNdSrc X.S.hNdDst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h32, h33,
    -, -⟩ := tokenTransferCheckedSigned_general_ok_spec X.hPol X.hHand X.hSpLo X.hSpHi hIT.1 (by lomega)
    ((slot_key_eq_agree hB X.S.hiTok X.S.hNdTok (by decide) X.S.hAgreeTok).trans X.S.hTokKey) hIS.1 (by lomega)
    hID.1 (by lomega) hIM.1 (by lomega) hIA.1 (by lomega) X.hSeedLo X.hSeedNW hDist (show _ ∨ _ by lomega) X.hOk
  exact ⟨(congrArg (·.data.size) (aoe X.S.hSrcGet)).symm.trans (hLS.symm.trans (congrArg UInt64.toNat h32)),
    (congrArg (·.data.size) (aoe X.S.hDstGet)).symm.trans (hLD.symm.trans (congrArg UInt64.toNat h33))⟩

end VaultXferGen

/-- What the fee leg did to the chain at the vault and dex keys, for a dex-key case split `sameDex`:
* `sameDex` (the fee is signed by the real vault PDA): the vault is debited by exactly `fee`;
* otherwise the vault is never debited (credited or untouched) and `w.dexKey` is untouched. -/
def FeeSplOut (w : TypedWorld) (c c₁ : Chain) (fee : Nat) (sameDex : Prop) : Prop :=
  (sameDex → ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA'.splAmount.toNat + fee = vA.splAmount.toNat) ∧
  (¬ sameDex → (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧ c₁.accts w.vaultKey = some vA' ∧
    vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
    vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧ c₁.accts w.dexKey = c.accts w.dexKey)

/-- **`liq_fee_spl_gen_bridge`, `liqFee > 0`.**  The vault-PDA-signed `tokenTransferChecked` of `fee` from slot 5
(`vaultPda`) to slot 3 (`liqTok`), through the unconditional `SplTransferSlotsGen` bridge.  `sameDex` is the seed test
`readPubkey sD keySeedPtr = w.dexKey`. In that case the signer is the vault PDA (`hAuthA`, supplied by the
vault guard `accKey vault = Dex.vaultPda` at the real dex). -/
theorem liq_fee_spl_gen_bridge_pos {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sD sFee : SvmState}
    (X : VaultXferGen w c metas signers ix hCpi sD sFee) (hInv : w.Inv c)
    (hMid : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ (k : Pubkey) (a : ChainAcct),
      (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a → MidAgrees c metas signers ix w.progId sD k a)
    (fee : Nat) (hAmt : X.amount.toNat = fee)
    (hAuthA : readPubkey sD X.keySeedPtr = w.dexKey → (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    FeeSplOut w c (commitTx c metas signers sFee) fee (readPubkey sD X.keySeedPtr = w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, -, -, hvDel, -, -, -⟩ := hInv
  obtain ⟨hPda, ⟨src', hSrcC, hI, -, -, hM, hO, -, -, hD, hLe, hAmtS⟩,
      ⟨dst', hDstC, hI', -, -, hM', hO', -, hD', -, hOv, hAmtD⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
      X.hSeedLo X.hSeedNW X.hOk
  have hGet {i : Nat} {hi : i < metas.length} {a b : ChainAcct} (h1 : c.accts (metas[i]'hi).key = some a)
      {k : Pubkey} (hk : (metas[i]'hi).key = k) (h2 : c.accts k = some b) : a = b :=
    Option.some.inj ((hk ▸ h1).symm.trans h2)
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · -- same dex: the signer is the vault PDA, which is the source, debited by exactly `fee`
    have hSrcKey := X.hSrcAuth.trans (hAuthA hEq)
    have e := hGet X.S.hSrcGet hSrcKey hvA
    rw [hSrcKey] at hSrcC
    rw [e] at hM hO hD hLe hAmtS
    refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD hvDel, ?_⟩
    rw [hAmtS, toNat_sub_eq hLe]
    omega
  · -- foreign seed: the signer is never `w.vaultKey`, so the vault is credited or untouched
    have hAuthNe : (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey := fun hAuth =>
      have hDer := hPda (fun hIn => w.vaultKey_not_mem_signers X.hSig (hAuth ▸ hIn))
      hNe (w.vaultPdaTargetSeedUnique _ _ X.hSeedDomain (hAuth ▸ hDer)).1
    have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
    have hSz := X.sizes
    have hDexKept : (commitTx c metas signers sFee).accts w.dexKey = some dA := hOther w.dexKey dA
      (fun hk => absurd (hDexA.2.1.symm.trans (hGet X.S.hSrcGet hk.symm hdA ▸ hSz.1)) (by decide))
      (fun hk => absurd (hDexA.2.1.symm.trans (hGet X.S.hDstGet hk.symm hdA ▸ hSz.2)) (by decide))
      hdA (hMid hNe _ _ (Or.inr rfl) hdA)
    refine ⟨?_, hDexKept.trans hdA.symm⟩
    by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
    · have e := hGet X.S.hDstGet hd hvA
      rw [hd] at hDstC
      rw [e] at hM' hO' hAmtD hD' hOv
      exact ⟨vA, dst', hvA, hDstC, hI', hM', hO', hD'.trans hvDel,
        by simp only [hAmtD, toNat_add_eq hOv, Nat.le_add_right]⟩
    · exact ⟨vA, vA, hvA, hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid hNe _ _ (Or.inl rfl) hvA),
        hvInit, rfl, rfl, hvDel, Nat.le_refl _⟩

/-- **`liq_fee_spl_gen_bridge`, `liqFee = 0`.**  No CPI is issued (`sFee = sD`), so the committed vault and dex
accounts are those of the pre-state whenever they are untouched by the kernel footprint (`hV`, `hD`). -/
theorem liq_fee_spl_gen_bridge_zero {w : TypedWorld} {c c₁ : Chain} (hInv : w.Inv c)
    (hV : c₁.accts w.vaultKey = c.accts w.vaultKey) (sameDex : Prop)
    (hD : ¬ sameDex → c₁.accts w.dexKey = c.accts w.dexKey) : FeeSplOut w c c₁ 0 sameDex := by
  obtain ⟨-, vA, -, -, -, -, hvA, hvI, -, -, hvDel, -, -, -⟩ := hInv
  refine ⟨fun _ => ⟨vA, vA, hvA, by rw [hV, hvA], hvI, rfl, rfl, hvDel, rfl⟩, fun h => ⟨⟨vA, vA, hvA, by rw [hV, hvA],
    hvI, rfl, rfl, hvDel, Nat.le_refl _⟩, hD h⟩⟩

section Readback

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private theorem committed_slot {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {sPost : SvmState} {W : Ptr → Prop} {i : Fin n}
    (hw : TxCommitFrame.WritableSlot b i)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = b.sPre.mem x)
    (clean : ∀ x, inSpanNat (b.slotPtr i.val) 88 x → ¬ W x) :
    TxCommitFrame.SlotReadback b sPost i ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) =
        readChainAcctFromSlot sPost (b.key i) (b.slotPtr i.val) (b.acct i).executable := by
  have readback := (TxCommitFrame.readback_of_header hw (fun x hx =>
    (frame x (Nat.le_trans (b.slot_info hw.1).1 hx.1) (clean x hx)).symm)).1
  have lookup := commitTx_writable_at_slot c metas signers sPost hw.2
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i hw.1)
  exact ⟨readback, Option.some.inj (readback.lookup.symm.trans lookup)⟩

private theorem pre_agrees {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {i : Fin n} {s : SvmState} {a : ChainAcct} (nd : b.nonDup i = true)
    (mem : s.mem = b.sPre.mem) (present : c.accts (b.key i) = some a) :
    ∀ off, off < a.data.size → byteArrayRead a.data off = s.mem (b.dataPtr i.val + UInt64.ofNat off) := by
  have old : b.acct i = a := aoe present
  intro off fit
  rw [mem, ← old]
  exact ((b.slot_info nd).2.2.2.2.2.2.2.2.2 off (old ▸ fit)).symm

private theorem header_subspan {p off w x : Ptr} (hEnd : p.toNat + 88 < 2 ^ 64)
    (hFit : off.toNat + w.toNat ≤ 88) (hx : inSpanNat (p + off) w.toNat x) :
    inSpanNat p 88 x := by
  unfold inSpanNat at hx ⊢
  rw [toNat_add_eq (by omega)] at hx
  omega

/-- The owner and `dataLen` of slot `j` read at `sPost` are those of the chain account, provided the footprint `W`
(taken relative to `ACC_MEM_LO`) misses the owner span `[p+40, p+72)` and the length span `[p+80, p+88)`. -/
theorem slot_hdr_intact_split (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → ¬ W x) :
    readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h40 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by lomega)
  have h80 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by lomega)
  have h80' := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accDataLenOffset)
    (by lomega)
  have hOn := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  constructor
  · rw [readPubkey_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ => hFoot x (by lomega) (hWo x ⟨by lomega, by lomega⟩)]
    exact hI.2.2.2.2.1
  rw [readU64_eq_of_mem_agree (by lomega) fun x ⟨h1, h2⟩ => hFoot x (by lomega) (hWl x ⟨by lomega, by lomega⟩),
    hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lomega)]

end Readback

section Core

open Percolator.Verify.TypedTradeWire1 (GSum DMId UPred sz_dm sz_dp sz_mp magic_ne_closed)

/-- Chain-level environment of a liquidation commit `c ⟶ c'` (`c' = commitTx … sPost`): the three leading
program-owned slots `k0 k1 k2` (dex / market / victim), an optional family `X` of extra program-owned portfolios
(the mode-1 taker, with `X = ⊥` for mode 0) and the family `Y` of SPL-owned slots modified by the fee CPI (`liqTok`,
`vaultPda`, with `Y = ⊥` when `liqFee = 0`).  Abstract over the chain: no bundle appears. -/
structure Env3 (w : TypedWorld) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) : Prop where
  hoD : c.accts k0 = some oD
  hoM : c.accts k1 = some oM
  hoP : c.accts k2 = some oP
  preD : IsDexAcct w.progId oD
  preM : IsMktAcct w.progId oM
  preP : IsPflAcct w.progId oP
  cD : c'.accts k0 = some aD
  cM : c'.accts k1 = some aM
  cP : c'.accts k2 = some aP
  ownD : aD.owner = w.progId
  ownM : aM.owner = w.progId
  ownP : aP.owner = w.progId
  szD : aD.data.size = Dex.size.toNat
  szM : aM.data.size = Market.size.toNat
  szP : aP.data.size = PflOff.size.toNat
  rdD : dexOf aD = Dex.read sPost d
  rdM : mktOf aM = Market.read sPost m
  rdP : pflOf aP = PortfolioHeader.read sPost p
  oldD : dexOf oD = Dex.read s0 d
  oldM : mktOf oM = Market.read s0 m
  oldP : pflOf oP = PortfolioHeader.read s0 p
  mdex : (Market.read s0 m).dex = k0
  pdex : (PortfolioHeader.read s0 p).dex = k0
  oldLeg : ∀ j : Nat, j < 8 → legOf oP j = Leg.read s0 (legPtrAt p (UInt64.ofNat j))
  rdLeg : ∀ j : Nat, j < 8 → legOf aP j = Leg.read sPost (legPtrAt p (UInt64.ofNat j))
  hId : DMId s0 sPost d m p
  k01 : k0 ≠ k1
  k02 : k0 ≠ k2
  k12 : k1 ≠ k2

/-- `Env3` plus the optional extra program-owned portfolios `X` (mode-1 taker), the SPL-owned slots `Y` modified by the
fee CPI, and forward untouchedness of every other key. -/
structure Env4 (w : TypedWorld) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) (X Y : Pubkey → Prop) : Prop
    extends Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p where
  xNe : ∀ k, X k → k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2
  xPfl : ∀ k, X k → ∃ o a : ChainAcct, c.accts k = some o ∧ c'.accts k = some a ∧
    IsPflAcct w.progId o ∧ IsPflAcct w.progId a ∧ (pflOf a).dex = (pflOf o).dex
  yNe : ∀ k, Y k → k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2 ∧ ¬ X k
  yOld : ∀ k, Y k → ∀ o : ChainAcct, c.accts k = some o → o.owner = splTokenProgId ∧ o.data.size = 165
  yRet : ∀ k, Y k → ∀ o : ChainAcct, c.accts k = some o → IsRetiredAcct w.progId o →
    ∃ a : ChainAcct, c'.accts k = some a ∧ IsRetiredAcct w.progId a
  untouched : ∀ k a, k ≠ k0 → k ≠ k1 → k ≠ k2 → ¬ X k → ¬ Y k → c.accts k = some a → c'.accts k = some a

variable {w : TypedWorld} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr} {X Y : Pubkey → Prop}

private theorem Env3.postM (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsMktAcct w.progId aM ∧ (mktOf aM).dex = (mktOf oM).dex :=
  ⟨⟨E.ownM, E.szM, by rw [E.rdM, E.hId.2.1, ← E.oldM, E.preM.2.2]⟩, by rw [E.rdM, E.hId.2.2.1, ← E.oldM]⟩

/-- Same-dex preconditions of the three-slot kernels (as `TypedTradeWire1.caseA_pre`, for `Env4`). -/
private theorem Env3.casePre (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) (hInv : w.Inv c)
    (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  have hdOD : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  refine ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), by rwa [← E.oldD, ← hdOD], ?_⟩
  exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact E.oldP E.oldLeg
    (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))

/-- `StepFacts` of a liquidation commit from `Env4`, the state-level certificate and the SPL outcome (`liquidate` is an
outflow opcode, so the "no SPL debit" clause is vacuous). -/
private theorem liq_stepFacts_of_env4 (hInv : w.Inv c)
    (E : Env4 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p X Y) (fee : Nat)
    (hKeep : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → GSum s0 p →
      MktGlobalInv (Market.read sPost m) ∧ DexBucketsConserved (Dex.read sPost d) ∧ GSum sPost p ∧
      mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read s0 m))
    (hDexAuth : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      (Dex.read sPost d).quoteMint = (Dex.read s0 d).quoteMint ∧
      (Dex.read sPost d).vaultPda = (Dex.read s0 d).vaultPda)
    (hV : (Dex.read sPost d).vaultBalance.toNat + fee = (Dex.read s0 d).vaultBalance.toNat)
    (hUniv : ∀ k a', c'.accts k = some a' → UPred w k a') (hSpl : FeeSplOut w c c' fee (k0 = w.dexKey)) :
    StepFacts w (.live .liquidate) c c' := by
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨hmD, hmM, hmP⟩ := magic_ne_closed
  -- the dex and vault clauses shared by `Inv`, `Frozen` and the ledger
  obtain ⟨dA', vA', hc1, hIs, hq, hv, hcons', hvA', hvI', hvM', hvO', hvDel', hLedger⟩ : ∃ dA' vA' : ChainAcct,
      c'.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧ DexBucketsConserved (dexOf dA') ∧
      c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
      w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat := by
    by_cases hA : k0 = w.dexKey
    · obtain ⟨hM0, hC0, hG0⟩ := E.casePre hInv hA
      obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
      obtain ⟨hq, hv⟩ := hDexAuth hA hM0 hC0
      obtain ⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩ := hSpl.1 hA
      obtain rfl : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      have hc1 := hA ▸ E.cD
      have hVrel : (dexOf aD).vaultBalance.toNat + fee = (dexOf dA).vaultBalance.toNat := by rwa [E.rdD, E.oldD]
      refine ⟨aD, vA', hc1, ⟨E.ownD, E.szD, by rw [E.rdD, E.hId.1, ← E.oldD, E.preD.2.2]⟩,
        by rw [E.rdD, E.oldD, hq], by rw [E.rdD, E.oldD, hv], E.rdD ▸ (hKeep hA hM0 hC0 hG0).2.1, hv1, hI', hM',
        hO', hD', ?_⟩
      simp only [TypedWorld.splBal, TypedWorld.vaultBal, aoe hvA, aoe hv1, aoe hdA, aoe hc1]
      constructor <;> omega
    · obtain ⟨⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩, hdk⟩ := hSpl.2 hA
      obtain rfl : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      have hc1 := hdk.trans hdA
      refine ⟨dA, vA', hc1, hDexA, rfl, rfl, hBk, hv1, hI', hM', hO', hD', ?_⟩
      simp only [TypedWorld.splBal, TypedWorld.vaultBal, aoe hvA, aoe hv1, aoe hdA, aoe hc1]
      constructor <;> omega
  -- every pre-state account is the dex, the market slot, a portfolio, an SPL slot, or untouched
  have cls : ∀ k a, c.accts k = some a → IsDexAcct w.progId a ∨ (k = k1 ∧ a = oM) ∨ IsPflAcct w.progId a ∨
      Y k ∨ c'.accts k = some a := by
    intro k a hk
    by_cases e0 : k = k0
    · exact .inl (Option.some.inj (hk.symm.trans (e0 ▸ E.hoD)) ▸ E.preD)
    by_cases e1 : k = k1
    · exact .inr (.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
    by_cases e2 : k = k2
    · exact .inr (.inr (.inl (Option.some.inj (hk.symm.trans (e2 ▸ E.hoP)) ▸ E.preP)))
    by_cases hX : X k
    · obtain ⟨o, -, ho, -, hPo, -⟩ := E.xPfl k hX
      exact .inr (.inr (.inl (Option.some.inj (ho.symm.trans hk) ▸ hPo)))
    by_cases hY : Y k
    · exact .inr (.inr (.inr (.inl hY)))
    exact .inr (.inr (.inr (.inr (E.untouched k a e0 e1 e2 hX hY hk))))
  -- authority freezing
  have frozen : AuthFrozen w.progId w.dexKey c c' := by
    refine ⟨fun dA0 hdA0 _ => Option.some.inj (hdA.symm.trans hdA0) ▸ ⟨dA', hc1, hIs, hq, hv⟩,
      fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
    · rcases cls k a hk with hD | ⟨rfl, rfl⟩ | hP | hY | hU
      · exact absurd (hD.2.1.symm.trans hM.2.1) sz_dm
      · have hA : k0 = w.dexKey := E.mdex.symm.trans (E.oldM ▸ hd)
        obtain ⟨hM0, hC0, hG0⟩ := E.casePre hInv hA
        exact ⟨aM, E.cM, Or.inl ⟨E.postM.1, E.postM.2.trans hd,
          by rw [E.rdM, E.oldM, (hKeep hA hM0 hC0 hG0).2.2.2]⟩⟩
      · exact absurd (hM.2.1.symm.trans hP.2.1) sz_mp
      · exact absurd ((E.yOld k hY a hk).2.symm.trans hM.2.1) (by decide)
      · exact ⟨a, hU, Or.inl ⟨hM, hd, rfl⟩⟩
    · rcases cls k a hk with hD | ⟨-, rfl⟩ | hP | hY | hU
      · exact absurd (hD.2.2.symm.trans hR.2.2) hmD
      · exact absurd (E.preM.2.2.symm.trans hR.2.2) hmM
      · exact absurd (hP.2.2.symm.trans hR.2.2) hmP
      · exact E.yRet k hY a hk hR
      · exact ⟨a, hU, hR⟩
  exact ⟨⟨dA', vA', hc1, hIs, hv.trans hVk, hcons', hvA', hvI', hvM'.trans (hvM.trans hq.symm), hvO'.trans hvO,
    hvDel', hLedger.2, fun k a hk h1 h2 => (hUniv k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hUniv k a hk).2 ⟨h1, h2⟩⟩,
    frozen, hLedger.1, fun h => absurd h (by decide)⟩

end Core

section Glue

open Percolator.Verify.TypedKernelInvPfl (chain_hdr_eq_read chain_leg_eq_read)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

open Percolator.Verify.TypedKernelInvPfl (DataAgrees) in
/-- **Program-slot environment** (`Env3`) of a liquidation commit: the committed accounts at the dex / market / victim
keys are the slots read from `sPost`, given the `ACC_MEM_LO`-relative footprint `W` missing their headers. -/
private theorem liq_env3 (w : TypedWorld)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : Percolator.Verify.TypedTradeWire1.DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → sPost.mem x = b.sPre.mem x)
    (hW : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x) :
    Env3 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP
      (readChainAcctFromSlot sPost (b.key 0) (b.slotPtr 0) (c.acctOrEmpty (b.key 0)).executable)
      (readChainAcctFromSlot sPost (b.key 1) (b.slotPtr 1) (c.acctOrEmpty (b.key 1)).executable)
      (readChainAcctFromSlot sPost (b.key 2) (b.slotPtr 2) (c.acctOrEmpty (b.key 2)).executable)
      s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := by
  obtain ⟨hoD, ownD, szD, magD⟩ := o0
  obtain ⟨hoM, ownM, szM, magM⟩ := o1
  obtain ⟨hoP, ownP, szP, magP⟩ := o2
  have read (i : Fin 7) (hi : i.val < 3) (hw : metaIsWritable metas (b.key i) = true) :=
    committed_slot b ⟨hnd i, hw⟩ hFoot (hW i.val hi)
  obtain ⟨rD, eD⟩ := read 0 (by decide) wD
  obtain ⟨rM, eM⟩ := read 1 (by decide) wM
  obtain ⟨rP, eP⟩ := read 2 (by decide) wP
  have dFit : Dex.size.toNat ≤ (b.acct 0).data.size := (show b.acct 0 = oD from aoe hoD).symm ▸ Nat.le_of_eq szD.symm
  have mFit : Market.size.toNat ≤ (b.acct 1).data.size := (show b.acct 1 = oM from aoe hoM).symm ▸ Nat.le_of_eq szM.symm
  have pFit : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [TxSlotBundle.acct, aoe hoP, szP, portfolioLayout_totalSize, Nat.le_refl]
  obtain ⟨pRead, pLegs⟩ := rP.readArray portfolioLayout pFit
  have oldD := (svm_codec Dex : TypedStructCodec Dex).readBytes_eq pf.vd
    (fun off h => pre_agrees b (hnd 0) hs0 hoD off (szD ▸ h))
  have oldM := (svm_codec Market : TypedStructCodec Market).readBytes_eq pf.vm
    (fun off h => pre_agrees b (hnd 1) hs0 hoM off (szM ▸ h))
  have oldP : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0 (b.dataPtr 2) oP :=
    fun off h => pre_agrees b (hnd 2) hs0 hoP off (szP ▸ h)
  have ne {i j : Fin 7} (h : i ≠ j) := b.key_ne h (hnd i) (hnd j)
  exact ⟨hoD, hoM, hoP, ⟨ownD, szD, magD⟩, ⟨ownM, szM, magM⟩, ⟨ownP, by rwa [portfolioLayout_totalSize], magP⟩,
    eD ▸ rD.lookup, eM ▸ rM.lookup, eP ▸ rP.lookup,
    eD ▸ (rD.owner_eq.trans ((congrArg ChainAcct.owner (aoe hoD)).trans ownD)),
    eM ▸ (rM.owner_eq.trans ((congrArg ChainAcct.owner (aoe hoM)).trans ownM)),
    eP ▸ (rP.owner_eq.trans ((congrArg ChainAcct.owner (aoe hoP)).trans ownP)),
    eD ▸ (rD.data_size_eq.trans ((congrArg (·.data.size) (aoe hoD)).trans szD)),
    eM ▸ (rM.data_size_eq.trans ((congrArg (·.data.size) (aoe hoM)).trans szM)),
    eP ▸ (rP.data_size_eq.trans ((congrArg (·.data.size) (aoe hoP)).trans szP)),
    eD ▸ rD.readStruct (svm_codec Dex) dFit, eM ▸ rM.readStruct (svm_codec Market) mFit, eP ▸ pRead,
    oldD, oldM, chain_hdr_eq_read pf.vp oldP, mdex, pdex,
    fun j hj => chain_leg_eq_read pf.vp oldP hj, eP ▸ pLegs, hId, ne (by decide), ne (by decide), ne (by decide)⟩

/-- A bundle's full dirty slots are the index-based `DF`. -/
theorem inDirtySlots_sub_DF {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {ds : List Nat} {x : Ptr}
    (h : b.inDirtySlots ds x) : DF c metas signers ds x :=
  h.elim fun i ⟨hi, hnd, hx⟩ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, hi, b.hNonDup i hnd, hx⟩

/-- The footprint of the SPL transfer between two 165-byte non-duplicate slots lies in their full slots. -/
theorem splFoot_sub_df (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length)
    (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (szi : (c.acctOrEmpty (metas[i]'hi).key).data.size = 165)
    (szj : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165) {x : Ptr}
    (hx : SplTransferFootprintGen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    DF c metas signers [i, j] x := by
  have hIi := serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hndi
  have hIj := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hndj
  have hDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have hDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  simp only [SplTransferFootprintGen, inSpan, UInt64.toNat_add] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact ⟨i, hi, by simp, hndi, by lomega, by lomega⟩ | exact ⟨j, hj, by simp, hndj, by lomega, by lomega⟩

/-- **Global untouchedness**: a key that sits at no dirty (non-duplicate) slot keeps its account across `commitTx`,
given the `ACC_MEM_LO`-relative footprint `W ⊆ DF ds`. -/
theorem liq_untouched (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {ds : List Nat} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hWsub : ∀ x, W x → DF c metas signers ds x) {k : Pubkey}
    (hNotDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ ds)
    (hNotNew : c.accts k = none → metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  exact commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix progId sPost ds hB (fun x hx hall =>
    hFoot x hx fun hW => (hWsub x hW).elim fun i ⟨hi, hid, hnd, hfull⟩ => hall i hi hnd hid hfull) hNotDirty hNotNew

/-- The 88-byte header of a non-duplicate slot never meets the data regions of the dirty-data slots. -/
theorem hdr_not_dirtyData {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {dirty : List Nat} {i : Fin k}
    (hnd : b.nonDup i = true) : ∀ x, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  rintro x ⟨hx1, hx2⟩ ⟨j, _, hjNd, hjIn1, hjIn2⟩
  have hJ := b.slot_info hjNd
  have hPD : (b.dataPtr j).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  by_cases hEq : j = i
  · subst hEq
    lomega
  have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
  simp only [spansDisjoint, UInt64.toNat_add, UInt64.toNat_ofNat'] at hd
  lomega

theorem DF_mono {ds ds' : List Nat} (h : ∀ j, j ∈ ds → j ∈ ds') {x : Ptr} (hx : DF c metas signers ds x) :
    DF c metas signers ds' x :=
  hx.elim fun i ⟨hi, hid, hnd, hf⟩ => ⟨i, hi, h i hid, hnd, hf⟩

/-- Retired-account preservation at an SPL slot `j` (this is what replaces `hProgNeSpl`), for a footprint
`W ⊆ A ∪ SP`, `A ⊆ DF ds0` (other slots) and `SP` missing owner / `dataLen` / head of the slot. -/
private theorem liq_yRet_of_split (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W A SP : Ptr → Prop}
    {ds0 : List Nat}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hWAS : ∀ x, W x → A x ∨ SP x) (hA : ∀ x, A x → DF c metas signers ds0 x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hnot : j ∉ ds0)
    (hSP : ∀ x, SP x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x)
    {o : ChainAcct} (ho : c.accts (metas[j]'hj).key = some o) (hR : IsRetiredAcct progId o) :
    ∃ a, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a ∧ IsRetiredAcct progId a := by
  let q := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  let k := (metas[j]'hj).key
  have info := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have clean {x : Ptr} (full : inSlotFull q (c.acctOrEmpty k).data.size x) (noSP : ¬ SP x) : ¬ W x := by
    intro hw
    rcases hWAS x hw with ha | hs
    · obtain ⟨i, hi, hid, hndi, hf⟩ := hA x ha
      exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj (fun h => hnot (h ▸ hid)) hndi hnd full hf
    · exact noSP hs
  have hdr := slot_hdr_intact_split hB hFoot hj hnd
    (fun x hx => clean (inSlotHeaderOrData_sub_inSlotFull info.2.1 (.inl hx)) (fun hw => (hSP x hw).1 hx))
    (fun x hx => clean (inSlotHeaderOrData_sub_inSlotFull info.2.1 (.inr (.inl hx))) (fun hw => (hSP x hw).2.1 hx))
  by_cases writable : metaIsWritable metas k = true
  · have hEnd : q.toNat + 88 + (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
    have dataPtr := dataPtr_toNat_of_lt (a := q) (by omega)
    have fit : 4 ≤ (c.acctOrEmpty k).data.size := (aoe ho).symm ▸ hR.2.1
    have old : (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr q + 0) =
        byteArrayReadU32 o.data 0 := by
      rw [← aoe ho]
      exact serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 0 fit
    have head : sPost.readU32 (AccountView.dataPtr q) = (serializeTx c metas signers ix progId).readU32
        (AccountView.dataPtr q) := by
      apply readU32_eq_of_mem_agree (by omega)
      intro x hx
      change inSpanNat (q + 88) 4 x at hx
      have full : inSlotFull q (c.acctOrEmpty k).data.size x := by
        have hb := hx.1
        have he := hx.2
        change (AccountView.dataPtr q).toNat ≤ x.toNat at hb
        change x.toNat < (AccountView.dataPtr q).toNat + 4 at he
        exact ⟨by omega, by omega⟩
      exact hFoot x (Nat.le_trans info.1 full.1) (clean full (fun hw => (hSP x hw).2.2 hx))
    refine ⟨_, commitTx_writable_at_slot c metas signers sPost writable hj rfl hnd,
      hdr.1.trans ((congrArg ChainAcct.owner (aoe ho)).trans hR.1), ?_, ?_⟩
    · rwa [readChainAcctFromSlot_size, hdr.2]
    · change byteArrayReadU32 (readByteArray sPost (AccountView.dataPtr q) _) 0 = MAGIC_CLOSED
      have read := byteArrayReadU32_readByteArray sPost (AccountView.dataPtr q) _ 0 fit (by omega)
      have e : AccountView.dataPtr q + UInt64.ofNat 0 = AccountView.dataPtr q := u64_add_0 _
      rw [hdr.2, read, e, head]
      rwa [u64_add_0, hR.2.2] at old
  · exact ⟨o, (commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr writable)).trans ho, hR⟩

open Percolator.Verify.TypedTradeWire1 (UPred) in
/-- Post-state `UPred` of the three program accounts (as `TypedTradeWire1.uPred_post`, for `Env3`). -/
private theorem Env3.uPred_post {w : TypedWorld} {c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
    {s0 sPost : SvmState} {d m p : Ptr}
    (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
    (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧
      Percolator.Verify.TypedTradeWire1.GSum sPost p) :
    UPred w k0 aD ∧ UPred w k1 aM ∧ UPred w k2 aP := by
  have hP : (pflOf aP).dex = (pflOf oP).dex := by rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]
  exact ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dm,
      fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (E.mdex.symm.trans ((congrArg Market.dex E.oldM).symm.trans
      (E.postM.2.symm.trans hd)))).1, fun ⟨h, _⟩ => absurd (h.2.1.symm.trans E.szM) (by decide)⟩,
    ⟨fun ⟨h, _⟩ => absurd (h.2.1.symm.trans E.szP) (by decide), fun ⟨_, hd⟩ =>
      TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg (hA (E.pdex.symm.trans
        ((congrArg PortfolioHeader.dex E.oldP).symm.trans (hP.symm.trans hd)))).2⟩⟩

private theorem header_not_df (hB : AgaveTxBounds c metas signers ix) {ds : List Nat}
    {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false)
    (hClean : i ∉ ds) {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 88 x) :
    ¬ DF c metas signers ds x := by
  rintro ⟨j, hj, hjd, hndj, hWrite⟩
  exact inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hj hi (fun e => hClean (e ▸ hjd)) hndj hnd
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ hWrite

open Percolator.Verify.TypedTradeWire1 (UPred) in
private theorem spl_slot_upred {w : TypedWorld} (hB : AgaveTxBounds c metas signers ix)
    {sPost : SvmState} {W A SP : Ptr → Prop} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hFoot : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix w.progId).mem x)
    (hSplit : ∀ x, W x → A x ∨ SP x)
    (hA : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x → ¬ A x)
    (hSP : ∀ x, SP x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∧
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x)
    (hSize : ∀ a, c.accts (metas[j]'hj).key = some a → a.data.size = 165) :
    UPred w (metas[j]'hj).key (readChainAcctFromSlot sPost (metas[j]'hj).key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable) := by
  have hEnd := (serializeTx_slot_info c metas signers ix w.progId hB hj hnd).2.1
  have hdr := slot_hdr_intact_split hB hFoot hj hnd
    (fun x hx hw => (hSplit x hw).elim (hA x (header_subspan (off := 40) (w := 32) (by omega) (by decide) hx))
      (fun h => (hSP x h).1 hx))
    (fun x hx hw => (hSplit x hw).elim (hA x (header_subspan (off := 80) (w := 8) (by omega) (by decide) hx))
      (fun h => (hSP x h).2 hx))
  have hsz := (readChainAcctFromSlot_size sPost (metas[j]'hj).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable).trans hdr.2
  have hne : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 464 ∧
      (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 976 := by
    unfold Chain.acctOrEmpty
    split
    · exact hSize _ (by assumption) ▸ by decide
    · exact (by decide : (0 : Nat) ≠ 464 ∧ 0 ≠ 976)
  have c3 : portfolioLayout.totalSize.toNat = 976 := portfolioLayout_totalSize ▸ rfl
  exact ⟨fun ⟨⟨_, h2, _⟩, _⟩ => by lomega, fun ⟨⟨_, h2, _⟩, _⟩ => by lomega⟩

private abbrev FeeKey (b : TxSlotBundle c metas signers ix progId 7) (ds : List Nat) (k : Pubkey) : Prop :=
  ∃ (j : Nat) (hj : j < 7), j ∈ ds ∧ k = b.key ⟨j, hj⟩

open Percolator.Verify.TypedTradeWire1 (UPred uPred_lam uPred_empty uPred_old) in
private theorem liq_commit (w : TypedWorld) (hCpi : VerifyCpiHandler) (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (nd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} {oD oM oP aD aM aP : ChainAcct}
    (E : Env3 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP aD aM aP
      s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (post : UPred w (b.key 0) aD ∧ UPred w (b.key 1) aM ∧ UPred w (b.key 2) aP)
    {X : Pubkey → Prop} {dsA dsS : List Nat} {A SP : Ptr → Prop}
    (extra : ∀ (j : Nat) (hj : j < metas.length), j ∈ dsA → j ∈ [0, 1, 2] ∨ X (metas[j]'hj).key)
    (xNe : ∀ k, X k → k ≠ b.key 0 ∧ k ≠ b.key 1 ∧ k ≠ b.key 2)
    (xPfl : ∀ k, X k → ∃ o a : ChainAcct, c.accts k = some o ∧
      (commitTx c metas signers sPost).accts k = some a ∧
      IsPflAcct w.progId o ∧ IsPflAcct w.progId a ∧ (pflOf a).dex = (pflOf o).dex ∧ UPred w k a)
    (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (outside : ∀ j, j ∈ dsS → j ∉ dsA)
    (xClean : ∀ j (hj : j < 7), j ∈ dsS → ¬ X (b.key ⟨j, hj⟩))
    (hA : ∀ x, A x → DF c metas signers dsA x)
    (hSP : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (A x ∨ SP x) → sPost.mem x = b.sPre.mem x)
    (hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
      o.owner = splTokenProgId ∧ o.data.size = 165) :
    Env4 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP aD aM aP
      s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) X (FeeKey b dsS) ∧
    ∀ k a, (commitTx c metas signers sPost).accts k = some a → UPred w k a := by
  have hB := b.hB
  have hL := b.hLen
  have h7 j (hj : j ∈ dsS) : j < 7 := by
    rcases hdsS j hj with h | h <;> omega
  have hSub : ∀ x, A x ∨ SP x → DF c metas signers (dsA ++ dsS) x := fun x h => h.elim
    (fun ha => DF_mono (fun _ => List.mem_append_left _) (hA x ha))
    (fun hs => DF_mono (fun _ => List.mem_append_right _) (hSP x hs))
  have ne (i : Fin 7) {j : Nat} (hj : j < 7) (hij : i.val ≠ j) :=
    b.key_ne (Fin.ne_of_val_ne hij) (nd i) (nd ⟨j, hj⟩)
  refine ⟨{ toEnv3 := E, xNe := xNe, xPfl := ?_, yNe := ?_, yOld := ?_, yRet := ?_, untouched := ?_ }, ?_⟩
  · intro k hk
    obtain ⟨o, a, ho, ha, old, new, dex, _⟩ := xPfl k hk
    exact ⟨o, a, ho, ha, old, new, dex⟩
  · rintro _ ⟨j, hj, hmem, rfl⟩
    have := hdsS j hmem
    exact ⟨(ne 0 hj (by omega)).symm, (ne 1 hj (by omega)).symm, (ne 2 hj (by omega)).symm, xClean j hj hmem⟩
  · rintro _ ⟨j, hj, hmem, rfl⟩
    exact hSplTy j hj hmem
  · rintro _ ⟨j, hj, hmem, rfl⟩ o ho hr
    exact liq_yRet_of_split hB frame (fun _ h => h) hA (by omega) (b.hNonDup ⟨j, hj⟩ (nd _))
      (outside j hmem) (hSPhdr j hj hmem) ho hr
  · intro k a h0 h1 h2 hx hy hk
    refine (liq_untouched hB frame hSub ?_ (fun h => nomatch hk.symm.trans h)).trans hk
    intro j hj _ key mem
    rcases List.mem_append.mp mem with ha | hs
    · rcases extra j hj ha with hm | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact h0 key.symm
        · exact h1 key.symm
        · exact h2 key.symm
      · exact hx (key ▸ he)
    · exact hy ⟨j, h7 j hs, hs, key.symm⟩
  · refine commitTx_preserves_universal_acct_pred (UPred w) (uPred_lam w) (uPred_empty w)
      c metas signers ix w.progId hCpi sPost (fun x => A x ∨ SP x) hB (uPred_old w hInv) frame ?_
    rintro _ j hj rfl hnd hw ⟨x, hx, hit⟩
    obtain ⟨i, hi, hid, hndi, full⟩ := hSub x hit
    have hmem : j ∈ dsA ++ dsS := by
      apply Classical.byContradiction
      intro clean
      exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj (fun e => clean (e ▸ hid)) hndi hnd
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId hB hj hnd).2.1 hx) full
    rcases List.mem_append.mp hmem with ha | hs
    · rcases extra j hj ha with hm | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact (Option.some.inj (E.cD.symm.trans (commitTx_writable_at_slot c metas signers sPost hw hj rfl hnd))) ▸
            post.1
        · exact (Option.some.inj (E.cM.symm.trans (commitTx_writable_at_slot c metas signers sPost hw hj rfl hnd))) ▸
            post.2.1
        · exact (Option.some.inj (E.cP.symm.trans (commitTx_writable_at_slot c metas signers sPost hw hj rfl hnd))) ▸
            post.2.2
      · obtain ⟨_, _, _, ha, _, _, _, pred⟩ := xPfl _ he
        exact Option.some.inj (ha.symm.trans (commitTx_writable_at_slot c metas signers sPost hw hj rfl hnd)) ▸ pred
    · have hj7 := h7 j hs
      exact spl_slot_upred hB hj hnd frame (fun _ h => h)
        (fun _ hx => header_not_df hB hj hnd (outside j hs) hx ∘ hA _)
        (fun x hx => ⟨(hSPhdr j hj7 hs x hx).1, (hSPhdr j hj7 hs x hx).2.1⟩)
        (fun o ho => (hSplTy j hj7 hs o ho).2)

open Percolator.Verify.TypedTradeWire1 (UPred GSum DMId) in
/-- **`liq_stepFacts_of_cert` (mode 0, fee-aware, with the fee-SPL environment).**  From the three program slots of a
seven-slot bundle (`Env3` via `liq_env3`), the state-level fee-aware certificate (`hId`, `hKeep`, `hDexAuth`, `hV`),
the `ACC_MEM_LO`-relative footprint `W = dirtyData[0,1,2] ∪ SP` (`SP` = the fee CPI footprint over the SPL slots `dsS`
— empty when `liqFee = 0`) and the SPL outcome at the vault/dex keys (`hSpl`, produced by
`liq_fee_spl_gen_bridge_pos/_zero` and the transport lemmas), the committed chain satisfies `StepFacts` for the
(outflow) liquidate opcode.  Foreign dexes are covered: `hSpl.2` gives vault-never-debited and `w.dexKey` untouched. -/
theorem liq_stepFacts_of_cert (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (fee : Nat)
    (hKeep : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) → GSum s0 (b.dataPtr 2) →
      MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
        mktFrozenFields (Market.read s0 (b.dataPtr 1)))
    (hDexAuth : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) →
      (Dex.read sPost (b.dataPtr 0)).quoteMint = (Dex.read s0 (b.dataPtr 0)).quoteMint ∧
      (Dex.read sPost (b.dataPtr 0)).vaultPda = (Dex.read s0 (b.dataPtr 0)).vaultPda)
    (hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee = (Dex.read s0 (b.dataPtr 0)).vaultBalance.toNat)
    {dsS : List Nat} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5) (SP : Ptr → Prop)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ SP x) →
      sPost.mem x = b.sPre.mem x)
    (hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
      o.owner = splTokenProgId ∧ o.data.size = 165)
    (hSpl : Percolator.Verify.TypedLiqEnv4.FeeSplOut w c (commitTx c metas signers sPost) fee (b.key 0 = w.dexKey)) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have hL : 7 ≤ metas.length := b.hLen
  let W : Ptr → Prop := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ SP x
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := fun i hi x hx h => h.elim
    (hdr_not_dirtyData b (i := ⟨i, by omega⟩) (hnd _) x hx) fun h => header_not_df hB (by omega)
      (b.hNonDup ⟨i, by omega⟩ (hnd _)) (fun hm => absurd (hdsS i hm) (by omega)) hx (hSPsub x h)
  have E3 := liq_env3 w b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId hFoot hW3
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post fun hA =>
    have h := hKeep hA (E3.casePre hInv hA).1 (E3.casePre hInv hA).2.1 (E3.casePre hInv hA).2.2
    ⟨h.1, h.2.2.1⟩
  obtain ⟨E4, hUniv⟩ := liq_commit w hCpi hInv b hnd E3 ⟨pD, pM, pP⟩
    (X := fun _ => False) (dsA := [0, 1, 2]) (fun _ _ h => Or.inl h)
    (fun _ h => h.elim) (fun _ h => h.elim) hdsS
    (fun j h => by rcases hdsS j h with rfl | rfl <;> decide) (fun _ _ _ => id)
    (fun _ h => inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)) hSPsub hSPhdr hFoot hSplTy
  exact liq_stepFacts_of_env4 hInv E4 fee hKeep hDexAuth hV hUniv hSpl

open Percolator.Verify.TypedTradeWire1 (UPred GSum DMId) in
/-- **`liq_stepFacts_of_cert_tk` (mode 1: four program accounts + fee-SPL).**  As `liq_stepFacts_of_cert`, with the
takeover portfolio of slot 7 (`takerPfl`, validated by `liq_taker_cursor_slots`) as the fourth dirty program
account: its data region `DDq` joins the footprint, its header identity (`.magic`/`.dex`) and guarded-sum transport
(`GSum s0 q → GSum sPost q`, under the same-dex invariants) join the certificate. -/
theorem liq_stepFacts_of_cert_tk (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c)
    (b : TxSlotBundle c metas signers ix w.progId 7) (hnd : ∀ i, b.nonDup i = true)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {oD oM oP oQ : ChainAcct}
    (o0 : c.accts (b.key 0) = some oD ∧ oD.owner = w.progId ∧ oD.data.size = Dex.size.toNat ∧
      byteArrayReadU32 oD.data 0 = MAGIC_DEX)
    (o1 : c.accts (b.key 1) = some oM ∧ oM.owner = w.progId ∧ oM.data.size = Market.size.toNat ∧
      byteArrayReadU32 oM.data 0 = MAGIC_MARKET)
    (o2 : c.accts (b.key 2) = some oP ∧ oP.owner = w.progId ∧ oP.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO)
    (wD : metaIsWritable metas (b.key 0) = true) (wM : metaIsWritable metas (b.key 1) = true)
    (wP : metaIsWritable metas (b.key 2) = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (mdex : (Market.read s0 (b.dataPtr 1)).dex = b.key 0)
    (pdex : (PortfolioHeader.read s0 (b.dataPtr 2)).dex = b.key 0)
    (hId : DMId s0 sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (fee : Nat)
    -- the taker slot (slot 7 of the transaction)
    (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega)).isDup = false)
    (wQ : metaIsWritable metas (metas[7]'(by omega)).key = true)
    (oQ7 : c.accts (metas[7]'(by omega)).key = some oQ ∧ oQ.owner = w.progId ∧
      oQ.data.size = PflOff.size.toNat ∧ byteArrayReadU32 oQ.data 0 = MAGIC_PORTFOLIO)
    (sv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size)
    (qdex : (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
      b.key 0)
    (hIdQ : (PortfolioHeader.read sPost
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic =
        (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic ∧
      (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
        (PortfolioHeader.read s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex)
    (hKeep : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) → GSum s0 (b.dataPtr 2) →
      GSum s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) →
      MktGlobalInv (Market.read sPost (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      GSum sPost (b.dataPtr 2) ∧ mktFrozenFields (Market.read sPost (b.dataPtr 1)) =
        mktFrozenFields (Market.read s0 (b.dataPtr 1)) ∧
      GSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)))
    (hDexAuth : b.key 0 = w.dexKey → MktGlobalInv (Market.read s0 (b.dataPtr 1)) →
      DexBucketsConserved (Dex.read s0 (b.dataPtr 0)) →
      (Dex.read sPost (b.dataPtr 0)).quoteMint = (Dex.read s0 (b.dataPtr 0)).quoteMint ∧
      (Dex.read sPost (b.dataPtr 0)).vaultPda = (Dex.read s0 (b.dataPtr 0)).vaultPda)
    (hV : (Dex.read sPost (b.dataPtr 0)).vaultBalance.toNat + fee = (Dex.read s0 (b.dataPtr 0)).vaultBalance.toNat)
    {dsS : List Nat} (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5) (SP : Ptr → Prop)
    (hSPsub : ∀ x, SP x → DF c metas signers dsS x)
    (hSPhdr : ∀ j : Nat, j < 7 → j ∈ dsS → ∀ x, SP x →
      ¬ inSpanNat (b.slotPtr j + 40) 32 x ∧ ¬ inSpanNat (b.slotPtr j + 80) 8 x ∧
        ¬ inSpanNat (b.slotPtr j + 88) 4 x)
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
          ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x ∨ SP x) →
      sPost.mem x = b.sPre.mem x)
    (hSplTy : ∀ (j : Nat) (hj : j < 7), j ∈ dsS → ∀ o : ChainAcct, c.accts (b.key ⟨j, hj⟩) = some o →
      o.owner = splTokenProgId ∧ o.data.size = 165)
    (hSpl : Percolator.Verify.TypedLiqEnv4.FeeSplOut w c (commitTx c metas signers sPost) fee (b.key 0 = w.dexKey)) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  obtain ⟨hoQ, ownQ, szQ, magQ⟩ := oQ7
  have hL : 7 ≤ metas.length := b.hLen
  let DDq : Ptr → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      ((c.acctOrEmpty (metas[7]'(by omega)).key).data.size + 10240) x
  let W : Ptr → Prop := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x ∨ SP x
  have hI7 := serializeTx_slot_info c metas signers ix w.progId hB (j := 7) (by omega) nd7
  have e7p := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  have hDDq_full : ∀ x, DDq x → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := fun x ⟨h1, h2⟩ => ⟨by lomega, by lomega⟩
  have hA3 : ∀ (i : Fin 7) x, inSpanNat (b.slotPtr i.val) 88 x →
      ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x) := fun i x hx h => h.elim (hdr_not_dirtyData b (hnd i) x hx)
    fun h => header_not_df hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (ds := [7])
      (by simpa using Nat.ne_of_lt i.isLt) hx ⟨7, by omega, by simp, nd7, hDDq_full x h⟩
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := fun i hi x hx h =>
    (or_assoc.mpr h).elim (hA3 ⟨i, by omega⟩ x hx) fun h => header_not_df hB (by omega)
      (b.hNonDup ⟨i, by omega⟩ (hnd _)) (fun hm => absurd (hdsS i hm) (by omega)) hx (hSPsub x h)
  have E3 := liq_env3 w b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId (W := W) hFoot hW3
  have hW7 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) 88 x → ¬ W x := fun x hx h =>
    h.elim (fun h => header_not_df hB (by omega) nd7 (ds := [0, 1, 2]) (by decide) hx
      (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))) fun h => h.elim
      (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hx.2 (e7p ▸ h.1)))
      fun h => header_not_df hB (by omega) nd7 (fun hm => absurd (hdsS 7 hm) (by decide)) hx (hSPsub x h)
  let b8 : TxSlotBundle c metas signers ix w.progId 8 :=
    mkStrictBundle hB h8 (fun i => Fin.lastCases nd7 (fun j => b.hNonDup j (hnd j)) i)
  have hag : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0 (b8.dataPtr 7) oQ :=
    fun off h => pre_agrees b8 (i := 7) rfl hs0 hoQ off (szQ ▸ h)
  have hdrQ := chain_hdr_eq_read sv7 hag
  obtain ⟨rQ, eQ⟩ := committed_slot b8 (i := 7) ⟨rfl, wQ⟩ hFoot hW7
  have hPL := (congrArg UInt64.toNat portfolioLayout_totalSize).symm
  have fitQ : portfolioLayout.totalSize.toNat ≤ (b8.acct 7).data.size := by
    rw [show b8.acct 7 = oQ from aoe hoQ, szQ, ← hPL]
    exact Nat.le_refl _
  have rdQ := rQ.readArray portfolioLayout fitQ
  have hHdr := eQ ▸ rdQ.1
  have hLeg := eQ ▸ rdQ.2
  have hPa : IsPflAcct w.progId (readChainAcctFromSlot sPost (metas[7]'(by omega)).key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (c.acctOrEmpty (metas[7]'(by omega)).key).executable) :=
    ⟨eQ ▸ rQ.owner_eq.trans ((congrArg ChainAcct.owner (aoe hoQ)).trans ownQ),
      eQ ▸ rQ.data_size_eq.trans ((congrArg (·.data.size) (aoe hoQ)).trans (szQ.trans hPL)),
      (congrArg PortfolioHeader.magic hHdr).trans ((hIdQ.1.trans (congrArg PortfolioHeader.magic hdrQ.symm)).trans
        magQ)⟩
  have hdd := (congrArg PortfolioHeader.dex hHdr).trans (hIdQ.2.trans (congrArg PortfolioHeader.dex hdrQ.symm))
  -- same-dex guarded sum of the taker before the step
  have hGq0 : b.key 0 = w.dexKey →
      GSum s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := fun hA => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hPf⟩ := hInv
    exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact hdrQ (fun j hj => chain_leg_eq_read sv7 hag hj)
      (hPf _ oQ hoQ ⟨ownQ, by rw [portfolioLayout_totalSize, szQ], magQ⟩ (by rw [hdrQ, qdex, hA]))
  have hK := fun hA : b.key 0 = w.dexKey =>
    hKeep hA (E3.casePre hInv hA).1 (E3.casePre hInv hA).2.1 (E3.casePre hInv hA).2.2 (hGq0 hA)
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post fun hA => ⟨(hK hA).1, (hK hA).2.2.1⟩
  have key7 (i : Nat) (hi : i < 7) : b.key ⟨i, hi⟩ ≠ b8.key 7 :=
    txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (b.hNonDup ⟨i, hi⟩ (hnd _)) nd7
  let A : Ptr → Prop := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x
  have hA : ∀ x, A x → DF c metas signers [0, 1, 2, 7] x := fun x h => h.elim
    (fun h =>
      DF_mono (fun _ => List.mem_append_left [7]) (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)))
    (fun h => ⟨7, by omega, by decide, nd7, hDDq_full x h⟩)
  let aQ := readChainAcctFromSlot sPost (b8.key 7) (b8.slotPtr 7) (b8.acct 7).executable
  have postQ : UPred w (b8.key 7) aQ := by
    refine ⟨fun ⟨h, _⟩ => absurd (hPa.2.1.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ =>
      TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hHdr hLeg ?_⟩
    exact (hK (qdex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans (hdd.symm.trans hd)))).2.2.2.2
  obtain ⟨E4, hUniv⟩ := liq_commit w hCpi hInv b hnd E3 ⟨pD, pM, pP⟩
    (X := fun k => k = b8.key 7) (dsA := [0, 1, 2, 7])
    (fun j hj h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | rfl
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))
      · exact .inr rfl)
    (fun _ h => h ▸ ⟨(key7 0 (by decide)).symm, (key7 1 (by decide)).symm, (key7 2 (by decide)).symm⟩)
    (fun _ h => h ▸ ⟨oQ, aQ, hoQ, rQ.lookup.trans (congrArg some eQ),
      ⟨ownQ, szQ.trans hPL, magQ⟩, hPa, hdd, postQ⟩)
    hdsS (fun j h => by rcases hdsS j h with rfl | rfl <;> decide) (fun j hj _ => key7 j hj)
    hA hSPsub hSPhdr (fun x hlo h => hFoot x hlo (fun hw => h (or_assoc.mpr hw))) hSplTy
  exact liq_stepFacts_of_env4 hInv E4 fee (fun hA hM hC hG => have h := hKeep hA hM hC hG (hGq0 hA)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hDexAuth hV hUniv hSpl

open Percolator.Verify.TypedLiqMode1 (TakerGuards) in
/-- `liq_taker_cursor_slots` for a footprint stated relative to `ACC_MEM_LO` only (the shape that survives the fee
CPI, whose spec says nothing below `ACC_MEM_LO`): instantiate `W' x := W x ∨ x < ACC_MEM_LO`. -/
theorem liq_taker_cursor_slots_acc (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    {sF : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sF.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hW : ∀ x, W x → x.toNat < (b.slotPtr 6).toNat)
    (hK0 : ∀ x, inSpan (AccountView.keyPtr (b.slotPtr 0)) 32 x → ¬ W x)
    (h9 : 9 ≤ metas.length)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size)
    {lq lo : AccountView}
    (hc1 : AccountView.nextCursor (b.slotPtr 6) sF = .ok lq sF)
    (hc2 : AccountView.nextCursor lq sF = .ok lo sF)
    (hg : TakerGuards (b.slotPtr 0) (b.slotPtr 2) lq lo b.progIdPtr sF) :
    TakerSlots c metas signers ix progId hCpi h9 lq lo ∧
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (AccountView.dataPtr lq)
      (AccountView.keyPtr (b.slotPtr 1)) := by
  have hI6 := serializeTx_slot_info c metas signers ix progId hB (j := 6) (by omega) (b.hNonDup 6 (hnd 6))
  have hI0 := serializeTx_slot_info c metas signers ix progId hB (j := 0) (by omega) (b.hNonDup 0 (hnd 0))
  have hKp : (AccountView.keyPtr (b.slotPtr 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 8 :=
    keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
  exact liq_taker_cursor_slots hB hCpi b hnd (W := fun x => W x ∨ x.toNat < ACC_MEM_LO.toNat)
    (fun x hx => hFoot x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)))
    (fun x h => h.elim (hW x) fun h => Nat.lt_of_lt_of_le h hI6.1)
    (fun x hx h => h.elim (hK0 x hx) fun hlt => absurd hx.1 (by omega)) h9 pf hS0 hS1 hS2 hc1 hc2 hg

end Glue

end Cursor

end Percolator.Verify.TypedLiqEnv4
