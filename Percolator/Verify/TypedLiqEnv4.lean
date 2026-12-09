import LeanSVM
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqMode1

/-!
# TypedLiqEnv4 -- 4-account + fee-SPL environment and cursor / SPL bridge layer for `handleLiquidate`

File 2 of the `handleLiquidate_pres` plan (kernel `_id/_frame/_gsum` lemmas live in File 1, the final assembly in
File 3).  Imports are typed-only: `TypedChainComposition`, `TypedCommitAndSplBridge`, `TypedTradeWire1`,
lean-svm's `SplTokenSpecs`, and `TypedLiqMode1` (only for `TakerGuards`, `TakerFrame`, `keyPtr_read_cpi`).

## 3. Slots 7-8 (`nextCursor`) bundle geometry (`Cursor` section)
* `liq_numAccounts`: `numAccounts` of the serialized input is `metas.length`.
* `liq_cursor_steps`, `liq_taker_cursor_slots` (+ `_acc`): through any footprint below slot 6 the cursor lands on
  `accPtr 7` / `accPtr 8`; the eight `TakerGuards` give slot-7/8 metadata (`TakerSlots`: non-dup, writable, signer,
  distinct keys, owned/magic/exact-size chain account, `.dex`/`.owner` readbacks) and the pure geometry `TakerGeom`
  (`PFrame d m q`, disjointness from the victim portfolio and the market-key span).  `TakerGeom.toFrame` adds
  `mm` / `clean` -- **those two are NOT derivable from `w.Inv`** (the chain invariant carries only the guarded leg sum),
  so File 3 must route the taker through `GSum` (`liq_stepFacts_of_cert_tk` does), not through `TakerFrame.mm/clean`.
  `LiquidateBaseAccs.unpack` is `parseStrict7`, not `parseStrict7Trail`.

## 2. Unconditional `SplTransferSlotsGen` vault fee-CPI bridge (`SplGen` section)
* `liq_fee_stack` / `liq_fee_room`: `StackRoom sFee 328`.  `449 <= sD.stackSp` plus `sFee.stackSp = sD.stackSp - 448`
  only gives `1 <= sFee.stackSp`; the premise is `776 <= sD.stackSp`, derived from the entry room in `liq_fee_room`.
* `VaultXferGen` (+ `sizes`, `owners`, `seed_eq`, `debit`, `credit_or_untouched`): port of the `SplTransferSlots`
  bridge to `SplTransferSlotsGen` via `commitTx_tokenTransferCheckedSigned_general_ok` and
  `tokenTransferCheckedSigned_general_ok_spec` (preconditions re-derived: the lean-svm lemma is private).
* `liq_fee_spl_gen_bridge_pos` / `_zero` (`liqFee > 0` / `liqFee = 0`), `FeeSplOut`, and the transport of the vault
  facts across the mode tail (`commitTx_transport`, `commitTx_transport_df`, `feeSplOut_transport_vault`).
  The foreign-dex hypotheses (`MidAgrees`, dex untouched) are guarded by the foreign-dex condition: in the same-dex case
  slot 0 is already debited at `sD`.

## 1. 4-account + fee-SPL `StepFacts` assembly (`Core` / `Glue` sections)
* `Env3` / `Env4` (abstract over the chain: three program keys, optional extra program portfolio family `X`, SPL
  family `Y`), `liq_stepFacts_of_env4` (pure chain logic; `liquidate` is an outflow opcode so the "no SPL debit"
  clause is vacuous).
* `liq_env3`, `liq_taker_env`, `liq_untouched`, `liq_univ`, `readChainAcct_congr`, `slot_hdr_intact(_split)`: the
  `commitTx` side, proved from the single `ACC_MEM_LO`-relative footprint hypothesis
  `forall x >= ACC_MEM_LO, not W x -> sPost.mem x = sPre.mem x`, which (unlike `MemStackOr`) survives the CPI.
* `liq_stepFacts_of_cert` (mode 0) and `liq_stepFacts_of_cert_tk` (mode 1, taker slot 7) establish
  `StepFacts w (.live .liquidate)` for the committed chain, for both `tx.dex = w.dexKey` and a foreign dex.

## Premises that stay named (supplied by File 1 / File 3, not hidden)
* the state-level certificate: `DMId`, `hKeep` (kernels preserve `MktGlobalInv`, `DexBucketsConserved`, `GSum`,
  authority keys), `hDexAuth` (dex `quoteMint` / `vaultPda` untouched), `hV` (`V' + fee = V`), taker header identity;
* `hSPhdr`: the fee-CPI footprint misses the owner / `dataLen` / first-four-data-bytes spans of slots 3 and 5
  (`SplTransferFootprintGen` only touches `data[64..)` and `lamports`);
* (no `hProgNeSpl`: the `IsRetiredAcct` clause of `AuthFrozen` at the SPL slots is discharged by preservation of
  owner / `dataLen` / first four data bytes, `Env4.yRet` / `liq_yRet_of_split`);
* `hSpl : FeeSplOut ...` at the final chain (compose `liq_fee_spl_gen_bridge_pos/_zero` with the transport lemmas).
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

/-- A non-duplicate slot `j` lies entirely below the pointer of every later slot `i`. -/
theorem full_lt_accPtr (hB : AgaveTxBounds c metas signers ix)
    {j i : Nat} (hj : j < metas.length) (hji : j < i) (hi : i ≤ metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false) {x : Ptr}
    (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hj' : j < (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hj
  have hi' : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hi
  have hS := hv.slotsValid j hj'
  simp only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  have hBnd := hStr ▸ accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lomega)]
  have h1 := accOffsetNat_succ hj'
  have h2 := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := j + 1) (j := i) hji hi'
  have p1 := hv.accPtr_toNat (Nat.le_of_lt hj')
  have p2 := hv.accPtr_toNat hi'
  unfold inSlotFull inSpanNat at hx
  lomega

/-- Every address of a slot-`i` header lies at or after `accPtr i`, hence above every dirty slot below `i`. -/
theorem df_below_ptr (hB : AgaveTxBounds c metas signers ix)
    {ds : List Nat} {i : Nat} (hi : i ≤ metas.length) (hds : ∀ j ∈ ds, j < i) {x : Ptr}
    (hx : DF c metas signers ds x) : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat :=
  hx.elim fun j ⟨hj, hjd, hnd, hfull⟩ => full_lt_accPtr hB hj (hds j hjd) hi hnd hfull

/-- Everything a write footprint `W` that lies strictly below slot 6 leaves untouched: all memory at or above
`accPtr 6` (slots 6, 7, 8 and the trailing accounts) agrees with the entry state. -/
theorem agree_above6 (hCpi : VerifyCpiHandler) {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    (h6 : 6 ≤ metas.length) (hB : AgaveTxBounds c metas signers ix) {x : Ptr}
    (hx : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat) :
    sF.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hlo := hv.aboveAccLo
  have hp6 := hv.accPtr_toNat (k := 6) (txAccSpecs_length .. ▸ h6)
  exact hMem x fun h => h.elim (fun _ => by lomega) fun hw => absurd (hW x hw) (by omega)

theorem accPtr_ge6 (hB : AgaveTxBounds c metas signers ix) {i : Nat}
    (h6 : 6 ≤ i) (hi : i ≤ metas.length) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hi' : i ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ hi
  have p1 := hv.accPtr_toNat (k := 6) (by omega)
  have p2 := hv.accPtr_toNat hi'
  have := accOffsetNat_mono (accs := txAccSpecs c metas signers) h6 hi'
  omega

/-- **Cursor stepping through slots 6, 7, 8** at any state `sF` reached from the entry state by a write footprint
`W` lying strictly below slot 6: the cursor lands on `accPtr 7` and `accPtr 8`, and the dup markers read at `sF`
decide the `isDup` flags of the entry-state account specs. -/
theorem liq_cursor_steps (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    (h9 : 9 ≤ metas.length) :
    AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) sF =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sF ∧
    AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sF =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) sF ∧
    (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = ABI.nonDupMarker ↔
      ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega)).isDup = false) ∧
    (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) = ABI.nonDupMarker ↔
      ((txAccSpecs c metas signers)[8]'(txAccSpecs_length .. ▸ by omega)).isDup = false) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have key : ∀ i (hi : i < metas.length), 6 ≤ i →
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) sF =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (i + 1)) sF ∧
      (sF.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = ABI.nonDupMarker ↔
        ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false) := fun i hi h6 =>
    have r := MemStackOr.validInput_cursor_readback (input := ACC_MEM_LO) (specs := txAccSpecs c metas signers)
      hv hMem (txAccSpecs_length .. ▸ hi) (W := W) fun x hx hWx =>
        absurd (hW x hWx) (Nat.not_lt.mpr (Nat.le_trans (accPtr_ge6 hB h6 (Nat.le_of_lt hi)) hx.1))
    ⟨r.1, r.2.2.2.1⟩
  exact ⟨(key 6 (by omega) (by omega)).1, (key 7 (by omega) (by omega)).1, (key 7 (by omega) (by omega)).2,
    (key 8 (by omega) (by omega)).2⟩

/-- Slot `i ≥ 6` (non-duplicate) is byte-for-byte unchanged between the entry state and any state `sF` reached by a
footprint `W` lying below slot 6: header and entire data region. -/
theorem slot_unchanged (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    {i : Nat} (h6 : 6 ≤ i) (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false) :
    SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)) ∧
    AccMemUnchanged (serializeTxWithCpi c metas signers ix progId hCpi) sF
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)) ∧
    (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)).toNat =
      88 + (c.acctOrEmpty (metas[i]'hi).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hge := accPtr_ge6 hB h6 (Nat.le_of_lt hi)
  have hN : (UInt64.ofNat (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)).toNat =
      88 + (c.acctOrEmpty (metas[i]'hi).key).data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lomega)]
  exact ⟨⟨by lomega, by lomega⟩, fun x hx => (agree_above6 hCpi hMem hW (by omega) hB (Nat.le_trans hge hx.1)).symm, hN⟩

open Percolator.Verify.TypedKernelInvPfl in
/-- Pure geometry of the takeover portfolio `q` relative to the victim triple: everything of `TakerFrame` that
does not depend on the chain invariant (`mm`, `clean` are *not* derivable from the geometry). -/
structure TakerGeom (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

open Percolator.Verify.TypedKernelInvPfl in
theorem TakerGeom.toFrame {d m p q k : Ptr} {s : SvmState} (g : TakerGeom d m p q k)
    (mm : PflMmExactRead s q) (clean : InactiveLegsClean s q) :
    Percolator.Verify.TypedLiqMode1.TakerFrame d m p q k s :=
  ⟨g.pf, g.disj, g.keyDisj, g.keyNW, mm, clean⟩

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

/-- The program-id pointer lies above slot 6. -/
theorem progIdPtr_ge6 (hB : AgaveTxBounds c metas signers ix) (h6 : 6 ≤ metas.length) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix Pubkey.zero hB
  have hl : 6 ≤ (txAccSpecs c metas signers).length := txAccSpecs_length .. ▸ h6
  have p1 := hv.accPtr_toNat (k := 6) hl
  have p2 := hv.accPtr_toNat (k := (txAccSpecs c metas signers).length) (Nat.le_refl _)
  have m := accOffsetNat_mono (accs := txAccSpecs c metas signers) hl (Nat.le_refl _)
  have hno := hv.noWrap
  have hT : totalAccsBytes (txAccSpecs c metas signers) =
      accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
  simp only [afterAccsPtr, UInt64.toNat_add]
  lomega

/-- Key of a non-duplicate slot `i ≥ 6` read at `sF` is the transaction meta key. -/
theorem slot_key_at (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sF : SvmState} {W : Ptr → Prop}
    (hMem : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sF W)
    (hW : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat)
    {i : Nat} (h6 : 6 ≤ i) (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false) :
    readPubkey sF (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) = (metas[i]'hi).key := by
  obtain ⟨hv, hU, hN⟩ := slot_unchanged hB hCpi hMem hW h6 hi hnd
  exact (hU.readPubkey hv (off := ABI.accKeyOffset) (by lomega)).symm.trans
    ((serializeTxWithCpi_readPubkey ..).trans (serializeTx_slot_info c metas signers ix progId hB hi hnd).2.2.2.1)

/-- Geometry of the takeover portfolio (slot 7): `PFrame d m q`, disjointness from the victim portfolio and from
the market key span. -/
theorem taker_geom (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hS0 : Dex.size.toNat ≤ (b.acct 0).data.size) (hS1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (hS2 : PflOff.size.toNat ≤ (b.acct 2).data.size) (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega)).isDup = false)
    (sz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat)
    (hSv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size) :
    TakerGeom (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) (AccountView.keyPtr (b.slotPtr 1)) := by
  have nd : ∀ i : Fin 8, ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ by omega)).isDup = false :=
    fun i => Fin.lastCases nd7 (fun i => b.hNonDup i (hnd i)) i
  let b8 : TxSlotBundle c metas signers ix progId 8 := mkStrictBundle hB h8 nd
  have hI1 := serializeTx_slot_info c metas signers ix progId hB (j := 1) (by omega) (b.hNonDup 1 (hnd 1))
  have hI7 := serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7
  have hD1 := serializeTx_nonDup_disj_slots c metas signers ix progId hB (i := 1) (j := 7) (by omega) (by omega)
    (by omega) (b.hNonDup 1 (hnd 1)) nd7
  have hKI : (AccountView.keyPtr (b.slotPtr 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 :=
    keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by omega)
  have hdp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  refine ⟨⟨pf.vd, pf.vm, hSv7, pf.dm, b8.lift_disj_data (i := 0) (j := 7) (by decide) rfl rfl hS0
    (Nat.le_of_eq sz7.symm), b8.lift_disj_data (i := 1) (j := 7) (by decide) rfl rfl hS1 (Nat.le_of_eq sz7.symm)⟩,
    b8.lift_disj_data (i := 2) (j := 7) (by decide) rfl rfl hS2 (Nat.le_of_eq sz7.symm), ?_, by lomega⟩
  unfold spansDisjoint
  lomega
open Percolator.Verify.TypedLiqMode1 (TakerGuards) in
/-- **Slots 7–8 (`nextCursor`) bundle geometry.**  From the entry state `serializeTxWithCpi …`, the cursor steps of
`liqTail`'s mode-1 arm (`tokProg → takerPfl → takerOwner`) evaluated at any state `sF` reached through a write
footprint `W` below slot 6 land on exact slots 7 and 8; the eight `TakerGuards` then yield the slot-7/8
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
  have hW' : ∀ x, W x → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := hW
  obtain ⟨a6, a7, m7, m8⟩ := liq_cursor_steps hB hCpi hMem hW' h9
  cases hc1.symm.trans a6
  cases hc2.symm.trans a7
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  have nd7 := m7.mp ((requireNonDup_ok_iff _ _ _ _).mp g1).1
  have nd8 := m8.mp ((requireNonDup_ok_iff _ _ _ _).mp g2).1
  have nd : ∀ i : Fin 9, ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ by omega)).isDup = false :=
    fun i => Fin.lastCases nd8 (Fin.lastCases nd7 fun i => b.hNonDup i (hnd i)) i
  let b9 : TxSlotBundle c metas signers ix progId 9 := mkStrictBundle hB h9 nd
  obtain ⟨sv7', hU7, hN7⟩ := slot_unchanged hB hCpi hMem hW' (i := 7) (by omega) (by omega) nd7
  obtain ⟨sv8', hU8, hN8⟩ := slot_unchanged hB hCpi hMem hW' (i := 8) (by omega) (by omega) nd8
  have hI7 := serializeTx_slot_info c metas signers ix progId hB (j := 7) (by omega) nd7
  have hge7 := accPtr_ge6 hB (i := 7) (by omega) (by omega)
  -- owned-magic guard of slot 7
  obtain ⟨ho, hl, hm, -⟩ := Percolator.Verify.TypedTradeWire1.dmp_checkOwnedMagic_ok g6
  obtain ⟨hpge, hpnw⟩ := progIdPtr_ge6 hB (c := c) (metas := metas) (signers := signers) (ix := ix) (by omega)
  have hPid : readPubkey sF b.progIdPtr = progId :=
    (Percolator.Verify.TypedTradeWire1.rdPk_eq hpnw fun x hx =>
      agree_above6 hCpi hMem hW' (by omega) hB (Nat.le_trans hpge hx.1)).trans b.lift_progId
  obtain ⟨a7c, hGet7, hOw7, hSz7, hMg7, hSv7⟩ := b9.unpack_owned_magic_slot_of_agree (i := 7) rfl (by decide)
    (fun x hx => agree_above6 hCpi hMem hW' (by omega) hB (Nat.le_trans hge7 hx.1)) (ho.trans hPid) hl hm
  -- writable (slot 7) and signer (slot 8) guards
  have w7 := (b9.unpack_requireWritable_meta_of_eq (i := 7) rfl (hU7.readU8 sv7' (by lomega)).symm g4).1
  have sig8 := (b9.unpack_requireSigner_meta_of_eq (i := 8) rfl (hU8.readU8 sv8' (by lomega)).symm g3).1
  -- `.dex` / `.owner` of the taker header
  have hdp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  have hSvH : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      PortfolioHeader.size := hSv7.mono (by decide)
  have hrd := PortfolioHeader.read_eq_of_memStackOr hSvH hMem fun x ⟨h1, _⟩ hWx => absurd (hW' x hWx) (by omega)
  have key0 := (FrameAuto.MemStackOr.readPubkey_disjoint hMem (b.keyPtr_spanValid (hnd 0)) hK0).trans
    (Percolator.Verify.TypedLiqMode1.keyPtr_read_cpi b hCpi (i := 0) (hnd 0))
  exact ⟨⟨rfl, rfl, nd7, nd8, w7, sig8,
    fun i hi => txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (nd ⟨i, by omega⟩) nd7,
    fun i hi => txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (nd ⟨i, by omega⟩) nd8,
    txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) nd7 nd8, ⟨a7c, hGet7, hOw7, hSz7, hMg7⟩,
    hSv7, (congrArg PortfolioHeader.dex hrd).symm.trans
      (((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp g7).1.trans key0),
    (congrArg PortfolioHeader.owner hrd).symm.trans (((PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp g8).1.trans
      (slot_key_at hB hCpi hMem hW' (i := 8) (by omega) (by omega) nd8))⟩,
    taker_geom hB b hnd pf hS0 hS1 hS2 (by omega) nd7 ((congrArg (·.data.size) (aoe hGet7)).trans hSz7) hSv7⟩

/-! ### Piece 2: the unconditional (`SplTransferSlotsGen`) vault fee-CPI bridge -/

section SplGen

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- **Stack room at `sFee`.**  From `448 + 328 ≤ sD.stackSp` (the entry budget of the fee CPI plus the 328 bytes of
the mode tail), the vault-signed transfer's `stackSp - 448` leaves `StackRoom sFee 328`.  When `liqFee = 0` there
is no CPI and `sFee = sD`.  (Deviation from the brief: `449 ≤ sD.stackSp` alone only yields `1 ≤ sFee.stackSp`;
the premise must be `776 ≤ sD.stackSp`, which `liq_fee_room` derives from the entry room.) -/
theorem liq_fee_stack (sD sFee : SvmState) (hSpHi : sD.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRoom : 448 + 328 ≤ sD.stackSp.toNat)
    (h : sFee = sD ∨ sFee.stackSp = sD.stackSp - 448) : StackRoom sFee 328 := by
  rcases h with rfl | hs
  · exact ⟨by omega, hSpHi⟩
  · have hsub : (sD.stackSp - 448).toNat = sD.stackSp.toNat - 448 :=
      toNat_sub_eq (a := sD.stackSp) (b := 448) (show 448 ≤ sD.stackSp.toNat by omega)
    rw [StackRoom, hs, hsub]
    constructor <;> omega

/-- Entry-room form: `336 + 56` bytes of prefix/settle/freshness/pre-fee stack use, then `449` for the fee CPI and
`328` for the tail: `StackRoom s (336 + 56 + 448 + 328)` suffices. -/
theorem liq_fee_room {s sFresh sFeeIn sD sFee : SvmState} (hSp : StackRoom s (336 + 56 + 448 + 328))
    (h1 : StackStep s sFresh 336) (h2 : StepOK sFresh sFeeIn 56) (h3 : sD.stackSp = sFeeIn.stackSp)
    (h : sFee = sD ∨ sFee.stackSp = sD.stackSp - 448) :
    449 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ StackRoom sFee 328 := by
  obtain ⟨⟨a, b⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, -⟩ := And.intro hSp (And.intro h1 h2)
  have e := congrArg UInt64.toNat h3
  exact ⟨by omega, by omega, liq_fee_stack sD sFee (by omega) (by omega) h⟩

/-- `readChainAcctFromSlot` only depends on the owner / lamports / `dataLen` / data window `[p + 40, p + 88 + n)`. -/
theorem readChainAcct_congr {s s' : SvmState} {k : Pubkey} {p : Ptr} {exec : Bool} {n : Nat}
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


/-- Per-slot `commitTx` transport: two states agreeing on the owner/lamports/`dataLen`/data window of a writable
non-duplicate slot commit the same account at its key. -/
theorem commitTx_transport (hB : AgaveTxBounds c metas signers ix) {sFee sPost : SvmState}
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (h : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
      (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x → sPost.mem x = sFee.mem x) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      (commitTx c metas signers sFee).accts (metas[j]'hj).key := by
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  rw [commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd,
    commitTx_writable_at_slot c metas signers sFee hWrt hj rfl hnd,
    readChainAcct_congr hn (by omega) h]

/-- A footprint made of full dirty slots not containing slot `j` misses the commit window of slot `j`. -/
theorem window_not_df (hB : AgaveTxBounds c metas signers ix) {ds : List Nat} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hjd : j ∉ ds) {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
      (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x) : ¬ DF c metas signers ds x := by
  rintro ⟨i, hi, hid, hndi, hfull⟩
  obtain ⟨hx1, hx2⟩ := hx
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  have h40 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by lomega)
  exact inSlotFull_disjoint_of_ne c metas signers ix Pubkey.zero hB hi hj (fun e => hjd (e ▸ hid)) hndi hnd
    ⟨by lomega, by lomega⟩ hfull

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
  exact commitTx_transport hB hj hnd hWrt hn fun x ⟨hx1, hx2⟩ => hMem x fun h => h.elim
    (fun _ => by lomega) (window_not_df hB hj hnd hjd ⟨hx1, hx2⟩)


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

/-! #### Preconditions of a `SplTransferSlotsGen` (re-derived: the lean-svm lemma is private) -/

theorem gen_slot_preconds (hB : AgaveTxBounds c metas signers ix) {sMid : SvmState}
    (S : SplTransferSlotsGen c metas signers ix progId sMid) :
    let tokP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok
    let srcP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc
    let mintP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint
    let dstP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst
    let authP := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth
    ACC_MEM_LO.toNat ≤ tokP.toNat ∧ tokP.toNat + 88 < 2 ^ 64 ∧ accKey sMid tokP = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ srcP.toNat ∧
    srcP.toNat + 88 + (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dstP.toNat ∧
    dstP.toNat + 88 + (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mintP.toNat ∧ mintP.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ authP.toNat ∧ authP.toNat + 88 < 2 ^ 64 ∧
    accKey sMid srcP ≠ accKey sMid dstP ∧ spansDisjoint srcP 253 dstP 253 ∧
    (sMid.readU64 (srcP + ABI.accDataLenOffset)).toNat = S.srcAcct.data.size ∧
    (sMid.readU64 (dstP + ABI.accDataLenOffset)).toNat = S.dstAcct.data.size := by
  have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
  have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  have hLenOf : ∀ (i : Nat) (hi : i < metas.length)
      (hnd : ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ hi)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 253 x →
        sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
      (sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    intro i hi hnd hAg
    have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
    have h80 := toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := ABI.accDataLenOffset)
      (by lomega)
    rw [readU64_eq_of_memEqRange (s2 := serializeTx c metas signers ix progId) (by lomega)
      (fun x ⟨h1, h2⟩ => hAg x ⟨by lomega, by lomega⟩), hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by lomega)]
  have hLS := hLenOf S.iSrc S.hiSrc S.hNdSrc S.hAgreeSrc
  have hLD := hLenOf S.iDst S.hiDst S.hNdDst S.hAgreeDst
  refine ⟨hIT.1, by lomega, (slot_key_eq_agree hB S.hiTok S.hNdTok (by decide) S.hAgreeTok).trans S.hTokKey,
    hIS.1, by lomega, hID.1, by lomega, hIM.1, by lomega, hIA.1, by lomega, ?_, show _ ∨ _ by lomega,
    hLS.trans (congrArg (·.data.size) (aoe S.hSrcGet)), hLD.trans (congrArg (·.data.size) (aoe S.hDstGet))⟩
  rw [slot_key_eq_agree hB S.hiSrc S.hNdSrc (by decide) S.hAgreeSrc,
    slot_key_eq_agree hB S.hiDst S.hNdDst (by decide) S.hAgreeDst]
  exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst


/-- Hypotheses of the vault-signed fee transfer `sD ⟶ sF` over an *unconditional* slot context
(`SplTransferSlotsGen`: native / delegated / uninitialised SPL accounts are all allowed; everything is derived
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

/-- Seed uniqueness: a transfer signed by `w.vaultKey` is seeded with `(w.dexKey, w.vaultBump)`. -/
theorem seed_eq (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
  have hUniq : PdaTargetSeedUnique (metas[X.S.iAuth]'X.S.hiAuth).key
      (pda3SeedsBytes TAG_DEX_VAULT w.dexKey w.vaultBump) (pubkeyToBytes w.progId) := hAuth ▸ w.hVaultUnique
  exact (pda3_target_seed_unique hUniq ((commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand
    X.hCaller X.hSpLo X.hSpHi X.hSeedLo X.hSeedNW X.hOk).1 fun hIn =>
      w.vaultKey_not_mem_signers X.hSig (hAuth ▸ hIn))).2

theorem auth_ne_vault_of_seed_ne (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey :=
  fun h => hSeed (X.seed_eq h).1

theorem src_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iSrc]'X.S.hiSrc).key = k)
    (h : c.accts k = some a) : X.S.srcAcct = a :=
  Option.some.inj ((hk ▸ X.S.hSrcGet).symm.trans h)

theorem dst_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iDst]'X.S.hiDst).key = k)
    (h : c.accts k = some a) : X.S.dstAcct = a :=
  Option.some.inj ((hk ▸ X.S.hDstGet).symm.trans h)

private theorem sizes_owners : (X.S.srcAcct.data.size = 165 ∧ X.S.dstAcct.data.size = 165) ∧
    X.S.srcAcct.owner = splTokenProgId ∧ X.S.dstAcct.owner = splTokenProgId := by
  obtain ⟨hTokLo, hTokNW, hTokId, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW, hAuthLo, hAuthNW, hDist,
    hDisj, hLS, hLD⟩ := gen_slot_preconds X.hB X.S
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h30, h31, h32, h33,
    -, -⟩ := tokenTransferCheckedSigned_general_ok_spec X.hPol X.hHand X.hSpLo X.hSpHi hTokLo hTokNW hTokId
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW X.hSeedLo X.hSeedNW hDist hDisj X.hOk
  exact ⟨⟨hLS.symm.trans (congrArg UInt64.toNat h32), hLD.symm.trans (congrArg UInt64.toNat h33)⟩,
    (congrArg ChainAcct.owner (aoe X.S.hSrcGet)).symm.trans
      ((slot_owner_eq_agree X.hB X.S.hiSrc X.S.hNdSrc (by decide) X.S.hAgreeSrc).symm.trans h30),
    (congrArg ChainAcct.owner (aoe X.S.hDstGet)).symm.trans
      ((slot_owner_eq_agree X.hB X.S.hiDst X.S.hNdDst (by decide) X.S.hAgreeDst).symm.trans h31)⟩

/-- Both SPL slots of the transfer are 165-byte accounts (derived from the successful CPI at state level). -/
theorem sizes : X.S.srcAcct.data.size = 165 ∧ X.S.dstAcct.data.size = 165 := X.sizes_owners.1

/-- **Debit branch** (same dex): the vault is debited by exactly `amount`; it stays an initialised, non-delegated SPL
account with the same mint/owner, and `w.splBal` drops by `amount`. -/
theorem debit (hInv : w.Inv c) (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ X.amount.toNat ≤ vA.splAmount.toNat ∧
      vA'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat ∧
      w.splBal (commitTx c metas signers sPost) + X.amount.toNat = w.splBal c ∧
      readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
  obtain ⟨-, vA, -, -, -, -, hvA, -, -, -, hvDel, -, -, -⟩ := hInv
  have hSrcKey : (metas[X.S.iSrc]'X.S.hiSrc).key = w.vaultKey := X.hSrcAuth.trans hAuth
  obtain ⟨-, ⟨src', hSrcC, hI, -, -, hM, hO, -, -, hD, hLe, hAmt⟩, -, -⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
      X.hSeedLo X.hSeedNW X.hOk
  rw [hSrcKey] at hSrcC
  rw [X.src_eq_of_get hSrcKey hvA] at hM hO hD hLe hAmt
  have hNat : src'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat := by rw [hAmt, toNat_sub_eq hLe]
  refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD hvDel, hLe, hNat, ?_, X.seed_eq hAuth⟩
  simp only [TypedWorld.splBal, aoe hSrcC, aoe hvA]
  omega

/-- **Credit-or-untouched branch** (foreign dex seed): the signing PDA is never `w.vaultKey`, so the vault is only
credited (as destination) or untouched; `w.dexKey` is untouched (neither SPL slot can be the 136-byte dex). -/
theorem credit_or_untouched (hInv : w.Inv c) (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧ (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey ∧
    (∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
      w.splBal c ≤ w.splBal (commitTx c metas signers sPost)) ∧
    (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, hvMint, hvOwn, hvDel, -, -, -⟩ := hInv
  have hAuthNe := X.auth_ne_vault_of_seed_ne hSeed
  have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
  obtain ⟨hSz1, hSz2⟩ := X.sizes
  obtain ⟨-, ⟨src', hSrcC, -⟩, ⟨dst', hDstC, hI, -, -, hM, hO, -, hD, -, hOv, hAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_general_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi
      X.hSeedLo X.hSeedNW X.hOk
  have hDexKept : (commitTx c metas signers sPost).accts w.dexKey = some dA := hOther w.dexKey dA
    (fun hk => absurd (hDexA.2.1.symm.trans (X.src_eq_of_get hk.symm hdA ▸ hSz1)) (by decide))
    (fun hk => absurd (hDexA.2.1.symm.trans (X.dst_eq_of_get hk.symm hdA ▸ hSz2)) (by decide))
    hdA (hMid _ _ (Or.inr rfl) hdA)
  refine ⟨hAuthNe, hSrcNe, ?_, hDexKept.trans hdA.symm⟩
  by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
  · rw [hd] at hDstC
    rw [X.dst_eq_of_get hd hvA] at hM hO hAmt hD hOv
    have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by simp only [hAmt, toNat_add_eq hOv, Nat.le_add_right]
    refine ⟨vA, dst', hvA, hDstC, hI, hM, hO, hD.trans hvDel, hAdd, ?_⟩
    simpa only [TypedWorld.splBal, aoe hDstC, aoe hvA] using hAdd
  · have hKept : (commitTx c metas signers sPost).accts w.vaultKey = some vA :=
      hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
    refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_⟩
    simp only [TypedWorld.splBal, aoe hKept, aoe hvA, Nat.le_refl]

/-- Both SPL slots of the transfer are owned by the SPL token program (derived from the successful CPI). -/
theorem owners : X.S.srcAcct.owner = splTokenProgId ∧ X.S.dstAcct.owner = splTokenProgId := X.sizes_owners.2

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
`readPubkey sD keySeedPtr = w.dexKey`; in that case the signer is the vault PDA (`hAuthA`, supplied by the
vault guard `accKey vault = Dex.vaultPda` at the real dex). -/
theorem liq_fee_spl_gen_bridge_pos {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sD sFee : SvmState}
    (X : VaultXferGen w c metas signers ix hCpi sD sFee) (hInv : w.Inv c)
    (hMid : readPubkey sD X.keySeedPtr ≠ w.dexKey → ∀ (k : Pubkey) (a : ChainAcct),
      (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a → MidAgrees c metas signers ix w.progId sD k a)
    (fee : Nat) (hAmt : X.amount.toNat = fee)
    (hAuthA : readPubkey sD X.keySeedPtr = w.dexKey → (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    FeeSplOut w c (commitTx c metas signers sFee) fee (readPubkey sD X.keySeedPtr = w.dexKey) := by
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ := X.debit hInv (hAuthA hEq)
    exact ⟨vA, vA', h1, h2, h3, h4, h5, h6, by omega⟩
  · obtain ⟨-, -, ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, -⟩, hD⟩ := X.credit_or_untouched hInv hNe (hMid hNe)
    exact ⟨⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, hD⟩

/-- **`liq_fee_spl_gen_bridge`, `liqFee = 0`.**  No CPI is issued (`sFee = sD`), so the committed vault and dex
accounts are those of the pre-state whenever they are untouched by the kernel footprint (`hV`, `hD`). -/
theorem liq_fee_spl_gen_bridge_zero {w : TypedWorld} {c c₁ : Chain} (hInv : w.Inv c)
    (hV : c₁.accts w.vaultKey = c.accts w.vaultKey) (sameDex : Prop)
    (hD : ¬ sameDex → c₁.accts w.dexKey = c.accts w.dexKey) : FeeSplOut w c c₁ 0 sameDex := by
  obtain ⟨-, vA, -, -, -, -, hvA, hvI, -, -, hvDel, -, -, -⟩ := hInv
  refine ⟨fun _ => ⟨vA, vA, hvA, by rw [hV, hvA], hvI, rfl, rfl, hvDel, rfl⟩, fun h => ⟨⟨vA, vA, hvA, by rw [hV, hvA],
    hvI, rfl, rfl, hvDel, Nat.le_refl _⟩, hD h⟩⟩

/-- Transport of `FeeSplOut` for the vault key across the mode tail when the vault key sits at a slot that the tail
never writes (`j ∉ ds`): the committed vault account is the same at `sPost` as at `sFee`. -/
theorem feeSplOut_transport_vault {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sFee sPost : SvmState} {ds : List Nat} {fee : Nat} {sameDex : Prop}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hjd : j ∉ ds) (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (hMem : MemStackOr sFee sPost (DF c metas signers ds))
    (hn : (sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hk : (metas[j]'hj).key = w.vaultKey)
    (hOut : FeeSplOut w c (commitTx c metas signers sFee) fee sameDex)
    (hDex : ¬ sameDex → (commitTx c metas signers sPost).accts w.dexKey =
      (commitTx c metas signers sFee).accts w.dexKey) :
    FeeSplOut w c (commitTx c metas signers sPost) fee sameDex := by
  have hT := commitTx_transport_df hB hj hnd hjd hWrt hMem hn
  rw [hk] at hT
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩ := hOut.1 h
    exact ⟨vA, vA', h1, hT.trans h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, hd⟩ := hOut.2 h
    exact ⟨⟨vA, vA', h1, hT.trans h2, h3, h4, h5, h6, h7⟩, (hDex h).trans hd⟩

end SplGen

/-! ### Piece 1 glue: program-slot readbacks at `sPost` (no `MemStackOr` frame: they survive the fee CPI) -/

section Readback

open Percolator.Verify.TypedKernelInvPfl (chain_hdr_eq_read chain_leg_eq_read dataAgrees_readChainAcctFromSlot)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- `Dex` decoded from a committed slot read equals the typed `SvmState` read. -/
theorem dex_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) Dex.size)
    (hlen : Dex.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    dexOf (readChainAcctFromSlot sPost key q exec) = Dex.read sPost (AccountView.dataPtr q) :=
  (svm_codec Dex : TypedStructCodec Dex).readBytes_eq hv fun k hk =>
    byteArrayRead_readByteArray sPost _ _ k (Nat.lt_of_lt_of_le hk hlen)

theorem mkt_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) Market.size)
    (hlen : Market.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    mktOf (readChainAcctFromSlot sPost key q exec) = Market.read sPost (AccountView.dataPtr q) :=
  (svm_codec Market : TypedStructCodec Market).readBytes_eq hv fun k hk =>
    byteArrayRead_readByteArray sPost _ _ k (Nat.lt_of_lt_of_le hk hlen)

/-- Header and leg readback of a committed portfolio slot. -/
theorem pfl_readback (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    pflOf (readChainAcctFromSlot sPost key q exec) = PortfolioHeader.read sPost (AccountView.dataPtr q) ∧
    ∀ j : Nat, j < 8 → legOf (readChainAcctFromSlot sPost key q exec) j =
      Leg.read sPost (legPtrAt (AccountView.dataPtr q) (UInt64.ofNat j)) := by
  have hA := dataAgrees_readChainAcctFromSlot sPost key q exec hlen
  exact ⟨chain_hdr_eq_read hv hA, fun j hj => chain_leg_eq_read hv hA hj⟩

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

/-- 88-byte header form of `slot_hdr_intact_split`. -/
theorem slot_hdr_intact (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hW : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x → ¬ W x) :
    readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hEnd := (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.1
  exact slot_hdr_intact_split hB hFoot hj hnd
    (fun x hx => hW x (header_subspan (off := 40) (w := 32) (by omega) (by decide) hx))
    (fun x hx => hW x (header_subspan (off := 80) (w := 8) (by omega) (by decide) hx))

/-- The committed account at a writable non-duplicate slot is the slot read from `sPost`. -/
theorem commit_slot_eq (sPost : SvmState) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      some (readChainAcctFromSlot sPost (metas[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).executable) :=
  commitTx_writable_at_slot c metas signers sPost hWrt hj rfl hnd


end Readback


/-! ### Piece 1: the abstract four-account + fee-SPL chain environment and the `StepFacts` assembly -/

section Core

open Percolator.Verify.TypedTradeWire1 (GSum DMId UPred sz_dm sz_dp sz_mp magic_ne_closed)

/-- Chain-level environment of a liquidation commit `c ⟶ c'` (`c' = commitTx … sPost`): the three leading
program-owned slots `k0 k1 k2` (dex / market / victim), an optional family `X` of extra program-owned portfolios
(the mode-1 taker; `X = ⊥` for mode 0) and the family `Y` of SPL-owned slots modified by the fee CPI (`liqTok`,
`vaultPda`; `Y = ⊥` when `liqFee = 0`).  Abstract over the chain: no bundle appears. -/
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

theorem Env3.postD (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsDexAcct w.progId aD :=
  ⟨E.ownD, E.szD, by rw [E.rdD, E.hId.1, ← E.oldD, E.preD.2.2]⟩

theorem Env3.postM (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsMktAcct w.progId aM ∧ (mktOf aM).dex = (mktOf oM).dex :=
  ⟨⟨E.ownM, E.szM, by rw [E.rdM, E.hId.2.1, ← E.oldM, E.preM.2.2]⟩, by rw [E.rdM, E.hId.2.2.1, ← E.oldM]⟩

theorem Env3.postP (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) :
    IsPflAcct w.progId aP ∧ (pflOf aP).dex = (pflOf oP).dex :=
  ⟨⟨E.ownP, by rw [portfolioLayout_totalSize, E.szP], by rw [E.rdP, E.hId.2.2.2.1, ← E.oldP, E.preP.2.2]⟩,
    by rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]⟩

/-- Same-dex preconditions of the three-slot kernels (as `TypedTradeWire1.caseA_pre`, for `Env4`). -/
theorem Env3.casePre (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) (hInv : w.Inv c)
    (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  have hdOD : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  refine ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), by rwa [← E.oldD, ← hdOD], ?_⟩
  exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact E.oldP E.oldLeg
    (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))

/-- The dex key differs from the market and victim keys (sizes). -/
theorem Env3.dexKey_ne (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {dA : ChainAcct}
    (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) :
    w.dexKey ≠ k1 ∧ w.dexKey ≠ k2 :=
  ⟨fun h => sz_dm ((Option.some.inj (hdA.symm.trans (h ▸ E.hoM)) ▸ hDexA).2.1.symm.trans E.preM.2.1),
    fun h => sz_dp ((Option.some.inj (hdA.symm.trans (h ▸ E.hoP)) ▸ hDexA).2.1.symm.trans E.preP.2.1)⟩

/-- **`liq_stepFacts_of_env4`**: the chain-level assembly of `StepFacts` for a liquidation commit from the abstract
environment `Env4`, the state-level fee-aware certificate (`hKeep`, `hDexAuth`, `hV`), the universal predicate lift
(`hUniv`) and the SPL facts at the vault/dex keys (`hSame` for `tx.dex = w.dexKey`: the fee debits the vault by exactly
`fee`; `hForeign` for a foreign dex: the vault is never debited and `w.dexKey` is untouched).  `liquidate` is an
outflow opcode, so the "no SPL debit" clause of `StepFacts` is vacuous. -/
theorem liq_stepFacts_of_env4 (hInv : w.Inv c)
    (E : Env4 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p X Y) (fee : Nat)
    (hKeep : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → GSum s0 p →
      MktGlobalInv (Market.read sPost m) ∧ DexBucketsConserved (Dex.read sPost d) ∧ GSum sPost p ∧
      mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read s0 m))
    (hDexAuth : k0 = w.dexKey → MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
      (Dex.read sPost d).quoteMint = (Dex.read s0 d).quoteMint ∧
      (Dex.read sPost d).vaultPda = (Dex.read s0 d).vaultPda)
    (hV : (Dex.read sPost d).vaultBalance.toNat + fee = (Dex.read s0 d).vaultBalance.toNat)
    (hUniv : ∀ k a', c'.accts k = some a' → UPred w k a')
    (hSame : k0 = w.dexKey → ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
      c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧ vA'.splAmount.toNat + fee = vA.splAmount.toNat)
    (hForeign : k0 ≠ w.dexKey → (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
      c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧
      c'.accts w.dexKey = c.accts w.dexKey) :
    StepFacts w (.live .liquidate) c c' := by
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨hmD, hmM, hmP⟩ := magic_ne_closed
  -- the dex clause shared by `Inv` and `Frozen`
  have hDexOut : ∃ dA', c'.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧
      DexBucketsConserved (dexOf dA') ∧
      ((k0 = w.dexKey → (dexOf dA').vaultBalance.toNat + fee = (dexOf dA).vaultBalance.toNat) ∧
       (k0 ≠ w.dexKey → dA' = dA)) := by
    by_cases hA : k0 = w.dexKey
    · obtain ⟨hM0, hC0, hG0⟩ := E.casePre hInv hA
      obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
      obtain ⟨hq, hv⟩ := hDexAuth hA hM0 hC0
      exact ⟨aD, hA ▸ E.cD, E.postD, by rw [E.rdD, E.oldD, hq], by rw [E.rdD, E.oldD, hv],
        E.rdD ▸ (hKeep hA hM0 hC0 hG0).2.1, fun _ => by rwa [E.rdD, E.oldD], (absurd hA ·)⟩
    · exact ⟨dA, (hForeign hA).2.trans hdA, hDexA, rfl, rfl, hBk, (absurd · hA), fun _ => rfl⟩
  obtain ⟨dA', hc1, hIs, hq, hv, hcons', hVrel, hDexSame⟩ := hDexOut
  -- the vault clause shared by `Inv` and the ledger
  have hVault : ∃ vA' : ChainAcct, c'.accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = 0 ∧
      ((k0 = w.dexKey → vA'.splAmount.toNat + fee = vA.splAmount.toNat) ∧
       (k0 ≠ w.dexKey → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) := by
    by_cases hA : k0 = w.dexKey
    · obtain ⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩ := hSame hA
      obtain rfl : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      exact ⟨vA', hv1, hI', hM', hO', hD', fun _ => hAm, (absurd hA ·)⟩
    · obtain ⟨⟨vA0, vA', hv0, hv1, hI', hM', hO', hD', hAm⟩, -⟩ := hForeign hA
      obtain rfl : vA0 = vA := Option.some.inj (hv0.symm.trans hvA)
      exact ⟨vA', hv1, hI', hM', hO', hD', (absurd · hA), fun _ => hAm⟩
  obtain ⟨vA', hvA', hvI', hvM', hvO', hvDel', hSrel⟩ := hVault
  have hLedger : w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat := by
    simp only [TypedWorld.splBal, TypedWorld.vaultBal, aoe hvA, aoe hvA', aoe hdA, aoe hc1]
    by_cases hA : k0 = w.dexKey
    · have := And.intro (hVrel hA) (hSrel.1 hA)
      constructor <;> omega
    · obtain rfl := hDexSame hA
      have := hSrel.2 hA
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
/-- **Program-slot environment of a liquidation commit.**  From a seven-slot bundle whose slots 0/1/2 are the
dex / market / victim portfolio, the footprint `W` of the whole run (relative to `ACC_MEM_LO`, so it survives the fee
CPI) and the entry-state identities, the committed accounts at the three program keys are the slots read from
`sPost`, with exact typed readbacks (`Env3`). -/
theorem liq_env3 (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix)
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
  have hL : 7 ≤ metas.length := b.hLen
  have nd : ∀ i : Nat, ∀ hi : i < 3,
      ((txAccSpecs c metas signers)[i]'(txAccSpecs_length .. ▸ by omega)).isDup = false := fun i hi =>
    b.hNonDup ⟨i, by omega⟩ (hnd ⟨i, by omega⟩)
  have hslot (i : Fin 7) (hi : i.val < 3) {o : ChainAcct} (ho : c.accts (b.key i) = some o) :
      b.acct i = o ∧ readPubkey sPost (AccountView.ownerPtr (b.slotPtr i.val)) = o.owner ∧
      (sPost.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = o.data.size :=
    ⟨aoe ho, aoe ho ▸ slot_hdr_intact hB hFoot (by omega) (nd i.val hi) (hW i.val hi)⟩
  obtain ⟨hAD, hO0, hN0⟩ := hslot 0 (by decide) hoD
  obtain ⟨hAM, hO1, hN1⟩ := hslot 1 (by decide) hoM
  obtain ⟨hAP, hO2, hN2⟩ := hslot 2 (by decide) hoP
  have oldD : dexOf oD = Dex.read s0 (b.dataPtr 0) := by
    rw [Percolator.Verify.TypedTradeWire1.dmp_dex_mem hs0, ← hAD]
    exact Dex.readBytes_eq_read_pre b (hnd 0) (by simp only [hAD, szD, Nat.le_refl])
  have oldM : mktOf oM = Market.read s0 (b.dataPtr 1) := by
    rw [Percolator.Verify.TypedTradeWire1.dmp_mkt_mem hs0, ← hAM]
    exact Market.readBytes_eq_read_pre b (hnd 1) (by simp only [hAM, szM, Nat.le_refl])
  have hag : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0 (b.dataPtr 2) oP := fun off hoff => by
    rw [hs0, ← hAP]
    exact ((b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (by rwa [hAP, szP])).symm
  have readP := pfl_readback sPost (b.key 2) (b.slotPtr 2) (c.acctOrEmpty (b.key 2)).executable pf.vp
    (Nat.le_of_eq (szP.symm.trans hN2.symm))
  exact ⟨hoD, hoM, hoP, ⟨ownD, szD, magD⟩, ⟨ownM, szM, magM⟩, ⟨ownP, by rw [portfolioLayout_totalSize, szP], magP⟩,
    commit_slot_eq sPost (j := 0) (by omega) (nd 0 (by omega)) wD,
    commit_slot_eq sPost (j := 1) (by omega) (nd 1 (by omega)) wM,
    commit_slot_eq sPost (j := 2) (by omega) (nd 2 (by omega)) wP, hO0.trans ownD, hO1.trans ownM, hO2.trans ownP,
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN0.trans szD),
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN1.trans szM),
    (readChainAcctFromSlot_size sPost _ _ _).trans (hN2.trans szP),
    dex_readback sPost (b.key 0) (b.slotPtr 0) _ pf.vd (Nat.le_of_eq (szD.symm.trans hN0.symm)),
    mkt_readback sPost (b.key 1) (b.slotPtr 1) _ pf.vm (Nat.le_of_eq (szM.symm.trans hN1.symm)), readP.1,
    oldD, oldM, chain_hdr_eq_read pf.vp hag, mdex, pdex, fun j hj => chain_leg_eq_read pf.vp hag hj, readP.2, hId,
    b.key_ne (i := 0) (j := 1) (by decide) (hnd 0) (hnd 1), b.key_ne (i := 0) (j := 2) (by decide) (hnd 0) (hnd 2),
    b.key_ne (i := 1) (j := 2) (by decide) (hnd 1) (hnd 2)⟩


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
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨i, hi, by simp, hndi, by lomega, by lomega⟩
  · exact ⟨j, hj, by simp, hndj, by lomega, by lomega⟩
  · exact ⟨i, hi, by simp, hndi, by lomega, by lomega⟩
  · exact ⟨j, hj, by simp, hndj, by lomega, by lomega⟩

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


open Percolator.Verify.TypedTradeWire1 (UPred uPred_lam uPred_empty uPred_old) in
/-- **Universal lift of `UPred` across the liquidation commit.**  If `W ⊆ DF ds` and every writable non-duplicate
dirty slot `j ∈ ds` commits an account satisfying `UPred` (the program slots via `Env3`, the SPL slots by size), then
every account of the committed chain satisfies `UPred`. -/
theorem liq_univ (w : TypedWorld) (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) {sPost : SvmState} {ds : List Nat} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix w.progId hCpi).mem x)
    (hWsub : ∀ x, W x → DF c metas signers ds x)
    (hDirtyUP : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
      j ∈ ds → metaIsWritable metas (metas[j]'hj).key = true →
      UPred w (metas[j]'hj).key (readChainAcctFromSlot sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable)) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → UPred w k a' := by
  refine commitTx_preserves_universal_acct_pred (UPred w) (uPred_lam w) (uPred_empty w) c metas signers ix w.progId
    hCpi sPost W hB (uPred_old w hInv) hFoot ?_
  rintro k j hj rfl hnd hWrt ⟨x, hx, hWx⟩
  obtain ⟨i, hi, hid, hndi, hfull⟩ := hWsub x hWx
  refine hDirtyUP j hj hnd (Classical.byContradiction fun hjd => ?_) hWrt
  exact inSlotFull_disjoint_of_ne c metas signers ix w.progId hB hi hj (fun e => hjd (e ▸ hid)) hndi hnd
    (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId hB hj hnd).2.1 hx) hfull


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

section YRet

open LeanSVM.Verify.DoStep
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Retired-account preservation at an SPL slot `j` whose owner / `dataLen` / first four data bytes are outside the
footprint `W` (this is what replaces `hProgNeSpl`). -/
theorem liq_yRet (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → ¬ W x)
    (hWm : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88) 4 x → ¬ W x)
    {o : ChainAcct} (ho : c.accts (metas[j]'hj).key = some o) (hR : IsRetiredAcct progId o) :
    ∃ a, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a ∧ IsRetiredAcct progId a := by
  obtain ⟨a, hPost⟩ := commitTx_some_of_some c metas signers sPost ho
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  let W' : Ptr → Prop := fun x => W x ∨ x.toNat < ACC_MEM_LO.toNat
  have hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W' := fun x hx =>
    hFoot x (Nat.le_of_not_lt fun h => hx (Or.inr h)) (fun h => hx (Or.inl h))
  have hSafe (off w : UInt64) (hFit : off.toNat ≤ 88)
      (hKeep : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + off) w.toNat x → ¬ W x)
      (j' : Nat) (hj' : j' < metas.length) (hk : (metas[j']'hj').key = (metas[j]'hj).key)
      (hnd' : ((txAccSpecs c metas signers)[j']'(txAccSpecs_length .. ▸ hj')).isDup = false)
      (x : Ptr) (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j' + off) w x) :
      ¬ W' x := by
    obtain rfl : j' = j := Classical.byContradiction fun h =>
      txAccSpecs_nonDup_key_ne c metas signers hj' hj h hnd' hnd hk
    rintro (hw | hlo)
    · exact hKeep x hx hw
    simp only [inSpan, UInt64.toNat_add] at hx
    omega
  have safeOwner := hSafe 40 32 (by decide) hWo
  have safeLen := hSafe 80 8 (by decide) hWl
  have eo := commitTx_owner_eq_of_mem_eq_outside c metas signers ix progId sPost W' hB ho hPost hOut safeOwner
  have el := commitTx_dataLen_eq_of_mem_eq_outside c metas signers ix progId sPost W' hB ho hPost hOut safeLen
  obtain ⟨hOw, hSz, hMg⟩ := hR
  exact ⟨a, hPost, eo.trans hOw, by rwa [el], (commitTx_readU32_eq_of_mem_eq_outside c metas signers ix progId sPost
    W' 0 hSz hB ho hPost hOut safeLen fun j' hj' hk nd x hx => hSafe 88 4 (by decide) hWm j' hj' hk nd x
      (by rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hx)).trans hMg⟩


/-- `liq_yRet` for a footprint `W ⊆ A ∪ SP`, `A ⊆ DF ds0` (other slots) and `SP` missing owner / `dataLen` /
head of the slot. -/
theorem liq_yRet_of_split (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState} {W A SP : Ptr → Prop}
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
  have hEnd := (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.1
  change q.toNat + 88 + _ + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hEnd
  have hFull (off : UInt64) (width : Nat) (hFit : off.toNat + width ≤ 92) {x : Ptr}
      (hx : inSpanNat (q + off) width x) :
      inSlotFull q (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    simp only [inSlotFull, inSpanNat, UInt64.toNat_add] at hx ⊢
    lomega
  have hClean {x : Ptr} (hx : inSlotFull q (c.acctOrEmpty (metas[j]'hj).key).data.size x)
      (hSPx : ¬ SP x) : ¬ W x := fun hw => (hWAS x hw).elim (fun ha => (hA x ha).elim fun i ⟨hi, hid, hndi, hfull⟩ =>
    inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj (fun h => hnot (h ▸ hid)) hndi hnd hx hfull) hSPx
  exact liq_yRet hB hFoot hj hnd
    (fun x hx => hClean (hFull 40 32 (by decide) hx) (fun hs => (hSP x hs).1 hx))
    (fun x hx => hClean (hFull 80 8 (by decide) hx) (fun hs => (hSP x hs).2.1 hx))
    (fun x hx => hClean (hFull 88 4 (by decide) hx) (fun hs => (hSP x hs).2.2 hx)) ho hR

end YRet

open Percolator.Verify.TypedTradeWire1 (UPred) in
/-- Post-state `UPred` of the three program accounts (as `TypedTradeWire1.uPred_post`, for `Env3`). -/
theorem Env3.uPred_post {w : TypedWorld} {c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
    {s0 sPost : SvmState} {d m p : Ptr}
    (E : Env3 w c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
    (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧
      Percolator.Verify.TypedTradeWire1.GSum sPost p) :
    UPred w k0 aD ∧ UPred w k1 aM ∧ UPred w k2 aP := by
  exact ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dm,
      fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) Percolator.Verify.TypedTradeWire1.sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (E.mdex.symm.trans ((congrArg Market.dex E.oldM).symm.trans
      (E.postM.2.symm.trans hd)))).1, fun ⟨h, _⟩ => absurd (h.2.1.symm.trans E.szM) (by decide)⟩,
    ⟨fun ⟨h, _⟩ => absurd (h.2.1.symm.trans E.szP) (by decide), fun ⟨_, hd⟩ =>
      TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg (hA (E.pdex.symm.trans
        ((congrArg PortfolioHeader.dex E.oldP).symm.trans (E.postP.2.symm.trans hd)))).2⟩⟩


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

private theorem bkey_ne {k : Nat} (b : TxSlotBundle c metas signers ix progId k) (hnd : ∀ i, b.nonDup i = true)
    {i j : Nat} (hi : i < k) (hj : j < k) (h : i ≠ j) : b.key ⟨i, hi⟩ ≠ b.key ⟨j, hj⟩ :=
  b.key_ne (Fin.ne_of_val_ne h) (hnd _) (hnd _)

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
  let ds : List Nat := [0, 1, 2] ++ dsS
  have hWsub : ∀ x, W x → DF c metas signers ds x := fun x h => h.elim
    (fun h => DF_mono (fun _ => List.mem_append_left _) (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)))
    fun h => DF_mono (fun _ => List.mem_append_right _) (hSPsub x h)
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := fun i hi x hx h => h.elim
    (hdr_not_dirtyData b (i := ⟨i, by omega⟩) (hnd _) x hx) fun h => header_not_df hB (by omega)
      (b.hNonDup ⟨i, by omega⟩ (hnd _)) (fun hm => absurd (hdsS i hm) (by omega)) hx (hSPsub x h)
  have E3 := liq_env3 w hB b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId hFoot hW3
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post fun hA =>
    have h := hKeep hA (E3.casePre hInv hA).1 (E3.casePre hInv hA).2.1 (E3.casePre hInv hA).2.2
    ⟨h.1, h.2.2.1⟩
  -- SPL-owned dirty slots
  let Y : Pubkey → Prop := fun k => ∃ (j : Nat) (hj : j < 7), j ∈ dsS ∧ k = b.key ⟨j, hj⟩
  have hdsS7 : ∀ j, j ∈ dsS → j < 7 := fun j hj => by rcases hdsS j hj with h | h <;> omega
  have hUniv := liq_univ w hCpi hB hInv (W := W) (ds := ds) hFoot hWsub fun j hj hndj hjd hWrt => by
    simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
    rcases hjd with (rfl | rfl | rfl) | hS
    · exact pD
    · exact pM
    · exact pP
    have hj7 := hdsS7 j hS
    exact spl_slot_upred hB hj hndj hFoot (fun _ h => h) (hdr_not_dirtyData b (i := ⟨j, hj7⟩) (hnd _))
      (fun x hx => ⟨(hSPhdr j hj7 hS x hx).1, (hSPhdr j hj7 hS x hx).2.1⟩) fun o ho => (hSplTy j hj7 hS o ho).2
  have E4 : Env4 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP _ _ _ s0 sPost
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (fun _ => False) Y :=
    { toEnv3 := E3
      xNe := fun _ h => h.elim
      xPfl := fun _ h => h.elim
      yNe := fun k hk => by
        obtain ⟨j, hj, hjd, rfl⟩ := hk
        have := hdsS j hjd
        exact ⟨bkey_ne b hnd (j := 0) hj (by omega) (by omega), bkey_ne b hnd (j := 1) hj (by omega) (by omega),
          bkey_ne b hnd (j := 2) hj (by omega) (by omega), id⟩
      yOld := fun k ⟨j, hj, hjd, hk⟩ o ho => hSplTy j hj hjd o (hk ▸ ho)
      yRet := fun k hk o ho hR => by
        obtain ⟨j, hj, hjd, rfl⟩ := hk
        exact liq_yRet_of_split hB (W := W) (A := b.inDirtyDataSlots [0, 1, 2]) (SP := SP) (ds0 := [0, 1, 2]) (j := j)
          hFoot (fun _ h => h) (fun _ h => inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)) (by omega)
          (b.hNonDup ⟨j, hj⟩ (hnd _)) (by rcases hdsS j hjd with rfl | rfl <;> decide) (hSPhdr j hj hjd) ho hR
      untouched := fun k a h0 h1 h2 _ hY hk => (liq_untouched hB (W := W) (ds := ds) hFoot hWsub (k := k)
        (fun j hj hndj hkj hjd => by
          simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
          rcases hjd with (rfl | rfl | rfl) | hS
          · exact h0 hkj.symm
          · exact h1 hkj.symm
          · exact h2 hkj.symm
          · exact hY ⟨j, hdsS7 j hS, hS, hkj.symm⟩) fun h => nomatch hk.symm.trans h).trans hk }
  exact liq_stepFacts_of_env4 hInv E4 fee hKeep hDexAuth hV hUniv hSpl.1 hSpl.2


open Percolator.Verify.TypedTradeWire1 (GSum DMId) in
/-- **Taker (slot 7) readback at `sPost`.**  The committed portfolio at the takeover slot is the slot read from
`sPost`; it is program-owned with `MAGIC_PORTFOLIO`, keeps its `.dex`, and is `PflMmExact` as soon as its guarded
locked-MM sum is exact at `sPost` (`GSum`). -/
theorem liq_taker_env (hB : AgaveTxBounds c metas signers ix) {progId : Pubkey} {sPost : SvmState} {W : Ptr → Prop}
    (hFoot : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (h8 : 8 ≤ metas.length)
    (nd7 : ((txAccSpecs c metas signers)[7]'(txAccSpecs_length .. ▸ by omega)).isDup = false)
    (wQ : metaIsWritable metas (metas[7]'(by omega)).key = true) {oQ : ChainAcct}
    (hoQ : c.accts (metas[7]'(by omega)).key = some oQ) (ownQ : oQ.owner = progId)
    (szQ : oQ.data.size = PflOff.size.toNat) (magQ : byteArrayReadU32 oQ.data 0 = MAGIC_PORTFOLIO)
    (hWo : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 40) 32 x → ¬ W x)
    (hWl : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + 80) 8 x → ¬ W x)
    (sv7 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size)
    (hMg : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).magic =
      (pflOf oQ).magic)
    (hDx : (PortfolioHeader.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))).dex =
      (pflOf oQ).dex) :
    let aQ := readChainAcctFromSlot sPost (metas[7]'(by omega)).key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (c.acctOrEmpty (metas[7]'(by omega)).key).executable
    (commitTx c metas signers sPost).accts (metas[7]'(by omega)).key = some aQ ∧
    IsPflAcct progId oQ ∧ IsPflAcct progId aQ ∧ (pflOf aQ).dex = (pflOf oQ).dex ∧
    (GSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) → PflMmExact aQ) := by
  intro aQ
  have hh := aoe hoQ ▸ slot_hdr_intact_split hB hFoot (j := 7) (by omega) nd7 hWo hWl
  have hPL := (congrArg UInt64.toNat portfolioLayout_totalSize).symm
  obtain ⟨hHdr, hLeg⟩ := pfl_readback sPost (metas[7]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
    (c.acctOrEmpty (metas[7]'(by omega)).key).executable sv7 (Nat.le_of_eq (szQ.symm.trans hh.2.symm))
  exact ⟨commit_slot_eq sPost (j := 7) (by omega) nd7 wQ, ⟨ownQ, szQ.trans hPL, magQ⟩, ⟨hh.1.trans ownQ,
    (readChainAcctFromSlot_size sPost _ _ _).trans (hh.2.trans (szQ.trans hPL)),
    (congrArg PortfolioHeader.magic hHdr).trans (hMg.trans magQ)⟩, (congrArg PortfolioHeader.dex hHdr).trans hDx,
    fun hg => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hHdr hLeg hg⟩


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
  let ds : List Nat := [0, 1, 2, 7] ++ dsS
  have hI7 := serializeTx_slot_info c metas signers ix w.progId hB (j := 7) (by omega) nd7
  have e7p := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by omega)
  have hDDq_full : ∀ x, DDq x → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (c.acctOrEmpty (metas[7]'(by omega)).key).data.size x := fun x ⟨h1, h2⟩ => ⟨by lomega, by lomega⟩
  have hWsub : ∀ x, W x → DF c metas signers ds x := fun x h => h.elim (fun h => DF_mono
    (fun _ hj => List.mem_append_left _ (List.mem_append_left [7] hj))
      (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))) fun h => h.elim
    (fun h => ⟨7, by omega, List.mem_append_left _ (by decide), nd7, hDDq_full x h⟩)
    fun h => DF_mono (fun _ => List.mem_append_right _) (hSPsub x h)
  have hA3 : ∀ (i : Fin 7) x, inSpanNat (b.slotPtr i.val) 88 x →
      ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x) := fun i x hx h => h.elim (hdr_not_dirtyData b (hnd i) x hx)
    fun h => header_not_df hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (ds := [7])
      (by simpa using Nat.ne_of_lt i.isLt) hx ⟨7, by omega, by simp, nd7, hDDq_full x h⟩
  have hW3 : ∀ i : Nat, i < 3 → ∀ x, inSpanNat (b.slotPtr i) 88 x → ¬ W x := fun i hi x hx h =>
    (or_assoc.mpr h).elim (hA3 ⟨i, by omega⟩ x hx) fun h => header_not_df hB (by omega)
      (b.hNonDup ⟨i, by omega⟩ (hnd _)) (fun hm => absurd (hdsS i hm) (by omega)) hx (hSPsub x h)
  have E3 := liq_env3 w hB b hnd hs0 o0 o1 o2 wD wM wP pf mdex pdex hId (W := W) hFoot hW3
  have hW7 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) 88 x → ¬ W x := fun x hx h =>
    h.elim (fun h => header_not_df hB (by omega) nd7 (ds := [0, 1, 2]) (by decide) hx
      (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h))) fun h => h.elim
      (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hx.2 (e7p ▸ h.1)))
      fun h => header_not_df hB (by omega) nd7 (fun hm => absurd (hdsS 7 hm) (by decide)) hx (hSPsub x h)
  have hWo7 x hx := hW7 x (header_subspan (off := 40) (w := 32) (by omega) (by decide) hx)
  have hWl7 x hx := hW7 x (header_subspan (off := 80) (w := 8) (by omega) (by decide) hx)
  -- pre-state reads of the taker
  have hag : Percolator.Verify.TypedKernelInvPfl.DataAgrees s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) oQ := fun off hoff => by
    rw [hs0, ← aoe hoQ]
    exact (hI7.2.2.2.2.2.2.2.2.2 off (by rwa [aoe hoQ, szQ])).symm
  have hdrQ := chain_hdr_eq_read sv7 hag
  have TE := liq_taker_env hB (W := W) hFoot h8 nd7 wQ hoQ ownQ szQ magQ hWo7 hWl7 sv7
    (hIdQ.1.trans (congrArg PortfolioHeader.magic hdrQ.symm)) (hIdQ.2.trans (congrArg PortfolioHeader.dex hdrQ.symm))
  -- same-dex guarded sum of the taker before the step
  have hGq0 : b.key 0 = w.dexKey →
      GSum s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := fun hA => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hPf⟩ := hInv
    exact Percolator.Verify.TypedTradeWire1.dmp_gsum_of_pflMmExact hdrQ (fun j hj => chain_leg_eq_read sv7 hag hj)
      (hPf _ oQ hoQ ⟨ownQ, by rw [portfolioLayout_totalSize, szQ], magQ⟩ (by rw [hdrQ, qdex, hA]))
  have hK := fun hA : b.key 0 = w.dexKey =>
    hKeep hA (E3.casePre hInv hA).1 (E3.casePre hInv hA).2.1 (E3.casePre hInv hA).2.2 (hGq0 hA)
  obtain ⟨pD, pM, pP⟩ := E3.uPred_post fun hA => ⟨(hK hA).1, (hK hA).2.2.1⟩
  let Y : Pubkey → Prop := fun k => ∃ (j : Nat) (hj : j < 7), j ∈ dsS ∧ k = b.key ⟨j, hj⟩
  have hdsS7 : ∀ j, j ∈ dsS → j < 7 := fun j hj => by rcases hdsS j hj with h | h <;> omega
  have hUniv := liq_univ w hCpi hB hInv (W := W) (ds := ds) hFoot hWsub fun j hj hndj hjd hWrt => by
    simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
    rcases hjd with (rfl | rfl | rfl | rfl) | hS
    · exact pD
    · exact pM
    · exact pP
    · obtain ⟨-, -, hPa, hdd, hmm⟩ := TE
      refine ⟨fun ⟨h, _⟩ => absurd (hPa.2.1.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ => hmm ?_⟩
      exact (hK (qdex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans (hdd.symm.trans hd)))).2.2.2.2
    have hj7 := hdsS7 j hS
    exact spl_slot_upred hB hj hndj hFoot (fun _ h => or_assoc.mpr h) (hA3 ⟨j, hj7⟩)
      (fun x hx => ⟨(hSPhdr j hj7 hS x hx).1, (hSPhdr j hj7 hS x hx).2.1⟩) fun o ho => (hSplTy j hj7 hS o ho).2
  have key7 : ∀ (i : Nat) (hi : i < 7), (metas[i]'(by omega)).key ≠ (metas[7]'(by omega)).key := fun i hi =>
    txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by omega) (b.hNonDup ⟨i, by omega⟩ (hnd _)) nd7
  have E4 : Env4 w c (commitTx c metas signers sPost) (b.key 0) (b.key 1) (b.key 2) oD oM oP _ _ _ s0 sPost
      (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (fun k => k = (metas[7]'(by omega)).key) Y :=
    { toEnv3 := E3
      xNe := fun k hk => hk ▸ ⟨(key7 0 (by omega)).symm, (key7 1 (by omega)).symm, (key7 2 (by omega)).symm⟩
      xPfl := fun k hk => hk ▸ ⟨oQ, _, hoQ, TE.1, TE.2.1, TE.2.2.1, TE.2.2.2.1⟩
      yNe := fun k hk => by
        obtain ⟨j, hj, hjd, rfl⟩ := hk
        have := hdsS j hjd
        exact ⟨bkey_ne b hnd (j := 0) hj (by omega) (by omega), bkey_ne b hnd (j := 1) hj (by omega) (by omega),
          bkey_ne b hnd (j := 2) hj (by omega) (by omega), key7 j hj⟩
      yOld := fun k ⟨j, hj, hjd, hk⟩ o ho => hSplTy j hj hjd o (hk ▸ ho)
      yRet := fun k hk o ho hR => by
        obtain ⟨j, hj, hjd, rfl⟩ := hk
        exact liq_yRet_of_split hB (W := W) (A := fun x => b.inDirtyDataSlots [0, 1, 2] x ∨ DDq x) (SP := SP)
          (ds0 := [0, 1, 2, 7]) (j := j) hFoot (fun _ h => or_assoc.mpr h) (fun x h => h.elim (fun h => DF_mono
            (fun _ => List.mem_append_left [7]) (inDirtySlots_sub_DF b (b.inDirtyDataSlots_sub_inDirtySlots h)))
            fun h => ⟨7, by omega, by decide, nd7, hDDq_full x h⟩) (by omega) (b.hNonDup ⟨j, hj⟩ (hnd _))
          (by rcases hdsS j hjd with rfl | rfl <;> decide) (hSPhdr j hj hjd) ho hR
      untouched := fun k a h0 h1 h2 hX hY hk => (liq_untouched hB (W := W) (ds := ds) hFoot hWsub (k := k)
        (fun j hj hndj hkj hjd => by
          simp only [ds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjd
          rcases hjd with (rfl | rfl | rfl | rfl) | hS
          · exact h0 hkj.symm
          · exact h1 hkj.symm
          · exact h2 hkj.symm
          · exact hX hkj.symm
          · exact hY ⟨j, hdsS7 j hS, hS, hkj.symm⟩) fun h => nomatch hk.symm.trans h).trans hk }
  exact liq_stepFacts_of_env4 hInv E4 fee (fun hA hM hC hG => have h := hKeep hA hM hC hG (hGq0 hA)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hDexAuth hV hUniv hSpl.1 hSpl.2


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
