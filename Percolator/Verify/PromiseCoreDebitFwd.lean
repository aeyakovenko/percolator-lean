import Percolator.Verify.PromiseLinkedCoreCpi
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.CheckedDispatch

/-!
Insurance and buffer withdrawals share one computation. The two definitional equalities below
check the offsets and operations against the production handlers. The three debit guards,
vault signer and mint decimals use the Core input state. The classic SPL transfer checks in
`Payment` still apply after the three ledger writes. Under these conditions `invoke` proves
the nested call succeeds and its writeback passes the runtime checks.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseCoreDebitFwd

open LeanSVM LeanSVM.Input LeanSVM.Verify MathSpecs TxForward ConstructiveAuto
open Percolator.Core.VaultOps Percolator.Core.Kernels
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.CheckedDispatch (bind_ok)

structure Bucket where
  authority : UInt64
  cash : UInt64
  total : UInt64
  cashFits : cash.toNat + 8 ≤ Market.size.toNat
  totalFits : total.toNat + 8 ≤ Dex.size.toNat
  afterVault : Dex.vaultBalanceOff.toNat + 8 ≤ total.toNat

def insurance : Bucket := ⟨Market.insuranceAuthOff, Market.insuranceOff, Dex.totalInsuranceOff,
  by decide, by decide, by decide⟩
def buffer : Bucket := ⟨Market.bufferAuthOff, Market.bufferOff, Dex.totalBufferOff,
  by decide, by decide, by decide⟩

def draw (b : Bucket) (i : Ptr) : SolanaM Unit := do
  let (dex, mkt, auth, dst, mint, vault, tok, ix, pid) ← VaultTransferAccs.unpack i
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner auth
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable dst
  AccountView.requireWritable vault
  checkOwnedMagic dex pid Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt pid Market.size MAGIC_MARKET PErr.invalidMagic
  let d := dataPtr dex
  let m := dataPtr mkt
  requireKeyEq (keyPtr dex) (Market.ptr_dex m) PErr.dexMismatch
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (m + b.authority))) PErr.unauthorized
  requireKeyEq (keyPtr auth) (m + b.authority) PErr.unauthorized
  checkDexVaultAndMint d mint vault tok
  requireKeyNe (keyPtr dst) (keyPtr vault) PErr.aliasedAccounts
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let cash ← loadU64 m b.cash
  SolanaM.require (amount <= cash) PErr.insufficientFunds
  let _ ← subU64At m b.cash amount
  let _ ← subU64At d b.total amount
  let _ ← Dex.sub_vaultBalance d amount
  let dec ← Dex.get_decimals d
  let bump ← Dex.get_vaultBump d
  CPI.tokenTransferCheckedSigned tok vault mint dst vault amount dec TAG_DEX_VAULT (keyPtr dex) bump

theorem insurance_draw : handleWithdrawInsurance = draw insurance := rfl
theorem buffer_draw : handleWithdrawBuffer = draw buffer := rfl

variable {s : SvmState} {specs : List SerializedAccSpec} {b : Bucket}
local notation "slot" => accPtr ACC_MEM_LO specs
local notation "dexData" => dataPtr (slot 0)
local notation "marketData" => dataPtr (slot 1)
local notation "packet" => (afterAccsPtr ACC_MEM_LO specs + 8)
local notation "amount" => s.readU64 (packet + 1)

def subtract (t : SvmState) (p y : UInt64) : SvmState := t.writeU64 p (t.readU64 p - y)
local notation "firstDebit" => subtract s (marketData + b.cash) amount
local notation "secondDebit" => subtract firstDebit (dexData + b.total) amount
local notation "staged" => subtract secondDebit (dexData + Dex.vaultBalanceOff) amount

variable (s specs b) in
structure Checks : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs 9
  len : 7 ≤ specs.length
  nd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  signer : s.readU8 (slot 2 + ABI.accIsSignerOffset) ≠ 0
  writable : ∀ j ∈ [0, 1, 3, 5], s.readU8 (slot j + ABI.accIsWritableOffset) ≠ 0
  owned : ∀ j < 2, readPubkey s (ownerPtr (slot j)) = readPubkey s (packet + 9)
  dexSize : s.readU64 (slot 0 + ABI.accDataLenOffset) = Dex.size
  dexMagic : s.readU32 dexData = MAGIC_DEX
  marketSize : s.readU64 (slot 1 + ABI.accDataLenOffset) = Market.size
  marketMagic : s.readU32 marketData = MAGIC_MARKET
  dex : accKey s (slot 0) = readPubkey s (Market.ptr_dex marketData)
  authorized : readPubkey s (marketData + b.authority) ≠ Pubkey.zero
  authority : accKey s (slot 2) = readPubkey s (marketData + b.authority)
  token : accKey s (slot 6) = splTokenProgId
  mint : accKey s (slot 4) = readPubkey s (Dex.ptr_quoteMint dexData)
  vault : accKey s (slot 5) = readPubkey s (Dex.ptr_vaultPda dexData)
  mintOwner : accOwner s (slot 4) = splTokenProgId
  vaultOwner : accOwner s (slot 5) = splTokenProgId
  distinct : accKey s (slot 3) ≠ accKey s (slot 5)
  positive : amount > 0
  cash : amount ≤ s.readU64 (marketData + b.cash)
  total : amount ≤ s.readU64 (dexData + b.total)
  balance : amount ≤ s.readU64 (dexData + Dex.vaultBalanceOff)

private theorem Checks.marker (h : Checks s specs b) (j : Nat) (hj : j < 7) :
    s.mem (slot j) = ABI.nonDupMarker := by
  have shape := h.valid.slotsValid j (Nat.lt_of_lt_of_le hj h.len)
  simp only [ValidAccSlot, h.nd j hj, Bool.false_eq_true, ↓reduceIte] at shape
  exact shape.1

private theorem sub {p o y : UInt64} (h : y ≤ s.readU64 (p + o)) :
    subU64At p o y Err.arithmeticOverflow s = .ok (s.readU64 (p + o) - y) (subtract s (p + o) y) :=
  (subU64At_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h, rfl,
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h), rfl⟩

private theorem Checks.custody (h : Checks s specs b) :
    checkDexVaultAndMint dexData (slot 4) (slot 5) (slot 6) s = .ok () s := by
  unfold checkDexVaultAndMint
  iterate 3 refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h.marker _ (by decide), rfl⟩)).trans ?_
  have tk : checkTokenProg (slot 6) s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl h.token⟩
  refine (bind_ok tk).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.mint).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.vault).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (h.mintOwner.trans h.token.symm)).run).trans ?_
  exact (fwd_requireKeyEq _ _ _ _ (h.vaultOwner.trans h.token.symm)).run

local notation "decimals" => s.readU8 (dexData + Dex.decimalsOff)
local notation "vaultBump" => s.readU8 (dexData + Dex.vaultBumpOff)

open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.WireAuto.CpiBufAuto
private theorem Checks.marketRegion (h : Checks s specs b) : Region ACC_MEM_LO specs 1 marketData Market.size :=
  record h.valid _ (h.nd 1 (by decide)) (UInt64.le_of_eq h.marketSize.symm)
private theorem Checks.dexRegion (h : Checks s specs b) : Region ACC_MEM_LO specs 0 dexData Dex.size :=
  record h.valid _ (h.nd 0 (by decide)) (UInt64.le_of_eq h.dexSize.symm)

private theorem wordFrame {p : UInt64} (t : SvmState) (y : UInt64) (fit : SpanValid p 8) :
    MemStackOr t (subtract t p y) (inSpan p 8) := memStackOr_writeU64 _ (Nat.le_of_lt fit.2)

private theorem Checks.guards (h : Checks s specs b) :
    amount ≤ (firstDebit).readU64 (dexData + b.total) ∧
    amount ≤ (secondDebit).readU64 (dexData + Dex.vaultBalanceOff) := by
  have cash := h.marketRegion.field (n := 8) b.cashFits
  have total := h.dexRegion.field (n := 8) b.totalFits
  have vault := h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)
  have one := wordFrame s amount cash.span
  have two := one.trans (wordFrame firstDebit amount total.span)
  rw [readU64_outside_writes one total.span (Avoids.span (total.disjoint cash h.valid (by decide))),
    readU64_outside_writes two vault.span (Avoids.spans₂ (vault.disjoint cash h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span (by decide) b.totalFits (.inl b.afterVault)))]
  exact ⟨h.total, h.balance⟩

private theorem Checks.ledger (h : Checks s specs b) :
    MemStackOr s staged (fun q => inSpan (marketData + b.cash) 8 q ∨
      inSpan (dexData + b.total) 8 q ∨ inSpan (dexData + Dex.vaultBalanceOff) 8 q) :=
  (wordFrame s amount (h.marketRegion.field b.cashFits).span).trans
    ((wordFrame firstDebit amount (h.dexRegion.field b.totalFits).span).trans
      (wordFrame secondDebit amount (h.dexRegion.field (by decide)).span))

private theorem Checks.ledger_data (h : Checks s specs b) : MemStackOr s staged (DataByte ACC_MEM_LO specs) :=
  h.ledger.weaken fun q hit => hit.elim (h.marketRegion.word b.cashFits q) fun dex =>
    dex.elim (h.dexRegion.word b.totalFits q) (h.dexRegion.word (by decide) q)

private theorem Checks.prefix (h : Checks s specs b) {off : UInt64}
    (early : off.toNat + 1 ≤ Dex.vaultBalanceOff.toNat) :
    SvmState.readU8 staged (dexData + off) = s.readU8 (dexData + off) := by
  have fit := Nat.le_trans early (by decide : Dex.vaultBalanceOff.toNat ≤ Dex.size.toNat)
  have byte := h.dexRegion.field (n := 1) fit
  exact readU8_outside_writes h.ledger byte.span (Avoids.spans₃
    (byte.disjoint (h.marketRegion.field b.cashFits) h.valid (by decide))
    (FrameAuto.fields_disjoint h.dexRegion.span fit b.totalFits
      (.inl (Nat.le_trans early (Nat.le_trans (Nat.le_add_right ..) b.afterVault))))
    (FrameAuto.fields_disjoint h.dexRegion.span fit (by decide) (.inl early)))

theorem reaches_transfer (h : Checks s specs b) :
    draw b ACC_MEM_LO s = CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3)
      (slot 5) amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump staged := by
  unfold draw
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (strict7_of_valid h.valid PErr.aliasedAccounts h.len h.marker)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_checkSigner _ _ _ h.signer).run).trans ?_
  iterate 4 refine (bind_ok (fwd_checkWritable _ _ _ (h.writable _ (by decide))).run).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (h.owned 0 (by decide)) h.dexSize).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ h.dexMagic).run).trans ?_
  refine (bind_ok (fwd_checkOwned _ _ _ _ (h.owned 1 (by decide)) h.marketSize).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ h.marketMagic).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.dex).run).trans ?_
  refine (bind_ok (fwd_pubkeyIsZero_false _ _ h.authorized).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.authority).run).trans ?_
  refine (bind_ok h.custody).trans ?_
  refine (bind_ok (fwd_requireKeyNe _ _ _ _ h.distinct).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.positive))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.cash))).trans ?_
  refine (bind_ok (sub h.cash)).trans ?_
  refine (bind_ok (sub h.guards.1)).trans ?_
  refine (bind_ok (sub h.guards.2)).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [h.prefix (off := Dex.decimalsOff) (by decide), h.prefix (off := Dex.vaultBumpOff) (by decide)]

open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.TypedChainComposition
open Percolator.InsuranceModule

def bucket (k : UInt8) := if k == 0 then insurance else buffer

theorem dispatch_draw {k : UInt8} (valid : ValidSerializedInput s ACC_MEM_LO specs 9)
    (tag : s.readU8 packet = poolWithdrawOp k) :
    Core.dispatch ACC_MEM_LO s = draw (bucket k) ACC_MEM_LO s := by
  rw [dispatch_eq_route valid.parseIxOnly_valid (show 1 ≤ (9 : UInt64).toNat by decide)]
  change route (s.readU8 packet) ACC_MEM_LO s = _
  rw [tag]
  unfold poolWithdrawOp bucket
  split
  · rfl
  · rfl

variable (s specs b) in
/-- Vault signer at entry and transfer conditions after the three ledger writes. -/
structure Payment : Prop where
  accounts : TransferInputsGeneral { staged with cpiHandler := defaultCpiHandler }
    (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) amount decimals
  derived : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (keyPtr (slot 0))) vaultBump)
    s.callerProgramId = pubkeyToBytes (accKey s (slot 5))
  curve : ConcreteIsOffCurvePda (accKey s (slot 5))

theorem dispatch_paid {k : UInt8} {pid : Pubkey}
    (which : b = bucket k) (h : Checks s specs b) (tag : s.readU8 packet = poolWithdrawOp k)
    (pay : Payment s specs b) (room : StackRoom s 449) (caller : s.callerProgramId.length = 32)
    (policy : CpiPolicyAgave pid s.cpiHandler) (base : s.cpiBaselineMem.isSome = true) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3)) ∧
      splBalance t (slot 5) = splBalance staged (slot 5) - amount ∧
      splBalance t (slot 3) = splBalance staged (slot 3) + amount ∧ t.cpiBaselineMem = some t.mem := by
  have key := (data_headers h.valid h.ledger_data _ (h.nd 0 (by decide))).key
  unfold accKey at key
  have vault := (data_headers h.valid h.ledger_data _ (h.nd 5 (by decide))).key
  have seed : inAccMem (keyPtr (slot 0)) 32 :=
    inAccMem_sub ((slot_bounds h.valid _ (h.nd 0 (by decide))).1.mono (Nat.le_add_right ..)) (by decide)
  obtain ⟨⟨⟩, t, run, debit, credit, reset⟩ := tokenTransferCheckedSigned_succeeds_linked (s := staged)
    pay.accounts (fun m i tok => policy.1 m i (.inl tok)) room seed caller
    (by
      rw [key, vault]
      exact pay.derived) (vault.symm ▸ pay.curve)
  rw [dispatch_draw h.valid tag, ← which, reaches_transfer h]
  exact ⟨t, run.run, run.mem, debit, credit, reset base⟩

private theorem token_data {v t : SvmState} {y : UInt64} {dec : UInt8} (h : Checks s specs b)
    (frame : MemStackOr s v (DataByte ACC_MEM_LO specs))
    (accounts : TransferInputsGeneral { v with cpiHandler := defaultCpiHandler }
      (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) y dec)
    (transfer : MemStackOr v t (transferBalanceWrites (slot 5) (slot 3))) :
    MemStackOr s t (DataByte ACC_MEM_LO specs) := by
  have token (j : Nat) (hj : j < 7) (len : v.readU64 (slot j + ABI.accDataLenOffset) = 165) :
      Region ACC_MEM_LO specs j (dataPtr (slot j)) 165 := by
    apply record h.valid _ (h.nd j hj)
    rw [← (data_headers h.valid frame _ (h.nd j hj)).dataLen, len]
    exact UInt64.le_refl _
  refine frame.trans_same (transfer.weaken fun x hw => ?_)
  exact hw.elim ((token 5 (by decide) accounts.sourceSize).word (off := 64) (by decide) x)
    ((token 3 (by decide) accounts.destSize).word (off := 64) (by decide) x)

theorem data_only {t : SvmState} (h : Checks s specs b)
    (pay : Payment s specs b) (transfer : MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3))) :
    MemStackOr s t (DataByte ACC_MEM_LO specs) :=
  token_data h h.ledger_data pay.accounts transfer

open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto
open Percolator.Verify.PromiseLinkedCoreCpi

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller pid : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : UInt8}

local notation "child" => nested reg (d + 1) fb (caller :: stack) linked pid inv
local notation "views" => cpiCalleeAccSpecs mem inv

/-- The signed transfer is the final operation. Its writeback refreshes the baseline, so the
enclosing linked call passes its direct-write check even though it changed foreign token data. -/
theorem linked_paid (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views (bucket k)) :
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views) := by
  obtain ⟨_, _, sp, program, _, handler⟩ := marshalCpiCalleeStateWith_elim marshal
  obtain ⟨base, slots⟩ := marshalCpiCalleeStateWith_baseline marshal
  obtain ⟨s₀, marshalled, same⟩ := marshal_default marshal
  have first := marshalCpiCalleeState_ix_byte marshalled (off := 0)
    (by rw [width]
        decide)
  have op : s.readU8 (calleeIx mem inv) = poolWithdrawOp k := by
    change s.mem _ = _
    rw [same]
    simpa only [calleeIx, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      first.trans (by rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, tag])
  have room : StackRoom s 449 := by
    unfold StackRoom
    rw [sp]
    decide
  obtain ⟨t, run, frame, _, _, reset⟩ := dispatch_paid rfl checks op pay room
    (program ▸ rfl) (pid := pid) (handler.symm ▸ policy) (by simp only [base, Option.isSome_some])
  have data := data_only checks pay frame
  refine ⟨t, depth_success key registered safe priv marshal run ?_, data⟩
  rw [slots]
  exact refreshed_valid checks.valid data reset _

variable (reg d fb caller stack linked pid mem inv k) in
/-- Preconditions on the call stack, serialized input and token accounts. Neither dispatch nor either
    CPI handler is assumed to return success. The bounds guarantee the marshal has a result. -/
structure Inputs : Prop where
  safe : isIndirectReentrancy inv (caller :: stack) pid = false
  bounds : CpiCalleeMarshalBounds mem inv
  sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
    info.dataLen ≤ MAX_ACCOUNT_DATA_LEN
  ready : ∀ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s →
    Checks s views (bucket k) ∧ Payment s views (bucket k)

/-- Both withdrawal opcodes pass the linked handler, writeback and allocation checks. -/
theorem invoke {resolved : List CpiAccountInfo} {vs : List AccountView}
    (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (priv : cpiPrivilegesValid mem inv = true)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (inputs : Inputs reg d fb caller pid stack linked mem inv k) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  have existsState : ∃ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr inputs.bounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨s, marshal⟩ := existsState
  obtain ⟨checks, pay⟩ := inputs.ready s marshal
  obtain ⟨t, ok, frame⟩ := linked_paid (d := d) (fb := fb) (linked := linked) registered key
    inputs.safe priv marshal policy width tag checks pay
  obtain ⟨lens, commit, growth⟩ := data_commit checks.valid frame res infos unique geometry
    (fun i hi => inputs.sizes _ (infos.symm ▸ List.getElem_mem hi))
  have alloc := (marshalCpiCalleeStateWith_elim marshal).2.2.2.2.1
  refine ⟨_, lens, ok, commit, growth, ?_⟩
  rw [← alloc]
  exact pay.accounts.budget

end Percolator.Verify.PromiseCoreDebitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreDebitFwd."
