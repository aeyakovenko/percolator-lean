import LeanSVM.Verify.CalleeEntry
import Percolator.Verify.PromiseLinkedCoreCpi
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.CpiCommitted

/-!
Insurance and buffer withdrawals share one computation. The two definitional equalities below
check the offsets and operations against the production handlers. The three debit guards,
vault signer and classic SPL transfer checks use the Core input state. The SDK transports
these checks across the three ledger writes. Under these conditions `invoke` proves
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

private theorem Checks.ownedLedger (h : Checks s specs b)
    (program : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    MemStackOr s staged (OwnedData s specs [0, 1]) := by
  have own (j : Nat) (hj : j < 2) : pubkeyToBytes (accOwner s (slot j)) = s.callerProgramId :=
    (congrArg pubkeyToBytes (h.owned j hj)).trans program
  have dex {off : UInt64} (fit : off.toNat + 8 ≤ Dex.size.toNat) :=
    OwnedData.word h.valid _ (h.nd 0 (by decide)) (dirty := [0, 1]) (by decide) (h.writable _ (by decide))
      (own 0 (by decide)) (off := off) (by rwa [h.dexSize])
  have cash := OwnedData.word h.valid _ (h.nd 1 (by decide)) (dirty := [0, 1]) (by decide)
    (h.writable _ (by decide)) (own 1 (by decide)) (off := b.cash) (by
      rw [h.marketSize]
      exact b.cashFits)
  exact h.ledger.weaken fun q hit => hit.elim (cash q) fun d =>
    d.elim (dex (off := b.total) b.totalFits q) (dex (off := Dex.vaultBalanceOff) (by decide) q)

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

open LeanSVM.Verify.CpiCallerTransport
variable (s specs) in
/-- Vault signer and token transfer conditions at Core entry. -/
structure Payment : Prop where
  accounts : TransferInputsGeneral { s with cpiHandler := defaultCpiHandler }
    (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) amount decimals
  derived : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (keyPtr (slot 0))) vaultBump)
    s.callerProgramId = pubkeyToBytes (accKey s (slot 5))
  curve : ConcreteIsOffCurvePda (accKey s (slot 5))

theorem dispatch_paid {k : UInt8} {pid : Pubkey}
    (which : b = bucket k) (h : Checks s specs b) (tag : s.readU8 packet = poolWithdrawOp k)
    (layout : CalleeEntry s specs 9)
    (pay : Payment s specs) (room : StackRoom s 449) (caller : s.callerProgramId.length = 32)
    (policy : CpiPolicyAgave pid s.cpiHandler)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3)) ∧
      splBalance t (slot 5) = splBalance staged (slot 5) - amount ∧
      splBalance t (slot 3) = splBalance staged (slot 3) + amount ∧ t.cpiBaselineMem = some t.mem := by
  have ledger := h.ownedLedger id
  have data := ledger.weaken fun _ hit => hit.data h.valid
  have src := layout.cert (k := 5) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.sourceSlotOk
  have mint := layout.cert (k := 4) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.mintSlotOk
  have dst := layout.cert (k := 3) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.destSlotOk
  have ready := owned_transfer h.valid ledger rfl layout.base layout.slots _ (h.nd 6 (by decide))
    src mint dst { src with exec := rfl } (by simp) pay.accounts
  have key := (data_headers h.valid data _ (h.nd 0 (by decide))).key
  unfold accKey at key
  have vault := (data_headers h.valid data _ (h.nd 5 (by decide))).key
  have seed : inAccMem (keyPtr (slot 0)) 32 :=
    inAccMem_sub ((slot_bounds h.valid _ (h.nd 0 (by decide))).1.mono (Nat.le_add_right ..)) (by decide)
  obtain ⟨⟨⟩, t, run, debit, credit, reset⟩ := tokenTransferCheckedSigned_succeeds_linked (s := staged)
    ready (fun m i tok => policy.1 m i (.inl tok)) room seed caller
    (by
      rw [key, vault]
      exact pay.derived) (vault.symm ▸ pay.curve)
  rw [dispatch_draw h.valid tag, ← which, reaches_transfer h]
  exact ⟨t, run.run, run.mem, debit, credit, reset (show s.cpiBaselineMem.isSome = true by simp [layout.base])⟩

theorem data_only {t : SvmState} (h : Checks s specs b) (pay : Payment s specs)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId)
    (transfer : MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3))) :
    MemStackOr s t (DataByte ACC_MEM_LO specs) := by
  have token (j : Nat) (hj : j < 7) (len : s.readU64 (slot j + ABI.accDataLenOffset) = 165) :=
    record h.valid _ (h.nd j hj) (UInt64.le_of_eq len.symm)
  have ledger := (h.ownedLedger id).weaken fun _ hit => hit.data h.valid
  refine ledger.trans_same (transfer.weaken fun x hw => ?_)
  exact hw.elim ((token 5 (by decide) pay.accounts.sourceSize).word (off := 64) (by decide) x)
    ((token 3 (by decide) pay.accounts.destSize).word (off := 64) (by decide) x)

open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto
open Percolator.Verify.PromiseLinkedCoreCpi

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller pid : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : UInt8}

local notation "child" => nested reg (d + 1) fb (caller :: stack) linked pid inv
local notation "views" => cpiCalleeAccSpecs mem inv

/-- Exact callee state after the three Core ledger debits (`mkt.cash`, `dex.total`, `dex.vaultBalance`),
    immediately before the signed SPL Token transfer CPI. -/
def debitStaged (s : SvmState) (specs : List SerializedAccSpec) (b : Bucket) : SvmState :=
  let sl := accPtr ACC_MEM_LO specs
  let amt := s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let s1 := subtract s (dataPtr (sl 1) + b.cash) amt
  let s2 := subtract s1 (dataPtr (sl 0) + b.total) amt
  subtract s2 (dataPtr (sl 0) + Dex.vaultBalanceOff) amt

/-- Exact byte-level version of `linked_paid`, preserving both the three Core ledger debits in
    `debitStaged` and the exact SPL balance write footprint `(slot 5, slot 3)`. -/
theorem linked_paid_exact {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views) :
    let stg := debitStaged s views (bucket k)
    let amt := s.readU64 (calleeIx mem inv + 1)
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views) ∧
      MemStackOr stg t (transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)) ∧
      splBalance t (accPtr ACC_MEM_LO views 5) = splBalance stg (accPtr ACC_MEM_LO views 5) - amt ∧
      splBalance t (accPtr ACC_MEM_LO views 3) = splBalance stg (accPtr ACC_MEM_LO views 3) + amt := by
  obtain ⟨_, _, sp, program, _, handler⟩ := marshalCpiCalleeStateWith_elim marshal
  have layout := CalleeEntry.of_marshal marshal res unique
  rw [width] at layout
  have first := marshalCpiCalleeState_ix_byte marshal (off := 0)
    (by rw [width]
        decide)
  have op : s.readU8 (calleeIx mem inv) = poolWithdrawOp k := by
    change s.mem _ = _
    simpa only [calleeIx, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      first.trans (by rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, tag])
  have room : StackRoom s 449 := by
    unfold StackRoom
    rw [sp]
    decide
  have id : pubkeyToBytes (readPubkey s (calleeIx mem inv + 9)) = s.callerProgramId := by
    have read := marshalCpiCalleeState_progId marshal
    rw [width] at read
    exact (congrArg pubkeyToBytes read).trans program.symm
  obtain ⟨t, run, frame, debit, credit, reset⟩ := dispatch_paid rfl checks op
    layout pay room
    (program ▸ rfl) (pid := pid) (handler.symm ▸ policy) id
  have data := data_only checks pay id frame
  refine ⟨t, depth_success key registered safe priv marshal run ?_, data, frame, debit, credit⟩
  rw [layout.slots]
  exact refreshed_valid checks.valid data reset _

/-- The signed transfer is the final operation. Its writeback refreshes the baseline, so the
enclosing linked call passes its direct-write check even though it changed foreign token data. -/
theorem linked_paid {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views) :
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views) :=
  let ⟨t, ok, data, _, _, _⟩ :=
    linked_paid_exact res unique registered key safe priv marshal policy width tag checks pay
  ⟨t, ok, data⟩

variable (reg d fb caller stack linked pid mem inv k) in
/-- Core and token checks on the input accounts, before the first debit. -/
def Inputs : Prop :=
  ∀ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s →
    Checks s views (bucket k) ∧ Payment s views

/-- Both withdrawal opcodes pass the linked handler, writeback and allocation checks. -/
theorem invoke {resolved : List CpiAccountInfo} {vs : List AccountView}
    (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (priv : cpiPrivilegesValid mem inv = true)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (count : resolved.length ≤ 255)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (inputs : Inputs reg d fb caller pid stack linked mem inv k) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  have bounds := marshal_bounds res unique count (width ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (sizes i (infos.symm ▸ hi)).2)
  have existsState : ∃ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr bounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨s, marshal⟩ := existsState
  obtain ⟨checks, pay⟩ := inputs s marshal
  obtain ⟨t, ok, frame⟩ := linked_paid (d := d) (fb := fb) (linked := linked) res unique registered key
    safe priv marshal policy width tag checks pay
  obtain ⟨lens, commit, growth⟩ := data_commit checks.valid frame res infos unique geometry
    (fun i hi => sizes _ (infos.symm ▸ List.getElem_mem hi))
  have alloc := (marshalCpiCalleeStateWith_elim marshal).2.2.2.2.1
  refine ⟨_, lens, ok, commit, growth, ?_⟩
  rw [← alloc]
  exact pay.accounts.budget

section CoreDebitContract

open LeanSVM.Verify.HandlerContract

/-- Nested classic SPL Token v1 CPI scope invoked by Core (`vault` signed via vault PDA). -/
def coreSplScope (vault mint dst : Pubkey) : Scope :=
  ⟨splTokenProgId, [⟨vault, true⟩, ⟨mint, false⟩, ⟨dst, true⟩, ⟨vault, false⟩], [vault]⟩

/-- Core PDA signing relation for Op 9 (`WithdrawInsurance`) and Op 25 (`WithdrawBuffer`). -/
def coreDebitPda (core vault : Pubkey) : Pubkey → Pubkey → Prop :=
  fun prog signer => prog = core ∧ signer = vault

/-- Functional `#232` `Contract` for Core Op 9 (`WithdrawInsurance`, `k = 0`) and Op 25
    (`WithdrawBuffer`, `k = 1`): debits `mkt` cash, debits `dex` bucket total and `vaultBalance`,
    then invokes classic SPL `Contract.splTransfer` from `vault` to `dst`. -/
def coreDebitContract (k : UInt8) (dex mkt mint vault dst : Pubkey) (db : HandlerContract.AccountDb)
    (amt : UInt64) : Contract :=
  let bkt := bucket k
  .seq (.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)])
    (.seq (.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)])
      (.invoke (coreSplScope vault mint dst) (Contract.splTransfer db vault dst amt)))

private theorem words_other (x y : Pubkey) (ws : Contract.Words) (db : HandlerContract.AccountDb) (hne : y ≠ x) :
    (Contract.words x ws).apply db y = db y := by
  induction ws generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp only [hne, ↓reduceIte]

private theorem u64_bytes_len (v : UInt64) : (u64ToLeBytes v).length = 8 := by
  simp [u64ToLeBytes]

/-- `coreDebitContract` touches only Core-owned and SPL-Token-owned accounts. -/
theorem coreDebitContract_foreign {k : UInt8} {core dex mkt mint vault dst foreignOwner : Pubkey}
    {db : HandlerContract.AccountDb} {amt : UInt64}
    (hCore : core ≠ foreignOwner) (hTok : splTokenProgId ≠ foreignOwner) :
    (coreDebitContract k dex mkt mint vault dst db amt).Foreign foreignOwner core := by
  refine ⟨⟨hCore, hCore⟩, ⟨hCore, hCore, hCore⟩, ?_⟩
  simp only [coreSplScope, Contract.splTransfer, Contract.Foreign]
  exact ⟨hTok, hTok, hTok⟩

/-- Under Core + classic SPL Token v1 preconditions, `coreDebitContract` is enabled if and only if
    `CPI.splTokenTransferV1` succeeds (`Contract.splTokenTransferV1_ok_iff_splTransfer`). -/
theorem coreDebitContract_enabled_iff_splTransfer
    {k : UInt8} {core dex mkt mint vault dst : Pubkey} {sc : Scope} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hProg : sc.program = core)
    (hWrDex : metaIsWritable sc.metas dex = true) (hWrMkt : metaIsWritable sc.metas mkt = true)
    (hWrV : metaIsWritable sc.metas vault = true) (hWrDst : metaIsWritable sc.metas dst = true)
    (hOwnDex : (db dex).owner = core) (hOwnMkt : (db mkt).owner = core)
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzMkt : (db mkt).data.size = Market.size.toNat)
    (hDM : dex ≠ mkt) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ mkt)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ mkt)
    (hKeyV : (db vault).key = vault) (hKeyDst : (db dst).key = dst)
    (hInitV : (db vault).isInitSplTokenV1) (hInitDst : (db dst).isInitSplTokenV1)
    (hMint : (db vault).splMint = (db dst).splMint) (hAuth : vault = (db vault).splOwner) :
    (coreDebitContract k dex mkt mint vault dst db amt).Enabled (coreDebitPda core vault) sc db ↔
      ∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
        (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d') := by
  let bkt := bucket k
  have hMktFit : bkt.cash.toNat + 8 ≤ (db mkt).data.size := hSzMkt.symm ▸ bkt.cashFits
  have hDexFit1 : bkt.total.toNat + 8 ≤ (db dex).data.size := hSzDex.symm ▸ bkt.totalFits
  have hEnMkt : (Contract.words mkt
      [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).Enabled
      (coreDebitPda core vault) sc db := by
    simp only [Contract.words, Contract.Enabled, hWrMkt, hProg, hOwnMkt, u64_bytes_len, hMktFit, and_self]
  have hAfterMktDex : (Contract.words mkt
      [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).apply db dex = db dex :=
    words_other mkt dex _ db hDM
  have hEnDex : (Contract.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)]).Enabled
      (coreDebitPda core vault) sc
      ((Contract.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).apply db) := by
    have hSz1 : (patch (db dex).data bkt.total.toNat
        (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt))).size = Dex.size.toNat := by
      rw [patch_size, hSzDex]
    simp only [Contract.words, Contract.Enabled, Contract.apply, hDM, ↓reduceIte,
      hWrDex, hProg, hOwnDex, u64_bytes_len, hDexFit1, hSz1,
      show Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat by decide, and_self]
  have hGrants : sc.grants (coreSplScope vault mint dst) (coreDebitPda core vault) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [coreSplScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, false_or] at hx
      rcases hx with rfl | rfl
      · exact hWrV
      · exact hWrDst
    · simp only [coreSplScope, List.mem_singleton] at hx
      exact Or.inr ⟨hProg, hx⟩
  let db2 := (Contract.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)]).apply
      ((Contract.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).apply db)
  have hDb2V : db2 vault = db vault := by
    dsimp only [db2]
    rw [words_other dex vault _ _ hV0, words_other mkt vault _ _ hV1]
  have hDb2Dst : db2 dst = db dst := by
    dsimp only [db2]
    rw [words_other dex dst _ _ hD0, words_other mkt dst _ _ hD1]
  have hWrSplV : metaIsWritable (coreSplScope vault mint dst).metas vault = true := by
    simp [coreSplScope, metaIsWritable]
  have hWrSplDst : metaIsWritable (coreSplScope vault mint dst).metas dst = true := by
    simp [coreSplScope, metaIsWritable]
  have hAuthMem : vault ∈ (coreSplScope vault mint dst).signers := by simp [coreSplScope]
  have hFitV : 64 + 8 ≤ (db vault).data.size := by
    have := hInitV.2.1
    omega
  have hFitDst : 64 + 8 ≤ (db dst).data.size := by
    have := hInitDst.2.1
    omega
  rw [Contract.splTokenTransferV1_ok_iff_splTransfer hKeyV hKeyDst hVD hInitV hInitDst hMint hAuth]
  constructor
  · intro hEn
    have hReq : decide (vault ≠ dst ∧ amt ≤ (db vault).splAmount ∧
        (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) = true := hEn.2.2.2.1
    have hP := of_decide_eq_true hReq
    exact ⟨hP.2.1, hP.2.2⟩
  · rintro ⟨hBal, hNoWrap⟩
    refine ⟨hEnMkt, hEnDex, hGrants, ?_⟩
    have hVFit : 64 + (u64ToLeBytes ((db vault).splAmount - amt)).length ≤ (db2 vault).data.size := by
      rw [hDb2V, u64_bytes_len]
      exact hFitV
    have hDFit : 64 + (u64ToLeBytes ((db dst).splAmount + amt)).length ≤ (db2 dst).data.size := by
      rw [hDb2Dst, u64_bytes_len]
      exact hFitDst
    have hVOwn : (db2 vault).owner = splTokenProgId := by
      rw [hDb2V]
      exact hInitV.1
    have hDOwn : (db2 dst).owner = splTokenProgId := by
      rw [hDb2Dst]
      exact hInitDst.1
    have hReq : decide (vault ≠ dst ∧ amt ≤ (db vault).splAmount ∧
        (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) = true :=
      decide_eq_true ⟨hVD, hBal, hNoWrap⟩
    refine ⟨hReq, ⟨hWrSplV, hVOwn, hVFit⟩, ?_⟩
    have hDstApply :
        ((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst = db2 dst := by
      simp only [Contract.apply, show dst ≠ vault from hVD.symm, ↓reduceIte]
    change metaIsWritable (coreSplScope vault mint dst).metas dst = true ∧
      (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).owner = splTokenProgId ∧
      64 + (u64ToLeBytes ((db dst).splAmount + amt)).length ≤
        (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).data.size
    rw [hDstApply]
    exact ⟨hWrSplDst, hDOwn, hDFit⟩

/-- Exact functional effects of `coreDebitContract.apply` on `mkt`, `dex`, `vault`, `dst`,
    and every untouched account. -/
theorem coreDebitContract_apply_effects
    {k : UInt8} {dex mkt mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzMkt : (db mkt).data.size = Market.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDM : dex ≠ mkt) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ mkt)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ mkt) :
    let ct := coreDebitContract k dex mkt mint vault dst db amt
    let bkt := bucket k
    byteArrayReadU64 (ct.apply db mkt).data bkt.cash.toNat =
      byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt ∧
    byteArrayReadU64 (ct.apply db dex).data bkt.total.toNat =
      byteArrayReadU64 (db dex).data bkt.total.toNat - amt ∧
    byteArrayReadU64 (ct.apply db dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt ∧
    (ct.apply db vault).splAmount = (db vault).splAmount - amt ∧
    (ct.apply db dst).splAmount = (db dst).splAmount + amt ∧
    ∀ x, x ≠ dex → x ≠ mkt → x ≠ vault → x ≠ dst → ct.apply db x = db x := by
  intro ct bkt
  have hMktEq : ct.apply db mkt =
      { db mkt with data := (patch (db mkt).data bkt.cash.toNat
          (u64ToLeBytes (byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt))) } := by
    simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
      show mkt ≠ dst from hD1.symm, show mkt ≠ vault from hV1.symm, ↓reduceIte]
    rw [words_other dex mkt _ _ hDM.symm]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rfl
  have hDexEq : ct.apply db dex =
      { db dex with data := (patch (patch (db dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))) } := by
    simp only [ct, coreDebitContract, Contract.splTransfer, Contract.words, Contract.apply,
      show dex ≠ dst from hD0.symm, show dex ≠ vault from hV0.symm, hDM, ↓reduceIte]
    rfl
  have hVaultEq : ct.apply db vault =
      { db vault with data := patch (db vault).data 64 (u64ToLeBytes ((db vault).splAmount - amt)) } := by
    simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
      show vault ≠ dst from hVD, ↓reduceIte]
    rw [words_other dex vault _ _ hV0, words_other mkt vault _ _ hV1]
  have hDstEq : ct.apply db dst =
      { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amt)) } := by
    simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
      show dst ≠ vault from hVD.symm, ↓reduceIte]
    rw [words_other dex dst _ _ hD0, words_other mkt dst _ _ hD1]
  have hMktCash : byteArrayReadU64 (ct.apply db mkt).data bkt.cash.toNat =
      byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt := by
    rw [hMktEq]
    exact Contract.byteArrayReadU64_patch_u64 (hSzMkt.symm ▸ bkt.cashFits)
  have hDexTotal : byteArrayReadU64 (ct.apply db dex).data bkt.total.toNat =
      byteArrayReadU64 (db dex).data bkt.total.toNat - amt := by
    rw [hDexEq]
    have hDisj : Dex.vaultBalanceOff.toNat + 8 ≤ bkt.total.toNat := bkt.afterVault
    have hFitT : bkt.total.toNat + 8 ≤ (patch (db dex).data bkt.total.toNat
        (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt))).size := by
      rw [patch_size, hSzDex]
      exact bkt.totalFits
    have hOuter : byteArrayReadU64
        (patch (patch (db dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))) bkt.total.toNat =
        byteArrayReadU64 (patch (db dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt))) bkt.total.toNat := by
      let ba1 := patch (db dex).data bkt.total.toNat
        (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt))
      let ba2 := patch ba1 Dex.vaultBalanceOff.toNat
        (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))
      have hByte (r : Nat) (hr : r < 8) : byteArrayRead ba2 (bkt.total.toNat + r) =
          byteArrayRead ba1 (bkt.total.toNat + r) := by
        have hlt1 : bkt.total.toNat + r < ba1.size := by
          have : ba1.size = Dex.size.toNat := by
            dsimp only [ba1]
            rw [patch_size, hSzDex]
          have := bkt.totalFits
          omega
        dsimp only [ba2]
        rw [patch_byte hlt1]
        have hLe : Dex.vaultBalanceOff.toNat ≤ bkt.total.toNat + r := by omega
        have hNone : (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))[
            bkt.total.toNat + r - Dex.vaultBalanceOff.toNat]? = none :=
          List.getElem?_eq_none (by
            rw [u64_bytes_len]
            omega)
        rw [ite_eq_left hLe, hNone, Option.getD_none]
        unfold byteArrayRead
        rw [dite_eq_left hlt1]
      change byteArrayReadU64 ba2 bkt.total.toNat = byteArrayReadU64 ba1 bkt.total.toNat
      unfold byteArrayReadU64 byteArrayReadU32
      have h0 := hByte 0 (by decide)
      have h1 := hByte 1 (by decide)
      have h2 := hByte 2 (by decide)
      have h3 := hByte 3 (by decide)
      have h4 := hByte 4 (by decide)
      have h5 := hByte 5 (by decide)
      have h6 := hByte 6 (by decide)
      have h7 := hByte 7 (by decide)
      simp only [Nat.add_zero] at h0
      simp only [Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hOuter]
    exact Contract.byteArrayReadU64_patch_u64 (hSzDex.symm ▸ bkt.totalFits)
  have hDexVb : byteArrayReadU64 (ct.apply db dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt := by
    rw [hDexEq]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [patch_size, hSzDex]
      decide)
  have hVAmt : (ct.apply db vault).splAmount = (db vault).splAmount - amt := by
    rw [hVaultEq]
    unfold ChainAcct.splAmount
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hSzV]
      decide)
  have hDAmt : (ct.apply db dst).splAmount = (db dst).splAmount + amt := by
    rw [hDstEq]
    unfold ChainAcct.splAmount
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hSzDst]
      decide)
  refine ⟨hMktCash, hDexTotal, hDexVb, hVAmt, hDAmt, ?_⟩
  intro x hxd hxm hxv hxds
  simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply, hxv, hxds, ↓reduceIte]
  rw [words_other dex x _ _ hxd, words_other mkt x _ _ hxm]

private theorem memReadBytes_get8 (m : Ptr → UInt8) (p : Ptr) (r : Nat) (hr : r < 8) :
    (memReadBytes m p 8)[r]? = some (m (p + UInt64.ofNat r)) := by
  match r, hr with
  | 0, _ => simp [memReadBytes]
  | 1, _ => simp [memReadBytes, show UInt64.ofNat 1 = 1 from rfl]
  | 2, _ => simp [memReadBytes, u64_add_assoc, show (1 : UInt64) + 1 = UInt64.ofNat 2 from rfl]
  | 3, _ => simp [memReadBytes, u64_add_assoc]
  | 4, _ => simp [memReadBytes, u64_add_assoc]
  | 5, _ => simp [memReadBytes, u64_add_assoc]
  | 6, _ => simp [memReadBytes, u64_add_assoc]
  | 7, _ => simp [memReadBytes, u64_add_assoc]

private theorem readU64_byte_eq (t : SvmState) (p : Ptr) (r : Nat) (hr : r < 8) :
    t.mem (p + UInt64.ofNat r) = (u64ToLeBytes (t.readU64 p))[r]'(by
      rw [u64_bytes_len]
      exact hr) := by
  have hb := memReadBytes_8_eq_u64ToLeBytes t.mem p
  rw [memReadU64_eq_readU64] at hb
  have hget : (memReadBytes t.mem p 8)[r]? = (u64ToLeBytes (t.readU64 p))[r]? := congrArg (fun l => l[r]?) hb
  rw [memReadBytes_get8 t.mem p r hr, List.getElem?_eq_getElem (by
    rw [u64_bytes_len]
    exact hr)] at hget
  exact Option.some.inj hget

private theorem patch_byte_u64 {ba : ByteArray} {off i : Nat} {v : UInt64}
    (hi : i < ba.size) :
    (patch ba off (u64ToLeBytes v)).data[i]'(by
      change i < (patch ba off (u64ToLeBytes v)).size
      rw [patch_size]
      exact hi) =
      if hIn : off ≤ i ∧ i < off + 8 then
        (u64ToLeBytes v)[i - off]'(by
          rw [u64_bytes_len]
          omega)
      else ba.data[i]'hi := by
  have hltP : i < (patch ba off (u64ToLeBytes v)).size := by
    rw [patch_size]
    exact hi
  have hPB : byteArrayRead (patch ba off (u64ToLeBytes v)) i =
      if off ≤ i then ((u64ToLeBytes v)[i - off]?).getD (ba[i]'hi) else ba[i]'hi := patch_byte hi
  have hLHS : byteArrayRead (patch ba off (u64ToLeBytes v)) i =
      (patch ba off (u64ToLeBytes v)).data[i]'hltP := by
    unfold byteArrayRead
    rw [dite_eq_left hltP]
    rfl
  rw [← hLHS, hPB]
  by_cases hIn : off ≤ i ∧ i < off + 8
  · have hLt : i - off < (u64ToLeBytes v).length := by
      rw [u64_bytes_len]
      omega
    rw [dite_eq_left hIn, ite_eq_left hIn.1, List.getElem?_eq_getElem hLt, Option.getD_some]
  · rw [dite_eq_right hIn]
    by_cases hLe : off ≤ i
    · have hNone : (u64ToLeBytes v)[i - off]? = none :=
        List.getElem?_eq_none (by
          rw [u64_bytes_len]
          omega)
      rw [ite_eq_left hLe, hNone, Option.getD_none]
      rfl
    · rw [ite_eq_right hLe]
      rfl

private theorem dataPtr_add_ofNat_eq {p o : UInt64} {r : Nat} (hr : r < 8) (hno : o.toNat + r < 2 ^ 64) :
    p + o + UInt64.ofNat r = p + UInt64.ofNat (o.toNat + r) := by
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hno), UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hno]

private theorem readByteArray_patch_u64_of_mem {t s : SvmState} {p : Ptr} {ba : ByteArray} {o v : UInt64}
    (hFit : o.toNat + 8 ≤ ba.size) (hNoWrap : p.toNat + ba.size ≤ 2 ^ 64)
    (hWord : t.readU64 (p + o) = v)
    (hBase : ∀ i (hi : i < ba.size), s.mem (p + UInt64.ofNat i) = ba.data[i]'hi)
    (hOut : ∀ i < ba.size, ¬ (o.toNat ≤ i ∧ i < o.toNat + 8) →
      t.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i)) :
    readByteArray t p ba.size = patch ba o.toNat (u64ToLeBytes v) := by
  apply ByteArray.ext
  apply Array.ext
  · change (readByteArray t p ba.size).size = (patch ba o.toNat (u64ToLeBytes v)).size
    rw [readByteArray_size, patch_size]
  · intro i hi1 _
    have hi : i < ba.size := by
      change i < (readByteArray t p ba.size).size at hi1
      rwa [readByteArray_size] at hi1
    simp only [readByteArray, Array.getElem_ofFn]
    rw [patch_byte_u64 hi]
    by_cases hIn : o.toNat ≤ i ∧ i < o.toNat + 8
    · rw [dite_eq_left hIn]
      have hr : i - o.toNat < 8 := by omega
      have hEqIdx : o.toNat + (i - o.toNat) = i := by omega
      have hMem := readU64_byte_eq t (p + o) (i - o.toNat) hr
      rw [hWord] at hMem
      rw [← hMem, dataPtr_add_ofNat_eq hr (by omega), hEqIdx]
    · rw [dite_eq_right hIn]
      rw [hOut i hi hIn, hBase i hi]

private theorem readByteArray_patch_two_u64_of_mem {t s : SvmState} {p : Ptr} {ba : ByteArray}
    {o1 o2 v1 v2 : UInt64}
    (hFit1 : o1.toNat + 8 ≤ ba.size) (hFit2 : o2.toNat + 8 ≤ ba.size)
    (hNoWrap : p.toNat + ba.size ≤ 2 ^ 64)
    (hW1 : t.readU64 (p + o1) = v1) (hW2 : t.readU64 (p + o2) = v2)
    (hBase : ∀ i (hi : i < ba.size), s.mem (p + UInt64.ofNat i) = ba.data[i]'hi)
    (hOut : ∀ i < ba.size, ¬ (o1.toNat ≤ i ∧ i < o1.toNat + 8) → ¬ (o2.toNat ≤ i ∧ i < o2.toNat + 8) →
      t.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i)) :
    readByteArray t p ba.size = patch (patch ba o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) := by
  apply ByteArray.ext
  apply Array.ext
  · change (readByteArray t p ba.size).size =
      (patch (patch ba o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2)).size
    rw [readByteArray_size, patch_size, patch_size]
  · intro i hi1 _
    have hi : i < ba.size := by
      change i < (readByteArray t p ba.size).size at hi1
      rwa [readByteArray_size] at hi1
    simp only [readByteArray, Array.getElem_ofFn]
    have hiP : i < (patch ba o1.toNat (u64ToLeBytes v1)).size := by
      rw [patch_size]
      exact hi
    rw [patch_byte_u64 hiP]
    by_cases hIn2 : o2.toNat ≤ i ∧ i < o2.toNat + 8
    · rw [dite_eq_left hIn2]
      have hr : i - o2.toNat < 8 := by omega
      have hEqIdx : o2.toNat + (i - o2.toNat) = i := by omega
      have hMem := readU64_byte_eq t (p + o2) (i - o2.toNat) hr
      rw [hW2] at hMem
      rw [← hMem, dataPtr_add_ofNat_eq hr (by omega), hEqIdx]
    · rw [dite_eq_right hIn2]
      rw [patch_byte_u64 hi]
      by_cases hIn1 : o1.toNat ≤ i ∧ i < o1.toNat + 8
      · rw [dite_eq_left hIn1]
        have hr : i - o1.toNat < 8 := by omega
        have hEqIdx : o1.toNat + (i - o1.toNat) = i := by omega
        have hMem := readU64_byte_eq t (p + o1) (i - o1.toNat) hr
        rw [hW1] at hMem
        rw [← hMem, dataPtr_add_ofNat_eq hr (by omega), hEqIdx]
      · rw [dite_eq_right hIn1]
        rw [hOut i hi hIn1 hIn2, hBase i hi]

private theorem slot_dataPtr_toNat {s : SvmState} {specs : List SerializedAccSpec}
    (valid : ValidSerializedInput s ACC_MEM_LO specs 9) {j : Nat}
    (hj : j < specs.length) (nd : (specs[j]'hj).isDup = false) :
    (dataPtr (accPtr ACC_MEM_LO specs j)).toNat = (accPtr ACC_MEM_LO specs j).toNat + 88 ∧
    (s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat = (specs[j]'hj).dataLen.toNat ∧
    (dataPtr (accPtr ACC_MEM_LO specs j)).toNat + (specs[j]'hj).dataLen.toNat < 2 ^ 64 := by
  have hSp := (slot_bounds valid hj nd).1
  have hSv := valid.slotsValid j hj
  simp only [ValidAccSlot, nd, Bool.false_eq_true, ↓reduceIte] at hSv
  have hL : (s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat = (specs[j]'hj).dataLen.toNat :=
    congrArg UInt64.toNat hSv.2.2.2.2.2.2.2.1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (dataPtr (accPtr ACC_MEM_LO specs j)).toNat = (accPtr ACC_MEM_LO specs j).toNat + 88 :=
    u64_add_toNat_noWrap (by
      have := hSp.2
      omega)
  refine ⟨hD, hL, ?_⟩
  have := hSp.2
  omega

private theorem disj_slot_field {s : SvmState} {specs : List SerializedAccSpec}
    (valid : ValidSerializedInput s ACC_MEM_LO specs 9) {i j : Nat}
    (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j)
    (ndi : (specs[i]'hi).isDup = false) (ndj : (specs[j]'hj).isDup = false)
    {o : UInt64} {r off : Nat}
    (hFit : o.toNat + r < (s.readU64 (accPtr ACC_MEM_LO specs i + ABI.accDataLenOffset)).toNat)
    (hOff : off < (s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat) :
    dataPtr (accPtr ACC_MEM_LO specs i) + o + UInt64.ofNat r ≠
      dataPtr (accPtr ACC_MEM_LO specs j) + UInt64.ofNat off := by
  intro hEq
  have hVal := congrArg UInt64.toNat hEq
  obtain ⟨hDI, hLI, hHiI⟩ := slot_dataPtr_toNat valid hi ndi
  obtain ⟨hDJ, hLJ, hHiJ⟩ := slot_dataPtr_toNat valid hj ndj
  have hLHS : (dataPtr (accPtr ACC_MEM_LO specs i) + o + UInt64.ofNat r).toNat =
      (accPtr ACC_MEM_LO specs i).toNat + 88 + o.toNat + r := by
    have h1 : (dataPtr (accPtr ACC_MEM_LO specs i) + o).toNat =
        (accPtr ACC_MEM_LO specs i).toNat + 88 + o.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDI]
    rw [u64_add_toNat_noWrap (by
      rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hRHS : (dataPtr (accPtr ACC_MEM_LO specs j) + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO specs j).toNat + 88 + off := by
    rw [u64_add_toNat_noWrap (by
      rw [hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hLHS, hRHS] at hVal
  rcases valid.slots_disjoint hi hj hne with hLtS | hGtS
  · have := (slot_bounds valid hi ndi).2
    omega
  · have := (slot_bounds valid hj ndj).2
    omega

private theorem disj_same_slot_byte {p o : UInt64} {n i r : Nat}
    (hNW : p.toNat + n ≤ 2 ^ 64) (hFit : o.toNat + 8 ≤ n) (hi : i < n) (hr : r < 8)
    (hOut : ¬ (o.toNat ≤ i ∧ i < o.toNat + 8)) :
    p + o + UInt64.ofNat r ≠ p + UInt64.ofNat i := by
  intro hEq
  have hVal := congrArg UInt64.toNat hEq
  have h1 : (p + o + UInt64.ofNat r).toNat = p.toNat + o.toNat + r := by
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h2 : (p + UInt64.ofNat i).toNat = p.toNat + i := by
    rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hVal
  exact hOut ⟨by omega, by omega⟩

private theorem disj_same_slot_u64 {p o1 o2 : UInt64} {n q r : Nat}
    (hNW : p.toNat + n ≤ 2 ^ 64) (hF1 : o1.toNat + 8 ≤ n) (hF2 : o2.toNat + 8 ≤ n)
    (hSep : o2.toNat + 8 ≤ o1.toNat) (hq : q < 8) (hr : r < 8) :
    p + o2 + UInt64.ofNat q ≠ p + o1 + UInt64.ofNat r := by
  intro hEq
  have hVal := congrArg UInt64.toNat hEq
  have h1 : (p + o2 + UInt64.ofNat q).toNat = p.toNat + o2.toNat + q := by
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h2 : (p + o1 + UInt64.ofNat r).toNat = p.toNat + o1.toNat + r := by
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hVal
  omega

private theorem mem_writeU64_outside_u64 (s : SvmState) (a x v : UInt64)
    (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (hNe : ∀ r < 8, a + UInt64.ofNat r ≠ x) :
    (s.writeU64 a v).mem x = s.mem x := by
  refine mem_writeU64_outside_span s a x v hNW fun hIn => ?_
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hr : x.toNat - a.toNat < 8 := by
    have := hIn.1
    have := hIn.2
    omega
  apply hNe (x.toNat - a.toNat) hr
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have := hIn.1
  omega

/-- **`#232` Core Op 9 (`WithdrawInsurance`) / Op 25 (`WithdrawBuffer`) Contract Realization:**
    Via `linked_paid_exact` and `Contract.splTokenTransferV1_ok_iff_splTransfer`, linked execution of
    `Core.dispatch` realizes `coreDebitContract` byte-for-byte on every writable callee account
    (`dex`, `mkt`, `vault`, `dst`), connects the nested SPL transfer directly to
    `CPI.splTokenTransferV1`, and protects every foreign owner outside `{pid, splTokenProgId}`
    with zero `CoreRely`. -/
theorem linked_core_debit_realizes_contract
    {resolved : List CpiAccountInfo} {dex mkt mint vault dst : Pubkey}
    {db : HandlerContract.AccountDb} {sc : Scope}
    (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views)
    (hProg : sc.program = pid)
    (hWrDex : metaIsWritable sc.metas dex = true) (hWrMkt : metaIsWritable sc.metas mkt = true)
    (hWrV : metaIsWritable sc.metas vault = true) (hWrDst : metaIsWritable sc.metas dst = true)
    (hKey0 : accKey s (accPtr ACC_MEM_LO views 0) = dex)
    (hKey1 : accKey s (accPtr ACC_MEM_LO views 1) = mkt)
    (hKey3 : accKey s (accPtr ACC_MEM_LO views 3) = dst)
    (hKey5 : accKey s (accPtr ACC_MEM_LO views 5) = vault)
    (hEncDex : readChainAcctFromSlot s dex (accPtr ACC_MEM_LO views 0) (db dex).executable = db dex)
    (hEncMkt : readChainAcctFromSlot s mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable = db mkt)
    (hEncDst : readChainAcctFromSlot s dst (accPtr ACC_MEM_LO views 3) (db dst).executable = db dst)
    (hEncV : readChainAcctFromSlot s vault (accPtr ACC_MEM_LO views 5) (db vault).executable = db vault)
    (hInitV : (db vault).isInitSplTokenV1) (hInitDst : (db dst).isInitSplTokenV1)
    (hMintEq : (db vault).splMint = (db dst).splMint) (hAuthV : vault = (db vault).splOwner)
    (hBalV : s.readU64 (calleeIx mem inv + 1) ≤ (db vault).splAmount)
    (hNoOvDst : (db dst).splAmount.toNat + (s.readU64 (calleeIx mem inv + 1)).toNat < 2 ^ 64) :
    let amt := s.readU64 (calleeIx mem inv + 1)
    let ct := coreDebitContract k dex mkt mint vault dst db amt
    ct.Enabled (coreDebitPda pid vault) sc db ∧
    (∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
      (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d')) ∧
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧
      readChainAcctFromSlot t dex (accPtr ACC_MEM_LO views 0) (db dex).executable = ct.apply db dex ∧
      readChainAcctFromSlot t mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable = ct.apply db mkt ∧
      readChainAcctFromSlot t vault (accPtr ACC_MEM_LO views 5) (db vault).executable = ct.apply db vault ∧
      readChainAcctFromSlot t dst (accPtr ACC_MEM_LO views 3) (db dst).executable = ct.apply db dst ∧
      (∀ foreignOwner, pid ≠ foreignOwner → splTokenProgId ≠ foreignOwner → ct.Foreign foreignOwner pid) := by
  intro amt ct
  obtain ⟨t, hLinked, hData, hSplFrame, hDebV, hCredDst⟩ :=
    linked_paid_exact res unique registered key safe priv marshal policy width tag checks pay
  have layout := CalleeEntry.of_marshal marshal res unique
  rw [width] at layout
  have hLt (j : Nat) (hj : j < 7) : j < (views).length := Nat.lt_of_lt_of_le hj checks.len
  have hNe (i j : Nat) (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
      accKey s (accPtr ACC_MEM_LO views i) ≠ accKey s (accPtr ACC_MEM_LO views j) :=
    layout.distinctKeys (hLt i hi) (hLt j hj) hne
  have hDM : dex ≠ mkt := hKey0 ▸ hKey1 ▸ hNe 0 1 (by decide) (by decide) (by decide)
  have hVD : vault ≠ dst := hKey5 ▸ hKey3 ▸ hNe 5 3 (by decide) (by decide) (by decide)
  have hV0 : vault ≠ dex := hKey5 ▸ hKey0 ▸ hNe 5 0 (by decide) (by decide) (by decide)
  have hV1 : vault ≠ mkt := hKey5 ▸ hKey1 ▸ hNe 5 1 (by decide) (by decide) (by decide)
  have hD0 : dst ≠ dex := hKey3 ▸ hKey0 ▸ hNe 3 0 (by decide) (by decide) (by decide)
  have hD1 : dst ≠ mkt := hKey3 ▸ hKey1 ▸ hNe 3 1 (by decide) (by decide) (by decide)
  have hProgId : readPubkey s (afterAccsPtr ACC_MEM_LO views + 8 + 9) = pid := by
    have hP := marshalCpiCalleeState_progId marshal
    rw [width] at hP
    exact hP
  have hOwnDex : (db dex).owner = pid := by
    rw [← hEncDex]
    simpa [readChainAcctFromSlot, hProgId] using checks.owned 0 (by decide)
  have hOwnMkt : (db mkt).owner = pid := by
    rw [← hEncMkt]
    simpa [readChainAcctFromSlot, hProgId] using checks.owned 1 (by decide)
  have hSzDex : (db dex).data.size = Dex.size.toNat := by
    rw [← hEncDex, readChainAcctFromSlot_size, checks.dexSize]
  have hSzMkt : (db mkt).data.size = Market.size.toNat := by
    rw [← hEncMkt, readChainAcctFromSlot_size, checks.marketSize]
  have hKeyDbV : (db vault).key = vault := by
    rw [← hEncV]
    rfl
  have hKeyDbDst : (db dst).key = dst := by
    rw [← hEncDst]
    rfl
  have hSplOk : ∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
      (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d') :=
    (Contract.splTokenTransferV1_ok_iff_splTransfer hKeyDbV hKeyDbDst hVD hInitV hInitDst hMintEq hAuthV).mpr
      ⟨hBalV, hNoOvDst⟩
  have hEn : ct.Enabled (coreDebitPda pid vault) sc db :=
    (coreDebitContract_enabled_iff_splTransfer hProg hWrDex hWrMkt hWrV hWrDst hOwnDex hOwnMkt
      hSzDex hSzMkt hDM hVD hV0 hV1 hD0 hD1 hKeyDbV hKeyDbDst hInitV hInitDst hMintEq hAuthV).mpr hSplOk
  let bkt := bucket k
  let stg := debitStaged s views bkt
  have hL0 : (s.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat = Dex.size.toNat :=
    congrArg UInt64.toNat checks.dexSize
  have hL1 : (s.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat = Market.size.toNat :=
    congrArg UInt64.toNat checks.marketSize
  have hVbFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hBaseSlot {j : Nat} {kKey : Pubkey} (hj : j < 7)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey) :
      ∀ i (hi : i < (db kKey).data.size),
        s.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat i) = (db kKey).data.data[i]'hi := by
    intro i hi
    have hSz : (db kKey).data.size = (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
      rw [← hEnc, readChainAcctFromSlot_size]
    have hB := readChainAcctFromSlot_byte s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable i (hSz ▸ hi)
    rw [hEnc] at hB
    have hGet : byteArrayRead (db kKey).data i = (db kKey).data.data[i]'hi := by
      unfold byteArrayRead
      rw [dite_eq_left hi]
      rfl
    exact hB.symm.trans hGet
  have hNoWrapSlot {j : Nat} (hj : j < 7) :
      (dataPtr (accPtr ACC_MEM_LO views j)).toNat +
        (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 := by
    obtain ⟨_, hL, hHi⟩ := slot_dataPtr_toNat checks.valid (hLt j hj) (checks.nd j hj)
    omega
  have hReadU64Slot {j : Nat} {kKey : Pubkey} (hj : j < 7)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      {o : UInt64} (hFit : o.toNat + 8 ≤ (db kKey).data.size) :
      s.readU64 (dataPtr (accPtr ACC_MEM_LO views j) + o) = byteArrayReadU64 (db kKey).data o.toNat := by
    have hNoW : (dataPtr (accPtr ACC_MEM_LO views j)).toNat + (db kKey).data.size ≤ 2 ^ 64 := by
      have hSz : (db kKey).data.size = (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
        rw [← hEnc, readChainAcctFromSlot_size]
      rw [hSz]
      exact hNoWrapSlot hj
    have hBase := hBaseSlot hj hEnc
    have hB (r : Nat) (hr : r < 8) :
        s.mem (dataPtr (accPtr ACC_MEM_LO views j) + o + UInt64.ofNat r) =
          byteArrayRead (db kKey).data (o.toNat + r) := by
      rw [dataPtr_add_ofNat_eq hr (by omega), hBase (o.toNat + r) (by omega)]
      unfold byteArrayRead
      rw [dite_eq_left (by omega : o.toNat + r < (db kKey).data.size)]
      rfl
    have h32 (d0 : Nat) (hd0 : d0 ≤ 4) :
        s.readU32 (dataPtr (accPtr ACC_MEM_LO views j) + o + UInt64.ofNat d0) =
          byteArrayReadU32 (db kKey).data (o.toNat + d0) := by
      have hR (k0 : Nat) (hk0 : k0 < 4) :
          s.mem (dataPtr (accPtr ACC_MEM_LO views j) + o + UInt64.ofNat d0 + UInt64.ofNat k0) =
            byteArrayRead (db kKey).data (o.toNat + d0 + k0) := by
        rw [UInt64.add_assoc, show UInt64.ofNat d0 + UInt64.ofNat k0 = UInt64.ofNat (d0 + k0) by
          apply UInt64.toNat_inj.mp
          rw [u64_add_toNat_noWrap (by
            rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)],
          Nat.add_assoc]
        exact hB (d0 + k0) (by omega)
      unfold SvmState.readU32 byteArrayReadU32
      have h0 := hR 0 (by decide)
      have h1 := hR 1 (by decide)
      have h2 := hR 2 (by decide)
      have h3 := hR 3 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at h0
      simp only [show UInt64.ofNat 1 = 1 from rfl] at h1
      simp only [show UInt64.ofNat 2 = 2 from rfl] at h2
      simp only [show UInt64.ofNat 3 = 3 from rfl] at h3
      rw [h0, h1, h2, h3]
    unfold SvmState.readU64 byteArrayReadU64
    have hLo := h32 0 (by decide)
    have hHi := h32 4 (by decide)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hLo
    simp only [show UInt64.ofNat 4 = 4 from rfl] at hHi
    rw [hLo, hHi]
  have hNotInBal {j q : Nat} (hj : j < 7) (hq : q < 7) (hne : j ≠ q)
      (hSzQ : s.readU64 (accPtr ACC_MEM_LO views q + ABI.accDataLenOffset) = 165)
      {off : Nat} (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      ¬ inSpan (dataPtr (accPtr ACC_MEM_LO views q) + 64) 8
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
    intro hIn
    obtain ⟨hDJ, hLJ, hHiJ⟩ := slot_dataPtr_toNat checks.valid (hLt j hj) (checks.nd j hj)
    obtain ⟨hDQ, hLQ, hHiQ⟩ := slot_dataPtr_toNat checks.valid (hLt q hq) (checks.nd q hq)
    have hQ165 : ((views)[q]'(hLt q hq)).dataLen.toNat = 165 := hLQ.symm.trans (congrArg UInt64.toNat hSzQ)
    have hX : (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO views j).toNat + 88 + off := by
      rw [u64_add_toNat_noWrap (by
        rw [hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hQ64 : (dataPtr (accPtr ACC_MEM_LO views q) + 64).toNat =
        (accPtr ACC_MEM_LO views q).toNat + 88 + 64 := by
      have h64n : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), hDQ, h64n]
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h1 := hIn.1
    have h2 := hIn.2
    rw [hQ64, hX] at h1 h2
    rcases checks.valid.slots_disjoint (hLt j hj) (hLt q hq) hne with hLtS | hGtS
    · have := (slot_bounds checks.valid (hLt j hj) (checks.nd j hj)).2
      omega
    · have := (slot_bounds checks.valid (hLt q hq) (checks.nd q hq)).2
      omega
  have hNotStackSlot {j : Nat} (hj : j < 7) {off : Nat}
      (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      ¬ (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off).toNat < STACK_MEM_HI.toNat := by
    obtain ⟨hDJ, hLJ, hHiJ⟩ := slot_dataPtr_toNat checks.valid (hLt j hj) (checks.nd j hj)
    have hSp := (slot_bounds checks.valid (hLt j hj) (checks.nd j hj)).1
    have hX : (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO views j).toNat + 88 + off := by
      rw [u64_add_toNat_noWrap (by
        rw [hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    intro hS
    have := hSp.1
    omega
  have hNW0 : (dataPtr (accPtr ACC_MEM_LO views 0)).toNat + Dex.size.toNat ≤ 2 ^ 64 := by
    rw [← hL0]
    exact hNoWrapSlot (by decide)
  have hNW1 : (dataPtr (accPtr ACC_MEM_LO views 1)).toNat + Market.size.toNat ≤ 2 ^ 64 := by
    rw [← hL1]
    exact hNoWrapSlot (by decide)
  have hNWCash : (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash).toNat + 8 ≤ 2 ^ 64 := by
    have := bkt.cashFits
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNWTot : (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total).toNat + 8 ≤ 2 ^ 64 := by
    have := bkt.totalFits
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNWVb : (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hSplAvoidOther {j : Nat} (hj : j < 7) (hne5 : j ≠ 5) (hne3 : j ≠ 3) {off : Nat}
      (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      t.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
        stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) :=
    hSplFrame _ fun h => h.elim (hNotStackSlot hj hoff) fun hW => hW.elim
      (hNotInBal hj (by decide) hne5 pay.accounts.sourceSize hoff)
      (hNotInBal hj (by decide) hne3 pay.accounts.destSize hoff)
  have hStgAvoidOther {j : Nat} (hj : j < 7) (hne0 : j ≠ 0) (hne1 : j ≠ 1) {off : Nat}
      (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
        s.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
    have hTotFit := bkt.totalFits
    have hCashFit := bkt.cashFits
    dsimp only [stg, debitStaged, subtract]
    rw [mem_writeU64_outside_u64 _ _ _ _ hNWVb fun r hr =>
          disj_slot_field checks.valid (hLt 0 (by decide)) (hLt j hj) hne0.symm
            (checks.nd 0 (by decide)) (checks.nd j hj) (by omega) hoff,
      mem_writeU64_outside_u64 _ _ _ _ hNWTot fun r hr =>
          disj_slot_field checks.valid (hLt 0 (by decide)) (hLt j hj) hne0.symm
            (checks.nd 0 (by decide)) (checks.nd j hj) (by omega) hoff,
      mem_writeU64_outside_u64 _ _ _ _ hNWCash fun r hr =>
          disj_slot_field checks.valid (hLt 1 (by decide)) (hLt j hj) hne1.symm
            (checks.nd 1 (by decide)) (checks.nd j hj) (by omega) hoff]
  -- Slot 1 (`mkt`) matches `ct.apply db mkt`.
  have hPostMkt : readChainAcctFromSlot t mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable =
      ct.apply db mkt := by
    have hHdr := data_headers checks.valid hData (hLt 1 (by decide)) (checks.nd 1 (by decide))
    have hTotFit := bkt.totalFits
    have hCashFit := bkt.cashFits
    have hMktCt : ct.apply db mkt =
        { db mkt with data := (patch (db mkt).data bkt.cash.toNat
            (u64ToLeBytes (byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt))) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
        show mkt ≠ dst from hD1.symm, show mkt ≠ vault from hV1.symm, ↓reduceIte]
      rw [words_other dex mkt _ _ hDM.symm]
      simp only [Contract.words, Contract.apply, ↓reduceIte]
      rfl
    have hWord : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) =
        byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt := by
      have hEq1 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) =
          (subtract s (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) amt).readU64
            (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        have hLim : Market.size.toNat < 2 ^ 64 := by decide
        rw [dataPtr_add_ofNat_eq hr (by omega),
          hSplAvoidOther (by decide) (by decide) (by decide) (by omega)]
        dsimp only [stg, debitStaged, subtract]
        rw [mem_writeU64_outside_u64 _ _ _ _ hNWVb fun q hq =>
              disj_slot_field checks.valid (hLt 0 (by decide)) (hLt 1 (by decide)) (by decide)
                (checks.nd 0 (by decide)) (checks.nd 1 (by decide)) (by omega) (by omega),
          mem_writeU64_outside_u64 _ _ _ _ hNWTot fun q hq =>
              disj_slot_field checks.valid (hLt 0 (by decide)) (hLt 1 (by decide)) (by decide)
                (checks.nd 0 (by decide)) (checks.nd 1 (by decide)) (by omega) (by omega)]
      rw [hEq1]
      dsimp only [subtract]
      rw [SvmState.readU64_writeU64_same,
        hReadU64Slot (by decide) hEncMkt (hSzMkt.symm ▸ bkt.cashFits)]
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views 1))
        (t.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat =
        patch (db mkt).data bkt.cash.toNat
          (u64ToLeBytes (byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)) := by
      have hSz : (s.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat = (db mkt).data.size := by
        rw [← hEncMkt, readChainAcctFromSlot_size]
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_u64_of_mem (hSzMkt.symm ▸ bkt.cashFits) (hSzMkt.symm ▸ hNW1) hWord
        (hBaseSlot (by decide) hEncMkt) ?_
      intro i hi hOut
      rw [hSplAvoidOther (by decide) (by decide) (by decide) (hSz ▸ hi)]
      dsimp only [stg, debitStaged, subtract]
      rw [mem_writeU64_outside_u64 _ _ _ _ hNWVb fun q hq =>
            disj_slot_field checks.valid (hLt 0 (by decide)) (hLt 1 (by decide)) (by decide)
              (checks.nd 0 (by decide)) (checks.nd 1 (by decide)) (by omega) (hSz ▸ hi),
        mem_writeU64_outside_u64 _ _ _ _ hNWTot fun q hq =>
            disj_slot_field checks.valid (hLt 0 (by decide)) (hLt 1 (by decide)) (by decide)
              (checks.nd 0 (by decide)) (checks.nd 1 (by decide)) (by omega) (hSz ▸ hi),
        mem_writeU64_outside_u64 _ _ _ _ hNWCash fun q hq =>
            disj_same_slot_byte (hSzMkt.symm ▸ hNW1) (hSzMkt.symm ▸ bkt.cashFits) hi hq hOut]
    rw [hMktCt]
    have hPre := hEncMkt
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views 1)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views 1)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Slot 0 (`dex`) matches `ct.apply db dex`.
  have hPostDex : readChainAcctFromSlot t dex (accPtr ACC_MEM_LO views 0) (db dex).executable =
      ct.apply db dex := by
    have hHdr := data_headers checks.valid hData (hLt 0 (by decide)) (checks.nd 0 (by decide))
    have hTotFit := bkt.totalFits
    have hCashFit := bkt.cashFits
    have hDexCt : ct.apply db dex =
        { db dex with data := (patch (patch (db dex).data bkt.total.toNat
            (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
            Dex.vaultBalanceOff.toNat
            (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.words, Contract.apply,
        show dex ≠ dst from hD0.symm, show dex ≠ vault from hV0.symm, hDM, ↓reduceIte]
      rfl
    have hS1Dex (o : UInt64) (hFo : o.toNat + 8 ≤ Dex.size.toNat) :
        (subtract s (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) amt).readU64
          (dataPtr (accPtr ACC_MEM_LO views 0) + o) =
          s.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) := by
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      have hLim : Dex.size.toNat < 2 ^ 64 := by decide
      rw [dataPtr_add_ofNat_eq hr (by omega)]
      exact mem_writeU64_outside_u64 s _ _ _ hNWCash fun q hq =>
        disj_slot_field checks.valid (hLt 1 (by decide)) (hLt 0 (by decide)) (by decide)
          (checks.nd 1 (by decide)) (checks.nd 0 (by decide)) (by omega) (by omega)
    have hEqWord (o : UInt64) (hFo : o.toNat + 8 ≤ Dex.size.toNat) :
        t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) =
          stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) := by
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      have hLim : Dex.size.toNat < 2 ^ 64 := by decide
      rw [dataPtr_add_ofNat_eq hr (by omega)]
      exact hSplAvoidOther (by decide) (by decide) (by decide) (by omega)
    have hW1 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) =
        byteArrayReadU64 (db dex).data bkt.total.toNat - amt := by
      rw [hEqWord bkt.total bkt.totalFits]
      let s1 := subtract s (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) amt
      have hStgTot : stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) =
          (subtract s1 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) amt).readU64
            (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        dsimp only [stg, debitStaged, s1]
        exact mem_writeU64_outside_u64 _ _ _ _ hNWVb fun q hq =>
          disj_same_slot_u64 hNW0 bkt.totalFits hVbFit bkt.afterVault hq hr
      rw [hStgTot, show subtract s1 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) amt =
          s1.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total)
            (s1.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) - amt) from rfl,
        SvmState.readU64_writeU64_same, hS1Dex bkt.total bkt.totalFits,
        hReadU64Slot (by decide) hEncDex (hSzDex.symm ▸ bkt.totalFits)]
    have hW2 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) =
        byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt := by
      rw [hEqWord Dex.vaultBalanceOff hVbFit]
      let s1 := subtract s (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) amt
      let s2 := subtract s1 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) amt
      have hStgEq : stg = s2.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff)
          (s2.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) - amt) := rfl
      rw [hStgEq, SvmState.readU64_writeU64_same]
      have hS2Vb : s2.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) =
          s1.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        dsimp only [s2, subtract]
        exact mem_writeU64_outside_u64 _ _ _ _ hNWTot fun q hq =>
          (disj_same_slot_u64 hNW0 bkt.totalFits hVbFit bkt.afterVault hr hq).symm
      rw [hS2Vb, hS1Dex Dex.vaultBalanceOff hVbFit,
        hReadU64Slot (by decide) hEncDex (hSzDex.symm ▸ hVbFit)]
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views 0))
        (t.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat =
        patch (patch (db dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)) := by
      have hSz : (s.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat = (db dex).data.size := by
        rw [← hEncDex, readChainAcctFromSlot_size]
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_two_u64_of_mem (hSzDex.symm ▸ bkt.totalFits)
        (hSzDex.symm ▸ hVbFit) (hSzDex.symm ▸ hNW0) hW1 hW2 (hBaseSlot (by decide) hEncDex) ?_
      intro i hi hOut1 hOut2
      rw [hSplAvoidOther (by decide) (by decide) (by decide) (hSz ▸ hi)]
      dsimp only [stg, debitStaged, subtract]
      rw [mem_writeU64_outside_u64 _ _ _ _ hNWVb fun q hq =>
            disj_same_slot_byte (hSzDex.symm ▸ hNW0) (hSzDex.symm ▸ hVbFit) hi hq hOut2,
        mem_writeU64_outside_u64 _ _ _ _ hNWTot fun q hq =>
            disj_same_slot_byte (hSzDex.symm ▸ hNW0) (hSzDex.symm ▸ bkt.totalFits) hi hq hOut1,
        mem_writeU64_outside_u64 _ _ _ _ hNWCash fun q hq =>
            disj_slot_field checks.valid (hLt 1 (by decide)) (hLt 0 (by decide)) (by decide)
              (checks.nd 1 (by decide)) (checks.nd 0 (by decide)) (by omega) (hSz ▸ hi)]
    rw [hDexCt]
    have hPre := hEncDex
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views 0)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views 0)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Helper for SPL slots (`5 = vault`, `3 = dst`).
  have hPostSpl {j other : Nat} {kKey : Pubkey} (hj : j < 7) (hoth : other < 7) (hneJ : j ≠ other)
      (hNE0 : j ≠ 0) (hNE1 : j ≠ 1) (hPair : (j = 5 ∧ other = 3) ∨ (j = 3 ∧ other = 5))
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      (hSzK : (db kKey).data.size = 165)
      (hSzO : s.readU64 (accPtr ACC_MEM_LO views other + ABI.accDataLenOffset) = 165)
      {newAmt : UInt64} (hNewBal : splBalance t (accPtr ACC_MEM_LO views j) = newAmt) :
      readChainAcctFromSlot t kKey (accPtr ACC_MEM_LO views j) (db kKey).executable =
        { db kKey with data := patch (db kKey).data 64 (u64ToLeBytes newAmt) } := by
    have hHdr := data_headers checks.valid hData (hLt j hj) (checks.nd j hj)
    have hSz : (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat = (db kKey).data.size := by
      rw [← hEnc, readChainAcctFromSlot_size]
    have hNWJ : (dataPtr (accPtr ACC_MEM_LO views j)).toNat + (db kKey).data.size ≤ 2 ^ 64 :=
      hSz ▸ hNoWrapSlot hj
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views j))
        (t.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat =
        patch (db kKey).data 64 (u64ToLeBytes newAmt) := by
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_u64_of_mem (o := 64) (hSzK.symm ▸ (by decide : (64 : UInt64).toNat + 8 ≤ 165))
        hNWJ hNewBal (hBaseSlot hj hEnc) ?_
      intro i hi hOut
      have hNotSelf : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO views j) + 64) 8
          (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat i) := by
        intro hIn
        obtain ⟨hDJ, hLJ, hHiJ⟩ := slot_dataPtr_toNat checks.valid (hLt j hj) (checks.nd j hj)
        have hX : (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat i).toNat =
            (accPtr ACC_MEM_LO views j).toNat + 88 + i := by
          rw [u64_add_toNat_noWrap (by
            rw [hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega), hDJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have h64 : (dataPtr (accPtr ACC_MEM_LO views j) + 64).toNat =
            (accPtr ACC_MEM_LO views j).toNat + 88 + 64 := by
          have h64n : (64 : UInt64).toNat = 64 := rfl
          rw [u64_add_toNat_noWrap (by omega), hDJ, h64n]
        have h64n : (64 : UInt64).toNat = 64 := rfl
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h1 := hIn.1
        have h2 := hIn.2
        rw [h64, hX] at h1 h2
        exact hOut ⟨by omega, by omega⟩
      have hNotW : ¬ transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)
          (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat i) := by
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun hW => hW.elim hNotSelf (hNotInBal hj hoth hneJ hSzO (hSz ▸ hi))
        · exact fun hW => hW.elim (hNotInBal hj hoth hneJ hSzO (hSz ▸ hi)) hNotSelf
      rw [hSplFrame _ fun h => h.elim (hNotStackSlot hj (hSz ▸ hi)) hNotW,
        hStgAvoidOther hj hNE0 hNE1 (hSz ▸ hi)]
    have hPre := hEnc
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views j)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views j)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Slot 5 (`vault`) and Slot 3 (`dst`) match `ct.apply db`.
  have hStgBal {j : Nat} {kKey : Pubkey} (hj : j < 7) (hNE0 : j ≠ 0) (hNE1 : j ≠ 1)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      (hSzK : (db kKey).data.size = 165) (hSzS : s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = 165) :
      splBalance stg (accPtr ACC_MEM_LO views j) = (db kKey).splAmount := by
    have hEqS : splBalance stg (accPtr ACC_MEM_LO views j) = splBalance s (accPtr ACC_MEM_LO views j) := by
      unfold splBalance
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      have h64r : (64 : UInt64).toNat + r < 2 ^ 64 := by
        have : (64 : UInt64).toNat = 64 := rfl
        omega
      rw [dataPtr_add_ofNat_eq hr h64r]
      exact hStgAvoidOther hj hNE0 hNE1 (by
        have h165 : (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat = 165 :=
          congrArg UInt64.toNat hSzS
        have : (64 : UInt64).toNat = 64 := rfl
        omega)
    rw [hEqS]
    exact hReadU64Slot hj hEnc (hSzK.symm ▸ (by decide : (64 : UInt64).toNat + 8 ≤ 165))
  have hPostV : readChainAcctFromSlot t vault (accPtr ACC_MEM_LO views 5) (db vault).executable =
      ct.apply db vault := by
    have hCtV : ct.apply db vault =
        { db vault with data := patch (db vault).data 64 (u64ToLeBytes ((db vault).splAmount - amt)) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply, hVD, ↓reduceIte]
      rw [words_other dex vault _ _ hV0, words_other mkt vault _ _ hV1]
    rw [hCtV]
    exact hPostSpl (by decide) (by decide) (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      hEncV hInitV.2.1 pay.accounts.destSize
      (hDebV.trans (by rw [hStgBal (by decide) (by decide) (by decide) hEncV hInitV.2.1 pay.accounts.sourceSize]))
  have hPostDst : readChainAcctFromSlot t dst (accPtr ACC_MEM_LO views 3) (db dst).executable =
      ct.apply db dst := by
    have hCtD : ct.apply db dst =
        { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amt)) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
        show dst ≠ vault from hVD.symm, ↓reduceIte]
      rw [words_other dex dst _ _ hD0, words_other mkt dst _ _ hD1]
    rw [hCtD]
    exact hPostSpl (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
      hEncDst hInitDst.2.1 pay.accounts.sourceSize
      (hCredDst.trans (by rw [hStgBal (by decide) (by decide) (by decide) hEncDst hInitDst.2.1 pay.accounts.destSize]))
  exact ⟨hEn, hSplOk, t, hLinked, hPostDex, hPostMkt, hPostV, hPostDst,
    fun _ hC hT => coreDebitContract_foreign hC hT⟩

end CoreDebitContract

end Percolator.Verify.PromiseCoreDebitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreDebitFwd."
