import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.VaultOps
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.MathAuto
namespace Percolator.Verify.TypedVaultSpecs
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open WireAuto.CpiBufAuto
open Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
/-- Wire slots for the counterparty token account, quote mint, and vault. -/
structure TransferSlots where
  counterparty : Fin 7
  mint : Fin 7
  vault : Fin 7
def vaultSlots : TransferSlots := ⟨3, 4, 5⟩
def rewardSlots : TransferSlots := ⟨5, 3, 4⟩
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
local macro "peel" h:ident " as " v:ident st:ident step:ident : tactic => `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨$v, $st, $step, $h⟩))
local macro "guard" h:ident " as " fact:ident : tactic => `(tactic| (
    replace $h := SvmPeel.bind_require_ok $h
    rcases $h:term with ⟨$fact, $h⟩))
local macro "pure_step" h:ident " with " lemma:term " as " fact:ident : tactic => `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨⟨⟩, st, step, $h⟩
    obtain ⟨$fact, hstate⟩ := ($lemma).mp step
    clear step
    subst st))
local macro "read_step" h:ident " with " lemma:term : tactic => `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    rcases $h:term with ⟨val, st, step, $h⟩
    obtain ⟨hval, hstate⟩ := ($lemma).mp step
    clear step
    subst val st))
theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔ accKey s tok = splTokenProgId ∧ s' = s := by
  simp [checkTokenProg, accKey, readPubkey, splTokenProgId, bind_ok_iff, loadU64_ok_iff,
    require_ok_iff, SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3, and_assoc]
private theorem kernel_pubkeyIsZero_ok_iff (p : Ptr) (r : Bool) (s s' : SvmState) :
    pubkeyIsZero p s = .ok r s' ↔ r = decide (readPubkey s p = Pubkey.zero) ∧ s' = s :=
  PeelFrameAuto.pubkeyIsZero_ok_iff p r s s'
/-- `Kernels.getClockSlot` and `LeanSVM.getClockSlot` agree on every successful read.
    The error code differs, and that code is irrelevant once `sysGetClock` returns 0. -/
private theorem kernel_getClock_iff (slot : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok slot s' ↔
      LeanSVM.getClockSlot s = .ok slot s' :=
  by
    unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
    simp only [bind_ok_iff, require_ok_iff, u64_add_0]
private theorem checkVault_ok {d mint vault tok : Ptr} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') :
    accKey s tok = splTokenProgId ∧ accKey s mint = (Dex.read s d).quoteMint ∧
      accKey s vault = (Dex.read s d).vaultPda ∧ s' = s := by
  unfold checkDexVaultAndMint at h
  svm_peel h
  svm_peel h
  svm_peel h
  pure_step h with kernel_checkToken_iff .. as ht
  pure_step h with requireKeyEq_ok_iff .. as hm
  obtain ⟨hv, rfl⟩ := (requireKeyEq_ok_iff ..).mp h
  exact ⟨ht, hm, hv, rfl⟩
/-- `LeanSVM.Verify.checkOwnedMagic` reads only memory and returns the start state. -/
private theorem verify_checkOwnedMagic_ok_iff (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (err : UInt64) (s s' : SvmState) : checkOwnedMagic acc progId exactLen magic err s = .ok () s' ↔
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧ s.readU32 (AccountView.dataPtr acc) = magic ∧ s' = s := by
  have key (u : Unit) (t : SvmState) :
      requireKeyEq acc.ownerPtr progId Err.illegalOwner s = .ok u t ↔
        readPubkey s acc.ownerPtr = readPubkey s progId ∧ t = s := by
    cases u
    exact requireKeyEq_ok_iff ..
  simp [checkOwnedMagic, checkOwned, checkMagic, bind_ok_iff, AccountView.dataLen,
    AccountView.readDataU32, AccountView.dataPtr, rawLoadU64_ok_iff, rawLoadU32_ok_iff, require_ok_iff, key, and_assoc]
private theorem signer_here {b : Slots c metas signers ix pid} {i : Fin 7}
    {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : checkSigner (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) : b.key i ∈ signers ∧ s = b.sPreCpi hCpi := by
  unfold checkSigner at h
  rcases (requireSigner_ok_iff ..).mp h with ⟨hne, rfl⟩
  have hpre : checkSigner (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
    unfold checkSigner
    exact (requireSigner_ok_iff ..).mpr ⟨hne, rfl⟩
  exact ⟨(b.lift_checkSigner nd hpre).1, rfl⟩
private theorem writable_here {b : Slots c metas signers ix pid} {i : Fin 7}
    {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : checkWritable (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) :
    metaIsWritable metas (b.key i) = true ∧ s = b.sPreCpi hCpi := by
  unfold checkWritable at h
  rcases (requireWritable_ok_iff ..).mp h with ⟨hne, rfl⟩
  have hpre : checkWritable (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
    unfold checkWritable
    exact (requireWritable_ok_iff ..).mpr ⟨hne, rfl⟩
  exact ⟨(b.lift_checkWritable nd hpre).1, rfl⟩
private theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
  refine (b.sPreCpi_readU64 hCpi _).trans ?_
  have hr : readIxU64 ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ 1 Err.invalidInstructionData b.sPre =
      .ok (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)) b.sPre := by
    unfold readIxU64
    rw [bind_ok_iff]
    exact ⟨(), b.sPre, (require_ok_iff ..).mpr ⟨by exact decide_eq_true h, rfl⟩, (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩⟩
  exact (readIxU64_pre b (off := 1) (by decide) hr).2.2
private theorem acct_eq {b : Slots c metas signers ix pid} {i : Fin 7} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := by
  unfold TxSlotBundle.acct Chain.acctOrEmpty
  rw [ha]
private theorem codec_pre {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i : Fin 7} {a : ChainAcct}
    (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ a.data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  apply codec.readBytes_eq hv
  intro j hj
  have hi := b.slot_info nd
  change _ = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat j)
  rw [← acct_eq ha]
  exact (hi.2.2.2.2.2.2.2.2.2 j (by
    rw [acct_eq ha]
    omega)).symm
private theorem keep_read {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} {dirty : List Nat} (hf : MemStackOr s t (b.inDirtySlots dirty))
    (hc : i.val ∉ dirty) (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  apply codec.read_local hv
  have hi := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hi
  have hn : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact fun x hx => (b.slot_unchanged_of_memStackOr hf nd hc).2 x
    (by
      unfold inSpan at hx ⊢
      rw [hn]
      omega)
private theorem keep_after_write {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i j : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (b.inDirtyDataSlots [j.val]))
    (hne : i ≠ j) (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  keep_read codec b nd (hf.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h)
    (fun h => hne (Fin.ext (List.mem_singleton.mp h))) hv hs
private theorem widen_data (b : Slots c metas signers ix pid)
    {s t : SvmState} {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs))
    (hs : ∀ n ∈ xs, n ∈ ys) : MemStackOr s t (b.inDirtyDataSlots ys) :=
  h.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, hs _ hi, hn, hx⟩
/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size
private theorem peel_vault_prefix {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f)
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi hB
  obtain ⟨parsed, mid, hp, next⟩ := (bind_ok_iff ..).mp run
  have parse : (Input.parseStrict7 ACC_MEM_LO err >>= fun a => pure a)
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok parsed mid :=
    (bind_ok_iff ..).mpr ⟨parsed, mid, hp, rfl⟩
  svm_peel_prefix parse with valid
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp parse
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, next⟩

private theorem agree_between (b : Slots c metas signers ix pid) {s t : SvmState}
    {dirty : List Nat} (hf : MemStackOr s t (b.inDirtyDataSlots dirty))
    {i : Fin 7} (nd : b.nonDup i = true) (hc : i.val ∉ dirty) {n : Nat} (hn : n ≤ 88 + (b.acct i).data.size) :
    ∀ x, inSpanNat (b.slotPtr i.val) n x → t.mem x = s.mem x := by
  have hi := b.slot_info nd
  have hlen : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro x hx
  exact ((b.slot_unchanged_of_memStackOr
    (hf.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h) nd hc).1 x
    (by
      unfold inSpanNat at hx
      unfold inSpan
      rw [hlen]
      omega)).symm
private theorem span_add (b n : UInt64) (h : b.toNat + n.toNat < 2 ^ 64) :
    (b + n).toNat = b.toNat + n.toNat := u64_add_toNat_noWrap h
private abbrev AccountFrame (b : Slots c metas signers ix pid) (dirty : List Nat) (s t : SvmState) :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots dirty x → t.mem x = s.mem x
private theorem AccountFrame.ofWrites {b : Slots c metas signers ix pid} {dirty : List Nat}
    {s t : SvmState} (h : MemStackOr s t (b.inDirtyDataSlots dirty)) : AccountFrame b dirty s t :=
  fun x hx hn => h x (fun he => he.elim (fun hs => by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega) hn)
/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  distinctTokenAccounts : b.key slots.counterparty ≠ b.key slots.vault
/-- Record updates and token balances, read back from the successful transaction. -/
structure VaultPost {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  dex : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  state : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  conservation : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  debit : ∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a.splAmount = (b.acct src).splAmount - amount
  credit : ∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a.splAmount = (b.acct dst).splAmount + amount
  untouched : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
    c.accts k = some a → (commitTx c metas signers post).accts k = some a
private structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) where
  acct : ChainAcct
  present : c.accts (b.key i) = some acct
  fits : sz.toNat ≤ acct.data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true
private theorem StateSlot.fitsPre {b : Slots c metas signers ix pid} {i : Fin 7} {sz : UInt64}
    (h : StateSlot b i sz) : sz.toNat ≤ (b.acct i).data.size := by
      rw [acct_eq h.present]
      exact h.fits
private theorem accKey_cpi (b : Slots c metas signers ix pid) (p : AccountView) :
    accKey (b.sPreCpi hCpi) p = accKey b.sPre p :=
  b.sPreCpi_readPubkey hCpi _
/-- Typed reads never see the CPI handler (stated for a generic state so `rfl` stays cheap). -/
private theorem dex_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Dex.read { s with cpiHandler := h } p = Dex.read s p := rfl
private theorem header_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    PortfolioHeader.read { s with cpiHandler := h } p = PortfolioHeader.read s p := rfl
private theorem market_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Market.read { s with cpiHandler := h } p = Market.read s p := rfl
private theorem leg_withCpi (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    Leg.read { s with cpiHandler := h } p = Leg.read s p := rfl
private theorem cpi_leg (b : Slots c metas signers ix pid) (p : Ptr) :
    Leg.read (b.sPreCpi hCpi) p = Leg.read b.sPre p := leg_withCpi b.sPre hCpi p
private theorem cpi_dex (b : Slots c metas signers ix pid) (p : Ptr) :
    Dex.read (b.sPreCpi hCpi) p = Dex.read b.sPre p := dex_withCpi b.sPre hCpi p
private theorem cpi_header (b : Slots c metas signers ix pid) (p : Ptr) :
    PortfolioHeader.read (b.sPreCpi hCpi) p = PortfolioHeader.read b.sPre p :=
  header_withCpi b.sPre hCpi p
private theorem cpi_market (b : Slots c metas signers ix pid) (p : Ptr) :
    Market.read (b.sPreCpi hCpi) p = Market.read b.sPre p := market_withCpi b.sPre hCpi p
private theorem key_of_pre_field {α : Type} {b : Slots c metas signers ix pid} {i : Fin 7}
    {before after : α} (field : α → Pubkey) (nd : b.nonDup i = true) (same : before = after)
    (h : accKey (b.sPreCpi hCpi) (b.slotPtr i.val) = field before) : field after = b.key i :=
  ((accKey_cpi b _).symm.trans (h.trans (congrArg field same))).symm.trans (b.lift_read_keyPtr nd)
private theorem authorization {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (slots : TransferSlots) (hs : b.key 2 ∈ signers) (ht : accKey b.sPre (b.slotPtr 6) = splTokenProgId)
    (hm : accKey b.sPre (b.slotPtr slots.mint.val) = (Dex.read b.sPre (b.dataPtr 0)).quoteMint)
    (hv : accKey b.sPre (b.slotPtr slots.vault.val) = (Dex.read b.sPre (b.dataPtr 0)).vaultPda)
    (hne : slots.counterparty ≠ slots.vault) : Authorization b slots :=
  ⟨hs, (b.lift_read_keyPtr (nd 6)).symm.trans ht, (b.lift_read_keyPtr (nd slots.mint)).symm.trans hm,
    (b.lift_read_keyPtr (nd slots.vault)).symm.trans hv, b.key_ne hne (nd slots.counterparty) (nd slots.vault)⟩
private theorem field_frame {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (d : StateSlot b i sz) (nd : b.nonDup i = true) {s t : SvmState} (fit : off.toNat + 8 ≤ sz.toNat)
    (h : StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) : MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  b.dirty_of_fieldWrite nd (by simp) d.span d.fitsPre fit h
private theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs)) (g : MemStackOr t u (b.inDirtyDataSlots ys)) :
    MemStackOr s u (b.inDirtyDataSlots (xs ++ ys)) :=
  (widen_data b h fun _ => List.mem_append_left _).trans_same
    (widen_data b g fun _ => List.mem_append_right _)
local macro "check_flags" h:ident _b:ident nd:ident " as " sig:ident wd:ident wa:ident : tactic => `(tactic| (
    peel $h as ignored _st hsign
    cases ignored
    obtain ⟨$sig, hstate⟩ := signer_here ($nd 2) hsign
    subst _st
    peel $h as ignored _st hw0
    cases ignored
    obtain ⟨$wd, hstate⟩ := writable_here ($nd 0) hw0
    subst _st
    peel $h as ignored _st hw1
    cases ignored
    obtain ⟨$wa, hstate⟩ := writable_here ($nd 1) hw1
    subst _st))
local macro "check_transfer" h:ident b:ident nd:ident sig:ident sl:term " as " ha:ident : tactic => `(tactic| (
    peel $h as ignored _st hv
    cases ignored
    obtain ⟨ht, hm, hVault, hstate⟩ := checkVault_ok hv
    subst _st
    let $ha := authorization (b := $b) $nd $sl $sig ((accKey_cpi $b _).symm.trans ht)
      ((accKey_cpi $b _).symm.trans (hm.trans (congrArg Dex.quoteMint (cpi_dex $b _))))
      ((accKey_cpi $b _).symm.trans (hVault.trans (congrArg Dex.vaultPda (cpi_dex $b _)))) (by decide)
    pure_step $h with requireKeyNe_ok_iff .. as _hne))
local macro "write_add" h:ident "(" nd:term ")" d:ident lemma:term " as " eq:ident nowrap:ident frame:ident : tactic =>
  `(tactic| (
    peel $h as r t hw
    obtain ⟨$eq, _, _, $nowrap, hw⟩ := ($lemma) _ _ r _ t (StateSlot.span $d) hw
    have $frame := field_frame $d $nd (by decide) hw))
set_option hygiene false in
local macro "conserves_update " lift:ident : tactic => `(tactic| (
    unfold Conserves at h ⊢
    dsimp only
    rw [$lift hd, $lift hv]
    omega))
private theorem add_totalCapital_conserves (d : Dex) (a : UInt64)
    (hd : d.totalCapital.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64) (h : Conserves d) :
    Conserves {d with totalCapital := d.totalCapital + a, vaultBalance := d.vaultBalance + a} := by
  conserves_update u64_add_toNat_noWrap
private theorem add_totalInsurance_conserves (d : Dex) (a : UInt64)
    (hd : d.totalInsurance.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64) (h : Conserves d) :
    Conserves {d with totalInsurance := d.totalInsurance + a, vaultBalance := d.vaultBalance + a} := by
  conserves_update u64_add_toNat_noWrap
private theorem add_totalBuffer_conserves (d : Dex) (a : UInt64)
    (hd : d.totalBuffer.toNat + a.toNat < 2 ^ 64) (hv : d.vaultBalance.toNat + a.toNat < 2 ^ 64) (h : Conserves d) :
    Conserves {d with totalBuffer := d.totalBuffer + a, vaultBalance := d.vaultBalance + a} := by
  conserves_update u64_add_toNat_noWrap
private theorem sub_totalInsurance_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalInsurance.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat) (h : Conserves d) :
    Conserves {d with totalInsurance := d.totalInsurance - a, vaultBalance := d.vaultBalance - a} := by
  conserves_update u64_sub_toNat_noWrap
private theorem sub_totalBuffer_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalBuffer.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat) (h : Conserves d) :
    Conserves {d with totalBuffer := d.totalBuffer - a, vaultBalance := d.vaultBalance - a} := by
  conserves_update u64_sub_toNat_noWrap
private theorem sub_totalRewards_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalRewards.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat) (h : Conserves d) :
    Conserves {d with totalRewards := d.totalRewards - a, vaultBalance := d.vaultBalance - a} := by
  conserves_update u64_sub_toNat_noWrap
private theorem sub_totalCapital_conserves (d : Dex) (a : UInt64)
    (hd : a.toNat ≤ d.totalCapital.toNat) (hv : a.toNat ≤ d.vaultBalance.toNat) (h : Conserves d) :
    Conserves {d with totalCapital := d.totalCapital - a, vaultBalance := d.vaultBalance - a} := by
  conserves_update u64_sub_toNat_noWrap
/-- Account bytes of `serializeTx` and `serializeTxWithCpi` are the same state. -/
private theorem preCpi_frame (b : Slots c metas signers ix pid) :
    MemStackOr b.sPre (b.sPreCpi hCpi) (b.inDirtyDataSlots []) :=
  fun _ _ => rfl
private theorem stack_lower {s : SvmState} (h : s.stackSp = STACK_MEM_HI) : 449 ≤ s.stackSp.toNat := by
  rw [h]
  decide
local macro "read_authority" h:ident " as " nonzero:ident keyEq:ident : tactic => `(tactic| (
    read_step $h with kernel_pubkeyIsZero_ok_iff ..
    guard $h as hNonzero
    have $nonzero := of_decide_eq_false ((Bool.not_eq_true' _).mp hNonzero)
    pure_step $h with requireKeyEq_ok_iff .. as $keyEq))
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  cpi : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, rfl, rfl, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, g.cpi.trans h.cpi, g.caller.trans h.caller,
    fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
private theorem mathFrame {s t : SvmState} (hlo : 8 ≤ s.stackSp.toNat)
    (hs : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)
    (hc : t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId)
    (hm : ∀ x : Ptr, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) : FreshFrame 8 s t :=
  ⟨by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold StackStep
    rcases hs with hs | hs
    · rw [hs]
      exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    · rw [hs, u64_sub_toNat_noWrap (by omega), h8]
      exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩, hc.1, hc.2, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
private theorem ceilFrame {a b d r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b d s = .ok r t) : FreshFrame 8 s t := by
  obtain ⟨_, _, hs, hm⟩ := Math.mulDiv64Ceil_ok_spec a b d r s t lo h
  exact mathFrame lo hs
    ⟨SvmCpiPres.mdc _ _ _ _ _ _ h, SvmMetaPres.callerProgramId (SvmMetaPres.mdc _ _ _) h⟩ hm
private theorem marginReq_frame {a b r v : UInt64} {s t : SvmState} (lo : 16 ≤ s.stackSp.toNat)
    (h : (mulDiv64Ceil a b POS_SCALE >>= fun n => mulDiv64Ceil n r BPS_DEN) s = .ok v t) : FreshFrame 16 s t := by
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp h
  have f := ceilFrame (by omega) h1
  have := f.stack.1
  exact f.trans (ceilFrame (by omega) h2)
private theorem marginAdl_frame {eff oi raw price bps floor result : UInt64} {s t : SvmState}
    (lo : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor eff oi raw price bps floor s = .ok result t) : FreshFrame 16 s t := by
  unfold computeMarginWithAdlFloor computeMarginReq at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    rcases h with ⟨_, hs⟩
    subst t
    exact FreshFrame.refl s _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    peel h as margin mid hm
    peel h as added mid2 hadd
    obtain ⟨_, hmid⟩ := (pure_ok_iff ..).mp h
    subst t
    obtain ⟨_, _, hEq⟩ := checkedAdd64_lift hadd
    subst mid2
    exact marginReq_frame lo hm
private theorem effQtyCeil_frame {rawB oi raw eff : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (h : effQtyCeil rawB oi raw s = .ok eff t) : FreshFrame 8 s t := by
  unfold effQtyCeil at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact FreshFrame.refl _ _
  · split at h
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact FreshFrame.refl _ _
    · exact ceilFrame lo h
/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (hlo : 40 ≤ s.stackSp.toNat)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  unfold verifyLegFreshAgainstMkt at h
  unfold Market.get_magic Leg.get_side Leg.get_entryK Leg.get_bankruptMark
    Market.get_lastOracleSlot Leg.get_postOracle Leg.get_rawBasis Market.get_markPrice
    Market.get_mmBps Market.get_minMm Leg.get_cachedMm Market.get_imBps Leg.get_cachedIm at h
  pure_step h with requireKeyEq_ok_iff .. as howner
  unfold AccountView.dataLen at h
  read_step h with rawLoadU64_ok_iff ..
  guard h as hsize
  replace h := KernelSpecs.bind_loadU32_ok h
  guard h as hmagic
  repeat' first | replace h := bind_loadU8_ok h | replace h := SvmPeel.bind_loadU64_ok h
  simp only [Bool.or_true, ↓reduceIte] at h
  guard h as hbank
  guard h as hk
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := bind_loadU8_ok h
  guard h as horacle
  repeat' replace h := SvmPeel.bind_loadU64_ok h
  peel h as eff s1 hm
  peel h as margin s2 hmargin
  replace h := SvmPeel.bind_loadU64_ok h
  guard h as hcm
  peel h as marginIm s3 hmarginIm
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp h
  have f1 := effQtyCeil_frame (by omega) hm
  have f2 := marginAdl_frame (by
    have := f1.stack.1
    omega) hmargin
  have f3 := marginAdl_frame (by
    have := (f1.trans f2).stack.1
    omega) hmarginIm
  refine ⟨(f1.trans f2).trans f3, howner, beq_iff_eq.mp hsize, ?_⟩
  refine ⟨beq_iff_eq.mp hmagic, beq_iff_eq.mp hbank, ?_, ?_⟩
  · have hside : s.readU8 (lp + LegOff.side) = (Leg.read s lp).side := rfl
    rw [hside] at hk
    by_cases hs : ((Leg.read s lp).side == SIDE_LONG) = true
    · simp only [hs, ↓reduceIte] at hk ⊢
      exact beq_iff_eq.mp hk
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact beq_iff_eq.mp hk
  · exact ((Bool.or_eq_true _ _).mp horacle).imp bne_iff_ne.mp beq_iff_eq.mp
private structure TrailContext (s : SvmState) (ctx pidPtr start count : Ptr) : Prop where
  owner : s.readU64 (ctx + 0) = pidPtr
  noArray : s.readU64 (ctx + 16) = 0
  start : s.readU64 (ctx + 24) = start
  count : s.readU64 (ctx + 32) = count
private theorem read_above {s t : SvmState} {n : Nat} (f : FreshFrame n s t)
    {p : Ptr} (lo : s.stackSp.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hi fun x hx => f.above x (Nat.le_trans lo hx.1)
private theorem TrailContext.keep {s t : SvmState} {ctx p start count : Ptr} {n : Nat}
    (h : TrailContext s ctx p start count) (f : FreshFrame n s t)
    (lo : s.stackSp.toNat ≤ ctx.toNat) (hi : ctx.toNat + 40 < 2 ^ 64) : TrailContext t ctx p start count := by
  have read (o : Ptr) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := span_add ctx o (by omega)
    apply read_above f
    all_goals
      rw [ha]
      omega
  exact ⟨(read 0 (by decide)).trans h.owner, (read 16 (by decide)).trans h.noArray,
    (read 24 (by decide)).trans h.start, (read 32 (by decide)).trans h.count⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx pidPtr start count cur : Ptr} {s t : SvmState}
    (hc : TrailContext s ctx pidPtr start count) (lo : 40 ≤ s.stackSp.toNat)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp pidPtr start count cur := by
  unfold verifyLegMktFresh at h
  unfold FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at h
  svm_peel_all h
  rw [hc.noArray, hc.start, hc.count, hc.owner] at h
  simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte] at h
  read_step h with pure_ok_iff ..
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    peel h as m sm hfind
    guard h as hnon
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, found⟩ := TypedTradeAndLiqSpecs.findMktInTrailLoop_readback hfind
    obtain ⟨hk, hnd⟩ := found hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg lo h
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    read_step h with pure_ok_iff ..
    guard h as hfalse
    cases hfalse
private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have hv := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hj
  apply Leg.read_eq_of_mem_agree hv
  intro x hx
  exact (h.above x (Nat.le_trans sp (Nat.le_trans hv.1 hx.1))).symm
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem all_fresh {f ctx pidPtr start count cur i : Ptr} {s t : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hc : TrailContext s ctx pidPtr start count)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame ((MAX_LEGS.toNat - i.toNat) * 40) s t ∧ SiblingsFresh s f pidPtr start count cur i := by
  let Result (j : Ptr) (u v : SvmState) :=
    FreshFrame ((MAX_LEGS.toNat - j.toNat) * 40) u v ∧ SiblingsFresh u f pidPtr start count cur j
  refine LoopAuto.u64_loop_ind (n := MAX_LEGS) (go := fun j (_ : Unit) => checkAllLegsFreshLoop f ctx cur j true)
    (Inv := fun j _ u =>
      TrailContext u ctx pidPtr start count ∧ (MAX_LEGS.toNat - j.toNat) * 40 ≤ u.stackSp.toNat ∧
      u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ u.stackSp.toNat ≤ ctx.toNat ∧ (∀ v, Result j u v → Result i s v))
    (Post := fun _ v => Result i s v) ?_ ?_ (a := ()) ⟨hc, lo, top, ctxTop, fun _ => id⟩ h
  · intro j _ u r v hend hInv h
    cases r
    rw [checkAllLegsFreshLoop, dite_eq_left hend] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact hInv.2.2.2.2 _ ⟨FreshFrame.refl _ _, fun k hkj hlt =>
      (by u64_arith : False).elim⟩
  · intro i _ s r v hil hInv h
    cases r
    obtain ⟨hc, lo, top, ctxTop, finish⟩ := hInv
    have hin := UInt64.lt_iff_toNat_lt.mp hil
    have hnext := LoopAuto.idx_succ_toNat hil
    have hend : ¬ i ≥ MAX_LEGS := fun h => (Nat.not_le_of_gt hin) (UInt64.le_iff_toNat_le.mp h)
    rw [checkAllLegsFreshLoop, dite_eq_right hend] at h
    unfold Leg.get_active Leg.get_side Leg.get_lastRefreshSlot Leg.get_bankruptMark
      Leg.get_lockedMm Leg.get_cachedMm at h
    let l := Leg.read s (legPtrAt f i)
    let openLeg := l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT
    have one : ∃ mid, FreshFrame 40 s mid ∧
        (openLeg → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧
          TrailLeg s (legPtrAt f i) pidPtr start count cur) ∧
        checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () v := by
      replace h := bind_loadU8_ok h
      have hact : s.readU8 (legPtrAt f i + LegOff.active) = l.active := rfl
      rw [hact] at h
      by_cases ha : l.active = 0
      · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨s, FreshFrame.refl s _, fun hl => (hl.1 ha).elim, h⟩
      · simp only [bne_iff_ne.mpr ha, ↓reduceIte] at h
        replace h := bind_loadU8_ok h
        have hside : s.readU8 (legPtrAt f i + LegOff.side) = l.side := rfl
        rw [hside] at h
        by_cases hs : l.side = SIDE_FLAT
        · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨s, FreshFrame.refl s _, fun hl => (hl.2 hs).elim, h⟩
        · simp only [bne_iff_ne.mpr hs, bne_iff_ne.mpr hc0, ↓reduceIte] at h
          replace h := SvmPeel.bind_loadU64_ok h
          guard h as hslot
          replace h := bind_loadU8_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          guard h as hlock
          peel h as ignored mid hcheck
          cases ignored
          have ⟨f1, ht⟩ := trail_leg hc (by omega) hcheck
          obtain ⟨hb, hl⟩ := Bool.and_eq_true_iff.mp hlock
          exact ⟨mid, f1, fun _ => ⟨beq_iff_eq.mp hslot, beq_iff_eq.mp hb, of_decide_eq_true hl, ht⟩, h⟩
    obtain ⟨mid, frame, here, next⟩ := one
    have remaining : 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = (MAX_LEGS.toNat - i.toNat) * 40 := by
      omega
    refine Or.inr ⟨(), mid,
      ⟨hc.keep frame ctxTop hi, ?_, Nat.le_trans frame.stack.2 top, Nat.le_trans frame.stack.2 ctxTop, ?_⟩, next⟩
    · have := frame.stack.1
      omega
    · rintro v ⟨tailFrame, tail⟩
      apply finish v
      refine ⟨remaining ▸ frame.trans tailFrame, ?_⟩
      intro j hji hjl
      dsimp only
      intro ha hs
      by_cases he : j = i
      · subst j
        obtain ⟨hr, hb, hl, ht⟩ := here ⟨ha, hs⟩
        exact ⟨hr, hb, hl, s, rfl, fun _ _ => rfl, ht⟩
      · have hjn := UInt64.le_iff_toNat_le.mp hji
        have hne : i.toNat ≠ j.toNat := fun e => he (UInt64.toNat_inj.mp e).symm
        have hsucc : i + 1 ≤ j := UInt64.le_iff_toNat_le.mpr (by omega)
        have heq := leg_kept hf (UInt64.lt_iff_toNat_lt.mp hjl) top frame
        obtain ⟨hr, hb, hl, checked, hread, hmem, htrail⟩ := tail j hsucc hjl (heq.symm ▸ ha) (heq.symm ▸ hs)
        rw [heq] at hr hb hl hread
        exact ⟨hr, hb, hl, checked, hread, fun x hx => (hmem x hx).trans
          (frame.above x (Nat.le_trans top (Nat.le_trans (by decide) hx))), htrail⟩
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
private theorem contextWords (s : SvmState) (pidPtr start count : Ptr) :
    TrailContext (contextState s pidPtr start count) contextPtr pidPtr start count := by
  constructor
  all_goals
    dsimp only [contextState]
    simp (disch := first | decide | svm_disj) only [readU64_writeU64_same', readU64_writeU64_disjoint_span]
private theorem contextMemory (s : SvmState) (pidPtr start count : Ptr) (x : Ptr)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (contextState s pidPtr start count).mem x = s.mem x := by
  have keep {st : SvmState} (o v : Ptr) (h : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
      (st.writeU64 (contextPtr + o) v).mem x = st.mem x :=
    stackOnly_preserves_accMem (stackOnly_writeU64 v h) hx
  simp (disch := decide) only [contextState, keep]
private theorem clock_context_frame {s0 s : SvmState} {slot : UInt64} (hSp : s0.stackSp = STACK_MEM_HI)
    (hClk : Percolator.Core.Kernels.getClockSlot s0 = .ok slot s) (p start count : Ptr) :
    FreshFrame 80 s0 (contextState s p start count) := by
  have h := (kernel_getClock_iff ..).mp hClk
  have room : 40 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s0.stackSp - 40 ≠ 0 := by
    rw [hSp]
    decide
  have sp : StackStep s0 (contextState s p start count) 80 := by
    change s0.stackSp.toNat - 80 ≤ contextPtr.toNat ∧ contextPtr.toNat ≤ s0.stackSp.toNat
    rw [hSp]
    decide
  have caller : s.callerProgramId = s0.callerProgramId := SvmMetaPres.getClockSlot.callerProgramId h
  refine ⟨sp, SvmCpiPres.getClockSlot _ _ s h, caller, ?_⟩
  intro x hx
  have above := hSp ▸ hx
  exact (contextMemory s p start count x above).trans
    (WritesWithin.getClockSlot_stack_frame _ _ _ room.1 room.2.1 room.2.2 h x (Nat.not_lt.mpr above))
private theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (b.inDirtyDataSlots [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  stackOnly_preserves_readStruct codec (h.weaken fun _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi) hv
/-! ## General (native / delegated / any-state) SPL transfer layer -/
private theorem slot_data_base (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
  have hEnd := (b.slot_info nd).2.1
  exact dataPtr_toNat_of_lt (by omega)
svm_struct VaultTokenFields where
  | mint : pubkey @ 0
  | wallet : pubkey @ 32
  | amount : u64 @ 64
  | delegateOpt : u32 @ 72
  | state : u8 @ 108

private theorem token_readback (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) (size : (b.acct i).data.size = 165) {s : SvmState} {data : ByteArray}
    (agree : ∀ off : Nat, off < 165 → byteArrayRead data off = s.mem (b.dataPtr i.val + UInt64.ofNat off)) :
    VaultTokenFields.readBytes data = VaultTokenFields.read s (b.dataPtr i.val) :=
  (svm_codec VaultTokenFields : TypedStructCodec VaultTokenFields).readBytes_eq
    ((b.slot_spanValid nd).1.mono (by
      rw [size]
      decide)) fun off h => agree off (by
      have hSize : VaultTokenFields.size.toNat = 109 := rfl
      change off < VaultTokenFields.size.toNat at h
      omega)

private theorem token_byte_in_slot (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {off : Nat} (h : off < 165) : inSpanNat (b.slotPtr i.val) 253 (b.dataPtr i.val + UInt64.ofNat off) := by
  have hBase := slot_data_base b nd
  have hEnd := (b.slot_info nd).2.1
  have hpad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat
  rw [u64_add_ofNat_toNat_noWrap (by omega), hBase]
  omega

/-- Model-free token effect of a successful `TransferChecked` between two serialized slots. -/
private structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  step : AccountFrameAuto.StepFrame (AgaveAuto.transferWrites (b.slotPtr src.val) (b.slotPtr dst.val)) 448 s t
  stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  funded : amount.toNat ≤ (b.acct src).splAmount.toNat
  noOverflow : (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  debit : splBalance t (b.slotPtr src.val) = (b.acct src).splAmount - amount
  credit : splBalance t (b.slotPtr dst.val) = (b.acct dst).splAmount + amount
  srcMint : splMint t (b.slotPtr src.val) = b.key mint
  dstMint : splMint t (b.slotPtr dst.val) = b.key mint
  srcOwnerKeep : splOwner t (b.slotPtr src.val) = (b.acct src).splOwner
  dstOwnerKeep : splOwner t (b.slotPtr dst.val) = (b.acct dst).splOwner
  srcStateT : splState t (b.slotPtr src.val) = 1
  dstStateT : splState t (b.slotPtr dst.val) = 1
  srcDel : (b.acct src).splDelegateOpt = 0 → t.readU32 (b.dataPtr src.val + 72) = 0
  dstDel : t.readU32 (b.dataPtr dst.val + 72) = (b.acct dst).splDelegateOpt
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1
private theorem TokenEffectGen.frame {b : Slots c metas signers ix pid} {src dst mint auth : Fin 7}
    {amount : UInt64} {s t : SvmState} (eff : TokenEffectGen b src dst mint auth amount s t)
    (x : Ptr) (hlo : ACC_MEM_LO.toNat ≤ x.toNat)
    (clean : ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) : t.mem x = s.mem x :=
  eff.step.mem x fun h => h.elim
    (fun hs => Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hlo)
      (Nat.lt_of_lt_of_le hs eff.stackHi))
    (fun hw => hw.elim (Nat.not_lt_of_ge hlo) clean)

private theorem transfer_step {s t : SvmState} {src dst : AccountView} {spent : UInt64}
    (room : spent.toNat ≤ s.stackSp.toNat) (bound : spent.toNat ≤ 448)
    (sp : t.stackSp = s.stackSp - spent) (slot : t.slot = s.slot)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen src dst x → t.mem x = s.mem x) :
    AccountFrameAuto.StepFrame (AgaveAuto.transferWrites src dst) 448 s t := by
  have natSp : t.stackSp.toNat = s.stackSp.toNat - spent.toNat := by rw [sp, u64_sub_toNat_noWrap room]
  exact ⟨fun x hx => frame x (Nat.le_of_not_lt fun h => hx (.inr (.inl h)))
    (fun h => hx (.inr (.inr h))), ⟨by omega, by omega⟩, slot⟩

private theorem xfer_pre (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) :
    AgaveAuto.TransferContext s (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) := by
  let slots : TxCommitFrame.TransferSlots b :=
    ⟨6, src, mint, dst, auth, nd 6, nd src, nd mint, nd dst, nd auth, hne, htok⟩
  let core := (List.finRange 7).filter fun i => decide (i.val ∈ dirty)
  apply AgaveAuto.TransferContext.of_bundle (dirty := core) slots
  exact pre.weaken fun _ ⟨i, hi, hn, hx⟩ =>
    ⟨i, List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩), hn, hx⟩

/-- Core: the state-level transfer facts become `TokenEffectGen` over the pre-state `ChainAcct`s. -/
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty) {amount : UInt64}
    (hFunded : amount.toNat ≤ (splBalance s (b.slotPtr src.val)).toNat)
    (hNoOv : (splBalance s (b.slotPtr dst.val)).toNat + amount.toNat < 2 ^ 64)
    (hDebit : splBalance t (b.slotPtr src.val) = splBalance s (b.slotPtr src.val) - amount)
    (hCredit : splBalance t (b.slotPtr dst.val) = splBalance s (b.slotPtr dst.val) + amount)
    (hSO : accOwner s (b.slotPtr src.val) = splTokenProgId) (hDO : accOwner s (b.slotPtr dst.val) = splTokenProgId)
    (hSL : s.readU64 (b.slotPtr src.val + ABI.accDataLenOffset) = 165)
    (hDL : s.readU64 (b.slotPtr dst.val + ABI.accDataLenOffset) = 165)
    (hSM : splMint t (b.slotPtr src.val) = accKey s (b.slotPtr mint.val))
    (hDM : splMint t (b.slotPtr dst.val) = accKey s (b.slotPtr mint.val))
    (hAuthD : splOwner s (b.slotPtr src.val) = accKey s (b.slotPtr auth.val) ∨
      s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 1)
    (hSOw : splOwner t (b.slotPtr src.val) = splOwner s (b.slotPtr src.val))
    (hDOw : splOwner t (b.slotPtr dst.val) = splOwner s (b.slotPtr dst.val))
    (hSS : splState t (b.slotPtr src.val) = 1) (hDS : splState t (b.slotPtr dst.val) = 1)
    (hDDel : t.readU32 (AccountView.dataPtr (b.slotPtr dst.val) + 72) =
      s.readU32 (AccountView.dataPtr (b.slotPtr dst.val) + 72))
    (hSDel : s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 0 →
      t.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 72) = 0)
    (hSW : s.mem (b.slotPtr src.val + ABI.accIsWritableOffset) ≠ 0)
    (hDW : s.mem (b.slotPtr dst.val + ABI.accIsWritableOffset) ≠ 0)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (step : AccountFrameAuto.StepFrame (AgaveAuto.transferWrites (b.slotPtr src.val) (b.slotPtr dst.val)) 448 s t) :
    TokenEffectGen b src dst mint auth amount s t := by
  have info := fun i => b.slot_info (nd i)
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have szOf (i : Fin 7) (h : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      (b.acct i).data.size = 165 := by
    have h1 := (slotHdr i).2.2.1
    rw [h] at h1
    have h2 := congrArg UInt64.toNat h1
    have := (info i).2.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
    exact h2.symm
  have szS := szOf src hSL
  have szD := szOf dst hDL
  have hs := agree_between b pre (nd src) hsrc (n := 253) (by omega)
  have hd := agree_between b pre (nd dst) hdst (n := 253) (by omega)
  have reads (i : Fin 7) (sz : (b.acct i).data.size = 165)
      (hm : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x) :
      VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data :=
    (token_readback b (nd i) sz fun off h =>
      ((info i).2.2.2.2.2.2.2.2.2 off (sz ▸ h)).symm.trans ((hm _ (token_byte_in_slot b (nd i) h)).symm)).symm
  have rS := reads src szS hs
  have rD := reads dst szD hd
  have balS : splBalance s (b.slotPtr src.val) = (b.acct src).splAmount := congrArg VaultTokenFields.amount rS
  have balD : splBalance s (b.slotPtr dst.val) = (b.acct dst).splAmount := congrArg VaultTokenFields.amount rD
  have writable (i : Fin 7) (ha : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → s.mem x = b.sPre.mem x)
      (hw : s.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := by
    have hI := info i
    have hoff : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hsz := (hI.2.1)
    rw [ha _ (by
      unfold inSpanNat
      rw [span_add _ _ (by omega), hoff]
      omega)] at hw
    exact hI.2.2.2.2.2.2.2.2.1.mp hw
  have ownerOf (i : Fin 7) (h : accOwner s (b.slotPtr i.val) = splTokenProgId) :
      (b.acct i).owner = splTokenProgId := (slotHdr i).2.1.symm.trans h
  have key (i : Fin 7) : accKey s (b.slotPtr i.val) = b.key i := (slotHdr i).1
  have delS : s.readU32 (b.dataPtr src.val + 72) = (b.acct src).splDelegateOpt :=
    congrArg VaultTokenFields.delegateOpt rS
  have delD : s.readU32 (b.dataPtr dst.val + 72) = (b.acct dst).splDelegateOpt :=
    congrArg VaultTokenFields.delegateOpt rD
  have ownS : splOwner s (b.slotPtr src.val) = (b.acct src).splOwner := congrArg VaultTokenFields.wallet rS
  have ownD : splOwner s (b.slotPtr dst.val) = (b.acct dst).splOwner := congrArg VaultTokenFields.wallet rD
  refine ⟨step, hSpHi, szS, szD, ?_, ?_, writable src hs hSW, writable dst hd hDW, ownerOf src hSO,
    ownerOf dst hDO, hDebit.trans (by rw [balS]), hCredit.trans (by rw [balD]),
    hSM.trans (key mint), hDM.trans (key mint), hSOw.trans ownS, hDOw.trans ownD, hSS, hDS,
    fun h => hSDel (delS.trans h), hDDel.trans delD, ?_⟩
  · rw [balS] at hFunded
    exact hFunded
  · rw [balD] at hNoOv
    exact hNoOv
  · rcases hAuthD with h | h
    · exact Or.inl (by rw [← ownS, h, key auth])
    · exact Or.inr (delS.symm.trans h)
private theorem signer_flag (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) (i : Fin 7) :
    (s.mem (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ signers) := by
  have span := (inAccMem_slot (b := b) (nd i)).spanValid (sz := 88) (by
    change 88 ≤ 88 + _ + _
    omega)
  have same := (HdrEq.of_unchanged span (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))).isSigner
  change s.readU8 _ ≠ 0 ↔ _
  rw [same]
  exact (b.slot_info (nd i)).2.2.2.2.2.2.2.1
/-- User-signed `TransferChecked` between two clean slots: model-free effect and signer fact. -/
private theorem transfer_effect_user (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty) (hPol : CpiPolicyAgave pid s.cpiHandler)
    (hlo : 449 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {amount : UInt64} {dec : UInt8}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ b.key auth ∈ signers := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  obtain ⟨sp, _, _, slot, hle, hov, hdebit, hcredit, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw,
    hSS, hDS, _, _, _, hDDel, hSDel, hSW, hDW, hSig, hFr, _, hSO0, hDO0, hSL0, hDL0, _, _⟩ :=
    tokenTransferChecked_general_ok hPol rfl (by omega) hhi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 run
  have step := transfer_step (spent := 376) (show 376 ≤ s.stackSp.toNat by omega) (by decide) sp slot hFr
  exact ⟨xfer_core b nd pre hsrc hdst hle hov hdebit hcredit hSO0 hDO0 hSL0 hDL0 hSM hDM hAuthD hSOw hDOw
      hSS hDS hDDel hSDel hSW hDW hhi step, (signer_flag b nd pre auth).mp hSig⟩
/-- PDA-signed `TransferChecked` between two clean slots: model-free effect and PDA derivation fact. -/
private theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty)
    (hPol : CpiPolicyAgave pid s.cpiHandler) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hlo : 449 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
             (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
             amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  have info0 := b.slot_info (nd 0)
  have ik := b.keyPtr_spanValid (nd 0)
  have hk := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by
    have := info0.2.1
    omega)
  have h0 := info0.1
  have slotHdr := fun i => b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  obtain ⟨sp, _, _, slot, hle, hov, hdebit, hcredit, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw,
    hSS, hDS, _, _, _, hDDel, hSDel, hSW, hDW, hPda, hFr, _, hSO0, hDO0, hSL0, hDL0, _, _⟩ :=
    tokenTransferCheckedSigned_general_ok hPol rfl hlo hhi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (by
        rw [hk]
        omega) ik.2 h12 h13 run
  have step := transfer_step (spent := 448) (show 448 ≤ s.stackSp.toNat by omega) (by decide) sp slot hFr
  refine ⟨xfer_core b nd pre hsrc hdst hle hov hdebit hcredit hSO0 hDO0 hSL0 hDL0 hSM hDM hAuthD hSOw hDOw
      hSS hDS hDDel hSDel hSW hDW hhi step, fun hNot => ?_⟩
  have hz : s.mem (b.slotPtr auth.val + ABI.accIsSignerOffset) = 0 :=
    Classical.byContradiction fun hne' => hNot ((signer_flag b nd pre auth).mp hne')
  have := hPda hz
  rw [hCaller, (slotHdr auth).1] at this
  exact this
/-- Pairwise disjointness of two distinct non-duplicate serialized slots (with realloc padding). -/
private theorem slots_disj (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {i j : Fin 7} (hne : i ≠ j) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr j.val).toNat ∨
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint hne (nd i) (nd j)
/-- Byte ranges of a token slot touched by a transfer: lamports and `data[64..129)`, as `Nat` bounds. -/
private def FB (b : Slots c metas signers ix pid) (j : Fin 7) (x : UInt64) : Prop :=
  ((b.slotPtr j.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 80) ∨
  ((b.slotPtr j.val).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 217)
private theorem footGen_fb (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (src dst : Fin 7) {x : UInt64} (h : SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    FB b src x ∨ FB b dst x := by
  have bounds (j : Fin 7) :
      ((b.slotPtr j.val) + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 ∧
      (AccountView.dataPtr (b.slotPtr j.val) + 64).toNat = (b.slotPtr j.val).toNat + 152 := by
    have hEnd := (b.slot_info (nd j)).2.1
    have hBase := slot_data_base b (nd j)
    change (AccountView.dataPtr (b.slotPtr j.val)).toNat = _ at hBase
    have hLam : ABI.accLamportsOffset.toNat = 72 := rfl
    refine ⟨?_, ?_⟩ <;> u64_arith
  obtain ⟨lS, pS⟩ := bounds src
  obtain ⟨lD, pD⟩ := bounds dst
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  simp only [SplTransferFootprintGen, inSpan, FB, lS, lD, pS, pD, h8, h65] at h ⊢
  omega
private theorem fb_sub_full (b : Slots c metas signers ix pid) {j : Fin 7}
    (hz : (b.acct j).data.size = 165) {x : UInt64} (h : FB b j x) :
    (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 := by
  unfold FB at h
  omega
/-- A write footprint made of dirty data slots and the transfer footprint. -/
private abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (dirty : List Nat)
    (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots dirty x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private theorem FrameGen.ofPhases {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {xs ys dirty : List Nat} {pre mid after post : SvmState} (before : MemStackOr pre mid (b.inDirtyDataSlots xs))
    (transfer : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → after.mem x = mid.mem x)
    (tail : MemStackOr after post (b.inDirtyDataSlots ys))
    (hDirty : ∀ n ∈ xs ++ ys, n ∈ dirty) : FrameGen b src dst dirty pre post := by
  intro x hlo hx
  have hClean : ¬ b.inDirtyDataSlots dirty x := fun h => hx (Or.inl h)
  apply Eq.trans (AccountFrame.ofWrites tail x hlo _)
    ((transfer x hlo (fun h => hx (Or.inr h))).trans (AccountFrame.ofWrites before x hlo _))
  · rintro ⟨i, hi, hnd, hIn⟩
    exact hClean ⟨i, hDirty _ (List.mem_append_right _ hi), hnd, hIn⟩
  · rintro ⟨i, hi, hnd, hIn⟩
    exact hClean ⟨i, hDirty _ (List.mem_append_left _ hi), hnd, hIn⟩
/-- Preserve a byte in a serialized slot if writes to that same slot exclude it. -/
private theorem keep_slot_byte (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {x : UInt64} (hx : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x)
    (hData : i.val ∉ dirty ∨ x.toNat < (b.slotPtr i.val).toNat + 88)
    (hToken : (i ≠ src ∧ i ≠ dst) ∨ ¬ FB b i x) : post.mem x = b.sPre.mem x := by
  have hInfo := b.slot_info (nd i)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSlotFull inSpanNat at hx
  apply frame x (by omega)
  rintro (⟨j, hj, hnd, hIn⟩ | hCpi)
  · have hJ := (b.slot_info hnd).2.1
    have hp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    unfold inSpanNat at hIn
    rw [hp] at hIn
    by_cases he : j = i
    · subst j
      exact hData.elim (fun hn => hn hj) (by omega)
    · rcases slots_disj b nd he with h | h <;> omega
  · have excludes (j : Fin 7) (hSize : (b.acct j).data.size = 165)
        (hNe : i ≠ j ∨ ¬ FB b i x) (hIn : FB b j x) : False := by
      by_cases he : i = j
      · subst j
        exact hNe.elim (fun hn => hn rfl) (fun hn => hn hIn)
      · have hFull := fb_sub_full b hSize hIn
        rcases slots_disj b nd he with h | h <;> omega
    rcases footGen_fb b nd src dst hCpi with hs | hd
    · exact excludes src hS (hToken.imp And.left id) hs
    · exact excludes dst hD (hToken.imp And.right id) hd
private theorem hdr_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post) (i : Fin 7) :
    ∀ x, inSlotOwnerDataLen (b.slotPtr i.val) x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hEnd := (b.slot_info (nd i)).2.1
  have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 := span_add _ _ (by
      change (b.slotPtr i.val).toNat + 40 < 2 ^ 64
      omega)
  have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 := span_add _ _ (by
      change (b.slotPtr i.val).toNat + 80 < 2 ^ 64
      omega)
  apply keep_slot_byte b nd hS hD frame (i := i)
  · exact inSlotHeaderOrData_sub_inSlotFull hEnd (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
  · right
    simp only [inSlotOwnerDataLen, inSpanNat, h40, h80] at hx
    omega
  · right
    simp only [inSlotOwnerDataLen, inSpanNat, h40, h80] at hx
    unfold FB
    omega
private theorem core_readback (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ ?_).1
  intro x hx
  symm
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  apply keep_slot_byte b nd hS hD frame (i := i)
  · unfold inSlotFull inSpanNat
    omega
  · exact Or.inr (by omega)
  · exact Or.inl ⟨hSrc, hDst⟩
/-- Data bytes `[0, 64)` of a token slot outside the dirty slots stay untouched by the frame. -/
private theorem low_gen (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} (hi : i.val ∉ dirty) : ∀ x, inSpanNat (b.dataPtr i.val) 64 x → post.mem x = b.sPre.mem x := by
  intro x hx
  have hEnd := (b.slot_info (nd i)).2.1
  have hp := slot_data_base b (nd i)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat at hx
  rw [hp] at hx
  apply keep_slot_byte b nd hS hD frame (i := i)
  · unfold inSlotFull inSpanNat
    omega
  · exact Or.inl hi
  · right
    unfold FB
    omega
/-- Chain-level readback of a transferred token slot, expressed through the transfer's post state `t`. -/
private theorem tok_commit (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    {dirty : List Nat} {post t : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    {i : Fin 7} (hz : (b.acct i).data.size = 165) (hi : i.val ∉ dirty)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x)
    (hw : metaIsWritable metas (b.key i) = true) (ha : c.accts (b.key i) = some (b.acct i)) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
      a'.splAmount = splBalance t (b.slotPtr i.val) ∧ a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
      a'.splState = splState t (b.slotPtr i.val) ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 ∧
      a'.splMint = (b.acct i).splMint := by
  have hH := hdr_gen b nd hS hD frame i
  obtain ⟨a', hc, hown, hsz, -, hb, -, h32, -, hpk⟩ := b.commitTx_dirty_readback post (nd i) ha hw
    (fun x hx => hH x (Or.inl hx)) (fun x hx => hH x (Or.inr hx))
  have hLow := low_gen b nd hS hD frame hi
  have fields := token_readback b (nd i) hz fun off fit =>
    (hb off (hz ▸ fit)).trans (hSame _ (token_byte_in_slot b (nd i) fit))
  have prefix_eq (w : UInt64) (hw : w.toNat ≤ 64) :
      (b.dataPtr i.val).toNat + w.toNat ≤ 2 ^ 64 ∧
      ∀ x, inSpan (b.dataPtr i.val) w x → post.mem x = b.sPre.mem x := by
    have hend := (b.slot_spanValid (nd i)).1.2
    rw [hz] at hend
    have h165 : (UInt64.ofNat 165).toNat = 165 := rfl
    refine ⟨by omega, fun x hx => hLow x ⟨hx.1, ?_⟩⟩
    have := hx.2
    omega
  have byte0 : b.sPre.readU32 (b.dataPtr i.val + 0) = byteArrayReadU32 (b.acct i).data 0 :=
    serializeTx_slot_readU32 c metas signers ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
      (b.hNonDup i (nd i)) 0 (show 4 ≤ (b.acct i).data.size by omega)
  have mint0 : readPubkey b.sPre (b.dataPtr i.val + 0) = (b.acct i).splMint :=
    serializeTx_slot_readPubkey c metas signers ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
      (b.hNonDup i (nd i)) 0 (show 32 ≤ (b.acct i).data.size by omega)
  have h4 := prefix_eq 4 (by decide)
  have h32' := prefix_eq 32 (by decide)
  have post32 : byteArrayReadU32 a'.data 0 = post.readU32 (b.dataPtr i.val + 0) := h32 0 (by omega)
  have postMint : a'.splMint = readPubkey post (b.dataPtr i.val + 0) := hpk 0 (by omega)
  rw [u64_add_0] at byte0 mint0 post32 postMint
  exact ⟨a', hc, hown, hsz.trans hz, congrArg VaultTokenFields.mint fields,
    congrArg VaultTokenFields.wallet fields, congrArg VaultTokenFields.amount fields,
    congrArg VaultTokenFields.delegateOpt fields, congrArg VaultTokenFields.state fields,
    post32.trans ((readU32_eq_of_memEqRange h4.1 h4.2).trans byte0),
    postMint.trans ((readPubkey_eq_of_memEqRange h32'.1 h32'.2).trans mint0)⟩

/-- A serialized token slot of size 165 is the stored account. -/
theorem token_slot_present {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) := by
  cases he : c.accts (b.key i) with
  | some a => rw [acct_eq he]
  | none =>
    have ho : (b.acct i).data.size = 0 := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [he]
      rfl
    omega
/-- Full `checkOwnedMagic` facts on a serialized slot. -/
private theorem ownedMagicFull {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} (nd : b.nonDup i = true) (hsz : 4 ≤ sz.toNat)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err (b.sPreCpi hCpi) = .ok () s) :
    s = b.sPreCpi hCpi ∧ ∃ a, c.accts (b.key i) = some a ∧ a.data.size = sz.toNat ∧
      a.owner = pid ∧ byteArrayReadU32 a.data 0 = magic ∧ SpanValid (b.dataPtr i.val) sz := by
  rcases (verify_checkOwnedMagic_ok_iff ..).mp h with ⟨hO, hE, hM, rfl⟩
  rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey] at hO
  rw [b.sPreCpi_readU64] at hE
  rw [b.sPreCpi_readU32] at hM
  have hpre : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err b.sPre = .ok () b.sPre :=
    (verify_checkOwnedMagic_ok_iff ..).mpr ⟨hO, hE, hM, rfl⟩
  obtain ⟨_, a, ha, ho, hs, hmg, hv⟩ := b.lift_checkOwnedMagic nd hsz hpre
  exact ⟨rfl, a, ha, hs, ho, hmg, hv⟩
/-- Pre-state facts about the two state slots, common to all vault handlers. -/
structure PreGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (stSz : UInt64) (stMagic : UInt32) : Prop where
  dexOwner : (b.acct 0).owner = pid
  dexSize : (b.acct 0).data.size = Dex.size.toNat
  dexMagic : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  dexRead : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0)
  stOwner : (b.acct 1).owner = pid
  stSize : (b.acct 1).data.size = stSz.toNat
  stMagic : byteArrayReadU32 (b.acct 1).data 0 = stMagic
  stRead : codec.readBytes (b.acct 1).data = codec.read b.sPre (b.dataPtr 1)
  dexPresent : c.accts (b.key 0) = some (b.acct 0)
  stPresent : c.accts (b.key 1) = some (b.acct 1)
/-- Post-state facts of a vault handler with an arbitrary (native / delegated / any) SPL transfer. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0
private abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate post ∧
    VaultPost codec b src dst amount dexUpdate stateUpdate post
private theorem transfer_in_slots (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) (src dst : Fin 7) {x : Ptr}
    (hx : SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    b.inDirtySlots [src.val, dst.val] x := by
  have inside (i : Fin 7) (h : FB b i x) : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
    have hpad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold FB at h
    unfold inSlotFull inSpanNat
    omega
  exact (footGen_fb b nd src dst hx).elim
    (fun h => ⟨src, by simp, nd src, inside src h⟩)
    (fun h => ⟨dst, by simp, nd dst, inside dst h⟩)

private theorem FrameGen.fullSlots {b : Slots c metas signers ix pid} {src dst : Fin 7}
    {post : SvmState} (nd : ∀ i, b.nonDup i = true) (frame : FrameGen b src dst [0, 1] b.sPre post) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := by
  intro x hlo hx
  apply frame x hlo
  intro h
  apply hx
  rcases h with h | h
  · obtain ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
    exact ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩
  · obtain ⟨i, hi, hn, hm⟩ := transfer_in_slots b nd src dst h
    exact ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩

private theorem commit_other {b : Slots c metas signers ix pid} {dirty : List Nat} {post : SvmState}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots dirty x → post.mem x = b.sPre.mem x)
    {key : Pubkey} (bound : ∀ i ∈ dirty, i < 7) (clean : ∀ i : Fin 7, i.val ∈ dirty → b.key i ≠ key) :
    (∀ a, c.accts key = some a → (commitTx c metas signers post).accts key = some a) ∧
    (c.accts key = none → ∀ a, (commitTx c metas signers post).accts key = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  refine ⟨fun a present => ?_, fun absent a lookup => ?_⟩
  · exact (commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post dirty b.hB
      (fun x hlo h => frame x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun i _ _ hk hi => clean ⟨i, bound i hi⟩ hi hk)
      (fun h => (by simp_all : False).elim)).trans present
  · refine commitTx_preserves_universal_acct_pred
      (fun k a => k = key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post (b.inDirtySlots dirty) b.hB
      (fun k a h e => by
        subst k
        simp_all)
      frame (fun k j hj hk hjnd _ ⟨x, hx, i, hi, hind, hxi⟩ e => ?_) key a lookup rfl
    subst k
    have hInfo := serializeTx_slot_info c metas signers ix pid b.hB hj hjnd
    have hne : i.val ≠ j := fun h => clean i hi (by simpa [TxSlotBundle.key, TxSlotBundle.accMeta, h])
    exact (inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hne (b.hNonDup i hind) hjnd
      (inSlotHeaderOrData_sub_inSlotFull hInfo.2.1 hx) hxi).elim

private theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (eff : TokenEffectGen b src dst mint auth amount s t) (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : FrameGen b src dst [0, 1] b.sPre post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)))
    (hSrcSame : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x)
    (hDstSame : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x) :
    VaultResult codec b src dst mint amount du au post := by
  have dp := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ap := codec_pre codec b (nd 1) a.present a.span a.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback b nd eff.srcSize eff.dstSize frame
    (different (i := 0) (by decide) hsrcN) (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback b nd eff.srcSize eff.dstSize frame
    (different (i := 1) (by decide) hsrcN) (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fitsPre
  have har : codec.readBytes a'.data = codec.read post (b.dataPtr 1) := rbA.readStruct codec a.fitsPre
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg, hsmk⟩ := tok_commit b nd eff.srcSize eff.dstSize
    frame eff.srcSize hsrcN hSrcSame eff.srcWritable (token_slot_present eff.srcSize)
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg, hdmk⟩ := tok_commit b nd eff.srcSize
    eff.dstSize frame eff.dstSize hdstN hDstSame eff.dstWritable (token_slot_present eff.dstSize)
  have hp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := by
    rw [acct_eq d.present]
    exact dp
  have dexRead := hdr.trans (hd.trans (congrArg du hp.symm))
  have stRead : codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) := by
    rw [acct_eq a.present]
    exact har.trans (ha.trans (congrArg au ap.symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) := by
      rw [hdr]
      exact hc (hp ▸ hOld)
  have clean (k : Pubkey) (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1)
      (hs : k ≠ b.key src) (ht : k ≠ b.key dst) (i : Fin 7)
      (hi : i.val ∈ [0, 1, src.val, dst.val]) : b.key i ≠ k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h
    · exact (show i = (0 : Fin 7) from Fin.ext h).symm ▸ h0.symm
    · exact (show i = (1 : Fin 7) from Fin.ext h).symm ▸ h1.symm
    · exact (show i = src from Fin.ext h).symm ▸ hs.symm
    · exact (show i = dst from Fin.ext h).symm ▸ ht.symm
  have bound : ∀ i ∈ [0, 1, src.val, dst.val], i < 7 := by
    intro i hi
    have hs := src.isLt
    have ht := dst.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have other := fun k h0 h1 hs ht => commit_other (frame.fullSlots nd) (key := k) bound (clean k h0 h1 hs ht)
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨?_, hd, ha, hc, ⟨d', rbD.lookup, dexRead⟩, fun h => ⟨d', rbD.lookup, conRead h⟩, ⟨a', rbA.lookup, stRead⟩,
    ⟨s', hsc, eff.funded, hsa.trans eff.debit⟩, ⟨d2, hdc2, eff.noOverflow, hda'.trans eff.credit⟩, untouched⟩
  refine ⟨frame, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner,
    hsmk.symm.trans (hsm.trans eff.srcMint), hdmk.symm.trans (hdm'.trans eff.dstMint),
    ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    ⟨s', hsc, hso, hssz, hsm.trans eff.srcMint, hsw.trans eff.srcOwnerKeep, hss.trans eff.srcStateT,
      fun h0 => hsd.trans (eff.srcDel h0), eff.funded, hsa.trans eff.debit, hsmg⟩,
    ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans eff.dstMint, hdw'.trans eff.dstOwnerKeep,
      hds'.trans eff.dstStateT, hdd'.trans eff.dstDel, eff.noOverflow, hda'.trans eff.credit, hdmg⟩,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩
private theorem avoids_transfer_slot (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst i : Fin 7} {p w : Ptr}
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (ht : i ≠ dst) :
    Avoids p w (SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val)) := by
  have data (j : Fin 7) (k : UInt64) (fit : 64 + k.toNat ≤ 10240) :
      FrameAuto.WithinSlot b j (b.dataPtr j.val + 64) k :=
    FrameAuto.slot_data_subspan (nd j) (by
      change 64 + k.toNat ≤ (b.acct j).data.size + 10240
      omega)
  have lamports (j : Fin 7) : FrameAuto.WithinSlot b j (b.slotPtr j.val + ABI.accLamportsOffset) 8 :=
    FrameAuto.slot_subspan (nd j) (by
      change 80 ≤ 88 + (b.acct j).data.size + _
      omega)
  exact Avoids.spans₄
    (FrameAuto.slots_disjoint within (data src 65 (by decide)) hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within (data dst 8 (by decide)) ht (nd i) (nd dst))
    (FrameAuto.slots_disjoint within (lamports src) hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within (lamports dst) ht (nd i) (nd dst))
/-- A token CPI preserves the typed account record in any distinct slot. -/
private theorem keep_xfer {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst k : Fin 7} (hk1 : k ≠ src) (hk2 : k ≠ dst) {s t : SvmState} (hf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x)
    (hv : SpanValid (b.dataPtr k.val) codec.size) (hs : codec.size.toNat ≤ (b.acct k).data.size) :
    codec.read t (b.dataPtr k.val) = codec.read s (b.dataPtr k.val) := by
  have within := FrameAuto.slot_data_span (w := codec.size) (nd k) (by omega)
  have avoids := avoids_transfer_slot b nd within hk1 hk2
  exact codec.read_local hv fun x hx =>
    (hf x (Nat.le_trans (b.slot_info (nd k)).1 (Nat.le_trans within.1 hx.1)) (avoids x hx)).symm
local macro "check_state_full" h:ident b:ident nd:ident wd:ident wa:ident " as " d:ident a:ident
    fd:ident fa:ident : tactic =>
  `(tactic| (
    peel $h as ignored _st hdMagic
    cases ignored
    obtain ⟨hdState, da, hda, hds, hdo, hdm, hdv⟩ := ownedMagicFull ($nd 0) (by decide) hdMagic
    subst _st
    let $d : StateSlot $b 0 Dex.size := ⟨da, hda, (Nat.le_of_eq hds.symm), hdv, $wd⟩
    have $fd := And.intro hds (And.intro hdo hdm)
    peel $h as ignored _st haMagic
    cases ignored
    obtain ⟨haState, aa, haa, haz, hao, ham, hav⟩ := ownedMagicFull ($nd 1) (by decide) haMagic
    subst _st
    let $a : StateSlot $b 1 _ := ⟨aa, haa, (Nat.le_of_eq haz.symm), hav, $wa⟩
    have $fa := And.intro haz (And.intro hao ham)))
private theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  keep_xfer codec b nd hs ht eff.frame d.span d.fitsPre
private theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List Nat}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) := by
  intro hn
  have hKey := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  exact ⟨bump, hKey ▸ hpda hn⟩
local macro "vault_amount " run:ident " in " b:ident " from " len:ident " positive " pos:ident : tactic => `(tactic| (
    replace $run := SvmPeel.bind_loadU64_ok $run
    rw [amount_read $b (of_decide_eq_true $len)] at $run:ident
    guard $run as $pos))
private theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : d.acct.data.size = Dex.size.toNat ∧ d.acct.owner = pid ∧ byteArrayReadU32 d.acct.data 0 = MAGIC_DEX)
    (hState : a.acct.data.size = sz.toNat ∧ a.acct.owner = pid ∧
      byteArrayReadU32 a.acct.data 0 = magic) : PreGen codec b sz magic := by
  have hd := acct_eq d.present
  have ha := acct_eq a.present
  have dr := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have ar := codec_pre codec b (nd 1) a.present a.span a.fits
  exact ⟨hd.symm ▸ hDex.2.1, hd.symm ▸ hDex.1, hd.symm ▸ hDex.2.2, hd.symm ▸ dr,
    ha.symm ▸ hState.2.1, ha.symm ▸ hState.1, ha.symm ▸ hState.2.2, ha.symm ▸ ar,
    hd.symm ▸ d.present, ha.symm ▸ a.present⟩
set_option hygiene false in
local macro "prove_market_deposit" run:ident " with " op:ident bounds:ident policy:ident ix:ident
    post:ident " using " writeBucket:ident writeTotal:ident conserves:ident : tactic =>
  `(tactic| (
    unfold $op at $run:ident
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at $run:ident
    obtain ⟨b, nd, $run⟩ := peel_vault_prefix $bounds $run
    dsimp only at $run:ident
    guard $run as len
    check_flags $run b nd as sig wd wa
    pure_step $run with requireWritable_ok_iff .. as _wsrc
    pure_step $run with requireWritable_ok_iff .. as _wvault
    check_state_full $run b nd wd wa as d a fd fa
    pure_step $run with requireKeyEq_ok_iff .. as hlink
    check_transfer $run b nd sig vaultSlots as auth
    read_step $run with Market.get_status_ok_iff ..
    guard $run as hstatus
    replace $run := SvmPeel.bind_loadU64_ok $run
    rw [amount_read b (of_decide_eq_true len)] at $run:ident
    guard $run as hpos
    read_step $run with Dex.get_decimals_ok_iff ..
    peel $run as ignored t hXfer
    cases ignored
    obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
      auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
      $policy (by
        change 449 ≤ STACK_MEM_HI.toNat
        decide) (Nat.le_refl _) hXfer
    write_add $run (nd 1) a $writeBucket as ma ovM fm
    write_add $run (nd 0) d $writeTotal as da ovD fd'
    write_add $run (nd 0) d Dex.read_after_add_vaultBalance as va ovV fv
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp $run
    have fdv := fd'.trans_same fv
    have frame := writes_join fm fdv
    have hfr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SplTransferFootprintGen (b.slotPtr (3 : Fin 7).val) (b.slotPtr (5 : Fin 7).val) x →
        t.mem x = b.sPre.mem x := fun x hx hn => eff.frame x hx hn
    have preD := keep_xfer (svm_codec Dex) b nd (k := 0) (by decide) (by decide) hfr
        d.span d.fitsPre
    have preM := keep_xfer (svm_codec Market) b nd (k := 1) (by decide) (by decide) hfr
        a.span a.fitsPre
    change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
    change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
    have postM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
    change Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) at midD
    change Market.read $post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    simp only [Fin.val_zero, Fin.val_one] at va da ma ovV ovD
    have frameAll : FrameGen b 3 5 [0, 1] b.sPre $post := FrameGen.ofPhases (preCpi_frame b) eff.frame frame (by
        intro n hn
        simpa [or_comm] using hn)
    have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by
      have := eff.srcSize
      omega)
    have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by
      have := eff.dstSize
      omega)
    have hlink' : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
      replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = (Market.read b.sPre (b.dataPtr 1)).dex :=
        (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg Market.dex (cpi_market b _)))
      rw [← hlink]
      exact b.lift_read_keyPtr (i := 0) (nd 0)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have status := ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp
    have hStRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
    refine ⟨b, auth, of_decide_eq_true hpos, hlink', status, eff.auth, hPre, ?_, by rwa [hStRead, ← preM]⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      hSrcSame hDstSame
    · rw [va, da, midD, preD]
    · change Market.read $post (b.dataPtr 1) = _
      rw [postM, ma, preM]
    · intro hCon
      rw [va, da, midD, preD]
      rw [da, midD, preD] at ovV
      rw [midD, preD] at ovD
      exact $conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 $ix 1) ovD ovV hCon))
private abbrev MarketDepositFacts (b : Slots c metas signers ix pid) (post : UInt64 → Prop) : Prop :=
  let amount := byteArrayReadU64 ix 1
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
    (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧ post amount
private abbrev MarketDepositGeneral (b : Slots c metas signers ix pid) (post : Prop) : Prop :=
  ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
private abbrev MarketDebitFacts (b : Slots c metas signers ix pid) (slots : TransferSlots)
    (auth : Market → Pubkey) (bucket amount : Market → UInt64) (post : UInt64 → Prop) : Prop :=
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b slots ∧ m.dex = b.key 0 ∧ auth m ≠ Pubkey.zero ∧ auth m = b.key 2 ∧
    0 < amount m ∧ amount m ≤ bucket m ∧ post (amount m)
private abbrev MarketDebitGeneral (b : Slots c metas signers ix pid) (vault : Fin 7)
    (amount : UInt64) (post : Prop) : Prop :=
  (b.key vault ∉ signers → ∃ bump : UInt8,
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key vault)) ∧
  amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
  PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
private theorem handleDepositInsurance_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post ∧
        (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64) := by
  prove_market_deposit h with handleDepositInsurance hB hPol ix post using
    Market.read_after_add_insurance Dex.read_after_add_totalInsurance add_totalInsurance_conserves
/-- A direct insurance deposit credits the market bucket and its DEX total. -/
theorem handleDepositInsurance_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount => (StandardTransfer b 3 5 4 →
        VaultPost (svm_codec Market) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, _, _, facts⟩ := handleDepositInsurance_complete hB hPol h
  exact ⟨b, auth, pos, link, status, fun _ => facts.1.2⟩
/-- Op 8 (general SPL): market insurance deposit, native / delegated / any token states. -/
theorem handleDepositInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := handleDepositInsurance_complete hB hPol h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1.1⟩
/-- Op 8 (general SPL) with Core's checked `Market.add_insurance`: the pre-state market `insurance` plus the
    deposit does not wrap, so the committed bucket is exactly `I + amount` in `Nat` (used by the Core
    `MktInsStepLaw` instance in `TypedModuleMathAndIns`). -/
theorem handleDepositInsurance_gen_noWrap (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post ∧
        (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64) := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := handleDepositInsurance_complete hB hPol h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1.1, facts.2⟩
private theorem sub_runtime3 {base off amount err result : UInt64} {s t : SvmState}
    (h : LeanSVM.subU64At base off amount err s = .ok result t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId := by
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl⟩
local macro "subtract_field3" h:ident "(" nd:term ")" d:ident lemma:term
    " as " eq:ident bound:ident frame:ident runtime:ident : tactic =>
  `(tactic| (
    peel $h as r t hwrite
    have $runtime := sub_runtime3 hwrite
    obtain ⟨$eq, _, _, $bound, hw⟩ := ($lemma) _ _ _ r _ t (StateSlot.span $d) hwrite
    have $frame := field_frame $d $nd (by decide) hw))
-- Signed market debits share the DEX writes, PDA transfer, and database readback.
set_option hygiene false in
local macro "prove_market_debit" run:ident ix:ident handler:ident policy:ident post:ident
    " tokens " src:num dst:num mint:num " quantity " amount:term
    " using " writeBucket:ident writeTotal:ident conserves:ident authority:ident : tactic =>
  `(tactic| (
    subtract_field3 $run (nd 1) a $writeBucket as ma _leM fm rm
    subtract_field3 $run (nd 0) d $writeTotal as da leD fd' rd
    subtract_field3 $run (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
    read_step $run with Dex.get_decimals_ok_iff ..
    read_step $run with Dex.get_vaultBump_ok_iff ..
    have hXfer := $run
    have fdv := fd'.trans_same fv
    have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
    have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
    have hCaller0 : (b.sPreCpi $handler).callerProgramId = pubkeyToBytes pid :=
      (serializeTx_resets_runtime c metas signers $ix pid).2.2.2.2
    have ready := stack_lower hsp
    obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := $src) (dst := $dst) (mint := $mint) (auth := $src)
      (by decide) auth.tokenProgram fw (by decide) (by decide)
      (by
        rw [rv.1.trans (rd.1.trans rm.1)]
        exact $policy)
      (rv.2.2.trans (rd.2.2.trans (rm.2.2.trans hCaller0)))
      ready (by
        rw [hsp]
        exact Nat.le_refl _) hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fitsPre
    have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fitsPre
    replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := midD.trans (cpi_dex b _)
    change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
    change Dex.read $post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
    change Market.read $post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    simp only [Fin.val_zero, Fin.val_one] at ma da va leD leV
    have frameAll : FrameGen b $src $dst [0, 1] b.sPre $post :=
      FrameGen.ofPhases (ys := []) fw eff.frame (fun _ _ => rfl)
      (by
        intro n hn
        simpa [or_comm] using hn)
    have hlink' := key_of_pre_field Market.dex (nd 0) (cpi_market b _) hlink
    have hauth' := key_of_pre_field $authority (nd 2) (cpi_market b _) hauth
    have hpda' := pda_from_dex_key (nd 0) fw hpda
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' : ($amount).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
      have h1 := leV
      rw [da, midD] at h1
      rw [hPre.dexRead]
      exact h1
    refine ⟨b, auth, hlink', hnon, hauth', of_decide_eq_true hpos, of_decide_eq_true hfund, hpda', hleV', hPre, ?_⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [postD, va, da, midD]
      all_goals rfl
    · change Market.read $post (b.dataPtr 1) = _
      rw [postM, midM, ma, cpi_market b]
      all_goals rfl
    · intro hCon
      rw [postD, va, da, midD]
      rw [da, midD] at leV
      rw [midD] at leD
      exact $conserves (Dex.read b.sPre (b.dataPtr 0)) $amount leD leV hCon))
set_option hygiene false in
local macro "prove_market_withdraw" run:ident " with " op:ident bounds:ident policy:ident ix:ident
    handler:ident post:ident " using " writeBucket:ident writeTotal:ident conserves:ident
    " reading " readBucket:ident " auth_field " authority:ident : tactic =>
  `(tactic| (
    unfold $op at $run:ident
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at $run:ident
    obtain ⟨b, nd, $run⟩ := peel_vault_prefix $bounds $run
    dsimp only at $run:ident
    guard $run as len
    check_flags $run b nd as sig wd wa
    pure_step $run with requireWritable_ok_iff .. as _wsrc
    pure_step $run with requireWritable_ok_iff .. as _wvault
    check_state_full $run b nd wd wa as d a fd fa
    pure_step $run with requireKeyEq_ok_iff .. as hlink
    read_authority $run as hnon hauth
    rw [b.sPreCpi_readPubkey] at hnon
    check_transfer $run b nd sig vaultSlots as auth
    vault_amount $run in b from len positive hpos
    read_step $run with $readBucket ..
    guard $run as hfund
    rw [cpi_market b] at hfund
    prove_market_debit $run $ix $handler $policy $post tokens 5 3 4
      quantity (byteArrayReadU64 $ix 1) using $writeBucket $writeTotal $conserves $authority))
private theorem handleWithdrawInsurance_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) post) := by
  prove_market_withdraw h with handleWithdrawInsurance hB hPol ix hCpi post using
    Market.read_after_sub_insurance Dex.read_after_sub_totalInsurance sub_totalInsurance_conserves
    reading Market.get_insurance_ok_iff auth_field Market.insuranceAuth
/-- A signed insurance debit reduces only its market bucket, DEX total, and vault. -/
theorem handleWithdrawInsurance_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance (fun _ => byteArrayReadU64 ix 1) fun amount =>
      (StandardTransfer b 5 3 4 → VaultPost (svm_codec Market) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleWithdrawInsurance_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩
/-- Op 9 (general SPL): signed market insurance withdrawal, native / delegated / any token states. -/
theorem handleWithdrawInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ :=
    handleWithdrawInsurance_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩
/-! ## Track A -/
private theorem handleDepositBuffer_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post ∧
        (Market.readBytes (b.acct 1).data).buffer.toNat + amount.toNat < 2 ^ 64) := by
  prove_market_deposit h with handleDepositBuffer hB hPol ix post using
    Market.read_after_add_buffer Dex.read_after_add_totalBuffer add_totalBuffer_conserves
/-- A direct buffer deposit credits the market bucket and its DEX total. -/
theorem handleDepositBuffer_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount => (StandardTransfer b 3 5 4 →
        VaultPost (svm_codec Market) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, _, _, facts⟩ := handleDepositBuffer_complete hB hPol h
  exact ⟨b, auth, pos, link, status, fun _ => facts.1.2⟩
/-- Op 24 (general SPL): market buffer deposit, native / delegated / any token states. -/
theorem handleDepositBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := handleDepositBuffer_complete hB hPol h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1.1⟩
private theorem handleWithdrawBuffer_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) post) := by
  prove_market_withdraw h with handleWithdrawBuffer hB hPol ix hCpi post using
    Market.read_after_sub_buffer Dex.read_after_sub_totalBuffer sub_totalBuffer_conserves
    reading Market.get_buffer_ok_iff auth_field Market.bufferAuth
/-- A signed buffer debit reduces only its market bucket, DEX total, and vault. -/
theorem handleWithdrawBuffer_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
      (StandardTransfer b 5 3 4 → VaultPost (svm_codec Market) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleWithdrawBuffer_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩
/-- Op 25 (general SPL): signed market buffer withdrawal, native / delegated / any token states. -/
theorem handleWithdrawBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ :=
    handleWithdrawBuffer_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩
private theorem handleClaimReward_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post) := by
  unfold handleClaimReward at h
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  dsimp only at h
  guard h as len
  check_flags h b nd as sig wd wa
  pure_step h with requireWritable_ok_iff .. as _wsrc
  pure_step h with requireWritable_ok_iff .. as _wvault
  check_state_full h b nd wd wa as d a fd fa
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig rewardSlots as auth
  read_authority h as hnon hauth
  rw [b.sPreCpi_readPubkey] at hnon
  replace h := SvmPeel.bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  read_step h with Market.get_rewardAccrued_ok_iff ..
  guard h as hb
  obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
  rw [cpi_market b] at hpos hfund h
  prove_market_debit h ix hCpi hPol post tokens 4 5 3
    quantity (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1)
    using Market.read_after_sub_rewardAccrued Dex.read_after_sub_totalRewards
      sub_totalRewards_conserves Market.rewardRecipient
/-- A signed rewardAccrued debit reduces only its market bucket, DEX total, and vault. -/
theorem handleClaimReward_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      (StandardTransfer b 4 5 3 → VaultPost (svm_codec Market) b 4 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, _, _, _, facts⟩ := handleClaimReward_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, fun _ => facts.2⟩
/-- Op 21 (general SPL): signed market reward claim, native / delegated / any token states. -/
theorem handleClaimReward_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 4 amount (PostGen (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post) := by
  obtain ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts⟩ :=
    handleClaimReward_complete hB hPol h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩
/-! ## Track B -/
/-! ### Portfolio leg-window frame (Op 6 / Op 7 reuse) -/
/-- The leg window `[data+144, data+976)` of the state slot (a portfolio account, slot 1). -/
def PflWinB (b : Slots c metas signers ix pid) (s t : SvmState) : Prop :=
  ∀ x : UInt64, (b.dataPtr 1).toNat + 144 ≤ x.toNat → x.toNat < (b.dataPtr 1).toNat + 976 → t.mem x = s.mem x
private theorem PflWinB.trans {b : Slots c metas signers ix pid} {s t u : SvmState}
    (h : PflWinB b s t) (g : PflWinB b t u) : PflWinB b s u :=
  fun x h1 h2 => (g x h1 h2).trans (h x h1 h2)
private theorem pfl_win_data (b : Slots c metas signers ix pid)
    (nd : b.nonDup 1 = true) (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    {s t : SvmState} {dirty : List Nat} (hc : 1 ∉ dirty)
    (h : MemStackOr s t (b.inDirtyDataSlots dirty)) : PflWinB b s t := by
  have hData := (b.slot_unchanged_of_memStackOr
    (h.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx) nd hc).2
  intro x hlo hhi
  apply (hData x ?_).symm
  rw [hsz]
  unfold inSpan
  change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + 976
  exact ⟨by omega, hhi⟩
/-- A header field write in the portfolio slot leaves the portfolio leg window untouched. -/
private theorem pflB_win_self (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    {off : UInt64} (hfit : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    {s t : SvmState} (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : PflWinB b s t := by
  intro x hx1 hx2
  have dataMem := inAccMem_slot (b := b) (nd 1)
  have hdrMem : inAccMem (b.dataPtr 1) PortfolioHeader.size.toNat := inAccMem_data_sub0 dataMem (by
      rw [hsz1]
      decide)
  have writes : MemStackOr s t (inSpan (b.dataPtr 1) PortfolioHeader.size) := MemStackOr.weaken (fun _ ⟨f, hf, hx⟩ => by
      cases List.mem_singleton.mp hf
      exact (show SpanValid (b.dataPtr 1) PortfolioHeader.size from hdrMem).inSpan_sub hfit hx) hw
  apply writes x
  have h144 : PortfolioHeader.size.toNat = 144 := rfl
  have hlo := hdrMem.1
  rintro (h | hin)
  · omega
  · unfold inSpan at hin
    omega
/-- A transfer footprint (slots `src`, `dst`, both different from slot 1) leaves the leg window untouched. -/
private theorem pflB_win_xfer (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (h1s : (1 : Fin 7) ≠ src) (h1d : (1 : Fin 7) ≠ dst)
    (hS : (b.acct src).data.size = 165) (hD : (b.acct dst).data.size = 165)
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat) {s t : SvmState}
    (hf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) : PflWinB b s t := by
  intro x hx1 hx2
  have hJ := b.slot_info (nd 1)
  simp only [Fin.val_one] at hJ
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hT : portfolioLayout.totalSize.toNat = 976 := by decide
  rw [hT] at hsz1
  have hd1 := slot_data_base b (nd 1)
  simp only [Fin.val_one] at hd1
  refine hf x (by omega) ?_
  intro hF
  have hs := slots_disj b nd h1s
  have hd := slots_disj b nd h1d
  simp only [Fin.val_one] at hs hd
  rcases footGen_fb b nd src dst hF with h | h
  · have := fb_sub_full b hS h
    omega
  · have := fb_sub_full b hD h
    omega
/-- Exported account-level consequence: committed portfolio leg bytes equal the pre-state bytes. -/
def PflLegsB (b : Slots c metas signers ix pid) (post : SvmState) : Prop :=
  ∀ a', (commitTx c metas signers post).accts (b.key 1) = some a' →
    ∀ i, PortfolioHeader.size.toNat ≤ i → i < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data i = byteArrayRead (b.acct 1).data i
private theorem pflB_legs (b : Slots c metas signers ix pid) (nd : b.nonDup 1 = true)
    {post : SvmState} (rd : TxCommitFrame.SlotReadback b post 1)
    (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat) (win : PflWinB b b.sPre post) : PflLegsB b post := by
  intro a' hc i hlo hhi
  rw [rd.lookup] at hc
  cases hc
  have hi : i < (b.acct 1).data.size := by omega
  rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ hi, ← (b.slot_info nd).2.2.2.2.2.2.2.2.2 i hi]
  have hx : (b.dataPtr 1 + UInt64.ofNat i).toNat = (b.dataPtr 1).toNat + i := u64_add_ofNat_toNat_noWrap (by
      have hEnd : (b.dataPtr 1).toNat + (b.acct 1).data.size < 2 ^ 64 := rd.span_valid.2
      omega)
  have h144 : PortfolioHeader.size.toNat = 144 := rfl
  have h976 : portfolioLayout.totalSize.toNat = 976 := rfl
  apply win
  all_goals
    simp only [Fin.val_one, hx]
    omega
local macro "write_add_hw" h:ident "(" nd:term ")" d:ident lemma:term
    " as " eq:ident nowrap:ident frame:ident hwn:ident : tactic =>
  `(tactic| (
    peel $h as r t hw
    obtain ⟨$eq, _, _, $nowrap, $hwn⟩ := ($lemma) _ _ r _ t (StateSlot.span $d) hw
    have $frame := field_frame $d $nd (by decide) $hwn))
private theorem handleDepositCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) post ∧ PflLegsB b post := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  dsimp only at h
  guard h as len
  check_flags h b nd as sig wd wa
  check_state_full h b nd wd wa as d aFull fd fa
  let a : StateSlot b 1 PortfolioHeader.size := ⟨aFull.acct, aFull.present, by
      have := aFull.fits
      exact Nat.le_trans (by decide) this, (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hlink
  check_transfer h b nd sig vaultSlots as auth
  replace h := SvmPeel.bind_loadU64_ok h
  rw [amount_read b (of_decide_eq_true len)] at h
  guard h as hpos
  read_step h with Dex.get_decimals_ok_iff ..
  peel h as ignored t hXfer
  cases ignored
  obtain ⟨eff, _⟩ := transfer_effect_user b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide)
    auth.tokenProgram (preCpi_frame b) (by decide) (by decide)
    hPol (by
      change 449 ≤ STACK_MEM_HI.toNat
      decide) (Nat.le_refl _) hXfer
  write_add_hw h (nd 0) d Dex.read_after_add_vaultBalance as vd ovV fv _hwv
  write_add_hw h (nd 0) d Dex.read_after_add_totalCapital as cd ovC fc _hwc
  write_add_hw h (nd 1) a PortfolioHeader.read_after_add_capital as pd _ovP fp hwp
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := by
    rw [acct_eq aFull.present]
    exact fa.1
  have fdc := fv.trans_same fc
  have frame := writes_join fdc fp
  have hfr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr (3 : Fin 7).val) (b.slotPtr (5 : Fin 7).val) x →
      t.mem x = b.sPre.mem x := fun x hx hn => eff.frame x hx hn
  have preD := keep_xfer (svm_codec Dex) b nd (k := 0) (by decide) (by decide) hfr
      d.span d.fitsPre
  have preP := keep_xfer (svm_codec PortfolioHeader) b nd (k := 1) (by decide)
      (by decide) hfr a.span a.fitsPre
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change PortfolioHeader.read t (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  have postD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdc (by decide) a.span a.fitsPre
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read t (b.dataPtr 1) at midP
  simp only [Fin.val_zero, Fin.val_one] at vd cd pd ovV ovC
  have frameAll : FrameGen b 3 5 [0, 1] b.sPre post := FrameGen.ofPhases (preCpi_frame b) eff.frame frame (by
      intro n hn
      simpa [or_comm] using hn)
  have hSrcSame := agree_between b frame (nd 3) (by decide) (n := 253) (by
    have := eff.srcSize
    omega)
  have hDstSame := agree_between b frame (nd 5) (by decide) (n := 253) (by
    have := eff.dstSize
    omega)
  have hlink' : (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
    replace hlink : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      (b.sPreCpi_readPubkey _ _).symm.trans (hlink.trans (congrArg PortfolioHeader.dex (cpi_header b _)))
    rw [← hlink]
    exact b.lift_read_keyPtr (i := 0) (nd 0)
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have win : PflWinB b b.sPre post := by
    have w1 : PflWinB b b.sPre t := pflB_win_xfer b nd (by decide) (by decide) eff.srcSize eff.dstSize hsz1 hfr
    have w2 := pfl_win_data b (nd 1) hsz1 (by decide) fdc
    exact (w1.trans w2).trans (pflB_win_self b nd hsz1 (by decide) hwp)
  refine ⟨b, auth, of_decide_eq_true hpos, hlink', eff.auth, hPre, ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      hSrcSame hDstSame
    · rw [postD, cd, vd, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [pd, midP, preP]
    · intro hCon
      rw [postD, cd, vd, preD]
      rw [vd, preD] at ovC
      rw [preD] at ovV
      exact add_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) (byteArrayReadU64 ix 1) ovC ovV hCon
  · exact pflB_legs b (nd 1)
      (core_readback b nd eff.srcSize eff.dstSize frameAll (by decide) (by decide) wa) hsz1 win
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol h
  exact ⟨b, auth, pos, link, fun _ => facts.2⟩
/-- Op 6 (general SPL): collateral deposit into a portfolio, native / delegated / any token states.
    Additionally exports that the committed portfolio's leg bytes are unchanged (`PflLegsB`). -/
theorem handleDepositCollateral_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      ((b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      PostGen (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) post ∧ PflLegsB b post := by
  obtain ⟨b, auth, pos, link, transferAuth, pre, facts, legs⟩ := handleDepositCollateral_complete hB hPol h
  exact ⟨b, auth, pos, link, transferAuth, pre, facts.1, legs⟩
/-! ## Track C -/
section TrackC
/-- Track C: a trailing-bytes-only change of a portfolio account keeps every leg slot. -/
theorem portfolio_legs_of_bytes {a a' : ChainAcct}
    (h : ∀ k : Nat, PortfolioHeader.size.toNat ≤ k → k < portfolioLayout.totalSize.toNat →
      byteArrayRead a'.data k = byteArrayRead a.data k) {j : Nat} (hj : j < 8) :
    portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes a.data j := by
  have hH : portfolioLayout.hdr.size.toNat = PortfolioHeader.size.toNat := rfl
  have hS : portfolioLayout.stride.toNat = 104 := by decide
  have hC : portfolioLayout.count.toNat = 8 := by decide
  have hE : portfolioLayout.elem.size.toNat ≤ portfolioLayout.stride.toNat := portfolioLayout.hElemFit
  have hT := portfolioLayout.totalSize_toNat
  have hP : PortfolioHeader.size.toNat = 144 := by decide
  unfold TypedStructArray.readSlotBytes
  have hf : (fun i : Fin portfolioLayout.elem.size.toNat =>
        byteArrayRead a'.data (portfolioLayout.slotOffNat j + i.val)) =
      (fun i : Fin portfolioLayout.elem.size.toNat => byteArrayRead a.data (portfolioLayout.slotOffNat j + i.val)) := by
    funext i
    have hi := i.isLt
    apply h
    · unfold TypedStructArray.slotOffNat
      omega
    · unfold TypedStructArray.slotOffNat
      rw [hT, hC, hS]
      rw [hS] at hE
      omega
  unfold sliceBytes
  rw [hf]
/-- Track C tail of Op 7 (general SPL): capital debit, DEX debit, PDA-signed transfer out of the vault. -/
private theorem wcC_tail (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) (d : StateSlot b 0 Dex.size)
    (a : StateSlot b 1 PortfolioHeader.size) (hsz : (b.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (auth : Authorization b vaultSlots) {amount : UInt64} {fresh post : SvmState}
    (prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots [])) (hPolTail : CpiPolicyAgave pid fresh.cpiHandler)
    (hCaller : fresh.callerProgramId = pubkeyToBytes pid)
    (hLo : 449 ≤ fresh.stackSp.toNat) (hHi : fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (do
      let freeCap ← PortfolioHeader.get_capital (b.dataPtr 1)
      let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (b.dataPtr 1))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (b.dataPtr 1))) PErr.insufficientMargin
      PortfolioHeader.set_capital (b.dataPtr 1) remFree
      let _ ← Dex.sub_totalCapital (b.dataPtr 0) amount
      let _ ← Dex.sub_vaultBalance (b.dataPtr 0) amount
      let dec ← Dex.get_decimals (b.dataPtr 0)
      let bump ← Dex.get_vaultBump (b.dataPtr 0)
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
        (b.slotPtr 3) (b.slotPtr 5) amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump)
        fresh = .ok () post) :
    let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
    amount ≤ p.capital ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
    (b.key 5 ∉ signers → ∃ bump : UInt8, pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
      (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
      (fun p => {p with capital := p.capital - amount}) post ∧
    ∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j := by
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  change PortfolioHeader.read fresh (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  change Dex.read fresh (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  read_step h with PortfolioHeader.get_capital_ok_iff ..
  obtain ⟨hle, h⟩ := SvmPeel.bind_checkedSub64_ok h
  read_step h with PortfolioHeader.get_totalLockedMm_ok_iff ..
  obtain ⟨hov, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  read_step h with PortfolioHeader.get_totalIm_ok_iff ..
  guard h as him
  have hcap : amount ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := by
    rw [← preP]
    exact UInt64.le_iff_toNat_le.mpr hle
  have hmargin : (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - amount.toNat +
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
    have hm := UInt64.le_iff_toNat_le.mp (of_decide_eq_true him)
    rw [MathAuto.toNat_add_eq hov, MathAuto.toNat_sub_eq hle, preP] at hm
    exact hm
  peel h as ignored sp hset
  cases ignored
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  have hmeta : sp.cpiHandler = fresh.cpiHandler ∧ sp.stackSp = fresh.stackSp ∧
      sp.callerProgramId = fresh.callerProgramId := by
    rw [(storeU64_ok_iff ..).mp hset]
    exact ⟨rfl, rfl, rfl⟩
  have fp := field_frame a (nd 1) (by decide) hpRun.2
  subtract_field3 h (nd 0) d Dex.read_after_sub_totalCapital as ca leD fd rd
  subtract_field3 h (nd 0) d Dex.read_after_sub_vaultBalance as va leV fv rv
  read_step h with Dex.get_decimals_ok_iff ..
  read_step h with Dex.get_vaultBump_ok_iff ..
  have hXfer := h
  have fdv := fd.trans_same fv
  have mid := writes_join fp fdv
  have fw := writes_join prep mid
  have hsp := rv.2.1.trans (rd.2.1.trans hmeta.2.1)
  have hCpiPres := (congrArg (CpiPolicyAgave pid) (rv.1.trans (rd.1.trans hmeta.1))).mpr hPolTail
  have hCallerS := rv.2.2.trans (rd.2.2.trans (hmeta.2.2.trans hCaller))
  obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
    auth.tokenProgram fw (by decide) (by decide) hCpiPres hCallerS
    (by
      rw [hsp]
      exact hLo) (by
      rw [hsp]
      exact hHi) hXfer
  have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
  have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fitsPre
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdv (by decide) a.span a.fitsPre
  change Dex.read _ (b.dataPtr 0) = Dex.read fresh (b.dataPtr 0) at midD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at midP
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read post (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at postP
  have hpPost := hpRun.1
  simp only [Fin.val_zero, Fin.val_one] at ca va leD leV hpPost
  have frameAll : FrameGen b 5 3 [0, 1] b.sPre post := FrameGen.ofPhases (ys := []) fw eff.frame (fun _ _ => rfl)
      (by
        intro n hn
        simpa [or_comm] using hn)
  have hpda' := pda_from_dex_key (nd 0) fw hpda
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.present d.span d.fits
  have hleV' : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [ca, midD, preD] at h1
    rw [acct_eq d.present, show Dex.readBytes d.acct.data = Dex.read b.sPre (b.dataPtr 0) from dp0]
    exact h1
  refine ⟨hcap, hmargin, hpda', hleV', ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [postD, va, ca, midD, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [postP, midP, hpPost, preP]
    · intro hCon
      rw [postD, va, ca, midD, preD]
      rw [ca, midD, preD] at leV
      rw [midD, preD] at leD
      exact sub_totalCapital_conserves (Dex.read b.sPre (b.dataPtr 0)) amount leD leV hCon
  · have rd := core_readback b nd eff.srcSize eff.dstSize frameAll
      (i := 1) (by decide) (by decide) a.writable
    have w1 := pfl_win_data b (nd 1) hsz (by decide) prep
    have w2 := pflB_win_self b nd hsz (by decide) hpRun.2
    have w3 := pfl_win_data b (nd 1) hsz (by decide) fdv
    have w4 := pflB_win_xfer b nd (by decide) (by decide) eff.srcSize eff.dstSize hsz eff.frame
    have bytes := pflB_legs b (nd 1) rd hsz (((w1.trans w2).trans w3).trans w4)
    exact ⟨_, rd.lookup, fun _ hj => portfolio_legs_of_bytes (bytes _ rd.lookup) hj⟩
private theorem handleWithdrawCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  unfold handleWithdrawCollateral at h
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨a0, a1, a2, a3, a4, a5, a6, tr, cnt, ixS, ip⟩, sp, hp, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  dsimp only at h
  guard h as len
  check_flags h b nd as sig wd wa
  check_state_full h b nd wd wa as d aFull fd fa
  let a : StateSlot b 1 PortfolioHeader.size := ⟨aFull.acct, aFull.present, Nat.le_trans (by decide) aFull.fits,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  pure_step h with requireKeyEq_ok_iff .. as hLink
  pure_step h with requireKeyEq_ok_iff .. as hOwner
  check_transfer h b nd sig vaultSlots as auth
  vault_amount h in b from len positive hpos
  peel h as cur clk hClk
  have ⟨hSlot, hClkSp, hClkCpi, _, _⟩ := getClockSlot_full rfl
    ((kernel_getClock_iff ..).mp hClk)
  subst cur
  peel h as fc sa hAlloc
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hfcp : fc = contextPtr := by
    rw [hfc, hClkSp]
    rfl
  clear hfc
  subst fc
  let count := UInt64.ofNat (b.specs.length - 7)
  let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
  iterate 5 svm_peel h
  peel h as ignored fresh hFresh
  cases ignored
  have ⟨ff, hfresh⟩ := all_fresh (f := b.dataPtr 1) (ctx := contextPtr) (i := 0)
    (cur := c.slot) (s := contextState clk b.progIdPtr start count)
    (show SpanValid (b.dataPtr 1) portfolioLayout.totalSize from aFull.span)
    (contextWords clk b.progIdPtr start count) (by decide) (by decide)
    (by
      change 320 ≤ contextPtr.toNat
      decide)
    (by
      change contextPtr.toNat ≤ STACK_MEM_HI.toNat
      decide) (Nat.le_refl _) hFresh
  have setupFrame := clock_context_frame rfl hClk b.progIdPtr start count
  have prep : MemStackOr b.sPre fresh (b.inDirtyDataSlots []) :=
    fun x hx => ((setupFrame.trans ff).above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs))).trans
      (congrFun (b.sPreCpi_mem _) x)
  have hLo := ff.stack.1
  have hHi := ff.stack.2
  change contextPtr.toNat - 320 ≤ fresh.stackSp.toNat at hLo
  change fresh.stackSp.toNat ≤ contextPtr.toNat at hHi
  have hBound : 449 ≤ contextPtr.toNat - 320 := by decide
  have hTop : contextPtr.toNat ≤ STACK_MEM_HI.toNat := by decide
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have hCallerF : fresh.callerProgramId = pubkeyToBytes pid := ff.caller.trans (setupFrame.caller.trans hCaller0)
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨hcap, hmargin, hpda, hleV, hpost, hlegs⟩ := wcC_tail b nd d a hPre.stSize auth
    (amount := byteArrayReadU64 ix 1) prep
    (by
      rw [ff.cpi.trans hClkCpi]
      exact hPol) hCallerF (by omega) (by omega) h
  refine ⟨b, auth, of_decide_eq_true hpos, hcap, hpda, hleV, hPre, hpost, hlegs, ?_, ?_, hmargin, ?_⟩
  · exact key_of_pre_field PortfolioHeader.dex (nd 0) (cpi_header b _) hLink
  · exact key_of_pre_field PortfolioHeader.owner (nd 2) (cpi_header b _) hOwner
  · intro j hj hjl
    dsimp only
    intro ha hs
    have eqLeg := leg_kept aFull.span (UInt64.lt_iff_toNat_lt.mp hjl) (Nat.le_refl _) setupFrame
    replace eqLeg : Leg.read (contextState clk b.progIdPtr start count) (legPtrAt (b.dataPtr 1) j) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 1) j) := eqLeg.trans (cpi_leg b _)
    obtain ⟨hr, hb, hl, checked, he, hm, ht⟩ := hfresh j hj hjl (eqLeg ▸ ha) (eqLeg ▸ hs)
    rw [eqLeg] at hr hb hl he
    exact ⟨hr, hb, hl, checked, he, fun x hx =>
      let above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide) hx
      (hm x hx).trans ((setupFrame.above x above).trans
        (congrFun (b.sPreCpi_mem _) x)), ht⟩
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh, fun _ => facts.2⟩
/-- Op 7 (general SPL): signed collateral withdrawal, native / delegated / any token states.
    Exports the pre/post records, the PDA-derivation fact, and that the portfolio legs are untouched. -/
theorem handleWithdrawCollateral_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      PostGen (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) post ∧
      ∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j =
          portfolioLayout.readSlotBytes (b.acct 1).data j := by
  obtain ⟨b, auth, pos, funded, pda, vaultFunds, pre, facts, legs, _, _, _, _⟩ :=
    handleWithdrawCollateral_complete hB hPol h
  exact ⟨b, auth, pos, funded, pda, vaultFunds, pre, facts.1, legs⟩
end TrackC
end Percolator.Verify.TypedVaultSpecs
