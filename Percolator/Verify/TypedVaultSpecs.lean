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
import LeanSVM.Verify.SplTransferAuto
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
private theorem bindRead {α β : Type} {get : SolanaM α} {next : α → SolanaM β} {s t : SvmState} {v : α} {r : β}
    (run : (get >>= next) s = .ok r t) (read : ∀ a u, get s = .ok a u → a = v ∧ u = s) :
    next v s = .ok r t := by
  obtain ⟨a, u, step, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := read a u step
  exact tail
theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔ accKey s tok = splTokenProgId ∧ s' = s := by
  simp [checkTokenProg, accKey, readPubkey, splTokenProgId, bind_ok_iff, loadU64_ok_iff,
    require_ok_iff, SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3, and_assoc]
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
  iterate 3 svm_peel h
  obtain ⟨⟨⟩, mid, token, tail⟩ := (bind_ok_iff ..).mp h
  obtain ⟨ht, state⟩ := (kernel_checkToken_iff ..).mp token
  subst mid
  obtain ⟨hm, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok tail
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
private theorem vaultFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (b.sPreCpi hCpi) = .ok r s) :
    b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (b.sPreCpi hCpi) = .ok r s := by
  obtain ⟨sig, run⟩ := PeelFrameAuto.bind_checkSigner_ok run
  obtain ⟨dex, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨state, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  exact ⟨(b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp sig, (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp dex,
    (b.slot_info (nd 1)).2.2.2.2.2.2.2.2.1.mp state, run⟩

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
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem codec_pre {α : Type} (codec : TypedStructCodec α) (b : Slots c metas signers ix pid)
    {i : Fin 7} (nd : b.nonDup i = true) (hv : SpanValid (b.dataPtr i.val) codec.size)
    (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes (b.acct i).data = codec.read b.sPre (b.dataPtr i.val) :=
  codec.readBytes_eq hv fun j hj => ((b.slot_info nd).2.2.2.2.2.2.2.2.2 j (Nat.lt_of_lt_of_le hj hs)).symm

private theorem keep_after_write {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) {i j : Fin 7} (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (b.inDirtyDataSlots [j.val])) (hne : i ≠ j)
    (hv : SpanValid (b.dataPtr i.val) codec.size) (hs : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local hv (AgaveAuto.cleanSlot_unchanged (dirty := [j]) hf
    (FrameAuto.slot_data_span nd (by omega)) nd (by simpa using hne))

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
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩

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
private structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) : Prop where
  present : c.accts (b.key i) = some (b.acct i)
  fits : sz.toNat ≤ (b.acct i).data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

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
  b.dirty_of_fieldWrite nd (by simp) d.span d.fits fit h
private theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List Nat} (h : MemStackOr s t (b.inDirtyDataSlots xs)) (g : MemStackOr t u (b.inDirtyDataSlots ys)) :
    MemStackOr s u (b.inDirtyDataSlots (xs ++ ys)) :=
  (widen_data b h fun _ => List.mem_append_left _).trans_same
    (widen_data b g fun _ => List.mem_append_right _)
private theorem checkedTransfer {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) :
    Authorization b sl ∧ tail (b.sPreCpi hCpi) = .ok () t := by
  obtain ⟨⟨⟩, mid, checked, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨ht, hm, hv, same⟩ := checkVault_ok checked
  subst mid
  exact ⟨authorization nd sl signer ((accKey_cpi b _).symm.trans ht)
    ((accKey_cpi b _).symm.trans (hm.trans (congrArg Dex.quoteMint (cpi_dex b _))))
    ((accKey_cpi b _).symm.trans (hv.trans (congrArg Dex.vaultPda (cpi_dex b _)))) distinct,
    (PeelFrameAuto.bind_requireKeyNe_ok next).2⟩
/-- A checked field write supplies a record equation, arithmetic bound, and canonical slot frame. -/
private theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat) :
    ∃ v t, read t ∧ bound ∧ MemStackOr s t (b.inDirtyDataSlots [i.val]) ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨after, _, _, checked, raw⟩ := spec v t write
  exact ⟨v, t, after, checked, field_frame slot nd fit raw, raw, write, next⟩
/-- Account bytes of `serializeTx` and `serializeTxWithCpi` are the same state. -/
private theorem preCpi_frame (b : Slots c metas signers ix pid) :
    MemStackOr b.sPre (b.sPreCpi hCpi) (b.inDirtyDataSlots []) :=
  fun _ _ => rfl
private theorem stack_lower {s : SvmState} (h : s.stackSp = STACK_MEM_HI) : 449 ≤ s.stackSp.toNat := by
  rw [h]
  decide
private theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  replace run := bindRead run fun _ _ test => (PeelFrameAuto.pubkeyIsZero_ok_iff ..).mp test
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok run
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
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
private theorem ceilFrame {a b d r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b d s = .ok r t) : FreshFrame 8 s t := by
  have runtime := SvmMetaPres.mdc a b d
  have run : (mulDiv64Ceil a b d >>= pure) s = .ok r t :=
    (bind_ok_iff ..).mpr ⟨r, t, h, rfl⟩
  obtain ⟨_, _, _, _, _, frame, stack, tail⟩ := SymExec.step_mulDiv64Ceil lo run
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp tail
  exact ⟨stack, SvmMetaPres.cpiHandler runtime h, SvmMetaPres.callerProgramId runtime h,
    fun x hx => frame.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩
private theorem marginAdl_frame {eff oi raw price bps floor result : UInt64} {s t : SvmState}
    (lo : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor eff oi raw price bps floor s = .ok result t) : FreshFrame 16 s t := by
  unfold computeMarginWithAdlFloor computeMarginReq at h
  by_cases hz : (eff == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨_, rfl⟩ := h
    exact FreshFrame.refl _ _
  · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, compute, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, first, second⟩ := (bind_ok_iff ..).mp compute
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp (bind_checkedAdd64_ok tail).2
    have frame := ceilFrame (by omega) first
    have := frame.stack.1
    exact frame.trans (ceilFrame (by omega) second)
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
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec h
  obtain ⟨_, s1, quantity, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, mm, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  obtain ⟨_, _, im, tail⟩ := (bind_ok_iff ..).mp h
  replace tail := SvmPeel.bind_loadU64_ok tail
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp tail
  have first := effQtyCeil_frame (by omega) quantity
  have stack := first.stack.1
  have both := first.trans (marginAdl_frame (by omega) mm)
  have stack := both.stack.1
  exact ⟨both.trans (marginAdl_frame (by omega) im), hkey, hreq, hreq_1, bank, funding, oracle⟩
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
  replace h := LeanSVM.Verify.bind_pure_ok h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨m, sm, hfind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hnon, tail⟩ := SvmPeel.bind_require_ok h
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, found⟩ := TypedTradeAndLiqSpecs.findMktInTrailLoop_readback hfind
    obtain ⟨hk, hnd⟩ := found hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg lo tail
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    replace h := LeanSVM.Verify.bind_pure_ok h
    obtain ⟨hfalse, h⟩ := SvmPeel.bind_require_ok h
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
          obtain ⟨hslot, h⟩ := SvmPeel.bind_require_ok h
          replace h := bind_loadU8_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          obtain ⟨hlock, h⟩ := SvmPeel.bind_require_ok h
          obtain ⟨ignored, mid, hcheck, h⟩ := (bind_ok_iff ..).mp h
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

open LeanSVM.Verify.SplTransferAuto

/-- The SPL receipt together with its interpretation at the serialized account keys. -/
private structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  spl : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  mintKey : accKey s (b.slotPtr mint.val) = b.key mint
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcRead : VaultTokenFields.read s (b.dataPtr src.val) = VaultTokenFields.readBytes (b.acct src).data
  dstRead : VaultTokenFields.read s (b.dataPtr dst.val) = VaultTokenFields.readBytes (b.acct dst).data
  distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val)
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1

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

private theorem slotFlags {b : Slots c metas signers ix pid} {i : Fin 7} (nd : b.nonDup i = true)
    {s : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) :
    (s.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ signers) ∧
    (s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (b.key i) = true) := by
  have span := (inAccMem_slot (b := b) nd).spanValid (sz := 88) (by
    change 88 ≤ 88 + _ + _
    omega)
  have same := HdrEq.of_unchanged span (b.hdr_unchanged_of_inDirtyDataSlots pre nd)
  rw [same.isSigner, same.isWritable]
  exact ⟨(b.slot_info nd).2.2.2.2.2.2.2.1, (b.slot_info nd).2.2.2.2.2.2.2.2.1⟩

/-- Core: the state-level transfer facts become `TokenEffectGen` over the pre-state `ChainAcct`s. -/
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hsrc : src.val ∉ dirty) (hdst : dst.val ∉ dirty) {amount : UInt64}
    (distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val))
    (post : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val)
      (b.slotPtr auth.val) amount) : TokenEffectGen b src dst mint auth amount s t := by
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, _, _, ms, md⟩ := post.pre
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
  have reads (i : Fin 7) (clean : i.val ∉ dirty) (sz : (b.acct i).data.size = 165) :
      VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data := by
    have prior := agree_between b pre (nd i) clean (n := 253) (sz ▸ by decide)
    exact (token_readback b (nd i) sz fun off h =>
      ((info i).2.2.2.2.2.2.2.2.2 off (sz ▸ h)).symm.trans ((prior _ (token_byte_in_slot b (nd i) h)).symm)).symm
  have rS := reads src hsrc szS
  have rD := reads dst hdst szD
  have key (i : Fin 7) := (slotHdr i).1
  refine ⟨post, szS, szD, (slotFlags (nd src) pre).2.mp hSW, (slotFlags (nd dst) pre).2.mp hDW,
    (slotHdr src).2.1.symm.trans hSO, (slotHdr dst).2.1.symm.trans hDO, key mint, ?_, ?_, rS, rD, distinct, ?_⟩
  · have h : splMint s (b.slotPtr src.val) = (b.acct src).splMint := congrArg VaultTokenFields.mint rS
    simp only [splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at h
    exact h.symm.trans (ms.trans (key mint))
  · have h : splMint s (b.slotPtr dst.val) = (b.acct dst).splMint := congrArg VaultTokenFields.mint rD
    simp only [splMint, SPL_TOKEN_MINT_OFF, u64_add_0] at h
    exact h.symm.trans (md.trans (key mint))
  · exact (post.distinct distinct).1.imp
      (fun h => (congrArg VaultTokenFields.wallet rS).symm.trans (h.trans (key auth)))
      ((congrArg VaultTokenFields.delegateOpt rS).symm.trans ·)
private theorem TokenEffectGen.of_mem {b : Slots c metas signers ix pid} {s u t : SvmState}
    {src dst mint auth : Fin 7} {amt : UInt64} (receipt : TokenEffectGen b src dst mint auth amt s t)
    (same : s.mem = u.mem) : TokenEffectGen b src dst mint auth amt u t := by
  cases s
  cases u
  cases same
  exact { receipt with spl := { receipt.spl with effect := receipt.spl.effect } }

/-- User-signed `TransferChecked` between two clean slots: model-free effect and signer fact. -/
private theorem transfer_effect_user (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {amount : UInt64} {dec : UInt8}
    {t : SvmState} (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount b.sPre t := by
  have pre := preCpi_frame (hCpi := hCpi) b
  have ctx := xfer_pre b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide) htok pre
  have caller : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid := rfl
  have pol : CpiPolicyAgave (bytesToPubkey (b.sPreCpi hCpi).callerProgramId) (b.sPreCpi hCpi).cpiHandler := by
    rwa [caller, bytesToPubkey_pubkeyToBytes]
  have post := spl_transfer_checked_postgen_spec pol
    ⟨show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  have eff := xfer_core b nd pre (by decide) (by decide) ctx.distinct post.1
  exact eff.of_mem (b.sPreCpi_mem hCpi)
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
  have ctx := xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  have pol : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler := by
    rwa [hCaller, bytesToPubkey_pubkeyToBytes]
  have info := b.slot_info (nd 0)
  have end0 := info.2.1
  have hk := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
  have seedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr (0 : Fin 7).val)).toNat := by
    rw [hk]
    have := info.1
    omega
  obtain ⟨post, _, priv, _⟩ := spl_transfer_checked_signed_postgen_spec pol ⟨hlo, hhi⟩
    (TransferGeometry.of_context ctx).1 seedLo (b.keyPtr_spanValid (nd 0)).2 (fun _ => ctx.disjoint) run
  refine ⟨xfer_core b nd pre hsrc hdst ctx.distinct post, fun hn => ?_⟩
  have hz := Classical.not_not.mp (mt (slotFlags (nd auth) pre).1.mp hn)
  have pda := (priv.2.2 hz).1
  rwa [hCaller, (b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))).1] at pda
/-- A write footprint made of dirty data slots and the transfer footprint. -/
private abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (dirty : List Nat)
    (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots dirty x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private structure TransferCommitFrame (b : Slots c metas signers ix pid) (src dst : Fin 7)
    (t post : SvmState) : Prop where
  writes : FrameGen b src dst [0, 1] b.sPre post
  source : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x
  destination : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x

private theorem TokenEffectGen.deposit {b : Slots c metas signers ix pid} {t post : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b 3 5 4 2 amount b.sPre t) (nd : ∀ i, b.nonDup i = true)
    {dirty : List Nat} (tail : MemStackOr t post (b.inDirtyDataSlots dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : TransferCommitFrame b 3 5 t post := by
  have writes := widen_data b tail sub
  refine ⟨fun x hx h => (AccountFrame.ofWrites writes x hx (not_or.mp h).1).trans
    (eff.spl.frame x hx (not_or.mp h).2), ?_, ?_⟩
  · exact agree_between b writes (nd 3) (by decide) (eff.srcSize ▸ by decide)
  · exact agree_between b writes (nd 5) (by decide) (eff.dstSize ▸ by decide)

private theorem TokenEffectGen.withdraw {b : Slots c metas signers ix pid} {src dst mint auth : Fin 7}
    {s post : SvmState} {amount : UInt64} (eff : TokenEffectGen b src dst mint auth amount s post)
    {dirty : List Nat} (pre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : TransferCommitFrame b src dst post post :=
  ⟨fun x hx h => (eff.spl.frame x hx (not_or.mp h).2).trans
    (AccountFrame.ofWrites (widen_data b pre sub) x hx (not_or.mp h).1), fun _ _ => rfl, fun _ _ => rfl⟩

private theorem tokenWritesWithin (b : Slots c metas signers ix pid) {j : Fin 7} (nd : b.nonDup j = true)
    (k : UInt64) (fit : 64 + k.toNat ≤ 10240) :
    FrameAuto.WithinSlot b j (b.dataPtr j.val + 64) k ∧
      FrameAuto.WithinSlot b j (b.slotPtr j.val + ABI.accLamportsOffset) 8 :=
  ⟨FrameAuto.slot_data_subspan nd (by
    change 64 + k.toNat ≤ (b.acct j).data.size + 10240
    omega), FrameAuto.slot_subspan nd (by
    change 80 ≤ 88 + _ + _
    omega)⟩

private theorem avoids_transfer_slot (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst i : Fin 7} {p w : Ptr}
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (ht : i ≠ dst) :
    Avoids p w (SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val)) := by
  obtain ⟨sd, sl⟩ := tokenWritesWithin b (nd src) 65 (by decide)
  obtain ⟨dd, dl⟩ := tokenWritesWithin b (nd dst) 8 (by decide)
  exact Avoids.spans₄ (FrameAuto.slots_disjoint within sd hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within dd ht (nd i) (nd dst))
    (FrameAuto.slots_disjoint within sl hs (nd i) (nd src))
    (FrameAuto.slots_disjoint within dl ht (nd i) (nd dst))

private theorem core_readback (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7}
    {dirty : List Nat} {post : SvmState} (frame : FrameGen b src dst dirty b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ ?_).1
  intro x hx
  have header := FrameAuto.slot_base_span (b := b) (i := i) (w := 88) (by
    change 88 ≤ 88 + _ + _
    omega)
  apply (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) ?_).symm
  refine not_or.mpr ⟨?_, avoids_transfer_slot b nd header hSrc hDst x hx⟩
  rintro ⟨j, _, hj, inside⟩
  have base := slot_data_base b hj
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpanNat at inside
  unfold inSpan at hx
  by_cases eq : i = j
  · subst j
    omega
  · rcases TxCommitFrame.slotDisjoint eq (nd i) hj with h | h <;> omega

private theorem mintMagic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
  suffices ∀ (v : UInt64), (v <<< 32).toUInt32 = 0 by rw [this, UInt32.or_zero]
  intro v
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp [UInt64.toBitVec_toUInt32]

/-- Chain-level readback of a transferred token slot, expressed through the transfer's post state `t`. -/
private theorem tok_commit (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {post t : SvmState} (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner)
    (mint : splMint t (b.slotPtr i.val) = (b.acct i).splMint)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
      a'.splAmount = splBalance t (b.slotPtr i.val) ∧ a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
      a'.splState = splState t (b.slotPtr i.val) ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 := by
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := hSame
  have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b) (i := i) (w := 253)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner
  let a := readChainAcctFromSlot post (b.key i) (b.slotPtr i.val) (b.acct i).executable
  have bytes : a.data = readByteArray post (b.dataPtr i.val) 165 := by
    change readByteArray post _ (post.readU64 _).toNat = _
    rw [len]
    rfl
  have fields := token_readback b nd hz (data := a.data) fun off fit =>
    (bytes ▸ byteArrayRead_readByteArray post _ 165 off fit).trans (hSame _ (token_byte_in_slot b nd fit))
  have postMint : a.splMint = splMint t (b.slotPtr i.val) := congrArg VaultTokenFields.mint fields
  have kept := postMint.trans mint
  exact ⟨a, commitTx_writable_at_slot c metas signers post hw (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd),
    own, bytes ▸ readByteArray_size .., postMint, congrArg VaultTokenFields.wallet fields,
    congrArg VaultTokenFields.amount fields, congrArg VaultTokenFields.delegateOpt fields,
    congrArg VaultTokenFields.state fields,
    (mintMagic a).symm.trans ((congrArg (fun k : Pubkey => k.w0.toUInt32) kept).trans (mintMagic _))⟩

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
/-- Decode a checked state slot and continue execution in the same serialized state. -/
private theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨⟩, mid, check, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hOwner, hLen, hMagic, hState⟩ := (verify_checkOwnedMagic_ok_iff ..).mp check
  subst mid
  rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey] at hOwner
  rw [b.sPreCpi_readU64] at hLen
  rw [b.sPreCpi_readU32] at hMagic
  have owner : accOwner b.sPre (b.slotPtr i.val) = pid := hOwner.trans b.lift_progId
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot nd hsz owner hLen hMagic
  obtain rfl := (acct_eq ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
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
  have inside (i : Fin 7) (hi : i.val ∈ [src.val, dst.val]) {p w} (fit : FrameAuto.WithinSlot b i p w)
      (atByte : inSpan p w x) : b.inDirtySlots [src.val, dst.val] x := by
    refine ⟨i, hi, nd i, ?_⟩
    unfold FrameAuto.WithinSlot FrameAuto.slotSize at fit
    exact ⟨Nat.le_trans fit.1 atByte.1, Nat.lt_of_lt_of_le atByte.2 fit.2⟩
  obtain ⟨sd, sl⟩ := tokenWritesWithin b (nd src) 65 (by decide)
  obtain ⟨dd, dl⟩ := tokenWritesWithin b (nd dst) 8 (by decide)
  rcases hx with hs | hd | hs | hd
  · exact inside src (by simp) sd hs
  · exact inside dst (by simp) dd hd
  · exact inside src (by simp) sl hs
  · exact inside dst (by simp) dl hd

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

private theorem commit_other {b : Slots c metas signers ix pid} (dirty : List (Fin 7)) {post : SvmState}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots (dirty.map Fin.val) x → post.mem x = b.sPre.mem x)
    {key : Pubkey} (clean : key ∉ dirty.map b.key) :
    (∀ a, c.accts key = some a → (commitTx c metas signers post).accts key = some a) ∧
    (c.accts key = none → ∀ a, (commitTx c metas signers post).accts key = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := dirty.map Fin.val)
    (dirty := fun k => k ∈ dirty.map b.key) fun i hi => by
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
      exact (Fin.ext eq : j = i) ▸ List.mem_map_of_mem hj
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    apply commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post (dirty.map Fin.val) b.hB
    · exact fun x hlo h => frame x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx
    · intro j _ _ hk hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact clean ((show b.key i = key from hk) ▸ List.mem_map_of_mem hi)
    · intro missing
      cases ha.symm.trans missing
  · exact commitTx_preserves_universal_acct_pred
      (fun k a => c.accts k = none → k ∉ dirty.map b.key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frame (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim)
      key a ha absent clean

private theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (eff : TokenEffectGen b src dst mint auth amount s t) (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : TransferCommitFrame b src dst t post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)))
    :
    VaultResult codec b src dst mint amount du au post := by
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
    Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have ap := codec_pre codec b (nd 1) a.span a.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback b nd frame.writes
    (different (i := 0) (by decide) hsrcN) (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback b nd frame.writes
    (different (i := 1) (by decide) hsrcN) (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have har : codec.readBytes a'.data = codec.read post (b.dataPtr 1) := rbA.readStruct codec a.fits
  have srcMint := eff.spl.srcMint.trans eff.mintKey
  have dstMint := eff.spl.dstMint.trans eff.mintKey
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg⟩ :=
    tok_commit b (nd src) eff.srcSize eff.srcWritable eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm)
      (srcMint.trans eff.srcMintPre.symm) frame.source
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg⟩ :=
    tok_commit b (nd dst) eff.dstSize eff.dstWritable eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm)
      (dstMint.trans eff.dstMintPre.symm) frame.destination
  obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
  have srcBal : splBalance s (b.slotPtr src.val) = (b.acct src).splAmount :=
    congrArg VaultTokenFields.amount eff.srcRead
  have dstBal : splBalance s (b.slotPtr dst.val) = (b.acct dst).splAmount :=
    congrArg VaultTokenFields.amount eff.dstRead
  rw [srcBal] at funded debit
  rw [dstBal] at noOverflow credit
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := har.trans (ha.trans (congrArg au ap.symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  have other k (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :=
    commit_other [0, 1, src, dst] (frame.writes.fullSlots nd) (key := k) (by simp [h0, h1, hs, ht])
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨?_, hd, ha, hc, ⟨d', rbD.lookup, dexRead⟩, fun h => ⟨d', rbD.lookup, conRead h⟩, ⟨a', rbA.lookup, stRead⟩,
    ⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc2, noOverflow, hda'.trans credit⟩, untouched⟩
  refine ⟨frame.writes, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner,
    eff.srcMintPre, eff.dstMintPre,
    ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    ⟨s', hsc, hso, hssz, hsm.trans srcMint, hsw.trans (eff.spl.srcOwnerKept.trans
        (congrArg VaultTokenFields.wallet eff.srcRead)), hss.trans eff.spl.srcState,
      fun h0 => hsd.trans (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans h0)),
      funded, hsa.trans debit, hsmg⟩,
    ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans dstMint, hdw'.trans (eff.spl.dstOwnerKept.trans
        (congrArg VaultTokenFields.wallet eff.dstRead)), hds'.trans eff.spl.dstState,
      hdd'.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead)),
      noOverflow, hda'.trans credit, hdmg⟩,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩
private theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) := by
  have within := FrameAuto.slot_data_span (w := codec.size) (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))
  have avoid := avoids_transfer_slot b nd within hs ht
  exact codec.read_local d.span fun x hx =>
    (eff.spl.frame x (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1)) (avoid x hx)).symm
private theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List Nat}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (b.inDirtyDataSlots dirty)) {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) := by
  intro hn
  have hKey := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  exact ⟨bump, hKey ▸ hpda hn⟩
private theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  replace run := SvmPeel.bind_loadU64_ok run
  rw [amount_read b len] at run
  obtain ⟨pos, tail⟩ := SvmPeel.bind_require_ok run
  exact ⟨of_decide_eq_true pos, tail⟩
private theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX)
    (hState : (b.acct 1).data.size = sz.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = magic) : PreGen codec b sz magic :=
  ⟨hDex.2.1, hDex.1, hDex.2.2, codec_pre (svm_codec Dex) b (nd 0) d.span d.fits,
    hState.2.1, hState.1, hState.2.2, codec_pre codec b (nd 1) a.span a.fits, d.present, a.present⟩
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
/-- Both market deposit handlers use the same transfer, checked record writes, and commit. -/
private theorem marketDeposits (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState} :
    (handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
        (fun m => {m with insurance := m.insurance + amount}) post ∧
        (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64)) ∧
    (handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (VaultResult (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post ∧
        (Market.readBytes (b.acct 1).data).buffer.toNat + amount.toNat < 2 ^ 64)) := by
  constructor
  all_goals intro run
  case' left => unfold handleDepositInsurance at run
  case' right => unfold handleDepositBuffer at run
  all_goals
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    dsimp only at run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    replace run := bindRead run fun _ _ step => (Market.get_status_ok_iff ..).mp step
    obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    replace run := bindRead run fun _ _ step => (Dex.get_decimals_ok_iff ..).mp step
    obtain ⟨ignored, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
    cases ignored
    have eff := transfer_effect_user b nd auth.tokenProgram hPol hXfer
  case' left =>
    obtain ⟨_, _, ma, ovM, fm, _writes, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span) (by decide)
    obtain ⟨_, _, da, ovD, fd', _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span) (by decide)
  case' right =>
    obtain ⟨_, _, ma, ovM, fm, _writes, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span) (by decide)
    obtain ⟨_, _, da, ovD, fd', _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span) (by decide)
  all_goals
    obtain ⟨_, _, va, ovV, fv, _writes, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span) (by decide)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    have fdv := fd'.trans_same fv
    have frame := writes_join fm fdv
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
    change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
    change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fits
    have postM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fits
    change Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) at midD
    change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    have frameAll := eff.deposit nd frame (by simp [or_comm])
    have hlink' := key_of_pre_field Market.dex (nd 0) (cpi_market b _) hlink
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have status := ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp
    have hStRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
    refine ⟨b, auth, hpos, hlink', status, eff.auth, hPre, ?_, by rwa [hStRead, ← preM]⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [va, da, midD, preD]
    · change Market.read post (b.dataPtr 1) = _
      rw [postM, ma, preM]
    · intro hCon
      rw [va, da, midD, preD]
      rw [da, midD, preD] at ovV
      rw [midD, preD] at ovD
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_add_toNat_noWrap ovD, u64_add_toNat_noWrap ovV]
      dsimp only
      omega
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
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := (marketDeposits hB hPol).1 h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1.1, facts.2⟩
private theorem sub_runtime3 {base off amount err result : UInt64} {s t : SvmState}
    (h : LeanSVM.subU64At base off amount err s = .ok result t) :
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp ∧ t.callerProgramId = s.callerProgramId := by
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl⟩
private theorem marketDebits (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState} :
    (handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) post)) ∧
    (handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
    ∃ b : Slots c metas signers ix pid,
      MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 5 amount (VaultResult (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) post)) ∧
    (handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
    ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post)) := by
  refine ⟨?insurance, ?buffer, ?reward⟩
  all_goals intro run
  case' insurance => unfold handleWithdrawInsurance at run
  case' buffer => unfold handleWithdrawBuffer at run
  case' reward => unfold handleClaimReward at run
  all_goals
    simp only [VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    dsimp only at run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    let sl := vaultSlots
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    replace run := SvmPeel.bind_loadU64_ok run
    rw [amount_read b (of_decide_eq_true len)] at run
    replace run := bindRead run fun _ _ step => (Market.get_rewardAccrued_ok_iff ..).mp step
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    rw [cpi_market b] at hpos hfund run
    let sl := rewardSlots
  case' insurance =>
    replace run := bindRead run fun _ _ step => (Market.get_insurance_ok_iff ..).mp step
    let authority := Market.insuranceAuth
  case' buffer =>
    replace run := bindRead run fun _ _ step => (Market.get_buffer_ok_iff ..).mp step
    let authority := Market.bufferAuth
  case' insurance | buffer =>
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [cpi_market b] at hfund
  case' insurance =>
    obtain ⟨_, _, ma, _leM, fm, _, write, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_sub_insurance (b.dataPtr 1) _ _ v _ t a.span) (by decide)
    have rm := sub_runtime3 write
    obtain ⟨_, _, da, leD, fd', _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_totalInsurance (b.dataPtr 0) _ _ v _ t d.span) (by decide)
    have rd := sub_runtime3 write
  case' buffer =>
    obtain ⟨_, _, ma, _leM, fm, _, write, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_sub_buffer (b.dataPtr 1) _ _ v _ t a.span) (by decide)
    have rm := sub_runtime3 write
    obtain ⟨_, _, da, leD, fd', _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_totalBuffer (b.dataPtr 0) _ _ v _ t d.span) (by decide)
    have rd := sub_runtime3 write
  case' reward =>
    let authority := Market.rewardRecipient
    obtain ⟨_, _, ma, _leM, fm, _, write, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_sub_rewardAccrued (b.dataPtr 1) _ _ v _ t a.span) (by decide)
    have rm := sub_runtime3 write
    obtain ⟨_, _, da, leD, fd', _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_totalRewards (b.dataPtr 0) _ _ v _ t d.span) (by decide)
    have rd := sub_runtime3 write
  all_goals
    obtain ⟨_, _, va, leV, fv, _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span) (by decide)
    have rv := sub_runtime3 write
    replace run := bindRead run fun _ _ step => (Dex.get_decimals_ok_iff ..).mp step
    replace run := bindRead run fun _ _ step => (Dex.get_vaultBump_ok_iff ..).mp step
    have hXfer := run
    have fdv := fd'.trans_same fv
    have fw := writes_join (preCpi_frame b) (writes_join fm fdv)
    have hsp : _ = STACK_MEM_HI := rv.2.1.trans (rd.2.1.trans rm.2.1)
    have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
      (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
    have ready := stack_lower hsp
    obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
      (mint := sl.mint) (auth := sl.vault)
      (by decide) auth.tokenProgram fw (by decide) (by decide)
      (by
        rw [rv.1.trans (rd.1.trans rm.1)]
        exact hPol)
      (rv.2.2.trans (rd.2.2.trans (rm.2.2.trans hCaller0)))
      ready (by
        rw [hsp]
        exact Nat.le_refl _) hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
    have midD := keep_after_write (svm_codec Dex) b (nd 0) fm (by decide) d.span d.fits
    have midM := keep_after_write (svm_codec Market) b (nd 1) fdv (by decide) a.span a.fits
    replace midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := midD.trans (cpi_dex b _)
    change Market.read _ (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at midM
    change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
    change Market.read post (b.dataPtr 1) = Market.read _ (b.dataPtr 1) at postM
    have frameAll := eff.withdraw fw (by simp [or_comm])
    have hlink' := key_of_pre_field Market.dex (nd 0) (cpi_market b _) hlink
    have hauth' := key_of_pre_field authority (nd 2) (cpi_market b _) hauth
    have hpda' := pda_from_dex_key (nd 0) fw hpda
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := leV
    rw [da, midD, ← hPre.dexRead] at hleV'
    refine ⟨b, auth, hlink', hnon, hauth', hpos, of_decide_eq_true hfund, hpda', hleV', hPre, ?_⟩
    refine finalizeGen (svm_codec Market) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [postD, va, da, midD]
      all_goals rfl
    · change Market.read post (b.dataPtr 1) = _
      rw [postM, midM, ma, cpi_market b]
      all_goals rfl
    · intro hCon
      rw [postD, va, da, midD]
      rw [da, midD] at leV
      rw [midD] at leD
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_sub_toNat_noWrap leD, u64_sub_toNat_noWrap leV]
      dsimp only
      omega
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
    (marketDebits hB hPol).1 h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩
/-! ## Track A -/
/-- Op 24 (general SPL): market buffer deposit, native / delegated / any token states. -/
theorem handleDepositBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) post) := by
  obtain ⟨b, auth, pos, link, status, transferAuth, pre, facts⟩ := (marketDeposits hB hPol).2 h
  exact ⟨b, auth, pos, link, status, transferAuth, pre, facts.1.1⟩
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
    (marketDebits hB hPol).2.1 h
  exact ⟨b, auth, link, nonzero, authority, pos, funded, pda, vaultFunds, pre, facts.1⟩
theorem handleClaimReward_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) post) := (marketDebits hB hPol).2.2 h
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
    (hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat) {s t : SvmState}
    (hf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) : PflWinB b s t := by
  intro x hx1 hx2
  have within := FrameAuto.slot_data_span (w := portfolioLayout.totalSize) (nd 1) (by omega)
  have hx : inSpan (b.dataPtr 1) portfolioLayout.totalSize x := ⟨by omega, hx2⟩
  exact hf x (Nat.le_trans (b.slot_info (nd 1)).1 (Nat.le_trans within.1 hx.1))
    (avoids_transfer_slot b nd within h1s h1d x hx)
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
theorem handleDepositCollateral_complete (hB : AgaveTxBounds c metas signers ix)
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
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a : StateSlot b 1 PortfolioHeader.size := ⟨aFull.present, by
      have := aFull.fits
      exact Nat.le_trans (by decide) this, (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  replace h := bindRead h fun _ _ step => (Dex.get_decimals_ok_iff ..).mp step
  obtain ⟨ignored, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  cases ignored
  have eff := transfer_effect_user b nd auth.tokenProgram hPol hXfer
  obtain ⟨_, _, vd, ovV, fv, _hwv, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span) (by decide)
  obtain ⟨_, _, cd, ovC, fc, _hwc, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span) (by decide)
  obtain ⟨_, _, pd, _ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span) (by decide)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := fa.1
  have fdc := fv.trans_same fc
  have frame := writes_join fdc fp
  have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
  have preP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
  change Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  change PortfolioHeader.read t (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
  have postD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fits
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdc (by decide) a.span a.fits
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read t (b.dataPtr 1) at midP
  simp only [Fin.val_one] at vd cd pd ovV ovC
  have frameAll := eff.deposit nd frame (by simp [or_comm])
  have hlink' := key_of_pre_field PortfolioHeader.dex (nd 0) (cpi_header b _) hlink
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have win : PflWinB b b.sPre post := by
    have w1 : PflWinB b b.sPre t := pflB_win_xfer b nd (by decide) (by decide) hsz1 eff.spl.frame
    have w2 := pfl_win_data b (nd 1) hsz1 (by decide) fdc
    exact (w1.trans w2).trans (pflB_win_self b nd hsz1 (by decide) hwp)
  refine ⟨b, auth, hpos, hlink', eff.auth, hPre, ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [postD, cd, vd, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [pd, midP, preP]
    · intro hCon
      rw [postD, cd, vd, preD]
      rw [vd, preD] at ovC
      rw [preD] at ovV
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_add_toNat_noWrap ovC, u64_add_toNat_noWrap ovV]
      dsimp only
      omega
  · exact pflB_legs b (nd 1)
      (core_readback b nd frameAll.writes (by decide) (by decide) wa) hsz1 win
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
  replace h := bindRead h fun _ _ step => (PortfolioHeader.get_capital_ok_iff ..).mp step
  obtain ⟨hle, h⟩ := SvmPeel.bind_checkedSub64_ok h
  replace h := bindRead h fun _ _ step => (PortfolioHeader.get_totalLockedMm_ok_iff ..).mp step
  obtain ⟨hov, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  replace h := bindRead h fun _ _ step => (PortfolioHeader.get_totalIm_ok_iff ..).mp step
  obtain ⟨him, h⟩ := SvmPeel.bind_require_ok h
  have hcap : amount ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := by
    rw [← preP]
    exact UInt64.le_iff_toNat_le.mpr hle
  have hmargin : (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - amount.toNat +
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
    have hm := UInt64.le_iff_toNat_le.mp (of_decide_eq_true him)
    rw [MathAuto.toNat_add_eq hov, MathAuto.toNat_sub_eq hle, preP] at hm
    exact hm
  obtain ⟨ignored, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  cases ignored
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  have hmeta : sp.cpiHandler = fresh.cpiHandler ∧ sp.stackSp = fresh.stackSp ∧
      sp.callerProgramId = fresh.callerProgramId := by
    rw [(storeU64_ok_iff ..).mp hset]
    exact ⟨rfl, rfl, rfl⟩
  have fp := field_frame a (nd 1) (by decide) hpRun.2
  obtain ⟨_, _, ca, leD, fd, _, write, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span) (by decide)
  have rd := sub_runtime3 write
  obtain ⟨_, _, va, leV, fv, _, write, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span) (by decide)
  have rv := sub_runtime3 write
  replace h := bindRead h fun _ _ step => (Dex.get_decimals_ok_iff ..).mp step
  replace h := bindRead h fun _ _ step => (Dex.get_vaultBump_ok_iff ..).mp step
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
  have midD := keep_after_write (svm_codec Dex) b (nd 0) fp (by decide) d.span d.fits
  have midP := keep_after_write (svm_codec PortfolioHeader) b (nd 1) fdv (by decide) a.span a.fits
  change Dex.read _ (b.dataPtr 0) = Dex.read fresh (b.dataPtr 0) at midD
  change PortfolioHeader.read _ (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at midP
  change Dex.read post (b.dataPtr 0) = Dex.read _ (b.dataPtr 0) at postD
  change PortfolioHeader.read post (b.dataPtr 1) = PortfolioHeader.read _ (b.dataPtr 1) at postP
  have hpPost := hpRun.1
  simp only [Fin.val_one] at hpPost
  have frameAll := eff.withdraw fw (by simp [or_comm])
  have hpda' := pda_from_dex_key (nd 0) fw hpda
  have dp0 := codec_pre (svm_codec Dex) b (nd 0) d.span d.fits
  have hleV' : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    have h1 := leV
    rw [ca, midD, preD] at h1
    rw [show Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) from dp0]
    exact h1
  refine ⟨hcap, hmargin, hpda', hleV', ?_, ?_⟩
  · refine finalizeGen (svm_codec PortfolioHeader) b nd d a eff (by decide) (by decide) frameAll ?_ ?_ ?_
    · rw [postD, va, ca, midD, preD]
    · change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [postP, midP, hpPost, preP]
    · intro hCon
      rw [postD, va, ca, midD, preD]
      rw [ca, midD, preD] at leV
      rw [midD, preD] at leD
      unfold Conserves at hCon ⊢
      dsimp only
      rw [u64_sub_toNat_noWrap leD, u64_sub_toNat_noWrap leV]
      dsimp only
      omega
  · have rd := core_readback b nd frameAll.writes
      (i := 1) (by decide) (by decide) a.writable
    have w1 := pfl_win_data b (nd 1) hsz (by decide) prep
    have w2 := pflB_win_self b nd hsz (by decide) hpRun.2
    have w3 := pfl_win_data b (nd 1) hsz (by decide) fdv
    have w4 := pflB_win_xfer b nd (by decide) (by decide) hsz eff.spl.frame
    have bytes := pflB_legs b (nd 1) rd hsz (((w1.trans w2).trans w3).trans w4)
    exact ⟨_, rd.lookup, fun _ hj => portfolio_legs_of_bytes (bytes _ rd.lookup) hj⟩
theorem handleWithdrawCollateral_complete (hB : AgaveTxBounds c metas signers ix)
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
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a : StateSlot b 1 PortfolioHeader.size := ⟨aFull.present, Nat.le_trans (by decide) aFull.fits,
      (portfolioLayout.frame_of_spanValid aFull.span).hdr_spanValid, wa⟩
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨cur, clk, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, hClkSp, hClkCpi, _, _⟩ := getClockSlot_full rfl
    ((kernel_getClock_iff ..).mp hClk)
  subst cur
  obtain ⟨fc, sa, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hfcp : fc = contextPtr := by
    rw [hfc, hClkSp]
    rfl
  clear hfc
  subst fc
  let count := UInt64.ofNat (b.specs.length - 7)
  let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
  iterate 5 svm_peel h
  obtain ⟨ignored, fresh, hFresh, h⟩ := (bind_ok_iff ..).mp h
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
  refine ⟨b, auth, hpos, hcap, hpda, hleV, hPre, hpost, hlegs, ?_, ?_, hmargin, ?_⟩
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
end TrackC
end Percolator.Verify.TypedVaultSpecs
